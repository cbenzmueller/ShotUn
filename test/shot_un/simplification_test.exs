defmodule ShotUn.SimplificationTest do
  use ExUnit.Case, async: false

  import ShotDs.Hol.Definitions
  import ShotDs.Hol.Dsl

  alias ShotDs.Data.Type
  alias ShotDs.Stt.Semantics
  alias ShotDs.Stt.TermFactory, as: TF
  alias ShotUn.UnifSolution

  # What pre-unification decides without search. "Decides" is observed with
  # `unify_deepening/2`: `{:complete, []}` says that the search ended without
  # giving up a branch at the depth bound; the timeout only keeps a failing
  # test short.

  @timeout 3_000

  defp a, do: TF.make_const_term("a", type_i())
  defp b, do: TF.make_const_term("b", type_i())
  defp f, do: TF.make_const_term("f", type_ii())
  defp g, do: TF.make_const_term("g", type_iii())

  defp tower(_f, 0, term), do: term
  defp tower(f, n, term), do: app(f, tower(f, n - 1, term))

  defp decide(pairs), do: ShotUn.unify_deepening(pairs, timeout: @timeout, limit: 20)

  # Every solution without flex-flex pairs makes the two sides of every pair equal.
  defp assert_unifiers(pairs, solutions) do
    for %UnifSolution{substitutions: substs, flex_pairs: []} <- solutions, {l, r} <- pairs do
      assert Semantics.subst!(substs, l) == Semantics.subst!(substs, r)
    end
  end

  describe "search order" do
    test "a clash is found before the search branches on an earlier flex-rigid pair" do
      # F (f a) = f (F a) has infinitely many unifiers; a = b has none.
      x = TF.make_free_var_term("F", type_ii())
      loop = {app(x, app(f(), a())), app(f(), app(x, a()))}

      assert {:complete, []} == decide([loop, {a(), b()}])
      assert [] == Enum.to_list(ShotUn.unify([loop, {a(), b()}], 50))
    end

    test "a binding is made before the search branches on an earlier flex-rigid pair" do
      x = TF.make_free_var_term("F", type_ii())
      y = TF.make_free_var_term("Y", type_i())
      pairs = [{app(x, y), app(f(), a())}, {y, b()}]

      assert {:complete, solutions} = decide(pairs)
      # λz. f a only: Y is b before F is chosen, so no projection survives.
      assert length(solutions) == 1
      assert_unifiers(pairs, solutions)
    end

    test "a postponed pair that a binding made rigid is simplified first" do
      x = TF.make_free_var_term("X", type_i())
      y = TF.make_free_var_term("Y", type_i())
      z = TF.make_free_var_term("F", type_ii())
      loop = {app(z, app(f(), a())), app(f(), app(z, a()))}

      # X = Y is flex-flex until X is a and Y is b.
      assert {:complete, []} == decide([{x, y}, loop, {x, a()}, {y, b()}])
    end

    test "the unifiers of a single flex-rigid pair come in the order of unify/3 before" do
      x = TF.make_free_var_term("X", type_iii())
      solutions = Enum.to_list(ShotUn.unify({app(x, [a(), b()]), app(g(), [a(), b()])}))

      terms =
        for %UnifSolution{substitutions: [%{term_id: id}], flex_pairs: []} <- solutions, do: id

      # imitation before projection, and the first argument of g before the second
      assert terms == [
               lambda([type_i(), type_i()], fn _x, _y -> app(g(), [a(), b()]) end),
               lambda([type_i(), type_i()], fn _x, y -> app(g(), [a(), y]) end),
               lambda([type_i(), type_i()], fn x, _y -> app(g(), [x, b()]) end),
               lambda([type_i(), type_i()], fn x, y -> app(g(), [x, y]) end)
             ]
    end

    test "a state at depth 0 fails on a clash instead of being given up" do
      x = TF.make_free_var_term("F", type_ii())
      pairs = [{app(x, a()), b()}, {app(x, b()), a()}]

      # After the one binding allowed, b = a or a = b is a clash.
      assert {:complete, []} == ShotUn.unify_deepening(pairs, first_depth: 1, max_depth: 1)
    end
  end

  describe "occurs check" do
    test "X = f X fails without search" do
      x = TF.make_free_var_term("X", type_i())
      assert {:complete, []} == decide({x, app(f(), x)})
      assert {:complete, []} == decide({app(g(), [a(), app(f(), x)]), x})
    end

    test "X = c X fails without search for a variable of function type" do
      x = TF.make_free_var_term("X", type_ii())
      c = TF.make_const_term("c", Type.new(:i, [type_ii(), type_i()]))

      # λy. X y = λy. c (λz. X z) y
      assert {:complete, []} == decide({x, lambda(type_i(), fn y -> app(c, [x, y]) end)})
    end

    test "an occurrence below another variable does not fail: X = f (F X)" do
      x = TF.make_free_var_term("X", type_i())
      z = TF.make_free_var_term("F", type_ii())
      pair = {x, app(f(), app(z, x))}

      # F may discard its argument: F = λz. a, X = f a.
      assert [_ | _] = Enum.to_list(ShotUn.unify(pair))
      assert {_status, [_ | _]} = decide(pair)

      assert {:complete, solutions} = decide([pair, {app(z, b()), a()}])
      assert_unifiers([pair, {app(z, b()), a()}], solutions)

      assert Enum.any?(solutions, fn %UnifSolution{substitutions: substs} ->
               Enum.any?(substs, &(&1.fvar.name == "X" and &1.term_id == app(f(), a())))
             end)
    end

    test "an applied occurrence does not fail: X = λy. y (X (λz. a))" do
      x = TF.make_free_var_term("X", Type.new(:i, type_ii()))
      right = lambda(type_ii(), fn y -> app(y, app(x, lambda(type_i(), fn _z -> a() end))) end)

      assert {_status, solutions} = decide({x, right})
      assert_unifiers([{x, right}], solutions)

      # λy. y a
      assert Enum.any?(solutions, fn %UnifSolution{substitutions: [%{term_id: id}]} ->
               id == lambda(type_ii(), fn y -> app(y, a()) end)
             end)
    end

    test "F (f a) = f (F a) keeps its unifiers" do
      x = TF.make_free_var_term("F", type_ii())
      pair = {app(x, app(f(), a())), app(f(), app(x, a()))}

      assert {:limit_reached, solutions} = ShotUn.unify_deepening(pair, limit: 4)
      assert_unifiers([pair], solutions)
    end
  end
end
