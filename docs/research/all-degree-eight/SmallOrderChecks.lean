import Mathlib

namespace DegreeEight

def smallOrders : List ℕ := [3, 5, 7, 9, 11, 13, 15]

def validComplement (a b c : ℕ) : Bool :=
  let m := a.lcm b
  decide (7 ≤ m ∧ m ≤ 15 ∧ m.lcm c = m ∧ m ≤ 3 * c)

def smallTriple (a b c : ℕ) : Bool :=
  let orders := [a,b,c]
  if a.lcm b ≤ 15 ∧ a.lcm c ≤ 15 ∧ b.lcm c ≤ 15 ∧
    orders.count 3 ≤ 1 ∧ orders.count 5 ≤ 2 then
    validComplement a b c || validComplement a c b || validComplement b c a
  else true

theorem smallTripleCheck :
    smallOrders.all (fun a =>
      smallOrders.all (fun b => smallOrders.all (fun c => smallTriple a b c))) = true := by
  decide +kernel

theorem smallTriangleCheck :
    smallOrders.all (fun a =>
      smallOrders.all (fun b => smallOrders.all (fun c => smallOrders.all (fun d =>
        if d.lcm a ≤ 15 ∧ d.lcm b ≤ 15 ∧ d.lcm c ≤ 15 then
          decide (((a.lcm b).lcm c).lcm d ≤ 45)
        else true)))) = true := by
  decide +kernel

end DegreeEight
