-- SPDX-License-Identifier: Apache-2.0

import Mathlib

def oddCirculant65Case (a b c d : Fin 33) : Prop :=
  0 < a.val → a < b → b < c → c < d →
    Nat.gcd 65 (Nat.gcd a.val (Nat.gcd b.val (Nat.gcd c.val d.val))) = 1 →
    (Nat.gcd 65 (Nat.gcd a.val b.val) = 1 ∧ Nat.gcd 65 (Nat.gcd c.val d.val) = 1) ∨
    (Nat.gcd 65 (Nat.gcd a.val c.val) = 1 ∧ Nat.gcd 65 (Nat.gcd b.val d.val) = 1) ∨
    (Nat.gcd 65 (Nat.gcd a.val d.val) = 1 ∧ Nat.gcd 65 (Nat.gcd b.val c.val) = 1) ∨
    ([a.val,b.val,c.val,d.val].filter (fun x => x % 5 == 0)).length = 3

instance (a b c d : Fin 33) : Decidable (oddCirculant65Case a b c d) := by
  unfold oddCirculant65Case
  infer_instance

def oddCirculant65Slice (a : Fin 33) : Bool :=
  (List.finRange 33).all fun b =>
    (List.finRange 33).all fun c =>
      (List.finRange 33).all fun d => decide (oddCirculant65Case a b c d)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 16000000 in
theorem oddCirculant65Cases_checked : ∀ a b c d, oddCirculant65Case a b c d := by
  have h (a : Fin 33) : oddCirculant65Slice a = true := by
    fin_cases a <;> decide +kernel
  intro a b c d
  have hs := h a
  unfold oddCirculant65Slice at hs
  simp only [List.all_eq_true, List.mem_finRange, decide_eq_true_eq, true_implies] at hs
  exact hs b c d

#print axioms oddCirculant65Cases_checked
