-- SPDX-License-Identifier: Apache-2.0

import Mathlib

def order75Edge (u v : Fin 75) : ℕ :=
  min u.val v.val * 75 + max u.val v.val

def order75CycleEdges (vertices : List (Fin 75)) : List ℕ :=
  (vertices.zip (vertices.drop 1 ++ vertices.take 1)).map
    fun (u, v) => order75Edge u v

def order75ExpectedEdges (jumps : List (Fin 75)) : List ℕ :=
  (List.finRange 75).flatMap fun v => jumps.map fun j => order75Edge v (v + j)

def order75AllEdges (cycles : List (Fin 5 × List (Fin 75))) : List ℕ :=
  cycles.flatMap fun (_, vertices) => order75CycleEdges vertices

def order75CycleConstraints (cycles : List (Fin 5 × List (Fin 75))) : Prop :=
  (∀ entry ∈ cycles, 4 ≤ entry.2.length ∧ entry.2.length % 2 = 0) ∧
  (∀ color : Fin 5,
    ((cycles.filter fun entry => entry.1 == color).flatMap Prod.snd).Nodup)

instance (cycles : List (Fin 5 × List (Fin 75))) :
    Decidable (order75CycleConstraints cycles) := by
  unfold order75CycleConstraints
  infer_instance

def order75IsDecomposition (jumps : List (Fin 75))
    (cycles : List (Fin 5 × List (Fin 75))) : Prop :=
  order75CycleConstraints cycles ∧ (order75AllEdges cycles).Perm (order75ExpectedEdges jumps)

def order75Sorted (values : List ℕ) : List ℕ :=
  values.insertionSort (· ≤ ·)

theorem order75Sorted_perm (values : List ℕ) : (order75Sorted values).Perm values :=
  List.perm_insertionSort (· ≤ ·) values

theorem order75_check {jumps : List (Fin 75)} {cycles : List (Fin 5 × List (Fin 75))}
    (constraints : order75CycleConstraints cycles)
    (edges : order75Sorted (order75AllEdges cycles) = order75Sorted (order75ExpectedEdges jumps)) :
    order75IsDecomposition jumps cycles := by
  refine ⟨constraints, (order75Sorted_perm _).symm.trans ?_⟩
  rw [edges]
  exact order75Sorted_perm _


def order75Cycles1 : List (Fin 5 × List (Fin 75)) := [
  (0, [0, 3, 18, 21, 51, 6, 66, 63, 68, 65, 35, 20, 23, 28, 31, 36, 33, 30, 27, 32, 29, 74, 59, 62, 57,
    72, 42, 39, 54, 69, 64, 49, 44, 41, 11, 71, 26, 56, 61, 1, 4, 34, 19, 24, 9, 14, 17, 12, 15, 10, 25,
    22, 37, 40, 43, 13, 58, 73, 70, 67, 52, 55, 50, 47, 2, 5]),
  (1, [1, 16, 19, 4, 7, 10, 5, 8, 13, 18, 33, 3, 6, 21, 24, 27, 72, 2, 17, 32, 37, 52, 57, 54, 51, 56,
    71, 66, 36, 39, 34, 29, 26, 31]),
  (1, [25, 28, 73, 43, 38, 41, 46, 61, 58, 55, 60, 30]),
  (1, [42, 45, 48, 53, 50, 65, 62, 67, 64, 59, 44, 47]),
  (2, [0, 15, 20, 17, 22, 7, 12, 9, 4, 64, 19, 14, 59, 54, 49, 52, 47, 62, 2, 74, 44, 29, 24, 39, 69,
    72, 67, 37, 42, 57, 60, 65, 70, 55, 10, 13, 28, 33, 63, 58, 43, 46, 16, 61, 66, 51, 48, 18, 23, 8,
    11, 6, 1, 71, 41, 56, 53, 68, 38, 35, 40, 45]),
  (3, [0, 30, 15, 18, 63, 3, 48, 43, 28, 58, 53, 38, 8, 68, 23, 26, 11, 14, 44, 39, 9, 6, 36, 51, 46, 1,
    73, 13, 16, 21, 66, 69, 74, 4, 49, 19, 22, 67, 7, 2, 32, 35, 5, 65, 20, 50, 45, 60]),
  (3, [12, 42, 27, 57]),
  (3, [25, 55, 40, 70]),
  (3, [31, 34, 64, 61]),
  (4, [0, 70, 10, 40, 25, 20, 5, 50, 35, 30, 45, 15, 60, 63, 48, 33, 38, 23, 53, 8, 3, 73, 68, 71, 74,
    14, 29, 59, 56, 11, 16, 31, 46, 49, 34, 37, 7, 52, 22, 27, 12, 72]),
  (4, [9, 54, 24, 69]),
  (4, [17, 47, 32, 62]),
  (4, [21, 26, 41, 36])]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 16000000 in
theorem order75Certificate1 : order75IsDecomposition [3, 5, 15, 30] order75Cycles1 := by
  apply order75_check <;> decide +kernel

#print axioms order75Certificate1

def order75Cycles2 : List (Fin 5 × List (Fin 75)) := [
  (0, [0, 3, 33, 43, 73, 13, 58, 61, 16, 1, 4, 69, 72, 57, 42, 27, 17, 7, 67, 22, 25, 15, 30, 40, 55,
    70, 5, 2, 62, 47, 37, 34, 24, 21, 11, 8, 68, 65]),
  (0, [6, 36, 51, 41, 44, 74, 14, 59, 56, 66]),
  (0, [20, 23, 53, 50]),
  (1, [0, 10, 70, 40, 37, 7, 72, 27, 12, 2, 47, 50, 60, 30, 20, 35, 25, 28, 58, 55, 45, 15]),
  (1, [3, 48, 18, 8, 73, 63, 66, 51, 61, 46, 31, 21, 6, 71, 74, 64, 19, 22, 52, 62, 32, 29, 59, 69, 9,
    54, 44, 34, 49, 39, 36, 26, 56, 53, 38, 68]),
  (2, [1, 11, 26, 71, 61, 31]),
  (2, [2, 17, 20, 65, 62, 72, 42, 52, 7, 10, 40, 50, 5, 15, 60, 57, 27, 24, 39, 29, 14, 44, 47, 32, 22,
    12, 9, 6, 51, 21, 66, 69, 54, 64, 4, 49, 19, 16, 46, 56, 41, 38, 35, 45, 48, 58, 68, 23, 13, 43, 28,
    73, 70, 67]),
  (2, [3, 18, 33, 63]),
  (3, [0, 30, 45, 42, 32, 2, 74, 9, 19, 34, 64, 61, 1, 46, 36, 33, 23, 8, 38, 48, 63, 60]),
  (3, [3, 6, 16, 26, 29, 44, 59, 49, 52, 67, 37, 22, 7, 4, 14, 17, 47, 57, 12, 15, 18, 28, 31, 41, 11,
    71, 68, 53, 43, 40, 25, 55, 10, 13]),
  (3, [5, 35, 50, 65]),
  (3, [24, 54, 39, 69]),
  (4, [0, 45, 60, 70, 25, 10, 20, 5, 8, 53, 63, 18, 21, 36, 66, 1, 73, 58, 43, 46, 49, 64, 67, 57, 54,
    51, 48, 33, 30, 27, 37, 52, 55, 65, 35, 32, 17, 62, 59, 74, 29, 19, 4, 34, 31, 16, 13, 28, 38, 23,
    26, 41, 71, 56, 11, 14, 24, 9, 39, 42, 12, 72])]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 16000000 in
theorem order75Certificate2 : order75IsDecomposition [3, 10, 15, 30] order75Cycles2 := by
  apply order75_check <;> decide +kernel

#print axioms order75Certificate2

def order75Cycles3 : List (Fin 5 × List (Fin 75)) := [
  (0, [0, 3, 18, 33, 48, 63, 13, 10, 55, 25, 28, 58, 43, 73, 1, 61, 31, 6, 9, 69, 54, 39, 64, 34, 4, 7,
    67, 17, 47, 22, 19, 16, 41, 56, 71, 26, 51, 66, 36, 11, 14, 44, 29, 74, 2, 32, 35, 5, 65, 62, 37,
    52, 49, 24, 27, 57, 42, 12, 15, 45]),
  (1, [0, 30, 55, 58, 73, 28, 3, 53, 68, 8, 33, 63, 38, 23, 26, 56, 11, 61, 36, 51, 6, 66, 21, 24, 9,
    12, 72, 22, 7, 10, 60, 15, 40, 70, 67, 64, 19, 69, 44, 47, 62, 32, 29, 4, 1, 46, 16, 31, 34, 59, 14,
    17, 42, 27, 2, 5, 20, 50]),
  (2, [0, 25, 22, 67, 52, 2, 47, 72]),
  (2, [1, 31, 46, 71, 41, 44, 19, 49, 64, 61, 58, 33, 30, 60, 57, 7, 37, 40, 43, 18, 21, 51]),
  (2, [3, 6, 56, 59, 74, 24, 54, 9, 39, 14, 29, 26, 11, 8, 5, 55, 70, 45, 48, 73, 13, 16, 66, 63]),
  (2, [20, 23, 68, 38, 53, 50, 35, 65]),
  (3, [0, 15, 18, 68, 43, 46, 49, 4, 64, 14, 74, 71, 21, 6, 36, 33, 3, 48, 51, 54, 29, 59, 9, 34, 37,
    22, 52, 55, 40, 65, 50, 47, 32, 57, 12, 62, 17, 20, 35, 10, 25, 70, 73, 23, 53, 56, 31, 28, 13, 58,
    8, 38, 41, 66, 69, 39, 42, 72, 27, 30, 45, 60]),
  (4, [1, 16, 61, 46, 21, 36, 39, 24, 69, 72, 57, 54, 4, 19, 34, 49, 74, 44, 59, 62, 2, 17, 32, 7, 52,
    27, 12, 37, 67, 42, 45, 20, 70, 10, 40, 25, 50, 5, 30, 15, 65, 68, 71, 11, 41, 26]),
  (4, [8, 23, 48, 18, 63, 60, 35, 38, 13, 43, 28, 53])]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 16000000 in
theorem order75Certificate3 : order75IsDecomposition [3, 15, 25, 30] order75Cycles3 := by
  apply order75_check <;> decide +kernel

#print axioms order75Certificate3


def order75PositiveStep (jump : ℕ) : ℕ :=
  min (jump % 75) (75 - jump % 75)

def order75OrbitContains (representative target : List ℕ) : Bool :=
  (List.range 75).any fun u =>
    Nat.gcd u 75 == 1 &&
      order75Sorted (representative.map fun j => order75PositiveStep (u * j)) ==
        order75Sorted target

def order75ResidualCase (a b : Fin 38) : Prop :=
  Nat.gcd a.val 15 = 3 → Nat.gcd b.val 15 = 5 →
    let jumps := [a.val, b.val, 15, 30]
    order75OrbitContains [3, 5, 15, 30] jumps = true ∨
    order75OrbitContains [3, 10, 15, 30] jumps = true ∨
    order75OrbitContains [3, 15, 25, 30] jumps = true

instance (a b : Fin 38) : Decidable (order75ResidualCase a b) := by
  unfold order75ResidualCase
  infer_instance

def order75ResidualSlice (a : Fin 38) : Bool :=
  (List.finRange 38).all fun b => decide (order75ResidualCase a b)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 16000000 in
theorem order75ResidualCovered : ∀ a b : Fin 38, order75ResidualCase a b := by
  have h (a : Fin 38) : order75ResidualSlice a = true := by
    fin_cases a <;> decide +kernel
  intro a b
  have hs := h a
  unfold order75ResidualSlice at hs
  simp only [List.all_eq_true, List.mem_finRange, decide_eq_true_eq, true_implies] at hs
  exact hs b

#print axioms order75ResidualCovered
