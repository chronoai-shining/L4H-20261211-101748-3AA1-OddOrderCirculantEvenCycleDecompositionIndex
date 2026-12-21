-- SPDX-License-Identifier: Apache-2.0

import Mathlib

def layerSevenEdges (vertices : List (Fin 7)) : List (Fin 7 × Fin 7) :=
  (vertices.zip (vertices.drop 1 ++ vertices.take 1)).map
    fun (x, y) => (min x y, max x y)

def layerSevenDecomposition (distance : Fin 7)
    (square otherSquare hexagon : List (Fin 7)) : Prop :=
  square.length = 4 ∧ otherSquare.length = 4 ∧ hexagon.length = 6 ∧
  square.Nodup ∧ otherSquare.Nodup ∧ hexagon.Nodup ∧
  0 ∉ square ∧ distance ∉ square ∧
  ∀ u v : Fin 7, u < v →
    (layerSevenEdges square ++ layerSevenEdges otherSquare ++ layerSevenEdges hexagon).count
        (u, v) = if v.val - u.val ∈ [2, 3, 4, 5] then 1 else 0

instance (d : Fin 7) (square otherSquare hexagon : List (Fin 7)) :
    Decidable (layerSevenDecomposition d square otherSquare hexagon) := by
  unfold layerSevenDecomposition
  infer_instance

theorem layerSevenDecomposition_distance_one :
    layerSevenDecomposition 1 [2, 5, 3, 6] [0, 3, 1, 4] [0, 2, 4, 6, 1, 5] := by
  decide +kernel

theorem layerSevenDecomposition_distance_two :
    layerSevenDecomposition 2 [1, 3, 6, 4] [0, 2, 5, 3] [0, 4, 2, 6, 1, 5] := by
  decide +kernel

theorem layerSevenDecomposition_distance_three :
    layerSevenDecomposition 3 [1, 4, 2, 5] [0, 2, 6, 3] [0, 4, 6, 1, 3, 5] := by
  decide +kernel

#print axioms layerSevenDecomposition_distance_one
#print axioms layerSevenDecomposition_distance_two
#print axioms layerSevenDecomposition_distance_three
