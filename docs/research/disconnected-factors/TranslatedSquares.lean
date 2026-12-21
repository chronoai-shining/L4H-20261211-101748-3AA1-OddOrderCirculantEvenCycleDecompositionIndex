import Mathlib

theorem translatedSquaresLayerBound {V : Type*} [AddGroup V] [DecidableEq V] (base : Finset V)
    {g k : ℕ} [NeZero g] (count : k ≤ g)
    (projection : V →+ ZMod g) (shift : ℕ → V)
    (shiftResidue : ∀ i < k, projection (shift i) = (i : ZMod g))
    (layer : ZMod g) :
    (((base ×ˢ Finset.range k).filter
        (fun p => projection (p.1 + shift p.2) = layer)).image
        (fun p => p.1 + shift p.2)).card ≤ base.card := by
  classical
  let hits := (base ×ˢ Finset.range k).filter
    (fun p => projection (p.1 + shift p.2) = layer)
  calc
    (hits.image (fun p => p.1 + shift p.2)).card ≤ hits.card := Finset.card_image_le
    _ ≤ base.card := by
      apply Finset.card_le_card_of_injOn Prod.fst
      · intro p hp
        exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
      · intro p hp q hq sameBase
        have hp' := Finset.mem_filter.mp hp
        have hq' := Finset.mem_filter.mp hq
        have pi := Finset.mem_range.mp (Finset.mem_product.mp hp'.1).2
        have qi := Finset.mem_range.mp (Finset.mem_product.mp hq'.1).2
        have proj_eq : (p.2 : ZMod g) = (q.2 : ZMod g) := by
          have allEqual := hp'.2.trans hq'.2.symm
          rw [map_add, map_add, shiftResidue _ pi, shiftResidue _ qi, sameBase] at allEqual
          exact add_left_cancel allEqual
        have sameShift : p.2 = q.2 := by
          have identical := congrArg ZMod.val proj_eq
          rwa [ZMod.val_natCast, ZMod.val_natCast,
            Nat.mod_eq_of_lt (pi.trans_le count), Nat.mod_eq_of_lt (qi.trans_le count)] at identical
        exact Prod.ext sameBase sameShift
