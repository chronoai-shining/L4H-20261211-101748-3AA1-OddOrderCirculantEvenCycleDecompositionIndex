import Mathlib

theorem translatedSquaresTwoPerLayer {V : Type*} [AddGroup V] [DecidableEq V]
    (base : Finset V) {g k : ℕ} [NeZero g] (room : 2 * k ≤ g)
    (projection : V →+ ZMod g) (step : (ZMod g)ˣ) (offset : ZMod g)
    (side : V → Fin 2) (shift : ℕ → V)
    (baseResidue : ∀ b ∈ base,
      projection b = offset + ((side b).val : ZMod g) * ↑step)
    (shiftResidue : ∀ i < k,
      projection (shift i) = ((2 * i : ℕ) : ZMod g) * ↑step)
    (sideCount : ∀ j : Fin 2, (base.filter (fun b => side b = j)).card ≤ 2)
    (layer : ZMod g) :
    (((base ×ˢ Finset.range k).filter
        (fun p => projection (p.1 + shift p.2) = layer)).image
        (fun p => p.1 + shift p.2)).card ≤ 2 := by
  classical
  let hits := (base ×ˢ Finset.range k).filter
    (fun p => projection (p.1 + shift p.2) = layer)
  have hitIndex {p : V × ℕ} (hp : p ∈ hits) :
      p.1 ∈ base ∧ p.2 < k ∧
        layer = offset + (((side p.1).val + 2 * p.2 : ℕ) : ZMod g) * ↑step := by
    obtain ⟨hp, hLayer⟩ := Finset.mem_filter.mp hp
    obtain ⟨hb, hi⟩ := Finset.mem_product.mp hp
    have hi' := Finset.mem_range.mp hi
    refine ⟨hb, hi', ?_⟩
    rw [← hLayer, map_add, baseResidue _ hb, shiftResidue _ hi', Nat.cast_add, add_mul, add_assoc]
  have sameIndices {p q : V × ℕ} (hp : p ∈ hits) (hq : q ∈ hits) :
      side p.1 = side q.1 ∧ p.2 = q.2 := by
    have hp' := hitIndex hp
    have hq' := hitIndex hq
    have hm := add_left_cancel (hp'.2.2.symm.trans hq'.2.2)
    have hc := congrArg (fun v : ZMod g => v * (↑step⁻¹ : ZMod g)) hm
    simp only [mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one] at hc
    have hi := congrArg ZMod.val hc
    have rp : (side p.1).val + 2 * p.2 < g := by
      have := (side p.1).isLt
      have := hp'.2.1
      omega
    have rq : (side q.1).val + 2 * q.2 < g := by
      have := (side q.1).isLt
      have := hq'.2.1
      omega
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt rp, Nat.mod_eq_of_lt rq] at hi
    have hpSide := (side p.1).isLt
    have hqSide := (side q.1).isLt
    exact ⟨Fin.ext (by omega), by omega⟩
  change (hits.image (fun p => p.1 + shift p.2)).card ≤ 2
  apply Finset.card_image_le.trans
  by_cases h : hits.Nonempty
  · obtain ⟨p, hp⟩ := h
    apply (show hits.card ≤ (base.filter (fun b => side b = side p.1)).card from ?_).trans
      (sideCount _)
    apply Finset.card_le_card_of_injOn Prod.fst
    · intro q hq
      exact Finset.mem_filter.mpr ⟨(hitIndex hq).1, (sameIndices hq hp).1⟩
    · intro q hq r hr hBase
      exact Prod.ext hBase (sameIndices hq hr).2
  · rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.card_empty]
    omega
