-- SPDX-License-Identifier: Apache-2.0

import Mathlib

theorem layer_translation_avoids {m : ℕ} [NeZero m] (used selected : Finset (ZMod m))
    (hsize : used.card * selected.card < m) :
    ∃ shift : ZMod m, ∀ a ∈ used, ∀ b ∈ selected, b + shift ≠ a := by
  classical
  let forbidden := (used ×ˢ selected).image (fun p => p.1 - p.2)
  have hcard : forbidden.card < m := by
    apply lt_of_le_of_lt Finset.card_image_le
    simpa only [Finset.card_product] using hsize
  have hex : ∃ shift : ZMod m, shift ∉ forbidden := by
    by_contra! hf
    have he : forbidden = Finset.univ := Finset.eq_univ_of_forall hf
    rw [he, Finset.card_univ, ZMod.card] at hcard
    omega
  obtain ⟨shift, hshift⟩ := hex
  refine ⟨shift, ?_⟩
  intro a ha b hb he
  apply hshift
  exact Finset.mem_image.mpr ⟨(a,b), Finset.mem_product.mpr ⟨ha,hb⟩, by
    rw [← he, add_sub_cancel_left]⟩

theorem order65_shift_avoids (used selected : Finset (ZMod 13))
    (hu : used.card ≤ 2) (hs : selected.card ≤ 4) :
    ∃ shift : ZMod 13, ∀ a ∈ used, ∀ b ∈ selected, b + shift ≠ a := by
  apply layer_translation_avoids
  have h := Nat.mul_le_mul hu hs
  omega

#print axioms order65_shift_avoids
