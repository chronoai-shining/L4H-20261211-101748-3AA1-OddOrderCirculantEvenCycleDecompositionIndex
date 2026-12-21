-- SPDX-License-Identifier: Apache-2.0

import Mathlib

def cycleTwoSteps {A : Type*} [AddCommGroup A] (a b x y : A) : Prop :=
  y = x + a ∨ y = x - a ∨ y = x + b ∨ y = x - b

theorem cycleTwoSteps_symm {A : Type*} [AddCommGroup A] {a b x y : A}
    (h : cycleTwoSteps a b x y) : cycleTwoSteps a b y x := by
  rcases h with h | h | h | h
  · exact Or.inr (Or.inl (by rw [h, add_sub_cancel_right]))
  · exact Or.inl (by rw [h, sub_add_cancel])
  · exact Or.inr (Or.inr (Or.inr (by rw [h, add_sub_cancel_right])))
  · exact Or.inr (Or.inr (Or.inl (by rw [h, sub_add_cancel])))

theorem cycleTwoSteps_layer {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    {a b x y : A} (π : A →+ B) (_ha : π a = 0) (hb : π b ≠ 0)
    (h : cycleTwoSteps a b x y) (he : π x = π y) :
    y = x + a ∨ y = x - a := by
  rcases h with h | h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · have hy := congrArg π h
    simp only [map_add] at hy
    rw [← he, left_eq_add] at hy
    exact (hb hy).elim
  · have hy := congrArg π h
    simp only [map_sub] at hy
    rw [← he, sub_eq_add_neg, left_eq_add, neg_eq_zero] at hy
    exact (hb hy).elim

theorem cycleTwoSteps_cross {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    {a b x y : A} (π : A →+ B) (ha : π a = 0)
    (h : cycleTwoSteps a b x y) (he : π x ≠ π y) :
    y = x + b ∨ y = x - b := by
  rcases h with h | h | h | h
  · exact (he (by simp [h, ha])).elim
  · exact (he (by simp [h, ha])).elim
  · exact Or.inl h
  · exact Or.inr h

theorem directed_horizontal_square {A : Type*} [AddCommGroup A] {a x₀ x₁ x₂ x₃ : A}
    (h01 : x₁ = x₀ + a) (h12 : x₂ = x₁ + a) (h23 : x₃ = x₂ + a) (h30 : x₀ = x₃ + a) :
    (4 : ℕ) • a = 0 := by
  have he : x₀ + (4 : ℕ) • a = x₀ + 0 := by
    calc
      _ = ((x₀ + a) + a + a) + a := by abel
      _ = _ := by rw [← h01, ← h12, ← h23, ← h30, add_zero]
  exact add_left_cancel he

theorem horizontal_square_impossible {A : Type*} [AddCommGroup A] {a x₀ x₁ x₂ x₃ : A}
    (ha : (4 : ℕ) • a ≠ 0) (h02 : x₀ ≠ x₂) (h13 : x₁ ≠ x₃)
    (h01 : x₁ = x₀ + a ∨ x₁ = x₀ - a) (h12 : x₂ = x₁ + a ∨ x₂ = x₁ - a)
    (h23 : x₃ = x₂ + a ∨ x₃ = x₂ - a) (h30 : x₀ = x₃ + a ∨ x₀ = x₃ - a) :
    False := by
  rcases h01 with h01 | h01
  · have hp12 := h12.resolve_right (fun h => h02 (by rw [h, h01, add_sub_cancel_right]))
    have hp23 := h23.resolve_right (fun h => h13 (by rw [h, hp12, add_sub_cancel_right]))
    have hp30 := h30.resolve_right (fun h => h02 (by rw [h, hp23, add_sub_cancel_right]))
    exact ha (directed_horizontal_square h01 hp12 hp23 hp30)
  · have hm12 := h12.resolve_left (fun h => h02 (by rw [h, h01, sub_add_cancel]))
    have hm23 := h23.resolve_left (fun h => h13 (by rw [h, hm12, sub_add_cancel]))
    have hm30 := h30.resolve_left (fun h => h02 (by rw [h, hm23, sub_add_cancel]))
    rw [sub_eq_add_neg] at h01 hm12 hm23 hm30
    have he := directed_horizontal_square h01 hm12 hm23 hm30
    rw [smul_neg, neg_eq_zero] at he
    exact ha he

theorem cycleTwoSteps_no_three_in_layer {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    {a b x₀ x₁ x₂ x₃ : A} (π : A →+ B) (ha : π a = 0)
    (hb : π b ≠ 0) (hb₂ : π b ≠ -π b) (hfour : (4 : ℕ) • a ≠ 0)
    (h02 : x₀ ≠ x₂) (h13 : x₁ ≠ x₃)
    (h01 : cycleTwoSteps a b x₀ x₁) (h12 : cycleTwoSteps a b x₁ x₂)
    (h23 : cycleTwoSteps a b x₂ x₃) (h30 : cycleTwoSteps a b x₃ x₀)
    (he01 : π x₀ = π x₁) (he12 : π x₁ = π x₂) : False := by
  by_cases he : π x₂ = π x₃
  · exact horizontal_square_impossible hfour h02 h13
      (cycleTwoSteps_layer π ha hb h01 he01)
      (cycleTwoSteps_layer π ha hb h12 he12)
      (cycleTwoSteps_layer π ha hb h23 he)
      (cycleTwoSteps_layer π ha hb h30 (he01.trans (he12.trans he)).symm)
  · have he₀ : π x₃ ≠ π x₀ := fun h => he ((he01.trans he12).symm.trans h.symm)
    have hx := cycleTwoSteps_cross π ha (cycleTwoSteps_symm h23) (Ne.symm he)
    have hy := cycleTwoSteps_cross π ha h30 he₀
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact h02 (hy.trans hx.symm)
    · apply hb₂
      have h := (he01.trans he12).symm
      rw [hx, hy, map_add, map_sub, sub_eq_add_neg] at h
      exact add_left_cancel h
    · apply hb₂
      have h := he01.trans he12
      rw [hx, hy, map_add, map_sub, sub_eq_add_neg] at h
      exact add_left_cancel h
    · exact h02 (hy.trans hx.symm)

#print axioms cycleTwoSteps_no_three_in_layer
