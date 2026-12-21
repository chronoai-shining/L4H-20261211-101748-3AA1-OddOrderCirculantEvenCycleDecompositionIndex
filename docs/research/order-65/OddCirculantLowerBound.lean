-- SPDX-License-Identifier: Apache-2.0

import Mathlib

theorem evenColour_capacity {n k count : ℕ} (hn : Odd n)
    (size : Fin count → ℕ) (vertex : (c : Fin count) → Fin (size c) → Fin n)
    (color : Fin count → Fin k) (heven : ∀ c, Even (size c))
    (hinj : ∀ c, Function.Injective (vertex c))
    (hdis : ∀ c d, c ≠ d → color c = color d →
      ∀ a b, vertex c a ≠ vertex d b) :
    (∑ c, size c) ≤ k * (n - 1) := by
  classical
  have hone (a : Fin k) :
      (∑ c ∈ Finset.univ.filter (fun c => color c = a), size c) ≤ n - 1 := by
    let cs := Finset.univ.filter (fun c => color c = a)
    let f : (Σ c : ↥cs, Fin (size c.val)) → Fin n := fun p => vertex p.1.val p.2
    have h : Function.Injective f := by
      rintro ⟨c, i⟩ ⟨d, j⟩ h
      have hc : color c.val = a := (Finset.mem_filter.mp c.2).2
      have hd : color d.val = a := (Finset.mem_filter.mp d.2).2
      have he : c = d := Subtype.ext (by
        by_contra hne
        exact hdis c.val d.val hne (hc.trans hd.symm) i j h)
      subst d
      have hij : i = j := hinj c.val h
      subst j
      rfl
    have hcard := Fintype.card_le_of_injective f h
    rw [Fintype.card_sigma, Fintype.card_fin] at hcard
    simp only [Fintype.card_fin] at hcard
    rw [Finset.sum_coe_sort] at hcard
    have hpar : Even (∑ c ∈ cs, size c) := by
      rw [Finset.even_sum_iff_even_card_odd]
      have hempty : cs.filter (fun c => Odd (size c)) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro c hc
        obtain ⟨a, ha⟩ := (Finset.mem_filter.mp hc).2
        obtain ⟨b, hb⟩ := heven c
        omega
      rw [hempty, Finset.card_empty]
      decide
    change (∑ c ∈ cs, size c) ≤ n - 1
    have hne : (∑ c ∈ cs, size c) ≠ n := by
      intro h
      obtain ⟨a, ha⟩ := hn
      obtain ⟨b, hb⟩ := hpar
      omega
    omega
  calc
    (∑ c, size c) = ∑ a : Fin k, ∑ c ∈ Finset.univ.filter (fun c => color c = a), size c := by
      exact (Finset.sum_fiberwise_of_maps_to
        (s := Finset.univ) (t := Finset.univ) (g := color)
        (fun c _ => Finset.mem_univ (color c)) size).symm
    _ ≤ ∑ _ : Fin k, (n - 1) := Finset.sum_le_sum (fun a _ => hone a)
    _ = k * (n - 1) := by simp

def circulantEnd {n r : ℕ} (step : Fin (2*r) → ℕ) (e : Fin n × Fin (2*r)) : Fin n :=
  ⟨(e.1.val + step e.2) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt e.1.isLt)⟩

theorem circulantEdge_unique {n r : ℕ} {step : Fin (2*r) → ℕ}
    (hm : StrictMono step) (hs : ∀ i, 0 < step i ∧ 2 * step i < n)
    {a b : Fin n × Fin (2*r)}
    (he : (a.1 = b.1 ∧ circulantEnd step a = circulantEnd step b) ∨
      (a.1 = circulantEnd step b ∧ circulantEnd step a = b.1)) :
    a = b := by
  obtain ⟨a, sa⟩ := a
  obtain ⟨b, sb⟩ := b
  have ha := a.isLt
  have hb := b.isLt
  have hsa := hs sa
  have hsb := hs sb
  rcases he with ⟨he, ht⟩ | ⟨he, ht⟩
  · change a = b at he
    subst b
    have h : (a.val + step sa) % n = (a.val + step sb) % n := congrArg Fin.val ht
    have hmod (x : ℕ) (hx : x < n + n) : x % n = if x < n then x else x - n := by
      by_cases hn : x < n
      · rw [ite_eq_left hn, Nat.mod_eq_of_lt hn]
      · rw [ite_eq_right hn, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hmod _ (by omega), hmod _ (by omega)] at h
    have hs' : step sa = step sb := by
      split at h <;> split at h <;> omega
    exact congrArg (fun j => (a, j)) (hm.injective hs')
  · have h1 : a.val = (b.val + step sb) % n := congrArg Fin.val he
    have h2 : (a.val + step sa) % n = b.val := congrArg Fin.val ht
    have hsum : (b.val + (step sb + step sa)) % n = b.val := by
      rw [← Nat.add_assoc, ← Nat.mod_add_mod, ← h1, h2]
    have hon : step sb + step sa < n := by omega
    by_cases hn : b.val + (step sb + step sa) < n
    · rw [Nat.mod_eq_of_lt hn] at hsum
      omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hsum
      omega

def oddCirculantUsesEdge {n count : ℕ} {size : Fin count → ℕ}
    (vertex : (c : Fin count) → Fin (size c) → Fin n) (c : Fin count) (u v : Fin n) : Prop :=
  ∃ a b : Fin (size c), b.val = (a.val + 1) % size c ∧
    ((vertex c a = u ∧ vertex c b = v) ∨ (vertex c a = v ∧ vertex c b = u))

def oddCirculantCyclePair {n count : ℕ} {size : Fin count → ℕ}
    (vertex : (c : Fin count) → Fin (size c) → Fin n) (p : Σ c : Fin count, Fin (size c)) :
    Fin n × Fin n :=
  (vertex p.1 p.2, vertex p.1 ⟨(p.2.val + 1) % size p.1, Nat.mod_lt _ (by
    have h := p.2.isLt
    omega)⟩)

def sameUndirectedPair {α : Type*} (a b : α × α) : Prop :=
  (a.1 = b.1 ∧ a.2 = b.2) ∨ (a.1 = b.2 ∧ a.2 = b.1)

theorem sameUndirectedPair_trans {α : Type*} {a b c : α × α}
    (h1 : sameUndirectedPair a b) (h2 : sameUndirectedPair b c) :
    sameUndirectedPair a c := by
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact Or.inl ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
  · exact Or.inr ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
  · exact Or.inr ⟨h1.1.trans h2.2, h1.2.trans h2.1⟩
  · exact Or.inl ⟨h1.1.trans h2.2, h1.2.trans h2.1⟩

theorem sameUndirectedPair_symm {α : Type*} {a b : α × α} (h : sameUndirectedPair a b) :
    sameUndirectedPair b a :=
  h.elim (fun h => Or.inl ⟨h.1.symm, h.2.symm⟩) (fun h => Or.inr ⟨h.2.symm, h.1.symm⟩)

theorem oddCirculant_cycle_slots_at_least {n r count : ℕ}
    (step : Fin (2*r) → ℕ) (size : Fin count → ℕ)
    (vertex : (c : Fin count) → Fin (size c) → Fin n)
    (hm : StrictMono step) (hs : ∀ i, 0 < step i ∧ 2 * step i < n)
    (hcover : ∀ e : Fin n × Fin (2*r), ∃ c, oddCirculantUsesEdge vertex c e.1 (circulantEnd step e)) :
    n * (2*r) ≤ ∑ c, size c := by
  classical
  let toPair (e : Fin n × Fin (2*r)) := (e.1, circulantEnd step e)
  have hc (e : Fin n × Fin (2*r)) :
      ∃ p, sameUndirectedPair (oddCirculantCyclePair vertex p) (toPair e) := by
    obtain ⟨c, a, b, hb, he⟩ := hcover e
    let j : Fin (size c) := ⟨(a.val + 1) % size c, Nat.mod_lt _ (by have := a.isLt; omega)⟩
    have hb' : b = j := Fin.ext hb
    rw [hb'] at he
    exact ⟨⟨c,a⟩, he⟩
  choose pick hPick using hc
  have hi : Function.Injective pick := by
    intro a b he
    apply circulantEdge_unique hm hs
    change sameUndirectedPair (toPair a) (toPair b)
    have hLeft := sameUndirectedPair_symm (hPick a)
    rw [he] at hLeft
    exact sameUndirectedPair_trans hLeft (hPick b)
  simpa only [Fintype.card_prod, Fintype.card_fin, Fintype.card_sigma] using
    Fintype.card_le_of_injective pick hi

theorem oddCirculant_lower_bound {n r k count : ℕ}
    (hr : 0 < r) (hn : Odd n) (step : Fin (2*r) → ℕ) (size : Fin count → ℕ)
    (vertex : (c : Fin count) → Fin (size c) → Fin n)
    (color : Fin count → Fin k)
    (hm : StrictMono step) (hs : ∀ i, 0 < step i ∧ 2 * step i < n)
    (hcover : ∀ e : Fin n × Fin (2*r), ∃ c, oddCirculantUsesEdge vertex c e.1 (circulantEnd step e))
    (heven : ∀ c, Even (size c)) (hinj : ∀ c, Function.Injective (vertex c))
    (hdis : ∀ c d, c ≠ d → color c = color d → ∀ a b, vertex c a ≠ vertex d b) :
    2*r + 1 ≤ k := by
  have hc := (oddCirculant_cycle_slots_at_least step size vertex hm hs hcover).trans
    (evenColour_capacity hn size vertex color heven hinj hdis)
  have hpos : 0 < n := by obtain ⟨a, ha⟩ := hn; omega
  by_contra! hk
  have hkle : k ≤ 2*r := by omega
  have hle := Nat.mul_le_mul_right (n-1) hkle
  have hlt := Nat.mul_lt_mul_of_pos_left (show n-1 < n by omega) (show 0 < 2*r by omega)
  rw [Nat.mul_comm n] at hc
  exact (not_le_of_gt hlt) (hc.trans hle)

#print axioms oddCirculant_lower_bound
