-- SPDX-License-Identifier: Apache-2.0

import OddCirculantLowerBound

def frozenCirculantLowerBound : Prop :=
  ∀ (r n : ℕ) (step : Fin (2 * r) → ℕ) (G : SimpleGraph (Fin n)),
    0 < r →
    Odd n →
    n ≠ 5 →
    StrictMono step →
    (∀ i, 0 < step i ∧ 2 * step i < n) →
    (∀ u v : Fin n, G.Adj u v ↔
      ∃ i : Fin (2 * r), (u.val + step i) % n = v.val ∨ (v.val + step i) % n = u.val) →
    G.Connected →
    let hasDecomposition : ℕ → Prop := fun k =>
      ∃ (count : ℕ) (length : Fin count → ℕ)
        (vertex : (c : Fin count) → Fin (length c) → Fin n) (color : Fin count → Fin k),
        let usesEdge : Fin count → Fin n → Fin n → Prop := fun c u v =>
          ∃ a b : Fin (length c),
            b.val = (a.val + 1) % length c ∧
              ((vertex c a = u ∧ vertex c b = v) ∨ (vertex c a = v ∧ vertex c b = u))
        (∀ c, 4 ≤ length c ∧ Even (length c) ∧ Function.Injective (vertex c)) ∧
          (∀ u v, G.Adj u v ↔ ∃ c, usesEdge c u v) ∧
          (∀ c d u v, usesEdge c u v → usesEdge d u v → c = d) ∧
          (∀ c d, c ≠ d → color c = color d →
            ∀ (a : Fin (length c)) (b : Fin (length d)), vertex c a ≠ vertex d b)
    ∀ k : ℕ, k < 2 * r + 1 → ¬ hasDecomposition k

theorem frozenCirculantLowerBound_checked : frozenCirculantLowerBound := by
  intro r n step G hr hn _ hm hs hadj _ _ k hk
  rintro ⟨count, size, verts, color, hcycle, hcover, _, hdis⟩
  have hf (e : Fin n × Fin (2 * r)) : ∃ c,
      oddCirculantUsesEdge verts c e.1 (circulantEnd step e) :=
    (hcover _ _).mp ((hadj _ _).mpr ⟨e.2, Or.inl rfl⟩)
  have h := oddCirculant_lower_bound hr hn step size verts color hm hs hf
    (fun c => (hcycle c).2.1) (fun c => (hcycle c).2.2) hdis
  omega

#print axioms frozenCirculantLowerBound_checked
