import SmallOrderChecks

namespace DegreeEight

theorem pairThresholdCases (a b c d e f : Bool) :
    (a && f || b && e || c && d) = true ∨
    (!d && !e && !f || !b && !c && !f || !a && !c && !e || !a && !b && !d) = true ∨
    (!a && !b && !c || !a && !d && !e || !b && !d && !f || !c && !e && !f) = true := by
  revert a b c d e f
  decide +kernel

theorem pairOrSmallOrders (a b c d : ℕ) :
    (17 ≤ a.lcm b ∧ 17 ≤ c.lcm d) ∨
    (17 ≤ a.lcm c ∧ 17 ≤ b.lcm d) ∨
    (17 ≤ a.lcm d ∧ 17 ≤ b.lcm c) ∨
    (b.lcm c < 17 ∧ b.lcm d < 17 ∧ c.lcm d < 17) ∨
    (a.lcm c < 17 ∧ a.lcm d < 17 ∧ c.lcm d < 17) ∨
    (a.lcm b < 17 ∧ a.lcm d < 17 ∧ b.lcm d < 17) ∨
    (a.lcm b < 17 ∧ a.lcm c < 17 ∧ b.lcm c < 17) ∨
    (a.lcm b < 17 ∧ a.lcm c < 17 ∧ a.lcm d < 17) ∨
    (a.lcm b < 17 ∧ b.lcm c < 17 ∧ b.lcm d < 17) ∨
    (a.lcm c < 17 ∧ b.lcm c < 17 ∧ c.lcm d < 17) ∨
    (a.lcm d < 17 ∧ b.lcm d < 17 ∧ c.lcm d < 17) := by
  have h := pairThresholdCases (decide (17 ≤ a.lcm b)) (decide (17 ≤ a.lcm c))
    (decide (17 ≤ a.lcm d)) (decide (17 ≤ b.lcm c)) (decide (17 ≤ b.lcm d))
    (decide (17 ≤ c.lcm d))
  simpa only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_false_iff_not, not_le, and_assoc, or_assoc] using h

theorem mem_smallOrders {m : ℕ} (hodd : Odd m) (hmin : 1 < m) (hmax : m < 17) :
    m ∈ smallOrders := by
  rcases hodd with ⟨t, ht⟩
  simp [smallOrders]
  omega


theorem smallPairOrder {n a b : ℕ} (hn : Odd n) (ha : 1 < a)
    (haDvd : a ∣ n) (hbDvd : b ∣ n) (hab : a.lcm b < 17) :
    a ∈ smallOrders ∧ a.lcm b ≤ 15 := by
  have hodd := hn.of_dvd_nat (Nat.lcm_dvd haDvd hbDvd)
  have hpos : 0 < a.lcm b := by
    rcases hodd with ⟨t, ht⟩
    omega
  refine ⟨mem_smallOrders (hn.of_dvd_nat haDvd) ha
    ((Nat.le_of_dvd hpos (Nat.dvd_lcm_left _ _)).trans_lt hab), ?_⟩
  rcases hodd with ⟨t, ht⟩
  omega

theorem noIsolatedLargeOrder {n a b c d : ℕ}
    (hn : Odd n) (hlarge : 77 ≤ n)
    (ha : 1 < a) (hb : 1 < b) (hc : 1 < c) (hd : 1 < d)
    (haDvd : a ∣ n) (hbDvd : b ∣ n) (hcDvd : c ∣ n) (hdDvd : d ∣ n)
    (hjoin : ((a.lcm b).lcm c).lcm d = n)
    (hda : d.lcm a < 17) (hdb : d.lcm b < 17) (hdc : d.lcm c < 17) : False := by
  have hpair {m : ℕ} (hm : 1 < m) (hmDvd : m ∣ n) (h : d.lcm m < 17) :
      m ∈ smallOrders ∧ d.lcm m ≤ 15 := by
    rw [Nat.lcm_comm d m] at h ⊢
    exact smallPairOrder hn hm hmDvd hdDvd h
  obtain ⟨ha', hda'⟩ := hpair ha haDvd hda
  obtain ⟨hb', hdb'⟩ := hpair hb hbDvd hdb
  obtain ⟨hc', hdc'⟩ := hpair hc hcDvd hdc
  have hd' := (smallPairOrder hn hd hdDvd haDvd hda).1
  have hresult := List.all_eq_true.mp
    (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp smallTriangleCheck a ha') b hb') c hc') d hd'
  simp [hda', hdb', hdc', hjoin] at hresult
  omega

theorem chooseSmallPair {n a b c : ℕ}
    (hn : Odd n) (ha : 1 < a) (hb : 1 < b) (hc : 1 < c)
    (haDvd : a ∣ n) (hbDvd : b ∣ n) (hcDvd : c ∣ n)
    (hab : a.lcm b < 17) (hac : a.lcm c < 17) (hbc : b.lcm c < 17)
    (hthree : [a, b, c].count 3 ≤ 1) (hfive : [a, b, c].count 5 ≤ 2) :
    (7 ≤ a.lcm b ∧ a.lcm b ≤ 15 ∧ (a.lcm b).lcm c = a.lcm b ∧ a.lcm b ≤ 3 * c) ∨
    (7 ≤ a.lcm c ∧ a.lcm c ≤ 15 ∧ (a.lcm c).lcm b = a.lcm c ∧ a.lcm c ≤ 3 * b) ∨
    (7 ≤ b.lcm c ∧ b.lcm c ≤ 15 ∧ (b.lcm c).lcm a = b.lcm c ∧ b.lcm c ≤ 3 * a) := by
  obtain ⟨ha', hab'⟩ := smallPairOrder hn ha haDvd hbDvd hab
  obtain ⟨hb', hbc'⟩ := smallPairOrder hn hb hbDvd hcDvd hbc
  obtain ⟨hc', hac'⟩ :=
    smallPairOrder hn hc hcDvd haDvd (by simpa only [Nat.lcm_comm c a] using hac)
  rw [Nat.lcm_comm c a] at hac'
  have hresult := List.all_eq_true.mp
    (List.all_eq_true.mp (List.all_eq_true.mp smallTripleCheck a ha') b hb') c hc'
  simpa [smallTriple, hab', hac', hbc', hthree, hfive, validComplement, or_assoc] using hresult

def goodPair (a b : ℕ) : Prop := 17 ≤ a.lcm b

def smallPair (a b c : ℕ) : Prop :=
  7 ≤ a.lcm b ∧ a.lcm b ≤ 15 ∧ (a.lcm b).lcm c = a.lcm b ∧ a.lcm b ≤ 3 * c

def goodTriple (a b c : ℕ) : Prop := smallPair a b c ∨ smallPair a c b ∨ smallPair b c a

theorem largeOrderSplit {n a b c d : ℕ}
    (hn : Odd n) (hlarge : 77 ≤ n)
    (ha : 1 < a) (hb : 1 < b) (hc : 1 < c) (hd : 1 < d)
    (haDvd : a ∣ n) (hbDvd : b ∣ n) (hcDvd : c ∣ n) (hdDvd : d ∣ n)
    (hjoin : ((a.lcm b).lcm c).lcm d = n)
    (hthree : [a, b, c, d].count 3 ≤ 1) (hfive : [a, b, c, d].count 5 ≤ 2) :
    (goodPair a b ∧ goodPair c d) ∨ (goodPair a c ∧ goodPair b d) ∨
    (goodPair a d ∧ goodPair b c) ∨ goodTriple b c d ∨ goodTriple a c d ∨
    goodTriple a b d ∨ goodTriple a b c := by
  have fromTriple {i j k : ℕ} (hsub : [i, j, k].Sublist [a, b, c, d])
      (hi : 1 < i) (hj : 1 < j) (hk : 1 < k) (hiDvd : i ∣ n) (hjDvd : j ∣ n) (hkDvd : k ∣ n)
      (hij : i.lcm j < 17) (hik : i.lcm k < 17) (hjk : j.lcm k < 17) :
      goodTriple i j k :=
    chooseSmallPair hn hi hj hk hiDvd hjDvd hkDvd hij hik hjk
      ((hsub.count_le 3).trans hthree) ((hsub.count_le 5).trans hfive)
  have dropA : [b, c, d].Sublist [a, b, c, d] := List.sublist_cons_self _ _
  have dropB : [a, c, d].Sublist [a, b, c, d] := (List.sublist_cons_self b _).cons_cons a
  have dropC : [a, b, d].Sublist [a, b, c, d] := ((List.sublist_cons_self c _).cons_cons b).cons_cons a
  have dropD : [a, b, c].Sublist [a, b, c, d] := by simp
  rcases pairOrSmallOrders a b c d with
      h | h | h | ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩ |
      ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (fromTriple dropA hb hc hd hbDvd hcDvd hdDvd h₁ h₂ h₃))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (fromTriple dropB ha hc hd haDvd hcDvd hdDvd h₁ h₂ h₃)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (fromTriple dropC ha hb hd haDvd hbDvd hdDvd h₁ h₂ h₃))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (fromTriple dropD ha hb hc haDvd hbDvd hcDvd h₁ h₂ h₃))))))
  · exact (noIsolatedLargeOrder hn hlarge hb hc hd ha hbDvd hcDvd hdDvd haDvd
      (by rw [← hjoin]; ac_rfl) h₁ h₂ h₃).elim
  · exact (noIsolatedLargeOrder hn hlarge ha hc hd hb haDvd hcDvd hdDvd hbDvd
      (by rw [← hjoin]; ac_rfl) (by simpa only [Nat.lcm_comm b a] using h₁) h₂ h₃).elim
  · exact (noIsolatedLargeOrder hn hlarge ha hb hd hc haDvd hbDvd hdDvd hcDvd
      (by rw [← hjoin]; ac_rfl) (by simpa only [Nat.lcm_comm c a] using h₁)
      (by simpa only [Nat.lcm_comm c b] using h₂) h₃).elim
  · exact (noIsolatedLargeOrder hn hlarge ha hb hc hd haDvd hbDvd hcDvd hdDvd hjoin
      (by simpa only [Nat.lcm_comm d a] using h₁)
      (by simpa only [Nat.lcm_comm d b] using h₂)
      (by simpa only [Nat.lcm_comm d c] using h₃)).elim

end DegreeEight
