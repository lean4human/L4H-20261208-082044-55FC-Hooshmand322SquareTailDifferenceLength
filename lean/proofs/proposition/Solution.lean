import Target

private theorem difference_neg_mem {A : Set ℤ} {z : ℤ}
    (hz : z ∈ integerDifference A) : -z ∈ integerDifference A := by
  rcases hz with ⟨a, ha, b, hb, hab⟩
  exact ⟨b, hb, a, ha, by omega⟩

private theorem positive_square_difference (n₀ : ℕ) {z : ℤ} (hz : 0 < z) :
    z ∈ integerDifference (squareTail n₀) ↔
      (z % 2 = 1 ∧ 2 * (n₀ : ℤ) + 1 ≤ z) ∨
      (z % 4 = 0 ∧ 4 * ((n₀ : ℤ) + 1) ≤ z) := by
  have hn₀ : (0 : ℤ) ≤ n₀ := Int.natCast_nonneg n₀
  constructor
  · rintro ⟨_, ⟨n, hn, rfl⟩, _, ⟨m, hm, rfl⟩, hz_eq⟩
    have hn_nonneg : 0 ≤ n := hn₀.trans hn
    have hm_nonneg : 0 ≤ m := hn₀.trans hm
    have hmn : m < n := by
      by_contra! hnm
      have hsq := mul_self_le_mul_self hn_nonneg hnm
      nlinarith only [hsq, hz_eq, hz]
    let d := n - m
    have hd : 1 ≤ d := by dsimp [d]; omega
    have hfactor : z = d * (2 * m + d) := by dsimp [d]; rw [← hz_eq]; ring
    have hlower : 2 * m + d ≤ z := by
      calc
        2 * m + d = 1 * (2 * m + d) := by ring
        _ ≤ d * (2 * m + d) := mul_le_mul_of_nonneg_right hd (by omega)
        _ = z := hfactor.symm
    by_cases heven : d % 2 = 0
    · let q := d / 2
      have hq : d = 2 * q := by dsimp [q]; omega
      have hmultiple : z = 4 * (q * (m + q)) := by rw [hfactor, hq]; ring
      have hfour : 4 * (m + 1) ≤ z := by
        have hq_pos : 1 ≤ q := by omega
        have hmul := mul_le_mul hq_pos (show m + 1 ≤ m + q by omega)
          (show 0 ≤ m + 1 by omega) (show 0 ≤ q by omega)
        rw [hmultiple]
        linarith only [hmul]
      exact Or.inr ⟨by omega, by omega⟩
    · let q := d / 2
      let r := (2 * m + d) / 2
      have hq : d = 2 * q + 1 := by dsimp [q]; omega
      have hr : 2 * m + d = 2 * r + 1 := by dsimp [r]; omega
      have hodd : z = 2 * (2 * q * r + q + r) + 1 := by rw [hfactor, hr, hq]; ring
      exact Or.inl ⟨by omega, by omega⟩
  · rintro (⟨hmod, hlarge⟩ | ⟨hmod, hlarge⟩)
    · let m := z / 2
      have hm : (n₀ : ℤ) ≤ m := by dsimp [m]; omega
      have h₁ : z = 2 * m + 1 := by dsimp [m]; omega
      refine ⟨(m + 1) ^ 2, ⟨m + 1, by omega, rfl⟩, m ^ 2, ⟨m, hm, rfl⟩, ?_⟩
      rw [h₁]
      ring
    · let m := z / 4 - 1
      have hm : (n₀ : ℤ) ≤ m := by dsimp [m]; omega
      have h₁ : z = 4 * (m + 1) := by dsimp [m]; omega
      refine ⟨(m + 2) ^ 2, ⟨m + 2, by omega, rfl⟩, m ^ 2, ⟨m, hm, rfl⟩, ?_⟩
      rw [h₁]
      ring

private theorem square_difference (n₀ : ℕ) (z : ℤ) :
    z ∈ integerDifference (squareTail n₀) ↔ z = 0 ∨
      (z % 2 = 1 ∧ 2 * (n₀ : ℤ) + 1 ≤ |z|) ∨
      (z % 4 = 0 ∧ 4 * ((n₀ : ℤ) + 1) ≤ |z|) := by
  rcases lt_trichotomy z 0 with hneg | rfl | hpos
  · have hsym : z ∈ integerDifference (squareTail n₀) ↔
        -z ∈ integerDifference (squareTail n₀) :=
      ⟨difference_neg_mem, fun h ↦ by simpa using difference_neg_mem h⟩
    rw [hsym, positive_square_difference n₀ (neg_pos.mpr hneg),
      abs_of_neg hneg, or_iff_right (ne_of_lt hneg)]
    have hparity : (-z) % 2 = 1 ↔ z % 2 = 1 := by omega
    have hdiv : (-z) % 4 = 0 ↔ z % 4 = 0 := by omega
    rw [hparity, hdiv]
  · simp only [true_or, iff_true]
    exact ⟨(n₀ : ℤ) ^ 2, ⟨n₀, le_rfl, rfl⟩, (n₀ : ℤ) ^ 2, ⟨n₀, le_rfl, rfl⟩, sub_self _⟩
  · rw [positive_square_difference n₀ hpos, abs_of_pos hpos, or_iff_right (ne_of_gt hpos)]

private theorem second_difference (n₀ : ℕ) :
    iteratedDifference (squareTail n₀) 2 = Set.univ := by
  apply Set.eq_univ_of_forall
  intro z
  have hn₀ : (0 : ℤ) ≤ n₀ := Int.natCast_nonneg n₀
  have hz := neg_abs_le z
  let B := 4 * ((n₀ : ℤ) + 1 + |z|)
  have hB : B = 4 * ((n₀ : ℤ) + 1 + |z|) := rfl
  have hb : 4 * ((n₀ : ℤ) + 1) ≤ B := by have := abs_nonneg z; omega
  have hzb : 2 * (n₀ : ℤ) + 1 ≤ z + B := by have := abs_nonneg z; omega
  change z ∈ integerDifference (integerDifference (squareTail n₀))
  by_cases heven : z % 2 = 0
  · refine ⟨z + B + 1, (square_difference n₀ _).2 ?_,
      B + 1, (square_difference n₀ _).2 ?_, by omega⟩
    · have habs := le_abs_self (z + B + 1)
      exact Or.inr (Or.inl ⟨by omega, by omega⟩)
    · have habs := le_abs_self (B + 1)
      exact Or.inr (Or.inl ⟨by omega, by omega⟩)
  · refine ⟨z + B, (square_difference n₀ _).2 ?_,
      B, (square_difference n₀ _).2 ?_, by omega⟩
    · have habs := le_abs_self (z + B)
      exact Or.inr (Or.inl ⟨by omega, by omega⟩)
    · have habs := le_abs_self B
      exact Or.inr (Or.inr ⟨by omega, by omega⟩)

theorem wishpool_solution : wishpool_target_prop := by
  intro n₀
  have hfirst : iteratedDifference (squareTail n₀) 1 =
      {z | z = 0 ∨
        (z % 2 = 1 ∧ 2 * (n₀ : ℤ) + 1 ≤ |z|) ∨
        (z % 4 = 0 ∧ 4 * ((n₀ : ℤ) + 1) ≤ |z|)} := Set.ext (square_difference n₀)
  have hfull : ∀ k : ℕ, 2 ≤ k → iteratedDifference (squareTail n₀) k = Set.univ := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact second_difference n₀
    | succ k hk ih =>
      rw [iteratedDifference, ih]
      exact Set.eq_univ_of_forall (fun z ↦ ⟨z, Set.mem_univ _, 0, Set.mem_univ _, sub_zero _⟩)
  refine ⟨rfl, hfirst, hfull, ?_, ?_⟩
  · exact Set.eq_univ_of_forall (fun z ↦ Set.mem_iUnion.mpr
      ⟨1, by rw [show 1 + 1 = 2 by decide, second_difference n₀]; exact Set.mem_univ z⟩)
  · constructor
    · change iteratedDifference (squareTail n₀) 2 = iteratedDifference (squareTail n₀) 3
      rw [hfull 2 (by decide), hfull 3 (by decide)]
    · intro k hk
      change iteratedDifference (squareTail n₀) k = iteratedDifference (squareTail n₀) (k + 1) at hk
      by_contra! hlt
      have hk_small : k = 0 ∨ k = 1 := by omega
      rcases hk_small with rfl | rfl
      · let z : ℤ := -(2 * (n₀ : ℤ) + 1)
        have hz : z < 0 := by
          have hn₀ : (0 : ℤ) ≤ n₀ := Int.natCast_nonneg n₀
          dsimp [z]
          omega
        have hmem : z ∈ iteratedDifference (squareTail n₀) 1 := by
          apply (square_difference n₀ _).2
          rw [abs_of_neg hz]
          exact Or.inr (Or.inl ⟨by dsimp [z]; omega, by dsimp [z]; omega⟩)
        rw [← hk] at hmem
        obtain ⟨n, _, hzn⟩ := hmem
        exact (not_lt_of_ge (hzn ▸ sq_nonneg n)) hz
      · have hmem : (2 : ℤ) ∈ iteratedDifference (squareTail n₀) 2 := by
          rw [second_difference n₀]
          exact Set.mem_univ 2
        rw [← hk, hfirst] at hmem
        change (2 : ℤ) = 0 ∨
          (2 % 2 = 1 ∧ 2 * (n₀ : ℤ) + 1 ≤ |(2 : ℤ)|) ∨
          (2 % 4 = 0 ∧ 4 * ((n₀ : ℤ) + 1) ≤ |(2 : ℤ)|) at hmem
        norm_num at hmem
