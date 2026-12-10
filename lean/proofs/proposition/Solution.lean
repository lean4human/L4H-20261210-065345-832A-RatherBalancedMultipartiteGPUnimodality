import Target

open RatherBalancedMultipartiteGP

private def A (r t k : ℕ) : ℕ := Nat.choose t k * r ^ k

private def B (r t k : ℕ) : ℕ := t * Nat.choose r k

private theorem coeff_eq (r t k : ℕ) (hk : 2 ≤ k) :
    coeff r t k = A r t k + B r t k := by
  simp [coeff, A, B, show k ≠ 0 by omega, show k ≠ 1 by omega]

private theorem A_step (r t k : ℕ) :
    (k + 1) * A r t (k + 1) = (r * (t - k)) * A r t k := by
  unfold A
  rw [pow_succ]
  calc
    (k + 1) * (t.choose (k + 1) * (r ^ k * r)) =
        (t.choose (k + 1) * (k + 1)) * r ^ k * r := by ring
    _ = (r * (t - k)) * (t.choose k * r ^ k) := by
      rw [Nat.choose_succ_right_eq]
      ring

private theorem B_step (r t k : ℕ) :
    (k + 1) * B r t (k + 1) = (r - k) * B r t k := by
  unfold B
  calc
    (k + 1) * (t * r.choose (k + 1)) = t * (r.choose (k + 1) * (k + 1)) := by ring
    _ = (r - k) * (t * r.choose k) := by
      rw [Nat.choose_succ_right_eq]
      ring

private theorem A_inc {r t k : ℕ} (h : k + 1 ≤ r * (t - k)) :
    A r t k ≤ A r t (k + 1) := by
  apply Nat.le_of_mul_le_mul_left (c := k + 1) _ (by omega)
  rw [A_step]
  exact Nat.mul_le_mul_right _ h

private theorem A_dec {r t k : ℕ} (h : r * (t - k) ≤ k + 1) :
    A r t (k + 1) ≤ A r t k := by
  apply Nat.le_of_mul_le_mul_left (c := k + 1) _ (by omega)
  rw [A_step]
  exact Nat.mul_le_mul_right _ h

private theorem B_inc {r t k : ℕ} (h : k + 1 ≤ r - k) :
    B r t k ≤ B r t (k + 1) := by
  apply Nat.le_of_mul_le_mul_left (c := k + 1) _ (by omega)
  rw [B_step]
  exact Nat.mul_le_mul_right _ h

private theorem B_dec {r t k : ℕ} (h : r - k ≤ k + 1) :
    B r t (k + 1) ≤ B r t k := by
  apply Nat.le_of_mul_le_mul_left (c := k + 1) _ (by omega)
  rw [B_step]
  exact Nat.mul_le_mul_right _ h

private theorem choose_ge_top (n k : ℕ) (hk : 0 < k) (hkn : k < n) :
    n ≤ n.choose k := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    rcases k with _ | k
    · omega
    by_cases h0 : k = 0
    · subst k
      simp
    by_cases h1 : k + 1 = n
    · rw [h1, Nat.choose_succ_self_right]
    · rw [Nat.choose_succ_succ']
      have hp : 0 < n.choose (k + 1) := Nat.choose_pos (by omega)
      have h := ih k (by omega) (by omega)
      omega

private theorem coeff_zero_le (r t : ℕ) (hr : 1 ≤ r) (ht : 2 ≤ t) :
    coeff r t 0 ≤ coeff r t 1 := by
  simp [coeff]
  exact Nat.mul_pos (by omega) (by omega)

private theorem coeff_one_le (r t : ℕ) (hr : 1 ≤ r) (ht : 2 ≤ t)
    (h : 3 ≤ t ∨ 2 ≤ r) : coeff r t 1 ≤ coeff r t 2 := by
  rw [coeff_eq r t 2 (by omega)]
  simp only [coeff, if_neg (by decide : (1 : ℕ) ≠ 0), if_pos rfl, A, B]
  by_cases ht3 : 3 ≤ t
  · have hchoose := choose_ge_top t 2 (by omega) (by omega)
    have hr2 : r ≤ r ^ 2 := by
      rw [pow_two]
      calc
        r = 1 * r := by simp
        _ ≤ r * r := Nat.mul_le_mul_right r hr
    exact (Nat.mul_le_mul hchoose hr2).trans (Nat.le_add_right _ _)
  · have ht2 : t = 2 := by omega
    subst t
    have hr' : 2 ≤ r := by omega
    simp only [Nat.choose_self, one_mul]
    have hmul := Nat.mul_le_mul_right r hr'
    rw [← pow_two] at hmul
    exact hmul.trans (Nat.le_add_right _ _)

private theorem tail_coeff {r t k : ℕ} (ht : 2 ≤ t) (hk : t < k) :
    coeff r t k = B r t k := by
  rw [coeff_eq r t k (by omega)]
  simp [A, Nat.choose_eq_zero_of_lt hk]

private theorem boundary_coeff {r t : ℕ} (ht : 2 ≤ t) :
    coeff r t t = r ^ t + B r t t := by
  rw [coeff_eq r t t ht]
  simp [A]

private theorem boundary_iff {r t : ℕ} (ht : 2 ≤ t) :
    coeff r t t ≤ coeff r t (t + 1) ↔
      r ^ t + t * r.choose t ≤ t * r.choose (t + 1) := by
  rw [boundary_coeff ht, tail_coeff ht (by omega)]
  rfl

private theorem large_prefix {r t k : ℕ} (hr : 2 * t ≤ r) (ht : 2 ≤ t) (hk : k < t) :
    coeff r t k ≤ coeff r t (k + 1) := by
  rcases k with _ | _ | k
  · exact coeff_zero_le r t (by omega) ht
  · exact coeff_one_le r t (by omega) ht (Or.inr (by omega))
  · rw [coeff_eq r t _ (by omega), coeff_eq r t _ (by omega)]
    have hmul : r ≤ r * (t - (k + 2)) := by
      calc
        r = r * 1 := by simp
        _ ≤ r * (t - (k + 2)) := Nat.mul_le_mul_left r (by omega)
    have ha : k + 2 + 1 ≤ r * (t - (k + 2)) := (by omega : k + 2 + 1 ≤ r).trans hmul
    have hb : k + 2 + 1 ≤ r - (k + 2) := by omega
    exact Nat.add_le_add (A_inc ha) (B_inc hb)

-- In the small-block regime the weighted summand dominates a possible loss
-- in the other summand whenever its own adjacent difference is positive.
private theorem dominates {r t k : ℕ} (ht : 4 ≤ t) (hk : 2 ≤ k) (hkt : k < t) :
    (k + 1) * B r t k ≤ A r t k := by
  unfold A B
  by_cases h2 : k = 2
  · subst k
    have hR := Nat.choose_succ_right_eq r 1
    have hT := Nat.choose_succ_right_eq t 1
    simp only [Nat.choose_one_right] at hR hT
    have h : 3 * (r * (r - 1)) ≤ (t - 1) * r ^ 2 := by
      calc
        3 * (r * (r - 1)) ≤ 3 * (r * r) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
        _ ≤ (t - 1) * r ^ 2 := by
          rw [pow_two]
          exact Nat.mul_le_mul_right _ (by omega)
    apply Nat.le_of_mul_le_mul_left (c := 2) _ (by decide)
    calc
      2 * (3 * (t * r.choose 2)) = t * (3 * (r.choose 2 * 2)) := by ring
      _ = t * (3 * (r * (r - 1))) := by rw [hR]
      _ ≤ t * ((t - 1) * r ^ 2) := Nat.mul_le_mul_left _ h
      _ = (t * (t - 1)) * r ^ 2 := by ring
      _ = 2 * (t.choose 2 * r ^ 2) := by rw [← hT]; ring
  · have hk3 : 3 ≤ k := by omega
    have hfac : k + 1 ≤ k.factorial := by
      rcases k with _ | k
      · omega
      rw [Nat.factorial_succ]
      have h2fac : 2 ≤ k.factorial := by
        exact (show 2 ≤ (2 : ℕ).factorial by decide).trans (Nat.factorial_le (by omega))
      calc
        k + 1 + 1 ≤ (k + 1) * 2 := by omega
        _ ≤ (k + 1) * k.factorial := Nat.mul_le_mul_left _ h2fac
    have hpow : (k + 1) * r.choose k ≤ r ^ k := by
      calc
        (k + 1) * r.choose k ≤ k.factorial * r.choose k := Nat.mul_le_mul_right _ hfac
        _ = r.descFactorial k := (Nat.descFactorial_eq_factorial_mul_choose _ _).symm
        _ ≤ r ^ k := Nat.descFactorial_le_pow _ _
    calc
      (k + 1) * (t * r.choose k) = t * ((k + 1) * r.choose k) := by ring
      _ ≤ t * r ^ k := Nat.mul_le_mul_left _ hpow
      _ ≤ t.choose k * r ^ k := Nat.mul_le_mul_right _ (choose_ge_top t k (by omega) hkt)

private theorem strict_A_controls {r t k : ℕ} (ht : 4 ≤ t) (hk : 2 ≤ k)
    (h : k + 1 < r * (t - k)) :
    coeff r t k ≤ coeff r t (k + 1) := by
  have hkt : k < t := by
    by_contra! hn
    rw [Nat.sub_eq_zero_of_le hn, mul_zero] at h
    omega
  rw [coeff_eq r t k hk, coeff_eq r t (k + 1) (by omega)]
  have hmul : (k + 1) * (A r t k + B r t k) ≤ (k + 1) * A r t (k + 1) := by
    calc
      (k + 1) * (A r t k + B r t k) =
          (k + 1) * A r t k + (k + 1) * B r t k := by ring
      _ ≤ (k + 1) * A r t k + A r t k := Nat.add_le_add_left (dominates ht hk hkt) _
      _ = (k + 2) * A r t k := by ring
      _ ≤ (r * (t - k)) * A r t k := Nat.mul_le_mul_right _ (by omega)
      _ = (k + 1) * A r t (k + 1) := (A_step r t k).symm
  exact (Nat.le_of_mul_le_mul_left hmul (by omega)).trans (Nat.le_add_right _ _)

private theorem small_dec {r t k : ℕ} (hr : r < 2 * t) (hk : 2 ≤ k)
    (h : r * (t - k) ≤ k + 1) :
    coeff r t (k + 1) ≤ coeff r t k := by
  have hb : r - k ≤ k + 1 := by
    by_cases hkt : k < t
    · have hm : r ≤ r * (t - k) := by
        calc
          r = r * 1 := by simp
          _ ≤ r * (t - k) := Nat.mul_le_mul_left _ (by omega)
      omega
    · omega
  rw [coeff_eq r t k hk, coeff_eq r t (k + 1) (by omega)]
  exact Nat.add_le_add (A_dec h) (B_dec hb)

private theorem small_unimodal {r t : ℕ} (hr : 1 ≤ r) (ht : 4 ≤ t) (hrt : r < 2 * t) :
    IsUnimodal r t := by
  have e : ∃ m : ℕ, r * (t - m) ≤ m + 1 := ⟨t, by simp⟩
  let m := Nat.find e
  have hm : r * (t - m) ≤ m + 1 := Nat.find_spec e
  have hmt : m ≤ t := Nat.find_min' e (by simp)
  have hm2 : 2 ≤ m := by
    have hmul : t - m ≤ r * (t - m) := by
      calc
        t - m = 1 * (t - m) := by simp
        _ ≤ r * (t - m) := Nat.mul_le_mul_right _ hr
    omega
  refine ⟨m, hmt.trans (le_max_right _ _), ?_, ?_⟩
  · intro k hk
    rcases k with _ | _ | k
    · exact coeff_zero_le r t hr (by omega)
    · exact coeff_one_le r t hr (by omega) (Or.inl (by omega))
    · apply strict_A_controls ht (by omega)
      by_contra! h
      have hle : m ≤ k + 2 := Nat.find_min' e h
      omega
  · intro k hmk _
    apply small_dec hrt (by omega)
    exact (Nat.mul_le_mul_left r (by omega : t - k ≤ t - m)).trans (hm.trans (by omega))

private theorem tiny_unimodal {r t : ℕ} (hr : 1 ≤ r) (ht : 2 ≤ t) (ht4 : t < 4)
    (hrt : r < 2 * t) : IsUnimodal r t := by
  interval_cases t <;> interval_cases r
  all_goals
    first
    | refine ⟨1, by decide, ?_, ?_⟩
      · intro k hk; interval_cases k <;> decide
      · intro k hk1 hk2; norm_num at hk2; interval_cases k <;> decide
    | refine ⟨2, by decide, ?_, ?_⟩
      · intro k hk; interval_cases k <;> decide
      · intro k hk1 hk2; norm_num at hk2; interval_cases k <;> decide
    | refine ⟨3, by decide, ?_, ?_⟩
      · intro k hk; interval_cases k <;> decide
      · intro k hk1 hk2; norm_num at hk2; interval_cases k <;> decide

private theorem large_unimodal {r t : ℕ} (ht : 2 ≤ t) (hr : 2 * t ≤ r)
    (h : r ≤ 2 * t + 3 ∨ coeff r t t ≤ coeff r t (t + 1)) :
    IsUnimodal r t := by
  have hmax : max r t = r := max_eq_left (by omega)
  by_cases hsmall : r ≤ 2 * t + 3
  · by_cases hboundary : coeff r t t ≤ coeff r t (t + 1)
    · refine ⟨t + 1, by omega, ?_, ?_⟩
      · intro k hk
        by_cases hkt : k < t
        · exact large_prefix hr ht hkt
        · have heq : k = t := by omega
          simpa [heq] using hboundary
      · intro k hk _
        rw [tail_coeff ht (by omega), tail_coeff ht (by omega)]
        exact B_dec (by omega)
    · refine ⟨t, by omega, ?_, ?_⟩
      · intro k hk
        exact large_prefix hr ht hk
      · intro k hk _
        by_cases hkt : k = t
        · subst k
          exact le_of_not_ge hboundary
        · rw [tail_coeff ht (by omega), tail_coeff ht (by omega)]
          exact B_dec (by omega)
  · have hboundary := h.resolve_left hsmall
    refine ⟨r / 2, by omega, ?_, ?_⟩
    · intro k hk
      by_cases hkt : k < t
      · exact large_prefix hr ht hkt
      · by_cases heq : k = t
        · subst k
          exact hboundary
        · rw [tail_coeff ht (by omega), tail_coeff ht (by omega)]
          exact B_inc (by omega)
    · intro k hk _
      rw [tail_coeff ht (by omega), tail_coeff ht (by omega)]
      exact B_dec (by omega)

private theorem large_necessary {r t : ℕ} (ht : 2 ≤ t) (hr : 2 * t + 3 < r)
    (h : IsUnimodal r t) : coeff r t t ≤ coeff r t (t + 1) := by
  have hstrict : coeff r t (t + 1) < coeff r t (t + 2) := by
    rw [tail_coeff ht (by omega), tail_coeff ht (by omega)]
    have hpos : 0 < B r t (t + 1) := Nat.mul_pos (by omega) (Nat.choose_pos (by omega))
    have hmul : (t + 2) * B r t (t + 1) < (t + 2) * B r t (t + 2) := by
      rw [show t + 2 = t + 1 + 1 by omega, B_step]
      exact Nat.mul_lt_mul_of_pos_right (by omega) hpos
    exact Nat.lt_of_mul_lt_mul_left hmul
  obtain ⟨m, hm, hinc, hdec⟩ := h
  have hm' : t + 1 < m := by
    by_contra! hn
    exact (not_lt_of_ge (hdec (t + 1) hn (by omega))) hstrict
  exact hinc t (by omega)

theorem wishpool_solution : wishpool_target_prop := by
  intro r t hr ht
  rw [← boundary_iff ht]
  constructor
  · intro h
    by_cases hs : r ≤ 2 * t + 3
    · exact Or.inl hs
    · exact Or.inr (large_necessary ht (by omega) h)
  · intro h
    by_cases hrt : 2 * t ≤ r
    · exact large_unimodal ht hrt h
    · by_cases ht4 : 4 ≤ t
      · exact small_unimodal hr ht4 (by omega)
      · exact tiny_unimodal hr ht (by omega) (by omega)
