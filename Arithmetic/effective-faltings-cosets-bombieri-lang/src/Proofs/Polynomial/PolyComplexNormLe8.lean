module
public import Proofs.NumberField.NumberFieldPolyRingHom11

@[expose] public section

namespace AuxNs3019.AuxNs1893

open Polynomial aux_sym_5167.V.aux_sym_7037

private theorem aux_le_lem_5976 {K c m n : ℕ} (hK : 2 ≤ K) (hmn : m ≤ n) (hc : c ≤ 2 ^ (n - m)) :
    c * K ^ m ≤ K ^ n := by
  rw [← Nat.sub_add_cancel hmn, pow_add]
  exact Nat.mul_le_mul_right _ (hc.trans (Nat.pow_le_pow_left hK _))

private theorem aux_lem_18719 {K : ℕ} (hK : 1 ≤ K) (e : ℕ) : AuxNs4904 (K ^ e) 0 :=
  ⟨by simp, by simpa using Nat.one_le_pow e K hK⟩

private theorem aux_lem_7675 {g : ℕ} {q : ℚ} (h : AuxNs4904 g q) : AuxNs4904 g |q| := by
  rcases abs_choice q with hq | hq <;> rw [hq]
  exacts [h, h.aux_sym_191]

private theorem card_sum_mem_of_finset_lem_2 {ι : Type*} {K a : ℕ} (hK : 2 ≤ K) (s : Finset ι) {f : ι → ℚ}
    (hf : ∀ i ∈ s, AuxNs4904 (K ^ a) (f i)) :
    AuxNs4904 (K ^ ((a + 1) * s.card)) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [AuxNs4904]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi]
    refine ((hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))).mono ?_
    calc 2 * K ^ a * K ^ ((a + 1) * s.card) ≤ K * K ^ a * K ^ ((a + 1) * s.card) := by gcongr
      _ = K ^ ((a + 1) * (s.card + 1)) := by ring

private theorem coeff_of_poly_lem_14 {K a b n e : ℕ} (hK : 2 ≤ K) {p q : ℚ[X]}
    (hp : ∀ k, AuxNs4904 (K ^ a) (p.coeff k)) (hq : ∀ k, AuxNs4904 (K ^ b) (q.coeff k))
    (hn : p.natDegree + q.natDegree ≤ n) (he : (a + b + 1) * (n + 1) ≤ e) (k : ℕ) :
    AuxNs4904 (K ^ e) ((p * q).coeff k) := by
  by_cases hk : k ≤ n
  · rw [coeff_mul]
    have hs := card_sum_mem_of_finset_lem_2 (a := a + b) hK (Finset.HasAntidiagonal.antidiagonal k)
      (f := fun x => p.coeff x.1 * q.coeff x.2)
      fun x _ => by simpa [pow_add] using (hp x.1).mul (hq x.2)
    rw [Finset.Nat.card_antidiagonal] at hs
    exact hs.mono (Nat.pow_le_pow_right (by omega)
      ((Nat.mul_le_mul_left _ (by omega)).trans he))
  · rw [coeff_eq_zero_of_natDegree_lt (natDegree_mul_le.trans_lt (by omega))]
    exact aux_lem_18719 (by omega) e

private def auxDef_1493 (q₀ q₁ : ℚ) : ℚ × ℚ :=
  ((q₀ ^ 2 - q₁ ^ 2 + 1) / 2, q₀ ^ 2 - ((q₀ ^ 2 - q₁ ^ 2 + 1) / 2) ^ 2)

private theorem eq_of_complex_norm_lem_29 {u : ℂ} {q₀ q₁ : ℚ} (h₀ : ‖u‖ = q₀) (h₁ : ‖u - 1‖ = q₁) :
    ((auxDef_1493 q₀ q₁).1 : ℝ) = u.re ∧ ((auxDef_1493 q₀ q₁).2 : ℝ) = u.im ^ 2 := by
  have e₀ := Complex.sq_norm u
  have e₁ := Complex.sq_norm (u - 1)
  rw [h₀, Complex.normSq_apply] at e₀
  rw [h₁, Complex.normSq_apply] at e₁
  simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero] at e₁
  have aux_sym_8919 : ((q₀ : ℝ) ^ 2 - (q₁ : ℝ) ^ 2 + 1) / 2 = u.re := by linear_combination (e₀ - e₁) / 2
  simp only [auxDef_1493]
  push_cast
  exact ⟨aux_sym_8919, by linear_combination e₀ - (((q₀ : ℝ) ^ 2 - (q₁ : ℝ) ^ 2 + 1) / 2 + u.re) * aux_sym_8919⟩

private theorem aux_lem_19485 {K : ℕ} (hK : 2 ≤ K) {q₀ q₁ : ℚ} (h₀ : AuxNs4904 K q₀)
    (h₁ : AuxNs4904 K q₁) :
    AuxNs4904 (K ^ 8) (auxDef_1493 q₀ q₁).1 ∧ AuxNs4904 (K ^ 19) (auxDef_1493 q₀ q₁).2 := by
  have two : AuxNs4904 2 (2 : ℚ) := ⟨by norm_num, by norm_num⟩
  have one : AuxNs4904 1 (1 : ℚ) := ⟨by norm_num, by norm_num⟩
  have ha : AuxNs4904 (K ^ 8) ((q₀ ^ 2 - q₁ ^ 2 + 1) / 2) :=
    ((((h₀.pow 2).aux_sym_60 (h₁.pow 2)).add one).aux_decl_448 two).mono <| by
      calc 2 * (2 * K ^ 2 * K ^ 2) * 1 * 2 = 8 * K ^ 4 := by ring
        _ ≤ K ^ 8 := aux_le_lem_5976 hK (by norm_num) (by norm_num)
  refine ⟨ha, ((h₀.pow 2).aux_sym_60 (ha.pow 2)).mono ?_⟩
  calc 2 * K ^ 2 * (K ^ 8) ^ 2 = 2 * K ^ 18 := by ring
    _ ≤ K ^ 19 := aux_le_lem_5976 hK (by norm_num) (by     norm_num)

private noncomputable def polyDef_159 (p : ℚ × ℚ) : ℚ[X] := (X - C p.1) ^ 2 + C p.2

private theorem aux_sym_6665 (p : ℚ × ℚ) : (polyDef_159 p).Monic := by
  unfold polyDef_159
  monicity!

private theorem poly_eq_lem_169 (p : ℚ × ℚ) : (polyDef_159 p).natDegree = 2 := by
  unfold polyDef_159
  compute_degree!

private theorem aux_sym_5916 {p : ℚ × ℚ} (hp : 0 < p.2) :
    Irreducible (polyDef_159 p) := by
  refine irreducible_of_degree_le_three_of_not_isRoot (by simp [poly_eq_lem_169]) ?_
  intro x hx
  have : (x - p.1) ^ 2 + p.2 = 0 := by simpa [polyDef_159] using hx
  nlinarith [sq_nonneg (x - p.1)]

private theorem aux_sym_6962 : Function.Injective polyDef_159 := by
  intro p q h
  have hp := congrArg (eval p.1) h
  have hq := congrArg (eval q.1) h
  simp only [polyDef_159, eval_add, eval_pow, eval_sub, eval_X, eval_C] at hp hq
  have h₁ : (p.1 - q.1) ^ 2 = 0 := by linear_combination (hq - hp) / 2
  exact Prod.ext (sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h₁))
    (by linear_combination hp + h₁)

private theorem coeff_lem_36 {K : ℕ} (hK : 2 ≤ K) {p : ℚ × ℚ}
    (ha : AuxNs4904 (K ^ 8) p.1) (hc : AuxNs4904 (K ^ 19) p.2) (k : ℕ) :
    AuxNs4904 (K ^ 36) ((polyDef_159 p).coeff k) := by
  obtain ⟨d, hd⟩ : ∃ d, d = p.1 ^ 2 + p.2 := ⟨_, rfl⟩
  have h : polyDef_159 p = X ^ 2 + C (-(2 * p.1)) * X + C d := by
    simp only [polyDef_159, hd, map_add, map_neg, map_mul, map_pow, map_ofNat]
    ring
  have h1 : 1 ≤ K ^ 36 := Nat.one_le_pow _ _ (by omega)
  have two : AuxNs4904 2 (2 : ℚ) := ⟨by norm_num, by norm_num⟩
  rcases k with _ | _ | _ | k <;> simp only [h, coeff_add, coeff_X_pow, coeff_C_mul_X, coeff_C]
    <;> norm_num
  · rw [hd]
    refine ((ha.pow 2).add hc).mono ?_
    calc 2 * (K ^ 8) ^ 2 * K ^ 19 = 2 * K ^ 35 := by ring
      _ ≤ K ^ 36 := aux_le_lem_5976 hK (by norm_num) (by      norm_num)
  · exact (two.mul ha).aux_sym_191.mono (aux_le_lem_5976 hK (by norm_num) (by norm_num))
  · exact ⟨by simpa using h1, by simpa using h1⟩
  · exact aux_lem_18719 (by omega) 36

private theorem complex_finset_mem_lem_4 {z z₀ : ℂ} (aux_sym_8919 : z.re = z₀.re)
    (aux_sym_6739 : z.im ^ 2 = z₀.im ^ 2) : z ∈ ({z₀, (starRingEnd ℂ) z₀} : Finset ℂ) := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 aux_sym_6739 with h | h
  · exact Finset.mem_insert.2 (Or.inl (Complex.ext aux_sym_8919 h))
  · exact Finset.mem_insert_of_mem (Finset.mem_singleton.2 (Complex.ext (by simpa using aux_sym_8919)
      (by simpa using h)))

theorem aux_lem_8106 : auxDef_7639 := by
  classical
  intro G G' hL h_step_9370 g S hS h0 h1 w hw h_step_53232 z h_step_3067 h_step_54447
  have hK : 2 ≤ G^[2] g := le_trans (by norm_num) (hL.1.aux_le_lem_4309 g)
  have key : ∀ j, ∃ p : ℚ × ℚ, (AuxNs4904 (G^[2] g ^ 8) p.1 ∧ AuxNs4904 (G^[2] g ^ 19) p.2) ∧
      (p.1 : ℝ) = (w j).re ∧ (p.2 : ℝ) = (w j).im ^ 2 := by
    intro j
    obtain ⟨q₀, hb₀, hq₀⟩ := ((h_step_53232 j).2.2.1).mono (hL.1.aux_sym_582 2 g)
    obtain ⟨q₁, hb₁, hq₁⟩ := ((h_step_53232 j).2.2.2).mono (hL.1.aux_sym_582 2 g)
    rw [Complex.dist_eq, sub_zero] at hq₀
    rw [Complex.dist_eq] at hq₁
    exact ⟨auxDef_1493 q₀ q₁, aux_lem_19485 hK hb₀ hb₁, eq_of_complex_norm_lem_29 hq₀ hq₁⟩
  choose P hPb aux_sym_7519 h_step_2726 using key
  have h_step_23817 : ∀ p ∈ Finset.univ.image P, (Finset.univ.filter (P · = p)).card ≤ 2 := by
    intro p hp
    obtain ⟨j₀, -, rfl⟩ := Finset.mem_image.1 hp
    refine (Finset.card_le_card_of_injOn w (t := {w j₀, (starRingEnd ℂ) (w j₀)}) ?_
      hw.injOn).trans Finset.card_le_two
    intro j hj
    have hj' : P j = P j₀ := (Finset.mem_filter.1 hj).2
    exact complex_finset_mem_lem_4 (by rw [← aux_sym_7519, ← aux_sym_7519, hj'])
      (by rw [← h_step_2726, ← h_step_2726, hj'])
  have h3 : 3 ≤ (Finset.univ.image P).card := by
    have := Finset.card_le_mul_card_image Finset.univ 2 h_step_23817
    rw [Finset.card_univ, Fintype.card_fin] at this
    omega
  obtain ⟨V, h_step_3844, h_step_33802⟩ := Finset.exists_subset_card_eq h3
  have h_step_38647 : ∀ p ∈ V, ∃ j, P j = p := fun p hp ↦ by
    obtain ⟨j, -, hj⟩ := Finset.mem_image.1 (h_step_3844 hp)
    exact ⟨j, hj⟩
  have hirr : ∀ p ∈ V, Irreducible (polyDef_159 p) := by
    intro p hp
    obtain ⟨j, rfl⟩ := h_step_38647 p hp
    refine aux_sym_5916 ?_
    have : (0 : ℝ) < ((P j).2 : ℝ) := by
      rw [h_step_2726]
      exact lt_of_le_of_ne (sq_nonneg _) (pow_ne_zero 2 (h_step_53232 j).2.1).symm
    exact_mod_cast this
  have hcoeff : ∀ p ∈ V, ∀ k, AuxNs4904 (G^[2] g ^ 36) ((polyDef_159 p).coeff k) := by
    intro p hp
    obtain ⟨j, rfl⟩ := h_step_38647 p hp
    exact coeff_lem_36 hK (hPb j).1 (hPb j).2
  set f := ∏ p ∈ V, polyDef_159 p with hf
  have hsep : f.Separable := by
    refine separable_prod' (fun p hp q _ aux_sym_8036 ↦ ?_) fun p hp ↦ (hirr p hp).separable
    refine (hirr p hp).coprime_iff_not_dvd.2 fun hd ↦ aux_sym_8036 (aux_sym_6962 ?_)
    refine (eq_of_monic_of_dvd_of_natDegree_le (aux_sym_6665 p)
      (aux_sym_6665 q) hd ?_).symm
    rw [poly_eq_lem_169, poly_eq_lem_169]
  have aux_sym_8921 : f.natDegree = 6 := by
    rw [hf, natDegree_prod_of_monic _ _ fun p _ ↦ aux_sym_6665 p]
    simp [poly_eq_lem_169, h_step_33802]
  have h_step_51380 : ∀ k, AuxNs4904 (G^[2] g ^ 2814) (f.coeff k) := by
    obtain ⟨p₁, p₂, p₃, h₁₂, h₁₃, h₂₃, rfl⟩ := Finset.card_eq_three.1 h_step_33802
    have hmem : p₁ ∈ ({p₁, p₂, p₃} : Finset _) ∧ p₂ ∈ ({p₁, p₂, p₃} : Finset _) ∧
        p₃ ∈ ({p₁, p₂, p₃} : Finset _) := by simp
    rw [hf, Finset.prod_insert (by simp [h₁₂, h₁₃]), Finset.prod_insert (by simp [h₂₃]),
      Finset.prod_singleton]
    refine coeff_of_poly_lem_14 (n := 6) hK (hcoeff _ hmem.1)
      (coeff_of_poly_lem_14 (n := 4) (e := 365) hK (hcoeff _ hmem.2.1) (hcoeff _ hmem.2.2)
        (by simp [poly_eq_lem_169]) (by norm_num)) ?_ (by norm_num)
    rw [poly_eq_lem_169]
    have := natDegree_mul_le (p := polyDef_159 p₂) (q := polyDef_159 p₃)
    rw [poly_eq_lem_169, poly_eq_lem_169] at this
    omega
  obtain ⟨q₀, hq₀⟩ := hS z h_step_3067 0 h0
  obtain ⟨q₁, hq₁⟩ := hS z h_step_3067 1 h1
  rw [sub_zero] at hq₀
  set x := (auxDef_1493 q₀ q₁).1
  have hxre : (x : ℝ) = z.re := (eq_of_complex_norm_lem_29 hq₀ hq₁).1
  have hsq : IsSquare (f.eval x) := by
    rw [hf, eval_prod]
    refine Finset.prod_induction _ IsSquare (fun _ _ ↦ IsSquare.mul) IsSquare.one fun p hp ↦ ?_
    obtain ⟨j, rfl⟩ := h_step_38647 p hp
    obtain ⟨t, ht⟩ := hS z h_step_3067 (w j) (h_step_53232 j).1
    refine ⟨t, ?_⟩
    have e := Complex.sq_norm (z - w j)
    rw [ht, Complex.normSq_apply] at e
    simp only [Complex.sub_re, Complex.sub_im, h_step_54447] at e
    apply Rat.cast_injective (α := ℝ)
    simp only [polyDef_159, eval_add, eval_pow, eval_sub, eval_X, eval_C]
    push_cast
    rw [hxre, aux_sym_7519, h_step_2726]
    linear_combination -e
  obtain ⟨y, hy⟩ := hsq
  have hxb := h_step_9370 _ f hsep aux_sym_8921 h_step_51380 x y (by rw [hy, sq])
  have hz : z = ((x : ℝ) : ℂ) := Complex.ext (by simp [hxre]) (by simp [h_step_54447])
  have h_step_21305 : G (G^[2] g ^ 2814) ≤ G^[5] g :=
    hL.1.aux_le_lem_6 (hL.1.aux_sym_32 (hL.1.aux_sym_3857 (by norm_num) le_rfl)
      (le_trans (by norm_num) (hL.1.aux_le_lem_152 g)))
  have h_step_38568 : 2 * G (G^[2] g ^ 2814) * 1 ≤ G^[6] g := by
    rw [mul_one]
    exact hL.1.aux_sym_351 (hL.1.up (le_trans (by norm_num) (hL.1.aux_le_lem_4309 g)) (by norm_num)) h_step_21305
  refine ⟨⟨|x|, (aux_lem_7675 hxb).mono (hL.le h_step_21305 (by norm_num)), ?_⟩,
    ⟨|x - 1|, (aux_lem_7675 (hxb.aux_sym_60 (⟨by norm_num, by norm_num⟩ : AuxNs4904 1 1))).mono
      (hL.le h_step_38568 (by norm_num)), ?_⟩⟩
  · rw [hz, Complex.dist_eq, sub_zero, Complex.norm_real, Real.norm_eq_abs]
    push_cast
    rfl
  · rw [hz, Complex.dist_eq, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs]
    push_cast
    rfl

end AuxNs3019.AuxNs1893
