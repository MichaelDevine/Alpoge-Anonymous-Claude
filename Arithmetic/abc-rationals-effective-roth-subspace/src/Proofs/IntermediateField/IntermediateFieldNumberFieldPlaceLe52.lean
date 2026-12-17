import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly134

noncomputable section
namespace aux_sym_4781.AuxNs4211
open aux_sym_5167 aux_sym_5167.AuxNs5932
open NumberField Polynomial IntermediateField Module aux_sym_5167.D

variable {K : Type} [Field K] [NumberField K]

private lemma log_le_lem_360 (c : K) :
    Real.log (max 1 (house c)) ≤ Height.logHeight₁ c := by
  obtain ⟨φ, -, hφ⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun φ : K →+* ℂ ↦ ‖φ c‖₊)
  have h_step_6378 : house c = InfinitePlace.mk φ c := by
    rw [house_eq_sup', hφ, InfinitePlace.apply, coe_nnnorm]
  set w := InfinitePlace.mk φ
  have hw : 0 ≤ w c := by rw [h_step_6378.symm]; exact house_nonneg c
  rw [h_step_6378, ← Real.posLog_eq_log_max_one hw, NumberField.logHeight₁_eq]
  have h₁ : Real.posLog (w c) ≤ w.mult * Real.posLog (w c) :=
    le_mul_of_one_le_left Real.posLog_nonneg InfinitePlace.one_le_mult
  have h₂ : (w.mult : ℝ) * Real.posLog (w c) ≤ ∑ v : InfinitePlace K, v.mult * Real.posLog (v c) :=
    Finset.single_le_sum (f := fun v : InfinitePlace K ↦ (v.mult : ℝ) * Real.posLog (v c))
      (fun v _ ↦ mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg) (Finset.mem_univ w)
  have h₃ : 0 ≤ ∑ᶠ v : FinitePlace K, Real.posLog (v c) := finsum_nonneg fun _ ↦ Real.posLog_nonneg
  linarith

private lemma finrank_eq_lem_6 (c : K) :
    Height.logHeight₁ c = finrank ℚ K * aux_sym_4157.ht c := by
  have hd : (0 : ℝ) < finrank ℚ K := Nat.cast_pos.mpr finrank_pos
  rw [aux_sym_4157.ht, mul_div_cancel₀ _ hd.ne']

private lemma aux_le_lem_8643 {R : Type*} [CommSemiring R] (G : MvPolynomial (Fin 2) R) {δ : ℕ}
    (hδ : G.totalDegree ≤ δ) : G.support.card ≤ (δ + 1) ^ 2 := by
  have hle : ∀ aux_sym_1403 ∈ G.support, aux_sym_1403 0 ≤ δ ∧ aux_sym_1403 1 ≤ δ := by
    intro aux_sym_1403 hmo
    have h := (MvPolynomial.le_totalDegree hmo).trans hδ
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at h
    omega
  calc G.support.card ≤ (Finset.range (δ + 1) ×ˢ Finset.range (δ + 1)).card := by
        refine Finset.card_le_card_of_injOn (fun aux_sym_1403 ↦ (aux_sym_1403 0, aux_sym_1403 1)) ?_ ?_
        · intro aux_sym_1403 hmo
          have := hle aux_sym_1403 hmo
          simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range]
          omega
        · intro a _ b _ hab
          simp only [Prod.mk.injEq] at hab
          ext i
          fin_cases i
          exacts [hab.1, hab.2]
    _ = (δ + 1) ^ 2 := by simp [sq]

theorem mvpoly_finrank_le_lem_6 (G : MvPolynomial (Fin 2) K) (δ : ℕ) (H : ℝ)
    (hδ : G.totalDegree ≤ δ)
    (hH : ∀ m, aux_sym_4157.ht (G.coeff m) ≤ H) :
    ∃ (m : ℕ) (G₀ : MvPolynomial (Fin 2) (𝓞 K)), 0 < m ∧ G₀.map (algebraMap (𝓞 K) K) = (m : K) • G ∧
      Real.log m ≤ finrank ℚ K * (δ + 1) ^ 2 * H ∧
      ∀ aux_sym_1403, Real.log (max 1 (house ((G₀.coeff aux_sym_1403 : 𝓞 K) : K))) ≤
          2 * finrank ℚ K * (δ + 1) ^ 2 * (H + 1) := by
  choose n aux_sym_1930 hnle h_step_34022 using fun c : K ↦ NumberField.exists_nat_le_mulHeight₁ c
  have hd : (0 : ℝ) ≤ finrank ℚ K := Nat.cast_nonneg _
  have h_step_8519 : 0 ≤ H := (div_nonneg (Height.zero_le_logHeight₁ _) hd).trans (hH 0)
  have h_step_39491 : ∀ aux_sym_1403, Height.logHeight₁ (G.coeff aux_sym_1403) ≤ finrank ℚ K * H := fun aux_sym_1403 ↦ by
    rw [finrank_eq_lem_6]; exact mul_le_mul_of_nonneg_left (hH aux_sym_1403) hd
  have h_step_31351 : ∀ c : K, Real.log (n c) ≤ Height.logHeight₁ c := fun c ↦
    Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (aux_sym_1930 c))) (hnle c)
  set m := ∏ aux_sym_1403 ∈ G.support, n (G.coeff aux_sym_1403) with hm
  have hm0 : 0 < m := Finset.prod_pos fun aux_sym_1403 _ ↦ Nat.pos_of_ne_zero (aux_sym_1930 _)
  have hint : ∀ aux_sym_1403, IsIntegral ℤ ((m : K) * G.coeff aux_sym_1403) := by
    intro aux_sym_1403
    by_cases hmo : aux_sym_1403 ∈ G.support
    · rw [hm, ← Finset.mul_prod_erase _ _ hmo, Nat.cast_mul, mul_comm ((n (G.coeff aux_sym_1403) : ℕ) : K),
          mul_assoc]
      exact (isIntegral_natCast _).mul (h_step_34022 _)
    · rw [MvPolynomial.notMem_support_iff.mp hmo, mul_zero]; exact isIntegral_zero
  let a : (Fin 2 →₀ ℕ) → 𝓞 K := fun aux_sym_1403 ↦ ⟨(m : K) * G.coeff aux_sym_1403, hint aux_sym_1403⟩
  have ha : ∀ aux_sym_1403, ((a aux_sym_1403 : 𝓞 K) : K) = m * G.coeff aux_sym_1403 := fun _ ↦ rfl
  clear_value a
  let G₀ : MvPolynomial (Fin 2) (𝓞 K) := ∑ aux_sym_1403 ∈ G.support, MvPolynomial.monomial aux_sym_1403 (a aux_sym_1403)
  have hG₀ : ∀ aux_sym_1403, ((G₀.coeff aux_sym_1403 : 𝓞 K) : K) = m * G.coeff aux_sym_1403 := by
    intro aux_sym_1403
    rw [MvPolynomial.coeff_sum]
    by_cases hmo : aux_sym_1403 ∈ G.support
    · rw [Finset.sum_eq_single_of_mem aux_sym_1403 hmo fun b _ hb ↦ by simp [MvPolynomial.coeff_monomial, hb]]
      simp [MvPolynomial.coeff_monomial, ha]
    · rw [Finset.sum_eq_zero fun b hb ↦ by
          simp [MvPolynomial.coeff_monomial, ne_of_mem_of_not_mem hb hmo],
        MvPolynomial.notMem_support_iff.mp hmo, mul_zero]
      rfl
  have h_step_23570 : Real.log m ≤ finrank ℚ K * (δ + 1) ^ 2 * H :=
    calc Real.log m = ∑ aux_sym_1403 ∈ G.support, Real.log (n (G.coeff aux_sym_1403)) := by
          rw [hm, Nat.cast_prod, Real.log_prod]
          exact fun aux_sym_1403 _ ↦ Nat.cast_ne_zero.mpr (aux_sym_1930 _)
      _ ≤ ∑ h_step_55797 ∈ G.support, finrank ℚ K * H :=
          Finset.sum_le_sum fun aux_sym_1403 _ ↦ (h_step_31351 _).trans (h_step_39491 aux_sym_1403)
      _ = G.support.card * (finrank ℚ K * H) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((δ + 1) ^ 2 : ℕ) * (finrank ℚ K * H) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (aux_le_lem_8643 G hδ)) (mul_nonneg hd h_step_8519)
      _ = finrank ℚ K * (δ + 1) ^ 2 * H := by push_cast; ring
  refine ⟨m, G₀, hm0, ?_, h_step_23570, fun aux_sym_1403 ↦ ?_⟩
  · ext aux_sym_1403
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_smul, smul_eq_mul]
    exact hG₀ aux_sym_1403
  · have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm0
    have hh := house_nonneg (G.coeff aux_sym_1403)
    have hmax : max 1 ((m : ℝ) * house (G.coeff aux_sym_1403)) ≤ m * max 1 (house (G.coeff aux_sym_1403)) :=
      max_le (by nlinarith [le_max_left 1 (house (G.coeff aux_sym_1403))])
        (mul_le_mul_of_nonneg_left (le_max_right _ _) (by linarith))
    have aux_sym_5417 : Real.log (max 1 ((m : ℝ) * house (G.coeff aux_sym_1403))) ≤
        Real.log m + Real.log (max 1 (house (G.coeff aux_sym_1403))) := by
      rw [← Real.log_mul (by linarith) (by positivity)]
      exact Real.log_le_log (by positivity) hmax
    have hc := (log_le_lem_360 (G.coeff aux_sym_1403)).trans (h_step_39491 aux_sym_1403)
    have hδ1 : (1 : ℝ) ≤ (δ + 1) ^ 2 := one_le_pow₀
        (by linarith [(Nat.cast_nonneg δ : (0 : ℝ) ≤ δ)])
    have h_step_39596 : finrank ℚ K * H ≤ finrank ℚ K * (δ + 1) ^ 2 * H := by
      nlinarith [mul_nonneg hd h_step_8519]
    rw [hG₀, house_nat_mul]
    nlinarith [mul_nonneg (mul_nonneg hd (by positivity : (0 : ℝ) ≤ (δ + 1) ^ 2)) zero_le_one]

end aux_sym_4781.AuxNs4211
