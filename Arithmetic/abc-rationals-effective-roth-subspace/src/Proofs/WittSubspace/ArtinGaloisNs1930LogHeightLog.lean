import Proofs.ArtinGalois.ArtinGaloisNs1930MvpolyPolyMvpoly

noncomputable section
namespace ExplicitBounds.ArtinGaloisNs1930
open Arithmetic2 Arithmetic2.PlaneModel
open NumberField Polynomial IntermediateField Module Arithmetic2.D

variable {K : Type} [Field K] [NumberField K]

private lemma log_height_log_le_lem_10 (c : K) :
    Real.log (max 1 (house c)) ≤ Height.logHeight₁ c := by
  obtain ⟨φ, -, hφ⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun φ : K →+* ℂ ↦ ‖φ c‖₊)
  have h_step_hyp_7268 : house c = InfinitePlace.mk φ c := by
    rw [house_eq_sup', hφ, InfinitePlace.apply, coe_nnnorm]
  set w := InfinitePlace.mk φ
  have hw : 0 ≤ w c := by rw [h_step_hyp_7268.symm]; exact house_nonneg c
  rw [h_step_hyp_7268, ← Real.posLog_eq_log_max_one hw, NumberField.logHeight₁_eq]
  have h₁ : Real.posLog (w c) ≤ w.mult * Real.posLog (w c) :=
    le_mul_of_one_le_left Real.posLog_nonneg InfinitePlace.one_le_mult
  have h₂ : (w.mult : ℝ) * Real.posLog (w c) ≤ ∑ v : InfinitePlace K, v.mult * Real.posLog (v c) :=
    Finset.single_le_sum (f := fun v : InfinitePlace K ↦ (v.mult : ℝ) * Real.posLog (v c))
      (fun v _ ↦ mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg) (Finset.mem_univ w)
  have h₃ : 0 ≤ ∑ᶠ v : FinitePlace K, Real.posLog (v c) := finsum_nonneg fun _ ↦ Real.posLog_nonneg
  linarith

private lemma log_height_finrank_eq_lem_2 (c : K) :
    Height.logHeight₁ c = finrank ℚ K * AbcStatement.ht c := by
  have hd : (0 : ℝ) < finrank ℚ K := Nat.cast_pos.mpr finrank_pos
  rw [AbcStatement.ht, mul_div_cancel₀ _ hd.ne']

private lemma card_supp_le_of_mvpoly_poly_lem_30 {R : Type*} [CommSemiring R] (G : MvPolynomial (Fin 2) R) {δ : ℕ}
    (hδ : G.totalDegree ≤ δ) : G.support.card ≤ (δ + 1) ^ 2 := by
  have hle : ∀ mvpolyPolyDef_182 ∈ G.support, mvpolyPolyDef_182 0 ≤ δ ∧ mvpolyPolyDef_182 1 ≤ δ := by
    intro mvpolyPolyDef_182 hmo
    have h := (MvPolynomial.le_totalDegree hmo).trans hδ
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at h
    omega
  calc G.support.card ≤ (Finset.range (δ + 1) ×ˢ Finset.range (δ + 1)).card := by
        refine Finset.card_le_card_of_injOn (fun mvpolyPolyDef_182 ↦ (mvpolyPolyDef_182 0, mvpolyPolyDef_182 1)) ?_ ?_
        · intro mvpolyPolyDef_182 hmo
          have := hle mvpolyPolyDef_182 hmo
          simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range]
          omega
        · intro a _ b _ hab
          simp only [Prod.mk.injEq] at hab
          ext i
          fin_cases i
          exacts [hab.1, hab.2]
    _ = (δ + 1) ^ 2 := by simp [sq]

theorem mvpoly_poly_finrank_exists_lem_14 (G : MvPolynomial (Fin 2) K) (δ : ℕ) (H : ℝ)
    (hδ : G.totalDegree ≤ δ)
    (hH : ∀ m, AbcStatement.ht (G.coeff m) ≤ H) :
    ∃ (m : ℕ) (G₀ : MvPolynomial (Fin 2) (𝓞 K)), 0 < m ∧ G₀.map (algebraMap (𝓞 K) K) = (m : K) • G ∧
      Real.log m ≤ finrank ℚ K * (δ + 1) ^ 2 * H ∧
      ∀ mvpolyPolyDef_182, Real.log (max 1 (house ((G₀.coeff mvpolyPolyDef_182 : 𝓞 K) : K))) ≤
          2 * finrank ℚ K * (δ + 1) ^ 2 * (H + 1) := by
  choose n core_arithmetic_le_lem_1142 hnle h_step_hyp_38534 using fun c : K ↦ NumberField.exists_nat_le_mulHeight₁ c
  have hd : (0 : ℝ) ≤ finrank ℚ K := Nat.cast_nonneg _
  have h_ne_zero_hyp_280 : 0 ≤ H := (div_nonneg (Height.zero_le_logHeight₁ _) hd).trans (hH 0)
  have h_log_hyp_368 : ∀ mvpolyPolyDef_182, Height.logHeight₁ (G.coeff mvpolyPolyDef_182) ≤ finrank ℚ K * H := fun mvpolyPolyDef_182 ↦ by
    rw [log_height_finrank_eq_lem_2]; exact mul_le_mul_of_nonneg_left (hH mvpolyPolyDef_182) hd
  have h_card_le_hyp_258 : ∀ c : K, Real.log (n c) ≤ Height.logHeight₁ c := fun c ↦
    Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (core_arithmetic_le_lem_1142 c))) (hnle c)
  set m := ∏ mvpolyPolyDef_182 ∈ G.support, n (G.coeff mvpolyPolyDef_182) with hm
  have hm0 : 0 < m := Finset.prod_pos fun mvpolyPolyDef_182 _ ↦ Nat.pos_of_ne_zero (core_arithmetic_le_lem_1142 _)
  have hint : ∀ mvpolyPolyDef_182, IsIntegral ℤ ((m : K) * G.coeff mvpolyPolyDef_182) := by
    intro mvpolyPolyDef_182
    by_cases hmo : mvpolyPolyDef_182 ∈ G.support
    · rw [hm, ← Finset.mul_prod_erase _ _ hmo, Nat.cast_mul, mul_comm ((n (G.coeff mvpolyPolyDef_182) : ℕ) : K),
          mul_assoc]
      exact (isIntegral_natCast _).mul (h_step_hyp_38534 _)
    · rw [MvPolynomial.notMem_support_iff.mp hmo, mul_zero]; exact isIntegral_zero
  let a : (Fin 2 →₀ ℕ) → 𝓞 K := fun mvpolyPolyDef_182 ↦ ⟨(m : K) * G.coeff mvpolyPolyDef_182, hint mvpolyPolyDef_182⟩
  have ha : ∀ mvpolyPolyDef_182, ((a mvpolyPolyDef_182 : 𝓞 K) : K) = m * G.coeff mvpolyPolyDef_182 := fun _ ↦ rfl
  clear_value a
  let G₀ : MvPolynomial (Fin 2) (𝓞 K) := ∑ mvpolyPolyDef_182 ∈ G.support, MvPolynomial.monomial mvpolyPolyDef_182 (a mvpolyPolyDef_182)
  have hG₀ : ∀ mvpolyPolyDef_182, ((G₀.coeff mvpolyPolyDef_182 : 𝓞 K) : K) = m * G.coeff mvpolyPolyDef_182 := by
    intro mvpolyPolyDef_182
    rw [MvPolynomial.coeff_sum]
    by_cases hmo : mvpolyPolyDef_182 ∈ G.support
    · rw [Finset.sum_eq_single_of_mem mvpolyPolyDef_182 hmo fun b _ hb ↦ by simp [MvPolynomial.coeff_monomial, hb]]
      simp [MvPolynomial.coeff_monomial, ha]
    · rw [Finset.sum_eq_zero fun b hb ↦ by
          simp [MvPolynomial.coeff_monomial, ne_of_mem_of_not_mem hb hmo],
        MvPolynomial.notMem_support_iff.mp hmo, mul_zero]
      rfl
  have h_log_hyp_228 : Real.log m ≤ finrank ℚ K * (δ + 1) ^ 2 * H :=
    calc Real.log m = ∑ mvpolyPolyDef_182 ∈ G.support, Real.log (n (G.coeff mvpolyPolyDef_182)) := by
          rw [hm, Nat.cast_prod, Real.log_prod]
          exact fun mvpolyPolyDef_182 _ ↦ Nat.cast_ne_zero.mpr (core_arithmetic_le_lem_1142 _)
      _ ≤ ∑ h_step_hyp_63020 ∈ G.support, finrank ℚ K * H :=
          Finset.sum_le_sum fun mvpolyPolyDef_182 _ ↦ (h_card_le_hyp_258 _).trans (h_log_hyp_368 mvpolyPolyDef_182)
      _ = G.support.card * (finrank ℚ K * H) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((δ + 1) ^ 2 : ℕ) * (finrank ℚ K * H) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_supp_le_of_mvpoly_poly_lem_30 G hδ)) (mul_nonneg hd h_ne_zero_hyp_280)
      _ = finrank ℚ K * (δ + 1) ^ 2 * H := by push_cast; ring
  refine ⟨m, G₀, hm0, ?_, h_log_hyp_228, fun mvpolyPolyDef_182 ↦ ?_⟩
  · ext mvpolyPolyDef_182
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_smul, smul_eq_mul]
    exact hG₀ mvpolyPolyDef_182
  · have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm0
    have hh := house_nonneg (G.coeff mvpolyPolyDef_182)
    have hmax : max 1 ((m : ℝ) * house (G.coeff mvpolyPolyDef_182)) ≤ m * max 1 (house (G.coeff mvpolyPolyDef_182)) :=
      max_le (by nlinarith [le_max_left 1 (house (G.coeff mvpolyPolyDef_182))])
        (mul_le_mul_of_nonneg_left (le_max_right _ _) (by linarith))
    have diff_on_diff_exists_lem_8 : Real.log (max 1 ((m : ℝ) * house (G.coeff mvpolyPolyDef_182))) ≤
        Real.log m + Real.log (max 1 (house (G.coeff mvpolyPolyDef_182))) := by
      rw [← Real.log_mul (by linarith) (by positivity)]
      exact Real.log_le_log (by positivity) hmax
    have hc := (log_height_log_le_lem_10 (G.coeff mvpolyPolyDef_182)).trans (h_log_hyp_368 mvpolyPolyDef_182)
    have hδ1 : (1 : ℝ) ≤ (δ + 1) ^ 2 := one_le_pow₀
        (by linarith [(Nat.cast_nonneg δ : (0 : ℝ) ≤ δ)])
    have h_le_hyp_11054 : finrank ℚ K * H ≤ finrank ℚ K * (δ + 1) ^ 2 * H := by
      nlinarith [mul_nonneg hd h_ne_zero_hyp_280]
    rw [hG₀, house_nat_mul]
    nlinarith [mul_nonneg (mul_nonneg hd (by positivity : (0 : ℝ) ≤ (δ + 1) ^ 2)) zero_le_one]

end ExplicitBounds.ArtinGaloisNs1930
