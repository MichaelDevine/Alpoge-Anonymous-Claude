module
public import Proofs.WittSubspace.CurveReductionWittSubspace912
public import Proofs.WittSubspace.CurveReductionFinrankLogEq
public import Proofs.WittSubspace.CurveReductionFinPlaceIff

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement Polynomial IntermediateField ArtinGaloisNs1868.V ArtinGaloisNs2170
open scoped Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

variable {s : ArtinGaloisNs502} {d : ℕ} {la : s.σ.Γ → CoreArithmeticNs2422 s.σ.g d} {X : SchemesCurvesNs262 s.σ.g d}
  {e : Fin (abelianHeightsDef_646 s.σ.g d) → X.K} {ψ φ : Type}

namespace ArtinGaloisNs1470.WittSubspaceNs

variable {C : ArtinGaloisNs1470 la X e} {c : CoreArithmeticNs2900 s ψ φ} {f : CoreArithmeticStruct508 s.σ.g → X.K} {lam : CoreArithmeticStruct508 s.σ.g → ℝ}
  {B Q : ℝ} {hT : CoreArithmeticStruct80} (F : C.ArtinGaloisNs3190 c lam B) {t : CoreArithmeticNs2456 s ψ φ X.F} (h : C.WittSubspaceNs c f F.U F.q t)
  (hc : ∀ i, c.lines i = primeSpectrumAbsDef (c.val_fld_848 i))
  (hf : ∀ k : CoreArithmeticNs88 s.σ.g, ArtinGaloisNs2306 (X.SchemesCurvesStruct118 k.1) ((C.mvpolyPolyDef_368 hT).submodule_eq_lem_8 (X.SchemesCurvesStruct118 k.1) k.1)
    ((C.mvpolyPolyDef_368 hT).norm s.logSumDef_4 k.1) Q (fun a => f ⟨k, a⟩) fun a => lam ⟨k, a⟩)
include h

private theorem core_arithmetic_le_lem_1838 {w : AbsoluteValue X.F ℝ} {g : φ} {u : X.F}
    (hu : t.small c g = u) (hs : IsAbsNePred26 w u C.a (c.raise g) (c.lower g)) (i j : Fin s.β.r) :
    w (t.part g i j) ≤ 1 ∧ w (t.prop_fld_1516 g i j) ≤ 1 := by
  rw [h.prop_fld_1514, h.core_arithmetic_eq_lem_1154, hu]
  by_cases hij : i = j
  · subst hij
    simp [wittSubspaceDef_912]
  · exact hs i j hij

include hc hf in
theorem fin_place_le_of_prime_spectrum_lem (l : HeightOneSpectrum (𝓞 X.F)) :
    ∀ z ∈ t.core_arithmetic_le_lem_12 c (F.prime_spectrum_fld l), FinitePlace.mk l z ≤ 1 := by
  by_cases hl : l ∈ X.S
  swap
  · obtain ⟨p, hp, h_step_hyp_18170⟩ := F.good l hl
    rw [hp]
    exact h.pair p l hl h_step_hyp_18170
  obtain ⟨g, hg, hε, hq, hsplit⟩ := F.schemes_curves_prop_lem_1272 l hl
  rw [hg]
  have h_step_hyp_47216 : t.small c g = (F.U : X.F) := by simp [CoreArithmeticNs2456.small, hε, h.U_eq]
  have hpc := fun i j => core_arithmetic_le_lem_1838 F h (w := (FinitePlace.mk l).1) h_step_hyp_47216 hsplit i j
  intro z hz
  simp only [CoreArithmeticNs2456.core_arithmetic_le_lem_12, Set.mem_insert_iff, Set.mem_union, Set.mem_image, Set.mem_range] at hz
  rcases hz with rfl | (((hz | ⟨q', hq', rfl⟩) | ⟨mvpolyPolyAbsDef_78, rfl⟩) | ⟨mvpolyPolyAbsDef_78, rfl⟩)
  · rw [h_step_hyp_47216, FinitePlace.mk_apply, FinitePlace.norm_embedding]
    exact HeightOneSpectrum.adicAbv_natCast_le_one (K := X.F) (v := l) _
  · simp only [CoreArithmeticNs3828.core_arithmetic_le_lem_12, Set.mem_insert_iff, Set.mem_iUnion] at hz
    rcases hz with rfl | ⟨η, hη, hz⟩
    · rw [hε, pow_zero, map_one]
    · have h_mem_hyp_2914 : η ∈ primeSpectrumAbsDef (C.infPlaceFinPlacePrimeSpectrumDef l) := by rw [← hq, ← hc]; exact hη
      refine (h.canonical g η).matrix_linear_le_lem_42 (fun j => ?_) z hz
      rcases j with i | (_ | _)
      · have hmem : C.artin_galois_prop_lem_426 f η (.inl i) ∈ (C.matrixDef_10 η).valPrimeDef l := by
          have hb := MatrixLinearNs2866.prime_spectrum_submodule_iff_lem.1 ((hf i.1).mem  i.2) l
          exact hb.2 η (by simp only [ArtinGaloisNs1470.mvpolyPolyDef_368, hl, ↓reduceIte]; exact h_mem_hyp_2914)
        simp only [CoreArithmeticNs2900.tensorLiouvilleDef_6, hε, mul_zero, pow_zero]
        split_ifs <;> rw [one_smul] <;> exact hmem
      · simp only [CoreArithmeticNs2900.tensorLiouvilleDef_6, zero_smul]
        exact zero_mem _
      · simp only [CoreArithmeticNs2900.tensorLiouvilleDef_6, one_smul, ArtinGaloisNs1470.artin_galois_prop_lem_426]
        exact C.witt_subspace_mem_of_prime_spectrum_lem h_mem_hyp_2914
  · have hq'' : q' ∈ C.infPlaceFinPlacePrimeSpectrumDef l := hq ▸ hq'
    rw [h.schemes_curves_eq_lem_1610.witt_subspace_eq_of_fin_place_lem_36 hq''.1]
    exact hq''.2
  · exact (hpc _ _).1
  · exact (hpc _ _).2

include hc hf in
theorem witt_subspace_le_of_inf_place_lem_32 (v : InfinitePlace X.F) :
    ∀ z ∈ t.core_arithmetic_le_lem_12 c (.inr (F.inf_place_fld_6 v)), v z ≤ s.cardDef_106 := by
  obtain ⟨hε, hq, hsplit⟩ := F.infinite v
  set g := F.inf_place_fld_6 v
  have h_step_hyp_47216 : t.small c g = (F.U : X.F)⁻¹ := by simp [CoreArithmeticNs2456.small, hε, h.prop_fld_1044]
  have hpc := fun i j => core_arithmetic_le_lem_1838 F h (w := v.1) h_step_hyp_47216 hsplit i j
  have polynomial_rings_eq_lem_1442 : (0 : ℝ) < F.q := by have := F.prime_zmod_le_lem_6; positivity
  have h_le_hyp_120 : v (F.q : X.F) = F.q := InfinitePlace.map_natCast v F.q
  have hvU : v (F.U : X.F) = F.U := InfinitePlace.map_natCast v F.U
  have hr : (0 : ℝ) ≤ s.β.r + 2 := by positivity
  have hM : (1 : ℝ) ≤ ((s.β.r : ℝ) + 2) ^ s.β.r := one_le_pow₀ (by linarith)
  have h_le_hyp_3322 : (0 : ℝ) ≤ IsCoeffNormSumLePred s.logSumDef_4 * 2 ^ (s.σ.coreArithmeticDef_362 * s.β.d) *
      (((s.β.r : ℝ) + 2) ^ s.β.r) ^ (s.σ.coreArithmeticDef_362 * s.β.d + Fintype.card (CoreArithmeticStruct444 s.σ.g) * s.coreArithmeticDef_822) :=
    mul_nonneg (mul_nonneg (zero_le_one.trans (coeff_nat_deg_norm_le_lem_2 _)) (by positivity)) (by positivity)
  have h1 : (1 : ℝ) ≤ s.cardDef_106 := by
    unfold ArtinGaloisNs502.cardDef_106
    linarith
  have norm_le_lem_480 : (s.β.r : ℝ) + 2 ≤ s.cardDef_106 := by
    unfold ArtinGaloisNs502.cardDef_106
    linarith
  intro z hz
  simp only [CoreArithmeticNs2456.core_arithmetic_le_lem_12, Set.mem_insert_iff, Set.mem_union, Set.mem_image, Set.mem_range] at hz
  rcases hz with rfl | (((hz | ⟨q', hq', rfl⟩) | ⟨mvpolyPolyAbsDef_78, rfl⟩) | ⟨mvpolyPolyAbsDef_78, rfl⟩)
  · rw [h_step_hyp_47216, map_inv₀, hvU]
    exact (inv_le_one_of_one_le₀ (by exact_mod_cast (by have := F.core_arithmetic_le_lem_5134; omega : 1 ≤ F.U))).trans h1
  · simp only [CoreArithmeticNs3828.core_arithmetic_le_lem_12, Set.mem_insert_iff, Set.mem_iUnion] at hz
    rcases hz with rfl | ⟨η, hη, hz⟩
    · rw [hε, pow_one, h.prop_fld_1574, map_inv₀, h_le_hyp_120]
      exact (inv_le_one_of_one_le₀ (by exact_mod_cast (by have := F.prime_zmod_le_lem_6; omega : 1 ≤ F.q))).trans h1
    · have h_mem_hyp_140 : η ∈ primeSpectrumAbsDef (C.cardInfPlaceDef v) := by rw [← hq, ← hc]; exact hη
      have h_step_hyp_56530 : η ∈ (C.mvpolyPolyDef_368 hT).inf_place_fld_4 v := h_mem_hyp_140
      have h_mem_hyp_3268 : ∀ i, f i ∈ X.SchemesCurvesStruct118 i.1.1 := fun i => MatrixLinearNs2866.artin_galois_mem_lem_704 ((hf i.1).mem i.2)
      have hcard : 1 ≤ Fintype.card (CoreArithmeticStruct444 s.σ.g) := Fintype.card_pos_iff.2 ⟨.inr true⟩
      refine ((h.canonical g η).card_le_of_inf_place_lem_2 (B := s.logSumDef_4) (D := (8 * s.σ.coreArithmeticDef_362 + 2) * s.wittSubspaceDef_754)
        (n := s.σ.coreArithmeticDef_362 * s.β.d) (fun j => (C.witt_subspace_prop_lem_222 h_mem_hyp_3268 η j).smul _) (C.nat_deg_abs_le_lem_26 η) ?_
        le_rfl hM (fun j => ?_) z hz).trans (le_add_of_nonneg_right hr)
      · unfold ArtinGaloisNs502.logSumDef_4
        exact Nat.mul_le_mul_right _ ((Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ hcard))
      · rw [Frame.norm_eq_lem_98]
        rcases j with i | (_ | _)
        · have hn : (C.matrixDef_10 η).matrixMatrixDef_2 v s.logSumDef_4 ((C.matrixDef_10 η).triv i.1.1 (f i)) ≤ lam i :=
            (MatrixLinearNs2866.artin_galois_le_lem_498 h_step_hyp_56530 _).trans ((hf i.1).norm_le v i.2)
          have core_arithmetic_le_lem_1142 := Frame.artin_galois_le_lem_22 (η := C.matrixDef_10 η) (v := v) (B := s.logSumDef_4)
            ((C.matrixDef_10 η).triv i.1.1 (f i))
          simp only [CoreArithmeticNs2900.tensorLiouvilleDef_6, hε, mul_one, ArtinGaloisNs1470.artin_galois_prop_lem_426]
          split_ifs with hi
          · subst hi
            rw [map_pow, h_le_hyp_120]
            calc _ ≤ Real.exp B * Real.exp (-B) :=
                  mul_le_mul F.pow_le (hn.trans F.exp_le_fld_18) core_arithmetic_le_lem_1142 (Real.exp_pos _).le
              _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
              _ ≤ _ := hM
          · rw [map_pow, map_inv₀, h_le_hyp_120]
            calc _ ≤ ((F.q : ℝ)⁻¹) ^ c.A * (F.q : ℝ) ^ c.A :=
                  mul_le_mul_of_nonneg_left (hn.trans (F.exp_le_lem_62 i)) (by positivity)
              _ = 1 := by rw [← mul_pow, inv_mul_cancel₀ polynomial_rings_eq_lem_1442.ne', one_pow]
              _ ≤ _ := hM
        · simp only [CoreArithmeticNs2900.tensorLiouvilleDef_6, map_zero, zero_mul]
          exact zero_le_one.trans hM
        · simp only [CoreArithmeticNs2900.tensorLiouvilleDef_6, map_one, one_mul, ArtinGaloisNs1470.artin_galois_prop_lem_426]
          exact C.witt_subspace_le_of_inf_place_lem_34 h_mem_hyp_140 _
  · have hq'' : q' ∈ C.cardInfPlaceDef v := hq ▸ hq'
    rw [h.schemes_curves_eq_lem_1610.witt_subspace_eq_of_fin_place_lem_36 hq''.1]
    refine hq''.2.trans (le_trans ?_ norm_le_lem_480)
    simp
  · exact (hpc _ _).1.trans h1
  · exact (hpc _ _).2.trans h1

theorem ideal_log_eq_lem : infPlaceFinPlaceDef_2 (t.sumDef_10 c) (fun v => .inr (F.inf_place_fld_6 v))
    (fun w => F.prime_spectrum_fld w.maximalIdeal) = d * (Real.log F.q - 2 * Real.log F.U) := by
  have hU : 0 < F.U := by have := F.core_arithmetic_le_lem_5134; omega
  have hq : (0 : ℝ) < F.q := by have := F.prime_zmod_le_lem_6; positivity
  have hfin : ∀ w : FinitePlace X.F, t.sumDef_10 c (F.prime_spectrum_fld w.maximalIdeal) = (F.U : X.F)⁻¹ := by
    intro w
    by_cases hl : w.maximalIdeal ∈ X.S
    · obtain ⟨g, hg, hε, -⟩ := F.schemes_curves_prop_lem_1272 _ hl
      rw [hg]
      simp [CoreArithmeticNs2456.sumDef_10, CoreArithmeticNs2456.coreArithmeticDef_1140, hε, h.prop_fld_1044]
    · obtain ⟨p, hp, -⟩ := F.good _ hl
      rw [hp]
      simp [CoreArithmeticNs2456.sumDef_10, h.prop_fld_1044]
  have hinf : ∀ v : InfinitePlace X.F, t.sumDef_10 c (.inr (F.inf_place_fld_6 v)) = (((F.U : ℚ) / F.q : ℚ) : X.F) := by
    intro v
    simp [CoreArithmeticNs2456.sumDef_10, CoreArithmeticNs2456.coreArithmeticDef_1140, (F.infinite v).1, h.U_eq, h.prop_fld_1574, div_eq_mul_inv]
  have hq' : 0 < F.q := by have := F.prime_zmod_le_lem_6; omega
  rw [finrank_log_eq_of_inf_place_fin_place_lem_2 hU (div_pos (by exact_mod_cast hU) (by exact_mod_cast hq')) hfin hinf, X.finrank_eq]
  push_cast
  rw [Real.log_div (by positivity) hq.ne']
  ring

end ArtinGaloisNs1470.WittSubspaceNs

end Arithmetic2.CurveReduction
