module
public import Proofs.AbelianHeights.CorollariesAbelianHeights182Part2
public import Proofs.AbelianHeights.CorollariesZmod226Part2
public import Proofs.AbelianHeights.CorollariesZmodEq668
public import Proofs.CombinatoricsGraph.CorollariesAbsEq1528
public import Proofs.CoreArithmetic.CorollariesMatrixLinear906Part4
public import Proofs.CoreArithmetic.CorollariesZmodNeZero
public import Proofs.AbelianHeights.CorollariesPrimeSpectrum58
public import Proofs.AbelianHeights.CorollariesAbelianHeights182
public import Proofs.AbelianHeights.CorollariesZmodNeZeroPart3
public import Proofs.MatrixLinear.CorollariesSumSumMemPart3

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups NNReal

open Classical in
theorem abelian_heights_prop_of_galois_prime_lem_4 (hT : AbelianHeightsStruct128) {K L : Type} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L] (ι : L →+* ℂ) (p : ℕ) [Fact p.Prime]
    (hp : 1000 ≤ p) (W : Fin 2 → WeierstrassCurve K) (hΔ : ∀ i, (W i).Δ ≠ 0)
    (e : ∀ i, (Fin 2 → ZMod p) →+ ((W i).baseChange L).toAffine.Point)
    (he : ∀ i, Function.Injective (e i) ∧ ∀ T, p • T = 0 → T ∈ (e i).range) (τ : Fin 2 → ℍ)
    (hτ : ∀ i, ∃ Λ : PeriodPair, IsAbelianHeightsEqPred336 ((W i).map (ι.comp (algebraMap K L))) Λ ∧
      (τ i : ℂ) = Λ.ω₁ / Λ.ω₂ ∧ ∀ v : Fin 2 → ZMod p, v ≠ 0 →
        ι ((e i v).xRep 0) = Λ.weierstrassP (((v 0).val * Λ.ω₂ - (v 1).val * Λ.ω₁) / p) -
          ι (algebraMap K L (W i).b₂) / 12)
    {t : ZMod p} {N A r : ℕ} {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → matrixZmodPrimeDef p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → matrixZmodPrimeDef p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hR : ConvexMeasureNs256 t N A r b β n m R)
    (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (hψ : ψ.det = t) (ρ : L)
    (hρ : ι ρ = R ψ (τ 0) (τ 1)) (l : ℕ) (hl : l.Prime) (h_mem_hyp_1610 : 5 ≤ l) (combinatorics_graph_ne_zero_lem_98 : l ≠ p)
    {M : Type} [Field M] [NumberField M] [Algebra L M] (ιM : M →+* ℂ)
    (h_step_hyp_62016 : ιM.comp (algebraMap L M) = ι)
    (hζ : ∃ z : M, ιM z = zmodDef_408 p)
    (abs_eq_lem_1044 : ∀ (τ₀ : ℍ) (A : Matrix (Fin 2) (Fin 2) ℤ), A.det = l → CoreArithmeticNs3616 A τ₀ τ₀ →
      (∃ x : M, ιM x = discrMatrixDef τ₀) ∧ ∀ (k : Fin 3) (v : Fin 2 → ZMod p), v ≠ 0 →
        ∃ x : M, ιM x = abelianHeightsDef_274 k p * absZmodDef_24 k p v τ₀)
    (q : HeightOneSpectrum (𝓞 K)) (hq : Ideal.absNorm q.asIdeal = l)
    (w : HeightOneSpectrum (𝓞 L)) (hw : w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) = q.asIdeal)
    (w' : HeightOneSpectrum (𝓞 M)) (hw' : w'.asIdeal.comap (algebraMap (𝓞 L) (𝓞 M)) = w.asIdeal)
    (s g : Fin 2) (hsg : s ≠ g) (hjs : jInv (W s) = 0 ∨ jInv (W s) = 1728)
    (τ₀ : Fin 2 → ℍ) (h_mem_hyp_4058 : τ₀ s = τ s) (A₀ : Matrix (Fin 2) (Fin 2) ℤ) (hA₀ : A₀.det = l)
    (h_step_hyp_22420 : CoreArithmeticNs3616 A₀ (τ₀ g) (τ₀ g)) (j₀ : M) (prop_fld_236 : ιM j₀ = discrMatrixDef (τ₀ g))
    (h_step_hyp_10114 : ∀ (k : Fin 3) (v : Fin 2 → ZMod p), v ≠ 0 → ∃ x : M,
      ιM x = abelianHeightsDef_274 k p * absZmodDef_24 k p v (τ₀ g) ∧
      w'.valuation M (algebraMap L M (abelianHeightsDef_476 k p (W g) (e g v)) - x) < 1)
    (X₀ : Matrix (Fin 2) (Fin 2) ℤ) (h_step_hyp_40824 : CoreArithmeticNs3616 X₀ (τ₀ 0) (τ₀ 1)) (K₀ : ℕ)
    (h_step_hyp_39496 : ∀ k : ℕ, 1 ≤ k → k ≤ K₀ → CombinatoricsGraphNs160 ψ ((k : ℤ) • X₀))
    (h_val_hyp_84 : w'.valuation M j₀ = 1 ∧ w'.valuation M (j₀ - 1728) = 1) :
    ∃ (Q : Polynomial (Polynomial M)) (polynomial_rings_iff_lem_474 : M), Q.Monic ∧
      (∀ i k, w'.valuation M ((Q.coeff i).coeff k) ≤ 1) ∧ w'.valuation M polynomial_rings_iff_lem_474 = 1 ∧
      (Q.map (Polynomial.evalRingHom (algebraMap L M (algebraMap K L (jInv (W g)))))).eval
        (algebraMap L M ρ * polynomial_rings_iff_lem_474) = 0 ∧
      ∀ i, ∃ C δ : ℝ, 0 < δ ∧ ∀ (z : ℍ) (ε : ℝ), ε < δ → dist z (τ₀ g) ≤ ε →
        ‖((Q.coeff i).map ιM).eval (discrMatrixDef z)‖ ≤ C * ε ^ ((Q.natDegree - i) * (N * K₀)) := by
  classical
  have h_le_hyp_1826 : 7 ≤ p := by omega
  have h_step_hyp_16442 := ideal_prop_of_prime_spectrum_ideal_norm_lem (Fact.out : p.Prime) hl h_mem_hyp_1610 combinatorics_graph_ne_zero_lem_98 q hq w hw w' hw'
  obtain ⟨⟨h_mem_hyp_3510, hprim⟩, A, h_step_hyp_34308, h_step_hyp_34608, h_mem_hyp_4012⟩ := abelian_heights_le_of_prime_spectrum_prime_lem ιM w' p hζ
  obtain ⟨H, h_step_hyp_38418, hH⟩ := matrix_card_mem_of_prime_lem ψ h_step_hyp_40824 K₀ h_step_hyp_39496
  set μ₀ := N * K₀ with hμ₀
  set red : SL(2, ℤ) →* SL(2, ZMod p) :=
    Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod p)) with h_step_hyp_21536
  have h_step_hyp_26672 : ∀ γ : SL(2, ℤ),
      ((red γ : SL(2, ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)) = γ.1.map ((↑) : ℤ → ZMod p) :=
    fun γ => rfl
  have h_cont_hyp_126 : ∀ (h : SL(2, ZMod p)) (v : Fin 2 → ZMod p), v ≠ 0 → h.1.mulVec v ≠ 0 := by
    intro h v core_arithmetic_eq_lem_15176 e
    apply core_arithmetic_eq_lem_15176
    rw [← Matrix.one_mulVec v, ← Matrix.SpecialLinearGroup.coe_one, ← inv_mul_cancel h,
      Matrix.SpecialLinearGroup.coe_mul, ← Matrix.mulVec_mulVec, e, Matrix.mulVec_zero]
  have hgs : ∀ i : Fin 2, i ≠ s → i = g := by
    intro i hi
    have h1 : i.val ≠ s.val := fun e => hi (Fin.ext e)
    have h2 : s.val ≠ g.val := fun e => hsg (Fin.ext e)
    have := i.isLt
    have := s.isLt
    have := g.isLt
    exact Fin.ext (by omega)
  have h_step_hyp_45132 : ∀ i, discrMatrixDef (τ i) = ιM (algebraMap L M (algebraMap K L (jInv (W i)))) := by
    intro i
    obtain ⟨Λ, hΛ, h_step_hyp_29034, -⟩ := hτ i
    rw [abelian_heights_eq_lem_1470 hT.zmodDef_170 _
      (by rw [WeierstrassCurve.map_Δ]; exact (map_ne_zero _).2 (hΔ i)) Λ hΛ (τ i) h_step_hyp_29034,
      ← RingHom.comp_apply ιM, h_step_hyp_62016, jInv, jInv, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ,
      map_div₀, map_pow]
    simp [map_div₀, map_pow]
  obtain ⟨c, hc, hjc⟩ : ∃ c : ℕ, (c = 0 ∨ c = 1728) ∧ jInv (W s) = c := by
    rcases hjs with h | h
    · exact ⟨0, Or.inl rfl, by simpa using h⟩
    · exact ⟨1728, Or.inr rfl, by rw [h]; norm_num⟩
  have h_eq_hyp_6412 : discrMatrixDef (τ s) = c := by rw [h_step_hyp_45132, hjc, map_natCast, map_natCast, map_natCast]
  obtain ⟨g₀, hg₀⟩ := combinatorics_graph_eq_lem_86 hT.card_prod_le_lem_2 hc h_eq_hyp_6412
  set k' := IsPrimeSpectrumEqZeroPred c with hk'
  set WittSubspaceNs628 : Finset SL(2, ZMod p) :=
    Finset.univ.filter fun h => ∀ U : SL(2, ℤ), U • τ s = τ s → red U ≠ h with h_mem_hyp_4196
  have h_step_hyp_39100 : ∀ h ∈ WittSubspaceNs628, ∃ a : Fin 2 → ZMod p, a ≠ 0 ∧ ∀ U : SL(2, ℤ), U • τ s = τ s →
      (h⁻¹).1.mulVec a ≠ (U.1.map ((↑) : ℤ → ZMod p)).mulVec a := by
    intro h hh
    rw [h_mem_hyp_4196, Finset.mem_filter] at hh
    rw [hg₀]
    exact zmod_ne_of_prime_lem_4 h_le_hyp_1826 c g₀ h fun U hU e =>
      hh.2 U (by rw [hg₀]; exact hU) (Subtype.ext e)
  set MatrixLinearNs1282 : Finset SL(2, ZMod p) := Finset.univ.filter fun h => h ≠ 1 ∧ h ≠ -1 with h_mem_hyp_4102
  have h_exists_hyp_282 : ∀ h ∈ MatrixLinearNs1282, ∃ a : Fin 2 → ZMod p, a ≠ 0 ∧ (h⁻¹).1.mulVec a ≠ a ∧
      (h⁻¹).1.mulVec a ≠ -a := by
    intro h hh
    rw [h_mem_hyp_4102, Finset.mem_filter] at hh
    refine zmod_ne_zero_of_prime_lem_4 h⁻¹ (inv_ne_one.2 hh.2.1) fun e => hh.2.2 ?_
    rw [← inv_inv h, e]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  choose! as convex_measure_prop_lem_1812 using h_step_hyp_39100
  choose! complex_analytic_eq_lem_432 h_le_hyp_8424 using h_exists_hyp_282
  obtain ⟨h_step_hyp_39456, h_step_hyp_53978⟩ : ∃ h_step_hyp_16826 : (Fin 2 → ZMod p) → M, ∀ v, v ≠ 0 →
      ιM (h_step_hyp_16826 v) = abelianHeightsDef_274 0 p * absZmodDef_24 0 p v (τ₀ g) := by
    choose! f hf using (abs_eq_lem_1044 (τ₀ g) A₀ hA₀ h_step_hyp_22420).2 0
    exact ⟨f, hf⟩
  set h_step_hyp_35514 : (Fin 2 → ZMod p) → M := fun v => algebraMap L M (abelianHeightsDef_476 k' p (W s) (e s v)) with h_step_hyp_55664
  have h_ne_zero_hyp_590 : ∀ v, v ≠ 0 → ιM (h_step_hyp_35514 v) = abelianHeightsDef_274 k' p * absZmodDef_24 k' p v (τ s) := by
    intro v core_arithmetic_eq_lem_15176
    change (ιM.comp (algebraMap L M)) _ = _
    rw [h_step_hyp_62016]
    exact abelian_heights_prop_of_prime_inj_lem_2 ι p (W s) (e s) (he s) (τ s) (hτ s) (hΔ s) k' v core_arithmetic_eq_lem_15176
  set IsCoreArithmeticLePred110 : Fin 2 → Fin 3 := fun i => if i = s then k' else 0 with h_le_hyp_916
  set CoreArithmeticNs3092 : Fin 2 → Finset SL(2, ZMod p) := fun i => if i = s then WittSubspaceNs628 else MatrixLinearNs1282 with val_fld_6544
  set matrix_linear_eq_lem_2192 : Fin 2 → SL(2, ZMod p) → Fin 2 → ZMod p := fun i => if i = s then as else complex_analytic_eq_lem_432 with prop_fld_1970
  set matrixDef_390 : Fin 2 → SL(2, ZMod p) → M := fun i h =>
    if i = s then h_step_hyp_35514 ((h⁻¹).1.mulVec (as h)) else h_step_hyp_39456 ((h⁻¹).1.mulVec (complex_analytic_eq_lem_432 h)) with hcM
  have h_mem_hyp_568 : ∀ i, ∀ h ∈ CoreArithmeticNs3092 i, matrix_linear_eq_lem_2192 i h ≠ 0 ∧ (h⁻¹).1.mulVec (matrix_linear_eq_lem_2192 i h) ≠ 0 ∧
      ιM (matrixDef_390 i h) = abelianHeightsDef_274 (IsCoreArithmeticLePred110 i) p * absZmodDef_24 (IsCoreArithmeticLePred110 i) p ((h⁻¹).1.mulVec (matrix_linear_eq_lem_2192 i h)) (τ₀ i) ∧
      w'.valuation M (matrixDef_390 i h) ≤ 1 := by
    intro i h hh
    by_cases hi : i = s
    · rw [hi] at hh ⊢
      simp only [val_fld_6544, prop_fld_1970, hcM, h_le_hyp_916, ite_true] at hh ⊢
      have ha0 := (convex_measure_prop_lem_1812 h hh).1
      have polynomial_rings_eq_lem_496 := h_cont_hyp_126 h⁻¹ _ ha0
      have hC : IsIntegral ℤ (ιM.toIntAlgHom (h_step_hyp_35514 ((h⁻¹).1.mulVec (as h)))) := by
        rw [RingHom.toIntAlgHom_apply, h_ne_zero_hyp_590 _ polynomial_rings_eq_lem_496]
        refine abelian_heights_prop_of_prime_zmod_lem_6 hT k' p ?_ polynomial_rings_eq_lem_496
        rw [h_eq_hyp_6412]
        simpa using isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := (c : ℤ))
      refine ⟨ha0, polynomial_rings_eq_lem_496, by rw [h_ne_zero_hyp_590 _ polynomial_rings_eq_lem_496, h_mem_hyp_4058], ?_⟩
      exact w'.valuation_le_one (K := M) (⟨_, (isIntegral_algHom_iff _ ιM.injective).1 hC⟩ : 𝓞 M)
    · rw [hgs i hi] at hh ⊢
      simp only [val_fld_6544, prop_fld_1970, hcM, h_le_hyp_916, hsg.symm, ite_false] at hh ⊢
      have ha0 := (h_le_hyp_8424 h hh).1
      have polynomial_rings_eq_lem_496 := h_cont_hyp_126 h⁻¹ _ ha0
      exact ⟨ha0, polynomial_rings_eq_lem_496, h_step_hyp_53978 _ polynomial_rings_eq_lem_496, val_le_of_prime_spectrum_matrix_lem hT ιM p w' hl (τ₀ g) A₀ hA₀ h_step_hyp_22420 0
        _ polynomial_rings_eq_lem_496 _ (h_step_hyp_53978 _ polynomial_rings_eq_lem_496)⟩
  have val_fld_4034 : ∀ i (γ : SL(2, ℤ)), (∀ δ : SL(2, ℤ), δ.1.map ((↑) : ℤ → ZMod p) = 1 →
      δ • τ₀ i ≠ γ • τ₀ i) → red γ ∈ CoreArithmeticNs3092 i := by
    intro i γ hγ
    by_cases hi : i = s
    · rw [hi, h_mem_hyp_4058] at hγ
      rw [hi]
      simp only [val_fld_6544, ite_true]
      rw [h_mem_hyp_4196, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun U hU h_step_hyp_24086 => hγ (γ * U⁻¹) ?_ ?_⟩
      · rw [← h_step_hyp_26672, map_mul, map_inv, h_step_hyp_24086, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
      · rw [mul_smul, inv_smul_eq_iff.2 hU.symm]
    · rw [hgs i hi] at hγ ⊢
      simp only [val_fld_6544, hsg.symm, ite_false]
      rw [h_mem_hyp_4102, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun e => hγ γ ?_ rfl, fun e => hγ (-γ) ?_ (ModularGroup.SL_neg_smul _ _)⟩
      · rw [← h_step_hyp_26672, e]
        rfl
      · rw [Matrix.SpecialLinearGroup.coe_neg, Matrix.map_neg _ (fun a => Int.cast_neg a), ← h_step_hyp_26672,
          e, Matrix.SpecialLinearGroup.coe_neg, Matrix.SpecialLinearGroup.coe_one, neg_neg]
  set T : Fin 2 → ℍ → ℂ := fun i z => ∏ h ∈ CoreArithmeticNs3092 i,
    ((abelianHeightsDef_274 (IsCoreArithmeticLePred110 i) p : ℂ) * absZmodDef_24 (IsCoreArithmeticLePred110 i) p (matrix_linear_eq_lem_2192 i h) z - ιM (matrixDef_390 i h)) ^ μ₀ with hT'
  have h_step_hyp_24042 : ∀ i (γ : SL(2, ℤ)), γ.1.map ((↑) : ℤ → ZMod p) = 1 → ∀ z, T i (γ • z) = T i z := by
    intro i γ hγ z
    have h1 : (γ⁻¹).1.map ((↑) : ℤ → ZMod p) = 1 := by
      rw [← h_step_hyp_26672, map_inv, show red γ = 1 from Subtype.ext hγ, inv_one,
        Matrix.SpecialLinearGroup.coe_one]
    have e := prod_zmod_mem_of_prime_lem_4 hT.val_fld_6510 (IsCoreArithmeticLePred110 i) p (CoreArithmeticNs3092 i) (matrix_linear_eq_lem_2192 i) (fun h => ιM (matrixDef_390 i h)) μ₀ γ z
    simp only [h1, Matrix.one_mulVec] at e
    exact e
  have matrix_linear_eq_lem_5150 : ∀ i (γ : SL(2, ℤ)), ∃ (B : ℕ) (φ : ℕ → ℂ), PolynomialRingsNs2194 p B (fun z => T i (γ • z)) φ ∧
      ∀ k, ∃ h : φ k ∈ ιM.fieldRange, primeSpectrumDef_58 ιM w' ⟨φ k, h⟩ ≤ 1 := by
    intro i γ
    obtain ⟨B, φ, hφ, hE⟩ := prod_exists_of_prime_zmod_lem hT.val_fld_4086 (IsCoreArithmeticLePred110 i) A h_step_hyp_34308
      (CoreArithmeticNs3092 i) (fun h => (red γ⁻¹).1.mulVec (matrix_linear_eq_lem_2192 i h)) (fun h hh => h_cont_hyp_126 _ _ (h_mem_hyp_568 i h hh).1)
      (fun h => ιM (matrixDef_390 i h)) (fun h hh => h_step_hyp_34608 _ (h_mem_hyp_568 i h hh).2.2.2) μ₀
    refine ⟨B, φ, ?_, fun k => h_mem_hyp_4012 _ (hφ k)⟩
    convert hE using 2 with z
    exact prod_zmod_mem_of_prime_lem_4 hT.val_fld_6510 (IsCoreArithmeticLePred110 i) p (CoreArithmeticNs3092 i) (matrix_linear_eq_lem_2192 i) (fun h => ιM (matrixDef_390 i h)) μ₀ γ z
  have h_step_hyp_47216 : ∀ i (γ : SL(2, ℤ)), (∀ δ : SL(2, ℤ), δ.1.map ((↑) : ℤ → ZMod p) = 1 →
      δ • τ₀ i ≠ γ • τ₀ i) → ∃ C r₀ : ℝ, 0 < r₀ ∧ ∀ (z : ℍ) (ε : ℝ), ε < r₀ →
        dist z (γ • τ₀ i) ≤ ε → ‖T i z‖ ≤ C * ε ^ (N * H.card) := by
    intro i γ hγ
    have hh := val_fld_4034 i γ hγ
    obtain ⟨-, -, h_exp_le_hyp_16, -⟩ := h_mem_hyp_568 i _ hh
    have h_step_hyp_28838 := hT.val_fld_6510 (IsCoreArithmeticLePred110 i) p γ (((red γ)⁻¹).1.mulVec (matrix_linear_eq_lem_2192 i (red γ))) (τ₀ i)
    rw [← h_step_hyp_26672, Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
      Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec] at h_step_hyp_28838
    rw [h_step_hyp_38418]
    exact norm_prod_le_of_prime_zmod_lem hT.val_fld_4086 (IsCoreArithmeticLePred110 i) (CoreArithmeticNs3092 i) (matrix_linear_eq_lem_2192 i)
      (fun h hh' => (h_mem_hyp_568 i h hh').1) (fun h => ιM (matrixDef_390 i h)) μ₀ hh (γ • τ₀ i) (by rw [h_exp_le_hyp_16, h_step_hyp_28838])
  obtain ⟨Q₂, h_eq_hyp_5318, h_val_hyp_54, h_step_hyp_57796, h_step_hyp_32882⟩ := matrix_linear_prop_of_prime_spectrum_matrix_lem hT.val_fld_1110 hprim hR ψ hψ
    ιM.fieldRange ιM.mem_fieldRange_self (primeSpectrumDef_58 ιM w') (abelian_heights_prop_of_prime_spectrum_lem_8 ιM w') H hH
    (h_step_hyp_24042 0) (h_step_hyp_24042 1) (matrix_linear_eq_lem_5150 0) (matrix_linear_eq_lem_5150 1) (h_step_hyp_47216 0) (h_step_hyp_47216 1)
  set tt : Fin 2 → M := fun i => ∏ h ∈ CoreArithmeticNs3092 i,
    (algebraMap L M (abelianHeightsDef_476 (IsCoreArithmeticLePred110 i) p (W i) (e i (matrix_linear_eq_lem_2192 i h))) - matrixDef_390 i h) ^ μ₀ with h_ne_hyp_304
  have h_step_hyp_3974 : ∀ i, ιM (tt i) = T i (τ i) := by
    intro i
    simp only [h_ne_hyp_304, hT', map_prod, map_pow, map_sub]
    refine Finset.prod_congr rfl fun h hh => ?_
    rw [← RingHom.comp_apply ιM, h_step_hyp_62016,
      abelian_heights_prop_of_prime_inj_lem_2 ι p (W i) (e i) (he i) (τ i) (hτ i) (hΔ i) (IsCoreArithmeticLePred110 i) (matrix_linear_eq_lem_2192 i h) (h_mem_hyp_568 i h hh).1]
  have htu : ∀ i, w'.valuation M (tt i) = 1 := by
    intro i
    simp only [h_ne_hyp_304, map_prod, map_pow]
    refine Finset.prod_eq_one fun h hh => ?_
    by_cases hi : i = s
    · rw [hi] at hh ⊢
      simp only [val_fld_6544, prop_fld_1970, hcM, h_le_hyp_916, ite_true] at hh ⊢
      obtain ⟨ha0, hab⟩ := convex_measure_prop_lem_1812 h hh
      rw [abelian_heights_prop_of_prime_spectrum_ideal_lem_8 hT ιM p h_le_hyp_1826 w' h_step_hyp_16442 c g₀ h_step_hyp_35514
        (fun v core_arithmetic_eq_lem_15176 => by rw [h_ne_zero_hyp_590 v core_arithmetic_eq_lem_15176, hg₀]) (as h) _ ha0 (h_cont_hyp_126 h⁻¹ _ ha0)
        (fun U hU e => hab U (by rw [hg₀]; exact hU) e), one_pow]
    · rw [hgs i hi] at hh ⊢
      simp only [val_fld_6544, prop_fld_1970, hcM, h_le_hyp_916, hsg.symm, ite_false] at hh ⊢
      obtain ⟨ha0, coeff_ne_zero_of_val_lem, hne'⟩ := h_le_hyp_8424 h hh
      obtain ⟨x, hx, hxv⟩ := h_step_hyp_10114 0 (complex_analytic_eq_lem_432 h) ha0
      have hxe : x = h_step_hyp_39456 (complex_analytic_eq_lem_432 h) := ιM.injective (by rw [hx, h_step_hyp_53978 _ ha0])
      have hsep := abelian_heights_prop_of_prime_spectrum_ideal_lem_2 hT ιM p h_le_hyp_1826 w' h_step_hyp_16442 (τ₀ g) j₀ prop_fld_236 h_val_hyp_84.1 h_val_hyp_84.2 h_step_hyp_39456 h_step_hyp_53978
        (complex_analytic_eq_lem_432 h) _ ha0 (h_cont_hyp_126 h⁻¹ _ ha0) (Ne.symm coeff_ne_zero_of_val_lem) (fun e => hne' (neg_eq_iff_eq_neg.2 e).symm)
      rw [hxe] at hxv
      have hd : algebraMap L M (abelianHeightsDef_476 0 p (W g) (e g (complex_analytic_eq_lem_432 h))) - h_step_hyp_39456 ((h⁻¹).1.mulVec (complex_analytic_eq_lem_432 h)) =
          (h_step_hyp_39456 (complex_analytic_eq_lem_432 h) - h_step_hyp_39456 ((h⁻¹).1.mulVec (complex_analytic_eq_lem_432 h))) -
            (h_step_hyp_39456 (complex_analytic_eq_lem_432 h) - algebraMap L M (abelianHeightsDef_476 0 p (W g) (e g (complex_analytic_eq_lem_432 h)))) := by
        ring
      rw [hd, Valuation.map_sub_eq_of_lt_left _ (by rw [hsep, Valuation.map_sub_swap]; exact hxv),
        hsep, one_pow]
  set coreArithmeticDef_1016 := ιM.rangeRestrictFieldEquiv with heR
  have h_step_hyp_58092 : ∀ k : ιM.fieldRange, ιM (coreArithmeticDef_1016.symm k) = k := fun k =>
    congrArg Subtype.val (coreArithmeticDef_1016.apply_symm_apply k)
  set prodDef_92 : M := algebraMap L M (algebraMap K L (jInv (W s))) with h_step_hyp_38410
  have h_val_le_hyp_20 : w'.valuation M prodDef_92 ≤ 1 := by
    have h := w'.valuation_le_one (K := M) (c : 𝓞 M)
    rw [h_step_hyp_38410, hjc, map_natCast, map_natCast]
    simpa using h
  set X' : Fin 2 → Polynomial M := fun i => if i = s then Polynomial.C prodDef_92 else Polynomial.X with hX'
  set σ' : MvPolynomial (Fin 2) ιM.fieldRange →+* Polynomial M :=
    MvPolynomial.eval₂Hom (Polynomial.C.comp (coreArithmeticDef_1016.symm : ιM.fieldRange →+* M)) X' with hσ'
  have IsPolyCoeffNatDegLePred6 : (Q₂.map σ').natDegree = Q₂.natDegree := h_eq_hyp_5318.natDegree_map σ'
  refine ⟨Q₂.map σ', tt 0 * tt 1, h_eq_hyp_5318.map σ', fun i k => ?_,
    by rw [map_mul, htu 0, htu 1, one_mul], ?_, fun i => ?_⟩
  ·
    set O := (w'.valuation M).integer
    have h_poly_mem_hyp_6 : ∀ j, X' j ∈ Polynomial.lifts O.subtype := by
      intro j
      by_cases hj : j = s
      · simp only [hX', hj, ite_true]
        exact Polynomial.C_mem_lifts O.subtype ⟨prodDef_92, h_val_le_hyp_20⟩
      · simp only [hX', hj, ite_false]
        exact Polynomial.X_mem_lifts O.subtype
    have hmem : σ' (Q₂.coeff i) ∈ Polynomial.lifts O.subtype := by
      rw [(Q₂.coeff i).as_sum, map_sum]
      refine Subsemiring.sum_mem _ fun e _ => ?_
      rw [hσ', MvPolynomial.eval₂Hom_monomial]
      refine Subsemiring.mul_mem _ ?_ (Subsemiring.prod_mem _ fun j _ => Subsemiring.pow_mem _ (h_poly_mem_hyp_6 j) _)
      have core_arithmetic_eq_lem_15176 : w'.valuation M (coreArithmeticDef_1016.symm ((Q₂.coeff i).coeff e)) ≤ 1 :=
        (WithZeroMulInt.toNNReal_le_one_iff one_lt_two).1 (h_val_hyp_54 i e)
      exact Polynomial.C_mem_lifts O.subtype ⟨_, core_arithmetic_eq_lem_15176⟩
    obtain ⟨y, hy⟩ := (Polynomial.lifts_iff_coeff_lifts _).1 hmem k
    rw [Polynomial.coeff_map, ← hy]
    exact y.2
  ·
    have h₁ : ∀ i, discrMatrixDef (τ i) ∈ ιM.fieldRange := fun i => by
      rw [h_step_hyp_45132 i]
      exact ιM.mem_fieldRange_self _
    have hy : R ψ (τ 0) (τ 1) * T 0 (τ 0) * T 1 (τ 1) ∈ ιM.fieldRange := by
      rw [← h_step_hyp_3974 0, ← h_step_hyp_3974 1, ← hρ, ← h_step_hyp_62016, RingHom.comp_apply, ← map_mul, ← map_mul]
      exact ιM.mem_fieldRange_self _
    have hyv : algebraMap L M ρ * (tt 0 * tt 1) = (coreArithmeticDef_1016.symm : ιM.fieldRange →+* M) ⟨_, hy⟩ := by
      apply ιM.injective
      rw [RingEquiv.coe_toRingHom, h_step_hyp_58092]
      change _ = R ψ (τ 0) (τ 1) * T 0 (τ 0) * T 1 (τ 1)
      rw [map_mul, map_mul, h_step_hyp_3974 0, h_step_hyp_3974 1, ← RingHom.comp_apply ιM, h_step_hyp_62016, hρ, mul_assoc]
    set Φ : MvPolynomial (Fin 2) ιM.fieldRange →+* M := MvPolynomial.eval₂Hom
      (coreArithmeticDef_1016.symm : ιM.fieldRange →+* M) fun i => algebraMap L M (algebraMap K L (jInv (W i))) with hΦ
    have h_le_hyp_2018 : (Polynomial.evalRingHom (algebraMap L M (algebraMap K L (jInv (W g))))).comp σ' = Φ := by
      refine MvPolynomial.ringHom_ext (fun a => by simp [hσ', hΦ]) fun j => ?_
      by_cases hj : j = s
      · rw [hj]
        simp [hσ', hΦ, hX', h_step_hyp_38410]
      · rw [hgs j hj]
        simp [hσ', hΦ, hX', hsg.symm]
    have h_eq_hyp_5178 : (coreArithmeticDef_1016.symm : ιM.fieldRange →+* M).comp (MvPolynomial.eval ![⟨_, h₁ 0⟩, ⟨_, h₁ 1⟩]) = Φ := by
      refine MvPolynomial.ringHom_ext (fun a => by simp [hΦ]) fun j => ?_
      apply ιM.injective
      fin_cases j <;> simp [hΦ, h_step_hyp_58092, h_step_hyp_45132]
    rw [Polynomial.map_map, h_le_hyp_2018, ← h_eq_hyp_5178, ← Polynomial.map_map, Polynomial.eval_map, hyv,
      Polynomial.eval₂_at_apply, h_step_hyp_32882 (τ 0) (τ 1) (h₁ 0) (h₁ 1) hy, map_zero]
  ·
    obtain ⟨C, r₀, hr₀, supp_coeff_le_of_mvpoly_poly_lem_80⟩ := h_step_hyp_57796 i
    refine ⟨C, r₀, hr₀, fun z ε hε hz => ?_⟩
    have hε0 : 0 ≤ ε := dist_nonneg.trans hz
    set submoduleDef_176 : Fin 2 → ℍ := fun j => if j = s then τ₀ s else z with h_eq_hyp_7932
    have hd : ∀ j, dist (submoduleDef_176 j) (τ₀ j) ≤ ε := by
      intro j
      by_cases hj : j = s
      · simp only [h_eq_hyp_7932, hj, ite_true, dist_self]
        exact hε0
      · simp only [h_eq_hyp_7932, hj, ite_false]
        rw [hgs j hj]
        exact hz
    have abelianHeightsDef_556 : ∀ j, (![discrMatrixDef (submoduleDef_176 0), discrMatrixDef (submoduleDef_176 1)] : Fin 2 → ℂ) j = discrMatrixDef (submoduleDef_176 j) := by
      intro j
      fin_cases j <;> rfl
    have hhom : (Polynomial.evalRingHom (discrMatrixDef z)).comp ((Polynomial.mapRingHom ιM).comp σ') =
        (MvPolynomial.eval ![discrMatrixDef (submoduleDef_176 0), discrMatrixDef (submoduleDef_176 1)]).comp (MvPolynomial.map ιM.fieldRange.subtype) := by
      refine MvPolynomial.ringHom_ext (fun a => by simp [hσ', h_step_hyp_58092]) fun j => ?_
      simp only [RingHom.comp_apply, MvPolynomial.map_X, MvPolynomial.eval_X, abelianHeightsDef_556]
      by_cases hj : j = s
      · simp only [hσ', MvPolynomial.eval₂Hom_X', hX', hj, ite_true, h_eq_hyp_7932, Polynomial.coe_mapRingHom,
          Polynomial.map_C, Polynomial.coe_evalRingHom, Polynomial.eval_C, h_step_hyp_38410, ← h_step_hyp_45132, h_mem_hyp_4058]
      · simp only [hσ', MvPolynomial.eval₂Hom_X', hX', hj, ite_false, h_eq_hyp_7932, Polynomial.coe_mapRingHom,
          Polynomial.map_X, Polynomial.coe_evalRingHom, Polynomial.eval_X]
    have zmodDef_48 : (((Q₂.map σ').coeff i).map ιM).eval (discrMatrixDef z) =
        MvPolynomial.eval ![discrMatrixDef (submoduleDef_176 0), discrMatrixDef (submoduleDef_176 1)] (MvPolynomial.map ιM.fieldRange.subtype (Q₂.coeff i)) := by
      rw [Polynomial.coeff_map]
      exact congrArg (fun φ => φ (Q₂.coeff i)) hhom
    rw [zmodDef_48, IsPolyCoeffNatDegLePred6]
    have h := supp_coeff_le_of_mvpoly_poly_lem_80 (submoduleDef_176 0) (submoduleDef_176 1) ε hε (hd 0) (hd 1)
    rwa [h_step_hyp_38418] at h

end Corollaries
