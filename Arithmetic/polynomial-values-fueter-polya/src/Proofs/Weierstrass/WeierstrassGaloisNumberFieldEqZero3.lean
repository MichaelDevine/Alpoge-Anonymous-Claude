module
public import Proofs.Weierstrass.WeierstrassNumberFieldMatrix17
public import Proofs.NumberField.NumberFieldValuationMvpoly16
public import Proofs.NumberField.NumberFieldValuationPoly3
public import Proofs.NumberField.NumberFieldMatrixRingHomEq11
public import Proofs.NumberField.NumberFieldMatrixSubringEqZero4
public import Proofs.NumberField.NumberFieldMatrixZmodNeZero
public import Proofs.NumberField.NumberFieldValuationMatrix2
public import Proofs.Weierstrass.WeierstrassNumberFieldMatrix7
public import Proofs.NumberField.NumberFieldMatrixDetNeZero6
public import Proofs.NumberField.NumberFieldValuationMvpolyMem3

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups NNReal

open Classical in
theorem poly_alg_hom_eq_zero_of_weierstrass_lem (hT : AuxStruct167) {K L : Type} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L] (ι : L →+* ℂ) (p : ℕ) [Fact p.Prime]
    (hp : 1000 ≤ p) (W : Fin 2 → WeierstrassCurve K) (hΔ : ∀ i, (W i).Δ ≠ 0)
    (e : ∀ i, (Fin 2 → ZMod p) →+ ((W i).baseChange L).toAffine.Point)
    (he : ∀ i, Function.Injective (e i) ∧ ∀ T, p • T = 0 → T ∈ (e i).range) (τ : Fin 2 → ℍ)
    (hτ : ∀ i, ∃ Λ : PeriodPair, weierstrassComplexDef_10 ((W i).map (ι.comp (algebraMap K L))) Λ ∧
      (τ i : ℂ) = Λ.ω₁ / Λ.ω₂ ∧ ∀ v : Fin 2 → ZMod p, v ≠ 0 →
        ι ((e i v).xRep 0) = Λ.weierstrassP (((v 0).val * Λ.ω₂ - (v 1).val * Λ.ω₁) / p) -
          ι (algebraMap K L (W i).b₂) / 12)
    {t : ZMod p} {N A r : ℕ} {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → aux_sym_540 p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → aux_sym_540 p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hR : AuxNs1031 t N A r b β n m R)
    (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (hψ : ψ.det = t) (ρ : L)
    (hρ : ι ρ = R ψ (τ 0) (τ 1)) (l : ℕ) (hl : l.Prime) (h_step_20083 : 5 ≤ l) (aux_sym_2101 : l ≠ p)
    {M : Type} [Field M] [NumberField M] [Algebra L M] (ιM : M →+* ℂ)
    (h_step_54900 : ιM.comp (algebraMap L M) = ι)
    (hζ : ∃ z : M, ιM z = zmodComplexDef_20 p)
    (aux_sym_7610 : ∀ (τ₀ : ℍ) (A : Matrix (Fin 2) (Fin 2) ℤ), A.det = l → aux_sym_9908 A τ₀ τ₀ →
      (∃ x : M, ιM x = aux_sym_10519 τ₀) ∧ ∀ (k : Fin 3) (v : Fin 2 → ZMod p), v ≠ 0 →
        ∃ x : M, ιM x = aux_sym_3180 k p * zmodComplexDef_17 k p v τ₀)
    (q : HeightOneSpectrum (𝓞 K)) (hq : Ideal.absNorm q.asIdeal = l)
    (w : HeightOneSpectrum (𝓞 L)) (hw : w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) = q.asIdeal)
    (w' : HeightOneSpectrum (𝓞 M)) (hw' : w'.asIdeal.comap (algebraMap (𝓞 L) (𝓞 M)) = w.asIdeal)
    (s g : Fin 2) (hsg : s ≠ g) (hjs : aux_sym_4971 (W s) = 0 ∨ aux_sym_4971 (W s) = 1728)
    (τ₀ : Fin 2 → ℍ) (h_step_52148 : τ₀ s = τ s) (A₀ : Matrix (Fin 2) (Fin 2) ℤ) (hA₀ : A₀.det = l)
    (h_step_19821 : aux_sym_9908 A₀ (τ₀ g) (τ₀ g)) (j₀ : M) (aux_sym_1391 : ιM j₀ = aux_sym_10519 (τ₀ g))
    (h_step_8903 : ∀ (k : Fin 3) (v : Fin 2 → ZMod p), v ≠ 0 → ∃ x : M,
      ιM x = aux_sym_3180 k p * zmodComplexDef_17 k p v (τ₀ g) ∧
      w'.valuation M (algebraMap L M (weierstrassAlgHomDef_6 k p (W g) (e g v)) - x) < 1)
    (X₀ : Matrix (Fin 2) (Fin 2) ℤ) (h_step_36059 : aux_sym_9908 X₀ (τ₀ 0) (τ₀ 1)) (K₀ : ℕ)
    (h_step_34893 : ∀ k : ℕ, 1 ≤ k → k ≤ K₀ → AuxNs1222 ψ ((k : ℤ) • X₀))
    (h_step_14551 : w'.valuation M j₀ = 1 ∧ w'.valuation M (j₀ - 1728) = 1) :
    ∃ (Q : Polynomial (Polynomial M)) (aux_sym_8983 : M), Q.Monic ∧
      (∀ i k, w'.valuation M ((Q.coeff i).coeff k) ≤ 1) ∧ w'.valuation M aux_sym_8983 = 1 ∧
      (Q.map (Polynomial.evalRingHom (algebraMap L M (algebraMap K L (aux_sym_4971 (W g)))))).eval
        (algebraMap L M ρ * aux_sym_8983) = 0 ∧
      ∀ i, ∃ C δ : ℝ, 0 < δ ∧ ∀ (z : ℍ) (ε : ℝ), ε < δ → dist z (τ₀ g) ≤ ε →
        ‖((Q.coeff i).map ιM).eval (aux_sym_10519 z)‖ ≤ C * ε ^ ((Q.natDegree - i) * (N * K₀)) := by
  classical
  have h_step_6784 : 7 ≤ p := by omega
  have h_step_14477 := of_number_field_ideal_lem_2 (Fact.out : p.Prime) hl h_step_20083 aux_sym_2101 q hq w hw w' hw'
  obtain ⟨⟨h_step_45437, hprim⟩, A, h_step_30234, h_step_30498, h_step_51612⟩ := subring_complex_le_of_number_field_lem ιM w' p hζ
  obtain ⟨H, h_step_33923, hH⟩ := matrix_finset_eq_of_zmod_lem_2 ψ h_step_36059 K₀ h_step_34893
  set μ₀ := N * K₀ with hμ₀
  set red : SL(2, ℤ) →* SL(2, ZMod p) :=
    Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod p)) with h_step_19050
  have h_step_23599 : ∀ γ : SL(2, ℤ),
      ((red γ : SL(2, ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)) = γ.1.map ((↑) : ℤ → ZMod p) :=
    fun γ => rfl
  have h_step_27897 : ∀ (h : SL(2, ZMod p)) (v : Fin 2 → ZMod p), v ≠ 0 → h.1.mulVec v ≠ 0 := by
    intro h v aux_sym_6589 e
    apply aux_sym_6589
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
  have h_step_39851 : ∀ i, aux_sym_10519 (τ i) = ιM (algebraMap L M (algebraMap K L (aux_sym_4971 (W i)))) := by
    intro i
    obtain ⟨Λ, hΛ, h_step_25667, -⟩ := hτ i
    rw [eq_of_weierstrass_complex_lem_7 hT.aux_sym_4549 _
      (by rw [WeierstrassCurve.map_Δ]; exact (map_ne_zero _).2 (hΔ i)) Λ hΛ (τ i) h_step_25667,
      ← RingHom.comp_apply ιM, h_step_54900, aux_sym_4971, aux_sym_4971, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ,
      map_div₀, map_pow]
    simp [map_div₀, map_pow]
  obtain ⟨c, hc, hjc⟩ : ∃ c : ℕ, (c = 0 ∨ c = 1728) ∧ aux_sym_4971 (W s) = c := by
    rcases hjs with h | h
    · exact ⟨0, Or.inl rfl, by simpa using h⟩
    · exact ⟨1728, Or.inr rfl, by rw [h]; norm_num⟩
  have h_step_36960 : aux_sym_10519 (τ s) = c := by rw [h_step_39851, hjc, map_natCast, map_natCast, map_natCast]
  obtain ⟨g₀, hg₀⟩ := aux_eq_lem_389 hT.aux_sym_1287 hc h_step_36960
  set k' := auxDef_13531 c with hk'
  set aux_sym_5784 : Finset SL(2, ZMod p) :=
    Finset.univ.filter fun h => ∀ U : SL(2, ℤ), U • τ s = τ s → red U ≠ h with h_step_54115
  have h_step_34552 : ∀ h ∈ aux_sym_5784, ∃ a : Fin 2 → ZMod p, a ≠ 0 ∧ ∀ U : SL(2, ℤ), U • τ s = τ s →
      (h⁻¹).1.mulVec a ≠ (U.1.map ((↑) : ℤ → ZMod p)).mulVec a := by
    intro h hh
    rw [h_step_54115, Finset.mem_filter] at hh
    rw [hg₀]
    exact matrix_zmod_ne_zero_of_prime_lem h_step_6784 c g₀ h fun U hU e =>
      hh.2 U (by rw [hg₀]; exact hU) (Subtype.ext e)
  set aux_sym_4990 : Finset SL(2, ZMod p) := Finset.univ.filter fun h => h ≠ 1 ∧ h ≠ -1 with h_step_52683
  have h_step_33035 : ∀ h ∈ aux_sym_4990, ∃ a : Fin 2 → ZMod p, a ≠ 0 ∧ (h⁻¹).1.mulVec a ≠ a ∧
      (h⁻¹).1.mulVec a ≠ -a := by
    intro h hh
    rw [h_step_52683, Finset.mem_filter] at hh
    refine matrix_zmod_ne_zero_of_prime_lem_2 h⁻¹ (inv_ne_one.2 hh.2.1) fun e => hh.2.2 ?_
    rw [← inv_inv h, e]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  choose! as aux_sym_10975 using h_step_34552
  choose! aux_sym_4870 h_step_30175 using h_step_33035
  obtain ⟨h_step_34860, h_step_47771⟩ : ∃ h_step_14826 : (Fin 2 → ZMod p) → M, ∀ v, v ≠ 0 →
      ιM (h_step_14826 v) = aux_sym_3180 0 p * zmodComplexDef_17 0 p v (τ₀ g) := by
    choose! f hf using (aux_sym_7610 (τ₀ g) A₀ hA₀ h_step_19821).2 0
    exact ⟨f, hf⟩
  set h_step_31312 : (Fin 2 → ZMod p) → M := fun v => algebraMap L M (weierstrassAlgHomDef_6 k' p (W s) (e s v)) with h_step_49291
  have h_step_16896 : ∀ v, v ≠ 0 → ιM (h_step_31312 v) = aux_sym_3180 k' p * zmodComplexDef_17 k' p v (τ s) := by
    intro v aux_sym_6589
    change (ιM.comp (algebraMap L M)) _ = _
    rw [h_step_54900]
    exact eq_of_weierstrass_number_field_lem_3 ι p (W s) (e s) (he s) (τ s) (hτ s) (hΔ s) k' v aux_sym_6589
  set aux_sym_2730 : Fin 2 → Fin 3 := fun i => if i = s then k' else 0 with h_step_3248
  set aux_sym_8373 : Fin 2 → Finset SL(2, ZMod p) := fun i => if i = s then aux_sym_5784 else aux_sym_4990 with aux_sym_10652
  set aux_sym_1895 : Fin 2 → SL(2, ZMod p) → Fin 2 → ZMod p := fun i => if i = s then as else aux_sym_4870 with aux_sym_9233
  set aux_sym_3979 : Fin 2 → SL(2, ZMod p) → M := fun i h =>
    if i = s then h_step_31312 ((h⁻¹).1.mulVec (as h)) else h_step_34860 ((h⁻¹).1.mulVec (aux_sym_4870 h)) with hcM
  have h_step_6957 : ∀ i, ∀ h ∈ aux_sym_8373 i, aux_sym_1895 i h ≠ 0 ∧ (h⁻¹).1.mulVec (aux_sym_1895 i h) ≠ 0 ∧
      ιM (aux_sym_3979 i h) = aux_sym_3180 (aux_sym_2730 i) p * zmodComplexDef_17 (aux_sym_2730 i) p ((h⁻¹).1.mulVec (aux_sym_1895 i h)) (τ₀ i) ∧
      w'.valuation M (aux_sym_3979 i h) ≤ 1 := by
    intro i h hh
    by_cases hi : i = s
    · rw [hi] at hh ⊢
      simp only [aux_sym_10652, aux_sym_9233, hcM, h_step_3248, ite_true] at hh ⊢
      have ha0 := (aux_sym_10975 h hh).1
      have aux_sym_989 := h_step_27897 h⁻¹ _ ha0
      have hC : IsIntegral ℤ (ιM.toIntAlgHom (h_step_31312 ((h⁻¹).1.mulVec (as h)))) := by
        rw [RingHom.toIntAlgHom_apply, h_step_16896 _ aux_sym_989]
        refine complex_of_zmod_prime_lem hT k' p ?_ aux_sym_989
        rw [h_step_36960]
        simpa using isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := (c : ℤ))
      refine ⟨ha0, aux_sym_989, by rw [h_step_16896 _ aux_sym_989, h_step_52148], ?_⟩
      exact w'.valuation_le_one (K := M) (⟨_, (isIntegral_algHom_iff _ ιM.injective).1 hC⟩ : 𝓞 M)
    · rw [hgs i hi] at hh ⊢
      simp only [aux_sym_10652, aux_sym_9233, hcM, h_step_3248, hsg.symm, ite_false] at hh ⊢
      have ha0 := (h_step_30175 h hh).1
      have aux_sym_989 := h_step_27897 h⁻¹ _ ha0
      exact ⟨ha0, aux_sym_989, h_step_47771 _ aux_sym_989, le_of_number_field_matrix_lem_2 hT ιM p w' hl (τ₀ g) A₀ hA₀ h_step_19821 0
        _ aux_sym_989 _ (h_step_47771 _ aux_sym_989)⟩
  have aux_sym_6735 : ∀ i (γ : SL(2, ℤ)), (∀ δ : SL(2, ℤ), δ.1.map ((↑) : ℤ → ZMod p) = 1 →
      δ • τ₀ i ≠ γ • τ₀ i) → red γ ∈ aux_sym_8373 i := by
    intro i γ hγ
    by_cases hi : i = s
    · rw [hi, h_step_52148] at hγ
      rw [hi]
      simp only [aux_sym_10652, ite_true]
      rw [h_step_54115, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun U hU h_step_21345 => hγ (γ * U⁻¹) ?_ ?_⟩
      · rw [← h_step_23599, map_mul, map_inv, h_step_21345, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
      · rw [mul_smul, inv_smul_eq_iff.2 hU.symm]
    · rw [hgs i hi] at hγ ⊢
      simp only [aux_sym_10652, hsg.symm, ite_false]
      rw [h_step_52683, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun e => hγ γ ?_ rfl, fun e => hγ (-γ) ?_ (ModularGroup.SL_neg_smul _ _)⟩
      · rw [← h_step_23599, e]
        rfl
      · rw [Matrix.SpecialLinearGroup.coe_neg, Matrix.map_neg _ (fun a => Int.cast_neg a), ← h_step_23599,
          e, Matrix.SpecialLinearGroup.coe_neg, Matrix.SpecialLinearGroup.coe_one, neg_neg]
  set T : Fin 2 → ℍ → ℂ := fun i z => ∏ h ∈ aux_sym_8373 i,
    ((aux_sym_3180 (aux_sym_2730 i) p : ℂ) * zmodComplexDef_17 (aux_sym_2730 i) p (aux_sym_1895 i h) z - ιM (aux_sym_3979 i h)) ^ μ₀ with hT'
  have h_step_21305 : ∀ i (γ : SL(2, ℤ)), γ.1.map ((↑) : ℤ → ZMod p) = 1 → ∀ z, T i (γ • z) = T i z := by
    intro i γ hγ z
    have h1 : (γ⁻¹).1.map ((↑) : ℤ → ZMod p) = 1 := by
      rw [← h_step_23599, map_inv, show red γ = 1 from Subtype.ext hγ, inv_one,
        Matrix.SpecialLinearGroup.coe_one]
    have e := matrix_zmod_mem_of_prime_lem hT.fld_2885 (aux_sym_2730 i) p (aux_sym_8373 i) (aux_sym_1895 i) (fun h => ιM (aux_sym_3979 i h)) μ₀ γ z
    simp only [h1, Matrix.one_mulVec] at e
    exact e
  have aux_sym_4200 : ∀ i (γ : SL(2, ℤ)), ∃ (B : ℕ) (φ : ℕ → ℂ), AuxNs6518 p B (fun z => T i (γ • z)) φ ∧
      ∀ k, ∃ h : φ k ∈ ιM.fieldRange, numberFieldValuationRingHomDef_5 ιM w' ⟨φ k, h⟩ ≤ 1 := by
    intro i γ
    obtain ⟨B, φ, hφ, hE⟩ := complex_prod_mem_of_subring_lem hT.fld_1800 (aux_sym_2730 i) A h_step_30234
      (aux_sym_8373 i) (fun h => (red γ⁻¹).1.mulVec (aux_sym_1895 i h)) (fun h hh => h_step_27897 _ _ (h_step_6957 i h hh).1)
      (fun h => ιM (aux_sym_3979 i h)) (fun h hh => h_step_30498 _ (h_step_6957 i h hh).2.2.2) μ₀
    refine ⟨B, φ, ?_, fun k => h_step_51612 _ (hφ k)⟩
    convert hE using 2 with z
    exact matrix_zmod_mem_of_prime_lem hT.fld_2885 (aux_sym_2730 i) p (aux_sym_8373 i) (aux_sym_1895 i) (fun h => ιM (aux_sym_3979 i h)) μ₀ γ z
  have h_step_41736 : ∀ i (γ : SL(2, ℤ)), (∀ δ : SL(2, ℤ), δ.1.map ((↑) : ℤ → ZMod p) = 1 →
      δ • τ₀ i ≠ γ • τ₀ i) → ∃ C r₀ : ℝ, 0 < r₀ ∧ ∀ (z : ℍ) (ε : ℝ), ε < r₀ →
        dist z (γ • τ₀ i) ≤ ε → ‖T i z‖ ≤ C * ε ^ (N * H.card) := by
    intro i γ hγ
    have hh := aux_sym_6735 i γ hγ
    obtain ⟨-, -, h_step_8070, -⟩ := h_step_6957 i _ hh
    have h_step_25479 := hT.fld_2885 (aux_sym_2730 i) p γ (((red γ)⁻¹).1.mulVec (aux_sym_1895 i (red γ))) (τ₀ i)
    rw [← h_step_23599, Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
      Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec] at h_step_25479
    rw [h_step_33923]
    exact complex_dist_le_of_zmod_lem hT.fld_1800 (aux_sym_2730 i) (aux_sym_8373 i) (aux_sym_1895 i)
      (fun h hh' => (h_step_6957 i h hh').1) (fun h => ιM (aux_sym_3979 i h)) μ₀ hh (γ • τ₀ i) (by rw [h_step_8070, h_step_25479])
  obtain ⟨Q₂, h_step_30683, h_step_8600, h_step_51154, h_step_28980⟩ := mvpoly_poly_eq_zero_of_valuation_lem hT.fld_514 hprim hR ψ hψ
    ιM.fieldRange ιM.mem_fieldRange_self (numberFieldValuationRingHomDef_5 ιM w') (of_number_field_ring_hom_lem_4 ιM w') H hH
    (h_step_21305 0) (h_step_21305 1) (aux_sym_4200 0) (aux_sym_4200 1) (h_step_41736 0) (h_step_41736 1)
  set tt : Fin 2 → M := fun i => ∏ h ∈ aux_sym_8373 i,
    (algebraMap L M (weierstrassAlgHomDef_6 (aux_sym_2730 i) p (W i) (e i (aux_sym_1895 i h))) - aux_sym_3979 i h) ^ μ₀ with h_step_36891
  have h_step_3491 : ∀ i, ιM (tt i) = T i (τ i) := by
    intro i
    simp only [h_step_36891, hT', map_prod, map_pow, map_sub]
    refine Finset.prod_congr rfl fun h hh => ?_
    rw [← RingHom.comp_apply ιM, h_step_54900,
      eq_of_weierstrass_number_field_lem_3 ι p (W i) (e i) (he i) (τ i) (hτ i) (hΔ i) (aux_sym_2730 i) (aux_sym_1895 i h) (h_step_6957 i h hh).1]
  have htu : ∀ i, w'.valuation M (tt i) = 1 := by
    intro i
    simp only [h_step_36891, map_prod, map_pow]
    refine Finset.prod_eq_one fun h hh => ?_
    by_cases hi : i = s
    · rw [hi] at hh ⊢
      simp only [aux_sym_10652, aux_sym_9233, hcM, h_step_3248, ite_true] at hh ⊢
      obtain ⟨ha0, hab⟩ := aux_sym_10975 h hh
      rw [eq_of_number_field_matrix_lem_8 hT ιM p h_step_6784 w' h_step_14477 c g₀ h_step_31312
        (fun v aux_sym_6589 => by rw [h_step_16896 v aux_sym_6589, hg₀]) (as h) _ ha0 (h_step_27897 h⁻¹ _ ha0)
        (fun U hU e => hab U (by rw [hg₀]; exact hU) e), one_pow]
    · rw [hgs i hi] at hh ⊢
      simp only [aux_sym_10652, aux_sym_9233, hcM, h_step_3248, hsg.symm, ite_false] at hh ⊢
      obtain ⟨ha0, aux_sym_8036, hne'⟩ := h_step_30175 h hh
      obtain ⟨x, hx, hxv⟩ := h_step_8903 0 (aux_sym_4870 h) ha0
      have hxe : x = h_step_34860 (aux_sym_4870 h) := ιM.injective (by rw [hx, h_step_47771 _ ha0])
      have hsep := eq_of_number_field_ring_hom_lem_4 hT ιM p h_step_6784 w' h_step_14477 (τ₀ g) j₀ aux_sym_1391 h_step_14551.1 h_step_14551.2 h_step_34860 h_step_47771
        (aux_sym_4870 h) _ ha0 (h_step_27897 h⁻¹ _ ha0) (Ne.symm aux_sym_8036) (fun e => hne' (neg_eq_iff_eq_neg.2 e).symm)
      rw [hxe] at hxv
      have hd : algebraMap L M (weierstrassAlgHomDef_6 0 p (W g) (e g (aux_sym_4870 h))) - h_step_34860 ((h⁻¹).1.mulVec (aux_sym_4870 h)) =
          (h_step_34860 (aux_sym_4870 h) - h_step_34860 ((h⁻¹).1.mulVec (aux_sym_4870 h))) -
            (h_step_34860 (aux_sym_4870 h) - algebraMap L M (weierstrassAlgHomDef_6 0 p (W g) (e g (aux_sym_4870 h)))) := by
        ring
      rw [hd, Valuation.map_sub_eq_of_lt_left _ (by rw [hsep, Valuation.map_sub_swap]; exact hxv),
        hsep, one_pow]
  set aux_sym_3783 := ιM.rangeRestrictFieldEquiv with heR
  have h_step_51394 : ∀ k : ιM.fieldRange, ιM (aux_sym_3783.symm k) = k := fun k =>
    congrArg Subtype.val (aux_sym_3783.apply_symm_apply k)
  set aux_sym_6248 : M := algebraMap L M (algebraMap K L (aux_sym_4971 (W s))) with h_step_33913
  have h_step_37449 : w'.valuation M aux_sym_6248 ≤ 1 := by
    have h := w'.valuation_le_one (K := M) (c : 𝓞 M)
    rw [h_step_33913, hjc, map_natCast, map_natCast]
    simpa using h
  set X' : Fin 2 → Polynomial M := fun i => if i = s then Polynomial.C aux_sym_6248 else Polynomial.X with hX'
  set σ' : MvPolynomial (Fin 2) ιM.fieldRange →+* Polynomial M :=
    MvPolynomial.eval₂Hom (Polynomial.C.comp (aux_sym_3783.symm : ιM.fieldRange →+* M)) X' with hσ'
  have aux_sym_8921 : (Q₂.map σ').natDegree = Q₂.natDegree := h_step_30683.natDegree_map σ'
  refine ⟨Q₂.map σ', tt 0 * tt 1, h_step_30683.map σ', fun i k => ?_,
    by rw [map_mul, htu 0, htu 1, one_mul], ?_, fun i => ?_⟩
  ·
    set O := (w'.valuation M).integer
    have h_step_49609 : ∀ j, X' j ∈ Polynomial.lifts O.subtype := by
      intro j
      by_cases hj : j = s
      · simp only [hX', hj, ite_true]
        exact Polynomial.C_mem_lifts O.subtype ⟨aux_sym_6248, h_step_37449⟩
      · simp only [hX', hj, ite_false]
        exact Polynomial.X_mem_lifts O.subtype
    have hmem : σ' (Q₂.coeff i) ∈ Polynomial.lifts O.subtype := by
      rw [(Q₂.coeff i).as_sum, map_sum]
      refine Subsemiring.sum_mem _ fun e _ => ?_
      rw [hσ', MvPolynomial.eval₂Hom_monomial]
      refine Subsemiring.mul_mem _ ?_ (Subsemiring.prod_mem _ fun j _ => Subsemiring.pow_mem _ (h_step_49609 j) _)
      have aux_sym_6589 : w'.valuation M (aux_sym_3783.symm ((Q₂.coeff i).coeff e)) ≤ 1 :=
        (WithZeroMulInt.toNNReal_le_one_iff one_lt_two).1 (h_step_8600 i e)
      exact Polynomial.C_mem_lifts O.subtype ⟨_, aux_sym_6589⟩
    obtain ⟨y, hy⟩ := (Polynomial.lifts_iff_coeff_lifts _).1 hmem k
    rw [Polynomial.coeff_map, ← hy]
    exact y.2
  ·
    have h₁ : ∀ i, aux_sym_10519 (τ i) ∈ ιM.fieldRange := fun i => by
      rw [h_step_39851 i]
      exact ιM.mem_fieldRange_self _
    have hy : R ψ (τ 0) (τ 1) * T 0 (τ 0) * T 1 (τ 1) ∈ ιM.fieldRange := by
      rw [← h_step_3491 0, ← h_step_3491 1, ← hρ, ← h_step_54900, RingHom.comp_apply, ← map_mul, ← map_mul]
      exact ιM.mem_fieldRange_self _
    have hyv : algebraMap L M ρ * (tt 0 * tt 1) = (aux_sym_3783.symm : ιM.fieldRange →+* M) ⟨_, hy⟩ := by
      apply ιM.injective
      rw [RingEquiv.coe_toRingHom, h_step_51394]
      change _ = R ψ (τ 0) (τ 1) * T 0 (τ 0) * T 1 (τ 1)
      rw [map_mul, map_mul, h_step_3491 0, h_step_3491 1, ← RingHom.comp_apply ιM, h_step_54900, hρ, mul_assoc]
    set Φ : MvPolynomial (Fin 2) ιM.fieldRange →+* M := MvPolynomial.eval₂Hom
      (aux_sym_3783.symm : ιM.fieldRange →+* M) fun i => algebraMap L M (algebraMap K L (aux_sym_4971 (W i))) with hΦ
    have h_step_7447 : (Polynomial.evalRingHom (algebraMap L M (algebraMap K L (aux_sym_4971 (W g))))).comp σ' = Φ := by
      refine MvPolynomial.ringHom_ext (fun a => by simp [hσ', hΦ]) fun j => ?_
      by_cases hj : j = s
      · rw [hj]
        simp [hσ', hΦ, hX', h_step_33913]
      · rw [hgs j hj]
        simp [hσ', hΦ, hX', hsg.symm]
    have h_step_30061 : (aux_sym_3783.symm : ιM.fieldRange →+* M).comp (MvPolynomial.eval ![⟨_, h₁ 0⟩, ⟨_, h₁ 1⟩]) = Φ := by
      refine MvPolynomial.ringHom_ext (fun a => by simp [hΦ]) fun j => ?_
      apply ιM.injective
      fin_cases j <;> simp [hΦ, h_step_51394, h_step_39851]
    rw [Polynomial.map_map, h_step_7447, ← h_step_30061, ← Polynomial.map_map, Polynomial.eval_map, hyv,
      Polynomial.eval₂_at_apply, h_step_28980 (τ 0) (τ 1) (h₁ 0) (h₁ 1) hy, map_zero]
  ·
    obtain ⟨C, r₀, hr₀, aux_sym_7917⟩ := h_step_51154 i
    refine ⟨C, r₀, hr₀, fun z ε hε hz => ?_⟩
    have hε0 : 0 ≤ ε := dist_nonneg.trans hz
    set aux_sym_5578 : Fin 2 → ℍ := fun j => if j = s then τ₀ s else z with h_step_45611
    have hd : ∀ j, dist (aux_sym_5578 j) (τ₀ j) ≤ ε := by
      intro j
      by_cases hj : j = s
      · simp only [h_step_45611, hj, ite_true, dist_self]
        exact hε0
      · simp only [h_step_45611, hj, ite_false]
        rw [hgs j hj]
        exact hz
    have aux_sym_7047 : ∀ j, (![aux_sym_10519 (aux_sym_5578 0), aux_sym_10519 (aux_sym_5578 1)] : Fin 2 → ℂ) j = aux_sym_10519 (aux_sym_5578 j) := by
      intro j
      fin_cases j <;> rfl
    have hhom : (Polynomial.evalRingHom (aux_sym_10519 z)).comp ((Polynomial.mapRingHom ιM).comp σ') =
        (MvPolynomial.eval ![aux_sym_10519 (aux_sym_5578 0), aux_sym_10519 (aux_sym_5578 1)]).comp (MvPolynomial.map ιM.fieldRange.subtype) := by
      refine MvPolynomial.ringHom_ext (fun a => by simp [hσ', h_step_51394]) fun j => ?_
      simp only [RingHom.comp_apply, MvPolynomial.map_X, MvPolynomial.eval_X, aux_sym_7047]
      by_cases hj : j = s
      · simp only [hσ', MvPolynomial.eval₂Hom_X', hX', hj, ite_true, h_step_45611, Polynomial.coe_mapRingHom,
          Polynomial.map_C, Polynomial.coe_evalRingHom, Polynomial.eval_C, h_step_33913, ← h_step_39851, h_step_52148]
      · simp only [hσ', MvPolynomial.eval₂Hom_X', hX', hj, ite_false, h_step_45611, Polynomial.coe_mapRingHom,
          Polynomial.map_X, Polynomial.coe_evalRingHom, Polynomial.eval_X]
    have aux_sym_1515 : (((Q₂.map σ').coeff i).map ιM).eval (aux_sym_10519 z) =
        MvPolynomial.eval ![aux_sym_10519 (aux_sym_5578 0), aux_sym_10519 (aux_sym_5578 1)] (MvPolynomial.map ιM.fieldRange.subtype (Q₂.coeff i)) := by
      rw [Polynomial.coeff_map]
      exact congrArg (fun φ => φ (Q₂.coeff i)) hhom
    rw [aux_sym_1515, aux_sym_8921]
    have h := aux_sym_7917 (aux_sym_5578 0) (aux_sym_5578 1) ε hε (hd 0) (hd 1)
    rwa [h_step_33923] at h

end AuxNs3019
