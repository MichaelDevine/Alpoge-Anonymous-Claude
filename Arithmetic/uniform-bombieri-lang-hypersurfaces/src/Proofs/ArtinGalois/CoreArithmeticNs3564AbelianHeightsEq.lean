module
public import Proofs.AbelianHeights.CoreArithmeticNs3564FinrankMatrixPrime

@[expose] public section

noncomputable section

namespace Corollaries.CoreArithmeticNs3564

open Corollaries Module Matrix
open scoped Classical

namespace ArtinGaloisNs2160

variable {F : Type} [Field F] {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime]
  {e : (Fin 2 → ZMod p) →+ SchemesCurvesStruct92 W}

private theorem abelian_heights_eq_lem_2160 (σ τ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (P : SchemesCurvesStruct92 W) :
    schemesCurvesDef_452 W (σ * τ) P = schemesCurvesDef_452 W σ (schemesCurvesDef_452 W τ P) := by
  cases P <;> rfl

private theorem abelian_heights_lt_lem_26 (P : SchemesCurvesStruct92 W) : schemesCurvesDef_452 W 1 P = P := by
  cases P <;> rfl

private theorem abelian_heights_mem_of_zmod_lem_4 (he : IsInjZmodEqZeroPred W p e)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (v : Fin 2 → ZMod p) :
    schemesCurvesDef_452 W σ (e v) ∈ e.range := by
  refine he.2 _ ?_
  have core_arithmetic_eq_lem_15176 : p • v = 0 := by
    ext i
    simp
  rw [← map_nsmul, ← map_nsmul, core_arithmetic_eq_lem_15176, map_zero, map_zero]

private def zmodZmodDef_36 (he : IsInjZmodEqZeroPred W p e) (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
    (v : Fin 2 → ZMod p) : Fin 2 → ZMod p :=
  Classical.choose (AddMonoidHom.mem_range.mp (abelian_heights_mem_of_zmod_lem_4 he σ v))

private theorem artin_galois_eq_of_zmod_lem_16 (he : IsInjZmodEqZeroPred W p e) (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
    (v : Fin 2 → ZMod p) : e (zmodZmodDef_36 he σ v) = schemesCurvesDef_452 W σ (e v) :=
  Classical.choose_spec (AddMonoidHom.mem_range.mp (abelian_heights_mem_of_zmod_lem_4 he σ v))

private def zmodDef_294 (he : IsInjZmodEqZeroPred W p e) (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) :
    (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p) where
  toFun := zmodZmodDef_36 he σ
  map_zero' := he.1 (by rw [artin_galois_eq_of_zmod_lem_16, map_zero, map_zero])
  map_add' v w := he.1 (by rw [map_add, artin_galois_eq_of_zmod_lem_16, artin_galois_eq_of_zmod_lem_16, artin_galois_eq_of_zmod_lem_16, map_add, map_add])

private def matrixZmodDef_20 (he : IsInjZmodEqZeroPred W p e) (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) :
    Matrix (Fin 2) (Fin 2) (ZMod p) :=
  LinearMap.toMatrix' ((zmodDef_294 he σ).toZModLinearMap p)

private theorem artin_galois_eq_of_zmod_lem_46 (he : IsInjZmodEqZeroPred W p e) (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
    (v : Fin 2 → ZMod p) : e (matrixZmodDef_20 he σ *ᵥ v) = schemesCurvesDef_452 W σ (e v) := by
  rw [matrixZmodDef_20, LinearMap.toMatrix'_mulVec]
  exact artin_galois_eq_of_zmod_lem_16 he σ v

private theorem artin_galois_eq_of_matrix_zmod_lem_2 {A B : Matrix (Fin 2) (Fin 2) (ZMod p)} (h : ∀ v, A *ᵥ v = B *ᵥ v) :
    A = B :=
  Matrix.toLin'.injective (LinearMap.ext fun v => by simpa using h v)

private def matrixZmodDef_16 (he : IsInjZmodEqZeroPred W p e) :
    (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) →* Matrix (Fin 2) (Fin 2) (ZMod p) where
  toFun := matrixZmodDef_20 he
  map_one' := artin_galois_eq_of_matrix_zmod_lem_2 fun v => he.1 (by rw [artin_galois_eq_of_zmod_lem_46, abelian_heights_lt_lem_26, one_mulVec])
  map_mul' σ τ := artin_galois_eq_of_matrix_zmod_lem_2 fun v => he.1 (by
    rw [artin_galois_eq_of_zmod_lem_46, ← mulVec_mulVec, artin_galois_eq_of_zmod_lem_46, artin_galois_eq_of_zmod_lem_46, abelian_heights_eq_lem_2160])

private def matrixZmodDef_40 (he : IsInjZmodEqZeroPred W p e) :
    (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) →* GL (Fin 2) (ZMod p) :=
  (matrixZmodDef_16 he).toHomUnits

private theorem matrix_zmod_eq_lem_4 (he : IsInjZmodEqZeroPred W p e) (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
    (v : Fin 2 → ZMod p) : schemesCurvesDef_452 W σ (e v) = e ((matrixZmodDef_40 he σ : Matrix (Fin 2) (Fin 2) (ZMod p)) *ᵥ v) :=
  (artin_galois_eq_of_zmod_lem_46 he σ v).symm


private def absDef_282 : SchemesCurvesStruct92 W → Set (AlgebraicClosure F)
  | .zero => ∅
  | .some x y _ => {x, y}

private theorem abelian_heights_finite_lem_12 (P : SchemesCurvesStruct92 W) : (absDef_282 P).Finite := by
  cases P <;> simp [absDef_282]

private theorem artin_galois_eq_lem_9274 (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (P : SchemesCurvesStruct92 W)
    (h : ∀ z ∈ absDef_282 P, σ z = z) : schemesCurvesDef_452 W σ P = P := by
  cases P with
  | zero => rfl
  | some x y hxy =>
    simp only [absDef_282, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq] at h
    simp [schemesCurvesDef_452, WeierstrassCurve.Affine.Point.map_some, h.1, h.2]

private def zmodDef_348 (e : (Fin 2 → ZMod p) →+ SchemesCurvesStruct92 W) : IntermediateField F (AlgebraicClosure F) :=
  IntermediateField.adjoin F (⋃ v, absDef_282 (e v))

private theorem artin_galois_eq_lem_10570 : FiniteDimensional F (zmodDef_348 e) := by
  have : Finite (⋃ v, absDef_282 (e v)) := (Set.finite_iUnion fun v => abelian_heights_finite_lem_12 _).to_subtype
  exact IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x

private theorem artin_galois_le_lem_760 (he : IsInjZmodEqZeroPred W p e) :
    (zmodDef_348 e).fixingSubgroup ≤ (matrixZmodDef_40 he).ker := by
  intro σ hσ
  rw [MonoidHom.mem_ker]
  ext1
  refine artin_galois_eq_of_matrix_zmod_lem_2 fun v => he.1 ?_
  rw [← matrix_zmod_eq_lem_4 he, Units.val_one, one_mulVec]
  refine artin_galois_eq_lem_9274 σ _ fun z hz => (IntermediateField.mem_fixingSubgroup_iff _ _).1 hσ z ?_
  exact IntermediateField.subset_adjoin _ _ (Set.mem_iUnion.2 ⟨v, hz⟩)

private theorem artin_galois_prop_of_zmod_lem_6 (he : IsInjZmodEqZeroPred W p e) (H : Subgroup (GL (Fin 2) (ZMod p))) :
    IsOpen (H.comap (matrixZmodDef_40 he) : Set (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)) := by
  have := artin_galois_eq_lem_10570 (e := e)
  refine Subgroup.isOpen_mono ?_ (IntermediateField.fixingSubgroup_isOpen (zmodDef_348 e))
  refine (artin_galois_le_lem_760 he).trans fun σ hσ => ?_
  rw [Subgroup.mem_comap, (MonoidHom.mem_ker).1 hσ]
  exact H.one_mem

private theorem artin_galois_eq_of_galois_finrank_lem_4 [NumberField F]
    (S : Subgroup (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F))
    (hS : IsOpen (S : Set (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F))) (h0 : S.index ≠ 0) :
    ∃ K : IntermediateField F (AlgebraicClosure F), FiniteDimensional F K ∧ finrank F K ≤ S.index ∧
      K.fixingSubgroup ≤ S := by
  set K := IntermediateField.fixedField S
  have hK : K.fixingSubgroup = S :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨S, Subgroup.isClosed_of_isOpen S hS⟩
  have hfd : FiniteDimensional F K := (InfiniteGalois.isOpen_iff_finite K).1 (by rw [hK]; exact hS)
  refine ⟨K, hfd, ?_, hK.le⟩
  have : S.FiniteIndex := ⟨h0⟩
  rw [← AlgHom.card F K (AlgebraicClosure F), Fintype.card_eq_nat_card]
  refine Nat.card_le_card_of_surjective (Quotient.lift (s := QuotientGroup.leftRel S)
    (fun σ => (σ : AlgebraicClosure F →ₐ[F] AlgebraicClosure F).comp K.val) ?_) ?_
  · intro σ τ hστ
    have hmem : σ⁻¹ * τ ∈ K.fixingSubgroup := hK ▸ QuotientGroup.leftRel_apply.mp hστ
    ext x
    have hx := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hmem x x.2
    calc σ x = σ ((σ⁻¹ * τ) x) := by rw [hx]
      _ = τ x := by simp [AlgEquiv.mul_apply]
  · intro φ
    refine ⟨QuotientGroup.mk (AlgEquiv.ofBijective (φ.liftNormal (AlgebraicClosure F))
      (AlgHom.normal_bijective F _ _ _)), ?_⟩
    ext x
    exact φ.liftNormal_commutes (AlgebraicClosure F) x

private theorem matrix_zmod_exists_lem_14 [NumberField F] (he : IsInjZmodEqZeroPred W p e)
    (A : Set (Matrix (Fin 2) (Fin 2) (ZMod p))) (hA : IsMatrixZmodExistsPred A) (H : Subgroup (GL (Fin 2) (ZMod p)))
    (hH : ∀ σ, matrixZmodDef_40 he σ ∈ H → (matrixZmodDef_40 he σ : Matrix (Fin 2) (Fin 2) (ZMod p))ᵀ ∈ A)
    (h0 : H.relIndex (matrixZmodDef_40 he).range ≠ 0) (h_le_hyp_4054 : H.relIndex (matrixZmodDef_40 he).range ≤ 60) :
    ∃ (K : IntermediateField F (AlgebraicClosure F)) (A : Set (Matrix (Fin 2) (Fin 2) (ZMod p))),
      FiniteDimensional F K ∧ finrank F K ≤ 60 ∧ IsMatrixZmodExistsPred A ∧
      ∀ σ ∈ K.fixingSubgroup, ∃ g ∈ A, IsUnit g ∧ ∀ a, schemesCurvesDef_452 W σ (e a) = e (a ᵥ* g) := by
  rw [← Subgroup.index_comap] at h0 h_le_hyp_4054
  obtain ⟨K, hfd, IsPolyCoeffNatDegLePred6, hK⟩ := artin_galois_eq_of_galois_finrank_lem_4 _ (artin_galois_prop_of_zmod_lem_6 he H) h0
  refine ⟨K, A, hfd, IsPolyCoeffNatDegLePred6.trans h_le_hyp_4054, hA, fun σ hσ => ⟨_, hH σ (hK hσ), ?_, fun a => ?_⟩⟩
  · rw [Matrix.isUnit_iff_isUnit_det, det_transpose, ← Matrix.isUnit_iff_isUnit_det]
    exact Units.isUnit _
  · rw [vecMul_transpose]
    exact matrix_zmod_eq_lem_4 he σ a

private theorem zmod_eq_of_matrix_lem_30 {J M : Matrix (Fin 2) (Fin 2) (ZMod p)} (matrix_eq_zero_lem_168 : MatrixLinearNs2686 J)
    (h : M * J = J * M) : ∃ s t : ZMod p, M = s • 1 + t • J := by
  obtain ⟨matrix_linear_mem_lem_1702, hsq⟩ := matrix_eq_zero_lem_168
  rw [trace_fin_two] at matrix_linear_mem_lem_1702
  have hb : J 0 1 ≠ 0 := by
    intro hb
    apply hsq (J 0 0)
    rw [det_fin_two, hb]
    linear_combination J 0 0 * matrix_linear_mem_lem_1702
  have h_step_hyp_49946 := congrFun (congrFun h 0) 0
  have matrix_linear_le_lem_662 := congrFun (congrFun h 0) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at h_step_hyp_49946 matrix_linear_le_lem_662
  set t := M 0 1 / J 0 1
  have ht : t * J 0 1 = M 0 1 := div_mul_cancel₀ _ hb
  refine ⟨M 0 0 - t * J 0 0, t, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j
  · simp
  · simp [ht]
  · simp
    apply mul_right_cancel₀ hb
    linear_combination (-1 : ZMod p) * h_step_hyp_49946 - J 1 0 * ht
  · simp
    apply mul_right_cancel₀ hb
    linear_combination (-1 : ZMod p) * matrix_linear_le_lem_662 + (J 0 0 - J 1 1) * ht

private theorem zmod_eq_of_matrix_lem_24 {N : Matrix (Fin 2) (Fin 2) (ZMod p)} (hN : N ≠ 0)
    {v w : Fin 2 → ZMod p} (abs_sum_le_lem_246 : v ≠ 0) (core_arithmetic_eq_lem_15176 : N *ᵥ v = 0) (hw : N *ᵥ w = 0) : ∃ c : ZMod p, w = c • v := by
  obtain ⟨i, hi⟩ : ∃ i, N i 0 ≠ 0 ∨ N i 1 ≠ 0 := by
    by_contra! h
    exact hN (Matrix.ext fun i j => by fin_cases j <;> simp [(h i).1, (h i).2])
  have IsMatrixDetNeZeroPred8 := congrFun core_arithmetic_eq_lem_15176 i
  have core_arithmetic_iff_lem_702 := congrFun hw i
  simp only [mulVec, dotProduct, Fin.sum_univ_two, Pi.zero_apply] at IsMatrixDetNeZeroPred8 core_arithmetic_iff_lem_702
  have hD : v 0 * w 1 - v 1 * w 0 = 0 := by
    rcases hi with hi | hi
    · apply mul_left_cancel₀ hi
      linear_combination w 1 * IsMatrixDetNeZeroPred8 - v 1 * core_arithmetic_iff_lem_702
    · apply mul_left_cancel₀ hi
      linear_combination v 0 * core_arithmetic_iff_lem_702 - w 0 * IsMatrixDetNeZeroPred8
  by_cases h0 : v 0 = 0
  · have h1 : v 1 ≠ 0 := fun h1 => abs_sum_le_lem_246 (by ext k; fin_cases k <;> simp [h0, h1])
    have hw0 : v 1 * w 0 = 0 := by linear_combination -hD + w 1 * h0
    refine ⟨w 1 / v 1, ?_⟩
    ext k
    fin_cases k
    · simp [h0, (mul_eq_zero.1 hw0).resolve_left h1]
    · simp [div_mul_cancel₀ _ h1]
  · refine ⟨w 0 / v 0, ?_⟩
    ext k
    fin_cases k
    · simp [div_mul_cancel₀ _ h0]
    · simp only [Fin.mk_one, Fin.isValue, Pi.smul_apply, smul_eq_mul]
      rw [div_mul_eq_mul_div, eq_div_iff h0]
      linear_combination hD

private theorem zmod_eq_of_matrix_det_lem_4 (hp2 : (2 : ZMod p) ≠ 0) {J : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (matrix_linear_mem_lem_1702 : J.trace = 0) (diff_det_eq_of_matrix_lem_6 : J.det ≠ 0) {a : ZMod p} (ha : a ^ 2 + J.det = 0) :
    ∃ v : Fin 2 → ZMod p, v ≠ 0 ∧ ∀ M : Matrix (Fin 2) (Fin 2) (ZMod p), M * J = J * M →
      ∃ c : ZMod p, M *ᵥ v = c • v := by
  rw [trace_fin_two] at matrix_linear_mem_lem_1702
  set N := J - a • (1 : Matrix (Fin 2) (Fin 2) (ZMod p))
  have hN : N ≠ 0 := by
    intro h
    have h0 := congrFun (congrFun h 0) 0
    have h1 := congrFun (congrFun h 1) 1
    simp [N] at h0 h1
    have h2 : 2 * a = 0 := by linear_combination matrix_linear_mem_lem_1702 - h0 - h1
    have ha0 : a = 0 := (mul_eq_zero.1 h2).resolve_left hp2
    exact diff_det_eq_of_matrix_lem_6 (by linear_combination ha - a * ha0)
  have h_le_hyp_7720 : N.det = 0 := by
    rw [det_fin_two] at ha ⊢
    simp [N]
    linear_combination ha - a * matrix_linear_mem_lem_1702
  obtain ⟨v, abs_sum_le_lem_246, core_arithmetic_eq_lem_15176⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h_le_hyp_7720
  refine ⟨v, abs_sum_le_lem_246, fun M hM => ?_⟩
  obtain ⟨c, hc⟩ := zmod_eq_of_matrix_lem_24 hN abs_sum_le_lem_246 core_arithmetic_eq_lem_15176 (w := M *ᵥ v) (by
    have hNM : N * M = M * N := by
      simp only [N, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, hM]
    rw [mulVec_mulVec, hNM, ← mulVec_mulVec, core_arithmetic_eq_lem_15176, mulVec_zero])
  exact ⟨c, hc⟩

private theorem artin_galois_not_of_matrix_det_lem (hp2 : (2 : ZMod p) ≠ 0) {J g : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (matrix_eq_zero_lem_168 : J.det ≠ 0) (hg : g.det ≠ 0) (h1 : g * J = J * g) (h2 : g * J = -(J * g)) : False := by
  have h : (2 : ZMod p) • (J * g) = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp (h1 ▸ h2)
  have hz := congrArg det ((smul_eq_zero.mp h).resolve_left hp2)
  rw [det_mul, Matrix.det_zero] at hz
  exact mul_ne_zero matrix_eq_zero_lem_168 hg hz

end ArtinGaloisNs2160

open ArtinGaloisNs2160 in
theorem zmod_ne_zero_lem_132 : ArtinGaloisNs2160 := by
  intro h_step_hyp_54214 h_step_hyp_22760 F _ _ W p _ e prop_fld_1748 he h_eq_hyp_6070
  have hp2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have h' := (ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast h)
    have := Nat.le_of_dvd (by norm_num) h'
    omega
  have h_matrix_det_eq_hyp_10 : ∀ σ, (matrixZmodDef_40 he σ : Matrix (Fin 2) (Fin 2) (ZMod p)).det ≠ 0 := fun σ =>
    ((Matrix.isUnit_iff_isUnit_det _).1 (Units.isUnit _)).ne_zero
  by_cases h_dvd_hyp_36 : p ∣ Nat.card (matrixZmodDef_40 he).range
  · rcases h_step_hyp_54214 p _ h_dvd_hyp_36 with ⟨v, abs_sum_le_lem_246, core_arithmetic_eq_lem_15176⟩ | val_fld_5846
    · refine matrix_zmod_exists_lem_14 he (IsMatrixAbsZmodExistsPred2 v) (Or.inl ⟨v, abs_sum_le_lem_246, rfl⟩) ⊤ (fun σ _ => ?_) (by simp) (by simp)
      obtain ⟨c, hc⟩ := core_arithmetic_eq_lem_15176 _ ⟨σ, rfl⟩
      exact ⟨c, by rw [vecMul_transpose, hc]⟩
    · exfalso
      refine h_eq_hyp_6070 ⟨e, he, fun g => ?_⟩
      obtain ⟨σ, hσ⟩ := val_fld_5846 g
      exact ⟨σ, fun v => by rw [matrix_zmod_eq_lem_4 he, hσ]; rfl⟩
  · rcases h_step_hyp_22760 p _ prop_fld_1748 h_dvd_hyp_36 with ⟨J, matrix_linear_mem_lem_1702, diff_det_eq_of_matrix_lem_6, matrix_eq_zero_lem_168⟩ | ⟨hidx, -⟩
    · set h_matrix_hyp_68 := Matrix.GeneralLinearGroup.mkOfDetNeZero J diff_det_eq_of_matrix_lem_6
      set H := Subgroup.centralizer {h_matrix_hyp_68}
      have hcomm : ∀ σ, (matrixZmodDef_40 he σ : Matrix (Fin 2) (Fin 2) (ZMod p)) * J = J * matrixZmodDef_40 he σ ∨
          (matrixZmodDef_40 he σ : Matrix (Fin 2) (Fin 2) (ZMod p)) * J = -(J * matrixZmodDef_40 he σ) :=
        fun σ => matrix_eq_zero_lem_168 _ ⟨σ, rfl⟩
      have h_supp_ne_hyp : (h_matrix_hyp_68 : Matrix (Fin 2) (Fin 2) (ZMod p)) = J := rfl
      have hmem : ∀ σ, matrixZmodDef_40 he σ ∈ H ↔
          (matrixZmodDef_40 he σ : Matrix (Fin 2) (Fin 2) (ZMod p)) * J = J * matrixZmodDef_40 he σ := by
        intro σ
        rw [Subgroup.mem_centralizer_singleton_iff, Units.ext_iff, Units.val_mul, Units.val_mul, h_supp_ne_hyp]
      have hidx : (H.comap (matrixZmodDef_40 he)).index ≤ 2 ∧ (H.comap (matrixZmodDef_40 he)).index ≠ 0 := by
        by_cases core_arithmetic_eq_lem_7230 : ∀ σ, σ ∈ H.comap (matrixZmodDef_40 he)
        · rw [(Subgroup.eq_top_iff' _).2 core_arithmetic_eq_lem_7230, Subgroup.index_top]
          omega
        · push Not at core_arithmetic_eq_lem_7230
          obtain ⟨σ₀, h_step_hyp_41162⟩ := core_arithmetic_eq_lem_7230
          rw [Subgroup.mem_comap, hmem] at h_step_hyp_41162
          have hY := (hcomm σ₀).resolve_left h_step_hyp_41162
          have h2 : (H.comap (matrixZmodDef_40 he)).index = 2 := by
            refine Subgroup.index_eq_two_iff.2 ⟨σ₀, fun b => ?_⟩
            simp only [Subgroup.mem_comap, hmem]
            rw [map_mul, Units.val_mul]
            set X := (matrixZmodDef_40 he b : Matrix (Fin 2) (Fin 2) (ZMod p))
            set Y := (matrixZmodDef_40 he σ₀ : Matrix (Fin 2) (Fin 2) (ZMod p))
            have hXY : (X * Y).det ≠ 0 := by rw [det_mul]; exact mul_ne_zero (h_matrix_det_eq_hyp_10 b) (h_matrix_det_eq_hyp_10 σ₀)
            rcases hcomm b with hX | hX
            · have hP : X * Y * J = -(J * (X * Y)) := by
                rw [mul_assoc, hY, mul_neg, ← mul_assoc, hX, mul_assoc]
              exact Or.inr ⟨hX, fun h => artin_galois_not_of_matrix_det_lem hp2 diff_det_eq_of_matrix_lem_6 hXY h hP⟩
            · have hP : X * Y * J = J * (X * Y) := by
                rw [mul_assoc, hY, mul_neg, ← mul_assoc, hX, neg_mul, neg_neg, mul_assoc]
              exact Or.inl ⟨hP, fun h => artin_galois_not_of_matrix_det_lem hp2 diff_det_eq_of_matrix_lem_6 (h_matrix_det_eq_hyp_10 b) h hX⟩
          omega
      rw [Subgroup.index_comap] at hidx
      by_cases hs : ∃ a : ZMod p, a ^ 2 + J.det = 0
      · obtain ⟨a, ha⟩ := hs
        obtain ⟨v, abs_sum_le_lem_246, core_arithmetic_eq_lem_15176⟩ := zmod_eq_of_matrix_det_lem_4 hp2 matrix_linear_mem_lem_1702 diff_det_eq_of_matrix_lem_6 ha
        refine matrix_zmod_exists_lem_14 he (IsMatrixAbsZmodExistsPred2 v) (Or.inl ⟨v, abs_sum_le_lem_246, rfl⟩) H (fun σ hσ => ?_) hidx.2
          (by omega)
        obtain ⟨c, hc⟩ := core_arithmetic_eq_lem_15176 _ ((hmem σ).1 hσ)
        exact ⟨c, by rw [vecMul_transpose, hc]⟩
      · push Not at hs
        have h_exists_hyp_54 : MatrixLinearNs2686 J := ⟨matrix_linear_mem_lem_1702, hs⟩
        have hJt : MatrixLinearNs2686 Jᵀ := ⟨by rwa [trace_transpose], by simpa [det_transpose] using hs⟩
        refine matrix_zmod_exists_lem_14 he (IsMatrixAbsZmodExistsPred Jᵀ) (Or.inr ⟨Jᵀ, hJt, rfl⟩) H (fun σ hσ => ?_) hidx.2
          (by omega)
        obtain ⟨s, t, hst⟩ := zmod_eq_of_matrix_lem_30 h_exists_hyp_54 ((hmem σ).1 hσ)
        exact ⟨s, t, by rw [hst, transpose_add, transpose_smul, transpose_one, transpose_smul]⟩
    · have abs_sum_le_lem_246 : (![1, 0] : Fin 2 → ZMod p) ≠ 0 := fun h => by simpa using congrFun h 0
      simp only [Finset.mem_insert, Finset.mem_singleton] at hidx
      refine matrix_zmod_exists_lem_14 he (IsMatrixAbsZmodExistsPred2 ![1, 0]) (Or.inl ⟨_,               abs_sum_le_lem_246, rfl⟩) (Subgroup.center _)
        (fun σ hσ => ?_) (by omega) (by omega)
      obtain ⟨c, hc⟩ := Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.1 hσ
      refine ⟨c, ?_⟩
      rw [vecMul_transpose, ← hc]
      ext i
      fin_cases i <;> simp

end Corollaries.CoreArithmeticNs3564
