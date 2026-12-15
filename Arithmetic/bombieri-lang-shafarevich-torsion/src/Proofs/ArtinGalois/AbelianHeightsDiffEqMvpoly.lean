module
public import Proofs.AbelianHeights.MatrixAbsMatrix
import Proofs.MatrixLinear.MatrixLinearAnalyticNsAnalyticMatrixLinearAbs

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial

variable {g M : ℕ}

private theorem diff_eq_of_mvpoly_poly_lem_20 {k : Type} [Field k] (s : k →+* ℂ)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ) (p : MvPolynomial (CoreArithmeticNs3768 g M) k) :
    Differentiable ℂ (eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp s)
      (fun c z => matrixDef_362 M τ z c) p) := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [eval₂Hom_C]; exact differentiable_const (s a)
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | mul_X p c hp =>
    rw [map_mul, eval₂Hom_X']
    exact hp.mul (MatrixLinearAnalyticNs.diff_eq_lem_16 hτ.2 c)

private theorem polynomial_rings_eq_lem_810 {k : Type} [Field k] (s : k →+* ℂ)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ) : (mvpolyPolyIdealDef_176 k s τ M).IsPrime := by
  refine ⟨fun h => ?_, fun {p q} hpq => ?_⟩
  · have h1 := congrFun (RingHom.mem_ker.mp ((Ideal.eq_top_iff_one _).mp h)) 0
    simp at h1
  · simp only [mvpolyPolyIdealDef_176, RingHom.mem_ker, map_mul] at hpq ⊢
    by_contra! h
    obtain ⟨hp, hq⟩ := h
    have ex : ∀ f : (Fin g → ℂ) → ℂ, f ≠ 0 → ∃ z, f z ≠ 0 := fun f hf => by
      by_contra! h'
      exact hf (funext h')
    have h1 := MatrixLinearAnalyticNs.convex_measure_ne_zero_of_diff_lem_2
      (diff_eq_of_mvpoly_poly_lem_20 s hτ p) (ex _ hp)
    have h2 := MatrixLinearAnalyticNs.convex_measure_ne_zero_of_diff_lem_2
      (diff_eq_of_mvpoly_poly_lem_20 s hτ q) (ex _ hq)
    obtain ⟨z, matrix_linear_eq_lem_13028, hz2⟩ := (h1.and h2).exists
    exact mul_ne_zero matrix_linear_eq_lem_13028 hz2 (congrFun hpq z)

private theorem mvpoly_poly_eq_of_matrix_lem_16 {k : Type} [Field k] (s : k →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) :
    mvpolyPolyIdealDef_176 k s τ M =
      Ideal.comap (MvPolynomial.map s) (mvpolyPolyIdealDef_176 ℂ (RingHom.id ℂ) τ M) := by
  ext p
  simp only [mvpolyPolyIdealDef_176, Ideal.mem_comap, RingHom.mem_ker, coe_eval₂Hom, eval₂_map,
    RingHom.comp_id]

private theorem artin_galois_prop_lem_2946 {L L₁ K K₁ : Type} [Field L] [NumberField L]
    [Field L₁] [NumberField L₁] [Field K] [Field K₁] [Algebra L L₁]
    (b : L →+* K) (c : L₁ →+* K₁) (φ : K →+* K₁) (hφ : φ.comp b = c.comp (algebraMap L L₁))
    (halg : ∀ k : K, (letI := b.toAlgebra; IsAlgebraic L k) → k ∈ Set.range b) :
    letI := b.toAlgebra; letI := c.toAlgebra
    ∀ (n : ℕ) (x : Fin n → K), LinearIndependent L x → LinearIndependent L₁ (φ ∘ x) := by
  let := b.toAlgebra
  let := c.toAlgebra
  intro n x hx
  let : Algebra L K₁ := (c.comp (algebraMap L L₁)).toAlgebra
  have : IsScalarTower L L₁ K₁ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let h_step_hyp_54546 : K →ₐ[L] K₁ := { φ with commutes' := fun a => RingHom.congr_fun hφ a }
  let A : IntermediateField L K₁ := h_step_hyp_54546.fieldRange
  have : FiniteDimensional L L₁ := Module.Finite.of_restrictScalars_finite ℚ L L₁
  let pb := Field.powerBasisOfFiniteOfSeparable L L₁
  have hint : IsIntegral L (algebraMap L₁ K₁ pb.gen) :=
    (Algebra.IsIntegral.isIntegral pb.gen).map (IsScalarTower.toAlgHom L L₁ K₁)
  have hintA : IsIntegral A (algebraMap L₁ K₁ pb.gen) := hint.tower_top
  have hdvd : minpoly A (algebraMap L₁ K₁ pb.gen) ∣
      (minpoly L pb.gen).map (algebraMap L A) := by
    rw [← minpoly.algHom_eq (IsScalarTower.toAlgHom L L₁ K₁) (algebraMap L₁ K₁).injective pb.gen]
    exact minpoly.dvd_map_of_isScalarTower L A _
  have hcoeff : ∀ j, (minpoly A (algebraMap L₁ K₁ pb.gen)).coeff j ∈
      Set.range (algebraMap L A) := by
    intro j
    have hj := Polynomial.isIntegral_coeff_of_dvd _ _
      (minpoly.monic (Algebra.IsIntegral.isIntegral pb.gen)) (minpoly.monic hintA) hdvd j
    obtain ⟨k, hk⟩ := AlgHom.mem_fieldRange.mp ((minpoly A (algebraMap L₁ K₁ pb.gen)).coeff j).2
    have h_integrable_hyp_134 : IsIntegral L k := by
      rw [← isIntegral_algHom_iff h_step_hyp_54546 h_step_hyp_54546.injective, hk]
      exact hj.map A.val
    obtain ⟨a, rfl⟩ := halg k h_integrable_hyp_134.isAlgebraic
    exact ⟨a, Subtype.ext ((h_step_hyp_54546.commutes a).symm.trans hk)⟩
  obtain ⟨q₀, h_step_hyp_36234, h_step_hyp_28842, h_step_hyp_37172⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    ((Polynomial.lifts_iff_coeff_lifts _).mpr hcoeff) (minpoly.monic hintA)
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : Polynomial.aeval pb.gen q₀ = 0 := by
    apply (algebraMap L₁ K₁).injective
    rw [map_zero, ← Polynomial.aeval_algebraMap_apply, ← Polynomial.aeval_map_algebraMap A,
      h_step_hyp_36234, minpoly.aeval]
  have IsPolyCoeffNatDegLePred6 : pb.dim ≤ (minpoly A (algebraMap L₁ K₁ pb.gen)).natDegree := by
    rw [← h_step_hyp_28842, ← pb.natDegree_minpoly]
    exact Polynomial.natDegree_le_of_dvd (minpoly.dvd L pb.gen witt_subspace_prop_of_mvpoly_poly_lem_138) h_step_hyp_37172.ne_zero
  have hli : LinearIndependent A (algebraMap L₁ K₁ ∘ pb.basis) := by
    have := (linearIndependent_pow (K := A) (algebraMap L₁ K₁ pb.gen)).comp (Fin.castLE IsPolyCoeffNatDegLePred6)
      (Fin.castLE_injective IsPolyCoeffNatDegLePred6)
    convert this using 1
    funext i
    simp [pb.coe_basis]
  have H : A.LinearDisjoint L₁ := IntermediateField.LinearDisjoint.of_basis_right' pb.basis hli
  have hxA : LinearIndependent L
      (fun j => (⟨φ (x j), AlgHom.mem_fieldRange.mpr ⟨x j, rfl⟩⟩ : A)) := by
    apply LinearIndependent.of_comp A.val.toLinearMap
    exact hx.map' h_step_hyp_54546.toLinearMap (LinearMap.ker_eq_bot.mpr h_step_hyp_54546.injective)
  exact H.linearIndependent_left hxA

theorem artin_galois_eq_lem_6414 : IsMvpolyPolyMatrixLtPred8 := by
  intro g M hM τ L _ _ i L₁ _ _ _ i₁ F _ _ ρ hτ hi hρ h_step_hyp_50860 halg
  classical
  have hI₁ := mvpoly_poly_eq_of_matrix_lem_16 (M := M) i₁ τ
  have hI := mvpoly_poly_eq_of_matrix_lem_16 (M := M) i τ
  have h_mvpoly_poly_eq_hyp_14 : (MvPolynomial.map i₁).comp (MvPolynomial.map (algebraMap L L₁)) =
      (MvPolynomial.map i : MvPolynomial (CoreArithmeticNs3768 g M) L →+* _) := by
    refine RingHom.ext fun p => ?_
    simp only [RingHom.comp_apply, MvPolynomial.map_map, hi]
  have h_mem_hyp_766 : Ideal.comap (MvPolynomial.map (algebraMap L L₁)) (mvpolyPolyIdealDef_176 L₁ i₁ τ M) =
      mvpolyPolyIdealDef_176 L i τ M := by
    rw [hI₁, hI, Ideal.comap_comap, h_mvpoly_poly_eq_hyp_14]
  have : (mvpolyPolyIdealDef_176 L₁ i₁ τ M).IsPrime := polynomial_rings_eq_lem_810 i₁ hτ
  let Q₁ := MvPolynomial (CoreArithmeticNs3768 g M) L₁ ⧸ mvpolyPolyIdealDef_176 L₁ i₁ τ M
  let F₁ := FractionRing Q₁
  let ρ₁ : MvPolynomial (CoreArithmeticNs3768 g M) L₁ →ₐ[L₁] F₁ :=
    (IsScalarTower.toAlgHom L₁ Q₁ F₁).comp (Ideal.Quotient.mkₐ L₁ _)
  have h_le_hyp_12318 : RingHom.ker ρ₁ = mvpolyPolyIdealDef_176 L₁ i₁ τ M := by
    ext p
    simp [ρ₁, RingHom.mem_ker]
    exact Ideal.Quotient.eq_zero_iff_mem
  have h_step_hyp_4944 : IsMatrixPropPred16 L₁ i₁ τ M := by
    unfold IsMatrixPropPred16
    apply le_antisymm
    · exact Ideal.map_le_iff_le_comap.mpr hI₁.le
    · rw [← h_step_hyp_50860, ← h_mvpoly_poly_eq_hyp_14, ← Ideal.map_map]
      exact Ideal.map_mono (Ideal.map_le_iff_le_comap.mpr h_mem_hyp_766.ge)
  have hC₁ : ∀ a : L₁, ρ₁ (C a) = algebraMap L₁ F₁ a := fun a => ρ₁.commutes a
  have hC : ∀ a : L, ρ (C a) = algebraMap L F a := fun a => ρ.commutes a
  let ψ : MvPolynomial (CoreArithmeticNs3768 g M) L →+* F₁ :=
    (ρ₁ : MvPolynomial (CoreArithmeticNs3768 g M) L₁ →+* F₁).comp (MvPolynomial.map (algebraMap L L₁))
  have h_step_hyp_14316 : ∀ a : L, ψ (C a) = algebraMap L₁ F₁ (algebraMap L L₁ a) := fun a => by
    simp only [ψ, RingHom.comp_apply, MvPolynomial.map_C, RingHom.coe_coe, hC₁]
  have h_step_hyp_46422 : ∀ c, ψ (X c) = ρ₁ (X c) := fun c => by
    simp only [ψ, RingHom.comp_apply, MvPolynomial.map_X, RingHom.coe_coe]
  have hψ : ∀ p, ψ p = 0 ↔ p ∈ mvpolyPolyIdealDef_176 L i τ M := fun p => by
    have h := RingHom.mem_ker (f := ρ₁) (r := MvPolynomial.map (algebraMap L L₁) p)
    rw [h_le_hyp_12318] at h
    rw [← h_mem_hyp_766, Ideal.mem_comap, h]
    rfl
  have h_step_hyp_56744 : ∀ p, ρ p = 0 ↔ p ∈ mvpolyPolyIdealDef_176 L i τ M := fun p => by
    rw [← hρ, RingHom.mem_ker]
  have : (mvpolyPolyIdealDef_176 L i τ M).IsPrime := hρ ▸ RingHom.ker_isPrime ρ
  let Q := MvPolynomial (CoreArithmeticNs3768 g M) L ⧸ mvpolyPolyIdealDef_176 L i τ M
  let h_step_hyp_28750 : Q →ₐ[L] F := Ideal.Quotient.liftₐ _ ρ fun p hp => (h_step_hyp_56744 p).mpr hp
  let matrix_linear_eq_lem_546 : Q →+* F₁ := Ideal.Quotient.lift _ ψ fun p hp => (hψ p).mpr hp
  have h_le_hyp_2926 : Function.Injective h_step_hyp_28750 := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((h_step_hyp_56744 p).mp hx)
  have h_step_hyp_13780 : Function.Injective matrix_linear_eq_lem_546 := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((hψ p).mp hx)
  let CoreArithmeticNs388 := FractionRing Q
  let α : CoreArithmeticNs388 →ₐ[L] F := IsFractionRing.liftAlgHom h_le_hyp_2926
  let β : CoreArithmeticNs388 →+* F₁ := IsFractionRing.lift h_step_hyp_13780
  let π : MvPolynomial (CoreArithmeticNs3768 g M) L →+* CoreArithmeticNs388 :=
    (algebraMap Q CoreArithmeticNs388).comp (Ideal.Quotient.mk _)
  have h_step_hyp_30608 : ∀ p, α (π p) = ρ p := fun p => by
    simp [α, π, h_step_hyp_28750, IsFractionRing.lift_algebraMap]
    rfl
  have h_step_hyp_49534 : ∀ p, β (π p) = ψ p := fun p => by
    simp [β, π, matrix_linear_eq_lem_546, IsFractionRing.lift_algebraMap]
    rfl
  have h_step_hyp_52528 : ∀ x ∈ mvpolyPolyDef_804 hM ρ, ∃ y, β y ∈ mvpolyPolyDef_804 hM ρ₁ ∧ α y = x := by
    intro x hx
    have hle : (mvpolyPolyDef_804 hM ρ).toSubfield ≤
        ((mvpolyPolyDef_804 hM ρ₁).toSubfield.comap β).map (α : CoreArithmeticNs388 →+* F) := by
      rw [mvpolyPolyDef_804, IntermediateField.adjoin_toSubfield]
      refine Subfield.closure_le.mpr ?_
      rintro _ (⟨a, rfl⟩ | ⟨c, rfl⟩)
      · refine Subfield.mem_map.mpr ⟨π (C a), ?_, ?_⟩
        · show β (π (C a)) ∈ mvpolyPolyDef_804 hM ρ₁
          rw [h_step_hyp_49534, h_step_hyp_14316]
          exact (mvpolyPolyDef_804 hM ρ₁).algebraMap_mem _
        · show α (π (C a)) = _
          rw [h_step_hyp_30608, hC]
      · refine Subfield.mem_map.mpr ⟨π (X c) / π (X (IsMatrixLinearLtPred38 hM)), ?_, ?_⟩
        · show β (π (X c) / π (X (IsMatrixLinearLtPred38 hM))) ∈ mvpolyPolyDef_804 hM ρ₁
          rw [map_div₀, h_step_hyp_49534, h_step_hyp_49534, h_step_hyp_46422, h_step_hyp_46422]
          exact IntermediateField.subset_adjoin _ _ ⟨c, rfl⟩
        · show α (π (X c) / π (X (IsMatrixLinearLtPred38 hM))) = _
          rw [map_div₀, h_step_hyp_30608, h_step_hyp_30608]
          rfl
    obtain ⟨y, hy, hxy⟩ := Subfield.mem_map.mp (hle hx)
    exact ⟨y, hy, hxy⟩
  have h_step_hyp_26418 : ∀ x : mvpolyPolyDef_804 hM ρ, (x : F) ∈ α.range := fun x => by
    obtain ⟨y, -, hy⟩ := h_step_hyp_52528 x x.2
    exact ⟨y, hy⟩
  let e := AlgEquiv.ofInjectiveField α
  have he : ∀ y (h : α y ∈ α.range), e.symm ⟨α y, h⟩ = y := fun y h => by
    rw [AlgEquiv.symm_apply_eq]
    rfl
  let ι : mvpolyPolyDef_804 hM ρ →+* α.range :=
    ((mvpolyPolyDef_804 hM ρ).val.toRingHom).codRestrict α.range h_step_hyp_26418
  let φ' : mvpolyPolyDef_804 hM ρ →+* F₁ := β.comp (e.symm.toAlgHom.toRingHom.comp ι)
  have h_step_hyp_3152 : ∀ (y : CoreArithmeticNs388) (x : mvpolyPolyDef_804 hM ρ), (x : F) = α y → φ' x = β y := by
    intro y x hxy
    have hι : ι x = ⟨α y, AlgHom.mem_range_self α y⟩ := Subtype.ext hxy
    show β (e.symm (ι x)) = β y
    rw [hι]
    exact congrArg β (he y _)
  have h_mem_hyp_3958 : ∀ x, φ' x ∈ mvpolyPolyDef_804 hM ρ₁ := fun x => by
    obtain ⟨y, hy, hxy⟩ := h_step_hyp_52528 x x.2
    rw [h_step_hyp_3152 y x hxy.symm]
    exact hy
  let φ : mvpolyPolyDef_804 hM ρ →+* mvpolyPolyDef_804 hM ρ₁ := φ'.codRestrict _ h_mem_hyp_3958
  have h_step_hyp_10802 : ∀ (y : CoreArithmeticNs388) (x : mvpolyPolyDef_804 hM ρ), (x : F) = α y → (φ x : F₁) = β y :=
    h_step_hyp_3152
  have h_step_hyp_20040 : φ.comp (algebraMap L (mvpolyPolyDef_804 hM ρ)) =
      (algebraMap L₁ (mvpolyPolyDef_804 hM ρ₁)).comp (algebraMap L L₁) := by
    ext a
    simp only [RingHom.comp_apply]
    rw [h_step_hyp_10802 (π (C a)) _ (by rw [h_step_hyp_30608, hC]; rfl), h_step_hyp_49534, h_step_hyp_14316]
    rfl
  refine ⟨F₁, inferInstance, inferInstance, ρ₁, φ, h_le_hyp_12318, h_step_hyp_4944, h_step_hyp_20040, ?_, ?_⟩
  · have hb : (algebraMap L (mvpolyPolyDef_804 hM ρ)).toAlgebra =
        (inferInstance : Algebra L (mvpolyPolyDef_804 hM ρ)) :=
      Algebra.algebra_ext _ _ fun _ => rfl
    refine artin_galois_prop_lem_2946 _ _ φ h_step_hyp_20040 fun k hk => halg k ?_
    rw [hb] at hk
    exact hk
  · rw [eq_top_iff]
    rintro ⟨x, hx⟩ -
    have hle : (mvpolyPolyDef_804 hM ρ₁).toSubfield ≤
        (Subfield.closure (Set.range (algebraMap L₁ (mvpolyPolyDef_804 hM ρ₁)) ∪
          Set.range φ)).map (mvpolyPolyDef_804 hM ρ₁).val.toRingHom := by
      have hadj : (mvpolyPolyDef_804 hM ρ₁).toSubfield = Subfield.closure
          (Set.range (algebraMap L₁ F₁) ∪ Set.range fun c =>
            ρ₁ (X c) / ρ₁ (X (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩))) :=
        IntermediateField.adjoin_toSubfield _ _
      rw [hadj]
      refine Subfield.closure_le.mpr ?_
      rintro _ (⟨a, rfl⟩ | ⟨c, rfl⟩)
      · exact Subfield.mem_map.mpr
          ⟨algebraMap L₁ _ a, Subfield.subset_closure (Or.inl ⟨a, rfl⟩), rfl⟩
      · refine Subfield.mem_map.mpr
          ⟨φ (IsDiffMatrixMatrixEventuallyPred hM ρ c), Subfield.subset_closure (Or.inr ⟨_, rfl⟩), ?_⟩
        show (φ (IsDiffMatrixMatrixEventuallyPred hM ρ c) : F₁) = _
        rw [h_step_hyp_10802 (π (X c) / π (X (IsMatrixLinearLtPred38 hM))) _
          (by rw [map_div₀, h_step_hyp_30608, h_step_hyp_30608]; rfl), map_div₀, h_step_hyp_49534, h_step_hyp_49534, h_step_hyp_46422, h_step_hyp_46422]
        rfl
    obtain ⟨y, hy, hyx⟩ := Subfield.mem_map.mp (hle hx)
    have : y = ⟨x, hx⟩ := Subtype.ext hyx
    exact this ▸ hy

end Arithmetic2.AbelianHeights
