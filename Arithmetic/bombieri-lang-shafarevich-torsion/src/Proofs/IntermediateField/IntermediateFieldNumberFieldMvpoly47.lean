module
public import Proofs.Measure.MeasureIntegralIntermediateField
import Proofs.Measure.MeasurableMeasureIntegralLe7

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial

variable {g M : ℕ}

private theorem complex_deriv_of_mvpoly_lem_22 {k : Type} [Field k] (s : k →+* ℂ)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : AuxNs1421 τ) (p : MvPolynomial (aux_sym_10374 g M) k) :
    Differentiable ℂ (eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp s)
      (fun c z => aux_sym_3667 M τ z c) p) := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [eval₂Hom_C]; exact differentiable_const (s a)
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | mul_X p c hp =>
    rw [map_mul, eval₂Hom_X']
    exact hp.mul (MeasurableMeasureNs59.complex_deriv_lem_25 hτ.2 c)

private theorem aux_lem_3962 {k : Type} [Field k] (s : k →+* ℂ)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : AuxNs1421 τ) : (mvpolyMatrixIdealDef_10 k s τ M).IsPrime := by
  refine ⟨fun h => ?_, fun {p q} hpq => ?_⟩
  · have h1 := congrFun (RingHom.mem_ker.mp ((Ideal.eq_top_iff_one _).mp h)) 0
    simp at h1
  · simp only [mvpolyMatrixIdealDef_10, RingHom.mem_ker, map_mul] at hpq ⊢
    by_contra! h
    obtain ⟨hp, hq⟩ := h
    have ex : ∀ f : (Fin g → ℂ) → ℂ, f ≠ 0 → ∃ z, f z ≠ 0 := fun f hf => by
      by_contra! h'
      exact hf (funext h')
    have h1 := MeasurableMeasureNs59.ne_zero_of_complex_deriv_lem_6
      (complex_deriv_of_mvpoly_lem_22 s hτ p) (ex _ hp)
    have h2 := MeasurableMeasureNs59.ne_zero_of_complex_deriv_lem_6
      (complex_deriv_of_mvpoly_lem_22 s hτ q) (ex _ hq)
    obtain ⟨z, aux_sym_10234, hz2⟩ := (h1.and h2).exists
    exact mul_ne_zero aux_sym_10234 hz2 (congrFun hpq z)

private theorem mvpoly_ideal_of_matrix_lem {k : Type} [Field k] (s : k →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) :
    mvpolyMatrixIdealDef_10 k s τ M =
      Ideal.comap (MvPolynomial.map s) (mvpolyMatrixIdealDef_10 ℂ (RingHom.id ℂ) τ M) := by
  ext p
  simp only [mvpolyMatrixIdealDef_10, Ideal.mem_comap, RingHom.mem_ker, coe_eval₂Hom, eval₂_map,
    RingHom.comp_id]

private theorem of_number_field_ring_hom_lem_17 {L L₁ K K₁ : Type} [Field L] [NumberField L]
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
  let h_step_48308 : K →ₐ[L] K₁ := { φ with commutes' := fun a => RingHom.congr_fun hφ a }
  let A : IntermediateField L K₁ := h_step_48308.fieldRange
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
    have h_step_43920 : IsIntegral L k := by
      rw [← isIntegral_algHom_iff h_step_48308 h_step_48308.injective, hk]
      exact hj.map A.val
    obtain ⟨a, rfl⟩ := halg k h_step_43920.isAlgebraic
    exact ⟨a, Subtype.ext ((h_step_48308.commutes a).symm.trans hk)⟩
  obtain ⟨q₀, h_step_31958, h_step_25481, h_step_32822⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    ((Polynomial.lifts_iff_coeff_lifts _).mpr hcoeff) (minpoly.monic hintA)
  have aux_sym_5102 : Polynomial.aeval pb.gen q₀ = 0 := by
    apply (algebraMap L₁ K₁).injective
    rw [map_zero, ← Polynomial.aeval_algebraMap_apply, ← Polynomial.aeval_map_algebraMap A,
      h_step_31958, minpoly.aeval]
  have aux_sym_8921 : pb.dim ≤ (minpoly A (algebraMap L₁ K₁ pb.gen)).natDegree := by
    rw [← h_step_25481, ← pb.natDegree_minpoly]
    exact Polynomial.natDegree_le_of_dvd (minpoly.dvd L pb.gen aux_sym_5102) h_step_32822.ne_zero
  have hli : LinearIndependent A (algebraMap L₁ K₁ ∘ pb.basis) := by
    have := (linearIndependent_pow (K := A) (algebraMap L₁ K₁ pb.gen)).comp (Fin.castLE aux_sym_8921)
      (Fin.castLE_injective aux_sym_8921)
    convert this using 1
    funext i
    simp [pb.coe_basis]
  have H : A.LinearDisjoint L₁ := IntermediateField.LinearDisjoint.of_basis_right' pb.basis hli
  have hxA : LinearIndependent L
      (fun j => (⟨φ (x j), AlgHom.mem_fieldRange.mpr ⟨x j, rfl⟩⟩ : A)) := by
    apply LinearIndependent.of_comp A.val.toLinearMap
    exact hx.map' h_step_48308.toLinearMap (LinearMap.ker_eq_bot.mpr h_step_48308.injective)
  exact H.linearIndependent_left hxA

theorem aux_lem_20431 : numberFieldMvpolyMatrixDef_34 := by
  intro g M hM τ L _ _ i L₁ _ _ _ i₁ F _ _ ρ hτ hi hρ h_step_45035 halg
  classical
  have hI₁ := mvpoly_ideal_of_matrix_lem (M := M) i₁ τ
  have hI := mvpoly_ideal_of_matrix_lem (M := M) i τ
  have h_step_14174 : (MvPolynomial.map i₁).comp (MvPolynomial.map (algebraMap L L₁)) =
      (MvPolynomial.map i : MvPolynomial (aux_sym_10374 g M) L →+* _) := by
    refine RingHom.ext fun p => ?_
    simp only [RingHom.comp_apply, MvPolynomial.map_map, hi]
  have h_step_9397 : Ideal.comap (MvPolynomial.map (algebraMap L L₁)) (mvpolyMatrixIdealDef_10 L₁ i₁ τ M) =
      mvpolyMatrixIdealDef_10 L i τ M := by
    rw [hI₁, hI, Ideal.comap_comap, h_step_14174]
  have : (mvpolyMatrixIdealDef_10 L₁ i₁ τ M).IsPrime := aux_lem_3962 i₁ hτ
  let Q₁ := MvPolynomial (aux_sym_10374 g M) L₁ ⧸ mvpolyMatrixIdealDef_10 L₁ i₁ τ M
  let F₁ := FractionRing Q₁
  let ρ₁ : MvPolynomial (aux_sym_10374 g M) L₁ →ₐ[L₁] F₁ :=
    (IsScalarTower.toAlgHom L₁ Q₁ F₁).comp (Ideal.Quotient.mkₐ L₁ _)
  have h_step_44265 : RingHom.ker ρ₁ = mvpolyMatrixIdealDef_10 L₁ i₁ τ M := by
    ext p
    simp [ρ₁, RingHom.mem_ker]
    exact Ideal.Quotient.eq_zero_iff_mem
  have h_step_4356 : mvpolyMatrixIdealDef_3 L₁ i₁ τ M := by
    unfold mvpolyMatrixIdealDef_3
    apply le_antisymm
    · exact Ideal.map_le_iff_le_comap.mpr hI₁.le
    · rw [← h_step_45035, ← h_step_14174, ← Ideal.map_map]
      exact Ideal.map_mono (Ideal.map_le_iff_le_comap.mpr h_step_9397.ge)
  have hC₁ : ∀ a : L₁, ρ₁ (C a) = algebraMap L₁ F₁ a := fun a => ρ₁.commutes a
  have hC : ∀ a : L, ρ (C a) = algebraMap L F a := fun a => ρ.commutes a
  let ψ : MvPolynomial (aux_sym_10374 g M) L →+* F₁ :=
    (ρ₁ : MvPolynomial (aux_sym_10374 g M) L₁ →+* F₁).comp (MvPolynomial.map (algebraMap L L₁))
  have h_step_12616 : ∀ a : L, ψ (C a) = algebraMap L₁ F₁ (algebraMap L L₁ a) := fun a => by
    simp only [ψ, RingHom.comp_apply, MvPolynomial.map_C, RingHom.coe_coe, hC₁]
  have h_step_41002 : ∀ c, ψ (X c) = ρ₁ (X c) := fun c => by
    simp only [ψ, RingHom.comp_apply, MvPolynomial.map_X, RingHom.coe_coe]
  have hψ : ∀ p, ψ p = 0 ↔ p ∈ mvpolyMatrixIdealDef_10 L i τ M := fun p => by
    have h := RingHom.mem_ker (f := ρ₁) (r := MvPolynomial.map (algebraMap L L₁) p)
    rw [h_step_44265] at h
    rw [← h_step_9397, Ideal.mem_comap, h]
    rfl
  have h_step_50236 : ∀ p, ρ p = 0 ↔ p ∈ mvpolyMatrixIdealDef_10 L i τ M := fun p => by
    rw [← hρ, RingHom.mem_ker]
  have : (mvpolyMatrixIdealDef_10 L i τ M).IsPrime := hρ ▸ RingHom.ker_isPrime ρ
  let Q := MvPolynomial (aux_sym_10374 g M) L ⧸ mvpolyMatrixIdealDef_10 L i τ M
  let h_step_25401 : Q →ₐ[L] F := Ideal.Quotient.liftₐ _ ρ fun p hp => (h_step_50236 p).mpr hp
  let aux_sym_656 : Q →+* F₁ := Ideal.Quotient.lift _ ψ fun p hp => (hψ p).mpr hp
  have h_step_10759 : Function.Injective h_step_25401 := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((h_step_50236 p).mp hx)
  have h_step_12147 : Function.Injective aux_sym_656 := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((hψ p).mp hx)
  let aux_sym_779 := FractionRing Q
  let α : aux_sym_779 →ₐ[L] F := IsFractionRing.liftAlgHom h_step_10759
  let β : aux_sym_779 →+* F₁ := IsFractionRing.lift h_step_12147
  let π : MvPolynomial (aux_sym_10374 g M) L →+* aux_sym_779 :=
    (algebraMap Q aux_sym_779).comp (Ideal.Quotient.mk _)
  have h_step_27021 : ∀ p, α (π p) = ρ p := fun p => by
    simp [α, π, h_step_25401, IsFractionRing.lift_algebraMap]
    rfl
  have h_step_43854 : ∀ p, β (π p) = ψ p := fun p => by
    simp [β, π, aux_sym_656, IsFractionRing.lift_algebraMap]
    rfl
  have h_step_46499 : ∀ x ∈ intermediateFieldMvpolyAlgHomDef_5 hM ρ, ∃ y, β y ∈ intermediateFieldMvpolyAlgHomDef_5 hM ρ₁ ∧ α y = x := by
    intro x hx
    have hle : (intermediateFieldMvpolyAlgHomDef_5 hM ρ).toSubfield ≤
        ((intermediateFieldMvpolyAlgHomDef_5 hM ρ₁).toSubfield.comap β).map (α : aux_sym_779 →+* F) := by
      rw [intermediateFieldMvpolyAlgHomDef_5, IntermediateField.adjoin_toSubfield]
      refine Subfield.closure_le.mpr ?_
      rintro _ (⟨a, rfl⟩ | ⟨c, rfl⟩)
      · refine Subfield.mem_map.mpr ⟨π (C a), ?_, ?_⟩
        · show β (π (C a)) ∈ intermediateFieldMvpolyAlgHomDef_5 hM ρ₁
          rw [h_step_43854, h_step_12616]
          exact (intermediateFieldMvpolyAlgHomDef_5 hM ρ₁).algebraMap_mem _
        · show α (π (C a)) = _
          rw [h_step_27021, hC]
      · refine Subfield.mem_map.mpr ⟨π (X c) / π (X (aux_sym_5276 hM)), ?_, ?_⟩
        · show β (π (X c) / π (X (aux_sym_5276 hM))) ∈ intermediateFieldMvpolyAlgHomDef_5 hM ρ₁
          rw [map_div₀, h_step_43854, h_step_43854, h_step_41002, h_step_41002]
          exact IntermediateField.subset_adjoin _ _ ⟨c, rfl⟩
        · show α (π (X c) / π (X (aux_sym_5276 hM))) = _
          rw [map_div₀, h_step_27021, h_step_27021]
          rfl
    obtain ⟨y, hy, hxy⟩ := Subfield.mem_map.mp (hle hx)
    exact ⟨y, hy, hxy⟩
  have h_step_23370 : ∀ x : intermediateFieldMvpolyAlgHomDef_5 hM ρ, (x : F) ∈ α.range := fun x => by
    obtain ⟨y, -, hy⟩ := h_step_46499 x x.2
    exact ⟨y, hy⟩
  let e := AlgEquiv.ofInjectiveField α
  have he : ∀ y (h : α y ∈ α.range), e.symm ⟨α y, h⟩ = y := fun y h => by
    rw [AlgEquiv.symm_apply_eq]
    rfl
  let ι : intermediateFieldMvpolyAlgHomDef_5 hM ρ →+* α.range :=
    ((intermediateFieldMvpolyAlgHomDef_5 hM ρ).val.toRingHom).codRestrict α.range h_step_23370
  let φ' : intermediateFieldMvpolyAlgHomDef_5 hM ρ →+* F₁ := β.comp (e.symm.toAlgHom.toRingHom.comp ι)
  have h_step_2724 : ∀ (y : aux_sym_779) (x : intermediateFieldMvpolyAlgHomDef_5 hM ρ), (x : F) = α y → φ' x = β y := by
    intro y x hxy
    have hι : ι x = ⟨α y, AlgHom.mem_range_self α y⟩ := Subtype.ext hxy
    show β (e.symm (ι x)) = β y
    rw [hι]
    exact congrArg β (he y _)
  have h_step_51011 : ∀ x, φ' x ∈ intermediateFieldMvpolyAlgHomDef_5 hM ρ₁ := fun x => by
    obtain ⟨y, hy, hxy⟩ := h_step_46499 x x.2
    rw [h_step_2724 y x hxy.symm]
    exact hy
  let φ : intermediateFieldMvpolyAlgHomDef_5 hM ρ →+* intermediateFieldMvpolyAlgHomDef_5 hM ρ₁ := φ'.codRestrict _ h_step_51011
  have h_step_9483 : ∀ (y : aux_sym_779) (x : intermediateFieldMvpolyAlgHomDef_5 hM ρ), (x : F) = α y → (φ x : F₁) = β y :=
    h_step_2724
  have h_step_17733 : φ.comp (algebraMap L (intermediateFieldMvpolyAlgHomDef_5 hM ρ)) =
      (algebraMap L₁ (intermediateFieldMvpolyAlgHomDef_5 hM ρ₁)).comp (algebraMap L L₁) := by
    ext a
    simp only [RingHom.comp_apply]
    rw [h_step_9483 (π (C a)) _ (by rw [h_step_27021, hC]; rfl), h_step_43854, h_step_12616]
    rfl
  refine ⟨F₁, inferInstance, inferInstance, ρ₁, φ, h_step_44265, h_step_4356, h_step_17733, ?_, ?_⟩
  · have hb : (algebraMap L (intermediateFieldMvpolyAlgHomDef_5 hM ρ)).toAlgebra =
        (inferInstance : Algebra L (intermediateFieldMvpolyAlgHomDef_5 hM ρ)) :=
      Algebra.algebra_ext _ _ fun _ => rfl
    refine of_number_field_ring_hom_lem_17 _ _ φ h_step_17733 fun k hk => halg k ?_
    rw [hb] at hk
    exact hk
  · rw [eq_top_iff]
    rintro ⟨x, hx⟩ -
    have hle : (intermediateFieldMvpolyAlgHomDef_5 hM ρ₁).toSubfield ≤
        (Subfield.closure (Set.range (algebraMap L₁ (intermediateFieldMvpolyAlgHomDef_5 hM ρ₁)) ∪
          Set.range φ)).map (intermediateFieldMvpolyAlgHomDef_5 hM ρ₁).val.toRingHom := by
      have hadj : (intermediateFieldMvpolyAlgHomDef_5 hM ρ₁).toSubfield = Subfield.closure
          (Set.range (algebraMap L₁ F₁) ∪ Set.range fun c =>
            ρ₁ (X c) / ρ₁ (X (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩))) :=
        IntermediateField.adjoin_toSubfield _ _
      rw [hadj]
      refine Subfield.closure_le.mpr ?_
      rintro _ (⟨a, rfl⟩ | ⟨c, rfl⟩)
      · exact Subfield.mem_map.mpr
          ⟨algebraMap L₁ _ a, Subfield.subset_closure (Or.inl ⟨a, rfl⟩), rfl⟩
      · refine Subfield.mem_map.mpr
          ⟨φ (auxDef_13540 hM ρ c), Subfield.subset_closure (Or.inr ⟨_, rfl⟩), ?_⟩
        show (φ (auxDef_13540 hM ρ c) : F₁) = _
        rw [h_step_9483 (π (X c) / π (X (aux_sym_5276 hM))) _
          (by rw [map_div₀, h_step_27021, h_step_27021]; rfl), map_div₀, h_step_43854, h_step_43854, h_step_41002, h_step_41002]
        rfl
    obtain ⟨y, hy, hyx⟩ := Subfield.mem_map.mp (hle hx)
    have : y = ⟨x, hx⟩ := Subtype.ext hyx
    exact this ▸ hy

end aux_sym_5167.aux_sym_6953
