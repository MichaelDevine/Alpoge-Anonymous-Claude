module
public import Proofs.Measure.MeasureNumberFieldMvpoly3
public import Proofs.Measure.MeasureIntermediateFieldMvpoly2
public import Proofs.Measure.MeasureMvpolyRingHom3
public import Proofs.Measure.MeasurableMeasureComplexEqZero
public import Proofs.Matrix.MatrixComplexContinuousLe2
public import Proofs.Matrix.MatrixComplexDerivLe10
public import Proofs.MvPolynomial.MvpolyMatrixSubmodule34
public import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
public import Mathlib.RingTheory.Trace.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial MeasureTheory

private lemma eq_of_matrix_ring_hom_lem_4 {g : ℕ} (L : Type) [Field L] (i : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (M : ℕ) :
    mvpolyMatrixIdealDef_7 L i τ M (Equiv.refl _) (fun _ => 1) = mvpolyMatrixIdealDef_10 L i τ M := by
  unfold mvpolyMatrixIdealDef_7 mvpolyMatrixIdealDef_10
  congr 2
  funext c z
  simp

private lemma of_mvpoly_matrix_lem_13 {g M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : AuxNs1421 τ)
    {L : Type} [Field L] {i : L →+* ℂ} {F : Type} [Field F] [Algebra L F]
    {ρ : MvPolynomial (aux_sym_10374 g M) L →ₐ[L] F} (hρ : mvpolyMatrixRingHomDef_8 L i τ M F ρ) :
    MeasureIntermediateFieldNs3.AuxNs1802 i τ ρ :=
  ⟨hρ, fun c => differentiableOn_univ.mp (aux_lem_15788 g M τ hτ c).differentiableOn,
    aux_lem_11528 aux_lem_15788 aux_lem_19742 g M τ hτ L i⟩

section Lift

variable {g M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {L L' : Type} [Field L] [Field L']
  [Algebra L L'] {i : L →+* ℂ} {i' : L' →+* ℂ} {F F' : Type} [Field F] [Field F'] [Algebra L F]
  [Algebra L' F'] {ρ : MvPolynomial (aux_sym_10374 g M) L →ₐ[L] F}
  {ρ' : MvPolynomial (aux_sym_10374 g M) L' →ₐ[L'] F'}

private lemma mvpoly_alg_hom_of_complex_lem (hi : i'.comp (algebraMap L L') = i)
    (P : MvPolynomial (aux_sym_10374 g M) L) (z : Fin g → ℂ) :
    MeasureIntermediateFieldNs3.auxDef_7016 i' τ (MvPolynomial.map (algebraMap L L') P) z =
      MeasureIntermediateFieldNs3.auxDef_7016 i τ P z := by
  simp only [MeasureIntermediateFieldNs3.auxDef_7016, mvpolyMatrixRingHomDef_3, MvPolynomial.eval₂_map, hi]

private lemma mvpoly_alg_hom_iff_lem (hi : i'.comp (algebraMap L L') = i)
    (P : MvPolynomial (aux_sym_10374 g M) L) :
    MvPolynomial.map (algebraMap L L') P ∈ mvpolyMatrixIdealDef_10 L' i' τ M ↔
      P ∈ mvpolyMatrixIdealDef_10 L i τ M := by
  simp only [mvpolyMatrixIdealDef_10, RingHom.mem_ker, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_map,
    RingHom.comp_assoc, hi]

private lemma iff_of_mvpoly_lem (hi : i'.comp (algebraMap L L') = i)
    (hρ : mvpolyMatrixRingHomDef_8 L i τ M F ρ) (h_step_39170 : mvpolyMatrixRingHomDef_8 L' i' τ M F' ρ')
    (P : MvPolynomial (aux_sym_10374 g M) L) :
    ρ' (MvPolynomial.map (algebraMap L L') P) = 0 ↔ ρ P = 0 := by
  rw [← RingHom.mem_ker, ← RingHom.mem_ker, show RingHom.ker ρ' = _ from h_step_39170,
    show RingHom.ker ρ = _ from hρ]
  exact mvpoly_alg_hom_iff_lem hi P

private def mvpolyAlgHomDef_31 (hM : 0 < M) (ρ : MvPolynomial (aux_sym_10374 g M) L →ₐ[L] F)
    (ρ' : MvPolynomial (aux_sym_10374 g M) L' →ₐ[L'] F') (k : intermediateFieldMvpolyAlgHomDef_5 hM ρ) : F' :=
  ρ' (MvPolynomial.map (algebraMap L L') (MeasureIntermediateFieldNs3.aux_lem_5079 k).choose) /
    ρ' (MvPolynomial.map (algebraMap L L') (MeasureIntermediateFieldNs3.aux_lem_5079 k).choose_spec.choose)

private lemma mvpoly_alg_hom_eq_lem_59 {hM : 0 < M} (hi : i'.comp (algebraMap L L') = i)
    (hρ : mvpolyMatrixRingHomDef_8 L i τ M F ρ) (h_step_39170 : mvpolyMatrixRingHomDef_8 L' i' τ M F' ρ')
    (k : intermediateFieldMvpolyAlgHomDef_5 hM ρ) {P Q : MvPolynomial (aux_sym_10374 g M) L} (hQ : ρ Q ≠ 0)
    (hk : (k : F) = ρ P / ρ Q) :
    mvpolyAlgHomDef_31 hM ρ ρ' k = ρ' (MvPolynomial.map (algebraMap L L') P) /
      ρ' (MvPolynomial.map (algebraMap L L') Q) := by
  unfold mvpolyAlgHomDef_31
  generalize_proofs h
  obtain ⟨h_step_38679, hk₀⟩ := h.choose_spec.choose_spec
  have h_step_30513 := (iff_of_mvpoly_lem hi hρ h_step_39170 h.choose_spec.choose).not.mpr h_step_38679
  have hQ' := (iff_of_mvpoly_lem hi hρ h_step_39170 Q).not.mpr hQ
  rw [div_eq_div_iff h_step_30513 hQ']
  have h1 : ρ (h.choose * Q - P * h.choose_spec.choose) = 0 := by
    have h2 := hk₀.symm.trans hk
    rw [div_eq_div_iff h_step_38679 hQ] at h2
    rw [map_sub, map_mul, map_mul, h2, sub_self]
  have h3 := (iff_of_mvpoly_lem hi hρ h_step_39170 _).mpr h1
  simp only [map_sub, map_mul, sub_eq_zero] at h3
  exact h3

private def ring_hom_aux {hM : 0 < M} (hi : i'.comp (algebraMap L L') = i)
    (hρ : mvpolyMatrixRingHomDef_8 L i τ M F ρ) (h_step_39170 : mvpolyMatrixRingHomDef_8 L' i' τ M F' ρ') :
    intermediateFieldMvpolyAlgHomDef_5 hM ρ →+* F' where
  toFun := mvpolyAlgHomDef_31 hM ρ ρ'
  map_one' := by
    change mvpolyAlgHomDef_31 hM ρ ρ' 1 = 1
    rw [mvpoly_alg_hom_eq_lem_59 hi hρ h_step_39170 1 (P := 1) (Q := 1) (by simp) (by simp)]
    simp
  map_mul' a b := by
    change mvpolyAlgHomDef_31 hM ρ ρ' (a * b) = mvpolyAlgHomDef_31 hM ρ ρ' a * mvpolyAlgHomDef_31 hM ρ ρ' b
    obtain ⟨P, Q, hQ, ha⟩ := MeasureIntermediateFieldNs3.aux_lem_5079 a
    obtain ⟨P', Q', hQ', hb⟩ := MeasureIntermediateFieldNs3.aux_lem_5079 b
    rw [mvpoly_alg_hom_eq_lem_59 hi hρ h_step_39170 a hQ ha, mvpoly_alg_hom_eq_lem_59 hi hρ h_step_39170 b hQ' hb,
      mvpoly_alg_hom_eq_lem_59 hi hρ h_step_39170 (a * b) (P := P * P') (Q := Q * Q') (by simpa using mul_ne_zero hQ hQ')
        (by rw [IntermediateField.coe_mul, ha, hb, map_mul, map_mul, mul_div_mul_comm])]
    simp only [map_mul, mul_div_mul_comm]
  map_zero' := by
    change mvpolyAlgHomDef_31 hM ρ ρ' 0 = 0
    rw [mvpoly_alg_hom_eq_lem_59 hi hρ h_step_39170 0 (P := 0) (Q := 1) (by simp) (by simp)]
    simp
  map_add' a b := by
    change mvpolyAlgHomDef_31 hM ρ ρ' (a + b) = mvpolyAlgHomDef_31 hM ρ ρ' a + mvpolyAlgHomDef_31 hM ρ ρ' b
    obtain ⟨P, Q, hQ, ha⟩ := MeasureIntermediateFieldNs3.aux_lem_5079 a
    obtain ⟨P', Q', hQ', hb⟩ := MeasureIntermediateFieldNs3.aux_lem_5079 b
    have h_step_30683 := (iff_of_mvpoly_lem hi hρ h_step_39170 Q).not.mpr hQ
    have h_step_55054 := (iff_of_mvpoly_lem hi hρ h_step_39170 Q').not.mpr hQ'
    rw [mvpoly_alg_hom_eq_lem_59 hi hρ h_step_39170 a hQ ha, mvpoly_alg_hom_eq_lem_59 hi hρ h_step_39170 b hQ' hb,
      mvpoly_alg_hom_eq_lem_59 hi hρ h_step_39170 (a + b) (P := P * Q' + P' * Q) (Q := Q * Q')
        (by simpa using mul_ne_zero hQ hQ')
        (by rw [IntermediateField.coe_add, ha, hb, div_add_div _ _ hQ hQ']; simp only [map_add,
          map_mul]; ring),
      div_add_div _ _ h_step_30683 h_step_55054]
    simp only [map_add, map_mul]
    ring

private lemma alg_hom_lem_62 {hM : 0 < M} (hi : i'.comp (algebraMap L L') = i)
    (hρ : mvpolyMatrixRingHomDef_8 L i τ M F ρ) (h_step_39170 : mvpolyMatrixRingHomDef_8 L' i' τ M F' ρ') (a : L) :
    ring_hom_aux (hM := hM) hi hρ h_step_39170 (algebraMap L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) a) =
      algebraMap L' F' (algebraMap L L' a) := by
  change mvpolyAlgHomDef_31 hM ρ ρ' _ = _
  rw [mvpoly_alg_hom_eq_lem_59 hi hρ h_step_39170 _ (P := C a) (Q := 1) (by simp) (by simp [MvPolynomial.algHom_C])]
  simp [MvPolynomial.algHom_C]

private lemma of_alg_hom_lem_132 {hM : 0 < M} (hi : i'.comp (algebraMap L L') = i)
    (hρ : mvpolyMatrixRingHomDef_8 L i τ M F ρ) (h_step_39170 : mvpolyMatrixRingHomDef_8 L' i' τ M F' ρ') (c : aux_sym_10374 g M)
    (hx : ρ (X c) / ρ (X (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)) ∈ intermediateFieldMvpolyAlgHomDef_5 hM ρ) :
    ring_hom_aux (hM := hM) hi hρ h_step_39170 ⟨_, hx⟩ =
      ρ' (X c) / ρ' (X (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)) := by
  change mvpolyAlgHomDef_31 hM ρ ρ' _ = _
  by_cases h0 : ρ (X (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩) : MvPolynomial (aux_sym_10374 g M) L) = 0
  · have h_step_51736 := (iff_of_mvpoly_lem hi hρ h_step_39170 _).mpr h0
    rw [MvPolynomial.map_X] at h_step_51736
    rw [mvpoly_alg_hom_eq_lem_59 hi hρ h_step_39170 _ (P := 0) (Q := 1) (by simp) (by simp [h0]), h_step_51736]
    simp
  · rw [mvpoly_alg_hom_eq_lem_59 hi hρ h_step_39170 _ h0 rfl]
    simp only [MvPolynomial.map_X]

private lemma mem_of_alg_hom_lem_50 {hM : 0 < M} (hi : i'.comp (algebraMap L L') = i)
    (hρ : mvpolyMatrixRingHomDef_8 L i τ M F ρ) (h_step_39170 : mvpolyMatrixRingHomDef_8 L' i' τ M F' ρ')
    (k : intermediateFieldMvpolyAlgHomDef_5 hM ρ) : ring_hom_aux hi hρ h_step_39170 k ∈ intermediateFieldMvpolyAlgHomDef_5 hM ρ' := by
  obtain ⟨x, hx⟩ := k
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨c, rfl⟩ := hx
    have h := of_alg_hom_lem_132 (hM := hM) hi hρ h_step_39170 c (IntermediateField.subset_adjoin L _ ⟨c, rfl⟩)
    have hmem : ρ' (X c) / ρ' (X (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)) ∈
        intermediateFieldMvpolyAlgHomDef_5 hM ρ' := IntermediateField.subset_adjoin L' _ ⟨c, rfl⟩
    rw [← h] at hmem
    exact hmem
  | algebraMap a =>
    rw [show (⟨algebraMap L F a, _⟩ : intermediateFieldMvpolyAlgHomDef_5 hM ρ) =
      algebraMap L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) a from rfl, alg_hom_lem_62 hi hρ h_step_39170]
    exact IntermediateField.algebraMap_mem _ _
  | add x y hx hy ihx ihy =>
    rw [show (⟨x + y, _⟩ : intermediateFieldMvpolyAlgHomDef_5 hM ρ) = ⟨x, hx⟩ + ⟨y, hy⟩ from rfl, map_add]
    exact add_mem ihx ihy
  | inv x hx ih =>
    rw [show (⟨x⁻¹, _⟩ : intermediateFieldMvpolyAlgHomDef_5 hM ρ) = (⟨x, hx⟩)⁻¹ from rfl, map_inv₀]
    exact inv_mem ih
  | mul x y hx hy ihx ihy =>
    rw [show (⟨x * y, _⟩ : intermediateFieldMvpolyAlgHomDef_5 hM ρ) = ⟨x, hx⟩ * ⟨y, hy⟩ from rfl, map_mul]
    exact mul_mem ihx ihy

private def ringHomAlgHomDef_37 {hM : 0 < M} (hi : i'.comp (algebraMap L L') = i)
    (hρ : mvpolyMatrixRingHomDef_8 L i τ M F ρ) (h_step_39170 : mvpolyMatrixRingHomDef_8 L' i' τ M F' ρ') :
    intermediateFieldMvpolyAlgHomDef_5 hM ρ →+* intermediateFieldMvpolyAlgHomDef_5 hM ρ' :=
  (ring_hom_aux hi hρ h_step_39170).codRestrict _ (mem_of_alg_hom_lem_50 hi hρ h_step_39170)

private lemma of_alg_hom_lem_189 {hM : 0 < M} (hτ : AuxNs1421 τ)
    (hi : i'.comp (algebraMap L L') = i)
    (hρ : mvpolyMatrixRingHomDef_8 L i τ M F ρ) (h_step_39170 : mvpolyMatrixRingHomDef_8 L' i' τ M F' ρ')
    (k : intermediateFieldMvpolyAlgHomDef_5 hM ρ) :
    ∀ᵐ z, MeasureIntermediateFieldNs3.mvpolyMatrixRingHomDef_9 i' τ ρ' ((ringHomAlgHomDef_37 hi hρ h_step_39170 k : _) : F') z =
      MeasureIntermediateFieldNs3.mvpolyMatrixRingHomDef_9 i τ ρ (k : F) z := by
  obtain ⟨P, Q, hQ, hk⟩ := MeasureIntermediateFieldNs3.aux_lem_5079 k
  have hQ' := (iff_of_mvpoly_lem hi hρ h_step_39170 Q).not.mpr hQ
  have h1 := MeasureIntermediateFieldNs3.eventually_ne_zero_of_mvpoly_lem (of_mvpoly_matrix_lem_13 hτ hρ) hQ hk
  have h2 := MeasureIntermediateFieldNs3.eventually_ne_zero_of_mvpoly_lem (of_mvpoly_matrix_lem_13 hτ h_step_39170) hQ'
    (k := ((ringHomAlgHomDef_37 hi hρ h_step_39170 k : _) : F')) (mvpoly_alg_hom_eq_lem_59 hi hρ h_step_39170 k hQ hk)
  refine MeasureIntermediateFieldNs3.of_complex_eventually_lem_4 ?_
  filter_upwards [h1, h2] with z aux_sym_10234 hz2
  rw [hz2.2, aux_sym_10234.2, mvpoly_alg_hom_of_complex_lem hi, mvpoly_alg_hom_of_complex_lem hi]

end Lift

private lemma sum_ne_zero_of_alg_hom_lem {L L' K K' : Type} [Field L] [Field L'] [Field K]
    [Field K'] [CharZero K] [Algebra L L'] [Algebra L K] [Algebra L' K'] [Algebra K K']
    [FiniteDimensional K K'] [Algebra.IsAlgebraic L L']
    (hΦ : ∀ a, algebraMap K K' (algebraMap L K a) = algebraMap L' K' (algebraMap L L' a))
    {n : ℕ} (r : Fin n → K) (e' : Fin n → K') (halg : ∀ j, IsAlgebraic L' (e' j)) (aux_sym_8036 : e' ≠ 0)
    (hsum : ∑ j, e' j * algebraMap K K' (r j) = 0) :
    ∃ e : Fin n → K, (∀ j, IsAlgebraic L (e j)) ∧ e ≠ 0 ∧ ∑ j, e j * r j = 0 := by
  let _ : Algebra L K' := ((algebraMap L' K').comp (algebraMap L L')).toAlgebra
  have : IsScalarTower L L' K' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower L K K' := IsScalarTower.of_algebraMap_eq fun a => (hΦ a).symm
  obtain ⟨j₀, aux_sym_1391⟩ := Function.ne_iff.mp aux_sym_8036
  have h_step_51089 : ∀ j, IsAlgebraic L (e' j) := fun j => (halg j).restrictScalars L
  have hint : ∀ j, IsIntegral L ((e' j₀)⁻¹ * e' j) := fun j =>
    isAlgebraic_iff_isIntegral.mp ((IsAlgebraic.inv_iff.mpr (h_step_51089 j₀)).mul (h_step_51089 j))
  refine ⟨fun j => Algebra.trace K K' ((e' j₀)⁻¹ * e' j),
    fun j => (Algebra.isIntegral_trace (hint j)).isAlgebraic, ?_, ?_⟩
  · intro h
    have h1 := congr_fun h j₀
    simp only [inv_mul_cancel₀ aux_sym_1391, Pi.zero_apply] at h1
    rw [← map_one (algebraMap K K'), Algebra.trace_algebraMap, nsmul_eq_mul, mul_one,
      Nat.cast_eq_zero] at h1
    exact Module.finrank_pos.ne' h1
  · have h1 : ∑ j, Algebra.trace K K' ((e' j₀)⁻¹ * e' j) * r j =
        Algebra.trace K K' ((e' j₀)⁻¹ * ∑ j, e' j * algebraMap K K' (r j)) := by
      rw [Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_comm, ← smul_eq_mul (r j), ← LinearMap.map_smul, Algebra.smul_def]
      ring_nf
    rw [h1, hsum, mul_zero, map_zero]

private lemma of_intermediate_field_alg_hom_lem_4 {L L' K K' : Type} [Field L] [Field L'] [Field K]
    [Field K'] [Algebra L L'] [Algebra L K] [Algebra L' K'] [Algebra K K']
    [FiniteDimensional L L']
    (hΦ : ∀ a, algebraMap K K' (algebraMap L K a) = algebraMap L' K' (algebraMap L L' a))
    (htop : ∀ y : K', y ∈ IntermediateField.adjoin K (Set.range (algebraMap L' K'))) :
    FiniteDimensional K K' := by
  let _ : Algebra L K' := ((algebraMap L' K').comp (algebraMap L L')).toAlgebra
  have : IsScalarTower L L' K' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower L K K' := IsScalarTower.of_algebraMap_eq fun a => (hΦ a).symm
  let b := Module.finBasis L L'
  let T := IntermediateField.adjoin K (Set.range fun k => algebraMap L' K' (b k))
  have : FiniteDimensional K T := IntermediateField.finiteDimensional_adjoin fun x hx => by
    obtain ⟨k, rfl⟩ := hx
    exact ((Algebra.IsIntegral.isIntegral (R := L) (b k)).algebraMap).tower_top
  have hle : IntermediateField.adjoin K (Set.range (algebraMap L' K')) ≤ T := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨a, rfl⟩
    rw [← b.sum_repr a, map_sum]
    refine sum_mem fun k _ => ?_
    rw [Algebra.smul_def, map_mul, ← hΦ]
    exact mul_mem (IntermediateField.algebraMap_mem _ _)
      (IntermediateField.subset_adjoin _ _ ⟨k, rfl⟩)
  have hT : T = ⊤ := eq_top_iff.mpr fun y _ => hle (htop y)
  have : FiniteDimensional K (⊤ : IntermediateField K K') := hT ▸ inferInstance
  exact IntermediateField.topEquiv.toLinearEquiv.finiteDimensional

private lemma number_field_ring_hom_eq_lem (L : Type) [Field L] [NumberField L] (i : L →+* ℂ)
    (N : ℕ) [NeZero N] :
    ∃ (L' : Type) (_ : Field L') (_ : NumberField L') (_ : Algebra L L')
      (_ : FiniteDimensional L L') (i' : L' →+* ℂ),
      i'.comp (algebraMap L L') = i ∧ ∃ ζ : L', IsPrimitiveRoot ζ N := by
  let _ : Algebra L ℂ := i.toAlgebra
  have : FiniteDimensional L (CyclotomicField N L) :=
    IsCyclotomicExtension.finiteDimensional {N} L (CyclotomicField N L)
  let φ : CyclotomicField N L →ₐ[L] ℂ := IsAlgClosed.lift
  exact ⟨CyclotomicField N L, inferInstance, inferInstance, inferInstance, inferInstance,
    φ.toRingHom, RingHom.ext fun a => φ.commutes a,
    IsCyclotomicExtension.zeta N L _, IsCyclotomicExtension.zeta_spec N L _⟩

private lemma aux_exists_lem_179 {g : ℕ} (L : Type) [Field L] (i : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (M : ℕ) (hP : (mvpolyMatrixIdealDef_10 L i τ M).IsPrime) :
    ∃ (F : Type) (_ : Field F) (_ : Algebra L F)
      (ρ : MvPolynomial (aux_sym_10374 g M) L →ₐ[L] F), mvpolyMatrixRingHomDef_8 L i τ M F ρ := by
  have := hP
  refine ⟨FractionRing (MvPolynomial (aux_sym_10374 g M) L ⧸ mvpolyMatrixIdealDef_10 L i τ M),
    inferInstance, inferInstance,
    (IsScalarTower.toAlgHom L (MvPolynomial (aux_sym_10374 g M) L ⧸ mvpolyMatrixIdealDef_10 L i τ M)
      (FractionRing (MvPolynomial (aux_sym_10374 g M) L ⧸ mvpolyMatrixIdealDef_10 L i τ M))).comp
      (Ideal.Quotient.mkₐ L (mvpolyMatrixIdealDef_10 L i τ M)), ?_⟩
  show RingHom.ker _ = _
  ext P
  rw [RingHom.mem_ker, AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', Ideal.Quotient.mkₐ_eq_mk,
    IsFractionRing.to_map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]

private lemma sum_ne_zero_of_number_field_mvpoly_lem_2 {g M : ℕ} (hM : 0 < M) (h_step_19303 : numberFieldMvpolyMatrixDef_58 g M hM)
    (h_step_49712 : numberFieldMvpolyMatrixDef_7 g M) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : AuxNs1421 τ)
    {L : Type} [Field L] [NumberField L] {i : L →+* ℂ} {y : aux_sym_10374 g M → L}
    (hy : ringHomComplexDef_4 i (matrixComplexDef_138 M τ) y) {F : Type} [Field F] [Algebra L F]
    {ρ : MvPolynomial (aux_sym_10374 g M) L →ₐ[L] F} (hρ : mvpolyMatrixRingHomDef_8 L i τ M F ρ)
    {L' : Type} [Field L'] [NumberField L'] [Algebra L L'] [FiniteDimensional L L']
    {i' : L' →+* ℂ} (hi : i'.comp (algebraMap L L') = i)
    (hζ : ∃ ζ : L', IsPrimitiveRoot ζ (M ^ 2)) {F' : Type} [Field F'] [Algebra L' F']
    {ρ' : MvPolynomial (aux_sym_10374 g M) L' →ₐ[L'] F'} (h_step_39170 : mvpolyMatrixRingHomDef_8 L' i' τ M F' ρ')
    {n : ℕ} (r : Fin n → intermediateFieldMvpolyAlgHomDef_5 hM ρ) (c : Fin n → ℂ) (hc : c ≠ 0)
    (hz : ∀ᵐ z, ∑ j, c j * mvpolyMatrixRingHomDef_22 i τ (Equiv.refl _) (fun _ => 1) ρ
      ((r j : intermediateFieldMvpolyAlgHomDef_5 hM ρ) : F) z = 0) :
    ∃ e : Fin n → intermediateFieldMvpolyAlgHomDef_5 hM ρ, (∀ j, IsAlgebraic L (e j)) ∧ e ≠ 0 ∧
      ∑ j, e j * r j = 0 := by
  have hy' : ringHomComplexDef_4 i' (matrixComplexDef_138 M τ) (algebraMap L L' ∘ y) := by
    obtain ⟨κ, hκ⟩ := hy
    exact ⟨κ, by rw [hκ, ← hi]; rfl⟩
  have h_step_45035 : mvpolyMatrixIdealDef_3 L' i' τ M := by
    refine le_antisymm ?_ (h_step_49712 τ hτ L' i' _ hy' hζ)
    rw [Ideal.map_le_iff_le_comap]
    intro P hP
    rw [Ideal.mem_comap]
    simp only [mvpolyMatrixIdealDef_10, RingHom.mem_ker, MvPolynomial.coe_eval₂Hom,
      MvPolynomial.eval₂_map, RingHom.comp_id] at hP ⊢
    exact hP
  have hz' : ∀ᵐ z, ∑ j, c j * mvpolyMatrixRingHomDef_22 i' τ (Equiv.refl _) (fun _ => 1) ρ'
      ((ringHomAlgHomDef_37 hi hρ h_step_39170 (r j) : intermediateFieldMvpolyAlgHomDef_5 hM ρ') : F') z = 0 := by
    have aux_sym_3246 := ae_all_iff.mpr fun j => of_alg_hom_lem_189 hτ hi hρ h_step_39170 (r j)
    filter_upwards [hz, aux_sym_3246] with z aux_sym_10234 hz2
    simp only [MeasureIntermediateFieldNs3.mvpolyMatrixRingHomDef_9] at hz2
    simp only [hz2]
    exact aux_sym_10234
  have aux_sym_5181 : RingHom.ker ρ' = mvpolyMatrixIdealDef_7 L' i' τ M (Equiv.refl _) (fun _ => 1) := by
    rw [eq_of_matrix_ring_hom_lem_4]
    exact h_step_39170
  obtain ⟨e', halg, aux_sym_8036, hsum⟩ := h_step_19303 τ hτ L' i' _ hy' h_step_45035 F' ρ' h_step_39170 i' τ (Equiv.refl _)
    (fun _ => 1) hτ (fun _ => norm_one) aux_sym_5181 n (fun j => ringHomAlgHomDef_37 hi hρ h_step_39170 (r j)) c hc hz'
  let _ : Algebra (intermediateFieldMvpolyAlgHomDef_5 hM ρ) (intermediateFieldMvpolyAlgHomDef_5 hM ρ') :=
    (ringHomAlgHomDef_37 hi hρ h_step_39170).toAlgebra
  have hΦ : ∀ a, algebraMap (intermediateFieldMvpolyAlgHomDef_5 hM ρ) (intermediateFieldMvpolyAlgHomDef_5 hM ρ')
      (algebraMap L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) a) =
      algebraMap L' (intermediateFieldMvpolyAlgHomDef_5 hM ρ') (algebraMap L L' a) := fun a =>
    Subtype.ext (alg_hom_lem_62 hi hρ h_step_39170 a)
  have htop : ∀ y : intermediateFieldMvpolyAlgHomDef_5 hM ρ', y ∈ IntermediateField.adjoin
      (intermediateFieldMvpolyAlgHomDef_5 hM ρ) (Set.range (algebraMap L' (intermediateFieldMvpolyAlgHomDef_5 hM ρ'))) := by
    rintro ⟨x, hx⟩
    induction hx using IntermediateField.adjoin_induction with
    | mem x hx =>
      obtain ⟨c, rfl⟩ := hx
      convert IntermediateField.algebraMap_mem _
        (⟨_, IntermediateField.subset_adjoin _ _ ⟨c, rfl⟩⟩ : intermediateFieldMvpolyAlgHomDef_5 hM ρ) using 1
      exact Subtype.ext (of_alg_hom_lem_132 hi hρ h_step_39170 c _).symm
    | algebraMap a => exact IntermediateField.subset_adjoin _ _ ⟨a, rfl⟩
    | add x y hx hy ihx ihy => exact add_mem ihx ihy
    | inv x hx ih => exact inv_mem ih
    | mul x y hx hy ihx ihy => exact mul_mem ihx ihy
  have := of_intermediate_field_alg_hom_lem_4 hΦ htop
  have : CharZero (intermediateFieldMvpolyAlgHomDef_5 hM ρ) :=
    charZero_of_injective_algebraMap (algebraMap L (intermediateFieldMvpolyAlgHomDef_5 hM ρ)).injective
  exact sum_ne_zero_of_alg_hom_lem hΦ r e' halg aux_sym_8036 hsum

theorem aux_lem_11329 : auxDef_6604 := by
  intro h_step_31185 h_step_54029 g
  obtain ⟨M₁, hM₁, h_step_19303⟩ := h_step_31185 g
  obtain ⟨M₂, hM₂, h_step_49712⟩ := h_step_54029 g
  refine ⟨Nat.lcm M₁ M₂, Nat.lcm_pos hM₁ hM₂,
    fun M hM hdvd τ hτ L _ _ i y hy F _ _ ρ hρ n r c hc hz => ?_⟩
  have : NeZero (M ^ 2) := ⟨pow_ne_zero 2 hM.ne'⟩
  obtain ⟨L', _, _, _, _, i', hi, hζ⟩ := number_field_ring_hom_eq_lem L i (M ^ 2)
  obtain ⟨F', _, _, ρ', h_step_39170⟩ := aux_exists_lem_179 L' i' τ M
    (aux_lem_19985 aux_lem_19506 g M L' i' τ hτ)
  exact sum_ne_zero_of_number_field_mvpoly_lem_2 hM (h_step_19303 M hM ((Nat.dvd_lcm_left M₁ M₂).trans hdvd))
    (h_step_49712 M hM ((Nat.dvd_lcm_right M₁ M₂).trans hdvd)) hτ hy hρ hi hζ h_step_39170 r c hc hz

end aux_sym_5167.aux_sym_6953
