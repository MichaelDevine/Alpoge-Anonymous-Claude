import Proofs.CoreArithmetic.AbelianHeightsStateNsCoreArithmeticStruct36

noncomputable section

namespace Arithmetic2.SmoothCurve.AbelianHeightsStateNs



namespace MatrixLinearAbbrevNs
open MvPolynomial

section
variable {A : Type} [CommRing A]

def val_exists_of_deriv_coeff_lem (f : MvPolynomial (Fin 2) A) : Algebra.Presentation A (PlaneRing f) (Fin 2) (Fin 1) where
  __ := Algebra.Generators.naive (I := Ideal.span {f})
  relation := ![f]
  span_range_relation_eq_ker := by
    rw [Algebra.Generators.ker_naive]
    simp

theorem ideal_eq_of_mvpoly_poly_lem_22 (f p : MvPolynomial (Fin 2) A) :
    aeval (val_exists_of_deriv_coeff_lem f).val p = Ideal.Quotient.mk (Ideal.span {f}) p := by
  rw [← Ideal.Quotient.mkₐ_eq_mk A, aeval_unique (Ideal.Quotient.mkₐ A (Ideal.span {f}))]
  rfl

theorem deriv_eq_of_mvpoly_poly_lem_194 (f p : MvPolynomial (Fin 2) A) :
    jacobianWith (val_exists_of_deriv_coeff_lem f).relation p = pderiv 0 p * pderiv 1 f - pderiv 1 p * pderiv 0 f := by
  simp [jacobianWith, Matrix.det_fin_two, val_exists_of_deriv_coeff_lem]

end

section
variable {A : Type} [CommRing A]

abbrev mvpolyPolyIdealDef_194 (a : A) : MvPolynomial (Fin 2) A :=
  MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.C a

def mvpolyPolyDef_20 (a : A) : PlaneRing (mvpolyPolyIdealDef_194 a) →ₐ[A] A ⧸ Ideal.span {a} :=
  Ideal.Quotient.liftₐ _ (aeval fun _ => 0) fun x hx => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hx
    simp

theorem ideal_eq_of_mvpoly_poly_lem_72 (a : A) (p : MvPolynomial (Fin 2) A) :
    mvpolyPolyDef_20 a (Ideal.Quotient.mk _ p) = aeval (fun _ => 0) p := rfl

theorem coreArithmeticDef_22 (matrix_eq_zero_lem_168 : WittSubspaceStruct26) (a : A) :
    ∃ δ : Derivation A (PlaneRing (mvpolyPolyIdealDef_194 a)) (PlaneRing (mvpolyPolyIdealDef_194 a)), IsDualising δ ∧ IsNodal δ ∧
      (Ideal.span (Set.range δ) = ⊤ ↔ IsUnit a) := by
  obtain ⟨δ, hδ⟩ := matrix_eq_zero_lem_168 A (PlaneRing (mvpolyPolyIdealDef_194 a)) 1 (val_exists_of_deriv_coeff_lem (mvpolyPolyIdealDef_194 a))
  have key : ∀ p, δ (Ideal.Quotient.mk _ p) = Ideal.Quotient.mk _
      (pderiv 0 p * MvPolynomial.X 0 - pderiv 1 p * MvPolynomial.X 1) := by
    intro p
    have := hδ p
    rw [ideal_eq_of_mvpoly_poly_lem_22, ideal_eq_of_mvpoly_poly_lem_22, deriv_eq_of_mvpoly_poly_lem_194] at this
    rw [this]
    simp
  have hx : ∀ i, Ideal.Quotient.mk _ (MvPolynomial.X i) ∈ Ideal.span (Set.range δ) := by
    have h0 := Ideal.subset_span (s := Set.range δ) ⟨Ideal.Quotient.mk _ (MvPolynomial.X 0), rfl⟩
    have h1 := Ideal.subset_span (s := Set.range δ) ⟨Ideal.Quotient.mk _ (MvPolynomial.X 1), rfl⟩
    rw [key] at h0 h1
    have h_eq_hyp_8490 := (Ideal.span (Set.range δ)).neg_mem h1
    intro i
    fin_cases i
    · simpa using h0
    · simpa using h_eq_hyp_8490
  refine ⟨δ, ⟨1, val_exists_of_deriv_coeff_lem (mvpolyPolyIdealDef_194 a), hδ⟩, ?_, ?_⟩
  · have hcomp : (Ideal.Quotient.mkₐ A (Ideal.span (Set.range δ))).comp
        (Ideal.Quotient.mkₐ A (Ideal.span {mvpolyPolyIdealDef_194 a})) =
        (Algebra.ofId A _).comp (aeval fun _ => (0 : A)) := by
      ext i
      simpa [Ideal.Quotient.eq_zero_iff_mem] using hx i
    refine Algebra.FormallyUnramified.of_surjective (Algebra.ofId A _) ?_
    intro z
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact ⟨aeval (fun _ => (0 : A)) p, (AlgHom.congr_fun hcomp p).symm⟩
  · constructor
    · intro h
      have hle : Ideal.span (Set.range δ) ≤ RingHom.ker (mvpolyPolyDef_20 a).toRingHom := by
        rw [Ideal.span_le]
        rintro _ ⟨b, rfl⟩
        obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective b
        rw [SetLike.mem_coe, RingHom.mem_ker, key]
        change mvpolyPolyDef_20 a _ = 0
        rw [ideal_eq_of_mvpoly_poly_lem_72]
        simp
      have h1 := hle (h ▸ Submodule.mem_top : (1 : PlaneRing (mvpolyPolyIdealDef_194 a)) ∈ Ideal.span (Set.range δ))
      rw [RingHom.mem_ker, map_one] at h1
      rw [← Ideal.span_singleton_eq_top, ← Ideal.Quotient.zero_eq_one_iff, h1]
    · intro hu
      apply Ideal.eq_top_of_isUnit_mem _ (hx 0)
      have hm : Ideal.Quotient.mk (Ideal.span {mvpolyPolyIdealDef_194 a}) (MvPolynomial.X 0) *
          Ideal.Quotient.mk _ (MvPolynomial.X 1) = Ideal.Quotient.mk _ (MvPolynomial.C a) := by
        rw [← map_mul, Ideal.Quotient.eq]
        exact Ideal.subset_span rfl
      have hu' := hu.map ((Ideal.Quotient.mk (Ideal.span {mvpolyPolyIdealDef_194 a})).comp MvPolynomial.C)
      rw [RingHom.comp_apply, ← hm] at hu'
      exact isUnit_of_mul_isUnit_left hu'
end

section

abbrev mvpolyPolyDef_1374 : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 3

def det_sum_exists_lem (c : ℚ) : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] DualNumber ℚ := aeval ![0, c • DualNumber.eps]

theorem mvpoly_poly_eq_zero_lem_298 (c : ℚ) : (c • DualNumber.eps : DualNumber ℚ) ^ 2 = 0 := by
  rw [sq, smul_mul_smul_comm, DualNumber.eps_mul_eps, smul_zero]

theorem mvpoly_poly_eq_zero_lem_206 (c : ℚ) : det_sum_exists_lem c (MvPolynomial.X 1) = c • DualNumber.eps := by
  simp [det_sum_exists_lem]

theorem deriv_eq_zero_lem_100 (c : ℚ) : det_sum_exists_lem c mvpolyPolyDef_1374 = 0 := by
  simp [det_sum_exists_lem, mvpolyPolyDef_1374, pow_succ]

theorem deriv_eq_zero_lem_104 (c : ℚ) : det_sum_exists_lem c (pderiv 0 mvpolyPolyDef_1374) = 0 := by
  simp [det_sum_exists_lem, mvpolyPolyDef_1374]

theorem deriv_eq_zero_lem_56 (c : ℚ) : det_sum_exists_lem c (pderiv 1 mvpolyPolyDef_1374) = 0 := by
  simp [det_sum_exists_lem, mvpolyPolyDef_1374, mvpoly_poly_eq_zero_lem_298]

def idealDef_168 (c : ℚ) : PlaneRing mvpolyPolyDef_1374 →ₐ[ℚ] DualNumber ℚ :=
  Ideal.Quotient.liftₐ _ (det_sum_exists_lem c) fun x hx => by
    obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton'.mp hx
    rw [map_mul, deriv_eq_zero_lem_100, mul_zero]

theorem ideal_eq_of_mvpoly_poly_lem_34 (c : ℚ) (p : MvPolynomial (Fin 2) ℚ) :
    idealDef_168 c (Ideal.Quotient.mk _ p) = det_sum_exists_lem c p := rfl

theorem matrix_linear_le_of_mvpoly_poly_lem_2 (matrix_eq_zero_lem_168 : WittSubspaceStruct26) :
    ∃ δ : Derivation ℚ (PlaneRing mvpolyPolyDef_1374) (PlaneRing mvpolyPolyDef_1374), IsDualising δ ∧ ¬ IsNodal δ := by
  obtain ⟨δ, hδ⟩ := matrix_eq_zero_lem_168 ℚ (PlaneRing mvpolyPolyDef_1374) 1 (val_exists_of_deriv_coeff_lem mvpolyPolyDef_1374)
  have key : ∀ p, δ (Ideal.Quotient.mk _ p) = Ideal.Quotient.mk _
      (pderiv 0 p * pderiv 1 mvpolyPolyDef_1374 - pderiv 1 p * pderiv 0 mvpolyPolyDef_1374) := by
    intro p
    have := hδ p
    rw [ideal_eq_of_mvpoly_poly_lem_22, ideal_eq_of_mvpoly_poly_lem_22, deriv_eq_of_mvpoly_poly_lem_194] at this
    exact this
  refine ⟨δ, ⟨1, val_exists_of_deriv_coeff_lem mvpolyPolyDef_1374, hδ⟩, fun hN => ?_⟩
  have hle : ∀ c, Ideal.span (Set.range δ) ≤ RingHom.ker (idealDef_168 c).toRingHom := by
    intro c
    rw [Ideal.span_le]
    rintro _ ⟨b, rfl⟩
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [SetLike.mem_coe, RingHom.mem_ker, key]
    change idealDef_168 c _ = 0
    rw [ideal_eq_of_mvpoly_poly_lem_34, map_sub, map_mul, map_mul, deriv_eq_zero_lem_104, deriv_eq_zero_lem_56, mul_zero, mul_zero, sub_zero]
  let g : ℚ → (PlaneRing mvpolyPolyDef_1374 ⧸ Ideal.span (Set.range δ)) →ₐ[ℚ] DualNumber ℚ := fun c =>
    Ideal.Quotient.liftₐ _ (idealDef_168 c) fun x hx => hle c hx
  let I : Ideal (DualNumber ℚ) := Ideal.span {DualNumber.eps}
  have hI : IsNilpotent I := ⟨2, by
    rw [Ideal.span_singleton_pow, sq, DualNumber.eps_mul_eps, Ideal.zero_eq_bot,
      Ideal.span_singleton_eq_bot]⟩
  have hmem : ∀ c : ℚ, c • DualNumber.eps ∈ I := fun c => by
    rw [Algebra.smul_def]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
  have hcomp : (Ideal.Quotient.mkₐ ℚ I).comp (det_sum_exists_lem 1) = (Ideal.Quotient.mkₐ ℚ I).comp (det_sum_exists_lem 2) := by
    ext i
    fin_cases i
    · simp [det_sum_exists_lem]
    · change Ideal.Quotient.mk I (det_sum_exists_lem 1 (MvPolynomial.X 1)) =
        Ideal.Quotient.mk I (det_sum_exists_lem 2 (MvPolynomial.X 1))
      rw [mvpoly_poly_eq_zero_lem_206, mvpoly_poly_eq_zero_lem_206, Ideal.Quotient.eq_zero_iff_mem.mpr (hmem 1),
        Ideal.Quotient.eq_zero_iff_mem.mpr (hmem 2)]
  have : Algebra.FormallyUnramified ℚ (PlaneRing mvpolyPolyDef_1374 ⧸ Ideal.span (Set.range δ)) := hN
  have heq : g 1 = g 2 := by
    refine Algebra.FormallyUnramified.ext (I := I) hI fun z => ?_
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact AlgHom.congr_fun hcomp p
  have h12 := congrArg TrivSqZeroExt.snd
    (AlgHom.congr_fun heq (Ideal.Quotient.mk _ (Ideal.Quotient.mk _ (MvPolynomial.X 1))))
  change TrivSqZeroExt.snd (det_sum_exists_lem 1 (MvPolynomial.X 1)) =
    TrivSqZeroExt.snd (det_sum_exists_lem 2 (MvPolynomial.X 1))
    at h12
  rw [mvpoly_poly_eq_zero_lem_206, mvpoly_poly_eq_zero_lem_206] at h12
  norm_num at h12

end
end MatrixLinearAbbrevNs

theorem MatrixLinearAbbrevNs : IsCoreArithmeticEqPred2370 := by
  intro _ matrix_eq_zero_lem_168
  refine ⟨fun A _ a f hf => ?_, fun f hf => ?_⟩
  · subst hf
    exact MatrixLinearAbbrevNs.coreArithmeticDef_22 matrix_eq_zero_lem_168 a
  · subst hf
    exact MatrixLinearAbbrevNs.matrix_linear_le_of_mvpoly_poly_lem_2 matrix_eq_zero_lem_168

end Arithmetic2.SmoothCurve.AbelianHeightsStateNs
