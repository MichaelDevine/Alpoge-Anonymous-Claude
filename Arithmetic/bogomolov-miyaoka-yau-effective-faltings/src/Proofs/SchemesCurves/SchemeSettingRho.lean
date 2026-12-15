import Proofs.SchemesCurves.SchemeSettingArtinGaloisNs206

noncomputable section
namespace Arithmetic2.Parshin.SchemeSetting
open CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential SmoothCurve TopologicalSpace
open scoped TensorProduct

namespace SchemesCurvesNs962
open MvPolynomial

variable {A : Type} (A' : Type) [CommRing A] [CommRing A'] [Algebra A A'] {n : ℕ}

def rho : MvPolynomial (Fin n) A →+* MvPolynomial (Fin (n + 1)) A' :=
  (rename Fin.succ).toRingHom.comp (MvPolynomial.map (algebraMap A A'))

theorem mvpoly_poly_deriv_eq_zero_lem_38 (j : Fin n) (q : MvPolynomial (Fin n) A) : pderiv j.succ (rho A' q) = rho A' (pderiv j q) := by
  change pderiv j.succ (rename Fin.succ _) = rename Fin.succ _
  rw [pderiv_rename (Fin.succ_injective n), pderiv_map]

theorem matrix_linear_iff_lem_1244 (q : MvPolynomial (Fin n) A) : pderiv 0 (rho A' q) = 0 := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [rho]
  | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
  | mul_X p j hp =>
    rw [map_mul, Derivation.leibniz, hp]
    simp [rho, pderiv_X]

theorem matrix_linear_eq_lem_128 (r : Fin n → MvPolynomial (Fin (n + 1)) A) (g p : MvPolynomial (Fin (n + 1)) A) :
    jacobianWith (Fin.cons (α := fun _ => _) (MvPolynomial.X 0 * rho A' g - 1) fun i => rho A' (r i)) (rho A' p) =
      -rho A' g * rho A' (jacobianWith r p) := by
  unfold jacobianWith
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ, Fin.sum_univ_succ, RingHom.map_det]
  have h1 : pderiv 0 (MvPolynomial.X 0 * rho A' g - 1) = rho A' g := by
    simp [matrix_linear_iff_lem_1244]
  simp only [Matrix.of_apply, Fin.cons_zero, Fin.cons_succ, matrix_linear_iff_lem_1244, h1, mul_zero, zero_mul,
    Finset.sum_const_zero, add_zero, zero_add]
  congr 1
  · simp
  · congr 1
    ext1 i j
    refine Fin.cases ?_ (fun k => ?_) i <;> simp [mvpoly_poly_deriv_eq_zero_lem_38]

theorem schemes_curves_eq_lem_1974 (hW : MvpolyPolyStruct12) {B B' : Type} [CommRing B] [CommRing B'] [Algebra A B] [Algebra A' B']
    [Algebra B B'] (a : A) (b : B) [IsLocalization.Away a A'] [IsLocalization.Away b B']
    (hc : ∀ x, algebraMap A' B' (algebraMap A A' x) = algebraMap B B' (algebraMap A B x))
    (δ : Derivation A B B) (hδ : IsDualising δ) : ∃ δ' : Derivation A' B' B', IsDualising δ' ∧
      ∀ x, δ' (algebraMap B B' x) = -algebraMap B B' b * algebraMap B B' (δ x) := by
  obtain ⟨n, P, hP⟩ := hδ
  let v : Fin (n + 2) → B' := Fin.cons (IsLocalization.Away.invSelf b) fun i => algebraMap B B' (P.val i)
  have core_arithmetic_eq_lem_15176 : ∀ q : MvPolynomial (Fin (n + 1)) A, aeval v (rho A' q) = algebraMap B B' (aeval P.val q) := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C a => simp [rho, hc]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p j hp =>
      simp only [map_mul, hp]
      simp [rho, v]
  have abs_sum_le_lem_246 : aeval v (MvPolynomial.X 0 : MvPolynomial _ A') = IsLocalization.Away.invSelf b := by simp [v]
  have hs : Function.Surjective (aeval (R := A') v) := by
    intro z
    obtain ⟨k, x, hx⟩ := IsLocalization.Away.surj b z
    refine ⟨rho A' (P.σ x) * MvPolynomial.X 0 ^ k, ?_⟩
    rw [map_mul, map_pow, core_arithmetic_eq_lem_15176, abs_sum_le_lem_246, P.aeval_val_σ, ← hx, mul_assoc, ← mul_pow, IsLocalization.Away.mul_invSelf,
      one_pow, mul_one]
  let r : Fin (n + 1) → MvPolynomial (Fin (n + 2)) A' :=
    Fin.cons (α := fun _ => _) (MvPolynomial.X 0 * rho A' (P.σ b) - 1) fun i => rho A' (P.relation i)
  have hk : Ideal.span (Set.range r) = RingHom.ker (aeval (R := A') v) := by
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      refine Fin.cases ?_ (fun k => ?_) i
      · change aeval v (MvPolynomial.X 0 * rho A' (P.σ b) - 1) = 0
        rw [map_sub, map_mul, core_arithmetic_eq_lem_15176, abs_sum_le_lem_246, P.aeval_val_σ, mul_comm, IsLocalization.Away.mul_invSelf, map_one, sub_self]
      · change aeval v (rho A' (P.relation k)) = 0
        rw [core_arithmetic_eq_lem_15176, P.aeval_val_relation, map_zero]
    · let π := Ideal.Quotient.mk (Ideal.span (Set.range r))
      have hsur : Function.Surjective (aeval (R := A) P.val).toRingHom := fun x => ⟨P.σ x, P.aeval_val_σ x⟩
      have hle : RingHom.ker (aeval (R := A) P.val).toRingHom ≤ RingHom.ker (π.comp (rho A')) := by
        change RingHom.ker (aeval (R := A) P.val) ≤ _
        rw [← P.ker_eq_ker_aeval_val, ← P.span_range_relation_eq_ker, Ideal.span_le]
        rintro _ ⟨i, rfl⟩
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i.succ, rfl⟩)
      let φ := RingHom.liftOfSurjective _ hsur ⟨_, hle⟩
      have hφ : ∀ q, φ (aeval P.val q) = π (rho A' q) := RingHom.liftOfSurjective_comp_apply _ hsur ⟨_, hle⟩
      have h1 : φ b * π (MvPolynomial.X 0) = 1 := by
        rw [← P.aeval_val_σ b, hφ, ← map_mul, mul_comm, ← map_one π]
        exact Ideal.Quotient.eq.mpr (Ideal.subset_span ⟨0, rfl⟩)
      let ψ : B' →+* _ := IsLocalization.Away.lift b (IsUnit.of_mul_eq_one _ h1)
      have hψ : ∀ x, ψ (algebraMap B B' x) = φ x := IsLocalization.Away.lift_eq b _
      have key : ψ.comp (aeval (R := A') v).toRingHom = π := by
        refine MvPolynomial.ringHom_ext' (IsLocalization.ringHom_ext (Submonoid.powers a) (RingHom.ext fun x => ?_))
          fun i => ?_
        · have := hφ (MvPolynomial.C x)
          rw [← hψ, ← core_arithmetic_eq_lem_15176] at this
          simpa [rho] using this
        · refine Fin.cases ?_ (fun k => ?_) i
          · change ψ (aeval v (MvPolynomial.X 0)) = _
            have h2 := congrArg ψ (IsLocalization.Away.mul_invSelf (S := B') b)
            rw [map_mul, hψ, map_one] at h2
            rw [abs_sum_le_lem_246]
            exact (IsUnit.of_mul_eq_one _ h1).mul_left_cancel (h2.trans h1.symm)
          · have := hφ (MvPolynomial.X k)
            rw [← hψ, ← core_arithmetic_eq_lem_15176] at this
            simpa [rho] using this
      intro q hq
      have hq' : aeval v q = 0 := hq
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      change π q = 0
      rw [← key]
      change ψ (aeval v q) = 0
      rw [hq', map_zero]
  let P' : Algebra.Presentation A' B' (Fin (n + 2)) (Fin (n + 1)) :=
    { toGenerators := Algebra.Generators.ofSurjective v hs
      relation := r
      span_range_relation_eq_ker := by
        rw [Algebra.Generators.ker_eq_ker_aeval_val]
        exact hk }
  obtain ⟨δ', prop_fld_1140⟩ := (hW A' B').1 (n + 1) P'
  refine ⟨δ', ⟨n + 1, P', prop_fld_1140⟩, fun x => ?_⟩
  have h3 : δ' (aeval v (rho A' (P.σ x))) = aeval v (jacobianWith r (rho A' (P.σ x))) := prop_fld_1140 _
  rw [matrix_linear_eq_lem_128, map_mul, map_neg, core_arithmetic_eq_lem_15176, core_arithmetic_eq_lem_15176, core_arithmetic_eq_lem_15176, ← hP, P.aeval_val_σ, P.aeval_val_σ] at h3
  exact h3

end SchemesCurvesNs962

end Arithmetic2.Parshin.SchemeSetting
