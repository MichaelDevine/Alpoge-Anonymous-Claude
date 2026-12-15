module
public import Proofs.PolynomialRings.LogCotangentPolynomialRingsEqPart11
public import Proofs.CoreArithmetic.LogCotangentInjInjStruct

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.ArtinGaloisNs2394
open MvPolynomial Arithmetic2.V.EffectiveForm

variable {E Ω ι : Type} [Field E] [Field Ω] [Algebra E Ω]

theorem mvpoly_poly_exists_of_ideal_prime_lem_4 (W : ι → Ω) (x : ι → E) (hWx : PolynomialRingsNs808 E W x) :
    ∃ (A : Subalgebra E Ω) (φ : A →ₐ[E] E) (hW : ∀ i, W i ∈ A), (∀ i, φ ⟨W i, hW i⟩ = x i) ∧
      (∀ a : A, φ a ≠ 0 → IsUnit a) ∧
      ∀ a : A, ∃ t s : MvPolynomial ι E, aeval x s ≠ 0 ∧ (a : Ω) * aeval W s = aeval W t ∧
        φ a * aeval x s = aeval x t := by
  classical
  let IsMvpolyPolySumEqZeroPred : MvPolynomial ι E →ₐ[E] E := aeval x
  let wittWittMvpolyDef : MvPolynomial ι E →ₐ[E] Ω := aeval W
  let P : Ideal (MvPolynomial ι E) := RingHom.ker IsMvpolyPolySumEqZeroPred.toRingHom
  have : P.IsPrime := RingHom.ker_isPrime _
  have hxu : ∀ s : P.primeCompl, IsUnit (IsMvpolyPolySumEqZeroPred s) := fun s => Ne.isUnit fun h => s.2 (RingHom.mem_ker.2 h)
  have h_le_hyp_8298 : ∀ s : P.primeCompl, IsUnit (wittWittMvpolyDef s) := fun s => Ne.isUnit fun h => s.2 (RingHom.mem_ker.2 (hWx _ h))
  let Lp := Localization.AtPrime P
  let ideal_mem_lem_64 : Lp →ₐ[E] Ω := IsLocalization.liftAlgHom h_le_hyp_8298
  let lx : Lp →ₐ[E] E := IsLocalization.liftAlgHom hxu
  have h_le_hyp_15380 : ∀ (t : MvPolynomial ι E) (s : P.primeCompl) (v : Ω),
      ideal_mem_lem_64 (IsLocalization.mk' Lp t s) = v ↔ wittWittMvpolyDef t = wittWittMvpolyDef s * v := fun t s v => IsLocalization.lift_mk'_spec _ _ _ _
  have h_step_hyp_15620 : ∀ (t : MvPolynomial ι E) (s : P.primeCompl) (v : E),
      lx (IsLocalization.mk' Lp t s) = v ↔ IsMvpolyPolySumEqZeroPred t = IsMvpolyPolySumEqZeroPred s * v := fun t s v => IsLocalization.lift_mk'_spec _ _ _ _
  let A : Subalgebra E Ω := ideal_mem_lem_64.range
  let rr : Lp →+* A := (ideal_mem_lem_64.rangeRestrict : Lp →+* A)
  have h_eq_hyp_2206 : Function.Surjective rr := ideal_mem_lem_64.rangeRestrict_surjective
  let h_step_hyp_50702 : Lp →+* E := lx
  have det_exists_lem_30 : RingHom.ker rr ≤ RingHom.ker h_step_hyp_50702 := by
    intro z hz
    rw [RingHom.mem_ker] at hz ⊢
    obtain ⟨⟨t, s⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl z
    have h0 : ideal_mem_lem_64 (IsLocalization.mk' Lp t s) = 0 := congrArg Subtype.val hz
    rw [h_le_hyp_15380, mul_zero] at h0
    exact (h_step_hyp_15620 t s 0).2 (by rw [mul_zero]; exact hWx _ h0)
  let h_step_hyp_50160 : A →+* E := rr.liftOfSurjective h_eq_hyp_2206 ⟨h_step_hyp_50702, det_exists_lem_30⟩
  have h_mem_hyp_384 : ∀ z, h_step_hyp_50160 (rr z) = lx z := fun z => rr.liftOfSurjective_comp_apply h_eq_hyp_2206 ⟨h_step_hyp_50702, det_exists_lem_30⟩ z
  have h_eq_hyp_2418 : ∀ p, (rr (algebraMap _ Lp p) : Ω) = wittWittMvpolyDef p := fun p => IsLocalization.lift_eq _ _
  have h_step_hyp_31504 : ∀ p, h_step_hyp_50160 (rr (algebraMap _ Lp p)) = IsMvpolyPolySumEqZeroPred p := fun p => (h_mem_hyp_384 _).trans (IsLocalization.lift_eq _ _)
  have hcomm : ∀ e : E, h_step_hyp_50160 (algebraMap E A e) = e := fun e => by
    have h : algebraMap E A e = rr (algebraMap _ Lp (C e)) := Subtype.ext (by rw [h_eq_hyp_2418]; simp [wittWittMvpolyDef])
    rw [h, h_step_hyp_31504]
    simp [IsMvpolyPolySumEqZeroPred]
  obtain ⟨φ, hφ⟩ : ∃ φ : A →ₐ[E] E, ∀ z, φ z = h_step_hyp_50160 z := ⟨{ toRingHom := h_step_hyp_50160, commutes' := hcomm }, fun _ => rfl⟩
  have hW : ∀ i, W i ∈ A := fun i => by rw [← show (rr (algebraMap _ Lp (X i)) : Ω) = W i by rw [h_eq_hyp_2418]; simp [wittWittMvpolyDef]]; exact (rr _).2
  refine ⟨A, φ, hW, fun i => ?_, fun a ha => ?_, fun a => ?_⟩
  · have e : (⟨W i, hW i⟩ : A) = rr (algebraMap _ Lp (X i)) := Subtype.ext (by rw [h_eq_hyp_2418]; simp [wittWittMvpolyDef])
    rw [hφ, e, h_step_hyp_31504]
    simp [IsMvpolyPolySumEqZeroPred]
  · obtain ⟨y, rfl⟩ := h_eq_hyp_2206 a
    obtain ⟨⟨t, s⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl y
    rw [hφ, h_mem_hyp_384] at ha
    have ht : t ∈ P.primeCompl := fun ht =>
      ha ((h_step_hyp_15620 t s 0).2 (by rw [mul_zero]; exact RingHom.mem_ker.1 ht))
    exact ((IsLocalization.AtPrime.isUnit_mk'_iff Lp P t s).2 ht).map rr
  · obtain ⟨y, rfl⟩ := h_eq_hyp_2206 a
    obtain ⟨⟨t, s⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl y
    refine ⟨t, s, s.2 ∘ fun h => RingHom.mem_ker.2 h, ?_, ?_⟩
    · have h := (h_le_hyp_15380 t s (ideal_mem_lem_64 (IsLocalization.mk' Lp t s))).1 rfl
      rw [mul_comm] at h
      exact h.symm
    · rw [hφ, h_mem_hyp_384]
      have h := (h_step_hyp_15620 t s (lx (IsLocalization.mk' Lp t s))).1 rfl
      rw [mul_comm] at h
      exact h.symm

theorem polynomial_rings_ne_zero_of_mvpoly_poly_lem_124 [CharZero E] {e : ℕ} {T : Finset ι} {W : ι → Ω} {x : ι → E} (h : General e W T x)
    (hind : AlgebraicIndependent E fun t : T => W t) {A : Subalgebra E Ω} (φ : A →ₐ[E] E)
    (hloc : ∀ a : A, ∃ t s : MvPolynomial ι E, aeval x s ≠ 0 ∧ (a : Ω) * aeval W s = aeval W t ∧
      φ a * aeval x s = aeval x t) (a : A) (hsize : AlgOfSize e (fun t : T => W t) (a : Ω)) (h0 : (a : Ω) ≠ 0) :
    φ a ≠ 0 := by
  obtain ⟨t, s, hs, hW, hx⟩ := hloc a
  have ht := h.polynomial_rings_ne_zero_of_mvpoly_poly_lem_90 hind t s hs hW hsize h0
  intro hφ
  rw [hφ, zero_mul] at hx
  exact ht hx.symm

theorem convex_measure_nonempty_lem [IsAlgClosed E] {ν : Type} (A : Subalgebra E Ω) (φ : A →ₐ[E] E)
    (hunit : ∀ a : A, φ a ≠ 0 → IsUnit a) (η : ν → Ω) (R : ν → Polynomial A)
    (hR : ∀ l, (R l).eval₂ (algebraMap A Ω) (η l) = 0) (hlead : ∀ l, φ (R l).leadingCoeff ≠ 0) :
    ∃ (A' : Subalgebra E Ω) (hA : A ≤ A') (φ' : A' →ₐ[E] E) (_ : ∀ l, η l ∈ A'),
      ∀ a : A, φ' ⟨a, hA a.2⟩ = φ a := by
  classical
  have hint : ∀ l, IsIntegral A (η l) := by
    intro l
    obtain ⟨u, hu⟩ := hunit _ (hlead l)
    refine ⟨Polynomial.C (↑u⁻¹ : A) * R l,
      Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one (by rw [← hu, Units.inv_mul]), ?_⟩
    rw [Polynomial.eval₂_mul, hR l, mul_zero]
  let S' : Subalgebra A Ω := Algebra.adjoin A (Set.range η)
  have hS' : ∀ y : S', IsIntegral A (y : Ω) := fun y =>
    (mem_integralClosure_iff A Ω).1 (Algebra.adjoin_le (Set.range_subset_iff.2 fun l =>
      (mem_integralClosure_iff A Ω).2 (hint l)) y.2)
  obtain ⟨ψ, hψ, -⟩ := Corollaries.LogCotangent.CoreArithmeticNs622.extend_2 (R := A) (S := S') (F := Ω) (L := E)
    (fun _ _ h => Subtype.ext h) S'.val 1 one_ne_zero (fun y => ⟨0, by simpa using hS' y⟩) φ.toRingHom
    (by simp)
  let A' : Subalgebra E Ω := S'.restrictScalars E
  have hA : A ≤ A' := fun a ha => (Subalgebra.mem_restrictScalars E).2 (S'.algebraMap_mem ⟨a, ha⟩)
  let f : A' →+* S' := RingHom.codRestrict (A'.val : A' →+* Ω) S' fun z => (Subalgebra.mem_restrictScalars E).1 z.2
  have matrix_eq_lem_2288 : ∀ a : A, f ⟨a, hA a.2⟩ = algebraMap A S' a := fun a => Subtype.ext rfl
  have h_step_hyp_18654 : ∀ a : A, ψ (algebraMap A S' a) = φ a := fun a => RingHom.congr_fun hψ a
  let φ' : A' →ₐ[E] E :=
    { toRingHom := ψ.comp f
      commutes' := fun e => by
        have h : f (algebraMap E A' e) = algebraMap A S' (algebraMap E A e) := Subtype.ext rfl
        change ψ (f _) = e
        rw [h, h_step_hyp_18654, φ.commutes]
        rfl }
  refine ⟨A', hA, φ', fun l => (Subalgebra.mem_restrictScalars E).2 (Algebra.subset_adjoin ⟨l, rfl⟩), fun a => ?_⟩
  change ψ (f _) = φ a
  rw [matrix_eq_lem_2288, h_step_hyp_18654]

end Corollaries.LogCotangent.ArtinGaloisNs2394
