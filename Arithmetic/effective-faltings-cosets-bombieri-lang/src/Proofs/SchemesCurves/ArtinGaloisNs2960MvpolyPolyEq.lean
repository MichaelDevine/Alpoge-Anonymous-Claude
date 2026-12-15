module
public import Proofs.ArtinGalois.ArtinGaloisNs2960MvpolyPoly380
public import Mathlib.RingTheory.Etale.Field

@[expose] public section

namespace Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960
open TrivSqZeroExt

theorem mvpoly_poly_eq_lem_1194 {s : ℕ} {K : Type} [Field K] [Algebra (artinGaloisDef_1536 s) K] [FiniteDimensional (artinGaloisDef_1536 s) K]
    (i : Fin s) : ∃ D : Derivation ℤ K K, ∀ j,
      D (algebraMap (artinGaloisDef_1536 s) K (algebraMap (mvpolyPolyDef_380 s) (artinGaloisDef_1536 s) (MvPolynomial.X j))) = if i = j then 1 else 0 := by
  classical
  let ι : mvpolyPolyDef_380 s →+* K := (algebraMap (artinGaloisDef_1536 s) K).comp (algebraMap (mvpolyPolyDef_380 s) (artinGaloisDef_1536 s))
  let h_step_hyp_7516 : mvpolyPolyDef_380 s →ₐ[ℤ] TrivSqZeroExt K K :=
    MvPolynomial.aeval fun j => inl (algebraMap (artinGaloisDef_1536 s) K (algebraMap (mvpolyPolyDef_380 s) (artinGaloisDef_1536 s) (MvPolynomial.X j))) + inr (if i = j then (1 : K) else 0)
  have h0 : ∀ p, (h_step_hyp_7516 p).fst = ι p := by
    have key : (fstHom ℤ K K).toRingHom.comp h_step_hyp_7516.toRingHom = ι := by
      refine MvPolynomial.ringHom_ext (fun r => ?_) (fun j => ?_)
      · exact RingHom.congr_fun (RingHom.ext_int
          (((fstHom ℤ K K).toRingHom.comp h_step_hyp_7516.toRingHom).comp MvPolynomial.C) (ι.comp MvPolynomial.C)) r
      · simp [h_step_hyp_7516, ι]
        split_ifs <;> simp
    intro p
    exact RingHom.congr_fun key p
  have hinj : Function.Injective ι :=
    (algebraMap (artinGaloisDef_1536 s) K).injective.comp (IsFractionRing.injective (mvpolyPolyDef_380 s) (artinGaloisDef_1536 s))
  have hunit : ∀ y : nonZeroDivisors (mvpolyPolyDef_380 s), IsUnit (h_step_hyp_7516 y) := by
    intro y
    rw [isUnit_iff_isUnit_fst, h0, isUnit_iff_ne_zero]
    intro h
    exact nonZeroDivisors.coe_ne_zero y (hinj (by rw [h, map_zero]))
  let σ1 : artinGaloisDef_1536 s →+* TrivSqZeroExt K K :=
    IsLocalization.lift (M := nonZeroDivisors (mvpolyPolyDef_380 s)) (g := h_step_hyp_7516.toRingHom) hunit
  have hσ1 : ∀ p, σ1 (algebraMap (mvpolyPolyDef_380 s) (artinGaloisDef_1536 s) p) = h_step_hyp_7516 p := fun p => IsLocalization.lift_eq _ _
  have hfst : ∀ f : artinGaloisDef_1536 s, (σ1 f).fst = algebraMap (artinGaloisDef_1536 s) K f := by
    have key : (fstHom ℤ K K).toRingHom.comp σ1 = algebraMap (artinGaloisDef_1536 s) K := by
      refine IsLocalization.ringHom_ext (nonZeroDivisors (mvpolyPolyDef_380 s)) (RingHom.ext fun p => ?_)
      show (σ1 (algebraMap _ _ p)).fst = algebraMap (artinGaloisDef_1536 s) K (algebraMap (mvpolyPolyDef_380 s) (artinGaloisDef_1536 s) p)
      rw [hσ1, h0]
      rfl
    intro f
    exact RingHom.congr_fun key f
  haveI : CharZero (artinGaloisDef_1536 s) :=
    charZero_of_injective_algebraMap (IsFractionRing.injective (mvpolyPolyDef_380 s) (artinGaloisDef_1536 s))
  haveI : Algebra.IsAlgebraic (artinGaloisDef_1536 s) K := Algebra.IsAlgebraic.of_finite (artinGaloisDef_1536 s) K
  haveI : Algebra.IsSeparable (artinGaloisDef_1536 s) K := Algebra.IsAlgebraic.isSeparable_of_perfectField
  haveI : Algebra.FormallyEtale (artinGaloisDef_1536 s) K := Algebra.FormallyEtale.of_isSeparable (artinGaloisDef_1536 s) K
  letI : Algebra (artinGaloisDef_1536 s) (TrivSqZeroExt K K) := σ1.toAlgebra
  let π : TrivSqZeroExt K K →ₐ[artinGaloisDef_1536 s] K :=
    { (fstHom ℤ K K).toRingHom with commutes' := fun f => hfst f }
  have hπ : Function.Surjective π := fun y => ⟨inl y, rfl⟩
  have det_exists_lem_30 : IsNilpotent (RingHom.ker π) := by
    refine ⟨2, ?_⟩
    rw [pow_two, Ideal.zero_eq_bot, eq_bot_iff, Ideal.mul_le]
    intro a ha b hb
    rw [RingHom.mem_ker] at ha hb
    change a.fst = 0 at ha
    change b.fst = 0 at hb
    rw [Ideal.mem_bot]
    ext <;> simp [ha, hb]
  let σ : K →ₐ[artinGaloisDef_1536 s] TrivSqZeroExt K K :=
    Algebra.FormallySmooth.liftOfSurjective (AlgHom.id (artinGaloisDef_1536 s) K) π hπ det_exists_lem_30
  have hσ : ∀ y, (σ y).fst = y := fun y => Algebra.FormallySmooth.liftOfSurjective_apply _ π hπ det_exists_lem_30 y
  let f : K →+ K :=
    { toFun := fun y => (σ y).snd
      map_zero' := by simp
      map_add' := fun a b => by simp }
  refine ⟨Derivation.mk' f.toIntLinearMap fun a b => ?_, fun j => ?_⟩
  · simp [f, snd_mul, hσ, smul_eq_mul]
    ring
  · show (σ (algebraMap (artinGaloisDef_1536 s) K (algebraMap (mvpolyPolyDef_380 s) (artinGaloisDef_1536 s) (MvPolynomial.X j)))).snd = _
    have h : σ (algebraMap (artinGaloisDef_1536 s) K (algebraMap (mvpolyPolyDef_380 s) (artinGaloisDef_1536 s) (MvPolynomial.X j))) =
        σ1 (algebraMap (mvpolyPolyDef_380 s) (artinGaloisDef_1536 s) (MvPolynomial.X j)) :=
      σ.commutes (algebraMap (mvpolyPolyDef_380 s) (artinGaloisDef_1536 s) (MvPolynomial.X j))
    rw [h, hσ1]
    simp [h_step_hyp_7516]
    split_ifs <;> simp

theorem schemes_curves_eq_lem_1860 : IsArtinGaloisEqPred860 := by
  intro s K _
  choose D hD using fun i => mvpoly_poly_eq_lem_1194 (s := s) (K := K) i
  exact ⟨⟨D, hD⟩⟩

end Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960
