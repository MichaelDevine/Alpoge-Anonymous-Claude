module
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly3
public import Mathlib.RingTheory.Etale.Field

@[expose] public section

namespace aux_sym_5167.aux_sym_10678.AuxNs6472
open TrivSqZeroExt

theorem derivation_mvpoly_eq_lem_3 {s : ℕ} {K : Type} [Field K] [Algebra (localizationDef_13 s) K] [FiniteDimensional (localizationDef_13 s) K]
    (i : Fin s) : ∃ D : Derivation ℤ K K, ∀ j,
      D (algebraMap (localizationDef_13 s) K (algebraMap (mvpolyDef_89 s) (localizationDef_13 s) (MvPolynomial.X j))) = if i = j then 1 else 0 := by
  classical
  let ι : mvpolyDef_89 s →+* K := (algebraMap (localizationDef_13 s) K).comp (algebraMap (mvpolyDef_89 s) (localizationDef_13 s))
  let h_step_6593 : mvpolyDef_89 s →ₐ[ℤ] TrivSqZeroExt K K :=
    MvPolynomial.aeval fun j => inl (algebraMap (localizationDef_13 s) K (algebraMap (mvpolyDef_89 s) (localizationDef_13 s) (MvPolynomial.X j))) + inr (if i = j then (1 : K) else 0)
  have h0 : ∀ p, (h_step_6593 p).fst = ι p := by
    have key : (fstHom ℤ K K).toRingHom.comp h_step_6593.toRingHom = ι := by
      refine MvPolynomial.ringHom_ext (fun r => ?_) (fun j => ?_)
      · exact RingHom.congr_fun (RingHom.ext_int
          (((fstHom ℤ K K).toRingHom.comp h_step_6593.toRingHom).comp MvPolynomial.C) (ι.comp MvPolynomial.C)) r
      · simp [h_step_6593, ι]
        split_ifs <;> simp
    intro p
    exact RingHom.congr_fun key p
  have hinj : Function.Injective ι :=
    (algebraMap (localizationDef_13 s) K).injective.comp (IsFractionRing.injective (mvpolyDef_89 s) (localizationDef_13 s))
  have hunit : ∀ y : nonZeroDivisors (mvpolyDef_89 s), IsUnit (h_step_6593 y) := by
    intro y
    rw [isUnit_iff_isUnit_fst, h0, isUnit_iff_ne_zero]
    intro h
    exact nonZeroDivisors.coe_ne_zero y (hinj (by rw [h, map_zero]))
  let σ1 : localizationDef_13 s →+* TrivSqZeroExt K K :=
    IsLocalization.lift (M := nonZeroDivisors (mvpolyDef_89 s)) (g := h_step_6593.toRingHom) hunit
  have hσ1 : ∀ p, σ1 (algebraMap (mvpolyDef_89 s) (localizationDef_13 s) p) = h_step_6593 p := fun p => IsLocalization.lift_eq _ _
  have hfst : ∀ f : localizationDef_13 s, (σ1 f).fst = algebraMap (localizationDef_13 s) K f := by
    have key : (fstHom ℤ K K).toRingHom.comp σ1 = algebraMap (localizationDef_13 s) K := by
      refine IsLocalization.ringHom_ext (nonZeroDivisors (mvpolyDef_89 s)) (RingHom.ext fun p => ?_)
      show (σ1 (algebraMap _ _ p)).fst = algebraMap (localizationDef_13 s) K (algebraMap (mvpolyDef_89 s) (localizationDef_13 s) p)
      rw [hσ1, h0]
      rfl
    intro f
    exact RingHom.congr_fun key f
  haveI : CharZero (localizationDef_13 s) :=
    charZero_of_injective_algebraMap (IsFractionRing.injective (mvpolyDef_89 s) (localizationDef_13 s))
  haveI : Algebra.IsAlgebraic (localizationDef_13 s) K := Algebra.IsAlgebraic.of_finite (localizationDef_13 s) K
  haveI : Algebra.IsSeparable (localizationDef_13 s) K := Algebra.IsAlgebraic.isSeparable_of_perfectField
  haveI : Algebra.FormallyEtale (localizationDef_13 s) K := Algebra.FormallyEtale.of_isSeparable (localizationDef_13 s) K
  letI : Algebra (localizationDef_13 s) (TrivSqZeroExt K K) := σ1.toAlgebra
  let π : TrivSqZeroExt K K →ₐ[localizationDef_13 s] K :=
    { (fstHom ℤ K K).toRingHom with commutes' := fun f => hfst f }
  have hπ : Function.Surjective π := fun y => ⟨inl y, rfl⟩
  have aux_sym_5181 : IsNilpotent (RingHom.ker π) := by
    refine ⟨2, ?_⟩
    rw [pow_two, Ideal.zero_eq_bot, eq_bot_iff, Ideal.mul_le]
    intro a ha b hb
    rw [RingHom.mem_ker] at ha hb
    change a.fst = 0 at ha
    change b.fst = 0 at hb
    rw [Ideal.mem_bot]
    ext <;> simp [ha, hb]
  let σ : K →ₐ[localizationDef_13 s] TrivSqZeroExt K K :=
    Algebra.FormallySmooth.liftOfSurjective (AlgHom.id (localizationDef_13 s) K) π hπ aux_sym_5181
  have hσ : ∀ y, (σ y).fst = y := fun y => Algebra.FormallySmooth.liftOfSurjective_apply _ π hπ aux_sym_5181 y
  let f : K →+ K :=
    { toFun := fun y => (σ y).snd
      map_zero' := by simp
      map_add' := fun a b => by simp }
  refine ⟨Derivation.mk' f.toIntLinearMap fun a b => ?_, fun j => ?_⟩
  · simp [f, snd_mul, hσ, smul_eq_mul]
    ring
  · show (σ (algebraMap (localizationDef_13 s) K (algebraMap (mvpolyDef_89 s) (localizationDef_13 s) (MvPolynomial.X j)))).snd = _
    have h : σ (algebraMap (localizationDef_13 s) K (algebraMap (mvpolyDef_89 s) (localizationDef_13 s) (MvPolynomial.X j))) =
        σ1 (algebraMap (mvpolyDef_89 s) (localizationDef_13 s) (MvPolynomial.X j)) :=
      σ.commutes (algebraMap (mvpolyDef_89 s) (localizationDef_13 s) (MvPolynomial.X j))
    rw [h, hσ1]
    simp [h_step_6593]
    split_ifs <;> simp

theorem aux_lem_15165 : auxDef_5310 := by
  intro s K _
  choose D hD using fun i => derivation_mvpoly_eq_lem_3 (s := s) (K := K) i
  exact ⟨⟨D, hD⟩⟩

end aux_sym_5167.aux_sym_10678.AuxNs6472
