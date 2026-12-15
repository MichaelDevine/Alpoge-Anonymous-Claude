module
public import Proofs.CoreArithmetic.CoreArithmeticNs3454ArtinGaloisNs2936
public import Proofs.ArtinGalois.CoreArithmeticNs3454FinrankNatDeg
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.RingTheory.PolynomialAlgebra
public import Mathlib.RingTheory.Flat.Basic

@[expose] public section

noncomputable section
namespace Arithmetic2.CoreArithmeticNs3454

namespace ArtinGaloisConstantsNs4
open Polynomial IntermediateField
open scoped TensorProduct

variable {k K L : Type} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]


theorem mvpoly_poly_prop_lem : IsScalarTower k L (FractionRing (L ⊗[k] K)) :=
  IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply k (L ⊗[k] K) (FractionRing (L ⊗[k] K)),
      IsScalarTower.algebraMap_apply L (L ⊗[k] K) (FractionRing (L ⊗[k] K)),
      ← IsScalarTower.algebraMap_apply k L (L ⊗[k] K)]

theorem artin_galois_eq_lem_7302 {E : Type} [Field E] [Algebra (L ⊗[k] K) E] [Algebra L E]
    [IsScalarTower L (L ⊗[k] K) E] (l : L) (y : K) :
    algebraMap (L ⊗[k] K) E (l ⊗ₜ y) = algebraMap L E l * algebraMap (L ⊗[k] K) E (1 ⊗ₜ y) := by
  have : l ⊗ₜ[k] y = (l ⊗ₜ[k] (1 : K)) * (1 ⊗ₜ y) := by simp
  rw [this, map_mul, IsScalarTower.algebraMap_apply L (L ⊗[k] K) E l,
    Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]

def IsMvpolyPolyIdealIffPred20 : K →ₐ[k] FractionRing (L ⊗[k] K) :=
  (IsScalarTower.toAlgHom k (L ⊗[k] K) _).comp Algebra.TensorProduct.includeRight

theorem artin_galois_eq_lem_6416 (x : K) :
    IsMvpolyPolyIdealIffPred20 (k := k) (L := L) x = algebraMap (L ⊗[k] K) (FractionRing (L ⊗[k] K)) (1 ⊗ₜ x) := rfl

theorem artin_galois_prop_lem_2832 [IsDomain (L ⊗[k] K)] {t : K} (ht : Transcendental k t) :
    Transcendental L (IsMvpolyPolyIdealIffPred20 (k := k) (L := L) t) := by
  have hinj : Function.Injective (LinearMap.lTensor L (aeval t : k[X] →ₐ[k] K).toLinearMap) :=
    Module.Flat.lTensor_preserves_injective_linearMap _ (transcendental_iff_injective.mp ht)
  have mvpoly_poly_coeff_eq_lem_106 : ∀ y, Algebra.TensorProduct.map (AlgHom.id k L) (aeval t) y =
      LinearMap.lTensor L (aeval t : k[X] →ₐ[k] K).toLinearMap y := fun y => by
    induction y using TensorProduct.inductionOn with
    | tmul a b => simp
    | add a b ha hb => simp [ha, hb]
  have heq : ((Algebra.TensorProduct.map (AlgHom.id k L) (aeval t)).toRingHom.comp
      (polyEquivTensor k L).toRingEquiv.toRingHom) = (aeval (1 ⊗ₜ[k] t : L ⊗[k] K)).toRingHom := by
    refine Polynomial.ringHom_ext (fun c => ?_) ?_
    · simp [polyEquivTensor_apply, Algebra.TensorProduct.algebraMap_apply]
    · simp [polyEquivTensor_apply]
  rw [transcendental_iff_injective]
  intro p q hpq
  rw [artin_galois_eq_lem_6416, Polynomial.aeval_algebraMap_apply, Polynomial.aeval_algebraMap_apply] at hpq
  have h2 := IsFractionRing.injective (L ⊗[k] K) (FractionRing (L ⊗[k] K)) hpq
  have h3 : ∀ r : L[X], aeval (1 ⊗ₜ[k] t : L ⊗[k] K) r =
      LinearMap.lTensor L (aeval t : k[X] →ₐ[k] K).toLinearMap (polyEquivTensor k L r) := fun r => by
    rw [← mvpoly_poly_coeff_eq_lem_106]; exact (RingHom.congr_fun heq r).symm
  rw [h3, h3] at h2
  exact (polyEquivTensor k L).injective (hinj h2)

theorem artin_galois_finite_of_submodule_lem_2 {F E R : Type} [Field F] [Field E] [Algebra F E] [CommRing R]
    [IsDomain R] [Algebra R E] [IsFractionRing R E] {s : Set E} (hs : s.Finite)
    (h : ∀ z : R, algebraMap R E z ∈ Submodule.span F s) : FiniteDimensional F E := by
  set S := Algebra.adjoin F (Set.range (algebraMap R E))
  have hS : Subalgebra.toSubmodule S ≤ Submodule.span F s := by
    rw [Algebra.adjoin_eq_span_of_subset]
    · exact Submodule.span_le.mpr (by rintro _ ⟨z, rfl⟩; exact h z)
    intro x hx
    have polynomial_rings_eq_lem_148 : Submonoid.closure (Set.range (algebraMap R E)) ≤ MonoidHom.mrange (algebraMap R E : R →* E) :=
      Submonoid.closure_le.mpr (by rintro _ ⟨z, rfl⟩; exact ⟨z, rfl⟩)
    obtain ⟨z, rfl⟩ := polynomial_rings_eq_lem_148 hx
    exact Submodule.subset_span ⟨z, rfl⟩
  have : FiniteDimensional F (Submodule.span F s) := FiniteDimensional.span_of_finite _ hs
  have : FiniteDimensional F (Subalgebra.toSubmodule S) := Submodule.finiteDimensional_of_le hS
  have : FiniteDimensional F S := this
  have htop : ∀ e : E, e ∈ S := by
    intro e
    obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := R) e
    have h_le_hyp_6578 : algebraMap R E b ∈ S := Algebra.subset_adjoin ⟨b, rfl⟩
    have haS : algebraMap R E a ∈ S := Algebra.subset_adjoin ⟨a, rfl⟩
    have hinv := S.inv_mem_of_algebraic (x := ⟨_, h_le_hyp_6578⟩)
      ((IsIntegral.of_finite F (⟨_, h_le_hyp_6578⟩ : S)).map S.val).isAlgebraic
    rw [div_eq_mul_inv]
    exact S.mul_mem haS hinv
  have hV : Submodule.span F s = ⊤ := eq_top_iff.mpr fun e _ => hS (htop e)
  exact Module.finite_def.mpr (hV ▸ Submodule.fg_span hs)

theorem artin_galois_finite_lem [IsDomain (L ⊗[k] K)] (t : K) [FiniteDimensional k⟮t⟯ K] :
    FiniteDimensional L⟮IsMvpolyPolyIdealIffPred20 (k := k) (L := L) t⟯ (FractionRing (L ⊗[k] K)) := by
  set T := IsMvpolyPolyIdealIffPred20 (k := k) (L := L) t
  have := mvpoly_poly_prop_lem (k := k) (K := K) (L := L)
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := k⟮t⟯) (M := K)
  have ha : ∀ c : k⟮t⟯, IsMvpolyPolyIdealIffPred20 (k := k) (L := L) (c : K) ∈ L⟮T⟯ := by
    have hle : k⟮t⟯ ≤ IntermediateField.comap (IsMvpolyPolyIdealIffPred20 (k := k) (L := L)) ((L⟮T⟯).restrictScalars k) := by
      rw [IntermediateField.adjoin_simple_le_iff]
      exact mem_adjoin_simple_self L T
    exact fun c => hle c.2
  set V := Submodule.span L⟮T⟯ (IsMvpolyPolyIdealIffPred20 (k := k) (L := L) '' (s : Set K))
  have hb : ∀ x : K, IsMvpolyPolyIdealIffPred20 (k := k) (L := L) x ∈ V := by
    intro x
    have hx : x ∈ Submodule.span k⟮t⟯ (s : Set K) := hs ▸ Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact V.add_mem hx hy
    | smul c x _ hx =>
      rw [Algebra.smul_def, map_mul]
      exact V.smul_mem (⟨_, ha c⟩ : L⟮T⟯) hx
  have hc : ∀ z : L ⊗[k] K, algebraMap _ (FractionRing (L ⊗[k] K)) z ∈ V := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul l x =>
      rw [artin_galois_eq_lem_7302, ← artin_galois_eq_lem_6416]
      exact V.smul_mem (⟨_, IntermediateField.algebraMap_mem _ l⟩ : L⟮T⟯) (hb x)
    | add a b ha hb => rw [map_add]; exact V.add_mem ha hb
  exact artin_galois_finite_of_submodule_lem_2 (s.finite_toSet.image _) hc

section Constants

variable {E : Type} [Field E] [Algebra (L ⊗[k] K) E] [IsFractionRing (L ⊗[k] K) E] [Algebra L E] [Algebra k E]
  [IsScalarTower L (L ⊗[k] K) E] [IsScalarTower k (L ⊗[k] K) E] [IsScalarTower k L E]

theorem inj_eq_lem_54 (F : IntermediateField L E) [FiniteDimensional L F] [IsDomain (F ⊗[k] K)] :
    Function.Injective (Algebra.TensorProduct.lift ((F.val).restrictScalars k)
      ((IsScalarTower.toAlgHom k (L ⊗[k] K) E).comp Algebra.TensorProduct.includeRight)
      (fun _ _ => Commute.all _ _)) := by
  set φ := Algebra.TensorProduct.lift ((F.val).restrictScalars k)
      ((IsScalarTower.toAlgHom k (L ⊗[k] K) E).comp Algebra.TensorProduct.includeRight)
      (fun _ _ => Commute.all _ _)
  set ι : L ⊗[k] K →ₐ[k] F ⊗[k] K := Algebra.TensorProduct.map (IsScalarTower.toAlgHom k L F) (AlgHom.id k K)
  have h_step_hyp_1850 : ∀ z, φ (ι z) = algebraMap (L ⊗[k] K) E z := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul l y => simp [φ, ι, artin_galois_eq_lem_7302 l y]
    | add a b ha hb => simp only [map_add, ha, hb]
  let _ : Algebra (L ⊗[k] K) (F ⊗[k] K) := ι.toRingHom.toAlgebra
  have hint : Algebra.IsIntegral (L ⊗[k] K) (F ⊗[k] K) := ⟨fun w => by
    induction w using TensorProduct.inductionOn with
    | tmul f y =>
      have h1 : IsIntegral (L ⊗[k] K) (f ⊗ₜ[k] (1 : K)) := by
        obtain ⟨p, matrix_linear_eq_lem_7668, hp⟩ := Algebra.IsIntegral.isIntegral (R := L) f
        refine ⟨p.map (algebraMap L (L ⊗[k] K)), matrix_linear_eq_lem_7668.map _, ?_⟩
        have hcomp : (algebraMap (L ⊗[k] K) (F ⊗[k] K)).comp (algebraMap L (L ⊗[k] K)) =
            (Algebra.TensorProduct.includeLeftRingHom).comp (algebraMap L F) := RingHom.ext fun c => by
          simp [RingHom.algebraMap_toAlgebra, ι, Algebra.TensorProduct.algebraMap_apply]
        rw [Polynomial.eval₂_map, hcomp, show f ⊗ₜ[k] (1 : K) = Algebra.TensorProduct.includeLeftRingHom f from rfl,
          ← Polynomial.hom_eval₂, hp, map_zero]
      have h2 : IsIntegral (L ⊗[k] K) ((1 : F) ⊗ₜ[k] y) := by
        have : ((1 : F) ⊗ₜ[k] y) = algebraMap (L ⊗[k] K) (F ⊗[k] K) (1 ⊗ₜ y) := by
          simp [RingHom.algebraMap_toAlgebra, ι]
        rw [this]
        exact isIntegral_algebraMap
      have : f ⊗ₜ[k] y = (f ⊗ₜ[k] (1 : K)) * ((1 : F) ⊗ₜ[k] y) := by simp
      rw [this]
      exact h1.mul h2
    | add a b ha hb => exact ha.add hb⟩
  have det_exists_lem_30 : RingHom.ker φ.toRingHom = ⊥ := by
    apply Ideal.eq_bot_of_under_eq_bot (R := L ⊗[k] K)
    ext z
    simp only [Ideal.under, Ideal.mem_comap, RingHom.mem_ker, Ideal.mem_bot]
    constructor
    · intro hz
      have : φ (ι z) = 0 := hz
      rw [h_step_hyp_1850] at this
      exact IsFractionRing.injective (L ⊗[k] K) E (this.trans (map_zero _).symm)
    · rintro rfl
      simp
  exact (RingHom.injective_iff_ker_eq_bot φ.toRingHom).mpr det_exists_lem_30

theorem matrix_linear_eq_lem_11204 [IsDomain (L ⊗[k] K)]
    (hdom : ∀ F : IntermediateField L E, FiniteDimensional L F → IsDomain (F ⊗[k] K))
    {x : E} (hx : IsAlgebraic L x) : ∃ c : L, algebraMap L E c = x := by
  set F := L⟮x⟯
  have : FiniteDimensional L F := IntermediateField.adjoin.finiteDimensional hx.isIntegral
  have := hdom F this
  set ι : L ⊗[k] K →ₐ[k] F ⊗[k] K := Algebra.TensorProduct.map (IsScalarTower.toAlgHom k L F) (AlgHom.id k K)
  have h_step_hyp_1850 : ∀ z, Algebra.TensorProduct.lift ((F.val).restrictScalars k)
      ((IsScalarTower.toAlgHom k (L ⊗[k] K) E).comp Algebra.TensorProduct.includeRight)
      (fun _ _ => Commute.all _ _) (ι z) = algebraMap (L ⊗[k] K) E z := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul l y => simp [ι, artin_galois_eq_lem_7302 l y]
    | add a b ha hb => simp only [map_add, ha, hb]
  obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (A := L ⊗[k] K) x
  have h_eq_hyp_6258 : algebraMap (L ⊗[k] K) E b ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
  set polynomial_rings_eq_lem_7034 : F := AdjoinSimple.gen L x
  have hw : (polynomial_rings_eq_lem_7034 ⊗ₜ[k] (1 : K)) * ι b = ι a := by
    apply inj_eq_lem_54 F
    rw [map_mul, h_step_hyp_1850, h_step_hyp_1850]
    simpa [polynomial_rings_eq_lem_7034, ← Algebra.TensorProduct.one_def] using (eq_div_iff h_eq_hyp_6258).mp hab.symm
  by_contra coeff_ne_zero_of_val_lem
  push Not at coeff_ne_zero_of_val_lem
  have hxp : polynomial_rings_eq_lem_7034 ∉ LinearMap.range (Algebra.linearMap L F) := by
    rintro ⟨c, hc⟩
    exact coeff_ne_zero_of_val_lem c (by simpa [polynomial_rings_eq_lem_7034] using congrArg Subtype.val hc)
  obtain ⟨μ, h_step_hyp_19850, hμp⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hxp inferInstance
  have hμ1 : μ 1 = 0 := by
    have : μ 1 ∈ (LinearMap.range (Algebra.linearMap L F)).map μ := ⟨1, ⟨1, by simp⟩, rfl⟩
    rwa [hμp, Submodule.mem_bot] at this
  set Φ : F ⊗[k] K →ₗ[k] L ⊗[k] K := TensorProduct.map (μ.restrictScalars k) LinearMap.id
  have hΦ : ∀ (f : F) z, Φ ((f ⊗ₜ[k] (1 : K)) * ι z) = μ f • z := by
    intro f z
    induction z using TensorProduct.inductionOn with
    | tmul l y =>
      simp only [ι, Φ, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
        TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.smul_tmul', LinearMap.restrictScalars_apply]
      rw [IsScalarTower.coe_toAlgHom', mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, smul_eq_mul, mul_comm]
      rfl
    | add z₁ z₂ h₁ h₂ => rw [map_add, mul_add, map_add, h₁, h₂, smul_add]
  have h := congrArg Φ hw
  rw [hΦ, show ι a = ((1 : F) ⊗ₜ[k] (1 : K)) * ι a by rw [← Algebra.TensorProduct.one_def, one_mul], hΦ, hμ1,
    zero_smul] at h
  exact smul_ne_zero h_step_hyp_19850 (nonZeroDivisors.ne_zero hb) h

end Constants

end ArtinGaloisConstantsNs4

open ArtinGaloisConstantsNs4 IntermediateField TensorProduct in
theorem artin_galois_eq_lem_4816 : ArtinGaloisConstantsNs4 := by
  intro k K L _ _ _ _ _ _ hK _
  have := mvpoly_poly_prop_lem (k := k) (K := K) (L := L)
  obtain ⟨⟨t, ht, hfin⟩, -⟩ := id hK
  have h1 : Transcendental L (IsMvpolyPolyIdealIffPred20 (k := k) (L := L) t) := artin_galois_prop_lem_2832 ht
  have h2 : FiniteDimensional L⟮IsMvpolyPolyIdealIffPred20 (k := k) (L := L) t⟯ (FractionRing (L ⊗[k] K)) :=
    artin_galois_finite_lem t
  have h3 : ∀ x : FractionRing (L ⊗[k] K), IsAlgebraic L x → ∃ c : L, algebraMap L _ c = x :=
    have hd : ∀ F : IntermediateField L (FractionRing (L ⊗[k] K)), FiniteDimensional L F →
        IsDomain (F ⊗[k] K) := fun F _ => artin_galois_eq_lem_2612 k K F hK
    fun x hx => matrix_linear_eq_lem_11204 hd hx
  exact ⟨⟨_, h1, h2⟩, h3⟩

end Arithmetic2.CoreArithmeticNs3454
