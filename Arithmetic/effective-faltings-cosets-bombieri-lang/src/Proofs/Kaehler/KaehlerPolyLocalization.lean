module
public import Proofs.IntermediateField.IntermediateFieldKaehlerPoly6
public import Mathlib.RingTheory.Etale.Kaehler
public import Mathlib.RingTheory.Etale.Field
public import Mathlib.RingTheory.Kaehler.Polynomial
public import Mathlib.RingTheory.TensorProduct.Free
public import Mathlib.FieldTheory.Perfect

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_9420
namespace AuxNs2665

open Polynomial

def kaehlerPolyDef {k : Type} [Field k] : Module.Basis Unit k[X] Ω[k[X]⁄k] :=
  (Module.Basis.singleton Unit k[X]).map (KaehlerDifferential.polynomialEquiv k).symm

theorem kaehler_poly_eq_lem_2 {k : Type} [Field k] (u : Unit) :
    kaehlerPolyDef (k := k) u = KaehlerDifferential.D k k[X] X := by
  simp [kaehlerPolyDef, KaehlerDifferential.polynomialEquiv_symm]

variable {k K : Type} [Field k] [CharZero k] [Field K] [Algebra k K]

theorem aux_lem_44 (aux_sym_6778 : Algebra.trdeg k K = 1) (t : K) (ht : Transcendental k t) :
    ∃ b : Module.Basis Unit K Ω[K⁄k], b () = KaehlerDifferential.D k K t := by
  let _ : Algebra k[X] K := (aeval t).toRingHom.toAlgebra
  have hinj : Function.Injective (algebraMap k[X] K) := (transcendental_iff_injective).1 ht
  let _ : Algebra (FractionRing k[X]) K := (IsFractionRing.lift hinj).toAlgebra
  have : IsScalarTower k[X] (FractionRing k[X]) K :=
    IsScalarTower.of_algebraMap_eq fun p => (IsFractionRing.lift_algebraMap hinj p).symm
  have : IsScalarTower k k[X] K := IsScalarTower.of_algebraMap_eq fun c => (aeval_C t c).symm
  have : IsScalarTower k (FractionRing k[X]) K := IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply k k[X] (FractionRing k[X]),
      ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  have hbasis : IsTranscendenceBasis k (fun _ : Unit => t) :=
    AlgebraicIndependent.isTranscendenceBasis_of_trdeg_le_of_finite
      ((algebraicIndependent_singleton_iff ()).2 ht) (by simp [aux_sym_6778])
  have : Algebra.IsAlgebraic (FractionRing k[X]) K := by
    refine (hbasis.isAlgebraic_iff).2 fun _ => ?_
    have : t = algebraMap (FractionRing k[X]) K (algebraMap k[X] (FractionRing k[X]) X) := by
      rw [← IsScalarTower.algebraMap_apply]; exact (aeval_X t).symm
    rw [this]; exact isAlgebraic_algebraMap _
  have : Algebra.IsSeparable (FractionRing k[X]) K := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have : Algebra.FormallyEtale (FractionRing k[X]) K := Algebra.FormallyEtale.of_isSeparable _ _
  have : Algebra.FormallyEtale k[X] (FractionRing k[X]) :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors k[X])
  have : Algebra.FormallyEtale k[X] K := Algebra.FormallyEtale.comp k[X] (FractionRing k[X]) K
  refine ⟨(Algebra.TensorProduct.basis K kaehlerPolyDef).map
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k k[X] K), ?_⟩
  rw [Module.Basis.map_apply, Algebra.TensorProduct.basis_apply, kaehler_poly_eq_lem_2,
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply, KaehlerDifferential.mapBaseChange_tmul,
    one_smul, KaehlerDifferential.map_D]
  congr 1
  exact aeval_X t

end AuxNs2665

open AuxNs2665 in
theorem aux_lem_7337 : AuxNs2665 := by
  intro k K _ _ _ _ hK t ht
  obtain ⟨b, hb⟩ := aux_lem_44 hK.trdeg t ht
  refine ⟨hb ▸ b.ne_zero (), fun w => ⟨b.repr w (), ?_⟩⟩
  rw [← hb]
  conv_lhs => rw [← b.sum_repr w]
  simp

end aux_sym_5167.aux_sym_9420
