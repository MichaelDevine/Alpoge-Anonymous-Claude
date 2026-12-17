module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation76

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs288.AuxNs2543
open IntermediateField KaehlerDifferential

namespace Lift

variable {K : Type} [Field K] [CharZero K]

theorem aux_lem_69 : Algebra.FormallyEtale K (AlgebraicClosure K) :=
  Algebra.FormallyEtale.of_isSeparable ..

def aux_sym_383 (D : Derivation ℚ K K) : Derivation ℚ (AlgebraicClosure K) (AlgebraicClosure K) :=
  haveI := aux_lem_69 (K := K)
  ((((Algebra.linearMap K (AlgebraicClosure K)).compDer D).liftKaehlerDifferential.liftBaseChange
      (AlgebraicClosure K)) ∘ₗ
    (tensorKaehlerEquivOfFormallyEtale ℚ K (AlgebraicClosure K)).symm.toLinearMap).compDer
    (KaehlerDifferential.D ℚ (AlgebraicClosure K))

theorem alg_hom_eq_lem_176 (D : Derivation ℚ K K) (z : K) :
    aux_sym_383 D (algebraMap K (AlgebraicClosure K) z) = algebraMap K (AlgebraicClosure K) (D z) := by
  have := aux_lem_69 (K := K)
  simp [aux_sym_383, tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap]

omit [CharZero K] in
theorem alg_hom_comap_eq_lem_8 (O : ValuationSubring K) :
    ∃ O' : ValuationSubring (AlgebraicClosure K), O'.comap (algebraMap K _) = O := by
  obtain ⟨A, hA, hloc⟩ := IsLocalRing.exists_factor_valuationRing
    ((algebraMap K (AlgebraicClosure K)).comp O.subtype)
  refine ⟨A, le_antisymm (fun x hx => ?_) fun x hx => hA ⟨x, hx⟩⟩
  by_contra h_step_30374
  have hx0 : x ≠ 0 := fun h => h_step_30374 (h ▸ O.zero_mem)
  have hinv : x⁻¹ ∈ O := (O.mem_or_inv_mem x).resolve_left h_step_30374
  obtain ⟨v, aux_sym_6589⟩ := (hloc.map_nonunit (⟨x⁻¹, hinv⟩ : O) (IsUnit.of_mul_eq_one
    (⟨algebraMap K _ x, hx⟩ : A) (Subtype.ext (by simp [hx0])))).exists_right_inv
  have hv' : v.1 = x := by
    have := congrArg Subtype.val aux_sym_6589
    simp only [MulMemClass.coe_mul, OneMemClass.coe_one] at this
    exact ((inv_mul_eq_one₀ hx0).1 this).symm
  exact h_step_30374 (hv' ▸ v.2)

theorem aux_lem_146 (P : AuxNs1909 K) (z : AlgebraicClosure K) :
    IsAlgebraic ℚ⟮algebraMap K (AlgebraicClosure K) P.x,
      algebraMap K (AlgebraicClosure K) P.y⟯ z := by
  let F := ℚ⟮P.x, P.y⟯
  let φ := IsScalarTower.toAlgHom ℚ K (AlgebraicClosure K)
  have : Algebra.IsAlgebraic F K := ⟨P.aux_sym_4310⟩
  have : Algebra.IsAlgebraic F (AlgebraicClosure K) := Algebra.IsAlgebraic.trans F K _
  obtain ⟨p, hp, hpz⟩ := Algebra.IsAlgebraic.isAlgebraic (R := F) z
  have hmem : ∀ a : F, φ a ∈ ℚ⟮φ P.x, φ P.y⟯ := by
    intro a
    have h : F.map φ = ℚ⟮φ P.x, φ P.y⟯ := by
      rw [IntermediateField.adjoin_map, Set.image_insert_eq, Set.image_singleton]
    exact h ▸ ⟨a, a.2, rfl⟩
  let g : F →+* ℚ⟮φ P.x, φ P.y⟯ := (φ.toRingHom.comp F.val.toRingHom).codRestrict _ hmem
  refine ⟨p.map g, (Polynomial.map_ne_zero_iff g.injective).2 hp, ?_⟩
  exact (Polynomial.eval₂_map g _ z).trans hpz

def aux_sym_3472 (P : AuxNs1909 K) : AuxNs1909 (AlgebraicClosure K) where
  x := algebraMap K _ P.x
  y := algebraMap K _ P.y
  D₁ := aux_sym_383 P.D₁
  D₂ := aux_sym_383 P.D₂
  independent := by
    convert P.independent.map' (f := IsScalarTower.toAlgHom ℚ K (AlgebraicClosure K))
      (algebraMap K (AlgebraicClosure K)).injective using 1
    ext i; fin_cases i <;> rfl
  aux_sym_4310 := aux_lem_146 P
  dual := by
    obtain ⟨h1, h2, h3, h4⟩ := P.dual
    simp [alg_hom_eq_lem_176, h1, h2, h3, h4]

end Lift

open Lift in
theorem lift : Lift := by
  intro K _ _ P O
  obtain ⟨O', h_step_27837⟩ := alg_hom_comap_eq_lem_8 O
  exact ⟨aux_sym_3472 P, O', rfl, rfl, h_step_27837, fun z => ⟨alg_hom_eq_lem_176 _ z, alg_hom_eq_lem_176 _ z⟩⟩

end aux_sym_5167.AuxNs288.AuxNs2543
