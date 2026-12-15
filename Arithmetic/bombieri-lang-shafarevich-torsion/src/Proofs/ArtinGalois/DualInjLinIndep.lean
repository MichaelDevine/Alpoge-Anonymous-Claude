module
public import Proofs.CoreArithmetic.DualCoreArithmeticEqPart2
public import Proofs.SchemesCurves.SchemesCurvesNs210SchemesCurvesMem
public import Proofs.SchemesCurves.AbelianHeightsFinrankEq318

noncomputable section
namespace Arithmetic2.AbelianHeights.Dual
open NumberField Module Neron
open scoped TensorProduct

namespace ArtinGaloisNs3086

theorem inj_prop_of_lin_indep_lem_8 {K L E E' : Type} [Field K] [Field L] [Field E] [Field E'] [Algebra K L]
    [Algebra K E] [Algebra L E'] [Algebra K E'] [Algebra E E'] [IsScalarTower K L E'] [IsScalarTower K E E']
    (hli : ∀ (n : ℕ) (x : Fin n → E), LinearIndependent K x → LinearIndependent L (algebraMap E E' ∘ x)) :
    Function.Injective (Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom K E E')
      (IsScalarTower.toAlgHom K L E')) := by
  classical
  set card_ne_zero_lem_14 := Module.Basis.ofVectorSpace K E
  have hind : LinearIndependent L (algebraMap E E' ∘ card_ne_zero_lem_14) := by
    rw [linearIndependent_iff_finset_linearIndependent]
    intro s
    have := hli s.card (card_ne_zero_lem_14 ∘ Subtype.val ∘ s.equivFin.symm)
      ((card_ne_zero_lem_14.linearIndependent.comp _ Subtype.val_injective).comp _ s.equivFin.symm.injective)
    exact (linearIndependent_equiv s.equivFin.symm).mp this
  set eq := TensorProduct.equivFinsuppOfBasisLeft (N := L) card_ne_zero_lem_14
  have h_prod_hyp_2 : ∀ i (n : L), eq.symm (Finsupp.single i n) = card_ne_zero_lem_14 i ⊗ₜ n := by
    intro i n
    rw [LinearEquiv.symm_apply_eq]
    simp [eq]
  have key : ∀ f, Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom K E E')
      (IsScalarTower.toAlgHom K L E') (eq.symm f) = Finsupp.linearCombination L (algebraMap E E' ∘ card_ne_zero_lem_14) f := by
    intro f
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => rw [map_add, map_add, hf, hg, map_add]
    | single i n =>
      rw [h_prod_hyp_2, Algebra.TensorProduct.productMap_apply_tmul, Finsupp.linearCombination_single,
        Algebra.smul_def, mul_comm]
      rfl
  intro x y h
  apply eq.injective
  apply hind
  rw [← key, ← key, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, h]

theorem finrank_eq_lem_148 {K L E E' : Type} [Field K] [Field L] [CharZero L] [Field E] [Field E']
    [Algebra K E] [Algebra L E'] [Algebra E E'] {a : K →+* L}
    (hc : IsCompositum a (algebraMap K E) (algebraMap L E') (algebraMap E E')) {g : ℕ} (x : Fin g → E)
    (hx : IsTranscendenceBasis K x) : finrank E' Ω[E'⁄L] = g := by
  letI : Algebra K L := a.toAlgebra
  letI : Algebra K E' := ((algebraMap L E').comp a).toAlgebra
  haveI : IsScalarTower K L E' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower K E E' := IsScalarTower.of_algebraMap_eq fun r => (RingHom.congr_fun hc.1 r).symm
  have e₁ : (algebraMap K E).toAlgebra = ‹Algebra K E› := Algebra.algebra_ext _ _ fun _ => rfl
  have e₂ : (algebraMap L E').toAlgebra = ‹Algebra L E'› := Algebra.algebra_ext _ _ fun _ => rfl
  have hli := hc.2.1
  rw [e₁, e₂] at hli
  have htop : IntermediateField.adjoin L (Set.range (algebraMap E E')) = ⊤ := by
    have hle : Subfield.closure (Set.range (algebraMap L E') ∪ Set.range (algebraMap E E')) ≤
        (IntermediateField.adjoin L (Set.range (algebraMap E E'))).toSubfield :=
      Subfield.closure_le.mpr (Set.union_subset (by rintro _ ⟨l, rfl⟩; exact IntermediateField.algebraMap_mem _ l)
        (IntermediateField.subset_adjoin L _))
    rw [hc.2.2] at hle
    exact eq_top_iff.mpr fun y _ => hle (Subfield.mem_top y)
  have hT := SchemesCurvesNs210.schemes_curves_prop_of_inj_lem_4 x hx (inj_prop_of_lin_indep_lem_8 hli) htop
  obtain ⟨B, -⟩ := SchemesCurvesNs210.schemes_curves_eq_lem_2838 _ hT.1
    (IntermediateField.isAlgebraic_adjoin_iff_top.mpr hT.isAlgebraic)
  rw [finrank_eq_card_basis B, Fintype.card_fin]

end ArtinGaloisNs3086

public theorem artin_galois_eq_lem_5832 : IsCoreArithmeticEqPred52 := by
  intro core_arithmetic_eq_lem_14846 hLog C hS
  refine ⟨fun n K _ A S h_mem_hyp_4102 m hm => ?_, fun n K _ A S h_mem_hyp_4102 m hm => ?_⟩
  · obtain ⟨L₁, _, _, a, H⟩ := hS n K A S h_mem_hyp_4102 m hm
    refine ⟨L₁, _, ‹_›, a, fun L' _ _ b A' _ hc 𝒩 h_mem_hyp_2676 => ?_⟩
    haveI : IsLocalization (⊥ : Submonoid (𝓞 L')) (𝓞 L') := IsLocalization.self bot_le
    have hg := ArtinGaloisNs3086.finrank_eq_lem_148 hc _ m.isTranscendenceBasis
    rw [core_arithmetic_eq_lem_14846 L' (𝓞 L') ⊥ A' 𝒩 h_mem_hyp_2676 _ hg]
    exact H L' A'.SchemesCurvesStruct8 b hc
  · exact hLog _ _ _ m _ (fun x hx => schemes_curves_eq_lem_956 K A x hx.isIntegral) hm (hS n K A S h_mem_hyp_4102 m hm)

end Arithmetic2.AbelianHeights.Dual
