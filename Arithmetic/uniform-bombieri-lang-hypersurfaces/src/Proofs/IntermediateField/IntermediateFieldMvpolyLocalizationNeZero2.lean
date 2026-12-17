import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly114
import Proofs.NumberField.NumberFieldDerivationKaehler
import Proofs.NumberField.NumberFieldMvpolyMatrix94

noncomputable section

namespace aux_sym_5167.AuxNs4873

open MvPolynomial V.aux_sym_956 V.aux_sym_7037 AuxNs228 IntermediateField

namespace AuxNs5070

theorem aux_lem_4896 {K : Type} [Field K] [CharZero K] {n : ℕ} {t : Fin n → K}
    (ht : IsTranscendenceBasis ℚ t) (a : K) :
    ∃ P : MvPolynomial (Option (Fin n)) ℤ, P ≠ 0 ∧ aeval (fun o : Option (Fin n) => o.elim a t) P = 0 := by
  have hQ : ¬ AlgebraicIndependent ℚ fun o : Option (Fin n) => o.elim a t := by
    rw [AlgebraicIndependent.option_iff]
    rintro ⟨-, h⟩
    have := ht.isAlgebraic
    exact h (Algebra.IsAlgebraic.isAlgebraic a)
  have : Algebra.IsAlgebraic ℤ ℚ := IsLocalization.isAlgebraic (R := ℤ) (S := ℚ) (nonZeroDivisors ℤ)
  have aux_sym_5944 : ¬ AlgebraicIndependent ℤ fun o : Option (Fin n) => o.elim a t :=
    fun h => hQ (h.extendScalars ℚ)
  simp only [algebraicIndependent_iff_injective_aeval, injective_iff_map_eq_zero, not_forall] at aux_sym_5944
  obtain ⟨P, hP, aux_sym_8036⟩ := aux_sym_5944
  exact ⟨P, aux_sym_8036, hP⟩

theorem mvpoly_coeff_mem_lem_10 {σ : Type} (P : MvPolynomial σ ℤ) :
    aux_sym_388 (P.totalDegree + ∑ a ∈ P.support, (P.coeff a).natAbs) P :=
  ⟨Nat.le_add_right _ _, (Nat.le_add_left _ _).trans Nat.lt_two_pow_self.le⟩

end AuxNs5070

open AuxNs5070 in
theorem aux_le_lem_7986 (dual : AuxNs5782.auxDef_13547) (h : auxDef_13801) (h' : auxDef_1583) :
    ∃ (M g : ℕ) (X : AuxNs2966 M), 0 < X.n ∧ M ≤ g ∧ X.AuxNs32 g ∧ IsGeneralTypeInternal ℚ X.K X.n := by
  obtain ⟨K, _, inst, Y, hY⟩ := h
  have hG := h' ℚ K 1 Y hY
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  obtain rfl : inst = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  have top := Y.intermediate_field_fld_3
  have : Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range Y.x)) K :=
    isAlgebraic_adjoin_iff_top.1 ⟨fun a => isAlgebraic_algebraMap (⟨a, top.ge trivial⟩ : adjoin ℚ (Set.range Y.x))⟩
  obtain ⟨t, sub, ht⟩ := exists_isTranscendenceBasis_subset (R := ℚ) (Set.range Y.x)
  have := ((Set.finite_range Y.x).subset sub).fintype
  choose T hT using fun i : Fin (Fintype.card t) => sub ((Fintype.equivFin t).symm i).2
  have basis : IsTranscendenceBasis ℚ (Y.x ∘ T) :=
    (funext hT : Y.x ∘ T = _).symm ▸ ht.comp_equiv (Fintype.equivFin t).symm
  obtain ⟨D, hD⟩ := (dual _ _ _ basis).1
  have hn : Fintype.card t = 1 := by
    obtain ⟨s, hs⟩ := hG.1
    have h1 := basis.cardinalMk_eq_trdeg
    rw [← hs.cardinalMk_eq_trdeg, Cardinal.mk_fin, Cardinal.mk_fin, Nat.cast_inj] at h1
    exact h1
  choose P hP0 hP using fun b => aux_lem_4896 basis (Y.x b)
  let sz : Fin (Y.M + 1) → ℕ := fun b => (P b).totalDegree + ∑ a ∈ (P b).support, ((P b).coeff a).natAbs
  refine ⟨Y.M, Y.M + ∑ b, sz b, ⟨K, Fintype.card t, Y.x, T, D, Y.x_zero, top, basis, hD⟩, ?_, Nat.le_add_right _ _,
    fun b => ⟨P b, hP0 b, aux_sym_6714 ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)).trans
      (Nat.le_add_left _ _)) (mvpoly_coeff_mem_lem_10 (P b)), hP b⟩, ?_⟩
  · show 0 < Fintype.card t
    omega
  · show IsGeneralTypeInternal ℚ K (Fintype.card t)
    rw [hn]
    exact hG

end aux_sym_5167.AuxNs4873
