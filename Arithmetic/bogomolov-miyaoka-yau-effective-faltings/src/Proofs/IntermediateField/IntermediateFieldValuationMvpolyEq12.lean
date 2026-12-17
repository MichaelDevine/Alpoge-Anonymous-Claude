import Proofs.IntermediateField.IntermediateFieldMvpolyFinrank20
import Proofs.IntermediateField.IntermediateFieldMvpolyFinrankEqZero
import Proofs.IntermediateField.IntermediateFieldMatrixNnreal7

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs4727

open Module AuxNs6291 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

set_option linter.unusedSectionVars false

namespace AuxNs1610

variable {L Ω K : Type} [Field L] [Field Ω] [Field K] [Algebra L Ω] [Algebra Ω K] {t : Ω} {x : K}

theorem aux_decl_128 (N : AuxNs345 Ω x) (y : N.1) (hy : (y : K) = x) : finrank Ω⟮y⟯ N.1 = finrank Ω⟮x⟯ N.1 := by
  have : IsScalarTower Ω N.1 K := .of_algebraMap_eq fun _ => rfl
  have h := IntermediateField.adjoin_map Ω {y} (IsScalarTower.toAlgHom Ω N.1 K)
  rw [Set.image_singleton, show IsScalarTower.toAlgHom Ω N.1 K y = x from hy] at h
  exact Algebra.finrank_eq_of_equiv_equiv ((Ω⟮y⟯.equivMap _).trans (equivOfEq h)).toRingEquiv (.refl _)
    (RingHom.ext fun _ => rfl)

theorem aux_sym_62 (hC : AuxNs2638) (hA : ValuationNormNnrealStruct) (h_step_36575 : AuxNs3908) (hx : AuxNs311 Ω x) {B : AuxNs190 K →ₗ[ℚ] AuxNs190 K →ₗ[ℚ] ℝ}
    (hB : AlgHomFinsuppStruct L t x B) {S : Finset K} (hS : aux_sym_6166 S) :
    Inter.AuxNs860 (fun p : aux_sym_3292 Ω x => aux_sym_6360 (S.sup p.1)) (-B (aux_sym_347 K t) (aux_decl_224 K S)) := by
  have := hx.closed
  have hm := hA.mean Ω K x hx
  obtain ⟨N, -, hN, -⟩ := hm.level AuxNs345.aux_decl_417 S
  obtain ⟨hc, π, -, -, p1, p2, -⟩ := hm.aux_sym_7738 N
  have : IsScalarTower Ω N.1 K := .of_algebraMap_eq fun _ => rfl
  obtain ⟨S', rfl⟩ : ∃ S' : Finset N.1, S'.image (↑) = S :=
    ⟨S.preimage (↑) Subtype.val_injective.injOn, by
      rw [Finset.image_preimage, Finset.filter_true_of_mem fun a ha => ⟨⟨a, hN a ha⟩, rfl⟩]⟩
  have hS' : aux_sym_6166 S' := by
    obtain ⟨_, h, h0⟩ := hS
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 h
    exact ⟨s, hs, fun h => h0 (by simp [h])⟩
  have e := (hB.aux_sym_5632 N.1 ⟨x, N.1.algebraMap_mem (AdjoinSimple.gen Ω x)⟩ rfl _ _ hS'.aux_sym_82).fibre
  rw [aux_decl_128 N _ rfl] at e
  rw [aux_sym_9993.right hB (aux_sym_7859.aux_sym_378 (D' := aux_decl_224 K S') fun V _ => by rw [alg_hom_eq_of_finset_lem_3 hS, alg_hom_eq_of_finset_lem_3 hS', Finset.sup_image]; rfl)]
  obtain ⟨s1, -, s2⟩ := (h_step_36575 Ω N.1).1 S' hS'
  obtain ⟨aux_sym_1323, aux_sym_1492⟩ := p2 ((-aux_sym_3308 Ω S').mapRange Int.cast Int.cast_zero)
  have e1 : (fun p : aux_sym_3292 Ω x => aux_sym_6360 ((S'.image (↑)).sup p.1)) =
      fun p => (-aux_sym_3308 Ω S').mapRange Int.cast Int.cast_zero (π p) * p.aux_sym_303 N := funext fun p => by
    obtain ⟨s, hs, h0, h⟩ := (s2 (π p)).2
    rw [Finsupp.mapRange_apply, Finsupp.neg_apply, ← h, ← p1]
    refine congrArg aux_sym_6360 (le_antisymm (Finset.sup_le fun a ha => ?_) (Finset.le_sup (Finset.mem_image_of_mem _ hs)))
    obtain ⟨a, ha', rfl⟩ := Finset.mem_image.1 ha
    rcases eq_or_ne a 0 with rfl | h1
    · simp
    rw [← iff_of_nnreal_lem_7 (by simpa using h0) (by simpa using h1), p1, p1, h]
    exact mul_le_mul_of_nonneg_right (Int.cast_le.2 (((π p).aux_iff_lem_967 h1).1 ((hC.aux_sym_3971 Ω _ _ _).1 (s1 a ha') _)))
      (hm.aux_sym_4795 N p).1.le
  have := N.2
  have hp : (finrank Ω⟮x⟯ N.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.2 finrank_pos.ne'
  refine ⟨e1 ▸ aux_sym_1323, ?_⟩
  rw [e1, aux_sym_1492, Finsupp.sum_mapRange_index (by simp), div_eq_iff hp, neg_mul, mul_comm, aux_decl_224, e, ← Int.cast_neg,
    ← AuxNs84.aux_eq_lem_6122, AuxNs84.aux_sym_377, Finsupp.sum, Finsupp.sum, Int.cast_sum]
  rfl

theorem top [IsAlgClosed K] (v : Valuation K ℝ≥0) {S : Finset K} (hS : aux_sym_6166 S) :
    ∃ s, s ≠ 0 ∧ v s = S.sup v ∧ v.valuationSubring.valuation s = aux_decl_53 (aux_decl_224 K S) v.valuationSubring := by
  obtain ⟨s, hs, e⟩ := alg_hom_eq_of_finset_lem_5 (K := K) hS v.valuationSubring
  exact ⟨s, fun h => aux_ne_zero_lem_924 (aux_decl_224 K S) v.valuationSubring (by simp [← e, h]),
    le_antisymm (Finset.le_sup hs) (Finset.sup_le fun a ha =>
    (v.isEquiv_valuation_valuationSubring a s).2 ((alg_hom_le_of_finset_lem hS _ ha).trans_eq e.symm)), e⟩

end AuxNs1610

theorem aux_lem_21065 : auxDef_624 := by
  intro ⟨hC, hA⟩ h_step_36575 hSp L Ω K _ _ _ _ _ t x ht hx B hB D l hl
  have := hx.closed
  obtain ⟨S, T, hS, hT, e⟩ := hSp L Ω K t x ht hx D
  have h := ((AuxNs1610.aux_sym_62 hC hA h_step_36575 hx hB hS).aux_sym_60 (hA.mean Ω K x hx) (AuxNs1610.aux_sym_62 hC hA h_step_36575 hx hB hT)).2
  rw [aux_sym_9993.right hB e.aux_sym_378, map_sub, show (fun p => aux_sym_6360 (l p)) = _ from funext fun p => ?_, h]
  · ring
  obtain ⟨s, a0, a1, a2⟩ := AuxNs1610.top p.1 hS
  obtain ⟨s', aux_sym_3389, aux_sym_8407, aux_sym_6691⟩ := AuxNs1610.top p.1 hT
  rw [← hl p (s / s') (by rw [e _ fun c => p.alg_hom_le_lem _, aux_eq_lem_4440, map_div₀, a2, aux_sym_6691]), ← a1, ← aux_sym_8407]
  exact (Inter.of_valuation_nnreal_lem_12 p.1).aux_decl_448 a0 aux_sym_3389

end aux_sym_5167.AuxNs6225.AuxNs4727
