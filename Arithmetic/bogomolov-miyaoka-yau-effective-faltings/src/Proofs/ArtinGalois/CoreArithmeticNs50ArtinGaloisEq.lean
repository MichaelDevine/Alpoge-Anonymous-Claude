import Proofs.CoreArithmetic.CoreArithmeticNs50CoreArithmeticStruct452
import Proofs.ArtinGalois.ArtinGaloisNs1846DetMemMatrix

noncomputable section
namespace Arithmetic2.CoreArithmeticNs50
open ArtinGaloisNs1868.V IsLocalRing Polynomial IntermediateField Module ArtinGaloisNs1846

theorem artin_galois_eq_lem_5480 (h : CoreArithmeticStruct204) : Frame := by
  intro K L _ _ _ _ _ _ W hW f hf
  classical
  have cl := h.closure K L W hW f hf
  haveI : Fintype (tot_deg_sum_prod_exists_lem W f) := cl.1.fintype
  haveI : FiniteDimensional K⟮f⟯ L := separable_exists_lem_6 hf
  obtain ⟨Λ⟩ := artin_galois_eq_lem_3094 h hW hf
  have hcard := card_eq_lem_10 h hW hf Λ
  let h_ne_zero_hyp_1158 := Basis.mk (mvpoly_poly_val_le_lem h hW hf Λ) (submodule_mem_lem_2 h hW hf Λ).ge
  let e := Fintype.equivFinOfCardEq hcard
  let β := h_ne_zero_hyp_1158.reindex e
  have hβ : ∀ a, β a = Λ.b (e.symm a) := fun a => by simp [β, h_ne_zero_hyp_1158]
  have h_le_hyp_6160 : ∀ a, β a ∈ tendsto_eq_lem_112 W.toSubring f := fun a => hβ a ▸ Λ.mem _
  have matrix_linear_eq_lem_10524 : ∀ x, (∀ V ∈ tot_deg_sum_prod_exists_lem W f, x ∈ V.V) → ∀ a, ∀ V ∈ tot_deg_sum_prod_exists_lem W f, (β.repr x a : L) ∈ V.V := by
    intro x hx a V hV
    rw [Basis.repr_reindex_apply]
    have ex : ∑ i, (h_ne_zero_hyp_1158.repr x i : L) * Λ.b i = x := by
      conv_rhs => rw [← h_ne_zero_hyp_1158.sum_repr x]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.smul_def, IntermediateField.algebraMap_apply, Basis.mk_apply]
    exact combinatorics_graph_eq_of_finrank_lem h hW hf Λ (a := fun i => (h_ne_zero_hyp_1158.repr x i : L)) (fun i => (h_ne_zero_hyp_1158.repr x i).2)
      (fun V hV => by rw [ex]; exact hx V hV) _ V hV
  refine ⟨?_, coeff_val_lt_lem_2 h hW hf, ?_⟩
  · rw [← finsum_set_coe_eq_finsum_mem, finsum_eq_sum_of_fintype, ← hcard, Fintype.card_sigma]
    exact Finset.sum_congr rfl fun V _ => by rw [Fintype.card_fin, Λ.rank]
  choose p hp hpW using fun a a' => cl.2.2.2.2.2.1 _ (mul_mem (h_le_hyp_6160 a) (h_le_hyp_6160 a'))
  let P : Matrix (Fin (finrank K⟮f⟯ L)) (Fin (finrank K⟮f⟯ L)) K[X] := Matrix.of p
  have diff_det_eq_of_matrix_lem_6 : aeval f P.det = ((Matrix.of fun a c => Algebra.trace K⟮f⟯ L (β a * β c)).det : L) := by
    rw [AlgHom.map_det, ← IntermediateField.algebraMap_apply, RingHom.map_det]
    congr 1
    refine Matrix.ext fun a c => ?_
    simp only [AlgHom.mapMatrix_apply, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
      IntermediateField.algebraMap_apply, P]
    exact (hp a c).symm
  obtain ⟨matrix_linear_eq_zero_lem_172, hV0⟩ := cl.2.1
  have u := matrix_det_val_mem_lem h hW hf β h_le_hyp_6160 matrix_linear_eq_lem_10524 matrix_linear_eq_zero_lem_172 hV0
  rw [← diff_det_eq_of_matrix_lem_6] at u
  have hW' := (matrix_linear_mem_of_mvpoly_poly_lem_218 h hW hV0 _).1 ((matrix_linear_eq_zero_lem_172.V.valuation_le_one_iff _).1 u.le)
  obtain ⟨i, hi⟩ : ∃ i, ¬ W.valuation (P.det.coeff i) < 1 := by
    by_contra hc
    push_neg at hc
    exact ((coeff_val_iff_lem_2 h hW hf hV0 hW').2 hc).ne u
  have v1 : W.valuation (P.det.coeff i) = 1 :=
    le_antisymm ((W.valuation_le_one_iff _).2 (hW' i)) (not_lt.1 hi)
  have c0 : P.det.coeff i ≠ 0 := fun z => by rw [z, map_zero] at v1; exact zero_ne_one v1
  exact ⟨β, P, i, h_le_hyp_6160, fun a a' => hp a a', ⟨c0, (val_iff_lem_448 W c0).1 v1⟩, matrix_linear_eq_lem_10524⟩

end Arithmetic2.CoreArithmeticNs50
