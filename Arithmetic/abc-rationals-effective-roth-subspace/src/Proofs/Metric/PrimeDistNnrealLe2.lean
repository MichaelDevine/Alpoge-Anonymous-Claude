import Proofs.Metric.ZmodPrimeDist9
import Proofs.Topology.SubgroupFilterContinuousLe

open scoped NNReal
noncomputable section
namespace aux_sym_5167.E.AuxNs6906
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355

namespace AuxNs4889

variable {p : ℕ} [Fact p.Prime] [NeZero p] {aux_sym_1473 : zmodPrimeDef_17 p} {n : ℕ} {lam η : ℝ}

theorem dist_le_lem_104 (S : AuxNs2966 aux_sym_1473 n lam η) (r : aux_sym_1473.M.F) {e : ℝ} {y : S.W.M.F}
    (hy : dist r (S.aux_decl_62 y) ≤ e) : AuxNs2133 {v : S.W.M.F | dist r (S.aux_decl_62 v) ≤ e} := by
  have iso : Isometry S.aux_decl_62 := aux_sym_3844.aux_lem_16599 S.φ S.aux_sym_6360
  refine ⟨isClosed_le (continuous_const.dist iso.continuous) continuous_const, ?_, y, hy⟩
  intro a ha b hb t ht
  simp only [Set.mem_ofPred_eq] at ha hb ⊢
  rw [aux_eq_lem_5521 iso a b ht]
  have cn := dist_le_lem_306 (S.aux_decl_62 a) (S.aux_decl_62 b) r ht
  have e0 : 0 ≤ e := dist_nonneg.trans ha
  have sq : dist r (aux_sym_3431 (S.aux_decl_62 a) (S.aux_decl_62 b) t) ^ 2 ≤ e ^ 2 := by
    have aux_sym_6198 := pow_le_pow_left₀ dist_nonneg ha 2
    have aux_sym_6682 := pow_le_pow_left₀ dist_nonneg hb 2
    have cross : 0 ≤ t * (1 - t) * dist (S.aux_decl_62 a) (S.aux_decl_62 b) ^ 2 :=
      mul_nonneg (mul_nonneg ht.1 (sub_nonneg.2 ht.2)) (sq_nonneg _)
    nlinarith [ht.1, ht.2]
  exact (pow_le_pow_iff_left₀ dist_nonneg e0 two_ne_zero).1 sq

end AuxNs4889

theorem aux_lem_12726 : AuxNs4889 := by
  intro p _ _ aux_sym_1473 n lam η e Γ Δ S Z T y r aux_sym_5944 hT hy h
  obtain ⟨I, hI⟩ := aux_sym_5944
  obtain ⟨J, aux_sym_5952⟩ := hT
  have one : dist r (S.aux_decl_62 y) ≤ e := by simpa using h 1 rfl
  exact AuxNs6234.mem_of_finset_lem_66 (I₀ := ∅) (Finset.disjoint_empty_right (I ∪ J))
    (hI.mono (by simp)) ((hy.aux_sym_7447 aux_sym_5952).mono Finset.subset_union_right)
    (AuxNs4889.dist_le_lem_104 S r one) fun g _ hg _ _ => h g hg

end aux_sym_5167.E.AuxNs6906
