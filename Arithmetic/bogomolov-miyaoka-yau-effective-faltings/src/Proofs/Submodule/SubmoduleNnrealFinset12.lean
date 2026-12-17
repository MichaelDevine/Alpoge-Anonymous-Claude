import Proofs.LinearMap.LinearMapRingHomNnreal
import Proofs.Finrank.FinrankNnrealFinsetEq
import Proofs.Valuation.ValuationAlgHomNnreal4

namespace aux_sym_5167.AuxNs6291.AuxNs253

open Module
open scoped Classical NNReal

theorem aux_lem_856 : auxDef_3845 := by
  intro cl aux_sym_2765 aux_sym_6762 rr co aux_sym_1168 rc L Ω F _ _ _ _ _ _ t ht hg X b S M hM hB n hn x hx
  obtain ⟨aux_sym_7014, -, -, -, -, aux_sym_3679⟩ := rc L Ω F t ht hg X b S M hM x hx
  have hE : ∀ (j : ℤ) y, Finsupp.single x j y ≠ 0 → M.sp y ∉ S.aux_decl_114 := fun j y hy => by
    rwa [(Finsupp.single_apply_ne_zero.1 hy).1]
  have aux_sym_10648 : ∀ (j : ℤ), ∀ q ∈ X.R n (Finsupp.single x j), (∀ i, M.aux_sym_4658 X n i q ≤ 1) → ∀ i, _ := fun j q hq aux_sym_6589 =>
    aux_sym_3679 n q (aux_sym_6589 _) fun y hy _ => by simpa [Finsupp.single_eq_of_ne hy] using (aux_iff_lem_444 cl).1 hq y
  have g2 : (2 : ℤ) ≤ aux_sym_2928 Ω F := by exact_mod_cast hg
  have aux_sym_4565 := fun (j : ℤ) (hj : 0 ≤ j) =>
    have h0 : ∀ i, 0 ≤ (M.push (Finsupp.single x j) i).aux_sym_377 := fun i => by
      rw [sum_eq_lem_108, Finsupp.sum_single_index (by simp)]
      split_ifs <;> omega
    aux_decl_159 cl aux_sym_2765 aux_sym_6762 rr ht hg hM n (Finsupp.single x j) {i | S.d i = 0} (hE j) (fun i hi => ⟨hi, (hB.1 i).2 hi, h0 i⟩)
      (fun β hβ h => ((hB.2 β hβ).1 h).ne')
      (fun i hi => add_pos_of_pos_of_nonneg (mul_pos (by omega) ((hB.1 i).1.lt_of_ne' hi)) (h0 i))
      (add_pos_of_pos_of_nonneg (mul_pos (by omega) (by omega)) (by simpa [AuxNs84.aux_sym_377] using hj))
  have top : ∀ j : ℕ, ∃ q ∈ X.R n (Finsupp.single x ((j : ℤ) + 1)), (∀ i, M.aux_sym_4658 X n i q ≤ 1) ∧
      aux_decl_138 X n (aux_sym_5619 M x) x (aux_sym_6568 j) q = 1 := fun j => by
    obtain ⟨d0, -⟩ := aux_sym_4565 j (by omega)
    obtain ⟨d1, on⟩ := aux_sym_4565 (j + 1) (by omega)
    simp only [AuxNs84.aux_sym_377, Finsupp.sum_single_index] at d0 d1
    have : Module.Finite L (S.aux_sym_4509 n (M.push (Finsupp.single x j))) := finite_of_finrank_pos (by
      have := mul_pos (show 0 < 2 * n - 1 by omega) (show (0 : ℤ) < aux_sym_2928 Ω F - 1 by omega)
      omega)
    obtain ⟨y, hy, hy'⟩ := SetLike.not_le_iff_exists.1 fun h : S.aux_sym_4509 n (M.push (Finsupp.single x ((j : ℤ) + 1))) ≤
        S.aux_sym_4509 n (M.push (Finsupp.single x j)) => by
      have := Submodule.finrank_mono h
      omega
    obtain ⟨q, hq, aux_sym_6589, rfl⟩ := on y hy
    have c1 := (aux_sym_10648 _ q hq aux_sym_6589 (aux_sym_6568 j)).aux_eq_lem_43 fun h0 => hy' (by
      obtain ⟨s1, s2⟩ := ((aux_sym_2765.skel L S).2.2.2.2.2.1 n _ _ fun β hβ => aux_eq_zero_lem_697 M (hE _) hβ).1 hy
      refine Submodule.subset_span ⟨fun i => (aux_iff_lem_444 cl).2 fun P => ?_, s2⟩
      have aux_sym_7098 := (aux_iff_lem_444 cl).1 (s1 i) P
      rw [Finsupp.add_apply, finsupp_eq_lem_178, aux_eq_lem_1627 _ ⟨i, P⟩] at aux_sym_7098 ⊢
      split_ifs at aux_sym_7098 ⊢ with e
      · have aux_sym_619 := (hM.par (M.sp x)).2.1
        rw [e] at aux_sym_619 h0 hx
        rw [Finsupp.smul_apply, (aux_sym_2765.skel L S).2.1, if_neg hx, smul_zero, zero_add, aux_iff_lem_1283 _ co aux_sym_619] at aux_sym_7098 ⊢
        intro l hl
        exact (lt_or_eq_of_le (show l ≤ aux_sym_6568 j by rw [aux_sym_6568]; omega)).elim (aux_sym_7098 l) fun h => h ▸ h0
      · exact aux_sym_7098)
    refine ⟨(aux_decl_138 X n (aux_sym_5619 M x) x (aux_sym_6568 j) q)⁻¹ • q, Submodule.smul_mem _ _ hq, fun i => ?_, ?_⟩
    · simpa [aux_eq_lem_3380 hM, c1] using aux_sym_6589 i
    · rw [← aux_eq_lem_6843 X co aux_sym_7014 n _ (_ • q), map_smul, aux_eq_lem_6843, smul_eq_mul, inv_mul_cancel₀ fun h => by simp [h] at c1]
  have ex : ∀ j : ℕ, ∃ q, q ∈ X.R n (Finsupp.single x ((j : ℤ) + 1)) ∧ (∀ i, M.aux_sym_4658 X n i q ≤ 1) ∧
      ∀ i, aux_decl_138 X n (aux_sym_5619 M x) x (aux_sym_6568 i) q = if i = j then 1 else 0 := fun j => by
    induction j using Nat.strong_induction_on with
    | _ j ih =>
    choose! e e1 e2 aux_sym_7858 using ih
    obtain ⟨q, hq, aux_sym_6589, h1⟩ := top j
    refine ⟨q - ∑ l ∈ Finset.range j, aux_decl_138 X n (aux_sym_5619 M x) x (aux_sym_6568 l) q • e l, sub_mem hq (Submodule.sum_mem _
      fun l hl => Submodule.smul_mem _ _ (aux_lem_22936 X cl n (Finsupp.single_le_single.2 ?_) (e1 l (by simpa using hl)))),
      fun i => (aux_le_lem_9956 hM (aux_sym_6589 i) (sum_le_of_finset_lem_56 hM _ fun l hl =>
        aux_le_lem_8189 hM (aux_sym_10648 _ q hq aux_sym_6589 _) (e2 l (by simpa using hl) i)).1).1, fun i => ?_⟩
    · have := Finset.mem_range.1 hl
      omega
    · rw [← aux_eq_lem_6843 X co aux_sym_7014, map_sub, map_sum, Finset.sum_congr rfl fun l hl => by
        rw [map_smul, aux_eq_lem_6843, aux_sym_7858 l (by simpa using hl)], aux_eq_lem_6843]
      simp only [smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_range]
      rcases lt_trichotomy i j with h | rfl | h
      · simp [h, h.ne]
      · simp [h1]
      · rw [if_neg h.not_gt, if_neg h.ne', sub_zero]
        exact (aux_iff_lem_1283 X co aux_sym_7014 n _ q).1 ((aux_iff_lem_444 cl).1 hq x) _ (by rw [Finsupp.single_eq_same, aux_sym_6568]; omega)
  choose e e1 e2 aux_sym_7858 using ex
  refine ⟨e, fun j => ⟨e1 j, aux_sym_7858 j⟩, e2, fun j => ⟨?_, fun i => (aux_sym_10648 _ _ (e1 j) (e2 j) _).aux_lem_392 ?_⟩⟩
  · rw [← finsupp_eq_lem_178]
    exact ((aux_sym_6762 L Ω F t ht hg X b S M hM).2.2.2.2 n _ (hE _)).1 _ (e1 j) (e2 j)
  · rw [aux_sym_7858]
    split_ifs <;> simp [aux_sym_7087]

end aux_sym_5167.AuxNs6291.AuxNs253
