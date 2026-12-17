import Proofs.Matrix.MatrixFinrankSubmodule45
import Proofs.MvPolynomial.MvpolyMatrixSubmoduleEq26

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_2902.aux_sym_4503
open Matrix aux_sym_6671.AuxStruct54

theorem aux_sym_2804 (aux_sym_10256 : F.aux_sym_3740) {D : AuxStruct54} {U : aux_sym_5898 D.n} {y : aux_sym_3583 D.n ℝ} (hn : D.aux_sym_5787 U y) {w : aux_sym_3583 D.n ℚ}
    (h : ∀ s ∈ U, ad D.L ℚ s *ᵥ w ∈ U) : w ∈ U ⊔ D.aux_sym_5619 U := by
  obtain ⟨N, p, k⟩ := (aux_sym_10256 D U y hn).1
  obtain ⟨d, A, _, q, e, -⟩ := aux_lt_lem_566 w w
  obtain ⟨b, aux_sym_8407, aux_sym_6691⟩ := k A
  rw [← iff_of_submodule_lem q, ← iff_of_submodule_lem p, ← e, ← add_sub_cancel (aux_sym_7755 b) (_ • _)]
  refine Submodule.add_mem_sup aux_sym_8407 (L.aux_iff_lem_1823.2 fun s a => aux_sym_122.aux_sym_5360 hn ?_ fun t c => ?_)
  · rw [mulVec_sub, e, mulVec_smul, mulVec_smul]
    exact sub_mem (U.smul_mem _ (U.smul_mem _ (h s a))) (hn.2.1 s a _ aux_sym_8407)
  rw [L.aux_eq_lem_8861, aux_sym_6691 _ (hn.2.1 s a t c), neg_zero]

theorem aux_sym_4544 (aux_sym_10256 : F.aux_sym_3740) (aux_sym_5655 : F.AuxNs5713) (c2 : F.aux_sym_2246) (m0 : aux_sym_67) : aux_sym_11020 := by
  intro D T σ x' x u U U' B m ht hg hx' aux_sym_10976 ht' mono
  obtain ⟨u', w, -⟩ := (m0 D T σ x' x u m).1
  have key : ∀ a ∈ U', ∀ y ∈ aux_sym_10903 (U ⊔ D.aux_sym_5619 U), ad D.L aux_sym_7833 (aux_sym_41 u *ᵥ aux_sym_4055 a) *ᵥ y ∈ aux_sym_10903 U := fun a k y l => by
    obtain ⟨_, c, δ, h, e⟩ := mono a k
    rw [w.h.aux_eq_lem_13733 w.i, aux_eq_lem_7134, e, map_sum, Matrix.mul_sum, Matrix.sum_mul, sum_mulVec]
    refine sum_mem fun i _ => ?_
    have : ∀ N, ∃ β ∈ D.aux_sym_5807 3, aux_sym_47 β x ∈ D.aux_sym_179 U x ∧ (0 < N → aux_sym_2711 N (u N * (δ i).1) (β.1 * u N)) := fun N => by
      rcases N.eq_zero_or_pos with rfl | p
      · exact ⟨1, one_mem _, (aux_sym_122.aux_sym_324 x).symm ▸ hg.1, fun p => absurd p (lt_irrefl 0)⟩
      obtain ⟨_, a, v, m₁, r⟩ := aux_sym_10976 N p _ ((h i).2 x' hx')
      obtain ⟨β, b, rfl, s⟩ := (m0 D T σ x' x u m).2.1 _ (h i).1 _ v m₁
      exact ⟨β, b, a, fun _ => aux_lem_30736 (aux_sym_6724 (aux_lem_4726 r) aux_sym_6933) (s N p)⟩
    choose β aux_sym_8407 aux_sym_6691 aux_sym_5404 using this
    have e := aux_sym_3133 aux_sym_5404
    rw [aux_eq_lem_308, aux_eq_lem_308, aux_lem_10617] at e
    rw [map_smul, Matrix.mul_smul, Matrix.smul_mul, smul_mulVec, map_sub, aux_eq_lem_885, mul_sub, mul_one, sub_mul, aux_sym_5088, e,
      mul_assoc, w.i, mul_one, ← aux_lem_25729, ← aux_eq_lem_4200]
    refine (aux_sym_10903 U).smul_of_tower_mem _ (mul_le' (fun a k => ?_) y l)
    rw [← aux_eq_lem_5740, ← aux_lem_12130]
    refine aux_mem_lem_2304 fun N => ?_
    obtain ⟨s, s1, z, aux_sym_7014, e⟩ := Submodule.mem_sup.1 k
    obtain ⟨f1, f2⟩ := c2 D U x _ (aux_sym_8407 N) ht (hg.2 _ (aux_sym_8407 N) (aux_sym_6691 N))
    rw [show aux_sym_7755 (((β N).1 - 1) *ᵥ a) = aux_sym_5088 (β N) *ᵥ aux_sym_7755 a - aux_sym_7755 a by
      rw [sub_mulVec, one_mulVec, aux_sym_5088, ← aux_eq_lem_11509]; exact funext fun _ => Int.cast_sub _ _, ← e, mulVec_add, f2 z aux_sym_7014,
      add_sub_add_right_eq_sub]
    exact sub_mem (f1.le ⟨s, s1, rfl⟩) s1
  refine aux_lem_5489 w.c (((aux_sym_5655 D U' x').2 ht').2.1.ge.trans (Submodule.span_le.2 ?_ :
    _ ≤ (((aux_sym_10903 U).comap (aux_sym_41 u).mulVecLin).restrictScalars ℚ).comap aux_sym_4055))
  rintro _ ⟨a, k, b, l, rfl⟩
  show aux_sym_41 u *ᵥ aux_sym_4055 _ ∈ aux_sym_10903 U
  rw [← aux_sym_587, ← aux_eq_lem_7134, w.h.aux_sym_1028]
  refine key a k _ fun φ => aux_sym_2804 aux_sym_10256 ht.1 fun s c => ?_
  rw [← eq_of_linear_map_lem_49, ← aux_eq_lem_7134, L.aux_eq_lem_10312]
  exact neg_mem (key b l _ (aux_iff_lem_1497.2 (Submodule.mem_sup_left c))) φ

end aux_sym_6671.aux_sym_2902.aux_sym_4503
