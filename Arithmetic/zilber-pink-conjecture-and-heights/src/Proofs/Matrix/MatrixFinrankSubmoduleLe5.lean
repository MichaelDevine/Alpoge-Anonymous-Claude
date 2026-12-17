import Proofs.Matrix.MatrixRingHomComplexDefs3
import Proofs.Matrix.MatrixSubmoduleLinearMapEq34

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_9159
open Matrix Complex aux_sym_6671.L
open aux_sym_10278 (aux_sym_8639 aux_decl_452 aux_sym_8323 auxDef_11313)

section
variable {n : ℕ} {L : MatrixSumStruct n} {y b b' : aux_sym_3583 n ℝ} {N : Seminorm ℝ (aux_sym_3583 n ℝ)} {t : aux_sym_5046 n ℝ}
theorem AuxStruct196.aux_sym_10448 (m : AuxStruct196 L y N) (h : y ∈ aux_sym_8060 L) (p : aux_sym_8204 L y b) (l : N b ≤ 1 / 4) : b ∈ aux_sym_3452 L y ∧ N (aux_sym_4184 L y b - y) ≤ 2 / 3 := by
  have q : (aux_sym_9137 L y)ᵀ = aux_sym_9137 L y := (aux_lem_13689 h).1
  have k : b ∈ aux_sym_3452 L y := ⟨p, PosDef.of_dotProduct_mulVec_pos (show (aux_sym_9137 L y * (1 - ad L ℝ b))ᵀ = _ by
    rw [mul_sub, mul_one, transpose_sub, transpose_mul, q, p.sym h]) fun v z => by
      have a := lt_of_not_ge fun o => z (m.z v o)
      have c := mul_le_mul_of_nonneg_left ((m.aux_sym_1028 b v).trans (mul_le_mul_of_nonneg_right l a.le)) a.le
      rw [star_trivial, ← mulVec_mulVec, sub_mulVec, one_mulVec, mulVec_sub, dotProduct_sub, ← m.sq]
      nlinarith [(abs_le.1 (m.cs v (ad L ℝ b *ᵥ v))).2]⟩
  have a := map_add_le_add N ((2 : ℝ) • ad L ℝ b *ᵥ y) (ad L ℝ b *ᵥ (aux_sym_4184 L y b - y))
  rw [← eq_add_of_sub_eq (aux_eq_lem_13299 k), map_smul_eq_mul, Real.norm_two, (m.pp b p).1] at a
  exact ⟨k, by linarith [(m.aux_sym_1028 b (aux_sym_4184 L y b - y)).trans (mul_le_mul_of_nonneg_right l (apply_nonneg _ _))]⟩
theorem AuxStruct196.aux_sym_10973 (m : AuxStruct196 L y N) (h : y ∈ aux_sym_8060 L) (p : aux_sym_8204 L y b) (l : N b ≤ 1 / 4) (p' : aux_sym_8204 L y b') (l' : N b' ≤ 1 / 4) :
    N (b - b') ≤ N (aux_sym_4184 L y b - aux_sym_4184 L y b') ∧ N (aux_sym_4184 L y b - aux_sym_4184 L y b') ≤ 4 * N (b - b') := by
  obtain ⟨k', d'⟩ := m.aux_sym_10448 h p' l'
  have e : aux_sym_4184 L y b - aux_sym_4184 L y b' - ad L ℝ b *ᵥ (aux_sym_4184 L y b - aux_sym_4184 L y b') =
      (2 : ℝ) • ad L ℝ (b - b') *ᵥ y + ad L ℝ (b - b') *ᵥ (aux_sym_4184 L y b' - y) := by
    have a := aux_eq_lem_13299 (m.aux_sym_10448 h p l).1
    have a' := aux_eq_lem_13299 k'
    simp only [aux_sym_6328, sub_mulVec, mulVec_sub] at a a' ⊢
    linear_combination (norm := module) a - a'
  have a0 : N ((2 : ℝ) • ad L ℝ (b - b') *ᵥ y) = 2 * N (b - b') := by
    rw [map_smul_eq_mul, Real.norm_two, (m.pp _ (by rw [aux_sym_8204, mulVec_sub, p, p', neg_sub_neg, neg_sub])).1]
  have a1 := (m.aux_sym_1028 (b - b') _).trans (mul_le_mul_of_nonneg_left d' (apply_nonneg _ _))
  have a2 := (m.aux_sym_1028 b (aux_sym_4184 L y b - aux_sym_4184 L y b')).trans (mul_le_mul_of_nonneg_right l (apply_nonneg _ _))
  generalize aux_sym_4184 L y b - aux_sym_4184 L y b' = u, (2 : ℝ) • ad L ℝ (b - b') *ᵥ y = v, ad L ℝ (b - b') *ᵥ (aux_sym_4184 L y b' - y) = w at *
  have a3 := map_add_le_add N (v + w) (ad L ℝ b *ᵥ u)
  have aux_sym_6438 := map_sub_le_add N (u - ad L ℝ b *ᵥ u) w
  rw [← eq_add_of_sub_eq e] at a3
  rw [sub_eq_of_eq_add e] at aux_sym_6438
  constructor <;> linarith [map_add_le_add N v w, map_sub_le_add N u (ad L ℝ b *ᵥ u), apply_nonneg N (b - b')]
theorem aux_eq_lem_5788 (a : aux_sym_10576 L t) (e : t *ᵥ y = y) : t.map ofReal *ᵥ Lie.aux_sym_6817 L y b = Lie.aux_sym_6817 L y (t *ᵥ b) := by
  rw [Lie.aux_sym_6817, Lie.aux_sym_6817, Lie.aux_sym_1028, Lie.aux_sym_1028, mulVec_add, mulVec_smul, ← eq_of_matrix_lem_759, ← eq_of_matrix_lem_759, a.aux_sym_1028, e]
theorem aux_eq_lem_13996 (a : aux_sym_10576 L t) (e : t *ᵥ y = y) (k : b ∈ aux_sym_3452 L y) :
    (1 - ad L ℝ (t *ᵥ b)) *ᵥ t *ᵥ aux_sym_4184 L y b = (1 + ad L ℝ (t *ᵥ b)) *ᵥ y := by
  have := congrArg (t *ᵥ ·) ((aux_iff_lem_883 (z := y) k).1 rfl)
  simpa only [sub_mulVec, add_mulVec, one_mulVec, mulVec_sub, mulVec_add, a.aux_sym_1028, e] using this
end

theorem dim {D : AuxStruct54} {y : aux_sym_3583 D.n ℝ} (hy : y ∈ D.X) : Module.finrank ℂ (LinearMap.eqLocus (D.pm y).mulVecLin .id) = W.aux_decl_190 D := by
  have h := aux_sym_10142 hy
  let E : LinearMap.eqLocus (D.pm y).mulVecLin .id ≃ₗ[ℝ] D.pp y := {
    toFun := fun w => ⟨fun i => (w.1 i).re, (aux_iff_lem_1958 h).2 (aux_eq_lem_3078 (aux_eq_lem_8586 h w.2)).1⟩
    map_add' := fun _ _ => rfl
    map_smul' := fun r w => Subtype.ext (funext fun i => smul_re r (w.1 i))
    invFun := fun b => ⟨Lie.aux_sym_6817 D.L y b, aux_eq_lem_6000 (aux_eq_lem_15311 ((aux_iff_lem_1958 h).1 b.2))⟩
    left_inv := fun w => Subtype.ext (aux_eq_lem_3078 (aux_eq_lem_8586 h w.2)).2
    right_inv := fun b => Subtype.ext (aux_eq_lem_8471 y b) }
  have a : _ = (ad D.L ℝ y).rank := (Module.finrank_mul_finrank ℝ ℂ _).trans E.finrank_eq
  obtain ⟨Y, -, -, e⟩ := (aux_lem_25823 _ D.L _ D.mem).2.2.2.2.2.1 y hy
  have i := exp_eq_lem_88 (ad D.L ℝ Y)
  have r := congrArg (fun z => (ad D.L ℝ z).rank) e
  simp only [(exp_lem_16 Y).aux_eq_lem_13733 i, rank_mul_eq_left_of_isUnit_det _ _ (isUnit_det_of_left_inverse i),
    rank_mul_eq_right_of_isUnit_det _ _ (isUnit_det_of_right_inverse i)] at r
  rw [finrank_real_complex, r] at a
  rw [W.aux_decl_190, aux_sym_3558, ← a, Nat.mul_div_cancel_left _ two_pos]

theorem aux_sym_6458 (aux_sym_3546 : aux_sym_8323) : auxDef_11313 := fun n => ⟨32 * (16 * (n + 1)) ^ 2, by positivity, fun D hn t y ⟨r, _, ty, hy⟩ => by
  have h := aux_sym_10142 hy
  obtain ⟨N, m⟩ := aux_exists_lem_70 h
  obtain ⟨β₀, aux_sym_8407, aux_sym_6691⟩ := aux_sym_6407 (aux_lem_13689 h) (LinearMap.eqLocus (D.pm y).mulVecLin .id ⊓ LinearMap.eqLocus (t.map ofReal).mulVecLin .id)
  refine ⟨_, (Submodule.finrank_mono (inf_le_left (b := LinearMap.eqLocus (t.map ofReal).mulVecLin .id))).trans (dim hy).le,
    fun o => Eq.trans (by rw [inf_eq_left.2 fun v _ => by simp [o]]) (dim hy), ?_⟩
  replace aux_sym_8407 : ∀ ξ, ξ ∈ Set.range β₀ ↔ D.pm y *ᵥ ξ = ξ ∧ t.map ofReal *ᵥ ξ = ξ := aux_sym_8407
  generalize Module.finrank ℂ ↥(LinearMap.eqLocus (D.pm y).mulVecLin .id ⊓ LinearMap.eqLocus (t.map ofReal).mulVecLin .id) = d
    at β₀ aux_sym_8407 aux_sym_6691 ⊢
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 16 * (n + 1) := ⟨_, rfl⟩
  have n0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have K0 : 16 ≤ K := by linarith
  have K1 : (K : ℂ) ≠ 0 := ofReal_ne_zero.2 (by linarith)
  have c0 : ((32 * (16 * (n + 1)) ^ 2 : ℕ) : ℝ) = 32 * K ^ 2 := by rw [hK]; push_cast; rfl
  obtain ⟨β, hβ⟩ : ∃ β : (Fin d → ℂ) →L[ℂ] aux_sym_3583 D.n ℂ, ∀ a, β ((K : ℂ) • a) = β₀ a := ⟨(K : ℂ)⁻¹ • β₀, fun a => by
    rw [ContinuousLinearMap.smul_apply, map_smul, inv_smul_smul₀ K1]⟩
  have aux_sym_5923 : ∀ ξ, ξ ∈ Set.range β ↔ D.pm y *ᵥ ξ = ξ ∧ t.map ofReal *ᵥ ξ = ξ := fun ξ => Iff.trans
    ⟨fun ⟨a, e⟩ => ⟨(K : ℂ)⁻¹ • a, by rw [← hβ, smul_inv_smul₀ K1, e]⟩, fun ⟨a, e⟩ => ⟨_, (hβ a).trans e⟩⟩ (aux_sym_8407 ξ)
  obtain ⟨R, aux_sym_7579, aux_sym_6736⟩ : ∃ R : (Fin d → ℂ) →+ aux_sym_3583 D.n ℝ, (∀ a, aux_sym_8204 D.L y (R a)) ∧ ∀ a, Lie.aux_sym_6817 D.L y (R a) = β a :=
    ⟨AddMonoidHom.mk' (fun a i => (β a i).re) fun a b => by rw [map_add]; rfl,
      forall_and.1 fun a => aux_eq_lem_3078 (aux_eq_lem_8586 h ((aux_sym_5923 _).1 ⟨a, rfl⟩).1)⟩
  have xj : ∀ {a b}, Lie.aux_sym_6817 D.L y a = Lie.aux_sym_6817 D.L y b → a = b := fun {a b} e => by rw [← aux_eq_lem_8471 y a, e, aux_eq_lem_8471]
  have aux_sym_7689 : ∀ a, ‖a‖ ^ 2 ≤ 2 * K ^ 2 * N (R a) ^ 2 ∧ 16 * N (R a) ≤ ‖a‖ := fun a => by
    obtain ⟨a, rfl⟩ : ∃ a', a = (K : ℂ) • a' := ⟨_, (smul_inv_smul₀ K1 a).symm⟩
    obtain ⟨p, q⟩ := aux_sym_6691 a
    rw [← hβ, ← aux_sym_6736, m.aux_sym_6817 h (aux_sym_7579 _)] at p q
    rw [norm_smul, Complex.norm_of_nonneg (by linarith)]
    have l : 128 * (D.n : ℝ) ≤ K ^ 2 := by nlinarith [(Nat.cast_le (α := ℝ)).2 hn]
    exact ⟨by nlinarith [mul_le_mul_of_nonneg_left p (sq_nonneg K)],
      aux_le_lem_7644 (by nlinarith [mul_le_mul_of_nonneg_right l (sq_nonneg ‖a‖)])⟩
  have aux_sym_4211 : ∀ a ∈ Metric.ball 0 1, N (R a) ≤ 1 / 4 := fun a ha => by linarith [(aux_sym_7689 a).2, mem_ball_zero_iff.1 ha]
  refine ⟨β, fun a => aux_sym_4184 D.L y (R a), aux_sym_5923, fun a ha => ?_, ⟨by rw [map_zero]; exact (aux_lem_11511 h).2.symm, fun x hx l => ?_⟩,
    fun a ha => ?_⟩
  · obtain ⟨k, d1⟩ := m.aux_sym_10448 h (aux_sym_7579 a) (aux_sym_4211 a ha)
    have hx := (aux_lem_22097 hy k).1
    have e := aux_eq_lem_13996 r.1.2 ty k
    rw [xj ((aux_eq_lem_5788 r.1.2 ty).symm.trans ((aux_sym_6736 a).symm ▸ ((aux_sym_5923 _).1 ⟨a, rfl⟩).2))] at e
    refine ⟨⟨hx, (aux_iff_lem_883 k).2 e⟩, (aux_eq_lem_4620 h k).trans (aux_sym_6736 a), fun b hb => ?_⟩
    obtain ⟨l1, aux_sym_1247⟩ := m.aux_sym_10973 h (aux_sym_7579 b) (aux_sym_4211 b hb) (aux_sym_7579 a) (aux_sym_4211 a ha)
    obtain ⟨aux_sym_2187, aux_sym_3490⟩ := aux_sym_7689 (b - a)
    obtain ⟨N', m'⟩ := aux_exists_lem_70 (aux_sym_10142 hx)
    have s : N' (y - aux_sym_4184 D.L y (R a)) ≤ 1 := (aux_le_lem_7644 ((m'.sq _).trans (((aux_sym_3546 D y hy).2.2.1 _ hx).2.2.1.symm.trans
      (m.sq _).symm)).le).trans (by linarith)
    have u := (m.aux_sym_158 (aux_sym_4184 D.L y (R a)) (aux_sym_4184 D.L y (R b) - aux_sym_4184 D.L y (R a))).trans (mul_le_mul (pow_le_pow_left₀ (by positivity)
      (show _ ≤ (2 : ℝ) by linarith) 4) (pow_le_pow_left₀ (apply_nonneg _ _) aux_sym_1247 2) (sq_nonneg _) (by positivity))
    have v := (pow_le_pow_left₀ (apply_nonneg _ _) l1 2).trans ((m.sq _).trans_le ((m'.aux_sym_158 y _).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (show _ ≤ (2 : ℝ) by linarith) 4) (sq_nonneg _))))
    rw [← map_sub] at u v
    rw [← m'.sq] at u
    rw [c0, norm_sub_rev, show aux_decl_452 D _ _ = _ from (m'.sq _).symm]
    exact ⟨by nlinarith [mul_le_mul_of_nonneg_left v (sq_nonneg K)],
      by nlinarith [pow_le_pow_left₀ (by positivity) aux_sym_3490 2]⟩
  · obtain ⟨b, k, rfl⟩ := aux_sym_2719 hx.1 hy
    rw [c0, show aux_decl_452 D _ _ = _ from (m.sq _).symm] at l
    have d0 := apply_nonneg N (aux_sym_4184 D.L y b - y)
    have d1 : N (aux_sym_4184 D.L y b - y) ≤ 1 := aux_le_lem_7644 (by nlinarith [mul_le_mul_of_nonneg_right (show 1 ≤ K ^ 2 by nlinarith) (sq_nonneg
      (N (aux_sym_4184 D.L y b - y)))])
    have tb : t *ᵥ b = b := sub_eq_zero.1 (m.z _ (by
      have e := aux_eq_lem_13996 r.1.2 ty k
      have e' := (aux_iff_lem_883 (z := y) k).1 rfl
      have p : aux_sym_8204 D.L y (t *ᵥ b) := by
        have := congrArg (t *ᵥ ·) (aux_iff_lem_1984.1 k.1)
        simp only [aux_sym_10576.aux_sym_1028 r.1.2, ty, mulVec_neg] at this
        exact aux_iff_lem_1984.2 this
      have a := m.aux_sym_1028 (t *ᵥ b - b) (aux_sym_4184 D.L y b - y)
      rw [show ad D.L ℝ (t *ᵥ b - b) *ᵥ (aux_sym_4184 D.L y b - y) = (-2 : ℝ) • ad D.L ℝ (t *ᵥ b - b) *ᵥ y by
        simp only [hx.2, aux_sym_6328, sub_mulVec, mulVec_sub, add_mulVec, one_mulVec] at e e' ⊢
        linear_combination (norm := module) e' - e, map_smul_eq_mul, norm_neg, Real.norm_two,
        (m.pp _ (by rw [aux_sym_8204, mulVec_sub, p, k.1, neg_sub_neg, neg_sub])).1] at a
      nlinarith [apply_nonneg N (t *ᵥ b - b)]))
    obtain ⟨a, e⟩ := (aux_sym_5923 _).2 ⟨aux_eq_lem_6000 (aux_eq_lem_15311 k.1), by rw [aux_eq_lem_5788 r.1.2 ty, tb]⟩
    obtain rfl := xj ((aux_sym_6736 a).trans e)
    refine ⟨a, mem_ball_zero_iff.2 (lt_of_pow_lt_pow_left₀ 2 zero_le_one ((aux_sym_7689 a).1.trans_lt ?_)), rfl⟩
    nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (apply_nonneg _ _) (m.aux_sym_2926 h k).2 2) (sq_nonneg K),
      mul_nonneg (sq_nonneg K) (sq_nonneg (N (aux_sym_4184 D.L y (R a) - y)))]
  · have e := aux_eq_lem_13996 (aux_lem_19859 h.1) aux_eq_lem_13542 (m.aux_sym_10448 h (aux_sym_7579 a) (aux_sym_4211 a ha)).1
    rw [aux_sym_7579 a, ← map_neg] at e
    exact ((aux_iff_lem_883 (m.aux_sym_10448 h (aux_sym_7579 _) (aux_sym_4211 _ (by simpa using ha))).1).2 e).symm⟩
end aux_sym_6671.aux_sym_9159
