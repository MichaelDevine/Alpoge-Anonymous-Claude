import Proofs.Matrix.MatrixDetLinearMapEq19

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_10278.A
open Matrix Complex aux_sym_6671.L
open W (aux_sym_10481 aux_sym_11009)
open aux_sym_10665 (aux_sym_4497 aux_decl_156 aux_sym_6806 auxDef_10560)
open aux_sym_10665.P (aux_sym_4150 aux_sym_8370 aux_eq_lem_1843)
open Z.aux_sym_4567 (aux_eq_lem_13605 aux_eq_lem_9659)

section
variable {n : ℕ} {L L' : MatrixSumStruct n} {g g' h : aux_sym_5046 n ℝ} {a a' : aux_sym_3583 n ℝ} {m : a ∈ aux_sym_8060 L} {m' : a' ∈ aux_sym_8060 L'} (i : Is L L' g g')
  (b : g *ᵥ a ∈ aux_sym_6671.aux_sym_94 L' a')
include i b
lemma Is.aux_sym_5026 (r : aux_sym_4497 ⟨n, L, a, m⟩ h) : aux_sym_4497 ⟨n, L', a', m'⟩ (g * (h * g')) :=
  have j := (i.symm.mul (aux_lem_20006 r)).mul i
  ⟨⟨isUnit_det_of_right_inverse j.e, j.h⟩, fun y hy => by
    rw [← mulVec_mulVec, ← mulVec_mulVec]
    exact i.aux_sym_94 b m (r.2 _ (i.symm.aux_sym_94 (i.aux_decl_16 b m m') m' hy))⟩
lemma Is.aux_decl_187 (r : h ∈ aux_sym_11009 ⟨n, L, a, m⟩) : g * (h * g') ∈ aux_sym_11009 ⟨n, L', a', m'⟩ :=
  (isPreconnected_connectedComponentIn.image (fun h => g * (h * g')) (continuous_const.matrix_mul
    (continuous_id.matrix_mul continuous_const)).continuousOn).subset_connectedComponentIn
    ⟨1, mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨h, r⟩), (congrArg _ (one_mul _)).trans i.e⟩
    (by rintro _ ⟨_, c, rfl⟩; exact i.aux_sym_5026 b (connectedComponentIn_subset {g | aux_sym_4497 ⟨n, L, a, m⟩ g} 1 c)) ⟨h, r, rfl⟩
lemma Is.aux_sym_9828 : ∃ h₀ G G', aux_sym_4497 ⟨n, L', a', m'⟩ h₀ ∧ Is L L' G G' ∧ a' = G *ᵥ a ∧ g = h₀ * G := by
  obtain ⟨h₀, k, r, r', e, z⟩ := aux_eq_lem_9659 (D := ⟨n, L', a', m'⟩) b
  have j : Is L' L' h₀ k := ⟨e, r.1.2⟩
  exact ⟨h₀, _, _, r, i.mul j.symm, by rw [← mulVec_mulVec, ← show h₀ *ᵥ a' = _ from z, j.aux_sym_73], by rw [← mul_assoc, e, one_mul]⟩
lemma Is.aux_sym_4857 (aux_sym_1771 : aux_sym_298.auxDef_11976) {f : aux_sym_3583 n ℝ → ℂ} (k : AuxStruct54.aux_sym_8435 ⟨n, L', a', m'⟩ f) : AuxStruct54.aux_sym_8435 ⟨n, L, a, m⟩ fun x => f (g *ᵥ x) := by
  obtain ⟨h₀, G, G', r, j, e, rfl⟩ := i.aux_sym_9828 (m' := m') b
  simpa only [mulVec_mulVec] using j.aux_sym_5811 (m := m) e (aux_lem_8443 aux_sym_1771 r k)
lemma Is.aux_sym_8271 (aux_sym_1771 : aux_sym_298.auxDef_11976) (f : aux_sym_3583 n ℝ → ℂ) : AuxStruct54.aux_sym_8435 ⟨n, L', a', m'⟩ f ↔ AuxStruct54.aux_sym_8435 ⟨n, L, a, m⟩ fun x => f (g *ᵥ x) :=
  ⟨i.aux_sym_4857 b aux_sym_1771, fun k => by simpa only [i.symm.aux_sym_73] using i.symm.aux_sym_4857 (m := m') (i.aux_decl_16 b m m') aux_sym_1771 k⟩
end

theorem aux_sym_79 (cn : auxDef_10560) (aux_sym_1771 : aux_sym_298.auxDef_11976) : aux_sym_10769 := by
  rintro ⟨n, L, a, m⟩ ⟨n', L', a', m'⟩ g ⟨h1, rfl : n = n', h2, b⟩
  have i : Is L L' g g⁻¹ := ⟨mul_nonsing_inv g ((isUnit_iff_isUnit_det g).1 (mulVec_surjective_iff_isUnit.1 (LinearMap.range_eq_top.1
    (Submodule.eq_top_of_finrank_eq (h1.trans (Module.finrank_fin_fun ℝ).symm))))), h2⟩
  have b' := i.aux_decl_16 b m m'
  refine ⟨Set.InvOn.bijOn (f' := (g⁻¹ *ᵥ ·)) ⟨fun x _ => i.aux_sym_73 x, fun x _ => i.symm.aux_sym_73 x⟩ (fun x => i.aux_sym_94 b m) fun x => i.symm.aux_sym_94 b' m',
    i.aux_sym_8639, i.co, i.aux_sym_8271 b aux_sym_1771, ?_⟩
  obtain ⟨h₀, G, G', r, j, e, eg⟩ := i.aux_sym_9828 (m' := m') b
  have mG : ∀ x ∈ aux_sym_94 L a, G *ᵥ x ∈ aux_sym_94 L' a' := fun x => j.aux_sym_94 (by rw [← e]; exact mem_connectedComponentIn m') m
  have aux_sym_5889 : ∀ x, g *ᵥ x = h₀ *ᵥ G *ᵥ x := fun x => by rw [mulVec_mulVec, ← eg]
  have h_step_41123 : ∀ h x, aux_sym_10170 ⟨n, L', a', m'⟩ (G * h * G') (G *ᵥ x) = aux_sym_10170 ⟨n, L, a, m⟩ h x := fun h x =>
    (congrArg (AuxStruct54.aux_sym_9256 _ · _) (j.aux_lem_29561 h)).trans (j.aux_sym_9256 e _ x)
  have h_step_7263 : ∀ y x, AuxStruct54.aux_sym_9256 ⟨n, L', a', m'⟩ (aux_sym_6806 _ (G *ᵥ y)) (G *ᵥ x) = AuxStruct54.aux_sym_9256 ⟨n, L, a, m⟩ (aux_sym_6806 _ y) x := fun y x =>
    (congrArg (AuxStruct54.aux_sym_9256 _ · _) (j.aux_sym_6806 e y)).trans (j.aux_sym_9256 e _ x)
  have aux_sym_5355 : (fun x => aux_sym_10170 ⟨n, L', a', m'⟩ h₀ (G *ᵥ x)) ∈ AuxStruct54.aux_sym_4913 ⟨n, L, a, m⟩ := by
    have := h_step_41123 (G' * h₀ * G)
    simp only [← mul_assoc, j.e, one_mul] at this
    simp only [mul_assoc, j.e, mul_one] at this
    simp only [this]
    exact aux_sym_10665.P.mem_of_complex_lem_2 cn _
  have aux_sym_8744 : ∀ x ∈ aux_sym_94 L a, ‖aux_sym_10170 ⟨n, L', a', m'⟩ h₀ (G *ᵥ x)‖ ^ 2 * aux_decl_156 ⟨n, L', a', m'⟩ (g *ᵥ x) = aux_decl_156 ⟨n, L, a, m⟩ x :=
    fun x hx => by rw [aux_sym_5889]; exact (aux_eq_lem_15060 r (mG x hx)).trans (congrArg norm (h_step_7263 x x))
  obtain ⟨C, c, s, -⟩ := (cn ⟨n, L, a, m⟩).2.2.2.2
  obtain ⟨_, _, s', -⟩ := (cn ⟨n, L', a', m'⟩).2.2.2.2
  have n0 : ∀ x ∈ aux_sym_94 L a, aux_sym_10170 ⟨n, L', a', m'⟩ h₀ (G *ᵥ x) ≠ 0 := fun x hx z => (s x hx).1.ne (by rw [← aux_sym_8744 x hx, z]; simp)
  refine ⟨_, aux_sym_5355, ⟨?_, 1 + |C|, c, fun x hx => ?_⟩, fun x hx => ⟨aux_sym_8744 x hx, fun y hy => ?_⟩, fun h₁ h aux_sym_8600 => ⟨?_, ?_, fun aux_sym_2058 x hx => ?_⟩⟩
  · simpa only [pow_one, one_div] using aux_sym_10665.P.aux_lem_2751 (f := fun _ => 1) ⟨fun _ => 1, differentiableOn_const 1, fun _ _ => rfl⟩ aux_sym_5355.1 n0 1
  · have p := norm_pos_iff.2 (n0 x hx)
    have q := (s x hx).2.2.2.1
    have o : 1 ≤ (1 + ‖x‖) ^ c := one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg x))
    replace q := q.trans (mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)) ((aux_sym_8744 x hx).symm.trans_le
      (mul_le_of_le_one_right (sq_nonneg _) (s' _ (i.aux_sym_94 b m hx)).2.1)) (s x hx).1.le (by positivity))
    rw [← div_le_iff₀ (pow_pos p 2), one_div, ← inv_pow] at q
    rw [norm_inv]
    nlinarith [sq_nonneg (‖aux_sym_10170 ⟨n, L', a', m'⟩ h₀ (G *ᵥ x)‖⁻¹ - 1), inv_pos.2 p]
  · rw [aux_sym_5889, aux_sym_5889]
    exact (aux_eq_lem_11187 r (mG x hx) (mG y hy)).trans (h_step_7263 y x)
  all_goals
    have e1 : h = g * (h₁ * g⁻¹) := by rw [← mul_assoc, ← show h * g = g * h₁ from aux_sym_8600, mul_assoc, i.e, mul_one]
    have e2 : h₁ = g⁻¹ * (h * g) := by rw [show h * g = g * h₁ from aux_sym_8600, ← mul_assoc, i.e', one_mul]
  · exact ⟨fun k => e2 ▸ i.symm.aux_sym_5026 b' k, fun k => e1 ▸ i.aux_sym_5026 b k⟩
  · exact ⟨fun k => e2 ▸ i.symm.aux_decl_187 b' k, fun k => e1 ▸ i.aux_decl_187 b k⟩
  have r1 := j.aux_sym_5026 (m := m) (m' := m') (mG a (mem_connectedComponentIn m)) (e2 ▸ i.symm.aux_sym_5026 b' aux_sym_2058)
  have t := eq_of_complex_lem_163 r1 (mG x hx) (h₀.map ofReal)
  rw [← mulVec_mulVec, ← mulVec_mulVec, j.aux_sym_73, ← aux_eq_lem_13605, ← mul_assoc G, h_step_41123, ← mul_assoc, ← mul_assoc, ← eg,
    ← show h * g = g * h₁ from aux_sym_8600, eg, mul_assoc, mul_assoc, j.e, mul_one, aux_eq_lem_13605] at t
  rw [aux_sym_5889]
  exact (eq_of_complex_lem_163 r (mG x hx) _).symm.trans t

theorem aux_lem_12616 (cn : auxDef_10560) (aux_sym_1771 : aux_sym_298.auxDef_11976) : aux_sym_8323 := fun D y hy => by
  obtain ⟨g, g', r, r', e, z⟩ := aux_eq_lem_9659 hy
  refine ⟨fun f => ?_, ?_, fun x hx => ⟨aux_eq_lem_9954 x y, fun c => ?_, ?_, fun g a => aux_eq_lem_11187 a hx hy⟩, fun θ x hx => ?_⟩
  · have := Is.aux_sym_8271 (g := 1) (g' := 1) (m := aux_sym_10665.P.aux_sym_283 hy) (m' := D.mem) ⟨one_mul 1, by simp⟩ (by rwa [one_mulVec]) aux_sym_1771 f
    simp only [one_mulVec] at this
    rw [complexDerivDef_8, ← aux_eq_lem_1843 hy]
    exact this
  · have k := aux_eq_lem_11187 r aux_sym_4150 aux_sym_4150
    have k' := congrArg ofReal (aux_eq_lem_15060 r aux_sym_4150)
    rw [z, aux_eq_lem_10140 cn aux_sym_4150, mul_assoc, star_def, mul_conj'] at k
    rw [z, show aux_decl_156 D D.y₀ = 1 from (congrArg norm (aux_eq_lem_10140 cn aux_sym_4150)).trans norm_one, ofReal_mul, ofReal_pow, ofReal_one] at k'
    exact (eq_inv_of_mul_eq_one_left k).trans (eq_inv_of_mul_eq_one_right k').symm
  · have k := aux_eq_lem_11187 r (r'.2 x hx) aux_sym_4150
    rw [z, mulVec_mulVec, e, one_mulVec, c, zero_mul, zero_mul, aux_eq_lem_10140 cn (r'.2 x hx)] at k
    exact zero_ne_one k
  · have k : ∀ x y, aux_decl_452 D y x = -((x - y) ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ (x - y)) + 2 * ((ad D.L ℝ y *ᵥ x) ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ ad D.L ℝ y *ᵥ x) :=
      fun x y => by
      rw [show ad D.L ℝ y *ᵥ x = ad D.L ℝ y *ᵥ (x - y) by rw [mulVec_sub, aux_sym_6513, sub_zero], aux_eq_lem_8861, aux_decl_452, aux_sym_8639, AuxStruct54.aux_sym_6532, neg_mulVec,
        ← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, mulVec_add, mulVec_smul, dotProduct_neg,
        dotProduct_add, dotProduct_smul, smul_eq_mul]
      ring
    rw [k, k, aux_eq_lem_10312 y x, ← neg_sub x y]
    simp only [mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg]
  have a : aux_sym_4497 D (NormedSpace.exp (θ • ad D.L ℝ y)) := aux_sym_8511 θ y ▸ exp_mem_lem_10 D _
  have c : (NormedSpace.exp (θ • ad D.L ℝ y)).map ofReal = NormedSpace.exp ((θ : ℂ) • D.aux_sym_905 y) := by
    rw [N.MatrixSubmoduleNs11.aux_lem_23175, AuxStruct54.aux_sym_905, complex_eq_lem_106]
    exact congrArg _ (Matrix.ext fun _ _ => ofReal_mul _ _)
  have f : NormedSpace.exp (θ • ad D.L ℝ y) *ᵥ y = y := funext fun j => ofReal_injective (congrFun (show aux_sym_135 _ = aux_sym_135 y by
    rw [eq_of_matrix_lem_759, c, exp_eq_lem_94 (a := 0) (by rw [smul_mulVec, AuxStruct54.aux_sym_905, aux_sym_6513, smul_zero, zero_smul]), exp_zero, one_smul]) j)
  have := (aux_lem_20006 a).co (m := D.mem) (m' := D.mem) y x
  rw [f, c] at this
  refine this.trans (exp_eq_lem_94 ?_)
  rw [smul_mulVec, show D.aux_sym_905 y *ᵥ D.co y x = _ from N.MatrixDetNs5.aux_eq_lem_7965 (N.MatrixDetNs5.aux_sym_8728 hy) (((aux_lem_6194 D).1 y hy).2 x hx).1, smul_smul, mul_neg]

end aux_sym_6671.aux_sym_10278.A
