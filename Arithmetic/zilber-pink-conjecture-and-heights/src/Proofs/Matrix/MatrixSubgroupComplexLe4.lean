import Proofs.Matrix.MatrixSubgroupComplex11
import Proofs.Matrix.MatrixDetSubmodule59
set_option autoImplicit false
noncomputable section

namespace aux_sym_6671.aux_sym_6966.Q
open Matrix Complex Filter Topology Asymptotics Metric aux_sym_6671.aux_sym_10278
open aux_sym_7836 (aux_sym_83)
open W (aux_decl_190)
open aux_sym_6671.aux_sym_10665 (aux_sym_364 aux_sym_6806 aux_decl_156 auxDef_10560)
open aux_sym_6671.aux_sym_10665.P (aux_sym_10006 aux_sym_10662 aux_sym_324 aux_sym_9938 mem_of_complex_lem_2 aux_sym_4150 continuous_lem_21)
open Z.aux_sym_9554 (aux_decl_416)
variable {D : AuxStruct54} {x y : aux_sym_3583 D.n ℝ} {c c' k : ℕ}
attribute [local irreducible] aux_sym_7793 aux_decl_452 aux_sym_10665.aux_decl_156 AuxStruct54.aux_sym_9256

theorem aux_sym_7090 (j : ℕ) : ∃ (m : ℕ) (g : Fin j → ℂ), 0 < m ∧ m ^ 2 ≤ 2 * (j + 1) ∧ ∀ i, ‖g i‖ ≤ 2 * m ∧ ∀ i', i ≠ i' → 1 ≤ ‖g i - g i'‖ := by
  have a := Nat.sqrt_le j
  have b := Nat.lt_succ_sqrt j
  have k : ∀ {u v : ℕ}, u ≠ v → (1 : ℝ) ≤ |(u : ℝ) - v| := fun n => by
    exact_mod_cast Int.one_le_abs (sub_ne_zero.2 (Int.natCast_inj.ne.2 n))
  refine ⟨j.sqrt + 1, fun i => ⟨(i % (j.sqrt + 1) : ℕ), (i / (j.sqrt + 1) : ℕ)⟩, Nat.succ_pos _,
    by nlinarith [sq_nonneg ((j.sqrt : ℤ) - 1)], fun i => ⟨(norm_le_abs_re_add_abs_im _).trans ((add_le_add
      ((Nat.abs_cast _).trans_le (Nat.cast_le.2 (Nat.mod_lt _ (Nat.succ_pos _)).le)) ((Nat.abs_cast _).trans_le
        (Nat.cast_le.2 (Nat.div_le_of_le_mul (i.2.trans b).le)))).trans_eq (two_mul _).symm), fun i' n => ?_⟩⟩
  by_cases e : i.1 % (j.sqrt + 1) = i'.1 % (j.sqrt + 1)
  · exact le_trans (by exact k fun z => n (Fin.ext (Nat.ext_div_mod z e))) (abs_im_le_norm _)
  · exact le_trans (by exact k e) (abs_re_le_norm _)

variable (cn : auxDef_10560) (aux_sym_2468 : aux_sym_8323) (aux_sym_1771 : aux_sym_298.auxDef_11976) (N : AuxStruct196 c D)
include cn aux_sym_2468 aux_sym_1771 N
theorem aux_decl_466 {β : (Fin (aux_decl_190 D) → ℂ) →L[ℂ] aux_sym_3583 D.n ℂ} {χ} (hy : y ∈ D.X) (h : aux_sym_10278.AuxStruct76 c' D 1 y β χ) {F : aux_sym_3583 D.n ℝ → ℂ} (m : F ∈ D.aux_sym_4913)
    {B : ℝ} (b : ∀ x ∈ D.X, W.aux_sym_2804 D (k + 1) F x ≤ B) (o : aux_sym_83 D F y (k + 1)) {a : Fin (aux_decl_190 D) → ℂ} (ha : ‖a‖ < 1) :
    W.aux_sym_2804 D (k + 1) F (χ a) ≤ B * (2 ^ c * ‖a‖) ^ (k + 1) := by
  obtain ⟨ch, -⟩ := aux_sym_1771 D
  obtain ⟨_, _, g, -⟩ := (cn D).2.2.2.2
  obtain ⟨G, mG, h_step_37178⟩ : ∃ G ∈ aux_sym_10006 D, ∀ x, G x = D.aux_sym_9256 (aux_sym_6806 D y) x ^ (k + 1) / √(aux_decl_156 D y ^ (k + 1)) :=
    ⟨_, (aux_sym_10006 D).smul_mem ((aux_sym_10006 D).pow_mem (mem_of_complex_lem_2 cn _) _) _, fun _ => inv_mul_eq_div _ _⟩
  obtain ⟨φ, d, e⟩ := ((aux_sym_2468 D y hy).1 _).1 ((aux_sym_10006 D).mul_mem m mG).1
  have aux_sym_1718 := fun a q => (h.pt a q).1.1
  have dl : ∀ a ∈ ball 0 1, aux_decl_452 D y (χ a) ≤ ‖a‖ ^ 2 := fun a q => by
    simpa only [h.aux_sym_1139.1, zero_sub, norm_neg] using ((h.pt 0 (mem_ball_self one_pos)).2.2 a q).2
  have aux_sym_10648 : ∀ x ∈ D.X, W.aux_sym_2804 D (k + 1) F x = ‖F x * G x‖ * √(aux_sym_7793 D x y ^ (k + 1)) := fun x q => by
    have := (norm_ne_zero_lem_16 (k := k + 1) cn aux_sym_2468 (one_mem _) q hy).2
    rw [inv_one, aux_sym_324, aux_decl_176, show aux_sym_364 D 1 = 1 from Matrix.map_one _ Int.cast_zero Int.cast_one, mul_one] at this
    rw [← this, h_step_37178, ← mul_assoc, ← norm_mul, mul_assoc, div_mul_div_cancel₀ (ofReal_ne_zero.2
      (Real.sqrt_pos.2 (pow_pos (g y hy).1 _)).ne'), div_self (pow_ne_zero _ ((aux_sym_2468 D y hy).2.2.1 x q).2.1), mul_one, W.aux_sym_2804]
  obtain ⟨s, s0, hs⟩ := aux_sym_298.aux_sym_3719.norm_le_lem_68 (aux_lem_24119 hy)
  have aux_sym_3143 : (fun a => χ a - y) =O[𝓝 0] fun a : Fin (aux_decl_190 D) → ℂ => a - 0 := .of_bound √s⁻¹
    (mem_of_superset (ball_mem_nhds 0 one_pos) fun a q => (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 (by
      rw [mul_pow, Real.sq_sqrt (by positivity), sub_zero, le_inv_mul_iff₀ s0]; exact (hs _).trans (aux_eq_lem_15947.symm.trans_le (dl a q))))
  have aux_sym_1772 := (IsBigO.comp_tendsto (aux_lem_136 o (aux_sym_210 (continuous_lem_21 ch mG.1 y hy))) (tendsto_nhdsWithin_iff.2
    ⟨tendsto_sub_nhds_zero_iff.1 (aux_sym_3143.trans_tendsto (tendsto_sub_nhds_zero_iff.2 tendsto_id)),
      mem_of_superset (ball_mem_nhds 0 one_pos) aux_sym_1718⟩)).trans (aux_sym_3143.norm_norm.pow (k + 1))
  have z : F (χ 0) * G (χ 0) = 0 := aux_sym_1772.eq_zero_imp.self_of_nhds (by simp)
  have := dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO (f := fun a => F (χ a) * G (χ a)) (n := k) (R₂ := B * (2 ^ c) ^ (k + 1))
    ((d.comp β.differentiableOn fun a q => ⟨_, aux_sym_1718 a q, (h.pt a q).2.1⟩).congr fun a q =>
      (e _ (aux_sym_1718 a q)).trans (congrArg φ (h.pt a q).2.1)) (fun a q => by
      have r := N _ (aux_sym_1718 a q) y hy
      rw [z, mem_closedBall_zero_iff]
      refine (le_mul_of_one_le_right (norm_nonneg _) ((one_le_pow₀ (n := k + 1) (r.2.2.1.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (add_nonneg zero_le_one (aux_le_lem_8057 hy)) (show _ ≤ 2 by
          linarith [dl a q, pow_le_one₀ (n := 2) (norm_nonneg a) (mem_ball_zero_iff.1 q).le]) c) r.1.le))).trans
        ((mul_pow _ _ _).trans_le (mul_le_mul_of_nonneg_right (aux_le_lem_1472 r.1.le (N.aux_lem_507 (aux_sym_1718 a q) hy))
          (by positivity))))).trans ?_
      rw [← mul_assoc, ← aux_sym_10648 _ (aux_sym_1718 a q)]
      exact mul_le_mul_of_nonneg_right (b _ (aux_sym_1718 a q)) (by positivity))
    (by
      simp only [z, sub_zero (_ : ℂ)]
      exact aux_sym_1772.trans_isLittleO ((isLittleO_pow_pow k.lt_succ_self).comp_tendsto (tendsto_norm_sub_self 0)))
    (mem_ball_zero_iff.2 ha)
  have q := aux_sym_1718 a (mem_ball_zero_iff.2 ha)
  rw [z, dist_zero_right, dist_zero_right, div_one, mul_assoc, ← mul_pow] at this
  exact (aux_sym_10648 _ q).trans_le ((mul_le_of_le_one_right (norm_nonneg _) (Real.sqrt_le_one.2
    (pow_le_one₀ (N _ q y hy).1.le (N.aux_lem_507 q hy)))).trans this)

theorem aux_decl_431 (c0 : 0 < c) (T : aux_sym_5232 c' D) (c1 : 0 < c') {Γ : Subgroup (aux_sym_5527 D.n)} (le : Γ ≤ D.aux_sym_5807 3) {ι : Type} [Fintype ι]
    {P : ι → aux_sym_3583 D.n ℝ} (hP : ∀ i, P i ∈ D.X) {δ : ℝ} (d0 : 0 < δ) (d1 : δ ≤ 1)
    (sep : ∀ i j, ∀ γ ∈ Γ, aux_decl_452 D (P i) (aux_sym_47 γ (P j)) < δ → i = j ∧ γ = 1) (aux_sym_5336 : c * c' * 2 ≤ k)
    (aux_sym_5555 : 2 * (c' * 2 ^ c') * c' ≤ (k / 4 : ℕ) * δ) : ∃ f : ι → aux_sym_3583 D.n ℝ → ℂ, (∀ i, aux_sym_2639.complexDef_150 D Γ k (f i)) ∧ ∀ a : ι → ℂ,
      (∀ x ∈ D.X, W.aux_sym_2804 D k (fun x => ∑ i, a i * f i x) x ≤ ‖a‖ * (c' * 2 ^ c')) ∧
        ∀ i, ‖a i‖ ≤ W.aux_sym_2804 D k (fun x => ∑ i, a i * f i x) (P i) + ‖a‖ / 2 := by
  classical
  obtain ⟨_, _, g, -⟩ := (cn D).2.2.2.2
  replace T := fun R k s x a b c => T (ι × Γ) (fun q => aux_sym_47 q.2.1⁻¹ (P q.1)) δ R k s x a d0 d1 b c fun q =>
    ⟨aux_sym_9938 (aux_decl_416 (inv_mem (le q.2.2))) (hP _), fun q' n => not_lt.1 fun l => by
      rw [← aux_eq_lem_4767 cn (aux_decl_416 (le q.2.2)), ← aux_sym_10662, ← aux_sym_10662, mul_inv_cancel, aux_sym_324] at l
      obtain ⟨a, b⟩ := sep _ _ _ (mul_mem q.2.2 (inv_mem q'.2.2)) l
      exact n (Prod.ext a (Subtype.ext (mul_inv_eq_one.1 b)))⟩
  have c2 : (1 : ℝ) ≤ c' := Nat.one_le_cast.2 c1
  have aux_sym_10729 := one_le_mul_of_one_le_of_one_le c2 (one_le_pow₀ (n := c') one_le_two)
  have aux_sym_5653 : c' ≤ k := le_trans (by nlinarith) aux_sym_5336
  have aux_sym_6691 : c' * (1 + 1 / (k * δ)) ^ c' ≤ c' * 2 ^ c' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by
    linarith [div_le_one_of_le₀ ((one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le one_le_two aux_sym_10729) c2).trans
      (aux_sym_5555.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (k.div_le_self 4)) d0.le))) (by positivity)]) _) (by positivity)
  refine ⟨_, fun i => aux_sym_5695 cn aux_sym_2468 aux_sym_1771 N c0 le (hP i) aux_sym_5336 ((summable_of_sum_le (fun _ => Real.sqrt_nonneg _) fun s =>
    T 0 (c' * 2) s _ aux_sym_4150 le_rfl (by omega) fun _ _ => aux_le_lem_8057 aux_sym_4150).prod_factor i), fun a => ?_⟩
  let t := fun x (q : ι × Γ) => a q.1 * aux_decl_176 k (P q.1) q.2.1 x * (√(aux_decl_156 D x ^ k) : ℝ)
  have aux_sym_4826 : ∀ x ∈ D.X, ∀ q, ‖t x q‖ = ‖a q.1‖ * √(aux_sym_7793 D x (aux_sym_47 q.2.1⁻¹ (P q.1)) ^ k) := fun x m q => by
    rw [← (norm_ne_zero_lem_16 cn aux_sym_2468 (le q.2.2) m (hP _)).2, norm_mul, norm_mul, norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_assoc]
  have aux_sym_3823 : ∀ x ∈ D.X, ∀ (R : ℝ) (s : Finset (ι × Γ)), 0 ≤ R → (∀ q ∈ s, R ≤ aux_decl_452 D x (aux_sym_47 q.2.1⁻¹ (P q.1))) →
      ∑ q ∈ s, ‖t x q‖ ≤ ‖a‖ * (c' * 2 ^ c' / (1 + R / c') ^ (k / 4)) := fun x m R s r l =>
    (Finset.sum_le_sum fun q _ => (aux_sym_4826 x m q).trans_le (mul_le_mul_of_nonneg_right (norm_le_pi_norm a _)
      (Real.sqrt_nonneg _))).trans ((Finset.mul_sum _ _ _).symm.trans_le (mul_le_mul_of_nonneg_left ((T R k s x m r aux_sym_5653 l).trans
        (div_le_div_of_nonneg_right aux_sym_6691 (by positivity))) (norm_nonneg _)))
  have hs : ∀ x ∈ D.X, ∃ S, HasSum (t x) S ∧ W.aux_sym_2804 D k (fun x => ∑ i, a i * ∑' γ : Γ, aux_decl_176 k (P i) γ.1 x) x = ‖S‖ := fun x m => by
    have := Summable.of_norm (summable_of_sum_le (fun _ => norm_nonneg _) fun s => aux_sym_3823 x m 0 s le_rfl fun _ _ => aux_le_lem_8057 m)
    refine ⟨_, this.hasSum, ?_⟩
    rw [this.tsum_prod, tsum_fintype]
    simp only [t, tsum_mul_right, tsum_mul_left, ← Finset.sum_mul, norm_mul, norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), W.aux_sym_2804]
  refine ⟨fun x m => ?_, fun i => ?_⟩
  · obtain ⟨S, h, e⟩ := hs x m
    exact e.trans_le (aux_sym_5 h fun s => (aux_sym_3823 x m 0 s le_rfl fun _ _ => aux_le_lem_8057 m).trans_eq (by simp))
  obtain ⟨S, h, e⟩ := hs _ (hP i)
  have r1 : ‖t (P i) (i, 1)‖ = ‖a i‖ := by
    have := (N _ (hP i) _ (hP i)).2.2.1
    rw [aux_eq_zero_lem_2058, add_zero, one_pow, mul_one] at this
    rw [aux_sym_4826 _ (hP i), OneMemClass.coe_one, inv_one, aux_sym_324, (N.aux_lem_507 (hP i) (hP i)).antisymm this, one_pow, Real.sqrt_one, mul_one]
  have := aux_sym_5 (B := ‖a‖ / 2) (hasSum_ite_sub_hasSum h (i, 1)) fun s => by
    rw [← Finset.sum_erase (a := (i, 1)) _ (by simp), Finset.sum_congr rfl fun q m => congrArg norm (if_neg (Finset.ne_of_mem_erase m))]
    refine (aux_sym_3823 _ (hP i) δ _ d0.le fun q m => not_lt.1 fun l => ?_).trans ((mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)).trans_eq
      (mul_one_div _ _))
    · obtain ⟨a, b⟩ := sep _ _ _ (inv_mem q.2.2) l
      exact Finset.ne_of_mem_erase m (Prod.ext a.symm (Subtype.ext (inv_eq_one.1 b)))
    · rw [div_le_div_iff₀ (by positivity) two_pos, one_mul]
      refine le_trans ?_ (one_add_mul_le_pow (le_trans (by norm_num) (div_nonneg d0.le c'.cast_nonneg)) _)
      linarith [(le_div_iff₀ (by positivity : (0 : ℝ) < c')).2 aux_sym_5555, mul_div_assoc ((k / 4 : ℕ) : ℝ) δ c']
  rw [e, ← r1]
  linarith [norm_sub_norm_le (t (P i) (i, 1)) S, norm_sub_rev S (t (P i) (i, 1))]

omit N in
theorem aux_sym_7967 (nu : AuxNs1720) (ta : auxDef_7120) (aux_sym_6458 : auxDef_11313) : complexDef_426 := fun n => by
  classical
  obtain ⟨c₀, p0, nu⟩ := nu n
  obtain ⟨c₁, p1, aux_sym_6458⟩ := aux_sym_6458 n
  obtain ⟨c₂, p2, ta⟩ := aux_sym_4070 ta n
  obtain ⟨H, hH⟩ : ∃ H : ℕ, H = 2 ^ c₀ * (c₂ * 2 ^ c₂) := ⟨_, rfl⟩
  refine ⟨4 * (256 * H ^ 3 * c₂ * c₁) + c₀ * c₂ * 2 + 2, fun D Γ M Z Ξ l lv aux_sym_3399 j k hk => ?_⟩
  have N : AuxStruct196 c₀ D := fun x a y b => let ⟨u1, aux_sym_8753, aux_sym_10939, u4, _⟩ := nu D l x a y b
    ⟨u1, aux_sym_8753, aux_sym_10939, ((aux_sym_2468 D y b).2.2.1 x a).2.2.1, u4⟩
  have aux_sym_1718 := fun y : Ξ => (aux_sym_3399 y y.2).1
  have : ∀ y : Ξ, ∃ β χ, aux_sym_10278.AuxStruct76 c₁ D 1 y.1 (d := aux_decl_190 D) β χ := fun y => by
    obtain ⟨d, -, e, h⟩ := aux_sym_6458 D l 1 y ⟨⟨⟨by simp, by simp⟩, fun y q => by rwa [one_mulVec]⟩, mul_one _, one_mulVec _, aux_sym_1718 y⟩
    obtain rfl := e rfl
    exact h
  choose β χ ch using this
  obtain ⟨m, g, m0, m1, hg⟩ := aux_sym_7090 j
  have aux_sym_5270 : (4 * (256 * H ^ 3 * c₂ * c₁) + c₀ * c₂ * 2) * ((Z + 2) ^ 2 * (j + 1)) ≤ k := by
    rw [pow_add, mul_assoc] at hk
    exact (Nat.mul_le_mul_right _ (Nat.lt_pow_self (by omega)).le).trans hk
  have aux_sym_5336 : c₀ * c₂ * 2 ≤ k := (le_add_self.trans (Nat.le_mul_of_pos_right _ (by positivity))).trans aux_sym_5270
  have aux_sym_5555 : 256 * H ^ 3 * c₂ * c₁ * ((Z + 2) ^ 2 * (j + 1)) ≤ k / 4 := (Nat.le_div_iff_mul_le four_pos).2
    (le_trans (le_of_eq_of_le (by ring) (Nat.mul_le_mul_right _ le_self_add)) aux_sym_5270)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one.2 (lt_of_lt_of_le (by positivity) aux_sym_5336)
  have c1 : (1 : ℝ) ≤ c₁ := Nat.one_le_cast.2 p1
  have aux_sym_1112 : (1 : ℝ) ≤ m := Nat.one_le_cast.2 m0
  have A1 := one_le_pow₀ (n := c₀) (one_le_two (α := ℝ))
  have aux_sym_10729 := one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 p2) (one_le_pow₀ (n := c₂) (one_le_two (α := ℝ)))
  replace hH : (H : ℝ) = 2 ^ c₀ * (c₂ * 2 ^ c₂) := by exact_mod_cast hH
  have aux_sym_8455 : (0 : ℝ) ≤ Z := Z.cast_nonneg
  obtain ⟨ε, ε0, h_step_52731⟩ : ∃ ε : ℝ, 0 < ε ∧ 4 * H * (Z + 2) * ε = 1 := ⟨_, by rw [hH]; positivity, mul_inv_cancel₀ (by rw [hH]; positivity)⟩
  have h1 : H * ε * (Z + 2) = 1 / 4 := by linarith
  have h2 : 2 ^ c₀ * ε ≤ H * ε := mul_le_mul_of_nonneg_right (hH ▸ le_mul_of_one_le_right (by positivity) aux_sym_10729) ε0.le
  have h3 := le_mul_of_one_le_left ε0.le A1
  have h4 : H * ε ≤ 1 / 8 := by nlinarith
  let a : (Fin (aux_decl_190 D) → Fin j) → Fin (aux_decl_190 D) → ℂ := fun I l => (ε / (2 * m) : ℝ) • g (I l)
  have a1 : ∀ I, ‖a I‖ ≤ ε := fun I => (pi_norm_le_iff_of_nonneg ε0.le).2 fun l => (norm_smul _ _).trans_le (by
    rw [Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (hg _).1 ε0.le)
  have a2 := fun I => mem_ball_zero_iff.2 ((a1 I).trans_lt (show ε < 1 by linarith))
  have aux_sym_861 := fun y I => ((ch y).pt _ (a2 I)).1.1
  have dl : ∀ y I, aux_decl_452 D y.1 (χ y (a I)) ≤ ε ^ 2 := fun y I => le_trans (by simpa only [(ch y).aux_sym_1139.1, zero_sub, norm_neg] using
    (((ch y).pt 0 (mem_ball_self one_pos)).2.2 _ (a2 I)).2) (pow_le_pow_left₀ (norm_nonneg _) (a1 I) 2)
  have d1 : (ε / (2 * m)) ^ 2 / c₁ ≤ ε ^ 2 := (div_le_self (by positivity) c1).trans
    (pow_le_pow_left₀ (by positivity) (div_le_self ε0.le (by linarith)) 2)
  have e1 : ε ^ 2 ≤ 1 := pow_le_one₀ ε0.le (by linarith)
  let e := (Fintype.equivFinOfCardEq (α := Ξ × (Fin (aux_decl_190 D) → Fin j)) (n := Ξ.card * j ^ aux_sym_3558 D.L D.y₀) (by simp)).symm
  obtain ⟨f, aux_sym_4243, hf⟩ := aux_decl_431 cn aux_sym_2468 aux_sym_1771 N p0 (ta D l) p2 lv.2.2.2 (P := fun i => χ (e i).1 (a (e i).2)) (fun _ => aux_sym_861 _ _)
    (by positivity) (d1.trans e1) (fun i i' γ q l => by
      rw [← e.injective.eq_iff]
      generalize e i = u at l ⊢
      generalize e i' = u' at l ⊢
      obtain ⟨⟨y, I⟩, y', I'⟩ := u, u'
      have aux_sym_1524 := aux_decl_416 (lv.2.2.2 q)
      have t1 := N.aux_sym_7890 (z := aux_sym_47 γ y') (aux_sym_1718 y) (aux_sym_861 y I) ((dl y I).trans e1)
      have t2 := N.aux_sym_7890 (z := aux_sym_47 γ y') (aux_sym_861 y I) (aux_sym_9938 aux_sym_1524 (aux_sym_861 y' I')) (l.le.trans (d1.trans e1))
      rw [aux_eq_lem_4767 cn aux_sym_1524, (N _ (aux_sym_1718 y') _ (aux_sym_861 y' I')).2.2.2.1] at t2
      obtain ⟨rfl, z⟩ := (aux_sym_3399 y y.2).2 y' y'.2 γ q (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (aux_eq_lem_15947.symm.trans_le <| show _ ≤ 10 * (H * ε) ^ 2 from
        calc _ ≤ 2 * (1 * 1 * ε ^ 2) + 2 * (2 ^ c₀ * (2 * (1 * ε ^ 2) + 2 * (2 ^ c₀ * ε ^ 2))) := t1.trans (by
              simp only [one_mul]
              gcongr
              exacts [dl y I, t2.trans (by gcongr; exacts [l.le.trans d1, dl y' I'])])
          _ ≤ 2 * (2 ^ c₀ * 2 ^ c₀ * ε ^ 2) + 2 * (2 ^ c₀ * (2 * (2 ^ c₀ * ε ^ 2) + 2 * (2 ^ c₀ * ε ^ 2))) := by gcongr
          _ = 10 * (2 ^ c₀ * ε) ^ 2 := by ring
          _ ≤ _ := by gcongr) aux_sym_8455) (by nlinarith [mul_le_mul h4 (show H * ε * Z ≤ 1 / 4 by linarith) (by positivity) (by norm_num)]))
      obtain rfl := Subtype.ext z
      refine ⟨Prod.ext rfl (funext fun r => by_contra fun n => l.not_ge ?_), rfl⟩
      rw [aux_sym_324, div_le_iff₀' (by positivity)]
      refine le_trans (pow_le_pow_left₀ (by positivity) (le_trans ?_ (norm_le_pi_norm _ r)) 2) (((ch y').pt _ (a2 I)).2.2 _ (a2 I')).1
      rw [Pi.sub_apply, ← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity)]
      exact le_mul_of_one_le_right (by positivity) ((hg _).2 _ n)) aux_sym_5336 (by
      have u1 : (m : ℝ) ^ 2 ≤ 2 * (j + 1) := by exact_mod_cast m1
      have aux_sym_8753 : c₂ * 2 ^ c₂ ≤ (H : ℝ) := hH ▸ le_mul_of_one_le_left (by positivity) A1
      rw [div_pow, div_div, ← mul_div_assoc, le_div_iff₀ (by positivity)]
      calc _ = 8 * (c₂ * 2 ^ c₂) * c₂ * c₁ * m ^ 2 * (1 : ℝ) ^ 2 := by ring
        _ ≤ 8 * H * c₂ * c₁ * (2 * (j + 1)) * (4 * H * (Z + 2) * ε) ^ 2 := by rw [h_step_52731]; gcongr
        _ = (256 * H ^ 3 * c₂ * c₁ * ((Z + 2) ^ 2 * (j + 1)) : ℕ) * ε ^ 2 := by push_cast; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.2 aux_sym_5555) (by positivity))
  refine ⟨f, aux_sym_4243, fun b o => norm_le_zero_iff.1 ?_⟩
  have := (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ ‖b‖ * (1 / 8) + ‖b‖ / 2)).2 fun i => ((hf b).2 i).trans (add_le_add
    ((aux_decl_466 cn aux_sym_2468 aux_sym_1771 N (aux_sym_1718 _) (ch _) (aux_sym_10665.P.aux_sym_5526 _ fun i => (aux_sym_10006 D).smul_mem (aux_sym_4243 i).1 (b i)) (hf b).1 (o _ (e i).1.2)
      (mem_ball_zero_iff.1 (a2 _))).trans ((mul_assoc _ _ _).trans_le (mul_le_mul_of_nonneg_left (le_trans ?_ h4)
        (norm_nonneg _)))) le_rfl)
  · linarith [norm_nonneg b]
  have u := mul_le_mul_of_nonneg_left (a1 (e i).2) (zero_le_one.trans A1)
  exact (mul_le_mul_of_nonneg_left ((pow_le_of_le_one (by positivity) (by linarith) k.succ_ne_zero).trans u)
    (by positivity)).trans_eq (by rw [hH]; ring)

end aux_sym_6671.aux_sym_6966.Q
