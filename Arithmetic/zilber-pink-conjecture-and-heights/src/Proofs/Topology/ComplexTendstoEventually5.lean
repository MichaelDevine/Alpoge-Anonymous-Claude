import Mathlib
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace AuxNs383.aux_sym_4958
open Filter Topology

variable {G X : Type} [Group G] [MulAction G X] (h : X → X → ℂ) (j : G → X → ℂ) (n : X → ℝ)
def aux_sym_7793 (x y : X) : ℝ := ‖h x y‖ / (n x * n y)
structure AuxNs106 : Prop where
  pos : ∀ x, 0 < n x
  aux_sym_7843 : ∀ γ δ x, j (γ * δ) x = j γ (δ • x) * j δ x
  aux_sym_9867 : ∀ γ x, n (γ • x) * ‖j γ x‖ = n x
  diag : ∀ x, h x x = (n x * n x : ℝ)
  one : ∀ x y, x ≠ y → 1 < aux_sym_7793 h n x y
  aux_sym_9805 : ∃ (C : ℝ) (c : ℕ), ∀ (γ : G) x y, aux_sym_7793 h n (γ • y) y ≤ C * (aux_sym_7793 h n x y * aux_sym_7793 h n (γ • x) y) ^ c
  sum : ∀ y, ∃ m : ℕ, Summable fun γ : G => (aux_sym_7793 h n (γ • y) y)⁻¹ ^ m
def term (k : ℕ) (y x : X) (γ : G) : ℂ := (h (γ • x) y * j γ x)⁻¹ ^ k
def aux_sym_5695 (k : ℕ) (y x : X) : ℂ := ∑' γ, term h j k y x γ

variable {h j n} (K : AuxNs106 h j n)
include K
theorem AuxNs106.aux_sym_9316 (γ : G) (x : X) : j γ x ≠ 0 := fun e => (K.pos x).ne' (by rw [← K.aux_sym_9867 γ x, e, norm_zero, mul_zero])
theorem AuxNs106.self (x : X) : aux_sym_7793 h n x x = 1 := by
  have := mul_pos (K.pos x) (K.pos x)
  rw [aux_sym_7793, K.diag, Complex.norm_real, Real.norm_of_nonneg this.le, div_self this.ne']
theorem AuxNs106.aux_decl_218 (x y : X) : 1 ≤ aux_sym_7793 h n x y := by
  by_cases e : x = y
  · rw [e, K.self]
  · exact (K.one x y e).le
theorem AuxNs106.aux_sym_8036 (x y : X) : h x y ≠ 0 := fun e => by
  have := K.aux_decl_218 x y
  rw [aux_sym_7793, e, norm_zero, zero_div] at this
  exact absurd this (by norm_num)
theorem AuxNs106.norm_lem_20 (k : ℕ) (y x : X) (γ : G) :
    ‖term h j k y x γ‖ * (n x * n y) ^ k = (aux_sym_7793 h n (γ • x) y)⁻¹ ^ k := by
  have h1 := norm_pos_iff.2 (K.aux_sym_9316 γ x)
  have h2 := norm_pos_iff.2 (K.aux_sym_8036 (γ • x) y)
  rw [term, norm_pow, ← mul_pow, norm_inv, norm_mul, aux_sym_7793, inv_div, ← K.aux_sym_9867 γ x]
  congr 1
  field_simp
theorem AuxNs106.aux_decl_3 (k : ℕ) (y x : X) (δ : G) : aux_sym_5695 h j k y (δ • x) = j δ x ^ k * aux_sym_5695 h j k y x := by
  rw [aux_sym_5695, aux_sym_5695, ← tsum_mul_left, ← (Equiv.mulRight δ).tsum_eq fun γ => j δ x ^ k * term h j k y x γ]
  refine tsum_congr fun γ => ?_
  have := K.aux_sym_9316 δ x
  rw [Equiv.coe_mulRight, term, term, ← mul_pow, K.aux_sym_7843, mul_smul, ← mul_assoc, mul_inv _ (j δ x), mul_comm (j δ x),
    inv_mul_cancel_right₀ this]
theorem AuxNs106.aux_le_lem_3714 (y : X) : ∃ (m : ℕ) (u : G → ℝ), Summable u ∧ ∀ (γ : G) x,
    (aux_sym_7793 h n x y * aux_sym_7793 h n (γ • x) y)⁻¹ ^ m ≤ u γ := by
  obtain ⟨C, c, hC⟩ := K.aux_sym_9805
  obtain ⟨m, hm⟩ := K.sum y
  refine ⟨c * m, _, hm.mul_left (C ^ m), fun γ x => ?_⟩
  have h1 := K.aux_decl_218 (γ • y) y
  have h2 := mul_pos (one_pos.trans_le (K.aux_decl_218 x y)) (one_pos.trans_le (K.aux_decl_218 (γ • x) y))
  rw [pow_mul, ← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ m
  rw [inv_pow, ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by linarith), one_mul]
  exact hC γ x y
theorem AuxNs106.aux_sym_6532 (y : X) : ∃ m : ℕ, ∀ R : ℝ, ∃ u : G → ℝ, Summable u ∧ ∀ k, m ≤ k → ∀ x, aux_sym_7793 h n x y ≤ R → ∀ γ,
    ‖term h j k y x γ‖ * (n x * n y) ^ k ≤ u γ := by
  obtain ⟨m, u, hu, h1⟩ := K.aux_le_lem_3714 y
  refine ⟨m, fun R => ⟨_, hu.mul_left (R ^ m), fun k hk x hx γ => ?_⟩⟩
  have a1 := K.aux_decl_218 x y
  have a2 := K.aux_decl_218 (γ • x) y
  rw [K.norm_lem_20]
  refine (pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ a2) hk).trans
    (le_trans ?_ (mul_le_mul (pow_le_pow_left₀ (by positivity) hx m) (h1 γ x) (by positivity)
      (pow_nonneg (by linarith) m)))
  rw [← mul_pow, mul_inv, mul_inv_cancel_left₀ (by linarith)]
theorem AuxNs106.aux_decl_379 (y : X) : ∃ m : ℕ, ∀ k, m ≤ k → ∃ B : ℝ, ∀ x, ‖aux_sym_5695 h j k y x‖ * n x ^ k ≤ B := by
  obtain ⟨m, u, hu, h1⟩ := K.aux_le_lem_3714 y
  refine ⟨2 * m, fun k hk => ⟨(∑' γ, 2 ^ m * u γ) / n y ^ k, fun x => ?_⟩⟩
  have aux_sym_1749 : BddBelow (Set.range fun γ : G => aux_sym_7793 h n (γ • x) y) := ⟨1, Set.forall_mem_range.2 fun γ => K.aux_decl_218 _ _⟩
  obtain ⟨_, ⟨δ, rfl⟩, hδ⟩ := Real.lt_sInf_add_pos (Set.range_nonempty fun γ : G => aux_sym_7793 h n (γ • x) y) one_pos
  have p1 := K.pos (δ • x)
  have p2 := K.pos y
  have h2 : ∀ γ, ‖term h j k y (δ • x) γ * ((n (δ • x) * n y) ^ k : ℝ)‖ ≤ 2 ^ m * u γ := fun γ => by
    have a1 := K.aux_decl_218 (δ • x) y
    have a2 := K.aux_decl_218 (γ • δ • x) y
    have a3 := csInf_le aux_sym_1749 ⟨γ * δ, rfl⟩
    simp only [mul_smul] at a3 hδ
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), K.norm_lem_20]
    refine (pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ a2) hk).trans
      (le_trans ?_ (mul_le_mul_of_nonneg_left (h1 γ (δ • x)) (by positivity)))
    rw [pow_mul, ← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ m
    rw [inv_pow, ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have h3 := tsum_of_norm_bounded (hu.mul_left (2 ^ m)).hasSum h2
  rw [tsum_mul_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    show ∑' γ, term h j k y (δ • x) γ = _ from K.aux_decl_3 k y x δ, norm_mul, norm_pow] at h3
  rw [le_div_iff₀ (by positivity), ← K.aux_sym_9867 δ x]
  refine le_of_eq_of_le ?_ h3
  rw [mul_pow, mul_pow]
  ring
theorem AuxNs106.fin (y : X) : Finite (MulAction.stabilizer G y) := by
  obtain ⟨m, hm⟩ := K.sum y
  refine Set.Finite.subset (hm.tendsto_cofinite_zero.eventually_lt_const one_pos) fun γ (hγ : γ • y = y) hh => ?_
  simp only [Set.mem_setOf_eq, hγ, K.self, inv_one, one_pow, lt_irrefl] at hh
open Classical in
theorem AuxNs106.aux_decl_25 (y x : X) (e : ℕ) (he : 0 < e) (hx : ∀ γ : G, γ • x = y → x = y ∧ j γ x ^ e = 1) :
    Tendsto (fun m => aux_sym_5695 h j (e * m) y x * ((n x * n y) ^ (e * m) : ℝ)) atTop
      (𝓝 (∑' γ : G, if γ • x = y then 1 else 0)) := by
  obtain ⟨m₀, hm⟩ := K.aux_sym_6532 y
  obtain ⟨u, hu, h1⟩ := hm (aux_sym_7793 h n x y)
  have p := mul_pos (K.pos x) (K.pos y)
  have aux_sym_4826 : ∀ k γ, ‖term h j k y x γ * ((n x * n y) ^ k : ℝ)‖ = ‖term h j k y x γ‖ * (n x * n y) ^ k := fun k γ => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  simp only [aux_sym_5695, ← tsum_mul_right]
  refine tendsto_tsum_of_dominated_convergence hu (fun γ => ?_) ((eventually_ge_atTop m₀).mono fun m hm γ =>
    (aux_sym_4826 _ γ).trans_le (h1 _ (hm.trans (Nat.le_mul_of_pos_left m he)) x le_rfl γ))
  split_ifs with a
  · obtain ⟨rfl, a1⟩ := hx γ a
    refine tendsto_const_nhds.congr fun m => ?_
    rw [term, a, K.diag, Complex.ofReal_pow, ← mul_pow, mul_inv, mul_right_comm,
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 p.ne'), one_mul, pow_mul, inv_pow, a1, inv_one, one_pow]
  · have a1 := K.one _ _ a
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [aux_sym_4826, K.norm_lem_20, pow_mul (aux_sym_7793 h n _ _)⁻¹]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      (pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ a1) he.ne')
theorem AuxNs106.aux_lem_1104 (y : X) : ∃ e₀ : ℕ, 0 < e₀ ∧ ∃ s : ℂ, s ≠ 0 ∧ ∀ e, 0 < e → e₀ ∣ e →
    Tendsto (fun m => aux_sym_5695 h j (e * m) y y * ((n y * n y) ^ (e * m) : ℝ)) atTop (𝓝 s) := by
  classical
  have := K.fin y
  have hf : (MulAction.stabilizer G y : Set G).Finite := Set.toFinite _
  let χ : MulAction.stabilizer G y →* ℂˣ := MonoidHom.mk' (fun γ => Units.mk0 (j γ y) (K.aux_sym_9316 _ _)) fun γ δ =>
    Units.ext ((K.aux_sym_7843 γ δ y).trans (by rw [δ.2]; rfl))
  refine ⟨Nat.card (MulAction.stabilizer G y), Nat.card_pos, _, ?_, fun e he ⟨d, hd⟩ => K.aux_decl_25 y y e he fun γ hγ => ⟨rfl, ?_⟩⟩
  · rw [tsum_eq_sum (s := hf.toFinset) fun γ hγ => if_neg fun a : γ • y = y => hγ (hf.mem_toFinset.2 a),
      Finset.sum_congr rfl fun γ hγ => if_pos (show γ • y = y from hf.mem_toFinset.1 hγ), Finset.sum_const, nsmul_one]
    exact Nat.cast_ne_zero.2 (Finset.card_ne_zero_of_mem (hf.mem_toFinset.2 (one_smul G y)))
  · have h1 := congrArg Units.val ((map_pow χ ⟨γ, hγ⟩ _).symm.trans ((congrArg χ pow_card_eq_one').trans (map_one χ)))
    rw [Units.val_pow_eq_pow_val] at h1
    rw [hd, pow_mul, show j γ y ^ _ = 1 from h1, one_pow]
theorem AuxNs106.aux_sym_82 (y : X) : ∃ e : ℕ, 0 < e ∧ ∀ᶠ m in atTop, aux_sym_5695 h j (e * m) y y ≠ 0 := by
  obtain ⟨e, he, s, hs, h1⟩ := K.aux_lem_1104 y
  exact ⟨e, he, ((h1 e he dvd_rfl).eventually_ne hs).mono fun m hm => left_ne_zero_of_mul hm⟩
theorem AuxNs106.aux_decl_321 (y t : X) (aux_sym_5826 : ∀ γ : G, γ • y ≠ t) : ∃ e : ℕ, 0 < e ∧ ∀ᶠ m in atTop,
    aux_sym_5695 h j (e * m) t t * aux_sym_5695 h j (e * m) y y - aux_sym_5695 h j (e * m) y t * aux_sym_5695 h j (e * m) t y ≠ 0 := by
  obtain ⟨e, he, s, hs, h1⟩ := K.aux_lem_1104 y
  obtain ⟨e', aux_sym_7719, s', hs', h_step_48525⟩ := K.aux_lem_1104 t
  have p := mul_pos he aux_sym_7719
  have h2 := K.aux_decl_25 t y _ p fun γ a => absurd a (aux_sym_5826 γ)
  have h3 := K.aux_decl_25 y t _ p fun γ a => absurd (inv_smul_eq_iff.2 a.symm) (aux_sym_5826 γ⁻¹)
  simp only [aux_sym_5826, if_false, tsum_zero] at h2
  have h4 := ((h_step_48525 _ p (dvd_mul_left _ _)).mul (h1 _ p (dvd_mul_right _ _))).sub (h3.mul h2)
  rw [mul_zero, sub_zero] at h4
  refine ⟨_, p, (h4.eventually_ne (mul_ne_zero hs' hs)).mono fun m hm e0 => hm ?_⟩
  push_cast
  simp only [mul_pow]
  linear_combination ((n t : ℂ) ^ (e * e' * m) * (n y : ℂ) ^ (e * e' * m)) ^ 2 * e0

end AuxNs383.aux_sym_4958
