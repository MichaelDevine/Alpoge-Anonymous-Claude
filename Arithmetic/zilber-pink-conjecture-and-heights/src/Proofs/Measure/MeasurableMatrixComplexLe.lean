import Proofs.Matrix.MatrixLinearMapSubmonoid

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_3200
open Matrix Complex Metric Filter Topology
open W (aux_sym_11009 aux_sym_2804 aux_sym_995 aux_sym_4831 aux_sym_7106 AuxStruct113 auxDef_10267)
open aux_sym_10278 (aux_sym_8639 aux_decl_452 aux_sym_10170 aux_sym_10769 aux_sym_8323 auxDef_144 AuxNs1720 auxDef_11313 AuxNs3054 auxDef_3720 aux_sym_6047)
open aux_sym_10665 (aux_sym_4497 aux_decl_156 auxDef_10560)
variable {D : AuxStruct54}

theorem aux_lem_8120 {S : Set ℂ} {m w : ℂ} {δ : ℝ} (hn : S.Nonempty) (hm : m ≠ 0) (h : ∀ b ∈ S, ‖b‖ ≤ 2⁻¹ ∧ ‖b * m - w‖ ≤ δ) :
    ‖aux_sym_10991 S * m - w‖ ≤ 2 * δ := by
  have e : ∀ b, ‖b - w / m‖ * ‖m‖ = ‖b * m - w‖ := fun b => by rw [← norm_mul, sub_mul, div_mul_cancel₀ _ hm]
  have := norm_le_of_complex_lem_22 (w := w / m) (δ := δ / ‖m‖) hn fun b hb =>
    ⟨(h b hb).1, (le_div_iff₀ (norm_pos_iff.2 hm)).2 (e b ▸ (h b hb).2)⟩
  rwa [← mul_div_assoc, le_div_iff₀ (norm_pos_iff.2 hm), e] at this

section
variable {G X : Type} [Group G] [TopologicalSpace G] [MulAction G X] {e : ℕ} {d : Fin 2 → ℕ} {S : aux_sym_5458 G X e d}
  {j : G → X → ℂ} {w : X → ℝ} (J : S.AuxNs165 j w)
include J
theorem aux_sym_5458.AuxNs165.aux_sym_62 (x : X) : j 1 x = 1 := mul_left_cancel₀ (J.aux_sym_82 1 x) (by simpa using (J.mul 1 1 x).symm)
theorem aux_sym_5458.AuxNs165.aux_decl_130 (g : G) (x : X) : j g⁻¹ (g • x) = (j g x)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← J.mul, inv_mul_cancel, J.aux_sym_62])
theorem aux_sym_5458.AuxNs165.aux_sym_2804 (g : G) (v : ℂ) (k : ℕ) : ‖v‖ * √(w (g • S.y) ^ k) = ‖v / j g S.y ^ k‖ := by
  have a : w S.y = 1 := le_antisymm (J.aux_sym_6643 _).2.1 (by simpa [S.aux_sym_154] using (J.aux_sym_6643 S.y).2.2)
  rw [eq_inv_of_mul_eq_one_left ((J.aux_sym_10648 g S.y).trans a), inv_pow, ← pow_mul, mul_comm 2, pow_mul, Real.sqrt_inv,
    Real.sqrt_sq (by positivity), norm_div, norm_pow, div_eq_mul_inv]
end

theorem aux_decl_26 {gp : auxDef_144} {e : ℕ} {d : Fin 2 → ℕ} {S : aux_sym_5458 (AuxNs233 gp D) D.X e d} (hy : S.y = aux_sym_3129 D) (hq : ∀ x z, S.q x z = √(aux_decl_452 D x z))
    (J : S.AuxNs165 (fun g x => aux_sym_10170 D g x) fun x => aux_decl_156 D x) {ι : Type} (l : ι → aux_sym_5046 D.n ℝ) (f : ι → aux_sym_3583 D.n ℝ → ℂ) (k : ℕ) (r : ℝ)
    (B : ℂ) : ∃ Φ : aux_sym_6047 D.n → ℂ, Measurable Φ ∧ (∀ g, ‖Φ g‖ ≤ 1) ∧ ∀ g : AuxNs233 gp D, Φ g.1 = aux_sym_10991 {b | ∃ (a : ι) (x : D.X),
      (g • x).1 ∈ aux_sym_4831 D (l a) ∧ S.q S.y x < r ∧ f a (g • x).1 / aux_sym_10170 D g x ^ k / B = b} := by
  let aux_sym_8658 : aux_sym_6047 D.n → Set ℂ := fun g => {b | ∃ p : {p : ι × D.X // p.2.1 ∈ aux_sym_4831 D (l p.1)},
    g ∈ {g : aux_sym_6047 D.n | √(aux_decl_452 D D.y₀ (of g *ᵥ p.1.2.1)) < r} ∧ f p.1.1 p.1.2 * aux_sym_10170 D (of g) p.1.2 ^ k / B = b}
  have co : Continuous (of : aux_sym_6047 D.n → aux_sym_5046 D.n ℝ) := continuous_id
  refine ⟨fun g => aux_sym_10991 (aux_sym_8658 fun i j => (of g)⁻¹ i j), (measurable_eq_of_complex_continuous_lem (fun p => by
      have := (co.matrix_mulVec (continuous_const (y := p.1.2.1))).sub (continuous_const (y := D.y₀))
      exact isOpen_lt (this.dotProduct (continuous_const.matrix_mulVec this)).sqrt continuous_const) fun p =>
      (continuous_const.mul (((((continuous_const.matrix_mul (co.matrix_map continuous_ofReal)).matrix_mul
        continuous_const).matrix_mul continuous_const).add continuous_const).matrix_det.pow k)).div_const B).comp aux_lem_18589,
    fun _ => norm_le_of_complex_lem_147 _, fun g => ?_⟩
  have aux_sym_1889 : (fun i j => (of g.1)⁻¹ i j : aux_sym_6047 D.n) = (g⁻¹).1 := rfl
  refine (congrArg (fun m => aux_sym_10991 (aux_sym_8658 m)) aux_sym_1889).trans (congrArg aux_sym_10991 (Set.ext fun b => ?_))
  have e1 : ∀ x : D.X, √(aux_decl_452 D D.y₀ (of (g⁻¹).1 *ᵥ (g • x).1)) = S.q S.y x := fun x => by
    rw [hq, hy]; exact congrArg (fun z : D.X => √(aux_decl_452 D D.y₀ z)) (inv_smul_smul g x)
  have e2 : ∀ a (x : D.X), f a (g • x).1 * aux_sym_10170 D (of (g⁻¹).1) (g • x).1 ^ k = f a (g • x).1 / aux_sym_10170 D g x ^ k := fun a x => by
    rw [div_eq_mul_inv, ← inv_pow]; exact congrArg (_ * · ^ k) (J.aux_decl_130 g x)
  refine ⟨fun ⟨⟨⟨a, x⟩, hx⟩, p, q⟩ => ?_, fun ⟨a, x, hx, p, q⟩ =>
    ⟨⟨(a, g • x), hx⟩, (e1 x).trans_lt p, (congrArg (· / B) (e2 a x)).trans q⟩⟩
  obtain ⟨x, rfl⟩ : ∃ z, x = g • z := ⟨g⁻¹ • x, by simp⟩
  exact ⟨a, x, hx, (e1 x).symm.trans_lt p, (congrArg (· / B) (e2 a x)).symm.trans q⟩

theorem aux_sym_302 (cn : auxDef_10560) (tr : aux_sym_10769) (aux_sym_3546 : aux_sym_8323) (gp : auxDef_144) (nu : AuxNs1720) (cl : auxDef_11313) (ap : AuxNs3054) (pr : auxDef_3720) : auxDef_10267 :=
    fun D t η h1 h2 hη => by
  obtain ⟨e, d, S, μ, hy, hq, hN, hΛ, hA, hl, J, -⟩ :=
    aux_sym_251 tr aux_sym_3546 gp nu cl (t := t) ⟨fun i => ⟨(h1 i).1, (h1 i).2.1, (h1 i).2.2, (aux_sym_3129 D).2⟩, h2⟩
  replace J := J cn
  obtain ⟨C, hC⟩ := pr D
  obtain ⟨B, hB⟩ : ∃ B : ℂ, ‖B‖ = 2 * Real.exp S.c := ⟨(2 * Real.exp S.c : ℝ), Complex.norm_of_nonneg (by positivity)⟩
  have aux_sym_7296 : 2 ≤ ‖B‖ := by linarith [Real.one_le_exp S.aux_sym_65.le]
  have aux_sym_9577 : 0 < ‖B‖ := by linarith
  have aux_sym_10729 := norm_pos_iff.1 aux_sym_9577
  obtain ⟨R, c₁, hR⟩ := hC (1 / 8 / ‖B‖) (by positivity)
  obtain ⟨δ, δ0, hδ⟩ := J.fin ap hη (R := |R| + 1) (by positivity) (ε := 1 / 12) (by norm_num)
  obtain ⟨c₂, h₂⟩ := aux_eq_lem_3107 hδ
  refine ⟨max (max c₁ c₂) ⌈C * ‖B‖⌉₊, fun k hk Γ Ω ι _ s l K f W hΓ _ hγ hf hK => ?_⟩
  rw [max_le_iff, max_le_iff] at hk
  obtain ⟨τ, t0, hτ, aux_sym_5336, aux_sym_5555⟩ := h₂ k hk.1.2
  rw [aux_sym_5555] at W
  have aux_sym_6666 : ∀ g : AuxNs233 gp D, (g • S.y).1 = g.1 *ᵥ D.y₀ := fun g => by rw [hy]; rfl
  have H := hτ k aux_sym_5336 {x | x.1 ∈ Ω} ι s (fun a => {x | x.1 ∈ aux_sym_4831 D (l a)}) (fun a g => l a * g.1 = g.1 * t (s a)) (fun a x => f a x)
    ⟨fun a g hg x => (aux_decl_371 g hg x).trans (hΛ _ _).symm,
      fun a x hx => let ⟨h, m, e, c⟩ := W.cls a x hx; ⟨⟨h, m⟩, Subtype.ext ((aux_sym_6666 _).trans e), c⟩,
      fun h hh i => by
        obtain ⟨a, rfl, u, m, n, c⟩ := W.den h.1 h.2 (aux_sym_6666 h ▸ hh) i
        exact ⟨a, rfl, ⟨u, m⟩, (hN _ _).2 n, c⟩,
      fun h hh a b aux_sym_6198 aux_sym_6682 u hu v aux_sym_6589 fa fb x hx q => by
        rw [hq, aux_sym_6666] at q
        obtain ⟨z, aux_sym_7014, aux_sym_619, aux_sym_2634⟩ := W.aux_sym_5198 h.1 h.2 (aux_sym_6666 h ▸ hh) a b aux_sym_6198 aux_sym_6682 ⟨u, u.2, (hN _ _).1 hu, by rw [← aux_sym_6198]; exact fa⟩
          ⟨v, v.2, (hN _ _).1 aux_sym_6589, by rw [← aux_sym_6682]; exact fb⟩ x.1 hx ⟨x.2, (Real.sqrt_le_iff.1 q).2⟩
        exact ⟨⟨z, aux_sym_619⟩, W.sub a b aux_sym_7014, by rw [hq]; exact Real.sqrt_le_iff.2 ⟨sq_nonneg τ, aux_sym_2634⟩, hK a b z aux_sym_7014⟩,
      fun a => hl _ (hf a).1⟩ fun a x hx => by
      have := pow_le_one₀ (n := 2) (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)) ((hf a).2 x hx)
      rwa [mul_pow, Real.sq_sqrt (pow_nonneg (J.aux_sym_6643 x).1.le k)] at this
  obtain ⟨Φ, m1, aux_sym_1112, aux_sym_4233⟩ := aux_decl_26 hy hq J l f k (δ * τ) B
  obtain ⟨u, ⟨u0, u1, h_step_10051⟩, aux_sym_8753⟩ := hR k hk.1.1 Φ m1 aux_sym_1112
  refine ⟨fun y => u y * B, ⟨_, u1.mul_const B, fun y m => congrArg (· * B) (h_step_10051 y m)⟩, fun y m => ⟨?_, fun γ n => ?_⟩,
    fun a y m h_step_54887 => ?_⟩
  · obtain ⟨g, e⟩ := S.tr ⟨y, m⟩
    have := mul_le_mul_of_nonneg_right (aux_sym_8753 g.1 g.2).1 aux_sym_9577.le
    rw [← aux_sym_6666, e] at this
    refine le_trans (le_of_eq ?_) (this.trans ((Nat.le_ceil _).trans (Nat.cast_le.2 (le_max_right _ _))))
    simp only [aux_sym_2804, norm_mul]; ring
  · let γ' : AuxNs233 gp D := ⟨γ.1, (hΓ γ n).1⟩
    have key : ∀ a (g : AuxNs233 gp D) (x : D.X), (((γ' * g) • x).1 ∈ aux_sym_4831 D (l ((⟨γ, n⟩ : Γ) • a)) ↔ (g • x).1 ∈ aux_sym_4831 D (l a)) ∧
        ((g • x).1 ∈ aux_sym_4831 D (l a) → f ((⟨γ, n⟩ : Γ) • a) ((γ' * g) • x).1 / aux_sym_10170 D (γ' * g).1 x ^ k =
          f a (g • x).1 / aux_sym_10170 D g x ^ k) := fun a g x => by
      obtain ⟨-, p, q⟩ := hγ ⟨γ, n⟩ a
      rw [mul_smul, show aux_sym_10170 D (γ' * g).1 x = _ from J.mul γ' g x, mul_pow]
      exact ⟨aux_decl_371 γ' p _, fun h => (congrArg (· / _) (q _ h)).trans (mul_div_mul_left _ _ (pow_ne_zero k (J.aux_sym_82 γ' (g • x))))⟩
    have := (aux_sym_8753 γ.1 γ'.2).2.1 (fun g aux_sym_9945 => (aux_sym_4233 (γ' * ⟨g, aux_sym_9945⟩)).trans ((aux_sym_4233 ⟨g, aux_sym_9945⟩).trans (congrArg aux_sym_10991 ?_)).symm) y m
    · exact (congrArg (· * B) this).trans (mul_assoc _ _ _)
    · refine Set.ext fun b => ⟨fun ⟨a, x, p, q, r⟩ => ⟨_, x, (key a _ x).1.2 p, q, by rw [(key a _ x).2 p, r]⟩,
        fun ⟨a, x, p, q, r⟩ => ?_⟩
      obtain ⟨a, rfl⟩ : ∃ a', a = (⟨γ, n⟩ : Γ) • a' := ⟨(⟨γ, n⟩ : Γ)⁻¹ • a, by simp⟩
      have p' := (key a _ x).1.1 p
      exact ⟨a, x, p', q, by rw [← (key a _ x).2 p', r]⟩
  · obtain ⟨g, e⟩ := S.tr ⟨y, m.1⟩
    obtain rfl : (g • S.y).1 = y := congrArg Subtype.val e
    obtain ⟨φ, p1, p2⟩ := H g fun x hx => h_step_54887 x ⟨x.2, (Real.sqrt_le_iff.1 (hq _ _ ▸ hx)).2⟩
    have lt : ∀ x : D.X, k * aux_decl_452 D D.y₀ x < R → S.q S.y x < (|R| + 1) * τ := fun x h => by
      rw [hq, hy]
      refine (Real.sqrt_lt' (by positivity)).2 (show aux_decl_452 D D.y₀ x < _ from ?_)
      have a1 := mul_lt_mul_of_pos_right h (pow_pos t0 2)
      rw [mul_right_comm, aux_sym_5336, one_mul] at a1
      rw [mul_pow]
      exact a1.trans_le (mul_le_mul_of_nonneg_right (by nlinarith [le_abs_self R, abs_nonneg R]) (sq_nonneg τ))
    have aux_sym_8407 := (aux_sym_8753 g.1 g.2).2.2 (fun x => φ (μ (D.co D.y₀ x)) / B) (2 * (1 / 12 / ‖B‖)) ⟨fun ξ => φ (μ ξ) * B⁻¹,
      (p1.comp μ.differentiableOn (by
        rintro _ ⟨x, ⟨a1, a2⟩, rfl⟩; exact ⟨⟨x, a1⟩, lt _ a2, hA _⟩)).mul_const _, fun _ _ => div_eq_mul_inv _ _⟩ fun g' m' h' => by
      obtain ⟨⟨a, x, aux_sym_1323, aux_sym_1492⟩, aux_sym_4257⟩ := p2 ⟨g', m'⟩ (lt _ (by rwa [aux_sym_6666]))
      rw [show Φ (g.1 * g' : aux_sym_5046 D.n ℝ) = _ from aux_sym_4233 (g * ⟨g', m'⟩)]
      refine aux_lem_8120 ⟨_, a, x, aux_sym_1323, aux_sym_1492, rfl⟩ (pow_ne_zero k (J.aux_sym_82 ⟨g', m'⟩ (aux_sym_3129 D))) ?_
      rintro _ ⟨a, x, aux_sym_1323, aux_sym_1492, rfl⟩
      obtain ⟨aux_sym_9620, aux_sym_4065⟩ := aux_sym_4257 a x aux_sym_1323 aux_sym_1492
      rw [hA, aux_sym_6666, hy] at aux_sym_4065
      refine ⟨by rw [norm_div, div_le_iff₀ aux_sym_9577]; linarith, ?_⟩
      rw [div_mul_eq_mul_div, ← sub_div, norm_div]
      exact div_le_div_of_nonneg_right aux_sym_4065 aux_sym_9577.le
    have aux_sym_6691 := ((p2 1 (by rw [one_smul, S.aux_sym_154]; positivity)).2 a S.y (by rwa [mul_one]) (by rw [S.aux_sym_154]; positivity)).2
    have aux_sym_5404 := (J.aux_sym_2804 g (f a (g • S.y).1) k).symm.trans_le ((hf a).2 _ m)
    refine (J.aux_sym_2804 g _ k).trans_le ?_
    rw [show aux_sym_10170 D (1 : AuxNs233 gp D).1 S.y = 1 from J.aux_sym_62 _, one_pow, mul_one, mul_one, one_smul, hA] at aux_sym_6691
    rw [← aux_sym_6666, show D.y₀ = S.y.1 from (congrArg Subtype.val hy).symm] at aux_sym_8407
    rw [show D.y₀ = S.y.1 from (congrArg Subtype.val hy).symm] at aux_sym_6691
    simp only [Pi.sub_apply]
    generalize φ _ = P, aux_sym_10170 D g.1 S.y.1 ^ k = m, f a _ = F, u _ = U at *
    have aux_sym_9087 : ‖P / B‖ ≤ 1 := by
      rw [norm_div, div_le_one aux_sym_9577]
      linarith [norm_sub_norm_le P (F / m), norm_sub_rev P (F / m)]
    have aux_sym_7089 : ‖U / m - P / B‖ ≤ 5 / 12 / ‖B‖ := aux_sym_8407.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl aux_sym_9087) (by positivity))).trans (le_of_eq (by ring)))
    rw [le_div_iff₀ aux_sym_9577, ← norm_mul, sub_mul, div_mul_cancel₀ _ aux_sym_10729, div_mul_eq_mul_div] at aux_sym_7089
    rw [sub_div]
    linarith [norm_sub_le_norm_sub_add_norm_sub (U * B / m) P (F / m), norm_sub_rev P (F / m)]
end aux_sym_6671.aux_sym_3200
