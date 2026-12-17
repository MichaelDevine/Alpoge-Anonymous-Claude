module
public import Proofs.Weierstrass.WeierstrassNumberFieldMatrix8
public import Proofs.Weierstrass.WeierstrassNumberFieldPlaceLe4
public import Proofs.Weierstrass.WeierstrassNumberFieldMatrix28
public import Proofs.Weierstrass.WeierstrassNumberFieldAlgHomEq2

@[expose] public section

namespace AuxNs3019
namespace AuxNs5305
open IsDedekindDomain NumberField WeierstrassCurve Module Matrix
open scoped Classical

private def aux_sym_245 {p : ℕ} (x y : Fin 2 → ZMod p) : ZMod p := x 0 * y 1 - x 1 * y 0

private theorem eq_of_zmod_prime_lem_15 {p : ℕ} [Fact p.Prime] (f : (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p))
    (k : ZMod p) (x : Fin 2 → ZMod p) : f (k • x) = k • f x := by
  obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective k
  rw [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, map_nsmul]

private theorem eq_of_zmod_prime_lem_21 {p : ℕ} [Fact p.Prime] {a b : Fin 2 → ZMod p} (h : aux_sym_245 a b ≠ 0)
    (x : Fin 2 → ZMod p) :
    x = (aux_sym_245 x b / aux_sym_245 a b) • a + (aux_sym_245 a x / aux_sym_245 a b) • b := by
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff h]
  fin_cases i <;> simp [aux_sym_245] <;> ring

private theorem zmod_eq_of_prime_lem_9 {p : ℕ} [Fact p.Prime] {a y : Fin 2 → ZMod p} (ha : a ≠ 0)
    (h : aux_sym_245 a y = 0) : ∃ μ : ZMod p, y = μ • a := by
  unfold aux_sym_245 at h
  by_cases h0 : a 0 = 0
  · have h1 : a 1 ≠ 0 := by
      intro h1; apply ha; funext i; fin_cases i <;> simp [h0, h1]
    refine ⟨y 1 / a 1, ?_⟩
    funext i; fin_cases i
    · simp only [Fin.zero_eta, Pi.smul_apply, smul_eq_mul, h0, mul_zero]
      rw [h0, zero_mul, zero_sub, neg_eq_zero] at h
      exact (mul_eq_zero.mp h).resolve_left h1
    · simp only [Fin.mk_one, Pi.smul_apply, smul_eq_mul]
      rw [div_mul_cancel₀ _ h1]
  · refine ⟨y 0 / a 0, ?_⟩
    funext i; fin_cases i
    · simp only [Fin.zero_eta, Pi.smul_apply, smul_eq_mul]
      rw [div_mul_cancel₀ _ h0]
    · simp only [Fin.mk_one, Pi.smul_apply, smul_eq_mul]
      rw [div_mul_eq_mul_div, eq_div_iff h0]; linear_combination h

private theorem det_eq_of_matrix_trace_lem_2 {p : ℕ} (J : Matrix (Fin 2) (Fin 2) (ZMod p))
    (aux_sym_6778 : J.trace = 0) (x : Fin 2 → ZMod p) : (x ᵥ* J) ᵥ* J = (-J.det) • x := by
  rw [Matrix.trace_fin_two] at aux_sym_6778
  funext i; fin_cases i
  · simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.det_fin_two]
    linear_combination (x 1 * J 1 0 + x 0 * J 0 0) * aux_sym_6778
  · simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.det_fin_two]
    linear_combination (x 0 * J 0 1 + x 1 * J 1 1) * aux_sym_6778

private theorem aux_sym_5905 {p : ℕ} [Fact p.Prime] {J : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (aux_sym_5952 : AuxNs6298 J) {x : Fin 2 → ZMod p} (hx : x ≠ 0) : aux_sym_245 x (x ᵥ* J) ≠ 0 := by
  intro h
  obtain ⟨μ, hμ⟩ := zmod_eq_of_prime_lem_9 hx h
  have h2 := det_eq_of_matrix_trace_lem_2 J aux_sym_5952.1 x
  rw [hμ, Matrix.smul_vecMul, hμ, smul_smul] at h2
  have h3 : (μ * μ + J.det) • x = 0 := by
    rw [add_smul, h2]; simp
  rcases smul_eq_zero.mp h3 with h4 | h4
  · exact aux_sym_5952.2 μ (by linear_combination h4)
  · exact hx h4

private theorem det_eq_of_matrix_zmod_lem_4 {p : ℕ} (x y : Fin 2 → ZMod p) (M : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    aux_sym_245 (x ᵥ* M) (y ᵥ* M) = aux_sym_245 x y * M.det := by
  simp [aux_sym_245, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.det_fin_two]; ring

private theorem zmod_ne_zero_of_prime_lem_12 {p : ℕ} [Fact p.Prime] (h : (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p))
    (hinj : Function.Injective h) : ∃ δ : ZMod p, δ ≠ 0 ∧ ∀ x y, aux_sym_245 (h x) (h y) = δ * aux_sym_245 x y := by
  set e₀ : Fin 2 → ZMod p := ![1, 0]
  set e₁ : Fin 2 → ZMod p := ![0, 1]
  have hx : ∀ x : Fin 2 → ZMod p, h x = x 0 • h e₀ + x 1 • h e₁ := by
    intro x
    have : x = x 0 • e₀ + x 1 • e₁ := by funext i; fin_cases i <;> simp [e₀, e₁]
    conv_lhs => rw [this]
    rw [map_add, eq_of_zmod_prime_lem_15, eq_of_zmod_prime_lem_15]
  refine ⟨aux_sym_245 (h e₀) (h e₁), ?_, ?_⟩
  · intro h0
    have aux_sym_8036 : h e₀ ≠ 0 := by
      intro h1
      have := hinj (h1.trans (map_zero h).symm)
      have := congrFun this 0
      simp [e₀] at this
    obtain ⟨μ, hμ⟩ := zmod_eq_of_prime_lem_9 aux_sym_8036 h0
    rw [← eq_of_zmod_prime_lem_15] at hμ
    have := congrFun (hinj hμ) 1
    simp [e₀, e₁] at this
  · intro x y
    rw [hx x, hx y]
    simp only [aux_sym_245, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

private theorem aux_sym_1073 {p : ℕ} [Fact p.Prime] {J : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (aux_sym_5952 : AuxNs6298 J) (f : (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p)) (s : ℤˣ)
    (h_step_23171 : ∀ a, f (a ᵥ* J) = (s : ℤ) • (f a ᵥ* J)) (S : AddSubgroup (Fin 2 → ZMod p)) (hS : S ≠ ⊤)
    (aux_sym_3593 : ∀ a ∈ S, f a ∈ S) (aux_sym_6094 : ∀ a, f a - a ∈ S ∨ f a + a ∈ S) (t : ZMod p)
    (ht : ∀ a b, aux_sym_245 (f a) (f b) = t * aux_sym_245 a b) : t = 1 ∨ t = -1 := by
  have aux_sym_4595 : ∀ (k : ZMod p) (a : Fin 2 → ZMod p), a ∈ S → k • a ∈ S := by
    intro k a ha
    obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective k
    rw [Nat.cast_smul_eq_nsmul]; exact S.nsmul_mem ha n
  have htop : ∀ a b, a ∈ S → b ∈ S → aux_sym_245 a b = 0 := by
    intro a b ha hb
    by_contra h
    apply hS
    rw [eq_top_iff]
    intro x _
    rw [eq_of_zmod_prime_lem_21 h x]
    exact S.add_mem (aux_sym_4595 _ _ ha) (aux_sym_4595 _ _ hb)
  obtain ⟨c, hc, μ, hμ, h_step_12634⟩ : ∃ c : Fin 2 → ZMod p, c ≠ 0 ∧ ∃ μ : ZMod p, f c = μ • c ∧
      ∀ k : ZMod p, k • (c ᵥ* J) ∈ S → k = 0 := by
    by_cases hS0 : ∃ c ∈ S, c ≠ 0
    · obtain ⟨c, h_step_13127, hc⟩ := hS0
      obtain ⟨μ, hμ⟩ := zmod_eq_of_prime_lem_9 hc (htop c (f c) h_step_13127 (aux_sym_3593 c h_step_13127))
      refine ⟨c, hc, μ, hμ, fun k hk => ?_⟩
      by_contra aux_sym_6142
      have : c ᵥ* J ∈ S := by
        have := aux_sym_4595 k⁻¹ _ hk
        rwa [smul_smul, inv_mul_cancel₀ aux_sym_6142, one_smul] at this
      exact aux_sym_5905 aux_sym_5952 hc (htop c _ h_step_13127 this)
    · push Not at hS0
      have hc : (![1, 0] : Fin 2 → ZMod p) ≠ 0 := by
        intro h; have := congrFun h 0; simp at this
      have hd : (![1, 0] : Fin 2 → ZMod p) ᵥ* J ≠ 0 := by
        intro h; apply aux_sym_5905 aux_sym_5952 hc; rw [h]; simp [aux_sym_245]
      refine ⟨![1, 0], hc, ?_⟩
      rcases aux_sym_6094 ![1, 0] with h | h
      · refine ⟨1, ?_, ?_⟩
        · have := hS0 _ h; rw [one_smul]; exact sub_eq_zero.mp this
        · intro k hk; have := hS0 _ hk; exact (smul_eq_zero.mp this).resolve_right hd
      · refine ⟨-1, ?_, ?_⟩
        · have := hS0 _ h; rw [neg_one_smul]; exact eq_neg_of_add_eq_zero_left this
        · intro k hk; have := hS0 _ hk; exact (smul_eq_zero.mp this).resolve_right hd
  set d := c ᵥ* J with hd
  set σ : ZMod p := ((s : ℤ) : ZMod p) * μ
  have hfd : f d = σ • d := by
    rw [hd, h_step_23171, hμ, Matrix.smul_vecMul, ← Int.cast_smul_eq_zsmul (ZMod p), smul_smul]
  have hσ : σ = 1 ∨ σ = -1 := by
    rcases aux_sym_6094 d with h | h
    · left
      have : (σ - 1) • d ∈ S := by rwa [sub_smul, one_smul, ← hfd]
      exact sub_eq_zero.mp (h_step_12634 _ this)
    · right
      have : (σ + 1) • d ∈ S := by rwa [add_smul, one_smul, ← hfd]
      exact eq_neg_of_add_eq_zero_left (h_step_12634 _ this)
  have hcd := aux_sym_5905 aux_sym_5952 hc
  have htμ : t = μ * σ := by
    have := ht c d
    rw [hμ, hfd] at this
    unfold aux_sym_245 at this hcd
    simp only [Pi.smul_apply, smul_eq_mul] at this
    apply mul_right_cancel₀ hcd
    linear_combination -this
  have aux_sym_4074 : ((s : ℤ) : ZMod p) * ((s : ℤ) : ZMod p) = 1 := by
    rcases Int.units_eq_one_or s with h | h <;> simp [h]
  have hσ2 : σ * σ = 1 := by rcases hσ with h | h <;> simp [h]
  have h_step_55639 : μ * μ = 1 := by
    have : σ * σ = (((s : ℤ) : ZMod p) * ((s : ℤ) : ZMod p)) * (μ * μ) := by simp only [σ]; ring
    rw [aux_sym_4074, one_mul, hσ2] at this; exact this.symm
  have : t = (s : ℤ) := by
    rw [htμ]; simp only [σ]; linear_combination ((s : ℤ) : ZMod p) * h_step_55639
  rcases Int.units_eq_one_or s with h | h <;> simp [h] at this <;> simp [this]


private theorem det_eq_of_matrix_zmod_lem_5 {p : ℕ} (t : ZMod p) (x y : Fin 2 → ZMod p)
    (M : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    aux_sym_245 (![x 0, t * x 1] ᵥ* M) (![y 0, t * y 1] ᵥ* M) = t * aux_sym_245 x y * M.det := by
  simp [aux_sym_245, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.det_fin_two]; ring

private theorem aux_lem_477 {p : ℕ} [Fact p.Prime] {G : Type} [AddCommGroup G]
    (e₁ : (Fin 2 → ZMod p) →+ G) (h₁ : Function.Injective e₁)
    (h₁' : ∀ T : G, p • T = 0 → T ∈ e₁.range) (e₂ : (Fin 2 → ZMod p) →+ G) (φ : G →+ G) :
    ∃ f : (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p), ∀ a, e₁ (f a) = φ (e₂ a) := by
  have hmem : ∀ a, ∃ b, e₁ b = φ (e₂ a) := by
    intro a
    apply h₁'
    have : p • a = 0 := by funext i; simp
    rw [← map_nsmul, ← map_nsmul, this, map_zero, map_zero]
  choose g hg using hmem
  refine ⟨{ toFun := g, map_zero' := h₁ ?_, map_add' := fun a b => h₁ ?_ }, hg⟩
  · rw [hg, map_zero, map_zero, map_zero]
  · rw [hg, map_add e₂, map_add φ, map_add e₁, hg, hg]

private theorem of_prime_lem_127 (p : ℕ) (hp : p.Prime) (h_step_41701 : 20 ≤ p) :
    ∃ n s k, auxDef_9115 p n s k := by
  have h2 : p % 2 = 1 := by
    by_contra h
    have := hp.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero (by omega))
    omega
  have h3 : p % 3 ≠ 0 := by
    intro h
    have := hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h)
    omega
  unfold auxDef_9115
  have h_step_21241 : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
  have h_step_54981 : p % 3 = 1 ∨ p % 3 = 2 := by omega
  rcases h_step_54981 with h_step_54981 | h_step_54981
  · rcases h_step_21241 with h_step_21241 | h_step_21241 | h_step_21241 | h_step_21241
    · exact ⟨7, 17, 10, by omega, by omega, by omega⟩
    · exact ⟨13, 17, 10, by omega, by omega, by omega⟩
    · exact ⟨19, 17, 10, by omega, by omega, by omega⟩
    · exact ⟨1, 17, 10, by omega, by omega, by omega⟩
  · rcases h_step_21241 with h_step_21241 | h_step_21241 | h_step_21241 | h_step_21241
    · exact ⟨7, 1, 2, by omega, by omega, by omega⟩
    · exact ⟨13, 1, 2, by omega, by omega, by omega⟩
    · exact ⟨19, 1, 2, by omega, by omega, by omega⟩
    · exact ⟨1, 1, 2, by omega, by omega, by omega⟩

section Loop

variable {K : Type} [Field K] (v : AbsoluteValue K ℝ) (aux_sym_3730 : WeierstrassCurve K)

private theorem aux_eq_lem_4411 (h : weierstrassDef_52 v aux_sym_3730) : aux_sym_9238 v aux_sym_3730 0 = 1 := by
  have : √(v aux_sym_3730.b₈) ≤ 1 := Real.sqrt_le_one.mpr h.2.2.2.1.le
  simp [aux_sym_9238, this]

private theorem aux_le_lem_10531 (h : weierstrassDef_52 v aux_sym_3730) (P : aux_sym_3730.toAffine.Point) :
    √(v aux_sym_3730.b₈) ≤ aux_sym_9238 v aux_sym_3730 P ∧ aux_sym_9238 v aux_sym_3730 P ≤ 1 ∧ 0 < aux_sym_9238 v aux_sym_3730 P := by
  have h_step_21241 : 0 < v aux_sym_3730.b₈ := (v.pos_iff).mpr h.2.2.2.2
  have hs : √(v aux_sym_3730.b₈) ≤ 1 := Real.sqrt_le_one.mpr h.2.2.2.1.le
  refine ⟨le_max_right _ _, max_le (min_le_right _ _) hs, ?_⟩
  exact (Real.sqrt_pos.mpr h_step_21241).trans_le (le_max_right _ _)

variable (hL : weierstrassMultisetDef_2) (aux_sym_6589 : IsNonarchimedean v) (h : weierstrassDef_52 v aux_sym_3730)
include hL aux_sym_6589 h

private theorem aux_eq_lem_13078 (P Q : aux_sym_3730.toAffine.Point) (hQ : aux_sym_9238 v aux_sym_3730 Q = 1) :
    aux_sym_9238 v aux_sym_3730 (P + Q) = aux_sym_9238 v aux_sym_3730 P := by
  obtain ⟨hs, hs1, hs0⟩ := aux_le_lem_10531 v aux_sym_3730 h P
  have h_step_25479 := hL K v aux_sym_3730 aux_sym_6589 h P Q _ 1 rfl hQ.symm
  have h_step_21241 : v aux_sym_3730.b₈ / (aux_sym_9238 v aux_sym_3730 P * 1) ≤ aux_sym_9238 v aux_sym_3730 P * 1 := by
    rw [mul_one, div_le_iff₀ hs0]
    have := mul_le_mul hs hs (Real.sqrt_nonneg _) hs0.le
    rwa [Real.mul_self_sqrt (v.nonneg _)] at this
  rw [min_eq_left hs1, max_eq_right hs1, div_one, max_eq_left h_step_21241, mul_one] at h_step_25479
  have hm : aux_sym_9238 v aux_sym_3730 (P + Q) ∈
      ({aux_sym_9238 v aux_sym_3730 (P + Q), aux_sym_9238 v aux_sym_3730 (P - Q)} : Multiset ℝ) := by simp
  rw [h_step_25479] at hm
  simpa using hm

private theorem aux_eq_lem_8187 (Q : aux_sym_3730.toAffine.Point) :
    aux_sym_9238 v aux_sym_3730 (-Q) = aux_sym_9238 v aux_sym_3730 Q := by
  obtain ⟨hs, hs1, hs0⟩ := aux_le_lem_10531 v aux_sym_3730 h Q
  have h_step_25479 := hL K v aux_sym_3730 aux_sym_6589 h 0 Q 1 _ (aux_eq_lem_4411 v aux_sym_3730 h).symm rfl
  have h_step_21241 : v aux_sym_3730.b₈ / (1 * aux_sym_9238 v aux_sym_3730 Q) ≤ 1 * aux_sym_9238 v aux_sym_3730 Q := by
    rw [one_mul, div_le_iff₀ hs0]
    have := mul_le_mul hs hs (Real.sqrt_nonneg _) hs0.le
    rwa [Real.mul_self_sqrt (v.nonneg _)] at this
  rw [min_eq_right hs1, max_eq_left hs1, div_one, max_eq_left h_step_21241, one_mul] at h_step_25479
  have hm : aux_sym_9238 v aux_sym_3730 (0 - Q) ∈
      ({aux_sym_9238 v aux_sym_3730 (0 + Q), aux_sym_9238 v aux_sym_3730 (0 - Q)} : Multiset ℝ) := by simp
  rw [h_step_25479] at hm
  simpa using hm

private theorem aux_sym_1760 (P Q : aux_sym_3730.toAffine.Point) (hPQ : aux_sym_9238 v aux_sym_3730 P = aux_sym_9238 v aux_sym_3730 Q) :
    aux_sym_9238 v aux_sym_3730 (P + Q) = 1 ∨ aux_sym_9238 v aux_sym_3730 (P - Q) = 1 := by
  obtain ⟨-, -, hs0⟩ := aux_le_lem_10531 v aux_sym_3730 h P
  have h_step_25479 := hL K v aux_sym_3730 aux_sym_6589 h P Q _ _ rfl rfl
  rw [← hPQ, min_self, max_self, div_self hs0.ne'] at h_step_25479
  have hm : (1 : ℝ) ∈ ({1, max (aux_sym_9238 v aux_sym_3730 P * aux_sym_9238 v aux_sym_3730 P)
      (v aux_sym_3730.b₈ / (aux_sym_9238 v aux_sym_3730 P * aux_sym_9238 v aux_sym_3730 P))} : Multiset ℝ) := by simp
  rw [← h_step_25479] at hm
  simp at hm
  rcases hm with hm | hm
  · exact Or.inl hm.symm
  · exact Or.inr hm.symm

end Loop

variable {F : Type} [Field F] [NumberField F]

omit [NumberField F] in
private theorem eq_of_weierstrass_alg_hom_lem (W : WeierstrassCurve F)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (P : auxDef_4766 W) :
    (aux_sym_5431 W σ P).xRep 0 = σ (P.xRep 0) := by
  cases P with
  | zero =>
    rw [show (Affine.Point.zero : auxDef_4766 W) = 0 from rfl, map_zero]
    simp
  | some h => simp [aux_sym_5431, WeierstrassCurve.Affine.Point.map_some]

end AuxNs5305

open IsDedekindDomain NumberField WeierstrassCurve Module Matrix
open scoped Classical

open AuxNs5305 in
theorem aux_lem_11944 : AuxNs5305 := by
  intro hL h_step_9551 h_step_39657 h_step_50758 h_step_13551 h_step_32577 hMod F _ _ W p w hΔ hp h_step_44895 hd hN hw
  have : Fact p.Prime := ⟨hp⟩
  have hp0 : (p : F) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have h_step_20622 : 0 < aux_sym_7900 w (p : F) := by
    have h1 : w.valuation F (p : F) ≠ 0 := by simpa using hp0
    have h2 := hw
    rw [← WithZero.exp_log h1, ← WithZero.exp_zero, WithZero.exp_lt_exp] at h2
    unfold aux_sym_7900; omega
  have hp1 : (0 : ℤ) ≤ (p : ℤ) ^ 2 - 1 := by nlinarith [hp.one_lt]
  by_cases hj : 0 ≤ aux_sym_7900 w (aux_sym_4971 W)
  · nlinarith
  push Not at hj
  obtain ⟨v, aux_sym_6589, h_step_28090, h_step_5122⟩ := WeierstrassNumberFieldNs5.ideal_alg_hom_ne_zero_of_prime_lem w p hp hw
  set N : ℝ := (Ideal.absNorm w.asIdeal : ℝ) with h_step_50861
  have hN1 : 1 < N := by
    have := NumberField.HeightOneSpectrum.one_lt_absNorm w
    rw [h_step_50861]; exact_mod_cast this
  have hj0 : aux_sym_4971 W ≠ 0 := by
    intro h; rw [h] at hj; simp [aux_sym_7900] at hj
  have h_step_20349 : v (algebraMap F _ (aux_sym_4971 W)) = N ^ (-aux_sym_7900 w (aux_sym_4971 W)) := h_step_28090 _ hj0
  have hvp : v (p : AlgebraicClosure F) = N ^ (-aux_sym_7900 w (p : F)) := by
    rw [← h_step_28090 _ hp0, map_natCast (algebraMap F (AlgebraicClosure F))]
  have h_step_13956 : 1 < v (algebraMap F _ (aux_sym_4971 W)) := by rw [h_step_20349]; exact one_lt_zpow₀ hN1 (by omega)
  by_contra hcon
  push Not at hcon
  obtain ⟨aux_sym_5737, aux_sym_8753, r, h_step_36501, hu2, aux_sym_10268, h_step_46658, e, he⟩ := WeierstrassNumberFieldNs7.aux_lem_5303 h_step_9551 v aux_sym_6589 W hΔ h_step_13956
  have hoff : ∃ T : auxDef_4766 aux_sym_5737, p • T = 0 ∧
      aux_sym_9238 v (aux_sym_5737.baseChange (AlgebraicClosure F)) T ≠ 1 := by
    by_contra aux_sym_3246
    push Not at aux_sym_3246
    have h := WeierstrassNumberFieldNs4.alg_hom_le_of_weierstrass_prime_lem h_step_39657 v aux_sym_6589 aux_sym_5737 h_step_36501 aux_sym_10268 p (by omega) aux_sym_3246
    have h_step_38616 : v (algebraMap F (AlgebraicClosure F) aux_sym_5737.Δ) = N ^ (aux_sym_7900 w (aux_sym_4971 W)) := by
      rw [eq_inv_of_mul_eq_one_left h_step_46658, h_step_20349, _root_.zpow_neg, inv_inv]
    rw [hvp, h_step_38616, ← zpow_natCast, ← zpow_natCast, ← _root_.zpow_mul, ← _root_.zpow_mul,
      zpow_le_zpow_iff_right₀ hN1] at h
    have e1 : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    have e2 : ((p ^ 2 - 1 : ℕ) : ℤ) = (p : ℤ) ^ 2 - 1 := by
      rw [Nat.cast_sub (Nat.one_le_pow _ _ hp.pos)]; simp
    push_cast [Nat.cast_mul, e1, e2] at h
    have hpos : (0 : ℤ) < (p : ℤ) - 1 := by have := hp.one_lt; omega
    nlinarith
  obtain ⟨aux_sym_8380, h_step_7235, aux_sym_4786⟩ := hoff
  set aux_sym_3730 := aux_sym_5737.baseChange (AlgebraicClosure F) with h_step_52881
  have hx : ∀ X : auxDef_4766 W, X ≠ 0 → (e.symm X).xRep 0 =
      (X.xRep 0 - algebraMap F _ r) / algebraMap F _ aux_sym_8753 := by
    intro X hX
    have h := he (e.symm X) (by simpa using hX)
    rw [e.apply_symm_apply] at h
    have hu : algebraMap F (AlgebraicClosure F) aux_sym_8753 ≠ 0 := by simpa using hu2
    rw [h]; field_simp; ring
  have hinv : ∀ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F, (∀ y, v (σ y) = v y) →
      ∀ P, aux_sym_9238 v aux_sym_3730 (e.symm (aux_sym_5431 W σ P)) = aux_sym_9238 v aux_sym_3730 (e.symm P) := by
    intro σ hσ P
    by_cases hP : P = 0
    · rw [hP, map_zero]
    have h_step_43696 : aux_sym_5431 W σ P ≠ 0 := by
      intro h
      apply hP
      cases P with
      | zero => rfl
      | some hP' => simp [aux_sym_5431, WeierstrassCurve.Affine.Point.map_some] at h
    have h_step_38859 : (e.symm (aux_sym_5431 W σ P)).xRep 0 = σ ((e.symm P).xRep 0) := by
      rw [hx _ h_step_43696, hx _ hP, eq_of_weierstrass_alg_hom_lem, map_div₀, map_sub, σ.commutes, σ.commutes]
    unfold aux_sym_9238
    rw [h_step_38859, hσ]
  obtain ⟨aux_sym_2971, J, h_step_20824, aux_sym_5952, hcomm⟩ := hN
  obtain ⟨n, s, k, h_step_7797⟩ := of_prime_lem_127 p hp h_step_44895
  obtain ⟨κ, hκ⟩ := h_step_13551 n h_step_7797.1
  obtain ⟨ρ, hρ⟩ := h_step_32577 p (by omega)
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure F) := Algebra.IsAlgebraic.trans ℚ F _
  let ι : AlgebraicClosure F →+* ℂ := (IsAlgClosed.lift (M := ℂ) (R := ℚ) (S := AlgebraicClosure F)).toRingHom
  have hc : ι (algebraMap F _ W.c₄) ^ 3 ≠ ι (algebraMap F _ W.c₆) ^ 2 := by
    intro h
    have hrel := congrArg (fun x => ι (algebraMap F (AlgebraicClosure F) x)) W.c_relation
    simp only [map_mul, map_sub, map_pow, map_ofNat] at hrel
    rw [h, sub_self, mul_eq_zero] at hrel
    rcases hrel with h' | h'
    · norm_num at h'
    · exact hΔ (by simpa using h')
  obtain ⟨τ, μ, -, aux_sym_3024, -⟩ := hMod _ _ hc
  obtain ⟨eg, aux_sym_1305, ζ, hbg, -, hζ, hact⟩ := h_step_50758 F W p n s k κ ρ ι τ μ hΔ (by omega) h_step_7797 hκ hρ aux_sym_3024
  have h_step_35904 : ζ ^ p = 1 := by
    apply ι.injective
    rw [map_pow, hζ, ← AddChar.map_nsmul_eq_pow, map_one ι]
    simp
  have : NeZero p := ⟨hp.ne_zero⟩
  have hζ1 : ζ ≠ 1 := by
    intro h
    have h' := hζ
    rw [h, map_one, ← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := p))] at h'
    exact one_ne_zero (ZMod.injective_stdAddChar h').symm
  have hpm1 : ∀ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F, (∀ y, v (σ y) = v y) →
      σ ζ = ζ ∨ σ ζ * ζ = 1 := by
    intro σ hσ
    obtain ⟨t, g, h_step_25150, hg, -⟩ := hact σ
    obtain ⟨f, hf⟩ := aux_lem_477 aux_sym_2971 h_step_20824.1 h_step_20824.2 aux_sym_2971 (aux_sym_5431 W σ)
    obtain ⟨h, hh⟩ := aux_lem_477 eg hbg.1 hbg.2 aux_sym_2971 (AddMonoidHom.id _)
    have h_step_41904 : Function.Injective h := fun a b hab => h_step_20824.1 (by
      have h1 := hh a; have h2 := hh b; simp only [AddMonoidHom.id_apply] at h1 h2
      rw [← h1, ← h2, hab])
    obtain ⟨δ, hδ, h_step_14157⟩ := zmod_ne_zero_of_prime_lem_12 h h_step_41904
    have hhf : ∀ a, h (f a) = ![h a 0, t * h a 1] ᵥ* g.1 := by
      intro a
      apply hbg.1
      have h1 := hh (f a); have h2 := hh a; simp only [AddMonoidHom.id_apply] at h1 h2
      rw [h1, hf, ← h2, hg]
    have ht : ∀ a b, aux_sym_245 (f a) (f b) = t * aux_sym_245 a b := by
      intro a b
      have h1 := h_step_14157 (f a) (f b)
      rw [hhf, hhf, det_eq_of_matrix_zmod_lem_5, h_step_14157 a b, Matrix.SpecialLinearGroup.det_coe, mul_one] at h1
      apply mul_left_cancel₀ hδ
      linear_combination -h1
    obtain ⟨sg, hsg⟩ := hcomm σ
    have h_step_23171 : ∀ a, f (a ᵥ* J) = (sg : ℤ) • (f a ᵥ* J) := by
      intro a
      apply h_step_20824.1
      rw [hf, map_zsmul]
      exact hsg a (f a) (hf a).symm
    let S : AddSubgroup (Fin 2 → ZMod p) :=
      { carrier := {a | aux_sym_9238 v aux_sym_3730 (e.symm (aux_sym_2971 a)) = 1}
        add_mem' := fun {a b} ha hb => by
          simp only [Set.mem_ofPred_eq, map_add] at *
          rw [aux_eq_lem_13078 v aux_sym_3730 hL aux_sym_6589 aux_sym_10268 _ _ hb, ha]
        zero_mem' := by simp [aux_eq_lem_4411 v aux_sym_3730 aux_sym_10268]
        neg_mem' := fun {a} ha => by
          simp only [Set.mem_ofPred_eq, map_neg] at *
          rw [aux_eq_lem_8187 v aux_sym_3730 hL aux_sym_6589 aux_sym_10268, ha] }
    have h_step_50922 : ∀ a, a ∈ S ↔ aux_sym_9238 v aux_sym_3730 (e.symm (aux_sym_2971 a)) = 1 := fun a => Iff.rfl
    have hS : S ≠ ⊤ := by
      obtain ⟨a, ha⟩ := h_step_20824.2 (e aux_sym_8380) (by rw [← map_nsmul, h_step_7235, map_zero])
      intro htop
      have : a ∈ S := htop ▸ AddSubgroup.mem_top a
      rw [h_step_50922, ha, e.symm_apply_apply] at this
      exact aux_sym_4786 this
    have aux_sym_3593 : ∀ a ∈ S, f a ∈ S := by
      intro a ha
      rw [h_step_50922] at ha ⊢
      rw [hf, hinv σ hσ, ha]
    have aux_sym_6094 : ∀ a, f a - a ∈ S ∨ f a + a ∈ S := by
      intro a
      have heq : aux_sym_9238 v aux_sym_3730 (e.symm (aux_sym_2971 (f a))) = aux_sym_9238 v aux_sym_3730 (e.symm (aux_sym_2971 a)) := by
        rw [hf, hinv σ hσ]
      rcases aux_sym_1760 v aux_sym_3730 hL aux_sym_6589 aux_sym_10268 _ _ heq with h1 | h1
      · right; rw [h_step_50922, map_add, map_add]; exact h1
      · left; rw [h_step_50922, map_sub, map_sub]; exact h1
    rcases aux_sym_1073 aux_sym_5952 f sg h_step_23171 S hS aux_sym_3593 aux_sym_6094 t ht with rfl | rfl
    · left; rw [h_step_25150, ZMod.val_one, pow_one]
    · right
      rw [h_step_25150, ← pow_succ]
      have hdvd : p ∣ (-1 : ZMod p).val + 1 := by
        rw [← ZMod.natCast_eq_zero_iff]
        push_cast [ZMod.natCast_val, ZMod.cast_id', id]
        ring
      obtain ⟨c, hc⟩ := hdvd
      rw [hc, pow_mul, h_step_35904, one_pow]
  have h1 := h_step_5122 ζ h_step_35904 hζ1 hpm1
  have h2 := WeierstrassNumberFieldNs5.finrank_le_of_prime_lem_3 w p hp
  omega

end AuxNs3019
