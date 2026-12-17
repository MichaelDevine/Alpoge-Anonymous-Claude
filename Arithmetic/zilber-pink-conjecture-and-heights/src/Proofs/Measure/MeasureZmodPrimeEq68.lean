module

public import Proofs.Measure.MeasureMatrixDet34

namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.aux_sym_788
export _root_.aux_sym_4249.aux_sym_1256.aux_sym_788 (aux_sym_191)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.aux_sym_788
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
export _root_.aux_sym_4249.aux_sym_1256 (aux_le_lem_9674 aux_eq_lem_11924 eventually_le_lem_50 eventually_dist_le_lem_9 eventually_dist_le_lem_10 eq_of_finset_lem_141)
export _root_.aux_sym_4249.aux_sym_1256 (eq_of_finset_lem_109 of_finset_lem_335)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.Sc
export _root_.aux_sym_4249.aux_sym_1256.Sc (aux_sym_36)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.Sc
namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.Lift
open _root_.aux_sym_4249 _root_.aux_sym_4249.aux_sym_1256
open aux_sym_10020

section Shadow
variable {q q' : ℕ} (B : Box q q') (h : 2 ≤ q) (h' : 2 ≤ q')
include h h'
theorem log_eq_lem_13 : H (aux_sym_9859 B.I) = Real.log q + Real.log q' := by
  have : NeZero q := ⟨by omega⟩
  have : NeZero q' := ⟨by omega⟩
  have u := B.aux_sym_4795 h h'
  have e : H (aux_sym_9859 B.I) = H (aux_sym_352 B.X B.Y) :=
    le_antisymm (aux_le_lem_9674 u.1 (B.aux_lem_31701 h h').2) (aux_le_lem_9674 (of_finset_lem_335 _).1 (B.aux_lem_31701 h h').1)
  rw [e, u.H, Fintype.card_prod, ZMod.card, ZMod.card, Nat.cast_mul,
    Real.log_mul (by positivity) (by positivity)]

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} [W.IsDense]
theorem of_nnreal_lem_339 (hp : 7 ≤ p) (θ : ℝ≥0) {z : W.M.F} (hz : aux_sym_34 (aux_sym_352 B.X B.Y) z) : aux_sym_5078 θ B z =
    aux_decl_921 (aux_sym_9859 B.I) (aux_sym_5944 p (fun v => (aux_sym_1186 v : ℤ)) (fun v => B.g (aux_sym_1186 v) • z) 6 ⊞₂ θ • finsetDef_215 W B.I) := by
  have fix : ∀ v, aux_sym_34 (aux_sym_9859 B.I) (B.g (aux_sym_1186 v) • z) := fun v => (hz.smul _).mono fun ω ω' e => by
    obtain ⟨ex, aux_sym_5223⟩ := Prod.ext_iff.1 ((B.aux_lem_31701 h h').1 ω ω' e)
    change (aux_decl_574 _ B.X ω, aux_decl_574 _ B.Y ω) = (aux_decl_574 _ B.X ω', aux_decl_574 _ B.Y ω')
    rw [B.aux_sym_3776, B.aux_sym_2423]
    simp only [aux_sym_76, aux_sym_1850, show aux_sym_271 q B.aux_sym_7812 ω = _ from ex, show aux_sym_271 q' B.aux_sym_4378 ω = _ from aux_sym_5223]
  rw [aux_sym_5078, aux_eq_lem_11924 (B := aux_sym_788.aux_decl_51 B.I) (eq_of_finset_lem_348 _) (of_zmod_lem_33 (zmod_injective_lem hp) fix 6), aux_sym_788.aux_sym_191, aux_sym_788.aux_decl_51,
    one_smul]

end Shadow

theorem aux_le_lem_8409 {K : Type} [Field K] {W : AuxStruct53 K} {Γ : Type} (Z : aux_sym_1797 → Γ) (u : W.M.F) :
    aux_sym_2804 (aux_decl_921 Z u) ≤ aux_sym_2804 u := by
  have cc := (aux_lem_5172 (X := W.M.F) Z).1.aux_sym_571 (aux_lem_5172 Z).2
  have z0 : aux_decl_921 Z (0 : W.M.F) = 0 := AuxNs355.aux_eq_lem_16652 cc fun g _ => aux_sym_9332 g
  have := (AuxNs355.aux_lem_19695 cc).dist_le_mul u 0
  rw [NNReal.coe_one, one_mul] at this
  change dist (aux_decl_921 Z u) (aux_decl_921 Z 0) ≤ dist u 0 at this
  simpa [aux_sym_2804, z0] using this

theorem aux_le_lem_6638 {s : Sc} (h : 0 ≤ s.lam) : (nnrealDef_214 s.aux_sym_36 s.lam : ℝ) ≤ 2 * s.lam := by
  have : 0 ≤ s.aux_sym_36 := by unfold Sc.aux_sym_36; positivity
  rw [nnrealDef_214, Real.coe_toNNReal']
  exact max_le (by nlinarith) (by linarith)

variable {A : aux_sym_279} {d : AuxNs273 A} {C : ℝ} {C₀ : ℕ}

theorem zmod_eventually_le_lem_2 (hA : aux_decl_646 d C) (h₀ : 10 ≤ C₀) (c : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in aux_decl_282,
    ∀ (y : Fin 3 → A.M.F) (R D : ℝ) (I : Finset aux_sym_247) (θ : ℝ≥0), (∀ v, IsRat d (y v) R D) →
    R ≤ s.lam ^ c → D ≤ s.J → H (aux_sym_9859 I) ≤ s.t ^ 2 → θ ≤ 2 * s.lam →
    ∃ w, IsRat d w (3 * R + 2 * s.lam * s.t ^ 2 + 16) (3 * D + s.lam ^ C') ∧
      aux_sym_2804 w ≤ ∑ v, aux_sym_2804 (y v) + 2 * s.lam * √(H (aux_sym_9859 I)) + 8 ∧
      AuxNs6603 (s.aux_sym_1530 c) fun p : aux_sym_4191 C₀ s.J => ∀ yb : Fin 3 → (A.res p.1).M.F,
        dist (A.auxDef_6224 p.1 w) (aux_sym_5944 (K := AlgebraicClosure (ZMod p.1)) p.1 (fun v => (aux_sym_1186 v : ℤ)) yb 6 ⊞₂
          θ • finsetDef_215 (A.res p.1) I) ≤ ∑ v, dist (A.auxDef_6224 p.1 (y v)) (yb v) + 15 := by
  obtain ⟨C₁, aux_sym_843⟩ := zmod_eventually_le_lem_7 hA h₀ (c + 1)
  obtain ⟨C₂, neg⟩ := eventually_dist_le_lem_10 hA (c + 2)
  obtain ⟨C₃, box⟩ := eventually_dist_le_lem_9 hA h₀ (c + 4)
  refine ⟨C₁ + C₂ + C₃ + 5, ?_⟩
  filter_upwards [aux_sym_843, neg, box, eventually_lem_13, eventually_le_lem_19 18, eventually_le_lem_51 2 (C₁ + C₂ + 1), eventually_le_lem_50 2 0 c,
    eventually_le_lem_50 2 1 c, eventually_lt_lem_7] with s aux_sym_843 neg box ⟨t2, aux_sym_4070, h_step_25173⟩ h_step_9172 aux_sym_2813 ti1 ti2 ⟨_, _, tpos, h_step_55287⟩
    y R D I θ hy hR hD hH hθ
  replace ti1 : 2 * s.aux_sym_1530 (c + 1) ≤ s.aux_sym_1530 c := by simpa using ti1
  replace ti2 : 2 * s.lam * s.aux_sym_1530 (c + 2) ≤ s.aux_sym_1530 c := by simpa using ti2
  have aux_sym_9569 : ∀ a b, a ≤ b → s.lam ^ a ≤ s.lam ^ b := fun a b => pow_le_pow_right₀ (by linarith)
  have aux_sym_4613 : s.aux_sym_1530 c ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))
  have lc := aux_sym_9569 0 c c.zero_le
  have aux_sym_517 : (0 : ℝ) ≤ θ := θ.2
  have h_step_35819 : (θ : ℝ) * s.t ^ 2 ≤ 2 * s.lam * s.t ^ 2 := by gcongr
  have aux_sym_3490 : 2 * s.lam * s.t ^ 2 ≤ s.lam ^ 4 := by
    nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) aux_sym_4070 2) (by positivity :
      (0 : ℝ) ≤ 2 * s.lam), mul_le_mul_of_nonneg_right h_step_9172 (by positivity : (0 : ℝ) ≤ s.lam ^ 3)]
  have h_step_35593 : 18 ≤ s.lam ^ 4 := h_step_9172.trans (le_self_pow₀ (by linarith) (by norm_num))
  have aux_sym_5891 : 4 * s.J ≤ s.J ^ 3 := by nlinarith [mul_le_mul h_step_25173 h_step_25173 (by linarith) (by linarith)]
  obtain ⟨w₁, r₁, n₁, m₁⟩ := aux_sym_843 y R D hy (hR.trans (aux_sym_9569 _ _ (by omega))) hD
  obtain ⟨w₂, r₂, d₂⟩ := neg I hH
  have h_step_39674 : (θ : ℝ) * s.lam ^ C₂ ≤ 2 * s.lam ^ (C₂ + 1) := by
    rw [pow_succ]; nlinarith [pow_pos (by linarith : (0 : ℝ) < s.lam) C₂]
  obtain ⟨w, r, aux_sym_1254, m⟩ := box w₁ (θ • w₂) _ _ _ _ r₁ (r₂.smul hA θ)
    (by rw [pow_add]; nlinarith [mul_le_mul_of_nonneg_left h_step_35593 (by linarith : 0 ≤ s.lam ^ c)])
    (by rw [pow_add]; nlinarith [le_mul_of_one_le_left (by positivity : (0 : ℝ) ≤ s.lam ^ 4) lc])
    (by nlinarith [aux_sym_9569 C₁ (C₁ + C₂ + 1) (by omega)])
    (by nlinarith [aux_sym_9569 (C₂ + 1) (C₁ + C₂ + 1) (by omega)])
  have nn : aux_sym_2804 (finsetDef_215 A.toAuxStruct53 I) = √(H (aux_sym_9859 I)) := by
    rw [← (eq_of_finset_lem_109 (W := A.toAuxStruct53) I).2, Real.sqrt_sq (aux_sym_6881 _)]
  have nb := dist_triangle_left (w₁ ⊞₂ θ • w₂) 0 w₁
  have n₂ := dist_triangle w₂ (finsetDef_215 A.toAuxStruct53 I) 0
  have n₀ := dist_triangle w (w₁ ⊞₂ θ • w₂) 0
  rw [dist_eq_lem_127] at nb
  change aux_sym_2804 _ ≤ aux_sym_2804 (θ • w₂) + aux_sym_2804 _ at nb
  change aux_sym_2804 w₂ ≤ _ + aux_sym_2804 _ at n₂
  change aux_sym_2804 w ≤ _ + aux_sym_2804 _ at n₀
  rw [aux_eq_lem_14871] at nb
  have e2 := mul_le_mul_of_nonneg_right hθ (tpos (c + 2)).le
  have aux_sym_8421 : s.aux_sym_1530 (c + 4) ≤ s.aux_sym_1530 (c + 1) := h_step_55287 (by omega)
  refine ⟨w, r.mono (by linarith) ?_, ?_, (m₁.aux_decl_400 m).mono (by linarith) fun p ⟨h1, h2⟩ yb => ?_⟩
  · rw [show C₁ + C₂ + C₃ + 5 = C₁ + C₂ + C₃ + 1 + 4 by omega, pow_add]
    linarith [mul_le_mul_of_nonneg_left (by linarith : (4 : ℝ) ≤ s.lam ^ 4)
      (by positivity : (0 : ℝ) ≤ s.lam ^ (C₁ + C₂ + C₃ + 1)),
      aux_sym_9569 C₁ (C₁ + C₂ + C₃ + 1) (by omega), aux_sym_9569 (C₂ + 1) (C₁ + C₂ + C₃ + 1) (by omega),
      aux_sym_9569 C₃ (C₁ + C₂ + C₃ + 1) (by omega)]
  · have h_step_29176 := mul_le_mul_of_nonneg_left (n₂.trans (add_le_add d₂ nn.le)) aux_sym_517
    rw [mul_add] at h_step_29176
    linarith [mul_le_mul_of_nonneg_right hθ (Real.sqrt_nonneg (H (aux_sym_9859 I)))]
  · have e1 : dist (A.auxDef_6224 p.1 (θ • w₂)) (θ • finsetDef_215 (A.res p.1) I) ≤ θ * s.aux_sym_1530 (c + 2) := by
      rw [aux_sym_279.eq_of_nnreal_lem_449, aux_sym_10020.dist_eq_of_nnreal_lem, ← eq_of_finset_lem_141]
      exact mul_le_mul_of_nonneg_left ((aux_lem_20003 _ _ _).trans d₂) aux_sym_517
    have k := add_le_add (h1 yb) e1
    refine (dist_triangle _ _ _).trans ((add_le_add h2 (dist_lem_19 _ _ _ _)).trans ?_)
    linarith only [k, aux_sym_8421, ti1, ti2, e2, aux_sym_4613]

end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.Lift
