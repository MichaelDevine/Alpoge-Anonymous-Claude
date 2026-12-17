module

public import Proofs.Measure.MeasureMatrixDet9

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.Lift
open aux_sym_10020

section Shadow
variable {q q' : ℕ} (B : Box q q') (h : 2 ≤ q) (h' : 2 ≤ q')
include h h'
theorem log_eq_lem_13 : H (aux_sym_9859 B.I) = Real.log q + Real.log q' := by
  have : NeZero q := ⟨by omega⟩
  have : NeZero q' := ⟨by omega⟩
  have aux_sym_4795 := B.aux_sym_4795 h h'
  rw [← le_antisymm (aux_le_lem_9674 (of_finset_lem_335 _).1 (B.aux_lem_31701 h h').1) (aux_le_lem_9674 aux_sym_4795.1 (B.aux_lem_31701 h h').2), aux_sym_4795.H,
    Fintype.card_prod, ZMod.card, ZMod.card, Nat.cast_mul, Real.log_mul (NeZero.ne _) (NeZero.ne _)]

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} [W.IsDense]
theorem of_nnreal_lem_339 (hp : 7 ≤ p) (θ : ℝ≥0) {z : W.M.F} (hz : aux_sym_34 (aux_sym_352 B.X B.Y) z) : aux_sym_5078 θ B z =
    aux_decl_921 (aux_sym_9859 B.I) (aux_sym_5944 p (fun v => (aux_sym_1186 v : ℤ)) (fun v => B.g (aux_sym_1186 v) • z) 6 ⊞₂ θ • finsetDef_215 W B.I) := by
  have label : ∀ v, aux_sym_34 (aux_sym_9859 B.I) (B.g v • z) := fun v =>
    ((hz.mono (B.aux_lem_31701 h h').1).smul (B.g v)).mono fun ω ω' e => (B.aux_sym_9758 v).aux_decl_130.2 ω ω' e
  have fix : aux_sym_34 (aux_sym_9859 B.I) (aux_sym_5944 p (fun v => (aux_sym_1186 v : ℤ)) (fun v => B.g (aux_sym_1186 v) • z) 6) := fun g hg => by
    rw [eq_of_zmod_lem_316 (zmod_injective_lem hp)]
    exact congrArg (aux_sym_5944 p _ · 6) (funext fun v => label _ g hg)
  rw [aux_sym_5078, aux_eq_lem_11924 (B := aux_sym_788.aux_decl_51 B.I) (T := aux_sym_9859 B.I) rfl fix, aux_sym_788.aux_sym_191, aux_sym_788.aux_decl_51, one_smul]
end Shadow

theorem aux_le_lem_8409 {K : Type} [Field K] {W : AuxStruct53 K} {Γ : Type} (Z : aux_sym_1797 → Γ) (u : W.M.F) :
    aux_sym_2804 (aux_decl_921 Z u) ≤ aux_sym_2804 u := by
  have cc := (aux_lem_5172 (X := W.M.F) Z).1.aux_sym_571 (aux_lem_5172 Z).2
  have := (AuxNs355.aux_lem_19695 cc).dist_le_mul u 0
  rwa [AuxNs355.aux_eq_lem_16652 cc (aux_lem_5172 Z).1.zero, NNReal.coe_one, one_mul] at this

theorem aux_le_lem_6638 {s : Sc} (h : 0 ≤ s.lam) : (nnrealDef_214 s.aux_sym_36 s.lam : ℝ) ≤ 2 * s.lam := by
  have : 0 ≤ s.aux_sym_36 := sq_nonneg _
  rw [nnrealDef_214, Real.coe_toNNReal']
  exact max_le (by nlinarith) (by positivity)

variable {A : aux_sym_279} {d : AuxNs273 A} {C : ℝ} {C₀ : ℕ}

theorem zmod_eventually_le_lem_2 (hA : aux_decl_646 d C) (h₀ : 10 ≤ C₀) (c : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in aux_decl_282,
    ∀ (y : Fin 3 → A.M.F) (R D : ℝ) (I : Finset aux_sym_247) (θ : ℝ≥0), (∀ v, IsRat d (y v) R D) → R ≤ s.lam ^ c →
    D ≤ s.J → H (aux_sym_9859 I) ≤ s.t ^ 2 → θ ≤ 2 * s.lam →
    ∃ w, IsRat d w (3 * R + 2 * s.lam * s.t ^ 2 + 16) (3 * D + s.lam ^ C') ∧
      aux_sym_2804 w ≤ ∑ v, aux_sym_2804 (y v) + 2 * s.lam * √(H (aux_sym_9859 I)) + 8 ∧
      AuxNs6603 (s.aux_sym_1530 c) fun p : aux_sym_4191 C₀ s.J => ∀ yb : Fin 3 → (A.res p.1).M.F,
        dist (A.auxDef_6224 p.1 w) (aux_sym_5944 (K := AlgebraicClosure (ZMod p.1)) p.1 (fun v => (aux_sym_1186 v : ℤ)) yb 6 ⊞₂
          θ • finsetDef_215 (A.res p.1) I) ≤ ∑ v, dist (A.auxDef_6224 p.1 (y v)) (yb v) + 15 := by
  obtain ⟨C₁, aux_sym_843⟩ := zmod_eventually_le_lem_7 hA h₀ (c + 3)
  obtain ⟨C₂, neg⟩ := eventually_dist_le_lem_10 hA (c + 3)
  obtain ⟨C₃, box⟩ := eventually_dist_le_lem_9 hA h₀ (c + 3)
  set m := C₁ + C₂ + C₃ + 1
  refine ⟨m + 1, ?_⟩
  filter_upwards [aux_sym_843, neg, box, eventually_le_lem_19 18, aux_lem_28924 1 2, eventually_le_lem_51 2 m, eventually_le_lem_14 2, eventually_le_lem_50 2 1 (c + 1), eventually_le_lem_50 2 0 c,
    eventually_lt_lem_7] with s aux_sym_843 neg box hl aux_sym_4070 hm aux_sym_5952 h_step_52266 h_step_5053 ⟨_, _, pos, anti⟩ y R D I θ hy hR hD hI hθ
  have h1 : 1 ≤ s.lam := by linarith
  have aux_sym_9569 : ∀ {a b : ℕ}, a ≤ b → s.lam ^ a ≤ s.lam ^ b := pow_le_pow_right₀ h1
  have h_step_31902 : ∀ a, s.aux_sym_1530 a ≤ 1 := fun a => by simpa [Sc.aux_sym_1530] using anti (Nat.zero_le a)
  have step : ∀ a, 18 * s.lam ^ a ≤ s.lam ^ (a + 1) := fun a => by
    rw [pow_succ, mul_comm]
    gcongr
  have aux_sym_733 : 4 * s.J ≤ s.J ^ 3 := by nlinarith [mul_le_mul aux_sym_5952 aux_sym_5952 (by norm_num) (by linarith)]
  obtain ⟨h, rat, h_step_28250, h_step_42912⟩ := aux_sym_843 y R D hy (hR.trans (aux_sym_9569 (by omega))) hD
  obtain ⟨n₀, h_step_17242, aux_sym_8290⟩ := neg I hI
  have h_step_36505 : IsRat d (θ • n₀) (2 * s.lam * s.t ^ 2) (2 * s.lam ^ m) := by
    refine (h_step_17242.smul hA θ).mono (by gcongr) ?_
    calc θ * s.lam ^ C₂ ≤ 2 * s.lam * s.lam ^ C₂ := by gcongr
      _ = 2 * s.lam ^ (C₂ + 1) := by ring
      _ ≤ 2 * s.lam ^ m := by gcongr; omega
  have h_step_30982 : dist (θ • n₀) (θ • finsetDef_215 A.toAuxStruct53 I) ≤ 1 := by
    rw [aux_sym_10020.dist_eq_of_nnreal_lem]
    rw [pow_one] at h_step_52266
    exact le_trans (by gcongr) (h_step_52266.trans (h_step_31902 _))
  have pm : s.lam ^ C₁ ≤ s.lam ^ m ∧ s.lam ^ C₃ ≤ s.lam ^ m ∧ 0 ≤ s.lam ^ m :=
    ⟨aux_sym_9569 (by omega), aux_sym_9569 (by omega), by positivity⟩
  obtain ⟨w, h_step_50519, h_step_32571, h_step_45367⟩ := box h (θ • n₀) _ _ _ _ rat h_step_36505
    (by linarith [step c, aux_sym_9569 (show c + 1 ≤ c + 3 by omega), one_le_pow₀ (n := c) h1])
    (by nlinarith [step 2, aux_sym_9569 (show 2 + 1 ≤ c + 3 by omega)]) (by linarith) (by linarith)
  refine ⟨w, h_step_50519.mono (by linarith) (by linarith [step m]), ?_, (h_step_42912.aux_decl_400 h_step_45367).mono ?_ fun p ⟨h₁, h₂⟩ yb => ?_⟩
  · have aux_sym_1458 : aux_sym_2804 (finsetDef_215 A.toAuxStruct53 I) = √(H (aux_sym_9859 I)) := by
      rw [← (eq_of_finset_lem_109 (W := A.toAuxStruct53) I).2, Real.sqrt_sq (aux_sym_6881 _)]
    have h_step_29176 : aux_sym_2804 (θ • finsetDef_215 A.toAuxStruct53 I) ≤ 2 * s.lam * √(H (aux_sym_9859 I)) := by
      rw [aux_eq_lem_14871, aux_sym_1458]
      gcongr
    have := dist_lem_19 h (θ • n₀) 0 0
    rw [aux_sym_4274] at this
    unfold aux_sym_2804 at h_step_28250 h_step_29176 ⊢
    linarith [dist_triangle w (h ⊞₂ θ • n₀) 0, dist_triangle (θ • n₀) (θ • finsetDef_215 A.toAuxStruct53 I) 0, h_step_31902 (c + 3)]
  · rw [pow_zero, mul_one] at h_step_5053
    linarith [anti (show c + 0 + 1 ≤ c + 3 by omega)]
  · have h₃ := (aux_lem_20003 p.1 _ _).trans h_step_30982
    rw [aux_sym_279.eq_of_nnreal_lem_449 p.1 θ (finsetDef_215 _ I), eq_of_finset_lem_141] at h₃
    refine (dist_triangle _ _ _).trans ((add_le_add h₂ ((dist_lem_19 _ _ _ _).trans (add_le_add (h₁ yb) h₃))).trans ?_)
    linarith [h_step_31902 (c + 3)]

end aux_sym_4249.aux_sym_1256.Lift
