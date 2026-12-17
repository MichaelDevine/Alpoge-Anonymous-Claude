module
public import Proofs.Measure.MeasureMatrixDet33
public import Proofs.Measure.MeasurePrimeEventuallyDefs2
public import Proofs.Measure.MeasureZmodEventuallyLe5
public import Proofs.Measure.MeasureZmodPrimeEq25

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.Lift
variable [aux_sym_5167.aux_sym_2357.AuxNs34]
open aux_sym_10020
section Shadow
variable {q q' : ℕ} (B : Box q q') (h : 2 ≤ q) (h' : 2 ≤ q')
include h h'
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} [W.IsDense]
end Shadow
theorem _root_.aux_sym_5167.aux_sym_2357.aux_le_lem_6638 {s : Sc} (h : 0 ≤ s.lam) : (nnrealDef_214 (aux_sym_5167.aux_sym_2357.aux_sym_36 s) s.lam : ℝ) ≤ 2 * s.lam := by
  have : 0 ≤ (aux_sym_5167.aux_sym_2357.aux_sym_36 s) := sq_nonneg _
  rw [nnrealDef_214, Real.coe_toNNReal']
  exact max_le (by nlinarith) (by positivity)
variable {A : aux_sym_279} {d : AuxNs273 A} {C : ℝ} {C₀ : ℕ}
theorem _root_.aux_sym_5167.aux_sym_2357.zmod_eventually_le_lem_2 (hA : aux_decl_646 d C) (h₀ : 10 ≤ C₀) (c : ℕ)
    [aux_sym_5167.aux_sym_2357.aux_sym_5701 (C : ℝ)] (h_step_16647 : 6 * c + 27 ≤ aux_sym_5167.aux_sym_2357.AuxNs34.be) : ∃ C' : ℕ, C' = 6 * c + 27 ∧ (∀ᶠ s : Sc in aux_sym_5167.aux_sym_2357.aux_decl_282,
    ∀ (y : Fin 3 → A.M.F) (R D : ℝ) (I : Finset aux_sym_247) (θ : ℝ≥0), (∀ v, IsRat d (y v) R D) → R ≤ s.lam ^ c →
    D ≤ s.J → H (aux_sym_9859 I) ≤ (aux_sym_5167.aux_sym_2357.aux_decl_268 s) ^ 2 → θ ≤ 2 * s.lam →
    ∃ w, IsRat d w (3 * R + 2 * s.lam * (aux_sym_5167.aux_sym_2357.aux_decl_268 s) ^ 2 + 16) (3 * D + s.lam ^ C') ∧
      aux_sym_2804 w ≤ ∑ v, aux_sym_2804 (y v) + 2 * s.lam * √(H (aux_sym_9859 I)) + 8 ∧
      AuxNs6603 (s.aux_sym_1530 c) fun p : aux_sym_4191 C₀ s.J => ∀ yb : Fin 3 → (A.res p.1).M.F,
        dist (A.auxDef_6224 p.1 w) (aux_sym_5944 (K := AlgebraicClosure (ZMod p.1)) p.1 (fun v => (aux_sym_1186 v : ℤ)) yb 6 ⊞₂
          θ • finsetDef_215 (A.res p.1) I) ≤ ∑ v, dist (A.auxDef_6224 p.1 (y v)) (yb v) + 15) := by
  obtain ⟨C₁, h_step_21568, aux_sym_843⟩ := aux_sym_5167.aux_sym_2357.zmod_eventually_le_lem_7 hA h₀ (c + 3) (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega))
  obtain ⟨C₂, h_step_5753, neg⟩ := aux_sym_5167.aux_sym_2357.eventually_dist_le_lem_10 hA (c + 3) (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega))
  obtain ⟨C₃, h_step_2944, box⟩ := aux_sym_5167.aux_sym_2357.eventually_dist_le_lem_9 hA h₀ (c + 3) (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega))
  set m := C₁ + C₂ + C₃ + 1
  refine ⟨m + 1, by omega, ?_⟩
  filter_upwards [aux_sym_843,
    neg,
    box,
    aux_sym_5167.aux_sym_2357.eventually_le_lem_19 18 (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num)),
    aux_sym_5167.aux_sym_2357.aux_lem_28924 1 2 (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num)) (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega)),
    aux_sym_5167.aux_sym_2357.eventually_le_lem_51 2 m (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num)) (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega)),
    aux_sym_5167.aux_sym_2357.eventually_le_lem_14 2 (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num)),
    aux_sym_5167.aux_sym_2357.eventually_le_lem_50 2 1 (c + 1) (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num)),
    aux_sym_5167.aux_sym_2357.eventually_le_lem_50 2 0 c (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num)),
    aux_sym_5167.aux_sym_2357.eventually_lt_lem_7] with s aux_sym_843 neg box hl aux_sym_4070 hm aux_sym_5952 h_step_52266 h_step_5053 ⟨_, _, pos, anti⟩ y R D I θ hy hR hD hI hθ
  clear h_step_16647 h_step_21568 h_step_5753 h_step_2944
  have h1 : 1 ≤ s.lam := by linarith
  have aux_sym_9569 : ∀ {a b : ℕ}, a ≤ b → s.lam ^ a ≤ s.lam ^ b := pow_le_pow_right₀ h1
  have h_step_31902 : ∀ a, s.aux_sym_1530 a ≤ 1 := fun a => by simpa [Sc.aux_sym_1530] using anti (Nat.zero_le a)
  have step : ∀ a, 18 * s.lam ^ a ≤ s.lam ^ (a + 1) := fun a => by
    rw [pow_succ, mul_comm]
    gcongr
  have aux_sym_733 : 4 * s.J ≤ s.J ^ 3 := by nlinarith [mul_le_mul aux_sym_5952 aux_sym_5952 (by norm_num) (by linarith)]
  obtain ⟨h, rat, h_step_28250, h_step_42912⟩ := aux_sym_843 y R D hy (hR.trans (aux_sym_9569 (by omega))) hD
  obtain ⟨n₀, h_step_17242, aux_sym_8290⟩ := neg I hI
  have h_step_36505 : IsRat d (θ • n₀) (2 * s.lam * (aux_sym_5167.aux_sym_2357.aux_decl_268 s) ^ 2) (2 * s.lam ^ m) := by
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
