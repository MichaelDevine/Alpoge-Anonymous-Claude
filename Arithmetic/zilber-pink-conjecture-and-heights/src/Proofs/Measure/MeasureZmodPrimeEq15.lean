module
public import Proofs.Measure.MeasureZmodEventually10
public import Proofs.Measure.MeasureZmodEventuallyDefs10
import Proofs.Measure.MeasureMatrixEventuallyMem2
public import Proofs.Measure.MeasurePrimeEventuallyDefs2
public import Proofs.Measure.MeasureEventuallyFilterDefs
public import Proofs.Measure.MeasureZmodEventually2
public import Proofs.Measure.MeasureZmodPrimeEq51

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs423
variable [aux_sym_5167.aux_sym_2357.AuxNs34]
open aux_sym_10020
variable {A : aux_sym_279} {d : AuxNs273 A} {C : ℝ} {n C₀ : ℕ}
namespace AuxNs6177
variable {s : Sc} (h : aux_sym_5167.aux_sym_2357.AuxNs6177 s)
include h
theorem _root_.aux_sym_5167.aux_sym_2357.AuxNs6177.aux_sym_9989 : (s.aux_sym_9989 : ℝ) = s.lam := Real.coe_toNNReal _ h.aux_sym_9855.le
theorem _root_.aux_sym_5167.aux_sym_2357.AuxNs6177.aux_sym_7793 (r : ℕ) : ((aux_sym_5167.aux_sym_2357.aux_sym_7793 s) r : ℝ) = (aux_sym_5167.aux_sym_2357.aux_decl_268 s) ^ r := Real.coe_toNNReal _ (pow_pos h.aux_sym_2130 r).le
theorem _root_.aux_sym_5167.aux_sym_2357.AuxNs6177.aux_sym_6187 : 0 < (aux_sym_5167.aux_sym_2357.aux_sym_36 s) ∧ (aux_sym_5167.aux_sym_2357.aux_sym_36 s) ≤ 1 := ⟨h.aux_lt_lem_457 2, h.aux_le_lem_9100 (Nat.zero_le 2)⟩
theorem _root_.aux_sym_5167.aux_sym_2357.AuxNs6177.aux_le_lem_5672 : (aux_sym_11024 (aux_sym_5167.aux_sym_2357.aux_sym_36 s) s.lam : ℝ) ≤ 2 * s.lam := by
  have := h.aux_sym_6187
  have := h.aux_sym_9855
  rw [aux_sym_11024, aux_sym_231, Real.coe_toNNReal _ (by nlinarith)]
  nlinarith
theorem _root_.aux_sym_5167.aux_sym_2357.AuxNs6177.aux_sym_5122 : aux_sym_197 (aux_sym_5167.aux_sym_2357.aux_sym_36 s) ≤ (aux_sym_5167.aux_sym_2357.aux_sym_36 s) := by
  obtain ⟨h₀, h₁⟩ := h.aux_sym_6187
  refine (Real.log_le_sub_one_of_pos (div_pos (by linarith) (by linarith))).trans ?_
  rw [sub_le_iff_le_add, div_le_iff₀ (by linarith)]
  nlinarith
end AuxNs6177
def _root_.aux_sym_5167.aux_sym_2357.aux_sym_270 (s : Sc) (q : ℕ) : Prop := 400 * Real.log q ≤ (aux_sym_5167.aux_sym_2357.aux_decl_268 s) ^ 2
theorem _root_.aux_sym_5167.aux_sym_2357.eventually_lem_6 (n : ℕ) (h₀ : 10 ≤ C₀)
    [aux_sym_5167.aux_sym_2357.aux_sym_5701 (n : ℝ)] [aux_sym_5167.aux_sym_2357.aux_sym_5701 (C₀ : ℝ)] : ∀ᶠ s : Sc in aux_sym_5167.aux_sym_2357.aux_decl_282, ∀ k ≤ 2 * n + 51, aux_sym_5167.aux_sym_2357.aux_sym_270 s (s.aux_decl_53 n C₀ k) :=
  aux_sym_5167.aux_sym_2357.eventually_log_le_lem_9 n (C₀ := C₀) (by omega) _ le_rfl
theorem _root_.aux_sym_5167.aux_sym_2357.eventually_le_lem_2 (n : ℕ) (h₀ : 10 ≤ C₀)
    [aux_sym_5167.aux_sym_2357.aux_sym_5701 (n : ℝ)] : ∀ᶠ s : Sc in aux_sym_5167.aux_sym_2357.aux_decl_282, ∀ k l, 1 ≤ k →
    AuxNs2627 s n C₀ (aux_sym_1850 (aux_sym_271 (s.aux_decl_53 n C₀ k) l)) := by
  filter_upwards [aux_sym_5167.aux_sym_2357.zmod_eventually_le_lem_11 n (C₀ := C₀) (by omega),
    aux_sym_5167.aux_sym_2357.eventually_le_lem_3 n (C₀ := C₀) (by omega)] with s h_step_34073 hb k l hk
  refine h_step_34073 _ _ (le_trans ?_ (aux_lem_21235 hb hk)) (aux_lem_9040 (s.aux_le_lem_3922 n C₀ k) l)
  simp [Sc.aux_decl_53]
theorem _root_.aux_sym_5167.aux_sym_2357.zmod_eventually_le_lem_4 (n : ℕ) (h₀ : 10 ≤ C₀)
    [aux_sym_5167.aux_sym_2357.aux_sym_5701 (n : ℝ)] : ∀ᶠ s : Sc in aux_sym_5167.aux_sym_2357.aux_decl_282, ∀ k l, 1 ≤ k → ∀ p : aux_sym_4191 C₀ s.J,
    ∃ E : aux_sym_1797 → ZMod ((p.1 : ℕ) ^ n), aux_sym_7357 s E (aux_sym_1850 (aux_sym_271 (s.aux_decl_53 n C₀ k) l)) := by
  filter_upwards [aux_sym_5167.aux_sym_2357.eventually_le_lem_2 n h₀,
    aux_sym_5167.aux_sym_2357.zmod_eventually_exists_lem] with s h_step_34073 hat k l hk using hat (h_step_34073 k l hk)
theorem _root_.aux_sym_5167.aux_sym_2357.prime_eventually_le_lem (n : ℕ)
    [aux_sym_5167.aux_sym_2357.aux_sym_5701 (n : ℝ)] : ∀ᶠ s : Sc in aux_sym_5167.aux_sym_2357.aux_decl_282, ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p}
    (T : AuxStruct14 W n s.lam (aux_sym_5167.aux_sym_2357.aux_sym_36 s)), ∀ j ≤ n, ∀ E, AuxNs2909 E → aux_sym_2804 (T.G j E) ≤ 1 := by
  filter_upwards [aux_sym_5167.aux_sym_2357.eventually_lem_20,
    aux_sym_5167.aux_sym_2357.eventually_le_lem_54 n 0 0 (aux_sym_5167.aux_sym_2357.aux_le_lem_3223 (n : ℝ))] with s hs hn p _ _ W T j hj E hE
  rw [← sq_le_one_iff₀ (aux_sym_6881 _), (T.fld_2418 j hj E hE).1]
  have hj' : (j : ℝ) ≤ n := by exact_mod_cast hj
  calc (j : ℝ) * aux_sym_197 (aux_sym_5167.aux_sym_2357.aux_sym_36 s) ≤ j * (aux_sym_5167.aux_sym_2357.aux_sym_5656 s) 2 := mul_le_mul_of_nonneg_left hs.aux_sym_5122 (Nat.cast_nonneg _)
    _ ≤ n * (aux_sym_5167.aux_sym_2357.aux_sym_5656 s) 1 := mul_le_mul hj' (hs.aux_le_lem_9100 one_le_two) (hs.aux_lt_lem_457 _).le (Nat.cast_nonneg _)
    _ ≤ 1 := by simpa [aux_sym_5167.aux_sym_2357.aux_sym_5656] using hn
section Cone
variable {X : Type} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X]
variable [MulAction auxDef_4947 X] [IsIsometricSMul auxDef_4947 X] [SMulCommClass auxDef_4947 ℝ≥0 X]
end Cone
variable (hA : aux_decl_646 d C) (h₀ : 10 ≤ C₀)
include hA h₀
theorem _root_.aux_sym_5167.aux_sym_2357.zmod_eventually_le_lem (c : ℕ)
    [aux_sym_5167.aux_sym_2357.aux_sym_5701 (C : ℝ)] (h_step_16647 : 3 * c + 10 ≤ aux_sym_5167.aux_sym_2357.AuxNs34.be) : ∃ C' : ℕ, C' = 3 * c + 11 ∧ (∀ᶠ s : Sc in aux_sym_5167.aux_sym_2357.aux_decl_282, ∀ {q : ℕ} [NeZero q] (W : aux_sym_1797 → ZMod q) (u : A.M.F) (R D : ℝ),
    AuxNs2909 W → aux_sym_5167.aux_sym_2357.aux_sym_270 s q → IsRat d u R D → R ≤ s.lam ^ c → D ≤ s.J →
    ∃ v, IsRat d v (R + s.lam * (aux_sym_5167.aux_sym_2357.aux_decl_268 s) ^ 2 + 1) (D + s.lam ^ C') ∧ aux_sym_2804 v ≤ aux_sym_2804 u + s.lam * (aux_sym_5167.aux_sym_2357.aux_decl_268 s) / 20 + 2 ∧
      AuxNs6603 (s.aux_sym_1530 1) fun p : aux_sym_4191 C₀ s.J => dist (A.auxDef_6224 p.1 v) (A.auxDef_6224 p.1 u ⊞₂ s.aux_sym_9989 • aux_sym_9505 (A.res p.1) W) ≤ 2) := by
  obtain ⟨C₁, h_step_21568, hF⟩ := aux_sym_5167.aux_sym_2357.eventually_dist_le_lem_3 hA 1 (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega))
  obtain ⟨C₂, h_step_5753, aux_sym_903⟩ := aux_sym_5167.aux_sym_2357.eventually_dist_le_lem_9 hA h₀ (c + 2) (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega))
  refine ⟨C₁ + C₂ + 2, by omega, ?_⟩
  filter_upwards [aux_sym_5167.aux_sym_2357.eventually_lem_20,
    hF,
    aux_sym_903,
    aux_sym_5167.aux_sym_2357.eventually_le_lem_51 1 (C₁ + 1) (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num)) (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega))] with s hs hF aux_sym_903 aux_sym_5952 q _ W u R D hW hq hu hR hD
  clear h_step_16647 h_step_21568 h_step_5753
  have hH : 400 * H W ≤ (aux_sym_5167.aux_sym_2357.aux_decl_268 s) ^ 2 := by rwa [hW.H, ZMod.card]
  obtain ⟨F, h_step_15428, h_step_5222⟩ := hF W hW.1 (by linarith [aux_le_lem_8290 W])
  have h_step_46597 := h_step_15428.smul hA s.aux_sym_9989
  rw [hs.aux_sym_9989, ← pow_succ'] at h_step_46597
  have hl := hs.aux_sym_9855
  have ht := hs.aux_sym_2130
  obtain ⟨v, aux_sym_6589, aux_sym_3679, red⟩ := aux_sym_903 u _ _ _ _ _ hu h_step_46597 (hR.trans (hs.aux_sym_32 (by omega)))
    (by linarith [hs.aux_le_lem_10110, hs.aux_sym_32 (show 2 ≤ c + 2 by omega), show 0 < s.lam * (aux_sym_5167.aux_sym_2357.aux_decl_268 s) ^ 2 by positivity])
    (hD.trans (hs.aux_le_lem_6575)) (by linarith [hs.aux_le_lem_6575])
  refine ⟨v, aux_sym_6589.mono le_rfl ?_, ?_, red.mono (hs.aux_le_lem_7423 (by omega)) fun p hp => ?_⟩
  · linarith [hs.aux_le_lem_7807 (show C₁ + 1 < C₁ + C₂ + 2 by omega) (show C₂ < C₁ + C₂ + 2 by omega)]
  · have h_step_5656 : aux_sym_2804 (aux_sym_9505 A.toAuxStruct53 W) ≤ (aux_sym_5167.aux_sym_2357.aux_decl_268 s) / 20 :=
      abs_le_of_sq_le_sq' (by rw [aux_eq_lem_12804 hW.1]; linarith) (by positivity) |>.2
    have h_step_19111 : aux_sym_2804 (s.aux_sym_9989 • F) ≤ s.lam * ((aux_sym_5167.aux_sym_2357.aux_decl_268 s) / 20 + s.aux_sym_1530 1) := by
      rw [aux_eq_lem_14871, hs.aux_sym_9989]
      gcongr
      linarith [dist_le_lem_234 F (aux_sym_9505 A.toAuxStruct53 W)]
    linarith [dist_le_lem_234 v (u ⊞₂ s.aux_sym_9989 • F), aux_le_lem_3726 u (s.aux_sym_9989 • F), hs.aux_le_lem_8966 (c + 2), hs.aux_eq_lem_7246]
  · have h_step_23599 : dist (A.auxDef_6224 p.1 (s.aux_sym_9989 • F)) (s.aux_sym_9989 • aux_sym_9505 (A.res p.1) W) ≤ 1 := by
      rw [aux_sym_279.eq_of_nnreal_lem_449, aux_sym_10020.dist_eq_of_nnreal_lem, hs.aux_sym_9989, ← aux_eq_lem_6944 p.1 hW.1, ← hs.aux_eq_lem_7246]
      gcongr
      exact (aux_lem_20003 p.1 _ _).trans h_step_5222
    have := dist_lem_19 (A.auxDef_6224 p.1 u) (A.auxDef_6224 p.1 (s.aux_sym_9989 • F)) (A.auxDef_6224 p.1 u) (s.aux_sym_9989 • aux_sym_9505 (A.res p.1) W)
    rw [dist_self] at this
    linarith [dist_triangle (A.auxDef_6224 p.1 v) (A.auxDef_6224 p.1 u ⊞₂ A.auxDef_6224 p.1 (s.aux_sym_9989 • F))
      (A.auxDef_6224 p.1 u ⊞₂ s.aux_sym_9989 • aux_sym_9505 (A.res p.1) W), hs.aux_le_lem_8966 (c + 2)]
theorem _root_.aux_sym_5167.aux_sym_2357.zmod_eventually_le_lem_12 (r k c : ℕ) (hk : 1 ≤ k)
    [aux_sym_5167.aux_sym_2357.aux_sym_5701 (C : ℝ)] (h_step_10728 : r + 1 ≤ aux_sym_5167.aux_sym_2357.AuxNs34.al) (h_step_16647 : 30 * k + 79 ≤ aux_sym_5167.aux_sym_2357.AuxNs34.be) (h_step_9002 : c + 3 * k + 17 ≤ aux_sym_5167.aux_sym_2357.AuxNs34.be) : ∃ C' : ℕ, C' = c + 33 * k + 93 ∧ (∀ᶠ s : Sc in aux_sym_5167.aux_sym_2357.aux_decl_282, ∀ (𝒮 : aux_sym_5167.aux_sym_2357.AuxStruct302 A n C₀ s) {Γ : Type} (Z : aux_sym_1797 → Γ)
    {q : ℕ} [NeZero q] (W : aux_sym_1797 → ZMod q) (y : A.M.F) (yo : ∀ p, (𝒮 p).W.M.F), Loc Z → AuxNs2909 W → aux_sym_5167.aux_sym_2357.aux_sym_270 s q →
    IsRat d y (s.lam ^ k) (s.lam ^ c) → ∃ w, IsRat d w (s.lam ^ (k + 1)) (s.lam ^ C') ∧ AuxNs6603 (2 * s.aux_sym_1530 1) fun p =>
      dist (A.auxDef_6224 p.1 w) ((𝒮 p).aux_decl_62 (aux_decl_921 Z ((aux_sym_5167.aux_sym_2357.aux_sym_7793 s) r • yo p ⊞₂ s.aux_sym_9989 • aux_sym_9505 (𝒮 p).W W))) ≤
        (aux_sym_5167.aux_sym_2357.aux_decl_268 s) ^ r * dist (A.auxDef_6224 p.1 y) ((𝒮 p).aux_decl_62 (yo p)) + 3) := by
  obtain ⟨C₁, h_step_21568, aux_sym_903⟩ := aux_sym_5167.aux_sym_2357.zmod_eventually_le_lem hA h₀ (k + 1) (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega))
  obtain ⟨C₂, h_step_5753, h_step_23906⟩ := aux_sym_5167.aux_sym_2357.eventually_dist_le_lem_13 (n := n) hA h₀ (k + 1) (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega))
  refine ⟨c + C₁ + C₂ + 2, by omega, ?_⟩
  filter_upwards [aux_sym_5167.aux_sym_2357.eventually_lem_20,
    aux_sym_903,
    h_step_23906,
    aux_sym_5167.aux_sym_2357.aux_lem_28924 4 r (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num)) (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega)),
    aux_sym_5167.aux_sym_2357.eventually_le_lem_51 1 (c + C₁ + 2) (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num)) (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega))]
    with s hs aux_sym_903 h_step_23906 hr aux_sym_5952 𝒮 Γ Z q _ W y yo aux_sym_5944 hW hq hy
  clear h_step_10728 h_step_16647 h_step_9002 h_step_21568 h_step_5753
  have h_step_2562 := hy.smul hA ((aux_sym_5167.aux_sym_2357.aux_sym_7793 s) r)
  rw [hs.aux_sym_7793] at h_step_2562
  have weight : ∀ m, 4 * ((aux_sym_5167.aux_sym_2357.aux_decl_268 s) ^ r * s.lam ^ m) ≤ s.lam ^ (m + 1) := fun m => by
    rw [pow_succ', ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hr (pow_pos hs.aux_sym_9855 m).le
  have hrange : (aux_sym_5167.aux_sym_2357.aux_decl_268 s) ^ r * s.lam ^ k + s.lam * (aux_sym_5167.aux_sym_2357.aux_decl_268 s) ^ 2 + 1 + 1 ≤ s.lam ^ (k + 1) := by
    linarith [weight k, hs.aux_le_lem_10110, hs.aux_sym_32 (show 2 ≤ k + 1 by omega), hs.aux_lem_5955 (show 0 < k + 1 by omega),
      pow_zero s.lam]
  have h_step_43670 : (aux_sym_5167.aux_sym_2357.aux_decl_268 s) ^ r * s.lam ^ c + s.lam ^ C₁ ≤ s.lam ^ (c + C₁ + 1) := by
    linarith [weight c, hs.aux_sym_32 (show c + 1 ≤ c + C₁ + 1 by omega), hs.aux_lem_5955 (show C₁ < c + C₁ + 1 by omega),
      hs.aux_le_lem_73 (c + C₁ + 1)]
  have hJ' : s.lam ^ (c + C₁ + 1) ≤ s.J := by linarith [hs.aux_sym_32 (show c + C₁ + 1 ≤ c + C₁ + 2 by omega)]
  have hlt : 0 < s.lam * (aux_sym_5167.aux_sym_2357.aux_decl_268 s) ^ 2 := mul_pos hs.aux_sym_9855 (pow_pos hs.aux_sym_2130 2)
  obtain ⟨v, aux_sym_6589, -, h_step_26964⟩ := aux_sym_903 W _ _ _ hW hq h_step_2562 (by linarith) (by linarith [hs.aux_le_lem_73 C₁])
  obtain ⟨w, hw, -, h_step_14016⟩ := h_step_23906 𝒮 Z v _ _ (fun p => (aux_sym_5167.aux_sym_2357.aux_sym_7793 s) r • yo p ⊞₂ s.aux_sym_9989 • aux_sym_9505 (𝒮 p).W W) aux_sym_5944 aux_sym_6589 (by linarith)
    (by linarith [hs.aux_le_lem_6993])
  refine ⟨w, hw.mono hrange ?_, (h_step_26964.aux_decl_400 h_step_14016).mono ?_ fun p hp => ?_⟩
  · exact (add_le_add_left h_step_43670 _).trans (hs.aux_le_lem_7807 (by omega) (by omega))
  · linarith [hs.aux_le_lem_7423 (show 1 ≤ k + 1 by omega)]
  · have := dist_lem_19 (A.auxDef_6224 p.1 ((aux_sym_5167.aux_sym_2357.aux_sym_7793 s) r • y)) (s.aux_sym_9989 • aux_sym_9505 (A.res p.1) W) ((aux_sym_5167.aux_sym_2357.aux_sym_7793 s) r • (𝒮 p).aux_decl_62 (yo p))
      (s.aux_sym_9989 • aux_sym_9505 (A.res p.1) W)
    rw [dist_self, aux_sym_279.eq_of_nnreal_lem_449, aux_sym_10020.dist_eq_of_nnreal_lem, hs.aux_sym_7793, ← aux_sym_279.eq_of_nnreal_lem_449] at this
    have h_step_3314 : (𝒮 p).aux_decl_62 ((aux_sym_5167.aux_sym_2357.aux_sym_7793 s) r • yo p ⊞₂ s.aux_sym_9989 • aux_sym_9505 (𝒮 p).W W) =
        (aux_sym_5167.aux_sym_2357.aux_sym_7793 s) r • (𝒮 p).aux_decl_62 (yo p) ⊞₂ s.aux_sym_9989 • aux_sym_9505 (A.res p.1) W := by
      rw [AuxNs2966.aux_eq_lem_1073, AuxNs2966.eq_of_nnreal_lem_250, AuxNs2966.eq_of_nnreal_lem_250, AuxNs2966.aux_eq_lem_12468 _ hW.1]
    have h₂ := hp.2
    rw [h_step_3314] at h₂
    linarith [hp.1, hs.aux_le_lem_8966 (k + 1), dist_triangle (A.auxDef_6224 p.1 v)
      (A.auxDef_6224 p.1 ((aux_sym_5167.aux_sym_2357.aux_sym_7793 s) r • y) ⊞₂ s.aux_sym_9989 • aux_sym_9505 (A.res p.1) W) ((aux_sym_5167.aux_sym_2357.aux_sym_7793 s) r • (𝒮 p).aux_decl_62 (yo p) ⊞₂ s.aux_sym_9989 • aux_sym_9505 (A.res p.1) W)]
end aux_sym_4249.aux_sym_1256.AuxNs423
