module

public import Proofs.Measure.MeasureZmodEventually12
public import Proofs.Measure.MeasureZmodEventuallyDefs10
import Proofs.Measure.MeasureMatrixEventuallyMem2

namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs423
export _root_.aux_sym_4249.aux_sym_1256.AuxNs423 (AuxNs6177 eventually_lem_20 eventually_log_le_lem_9 aux_lem_9040)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs423
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
export _root_.aux_sym_4249.aux_sym_1256 (aux_decl_646 eventually_dist_le_lem_3 eventually_dist_le_lem_9 aux_eq_lem_6944 aux_lem_20003)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.Sc
export _root_.aux_sym_4249.aux_sym_1256.Sc (aux_sym_36 aux_sym_1530)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.Sc
namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs423
open _root_.aux_sym_4249 _root_.aux_sym_4249.aux_sym_1256 _root_.aux_sym_4249.aux_sym_1256.AuxNs423
open aux_sym_10020

variable {A : aux_sym_279} {d : AuxNs273 A} {C : ℝ} {n C₀ : ℕ}

namespace AuxNs6177
open _root_.aux_sym_4249.aux_sym_1256.AuxNs423.AuxNs6177
variable {s : Sc} (h : AuxNs6177 s)
include h
theorem aux_sym_9989 : (s.aux_sym_9989 : ℝ) = s.lam := Real.coe_toNNReal _ h.aux_sym_9855.le

theorem aux_sym_7793 (r : ℕ) : (s.aux_sym_7793 r : ℝ) = s.t ^ r := Real.coe_toNNReal _ (pow_nonneg h.aux_sym_2130.le r)

theorem aux_sym_6187 : 0 < s.aux_sym_36 ∧ s.aux_sym_36 ≤ 1 := by
  have ht : 1 ≤ s.t := by linarith [h.t]
  exact ⟨by unfold Sc.aux_sym_36; positivity, pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ ht)⟩

theorem aux_le_lem_5672 : (aux_sym_11024 s.aux_sym_36 s.lam : ℝ) ≤ 2 * s.lam := by
  rw [aux_sym_11024, Real.coe_toNNReal', aux_sym_231]
  exact max_le (by nlinarith [h.aux_sym_6187, h.aux_sym_9855]) (by linarith [h.aux_sym_9855])

theorem aux_sym_5122 : aux_sym_197 s.aux_sym_36 ≤ s.aux_sym_36 := by
  obtain ⟨h0, h1⟩ := h.aux_sym_6187
  have hd : 0 < 1 - s.aux_sym_36 / 4 := by linarith
  rw [aux_sym_197]
  refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
  rw [div_sub_one hd.ne', div_le_iff₀ hd]
  nlinarith

end AuxNs6177

def aux_sym_270 (s : Sc) (q : ℕ) : Prop := 400 * Real.log q ≤ s.t ^ 2
theorem eventually_lem_6 (n : ℕ) (h₀ : 10 ≤ C₀) :
    ∀ᶠ s : Sc in aux_decl_282, ∀ k ≤ 2 * n + 51, aux_sym_270 s (s.aux_decl_53 n C₀ k) :=
  (eventually_log_le_lem_9 n (by omega) (2 * n + 51)).mono fun _ h k hk => h k hk

theorem aux_lem_7908 (n j : ℕ) : ex n j + 1 ≤ 2 * n + 51 := by
  unfold ex; omega

theorem aux_le_lem_5493 (n j : ℕ) : 1 ≤ ex n j := by
  unfold ex; omega

theorem aux_lem_21235 {s : Sc} (h : 1 ≤ s.aux_sym_363 n C₀) {k k' : ℕ} (hk : k ≤ k') :
    s.aux_decl_53 n C₀ k ≤ s.aux_decl_53 n C₀ k' :=
  Nat.add_le_add_right (Nat.pow_le_pow_right h hk) 2

theorem eventually_le_lem_2 (n : ℕ) (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in aux_decl_282, ∀ k l, 1 ≤ k →
    AuxNs2627 s n C₀ (aux_sym_1850 (aux_sym_271 (s.aux_decl_53 n C₀ k) l)) := by
  filter_upwards [zmod_eventually_le_lem_11 n (C₀ := C₀) (by omega)] with s aux_sym_1480 k l hk
  exact aux_sym_1480 _ _ ((Nat.le_self_pow (by omega) _).trans (Nat.le_add_right _ _))
    (aux_lem_9040 (Nat.le_add_left 2 _) l)

theorem zmod_eventually_le_lem_4 (n : ℕ) (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in aux_decl_282, ∀ k l, 1 ≤ k → ∀ p : aux_sym_4191 C₀ s.J,
    ∃ E : aux_sym_1797 → ZMod ((p.1 : ℕ) ^ n), aux_sym_7357 s E (aux_sym_1850 (aux_sym_271 (s.aux_decl_53 n C₀ k) l)) := by
  filter_upwards [eventually_le_lem_2 n h₀, AuxNs2627.hat] with s aux_sym_1480 hat k l hk p using hat (aux_sym_1480 k l hk) p

theorem prime_eventually_le_lem (n : ℕ) : ∀ᶠ s : Sc in aux_decl_282, ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p}
    (T : AuxStruct14 W n s.lam s.aux_sym_36), ∀ j ≤ n, ∀ E, AuxNs2909 E → aux_sym_2804 (T.G j E) ≤ 1 := by
  filter_upwards [eventually_lem_20, aux_lem_1510 n] with s h hn p _ _ W T j hj E hE
  have h0 : 0 ≤ aux_sym_197 s.aux_sym_36 := by
    rw [aux_sym_197]; apply Real.log_nonneg
    rw [le_div_iff₀ (by linarith [h.aux_sym_6187.2])]; linarith [h.aux_sym_6187.1]
  have hη : (j : ℝ) * aux_sym_197 s.aux_sym_36 ≤ 1 :=
    calc (j : ℝ) * aux_sym_197 s.aux_sym_36 ≤ s.t * s.aux_sym_36 := by
          gcongr; exacts [h.aux_sym_2130.le, (Nat.cast_le.2 hj).trans hn, h.aux_sym_5122]
      _ = s.t⁻¹ := by rw [Sc.aux_sym_36, ← Sc.t]; field_simp [h.aux_sym_2130.ne']
      _ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [h.t])
  nlinarith [(T.fld_2418 j hj E hE).1, aux_sym_6881 (T.G j E)]

section Cone
variable {X : Type} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X]
omit [AuxNs355 X] in
theorem dist_le_lem_234 (x y : X) : aux_sym_2804 x ≤ aux_sym_2804 y + dist x y := by
  rw [aux_sym_2804, aux_sym_2804, add_comm]; exact dist_triangle x y 0

theorem aux_le_lem_3726 (x y : X) : aux_sym_2804 (x ⊞₂ y) ≤ aux_sym_2804 x + aux_sym_2804 y := by
  nlinarith [aux_eq_lem_15214 x y, aux_le_lem_2748 x y, le_abs_self (aux_sym_6129 x y), aux_sym_6881 (x ⊞₂ y),
    aux_sym_6881 x, aux_sym_6881 y]

variable [MulAction auxDef_4947 X] [IsIsometricSMul auxDef_4947 X] [SMulCommClass auxDef_4947 ℝ≥0 X]
theorem aux_lem_12094 {Γ : Type} (Z : aux_sym_1797 → Γ) (u : X) : aux_sym_34 Z (aux_decl_921 Z u) :=
  AuxNs355.aux_sym_5184 ((aux_lem_5172 Z).1.aux_sym_571 (aux_lem_5172 Z).2) u

theorem aux_sym_10174 {Γ : Type} (Z : aux_sym_1797 → Γ) : aux_sym_34 Z (0 : X) :=
  fun g _ => aux_sym_9332 g

end Cone

variable (hA : aux_decl_646 d C) (h₀ : 10 ≤ C₀)
include hA h₀
theorem zmod_eventually_le_lem (c : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in aux_decl_282, ∀ {q : ℕ} [NeZero q] (W : aux_sym_1797 → ZMod q)
    (u : A.M.F) (R D : ℝ), AuxNs2909 W → aux_sym_270 s q → IsRat d u R D → R ≤ s.lam ^ c → D ≤ s.J →
    ∃ v, IsRat d v (R + s.lam * s.t ^ 2 + 1) (D + s.lam ^ C') ∧
      aux_sym_2804 v ≤ aux_sym_2804 u + s.lam * s.t / 20 + 2 ∧ AuxNs6603 (s.aux_sym_1530 1) fun p : aux_sym_4191 C₀ s.J =>
        dist (A.auxDef_6224 p.1 v) (A.auxDef_6224 p.1 u ⊞₂ s.aux_sym_9989 • aux_sym_9505 (A.res p.1) W) ≤ 2 := by
  obtain ⟨aux_sym_10302, hF0⟩ := eventually_dist_le_lem_3 hA 2
  obtain ⟨aux_sym_5273, hB0⟩ := eventually_dist_le_lem_9 hA h₀ (c + 3)
  refine ⟨aux_sym_10302 + aux_sym_5273 + 2, ?_⟩
  filter_upwards [hF0, hB0, eventually_lem_20, eventually_le_lem_51 1 (aux_sym_10302 + 1)] with s hF hB h aux_sym_5952 q _ W u R D hW hq hu hR hD
  clear hF0 hB0
  have hl := h.aux_sym_9855
  have hH : H W ≤ s.t ^ 2 / 400 := by rw [hW.H, ZMod.card]; unfold aux_sym_270 at hq; linarith
  obtain ⟨w, hw, aux_sym_1254⟩ := hF W hW.1 (by nlinarith)
  have h_step_12413 := hw.smul hA s.aux_sym_9989
  rw [h.aux_sym_9989, ← pow_succ'] at h_step_12413
  have aux_sym_7560 : s.lam * s.aux_sym_1530 2 = s.aux_sym_1530 1 := by unfold Sc.aux_sym_1530; field_simp
  have h_step_46425 : aux_sym_2804 (aux_sym_9505 A.toAuxStruct53 W) ≤ s.t / 20 := by
    nlinarith [aux_eq_lem_12804 (W := A.toAuxStruct53) hW.1, aux_sym_6881 (aux_sym_9505 A.toAuxStruct53 W), h.aux_sym_2130]
  obtain ⟨v, aux_sym_6589, aux_sym_3308, mv⟩ := hB u _ R _ D _ hu h_step_12413 (hR.trans (h.aux_sym_32 (by omega)))
    (by nlinarith [h.aux_le_lem_10110, h.aux_sym_32 (show 2 ≤ c + 3 by omega)])
    (hD.trans h.aux_le_lem_6575) (by linarith [h.aux_le_lem_6575])
  have t1 := h.aux_le_lem_8966 1
  have aux_sym_9222 := h.aux_le_lem_7423 (show 1 ≤ c + 3 by omega)
  refine ⟨v, aux_sym_6589.mono le_rfl ?_, ?_, mv.mono aux_sym_9222 fun p hp => ?_⟩
  · linarith [h.aux_le_lem_7807 (show aux_sym_10302 + 1 < aux_sym_10302 + aux_sym_5273 + 2 by omega) (show aux_sym_5273 < aux_sym_10302 + aux_sym_5273 + 2 by omega)]
  · have e1 := dist_le_lem_234 v (u ⊞₂ s.aux_sym_9989 • w)
    have e2 := aux_le_lem_3726 u (s.aux_sym_9989 • w)
    rw [aux_eq_lem_14871, h.aux_sym_9989] at e2
    have aux_sym_7858 := mul_le_mul_of_nonneg_left
      ((dist_le_lem_234 w (aux_sym_9505 A.toAuxStruct53 W)).trans (add_le_add h_step_46425 aux_sym_1254)) hl.le
    nlinarith
  · have aux_sym_6595 : dist (A.auxDef_6224 p.1 (s.aux_sym_9989 • w)) (s.aux_sym_9989 • aux_sym_9505 (A.res p.1) W) ≤ s.aux_sym_1530 1 := by
      rw [aux_sym_279.eq_of_nnreal_lem_449, ← aux_eq_lem_6944 p.1 hW.1, aux_sym_10020.dist_eq_of_nnreal_lem, h.aux_sym_9989, ← aux_sym_7560]
      exact mul_le_mul_of_nonneg_left ((aux_lem_20003 _ _ _).trans aux_sym_1254) hl.le
    have e := dist_lem_19 (A.auxDef_6224 p.1 u) (A.auxDef_6224 p.1 (s.aux_sym_9989 • w)) (A.auxDef_6224 p.1 u)
      (s.aux_sym_9989 • aux_sym_9505 (A.res p.1) W)
    rw [dist_self, zero_add] at e
    linarith [dist_triangle (A.auxDef_6224 p.1 v) (A.auxDef_6224 p.1 u ⊞₂ A.auxDef_6224 p.1 (s.aux_sym_9989 • w))
      (A.auxDef_6224 p.1 u ⊞₂ s.aux_sym_9989 • aux_sym_9505 (A.res p.1) W)]

theorem zmod_eventually_le_lem_12 (r k c : ℕ) (hk : 1 ≤ k) : ∃ C' : ℕ, ∀ᶠ s : Sc in aux_decl_282, ∀ (𝒮 : AuxStruct302 A n C₀ s)
    {Γ : Type} (Z : aux_sym_1797 → Γ) {q : ℕ} [NeZero q] (W : aux_sym_1797 → ZMod q) (y : A.M.F)
    (yo : ∀ p, (𝒮 p).W.M.F), Loc Z → AuxNs2909 W → aux_sym_270 s q →
    IsRat d y (s.lam ^ k) (s.lam ^ c) → ∃ w, IsRat d w (s.lam ^ (k + 1)) (s.lam ^ C') ∧
      AuxNs6603 (2 * s.aux_sym_1530 1) fun p =>
        dist (A.auxDef_6224 p.1 w) ((𝒮 p).aux_decl_62 (aux_decl_921 Z (s.aux_sym_7793 r • yo p ⊞₂ s.aux_sym_9989 • aux_sym_9505 (𝒮 p).W W))) ≤
          s.t ^ r * dist (A.auxDef_6224 p.1 y) ((𝒮 p).aux_decl_62 (yo p)) + 3 := by
  obtain ⟨C1, h_step_42554⟩ := zmod_eventually_le_lem hA h₀ (k + 1)
  obtain ⟨aux_sym_2246, h_step_41701⟩ := eventually_dist_le_lem_13 (n := n) hA h₀ (k + 1)
  refine ⟨c + C1 + aux_sym_2246 + 3, ?_⟩
  filter_upwards [h_step_42554, h_step_41701, eventually_lem_20, aux_lem_28924 100 r, eventually_le_lem_51 1 (c + C1 + 2)]
    with s h1 h2 h hr aux_sym_5952 𝒮 Γ Z q _ W y yo aux_sym_5944 hW hq hy
  clear h_step_42554 h_step_41701
  have hl := h.aux_sym_9855
  have hρ := hy.smul hA (s.aux_sym_7793 r)
  rw [h.aux_sym_7793 r] at hρ
  have hrk (m : ℕ) : s.t ^ r * s.lam ^ m ≤ s.lam ^ (m + 1) / 100 := by
    rw [pow_succ]; nlinarith [mul_le_mul_of_nonneg_right hr (pow_pos hl m).le, pow_pos hl m]
  have hm := h.aux_le_lem_7807 (show c + 1 < c + C1 + 2 by omega) (show C1 < c + C1 + 2 by omega)
  have hB : s.t ^ r * s.lam ^ c + s.lam ^ C1 ≤ s.lam ^ (c + C1 + 2) := by
    linarith [hrk c, h.aux_le_lem_73 (c + 1)]
  obtain ⟨v, aux_sym_6589, -, mv⟩ := h1 W (s.aux_sym_7793 r • y) _ _ hW hq hρ
    (by linarith [hrk k, h.aux_le_lem_73 (k + 1)]) (by linarith [h.aux_le_lem_73 C1])
  have hL : s.lam ≤ s.lam ^ (k + 1) := by simpa using h.aux_sym_32 (show 1 ≤ k + 1 by omega)
  have hR : s.t ^ r * s.lam ^ k + s.lam * s.t ^ 2 + 1 + 1 ≤ s.lam ^ (k + 1) := by
    nlinarith [hrk k, h.aux_le_lem_10110, h.aux_sym_32 (show 2 ≤ k + 1 by omega), h.aux_sym_7269]
  obtain ⟨w, hw, -, aux_sym_4542⟩ := h2 𝒮 Z v _ _ (fun p => s.aux_sym_7793 r • yo p ⊞₂ s.aux_sym_9989 • aux_sym_9505 (𝒮 p).W W) aux_sym_5944 aux_sym_6589
    (by linarith [h.aux_le_lem_73 (k + 1)]) (by linarith [h.aux_le_lem_6993, h.aux_le_lem_73 C1])
  have aux_sym_4982 := h.aux_le_lem_7423 (show 1 ≤ k + 1 by omega)
  refine ⟨w, hw.mono (by linarith) ?_, (mv.aux_decl_400 aux_sym_4542).mono (by linarith) fun p ⟨hb, hp⟩ => ?_⟩
  · linarith [h.aux_le_lem_7807 (show c + C1 + 2 < c + C1 + aux_sym_2246 + 3 by omega)
      (show aux_sym_2246 < c + C1 + aux_sym_2246 + 3 by omega)]
  · rw [AuxNs2966.aux_eq_lem_1073, AuxNs2966.eq_of_nnreal_lem_250, AuxNs2966.eq_of_nnreal_lem_250, AuxNs2966.aux_eq_lem_12468 (𝒮 p) hW.1] at hp
    have e := dist_lem_19 (A.auxDef_6224 p.1 (s.aux_sym_7793 r • y)) (s.aux_sym_9989 • aux_sym_9505 (A.res p.1) W)
      (s.aux_sym_7793 r • (𝒮 p).aux_decl_62 (yo p)) (s.aux_sym_9989 • aux_sym_9505 (A.res p.1) W)
    rw [dist_self, add_zero, aux_sym_279.eq_of_nnreal_lem_449, aux_sym_10020.dist_eq_of_nnreal_lem, h.aux_sym_7793] at e
    rw [aux_sym_279.eq_of_nnreal_lem_449] at hb
    linarith [dist_triangle (A.auxDef_6224 p.1 v)
      (s.aux_sym_7793 r • A.auxDef_6224 p.1 y ⊞₂ s.aux_sym_9989 • aux_sym_9505 (A.res p.1) W)
      (s.aux_sym_7793 r • (𝒮 p).aux_decl_62 (yo p) ⊞₂ s.aux_sym_9989 • aux_sym_9505 (A.res p.1) W), h.aux_le_lem_8966 (k + 1)]

end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs423
