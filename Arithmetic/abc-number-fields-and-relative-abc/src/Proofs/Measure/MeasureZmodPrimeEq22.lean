import Proofs.Measure.MeasureZmodEventually
import Proofs.Measure.MeasureZmodEventuallyDefs3
import Proofs.Measure.MeasureMatrixEventuallyMem
import Proofs.Measure.MeasurePrimeEventuallyDefs4
import Proofs.Measure.MeasureEventuallyFilterDefs3
import Proofs.Measure.MeasureZmodEventually8
import Proofs.Measure.MeasureZmodPrimeEq17

section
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
theorem _root_.aux_sym_5167.aux_sym_2357.AuxNs6177.aux_sym_6187 : 0 < (aux_sym_5167.aux_sym_2357.aux_sym_36 s) ∧ (aux_sym_5167.aux_sym_2357.aux_sym_36 s) ≤ 1 :=
  ⟨h.aux_lt_lem_457 2, h.aux_le_lem_9100 (Nat.zero_le 2)⟩
theorem _root_.aux_sym_5167.aux_sym_2357.AuxNs6177.aux_sym_5122 : aux_sym_197 (aux_sym_5167.aux_sym_2357.aux_sym_36 s) ≤ (aux_sym_5167.aux_sym_2357.aux_sym_36 s) := by
  obtain ⟨h₀, h₁⟩ := h.aux_sym_6187
  refine (Real.log_le_sub_one_of_pos (div_pos (by linarith) (by linarith))).trans ?_
  rw [sub_le_iff_le_add, div_le_iff₀ (by linarith)]
  nlinarith
end AuxNs6177
def _root_.aux_sym_5167.aux_sym_2357.aux_sym_270 (s : Sc) (q : ℕ) : Prop := 400 * Real.log q ≤ (aux_sym_5167.aux_sym_2357.aux_decl_268 s) ^ 2
theorem _root_.aux_sym_5167.aux_sym_2357.eventually_le_lem_2 (n : ℕ) (h₀ : 10 ≤ C₀)
    [aux_sym_5167.aux_sym_2357.aux_sym_5701 (n : ℝ)] : ∀ᶠ s : Sc in aux_sym_5167.aux_sym_2357.aux_decl_282, ∀ k l, 1 ≤ k →
    AuxNs2627 s n C₀ (aux_sym_1850 (aux_sym_271 (s.aux_decl_53 n C₀ k) l)) := by
  filter_upwards [aux_sym_5167.aux_sym_2357.zmod_eventually_le_lem_11 n (C₀ := C₀) (by omega),
    aux_sym_5167.aux_sym_2357.eventually_le_lem_3 n (C₀ := C₀) (by omega)] with s h_step_34073 hb k l hk
  refine h_step_34073 _ _ (le_trans ?_ (aux_lem_21235 hb hk)) (aux_lem_9040 (s.aux_le_lem_3922 n C₀ k) l)
  simp [Sc.aux_decl_53]
theorem _root_.aux_sym_5167.aux_sym_2357.prime_eventually_le_lem (n : ℕ)
    [aux_sym_5167.aux_sym_2357.aux_sym_5701 (n : ℝ)] : ∀ᶠ s : Sc in aux_sym_5167.aux_sym_2357.aux_decl_282,
        ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p}
    (T : AuxStruct14 W n s.lam (aux_sym_5167.aux_sym_2357.aux_sym_36 s)), ∀ j ≤ n, ∀ E, AuxNs2909 E → aux_sym_2804 (T.G j E) ≤ 1 := by
  filter_upwards [aux_sym_5167.aux_sym_2357.eventually_lem_20,
    aux_sym_5167.aux_sym_2357.eventually_le_lem_54 n 0 0 (aux_sym_5167.aux_sym_2357.aux_le_lem_3223 (n : ℝ))] with s hs hn p _ _ W T j hj E hE
  rw [← sq_le_one_iff₀ (aux_sym_6881 _), (T.fld_2418 j hj E hE).1]
  have hj' : (j : ℝ) ≤ n := by exact_mod_cast hj
  calc (j : ℝ) * aux_sym_197 (aux_sym_5167.aux_sym_2357.aux_sym_36 s) ≤ j * (aux_sym_5167.aux_sym_2357.aux_sym_5656 s) 2 :=
        mul_le_mul_of_nonneg_left hs.aux_sym_5122 (Nat.cast_nonneg _)
    _ ≤ n * (aux_sym_5167.aux_sym_2357.aux_sym_5656 s) 1 := mul_le_mul hj' (hs.aux_le_lem_9100 one_le_two) (hs.aux_lt_lem_457 _).le
        (Nat.cast_nonneg _)
    _ ≤ 1 := by simpa [aux_sym_5167.aux_sym_2357.aux_sym_5656] using hn
variable (hA : aux_decl_646 d C) (h₀ : 10 ≤ C₀)
include hA h₀
theorem _root_.aux_sym_5167.aux_sym_2357.zmod_eventually_le_lem (c : ℕ)
    [aux_sym_5167.aux_sym_2357.aux_sym_5701 (C : ℝ)] (h_step_16647 : 3 * c + 10 ≤ aux_sym_5167.aux_sym_2357.AuxNs34.be) : ∃ C' : ℕ, C' = 3 * c + 11 ∧
        (∀ᶠ s : Sc in aux_sym_5167.aux_sym_2357.aux_decl_282, ∀ {q : ℕ} [NeZero q] (W : aux_sym_1797 → ZMod q) (u : A.M.F) (R D : ℝ),
    AuxNs2909 W → aux_sym_5167.aux_sym_2357.aux_sym_270 s q → IsRat d u R D → R ≤ s.lam ^ c → D ≤ s.J →
    ∃ v, IsRat d v (R + s.lam * (aux_sym_5167.aux_sym_2357.aux_decl_268 s) ^ 2 + 1) (D + s.lam ^ C') ∧ aux_sym_2804 v ≤
        aux_sym_2804 u + s.lam * (aux_sym_5167.aux_sym_2357.aux_decl_268 s) / 20 + 2 ∧
      AuxNs6603 (s.aux_sym_1530 1) fun p : aux_sym_4191 C₀ s.J =>
          dist (A.auxDef_6224 p.1 v) (A.auxDef_6224 p.1 u ⊞₂ s.aux_sym_9989 • aux_sym_9505 (A.res p.1) W) ≤ 2) := by
  obtain ⟨C₁, h_step_21568, hF⟩ := aux_sym_5167.aux_sym_2357.eventually_dist_le_lem_3 hA 1 (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega))
  obtain ⟨C₂, h_step_5753, aux_sym_903⟩ := aux_sym_5167.aux_sym_2357.eventually_dist_le_lem_9 hA h₀ (c + 2) (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega))
  refine ⟨C₁ + C₂ + 2, by omega, ?_⟩
  filter_upwards [aux_sym_5167.aux_sym_2357.eventually_lem_20,
    hF,
    aux_sym_903,
    aux_sym_5167.aux_sym_2357.eventually_le_lem_51 1 (C₁ + 1) (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num))
        (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega))] with s hs hF aux_sym_903 aux_sym_5952 q _ W u R D hW hq hu hR hD
  clear h_step_16647 h_step_21568 h_step_5753
  have hH : 400 * H W ≤ (aux_sym_5167.aux_sym_2357.aux_decl_268 s) ^ 2 := by rwa [hW.H, ZMod.card]
  obtain ⟨F, h_step_15428, h_step_5222⟩ := hF W hW.1 (by linarith [aux_le_lem_8290 W])
  have h_step_46597 := h_step_15428.smul hA s.aux_sym_9989
  rw [hs.aux_sym_9989, ← pow_succ'] at h_step_46597
  have hl := hs.aux_sym_9855
  have ht := hs.aux_sym_2130
  obtain ⟨v, aux_sym_6589, aux_sym_3679, red⟩ := aux_sym_903 u _ _ _ _ _ hu h_step_46597 (hR.trans (hs.aux_sym_32 (by omega)))
    (by linarith [hs.aux_le_lem_10110, hs.aux_sym_32 (show 2 ≤ c + 2 by omega),
          show 0 < s.lam * (aux_sym_5167.aux_sym_2357.aux_decl_268 s) ^ 2 by positivity])
    (hD.trans (hs.aux_le_lem_6575)) (by linarith [hs.aux_le_lem_6575])
  refine ⟨v, aux_sym_6589.mono le_rfl ?_, ?_, red.mono (hs.aux_le_lem_7423 (by omega)) fun p hp => ?_⟩
  · linarith [hs.aux_le_lem_7807 (show C₁ + 1 < C₁ + C₂ + 2 by omega) (show C₂ < C₁ + C₂ + 2 by omega)]
  · have h_step_5656 : aux_sym_2804 (aux_sym_9505 A.toAuxStruct53 W) ≤ (aux_sym_5167.aux_sym_2357.aux_decl_268 s) / 20 :=
      abs_le_of_sq_le_sq' (by rw [aux_eq_lem_12804 hW.1]; linarith) (by positivity) |>.2
    have h_step_19111 : aux_sym_2804 (s.aux_sym_9989 • F) ≤ s.lam * ((aux_sym_5167.aux_sym_2357.aux_decl_268 s) / 20 + s.aux_sym_1530 1) := by
      rw [aux_eq_lem_14871, hs.aux_sym_9989]
      gcongr
      linarith [dist_le_lem_234 F (aux_sym_9505 A.toAuxStruct53 W)]
    linarith [dist_le_lem_234 v (u ⊞₂ s.aux_sym_9989 • F), aux_le_lem_3726 u (s.aux_sym_9989 • F), hs.aux_le_lem_8966 (c + 2),
        hs.aux_eq_lem_7246]
  · have h_step_23599 : dist (A.auxDef_6224 p.1 (s.aux_sym_9989 • F)) (s.aux_sym_9989 • aux_sym_9505 (A.res p.1) W) ≤ 1 := by
      rw [aux_sym_279.eq_of_nnreal_lem_449, aux_sym_10020.dist_eq_of_nnreal_lem, hs.aux_sym_9989, ← aux_eq_lem_6944 p.1 hW.1, ← hs.aux_eq_lem_7246]
      gcongr
      exact (aux_lem_20003 p.1 _ _).trans h_step_5222
    have := dist_lem_19 (A.auxDef_6224 p.1 u) (A.auxDef_6224 p.1 (s.aux_sym_9989 • F)) (A.auxDef_6224 p.1 u) (s.aux_sym_9989 • aux_sym_9505 (A.res p.1) W)
    rw [dist_self] at this
    linarith [dist_triangle (A.auxDef_6224 p.1 v) (A.auxDef_6224 p.1 u ⊞₂ A.auxDef_6224 p.1 (s.aux_sym_9989 • F))
      (A.auxDef_6224 p.1 u ⊞₂ s.aux_sym_9989 • aux_sym_9505 (A.res p.1) W), hs.aux_le_lem_8966 (c + 2)]
end aux_sym_4249.aux_sym_1256.AuxNs423
