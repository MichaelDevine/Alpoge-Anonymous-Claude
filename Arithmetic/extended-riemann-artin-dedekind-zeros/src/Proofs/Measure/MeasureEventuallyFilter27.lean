module

public import Proofs.Measure.MeasureZmodEventually10
public import Proofs.Measure.MeasureZmodEventuallyEq7
import Proofs.Measure.MeasureEventuallyFilterLe47

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020

def Sc.aux_sym_2730 (s : Sc) (κ : ℕ) : ℕ := ⌈s.t ^ κ⌉₊

variable {A : aux_sym_279} {d : AuxNs273 A} {C : ℝ} {n C₀ : ℕ} (hA : aux_decl_646 d C) (h₀ : 10 ≤ C₀)
include hA h₀
theorem eventually_log_le_lem_3 (C₁ : ℝ) {κ : ℕ} (hκ : 3 ≤ κ) : ∃ C' : ℕ, ∀ᶠ s : Sc in aux_decl_282,
    ∀ (𝒮 : AuxStruct302 A n C₀ s) (j : ℕ), j < n →
    ∀ α z ε₁ ε₂ D₁ D₂ : ℝ, 30 * s.AuxNs4597 n C₀ ≤ z → z ≤ C₁ * s.J → 1 / 2 ≤ α → α ≤ 1 →
    zmodDef_297 d 𝒮 (fun p => (𝒮 p).T.aux_sym_10526 j α) (z / 2 + s.AuxNs4597 n C₀) ε₁ D₁ →
    zmodDef_297 d 𝒮 (fun p => (𝒮 p).T.G j) (z - Real.log (expDef_26 z)) ε₂ D₂ →
    s.aux_sym_2730 κ * (ε₁ + ε₂) ≤ √(aux_sym_197 s.aux_sym_36) / (16 * √n * √s.t) → D₁ ≤ s.J ^ 2 / 2 →
    D₂ ≤ s.J ^ 2 / 2 →
    zmodDef_297 d 𝒮 (fun p => (𝒮 p).T.aux_sym_10526 j (α - 1 / s.aux_sym_2730 κ)) z
      (ε₁ + ε₂ + 2 * s.aux_sym_36 * √(aux_sym_197 s.aux_sym_36) / s.aux_sym_2730 κ + s.aux_sym_5656 (κ + 5))
      (D₁ + D₂ + s.AuxNs336 * Real.log (expDef_26 z) + s.lam ^ C') := by
  obtain ⟨C', hd⟩ := AuxNs284.aux_decl_394 (n := n) hA h₀ C₁ κ
  refine ⟨C', ?_⟩
  filter_upwards [hd, AuxNs284.eventually_le_lem_63 (κ := κ) (by omega)] with s hd ⟨h5, _, h2⟩ 𝒮 j hj
  exact hd 𝒮 j (s.aux_sym_2730 κ) hj h5 h2

omit hA in
theorem eventually_le_lem_4 {j a c : ℕ} (hj : j ≤ n) (h : AuxNs4656 d n C₀ j (a + 1) c)
    (hA : aux_decl_646 d C) : ∀ᶠ s : Sc in aux_decl_282,
    ∀ (𝒮 : AuxStruct302 A n C₀ s) (z : ℝ), s.AuxNs4597 n C₀ ≤ z → z ≤ 30 * s.AuxNs4597 n C₀ →
    zmodDef_297 d 𝒮 (fun p => (𝒮 p).T.G j) z (s.aux_sym_5656 a) (s.lam ^ c) := by
  filter_upwards [h, AuxNs284.aux_sym_166 (n := n) hA h₀, AuxNs131.aux_sym_1480 n (C₀ := C₀) (by omega),
    eventually_le_lem_39 n (C₀ := C₀) (by omega), eventually_le_lem_54 2 0 a, eventually_le_lem_48 1 (a + 1), eventually_lt_lem_7, eventually_le_lem_14 1, aux_lem_1510 0]
    with s h tr aux_sym_1480 ⟨hΔ, _, _⟩ h2 hti ⟨_, anti, _⟩ aux_sym_5952 ht 𝒮 z hz hz'
  have hz₀ : 0 ≤ z := by linarith
  have hb : (1 : ℝ) ≤ s.aux_sym_363 n C₀ := (one_le_pow₀ aux_sym_5952).trans (Nat.le_ceil _)
  have aux_sym_2965 : Real.exp z ≤ s.aux_decl_53 n C₀ (ex n j) :=
    calc Real.exp z ≤ Real.exp (30 * s.AuxNs4597 n C₀) := Real.exp_le_exp.2 hz'
      _ = Real.exp (s.AuxNs4597 n C₀) ^ 30 := by rw [← Real.exp_nat_mul]; norm_num
      _ = (s.aux_sym_363 n C₀ : ℝ) ^ 30 := by rw [Sc.AuxNs4597, Real.exp_log (by linarith)]
      _ ≤ (s.aux_sym_363 n C₀ : ℝ) ^ ex n j := pow_le_pow_right₀ hb (by unfold ex; omega)
      _ ≤ s.aux_decl_53 n C₀ (ex n j) := by simp only [Sc.aux_decl_53]; push_cast; linarith
  have hL := aux_lem_12322 (J := s.J) (by linarith) hz₀ 0
  obtain ⟨y, hy, hl⟩ := h 𝒮 _ (aux_sym_1480 z _ hz hL) fun ω => (aux_lem_20220 hz₀ 0 ω).trans aux_sym_2965
  exact tr 𝒮 _ y _ z _ _ _ _ (fun p => ⟨((𝒮 p).T.aux_sym_10068 j hj).eqv, (𝒮 p).T.aux_sym_5971 j hj⟩) hz hL hy hl
    (anti (by omega)) (by norm_num at h2 hti; linarith)

theorem aux_lem_31249 (C₁ : ℝ) {j : ℕ} (hj : j < n) (a' : ℕ) : ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ,
    AuxNs4656 d n C₀ (j + 1) a c → AuxNs606 d n C₀ C₁ j a c →
    AuxNs606 d n C₀ C₁ (j + 1) a' C' := by
  refine ⟨a' + 3 + 6, fun c => ?_⟩
  obtain ⟨C₂, hdb⟩ := eventually_log_le_lem_3 (n := n) hA h₀ C₁ (κ := a' + 3) (by omega)
  obtain ⟨M, hM⟩ := AuxNs284.eventually_le_lem_37 n h₀ C₁ c C₂
  refine ⟨M + 1, fun aux_sym_4595 aux_sym_2965 => ?_⟩
  have hjn : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
  filter_upwards [hdb, hM, eventually_le_lem_4 h₀ (a := a' + 3 + 5) hj aux_sym_4595 hA, aux_sym_2965, AuxNs284.eventually_le_lem_20 C₁,
    AuxNs284.eventually_le_lem_63 (κ := a' + 3) (by omega), AuxNs284.eventually_le_lem_30 (n := n) (by omega) (a' + 3),
    AuxNs284.eventually_le_lem_21 a', eventually_le_lem_39 n (C₀ := C₀) (by omega), eventually_lt_lem_7, AuxNs284.eventually_le_lem_43, eventually_lem_13]
    with s hdb ⟨hM₁, hM₂⟩ base aux_sym_2965 h_step_32633 ⟨h_step_45680, aux_sym_7550, aux_sym_969⟩ h_step_1806 aux_sym_9899 ⟨hΔ, _, _⟩ ⟨pos, _⟩ ⟨σ, _⟩
      ⟨ht, hl, _⟩ 𝒮 z hz hzJ
  have h_step_17957 : (5 : ℝ) ≤ (s.aux_sym_2730 (a' + 3) : ℝ) := by unfold Sc.aux_sym_2730; exact_mod_cast h_step_45680
  set k : ℝ := ((s.aux_sym_2730 (a' + 3) : ℕ) : ℝ)
  have h_step_5770 : 0 ≤ s.lam ^ M := pow_nonneg (by linarith) _
  replace σ : 0 ≤ s.AuxNs336 := σ
  have h_step_46560 : 0 ≤ s.AuxNs4597 n C₀ := by linarith
  have hcM : s.lam ^ c ≤ s.lam ^ M := by
    have := mul_nonneg σ (mul_nonneg n.cast_nonneg (show 0 ≤ s.AuxNs4597 n C₀ + 1 by linarith))
    linarith [pow_nonneg (show 0 ≤ s.lam by linarith) C₂]
  have h_step_32667 : ∀ r < ⌊5 * s.t⌋₊, (r : ℝ) ≤ 5 * s.t := fun r hr =>
    (Nat.cast_le.2 hr.le).trans (Nat.floor_le (by linarith))
  have key := AuxNs284.aux_le_lem_3107 (Δ := s.AuxNs4597 n C₀) (Z := C₁ * s.J) (h := 1 / k)
    (N := ⌊5 * s.t⌋₊) (P := fun r α z => zmodDef_297 d 𝒮 (fun p => (𝒮 p).T.aux_sym_10526 j α) z
      (AuxNs284.aux_decl_302 s (a' + 3) k r) (s.AuxNs336 * (j + 1) * z + (r + 1) * s.lam ^ M))
    (by linarith) (by positivity) (fun r z h₁ h₂ => by
      have e := base 𝒮 z (by linarith) h₂
      simp only [AuxNs284.aux_eq_lem_15336]
      refine AuxNs284.aux_lem_20571 e ?_ ?_
      · have := pos (a' + 3 + 6); have := pos (a' + 3 + 5); have : 0 ≤ s.aux_sym_36 := sq_nonneg _
        exact le_add_of_nonneg_right (by positivity)
      · have : 0 ≤ s.AuxNs336 * (j + 1) * z := mul_nonneg (by positivity) (by linarith)
        nlinarith [r.cast_nonneg (α := ℝ)]) (fun r hr α z h₁ h₂ hα₁ hα₂ hP => by
      obtain ⟨-, hq₁, hq₂⟩ := AuxNs284.log_le_lem_347 (z := z) (by linarith)
      have aux_sym_8482 := (aux_sym_9899 k r aux_sym_7550 r.cast_nonneg (h_step_32667 r hr)).1
      have e₂ := aux_sym_2965 𝒮 (z - Real.log (expDef_26 z)) (by linarith) (by linarith)
      have D₁ := (hM₂ (j + 1) (z / 2 + s.AuxNs4597 n C₀) r hjn (by linarith) (by linarith) (h_step_32667 r hr)).2
      have D₂ := (hM₂ j (z - Real.log (expDef_26 z)) 0 (by linarith) (by linarith) (by linarith)
        (by linarith)).2
      have e := hdb 𝒮 j hj α z _ _ _ _ h₁ h₂ (by linarith) hα₂ hP e₂
        (h_step_1806 k r (by linarith) aux_sym_969 (h_step_32667 r hr)) D₁ (by linarith)
      refine AuxNs284.aux_lem_20571 e (le_of_eq (by unfold AuxNs284.aux_decl_302; push_cast; ring)) ?_
      have sc := mul_le_mul_of_nonneg_left (AuxNs284.aux_le_lem_7313 (j := j) (n := n)
        (Δ := s.AuxNs4597 n C₀) (by positivity) hjn h_step_46560 hq₁ hq₂) σ
      push_cast
      linear_combination sc + hM₁)
  obtain ⟨α, hα₁, hα₂, hfin⟩ := key _ le_rfl z hz hzJ
    (hzJ.trans (h_step_32633.trans (le_mul_of_one_le_left (by positivity) (by linarith))))
  have ⟨aux_sym_8482, fin⟩ := aux_sym_9899 k _ aux_sym_7550 (Nat.cast_nonneg _) (Nat.floor_le (by linarith))
  intro L hL
  obtain ⟨y, hy, hlift⟩ := hfin L hL
  refine ⟨y, hy.mono le_rfl ?_, AuxNs6603.mono hlift ?_ fun p H E hE => ?_⟩
  · have := (hM₂ j z _ (by linarith) (by linarith) hzJ (Nat.floor_le (by linarith))).1
    push_cast; linarith
  · linarith [show 0 ≤ (⌊5 * s.t⌋₊ : ℝ) * (1 / k) * √(aux_sym_197 s.aux_sym_36) by positivity]
  refine (dist_triangle _ ((𝒮 p).aux_decl_62 ((𝒮 p).T.aux_sym_10526 j α E)) _).trans ?_
  rw [AuxNs2966.dist_eq_lem_118, AuxNs284.dist_eq_lem_83 (𝒮 p).T hj ⟨by linarith, hα₂⟩ hE.1]
  nlinarith [H E hE, Real.sqrt_nonneg (aux_sym_197 s.aux_sym_36)]

theorem aux_lem_15166 (C₁ : ℝ) (a : ℕ) : AuxNs606 d n C₀ C₁ 0 a 0 := by
  filter_upwards [eventually_lt_lem_7, aux_lem_1510 0] with s ⟨hp, _⟩ ht 𝒮 z _ _ L _
  refine ⟨0, (IsRat.aux_sym_256 hA).mono (by linarith) (by simp), AuxNs6603.aux_lem_362 (hp a).le fun p E h => ?_⟩
  simpa [aux_iff_lem_479.1 ((aux_eq_lem_3563 p.1 0).2.trans aux_eq_zero_lem_2150), (𝒮 p).T.aux_sym_478 E h.1, AuxNs2966.aux_eq_zero_lem_633]
    using (hp a).le

end aux_sym_4249.aux_sym_1256
