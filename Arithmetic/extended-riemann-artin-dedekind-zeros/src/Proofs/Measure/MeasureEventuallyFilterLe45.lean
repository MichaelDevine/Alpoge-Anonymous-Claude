module

public import Proofs.Measure.MeasureZmodPrime136
public import Proofs.Measure.MeasureFilterDist32
import Proofs.Measure.MeasureIntegralFilterMem

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020

variable {A : aux_sym_279} {d : AuxNs273 A} {C : ℝ}

private theorem eventually_le_lem_52 (k : ℝ) (c : ℕ) :
    ∀ᶠ s : Sc in aux_decl_282, 0 < s.aux_sym_1530 (c + 1) ∧ k * s.aux_sym_1530 (c + 1) ≤ s.aux_sym_1530 c ∧ s.aux_sym_1530 c ≤ 1 := by
  filter_upwards [eventually_le_lem_50 k 0 c, eventually_le_lem_19 1, eventually_lt_lem_7] with s h h1 ⟨_, _, h0, _⟩
  exact ⟨h0 _, (by simpa using h),
    pow_le_one₀ (inv_nonneg.2 (by linarith)) (inv_le_one_of_one_le₀ h1)⟩
private theorem eventually_log_le_lem_8 {C₀ : ℕ} (h₀ : 10 ≤ C₀) (b c : ℕ) : ∀ᶠ s : Sc in aux_decl_282,
    ∀ f : Nat.Primes → ℝ, (∀ P, 0 ≤ f P) →
    (∀ T : Finset Nat.Primes, ∑ P ∈ T, f P * Real.log (P : ℕ) ≤ s.J ^ 6) →
    AuxNs6603 (s.aux_sym_1530 c) fun p : aux_sym_4191 C₀ s.J => s.lam ^ b * f p.1 ≤ s.aux_sym_1530 c ^ 2 := by
  filter_upwards [eventually_le_lem_9 h₀, eventually_le_lem_51 2 (b + 3 * c), eventually_le_lem_14 1, eventually_le_lem_19 1, eventually_lt_lem_7]
    with s hn aux_sym_5952 hJ1 aux_sym_2961 ⟨_, _, h0, _⟩ f hf hT
  have := h0 c
  have hx : s.aux_sym_1530 c * s.aux_sym_1530 c ^ 2 * s.lam ^ (b + 3 * c) = s.lam ^ b := by
    rw [Sc.aux_sym_1530, inv_pow]; field_simp; ring
  refine AuxNs6603.le_of_log_finset_lem_3 (fun P => s.lam ^ b * f P) (fun P => mul_nonneg (by positivity) (hf P))
    (B := s.lam ^ b * s.J ^ 6) (by positivity) (fun T => ?_) ?_
  · simp only [mul_assoc, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hT T) (by positivity)
  have := mul_le_mul_of_nonneg_left (aux_sym_5952.trans (le_self_pow₀ hJ1 (by norm_num : 3 ≠ 0)))
    (by positivity : 0 ≤ s.aux_sym_1530 c * s.aux_sym_1530 c ^ 2 * s.J ^ 6)
  have := mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ s.aux_sym_1530 c * s.aux_sym_1530 c ^ 2)
  rw [← hx]
  linarith
private theorem aux_lem_13978 {X : Type*} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] {a b c x : X} {e f : ℝ}
    (h : dist a (b ⊞₂ x) ≤ e) (h' : dist b c ≤ f) : dist a (c ⊞₂ x) ≤ e + f := by
  linarith [dist_triangle a (b ⊞₂ x) (c ⊞₂ x), dist_lem_19 b x c x, dist_self x]
variable (hA : aux_decl_646 d C) {C₀ : ℕ} (h₀ : 10 ≤ C₀)
include hA
private theorem eventually_dist_le_lem_16 (c : ℕ) : ∀ᶠ s : Sc in aux_decl_282, ∀ x : aux_sym_1917 aux_sym_247, x.AuxNs392 →
    aux_sym_2804 (A.F x) ^ 2 ≤ s.t ^ 2 →
    ∃ w, IsRat d w (s.t ^ 2) (s.lam ^ 1) ∧ dist w (A.F x) ≤ s.aux_sym_1530 c := by
  filter_upwards [eventually_dist_le_lem_2 (c + 1), aux_lem_1510 400, aux_lem_28924 1 2, aux_lem_28924 (2 * C) 1, eventually_le_lem_52 2 c,
    eventually_le_lem_19 1] with s h_step_23054 ht aux_sym_7560 h_step_25284 ⟨hδ, h2, h1⟩ aux_sym_2961 x hx hn
  have hC := hA.nonneg
  have aux_sym_1930 := aux_sym_6881 (A.F x)
  have hn' : aux_sym_2804 (A.F x) ≤ s.t := by nlinarith
  obtain ⟨a, ha⟩ : ∃ a : ℝ≥0, (a : ℝ) = s.t ^ 2 - 1 := ⟨⟨_, by nlinarith⟩, rfl⟩
  have hsq : √s.t ≤ s.t / 20 := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  have cl := h_step_23054 (A.F x) a (aux_lem_14043 hx)
    (by linarith [le_self_pow₀ (n := c + 1) aux_sym_2961 (by omega)])
    (calc 10 * √s.t * aux_sym_2804 (A.F x) ≤ 10 * (s.t / 20) * s.t := by gcongr
      _ ≤ a := by nlinarith)
  obtain ⟨fin, hD⟩ := hA.aux_sym_8746 x _ 0 hδ a hx
  have hr := aux_sym_6440.dist_le_lem_299 (θ := 0) hδ (A.F x)
  rw [aux_eq_lem_4943 A, Real.sqrt_one, mul_one] at hr
  set y := (A.F x).aux_decl_82 _ 0 hδ
  have l := (aux_sym_6440.of_nnreal_lem_366 a).dist_le_mul y (A.F x)
  rw [NNReal.coe_one, one_mul] at l
  have hm := dist_le_lem_184 (aux_eq_lem_4943 A) (y.aux_decl_133 a) (A.toAuxStruct53.aux_eq_zero_lem_665 hx).1
  have hy : dist (y.aux_decl_133 a) (A.F x) ≤ 2 * s.aux_sym_1530 (c + 1) := by
    linarith [dist_triangle (y.aux_decl_133 a) ((A.F x).aux_decl_133 a) (A.F x), dist_comm (A.F x) y,
      dist_comm (A.F x) ((A.F x).aux_decl_133 a)]
  refine ⟨_, (IsRat.aux_sym_2728 hA fin (of_nnreal_lem_88 a _)).mono (by linarith [hm.2])
    (hD.trans (by nlinarith)), hm.1.trans (by linarith)⟩
theorem eventually_dist_le_lem_3 (c : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in aux_decl_282, ∀ {Γ : Type} (Z : aux_sym_1797 → Γ), Loc Z →
    H Z ≤ s.t ^ 2 →
    ∃ w, IsRat d w (s.t ^ 2) (s.lam ^ C') ∧ dist w (aux_sym_9505 A.toAuxStruct53 Z) ≤ s.aux_sym_1530 c := by
  exact ⟨1, (eventually_dist_le_lem_16 hA c).mono fun s hs _ Z aux_sym_5944 hH =>
    hs _ (aux_lem_15041 aux_sym_5944) ((aux_eq_lem_12804 (W := A.toAuxStruct53) aux_sym_5944).trans_le hH)⟩
theorem eventually_dist_le_lem_10 (c : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in aux_decl_282, ∀ I : Finset aux_sym_247, H (aux_sym_9859 I) ≤ s.t ^ 2 →
    ∃ w, IsRat d w (s.t ^ 2) (s.lam ^ C') ∧ dist w (finsetDef_215 A.toAuxStruct53 I) ≤ s.aux_sym_1530 c := by
  exact ⟨1, (eventually_dist_le_lem_16 hA c).mono fun s hs I hI =>
    hs _ (of_finset_lem_193 I) ((eq_of_finset_lem_109 (W := A.toAuxStruct53) I).2.trans_le hI)⟩
include h₀
private theorem eventually_dist_le_lem_15 (c : ℕ) : ∀ᶠ s : Sc in aux_decl_282, ∀ (y z : A.M.F) (R R' B B' : ℝ),
    IsRat d y R B → IsRat d z R' B' →
    R ≤ s.lam ^ c → R' ≤ s.lam ^ c → B ≤ s.J ^ 3 → B' ≤ s.J ^ 3 → ∃ y' z' : A.M.F,
      dist y' y ≤ 2 * s.aux_sym_1530 (c + 1) ∧ dist z' z ≤ 2 * s.aux_sym_1530 (c + 1) ∧ A.AuxNs1526 (y' ⊞₂ z') ∧
      aux_sym_740 (y' ⊞₂ z') (R + R' + 4 * s.aux_sym_1530 (c + 1)) ∧
      d.D (y' ⊞₂ z') ≤ B + B' + s.lam ^ (3 * c + 2) ∧
      AuxNs6603 (s.aux_sym_1530 (c + 1)) fun p : aux_sym_4191 C₀ s.J =>
        dist (A.auxDef_6224 p.1 (y' ⊞₂ z')) (A.auxDef_6224 p.1 y' ⊞₂ A.auxDef_6224 p.1 z') ≤ s.aux_sym_1530 (c + 1) ∧
        dist y' z' ≤ dist (A.auxDef_6224 p.1 y') (A.auxDef_6224 p.1 z') + s.aux_sym_1530 (c + 1) := by
  filter_upwards [eventually_log_le_lem_8 h₀ (c + 1) (c + 1), eventually_le_lem_19 (18 * C + 24), eventually_le_lem_51 1 (3 * c + 2),
    eventually_le_lem_14 2, eventually_le_lem_52 1 c] with s hM hl aux_sym_5952 hJ2 ⟨hδ, h1, h_step_48525⟩ y z R R' B B' hy hz hR hR' hB hB'
  have hC := hA.nonneg
  have aux_sym_2961 : 1 ≤ s.lam := by linarith
  have hL : 1 ≤ s.lam ^ c := one_le_pow₀ aux_sym_2961
  have hX : (0 : ℝ) ≤ s.lam ^ (3 * c + 1) := by positivity
  obtain ⟨y', z', f, aux_sym_8322, aux_sym_9322, fin, aux_sym_4391, hD, aux_sym_1305, fs, hf⟩ :=
    dist_log_le_lem_22 hA hy hz hδ (S := 3 * s.lam ^ c) (by linarith) (by linarith)
  have hH : C * (3 * s.lam ^ c) * (2 * (3 * s.lam ^ c) / s.aux_sym_1530 (c + 1)) ≤ s.lam ^ (3 * c + 2) := by
    rw [Sc.aux_sym_1530, inv_pow, div_inv_eq_mul]
    linarith [mul_le_mul_of_nonneg_right hl hX, show C * (3 * s.lam ^ c) *
      (2 * (3 * s.lam ^ c) * s.lam ^ (c + 1)) = 18 * C * s.lam ^ (3 * c + 1) by ring,
      show s.lam ^ (3 * c + 2) = s.lam * s.lam ^ (3 * c + 1) by ring]
  have aux_sym_9446 : s.J ≤ s.J ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  refine ⟨y', z', aux_sym_8322, aux_sym_9322, fin, aux_sym_4391, hD.trans (by linarith), (hM f aux_sym_1305 fun T => (fs T).trans
    (by nlinarith [pow_le_pow_left₀ (by norm_num) hJ2 3])).mono le_rfl fun p hp => ?_⟩
  obtain ⟨e1, e2⟩ := hf p.1
  have h_step_256 := (mul_le_mul_of_nonneg_right (show 8 * (3 * s.lam ^ c) ≤ s.lam ^ (c + 1) by
    rw [pow_succ]; nlinarith) (aux_sym_1305 p.1)).trans hp
  exact ⟨(pow_le_pow_iff_left₀ dist_nonneg hδ.le two_ne_zero).1 (e1.trans h_step_256),
    by nlinarith [dist_nonneg (x := y') (y := z'), dist_nonneg (x := A.auxDef_6224 p.1 y') (y := A.auxDef_6224
      p.1 z')]⟩
theorem eventually_dist_le_lem_9 (c : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in aux_decl_282, ∀ (y z : A.M.F) (R R' B B' : ℝ),
    IsRat d y R B → IsRat d z R' B' →
    R ≤ s.lam ^ c → R' ≤ s.lam ^ c → B ≤ s.J ^ 3 → B' ≤ s.J ^ 3 →
    ∃ w, IsRat d w (R + R' + 1) (B + B' + s.lam ^ C') ∧ dist w (y ⊞₂ z) ≤ s.aux_sym_1530 c ∧
      AuxNs6603 (s.aux_sym_1530 c) fun p : aux_sym_4191 C₀ s.J => dist (A.auxDef_6224 p.1 w) (A.auxDef_6224 p.1 y ⊞₂ A.auxDef_6224 p.1 z)
        ≤ s.aux_sym_1530 c := by
  refine ⟨3 * c + 2, ?_⟩
  filter_upwards [eventually_dist_le_lem_15 hA h₀ c, eventually_le_lem_52 9 c] with s hs ⟨hδ, h_step_256, h1⟩ y z R R' B B' hy hz hR hR'
    hB hB'
  obtain ⟨y', z', aux_sym_8322, aux_sym_9322, fin, aux_sym_4391, hD, hM⟩ := hs y z R R' B B' hy hz hR hR' hB hB'
  have m : |(y' ⊞₂ z').aux_sym_181| ≤ 4 * s.aux_sym_1530 (c + 1) := by
    rw [aux_sym_6440.aux_eq_lem_2289]
    linarith [abs_add_le y'.aux_sym_181 z'.aux_sym_181, (dist_le_lem_184 (aux_eq_lem_4943 A) y' hy.mean).2,
      (dist_le_lem_184 (aux_eq_lem_4943 A) z' hz.mean).2]
  have sh : dist (y' ⊞₂ z').aux_sym_2728 (y' ⊞₂ z') ≤ 4 * s.aux_sym_1530 (c + 1) :=
    ((aux_sym_6440.dist_eq_lem_42 (aux_eq_lem_4943 A) _ _).trans (abs_neg _)).le.trans m
  refine ⟨_, (IsRat.aux_sym_2728 hA fin aux_sym_4391).mono (by linarith) hD, ?_, hM.mono (by linarith) fun p hp => ?_⟩
  · linarith [dist_triangle (y' ⊞₂ z').aux_sym_2728 (y' ⊞₂ z') (y ⊞₂ z), dist_lem_19 y' z' y z]
  · refine (dist_triangle4 _ (A.auxDef_6224 p.1 (y' ⊞₂ z')) (A.auxDef_6224 p.1 y' ⊞₂ A.auxDef_6224 p.1 z') _).trans ?_
    linarith [hp.1, (aux_lem_20003 p.1 _ _).trans sh, (dist_lem_19 _ _ _ _).trans
      (add_le_add ((aux_lem_20003 p.1 _ _).trans aux_sym_8322) ((aux_lem_20003 p.1 _ _).trans aux_sym_9322))]
private theorem eventually_dist_le_lem_26 (c : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in aux_decl_282, ∀ (u : ℕ → A.M.F) (N : ℕ) (R B : ℝ),
    (∀ i < N, IsRat d (u i) R B) → (N : ℝ) ≤ s.lam ^ c → R ≤ s.lam ^ c → B ≤ 2 * s.J ^ 2 →
    ∃ w, IsRat d w (N * (R + 1)) (N * (B + s.lam ^ C')) ∧
      dist w (aux_sym_5842 u N) ≤ N * s.aux_sym_1530 (2 * c + 1) ∧
      AuxNs6603 (N * s.aux_sym_1530 (2 * c + 1)) fun p : aux_sym_4191 C₀ s.J =>
        dist (A.auxDef_6224 p.1 w) (aux_sym_5842 (fun i => A.auxDef_6224 p.1 (u i)) N) ≤ N * s.aux_sym_1530 (2 * c + 1) := by
  obtain ⟨C', hC'⟩ := eventually_dist_le_lem_9 hA h₀ (2 * c + 1)
  refine ⟨C', ?_⟩
  filter_upwards [hC', eventually_le_lem_19 2, eventually_le_lem_51 4 c, eventually_le_lem_51 2 (c + C'), eventually_le_lem_14 1] with s hs hl aux_sym_10873 hJ2 hJ1
    u N R B hu hN hR hB
  have hL : 1 ≤ s.lam ^ c := one_le_pow₀ (by linarith)
  have aux_sym_9446 : s.J ≤ s.J ^ 3 := le_self_pow₀ hJ1 (by norm_num)
  induction N with
  | zero =>
    refine ⟨0, (by simpa using IsRat.aux_sym_256 hA), (by simp [aux_sym_5842]),
      AuxNs6603.aux_lem_362 (by simp) fun p => ?_⟩
    simp only [aux_sym_5842, Nat.cast_zero, zero_mul]
    exact ((aux_eq_lem_3563 p.1 0).2.trans (dist_self _)).le
  | succ n ih =>
    have hn' : (n : ℝ) + 1 ≤ s.lam ^ c := by exact_mod_cast hN
    obtain ⟨w, hw, aux_sym_1254, aux_sym_4542⟩ := ih (fun i hi => hu i (by omega)) (by linarith)
    have hu' := hu n (by omega)
    have h_step_12408 : 0 ≤ R := hu'.range.aux_le_lem_111 (aux_eq_lem_4943 A)
    have hB0 : 0 ≤ B := (d.aux_sym_3481 hu'.fin).trans hu'.ht
    obtain ⟨w', hw', h_step_31025, h_step_24176⟩ := hs w (u n) _ R _ B hw hu'
      (by rw [pow_succ, two_mul, pow_add, mul_assoc]; gcongr <;>
        linarith [mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ s.lam ^ c)])
      (hR.trans (pow_le_pow_right₀ (by linarith) (by omega)))
      (calc (n : ℝ) * (B + s.lam ^ C')
            ≤ s.lam ^ c * (2 * s.J ^ 2 + s.lam ^ C') := by gcongr; linarith
        _ ≤ s.J ^ 3 := by
          linarith [pow_add s.lam c C', mul_le_mul_of_nonneg_right aux_sym_10873 (sq_nonneg s.J)])
      (by linarith [mul_le_mul_of_nonneg_right (show 2 ≤ s.J by linarith) (sq_nonneg s.J)])
    refine ⟨w', hw'.mono (by push_cast; linarith) (by push_cast; linarith), ?_,
      (h_step_24176.aux_decl_400 aux_sym_4542).mono (by push_cast; linarith) fun p hp => ?_⟩ <;>
      simp only [aux_sym_5842] <;> push_cast
    · linarith [aux_lem_13978 h_step_31025 aux_sym_1254]
    · linarith [aux_lem_13978 hp.1 hp.2]
theorem eventually_dist_le_lem_5 (c : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in aux_decl_282, ∀ (u : ℕ → A.M.F) (N : ℕ) (R B : ℝ), 0 < N →
    (∀ i < N, IsRat d (u i) R B) → (N : ℝ) ≤ s.lam ^ c → R ≤ s.lam ^ c → B ≤ 2 * s.J ^ 2 →
    ∃ w, IsRat d w (R + 1) (B + s.lam ^ C') ∧ dist w (aux_sym_1581 u N) ≤ s.aux_sym_1530 c ∧
      AuxNs6603 (s.aux_sym_1530 c) fun p : aux_sym_4191 C₀ s.J => dist (A.auxDef_6224 p.1 w) (aux_sym_1581 (fun i => A.auxDef_6224 p.1 (u i)) N) ≤
        s.aux_sym_1530 c := by
  obtain ⟨C', hC'⟩ := eventually_dist_le_lem_26 hA h₀ c
  refine ⟨C', ?_⟩
  filter_upwards [hC', eventually_le_lem_50 1 c c, eventually_lt_lem_7] with s hs hti ⟨_, _, hpos, anti⟩ u N R B hN hu h_step_13391
    hR hB
  obtain ⟨w, hw, aux_sym_1254, aux_sym_4542⟩ := hs u N R B hu h_step_13391 hR hB
  have e : ((N : ℝ≥0)⁻¹ : ℝ≥0) * (N : ℝ) = 1 := by
    push_cast; exact inv_mul_cancel₀ (Nat.cast_pos.2 hN).ne'
  have sc : ∀ x : ℝ, x ≤ N * s.aux_sym_1530 (2 * c + 1) → ((N : ℝ≥0)⁻¹ : ℝ≥0) * x ≤ s.aux_sym_1530 c := fun x hx =>
    (mul_le_mul_of_nonneg_left hx (by positivity)).trans
      (by rw [← mul_assoc, e, one_mul]; exact anti (by omega))
  refine ⟨_, (hw.smul hA (N : ℝ≥0)⁻¹).mono (by rw [← mul_assoc, e, one_mul])
    (by rw [← mul_assoc, e, one_mul]), (aux_sym_10020.dist_eq_of_nnreal_lem _ _ _).trans_le (sc _ aux_sym_1254),
    aux_sym_4542.mono (by rw [two_mul]; nlinarith [hpos (c + c + 1)]) fun p hp => ?_⟩
  rw [aux_sym_279.eq_of_nnreal_lem_449]
  exact (aux_sym_10020.dist_eq_of_nnreal_lem _ _ _).trans_le (sc _ hp)
theorem eventually_dist_le_lem (c : ℕ) : ∀ᶠ s : Sc in aux_decl_282, ∀ (y z : A.M.F) (R B : ℝ), IsRat d y R B →
    IsRat d z R B →
    R ≤ s.lam ^ c → B ≤ s.J ^ 3 →
    AuxNs6603 (s.aux_sym_1530 c) fun p : aux_sym_4191 C₀ s.J => dist y z ≤ dist (A.auxDef_6224 p.1 y) (A.auxDef_6224 p.1 z) + s.aux_sym_1530 c := by
  filter_upwards [eventually_dist_le_lem_15 hA h₀ c, eventually_le_lem_52 9 c] with s hs ⟨hδ, h_step_256, _⟩ y z R B hy hz hR hB
  obtain ⟨y', z', aux_sym_8322, aux_sym_9322, -, -, -, hM⟩ := hs y z R R B B hy hz hR hR hB hB
  refine hM.mono (by linarith) fun p hp => ?_
  linarith [hp.2, dist_triangle4 y y' z' z, dist_comm y y', dist_comm z z', aux_lem_20003 p.1 y' y,
    aux_lem_20003 p.1 z z', dist_triangle4 (A.auxDef_6224 p.1 y') (A.auxDef_6224 p.1 y) (A.auxDef_6224 p.1 z) (A.auxDef_6224 p.1 z')]
theorem eventually_dist_le_lem_6 (c : ℕ) : ∀ᶠ s : Sc in aux_decl_282, ∀ {k : ℕ} (E : aux_sym_279.AuxNs3693 A k), (E.aux_sym_5734 : ℝ) ≤ s.lam ^ c →
    Real.log (2 * E.H * E.aux_sym_5734) ≤ s.lam ^ c → ∑ v, d.D (E.z v) ≤ s.J ^ 4 →
    AuxNs6603 (s.aux_sym_1530 c) fun p : aux_sym_4191 C₀ s.J => ∀ E' : aux_sym_10033.AuxStruct29 (A.res p.1).M k, E.AuxNs3959 p.1 E' →
      ∀ x : ℤ × ℤ, E'.aux_sym_10349 (x.1, x.2) →
      dist (A.auxDef_6224 p.1 (E.aux_sym_347 (aux_sym_154 x))) (E'.aux_sym_347 (x.1, x.2)) ≤ s.aux_sym_1530 c := by
  filter_upwards [eventually_log_le_lem_8 h₀ (c + 1) c, eventually_le_lem_19 4, eventually_le_lem_51 4 c, eventually_le_lem_51 (4 * C) (4 * c), eventually_le_lem_14 2,
    eventually_lt_lem_7] with s hM hl aux_sym_5952 hJC hJ2 ⟨_, _, hti, _⟩ k E hR aux_sym_5417 hD
  obtain ⟨aux_sym_3986, e0, aux_sym_4847, aux_sym_5656⟩ := hA.goodReduction E
  have hC := hA.nonneg
  refine (hM aux_sym_3986 e0 fun T => (aux_sym_4847 T).trans ?_).mono le_rfl fun p hp E' h_step_42058 x hx =>
    (pow_le_pow_iff_left₀ dist_nonneg (hti c).le two_ne_zero).1
      (((aux_sym_5656 p.1 E' h_step_42058).2 x hx).trans (le_trans ?_ hp))
  · have h1 : C * (E.aux_sym_5734 : ℝ) ^ 2 * Real.log (2 * E.H * E.aux_sym_5734) ≤ C * (s.lam ^ c) ^ 2 * s.lam ^ c :=
      (mul_le_mul_of_nonneg_left aux_sym_5417 (by positivity)).trans (by gcongr)
    have := mul_le_mul_of_nonneg_left (add_le_add hD h1) (by positivity : 0 ≤ 2 * (E.aux_sym_5734 : ℝ))
    have := mul_le_mul_of_nonneg_right (show 2 * (E.aux_sym_5734 : ℝ) ≤ 2 * s.lam ^ c by linarith)
      (by positivity : 0 ≤ s.J ^ 4 + C * (s.lam ^ c) ^ 2 * s.lam ^ c)
    have := mul_le_mul_of_nonneg_right aux_sym_5952 (by positivity : 0 ≤ s.J ^ 4)
    have := mul_le_mul_of_nonneg_left hJ2 (by positivity : 0 ≤ s.J ^ 5)
    have := le_self_pow₀ (n := 5) (by linarith : 1 ≤ s.J) (by norm_num)
    linarith [show C * (s.lam ^ c) ^ 2 * s.lam ^ c * s.lam ^ c = C * s.lam ^ (4 * c) by ring,
      show s.J ^ 6 = s.J ^ 5 * s.J by ring]
  · refine mul_le_mul_of_nonneg_right ?_ (e0 _)
    rw [pow_succ]
    linarith [mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ s.lam ^ c)]
end aux_sym_4249.aux_sym_1256
