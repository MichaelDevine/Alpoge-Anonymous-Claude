module
public import Proofs.Measure.MeasureEventuallyFilter5
public import Proofs.Measure.MeasureEventuallyFilterLe14
public import Proofs.Measure.MeasurePrimeEventuallyDefs
public import Proofs.Measure.MeasureZmodPrimeLe26
public import Proofs.Measure.MeasureEventuallyFilter19
public import Proofs.Measure.MeasureEventuallyFilter14
public import Proofs.Measure.MeasureEventuallyFilter7
public import Proofs.Measure.MeasureEventuallyFilterLe7
public import Proofs.Measure.MeasureZmodEventually4

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs423
variable [aux_sym_5167.aux_sym_57.AuxNs34]
open aux_sym_10020
variable {A : aux_sym_279} {d : AuxNs273 A} {C : ℝ} {n C₀ : ℕ} (hA : aux_decl_646 d C) (h₀ : 10 ≤ C₀)
include h₀
theorem _root_.aux_sym_5167.aux_sym_57.aux_sym_5201
    [aux_sym_5167.aux_sym_57.aux_sym_5701 (n : ℝ)] : ∀ᶠ s : Sc in aux_sym_5167.aux_sym_57.aux_decl_282, ∀ (𝒮 : AuxStruct302 A n C₀ s) (j : ℕ), j < n → ∀ (B : auxDef_12253 s n C₀ j) (G y : A.M.F)
    (R D D' ε ε' ς e : ℝ), AuxNs10 d 𝒮 B G ε' D' → AuxNs343 d 𝒮 B y R D ε → AuxNs3684 B y G ς e →
    AuxNs6603 (ε + ε' + ς) fun p => ∃ yo, AuxStruct242 (𝒮 p).T j (ε * s.lam) yo ∧
      AuxStruct325 (𝒮 p).T s j (e + 2 * ε * s.lam + 4 * ε' * s.lam) (s.aux_decl_53 n C₀ (ex n j)) yo ∧
      dist (A.auxDef_6224 p.1 y) ((𝒮 p).aux_decl_62 (yo B.X)) ≤ ε * s.lam := by
  filter_upwards [aux_sym_5167.aux_sym_57.eventually_lem_20,
    aux_sym_5167.aux_sym_57.zmod_eventually_le_lem_4 n h₀] with s hs hat 𝒮 j hj B G y R D D' ε ε' ς e hG hy move
  refine ((hy.shadow.aux_decl_400 hG.lift).aux_decl_400 move).mono le_rfl ?_
  rintro p ⟨⟨⟨yo, sh, -, aux_sym_3679⟩, lift⟩, move⟩
  obtain ⟨E, hE⟩ := hat _ B.aux_sym_4378 (aux_le_lem_5493 n j) p
  have weight := mul_le_mul_of_nonneg_right hs.aux_le_lem_5672 (dist_nonneg.trans (lift E hE))
  exact ⟨yo, sh, (of_zmod_dist_lem_8 (𝒮 p) (s.aux_le_lem_3922 n C₀ _) (s.aux_le_lem_3922 n C₀ _) B hj.le sh.eqv aux_sym_3679 lift move).mono
    (by linarith), aux_sym_3679⟩
include hA
theorem _root_.aux_sym_5167.aux_sym_57.iterate (b : ℕ) (hb : 0 < b)
    [aux_sym_5167.aux_sym_57.aux_sym_5701 (n : ℝ)] [aux_sym_5167.aux_sym_57.aux_sym_5701 (C₀ : ℝ)] [aux_sym_5167.aux_sym_57.aux_sym_5701 (C : ℝ)] (h_step_10728 : 9 * b + 18 ≤ aux_sym_5167.aux_sym_57.AuxNs34.al) : ∃ a : ℕ, a = 12 * b + 21 ∧ (∀ c : ℕ, 2 * c + 900 ≤ aux_sym_5167.aux_sym_57.AuxNs34.be → ∃ C' : ℕ, C' = 2 * c + 899 ∧ (∀ᶠ s : Sc in aux_sym_5167.aux_sym_57.aux_decl_282, ∀ (𝒮 : AuxStruct302 A n C₀ s) (j : ℕ),
    j < n → ∀ (B : auxDef_12253 s n C₀ j) (G : A.M.F), AuxNs10 d 𝒮 B G (s.aux_sym_5656 a) (s.lam ^ c) →
    ∃ y, AuxNs343 d 𝒮 B y (s.lam ^ 3) (s.lam ^ C') (s.aux_sym_5656 b) ∧ AuxNs3684 B y G (s.aux_sym_5656 b) (3 * (s.aux_sym_5656 b * s.lam) + 1))) := by
  obtain ⟨a₁, h_step_21568, aux_sym_3753⟩ := aux_sym_5167.aux_sym_57.aux_sym_62 (n := n) hA h₀ (b + (2 * b + 3)) (aux_sym_5167.aux_sym_57.aux_sym_326 (by intro _ _; omega))
  obtain ⟨a₂, h_step_5753, aux_sym_5024⟩ := aux_sym_5167.aux_sym_57.eventually_le_lem_56 (n := n) hA h₀ (b + (2 * b + 3)) (aux_sym_5167.aux_sym_57.aux_sym_326 (by intro _ _; omega))
  refine ⟨a₁ + a₂, by omega, fun c h_step_16647 => ?_⟩
  obtain ⟨C₁, h_step_2944, aux_sym_3753⟩ := aux_sym_3753 c (aux_sym_5167.aux_sym_57.aux_sym_326 (by intro _ _; omega))
  obtain ⟨C₂, h_step_55408, aux_sym_5024⟩ := aux_sym_5024 c (aux_sym_5167.aux_sym_57.aux_sym_326 (by intro _ _; omega))
  refine ⟨C₁ + C₂ + 2, by omega, ?_⟩
  filter_upwards [aux_sym_5167.aux_sym_57.eventually_lem_20,
    aux_sym_3753,
    aux_sym_5024,
    aux_sym_5167.aux_sym_57.aux_lem_28924 1 (2 * b + 3) (aux_sym_5167.aux_sym_57.aux_le_lem_720 (by norm_num)) (aux_sym_5167.aux_sym_57.aux_sym_326 (by intro _ _; omega)),
    aux_sym_5167.aux_sym_57.eventually_le_lem_51 1 (C₁ + C₂ + 2) (aux_sym_5167.aux_sym_57.aux_le_lem_720 (by norm_num)) (aux_sym_5167.aux_sym_57.aux_sym_326 (by intro _ _; omega))]
    with s hs aux_sym_3753 aux_sym_5024 aux_sym_6910 aux_sym_5952 𝒮 j hj B G hG
  clear h_step_10728 h_step_16647 h_step_21568 h_step_5753 h_step_2944 h_step_55408
  set ε := s.aux_sym_5656 (b + (2 * b + 3)) with hε
  have hl := hs.aux_sym_9855
  have ht := hs.t
  have hε0 : 0 < ε := hs.aux_lt_lem_457 _
  set M := ⌊2 * s.t ^ (2 * b + 2)⌋₊ + 1 with hM
  have aux_sym_5406 : 1 ≤ s.t ^ (2 * b + 2) := one_le_pow₀ (by linarith)
  have h_step_24840 : 2 * s.t ^ (2 * b + 2) < M := by rw [hM]; push_cast; exact Nat.lt_floor_add_one _
  have aux_sym_2731 : (M : ℝ) ≤ s.t ^ (2 * b + 3) := by
    have := Nat.floor_le (a := 2 * s.t ^ (2 * b + 2)) (by linarith)
    rw [hM, pow_succ s.t (2 * b + 2)]
    push_cast
    nlinarith
  have aux_sym_5639 : ∀ i < M, s.lam ^ 2 + i * (4 * s.lam * s.t) ≤ s.lam ^ 3 ∧
      s.lam ^ C₁ + i * s.lam ^ C₂ ≤ s.lam ^ (C₁ + C₂ + 2) ∧ (i + 1) * ε ≤ s.aux_sym_5656 b := by
    intro i hi
    have hi₁ : (i : ℝ) + 1 ≤ s.t ^ (2 * b + 3) := le_trans (by exact_mod_cast hi) aux_sym_2731
    have hi₂ : (i : ℝ) ≤ s.lam := by linarith
    refine ⟨?_, ?_, (mul_le_mul_of_nonneg_right hi₁ hε0.le).trans_eq (hs.aux_eq_lem_5516 _ _)⟩
    · have h₁ : (i : ℝ) * (4 * s.lam * s.t) ≤ s.lam * (4 * s.lam * s.t) := by gcongr
      have h₂ : s.lam ^ 2 * (100 * s.t) ≤ s.lam ^ 2 * s.lam := by gcongr; nlinarith [hs.lam]
      linarith [hs.aux_lem_5955 (show 2 < 3 by omega), hs.aux_le_lem_73 3]
    · have h₁ : (i : ℝ) * s.lam ^ C₂ ≤ s.lam ^ (C₂ + 1) := by rw [pow_succ']; gcongr
      linarith [hs.aux_le_lem_7807 (show C₁ < C₁ + C₂ + 2 by omega)    (show C₂ + 1 < C₁ + C₂ + 2 by omega)]
  have sq : s.aux_sym_5656 b ^ 2 = s.aux_sym_5656 (2 * b) := by rw [Sc.aux_sym_5656, Sc.aux_sym_5656, ← pow_mul, mul_comm]
  refine (aux_lt_lem_1032 (M := M) (N := fun y => aux_sym_2804 y ^ 2) (N₀ := (s.t * s.lam) ^ 2)
    (κ := s.aux_sym_5656 (2 * b) * s.lam ^ 2 / 2)
    (St := fun i y => AuxNs343 d 𝒮 B y (s.lam ^ 2 + i * (4 * s.lam * s.t)) (s.lam ^ C₁ + i * s.lam ^ C₂) ((i + 1) * ε))
    (aux_sym_8606 := fun y => AuxNs3684 B y G (s.aux_sym_5656 b) (3 * (s.aux_sym_5656 b * s.lam) + 1))
    (by have := hs.aux_lt_lem_457 (2 * b); positivity) (fun _ => sq_nonneg _) ?_ ?_ ?_).elim
    fun i ⟨hi, y, hy, move⟩ => ⟨y, aux_lem_26553 hs hy (aux_sym_5639 i hi).1 (aux_sym_5639 i hi).2.1 (aux_sym_5639 i hi).2.2, move⟩
  · have h₁ : s.t ^ (2 * b + 2) * s.aux_sym_5656 (2 * b) = s.t ^ 2 := by
      have := hs.aux_eq_lem_5516 (2 * b) 0
      rw [zero_add, Sc.aux_sym_5656, Sc.aux_sym_5656, pow_zero] at this
      rw [pow_add, mul_right_comm, Sc.aux_sym_5656, this, one_mul]
    have h₂ := mul_lt_mul_of_pos_right h_step_24840 (half_pos (mul_pos (hs.aux_lt_lem_457 (2 * b)) (pow_pos hl 2)))
    refine lt_of_eq_of_lt ?_ h₂
    rw [mul_pow, ← h₁]
    ring
  · obtain ⟨y, hy, h_step_14260⟩ := aux_sym_3753 𝒮 j hj B G (aux_lem_30396 hG (hs.aux_le_lem_9100 (by omega)))
    exact ⟨y, by simpa using hy, pow_le_pow_left₀ (aux_sym_6881 _) h_step_14260 2⟩
  · intro i hi y hy h_step_14260
    obtain ⟨hR, hD, he⟩ := aux_sym_5639 i hi
    have h_step_52342 : aux_sym_2804 y ≤ s.t * s.lam := (abs_le_of_sq_le_sq' h_step_14260 (by positivity)).2
    obtain ⟨y', Ψ, hΨ, hy', h_step_29159, move⟩ := aux_sym_5024 𝒮 j hj B G y _ _ _ (aux_lem_30396 hG (hs.aux_le_lem_9100 (by omega))) hy hR
      (by linarith) (by linarith [hs.aux_le_lem_10239 hb]) (by nlinarith)
    rcases le_or_gt Ψ ((s.aux_sym_5656 b * s.lam) ^ 2) with small | aux_sym_9646
    · have : √Ψ ≤ s.aux_sym_5656 b * s.lam := Real.sqrt_le_iff.2 ⟨(mul_pos (hs.aux_lt_lem_457 b) hl).le, small⟩
      exact .inl (AuxNs6603.mono move (hs.aux_le_lem_9100 (by omega)) fun _ hp => hp.trans (by linarith))
    · refine .inr ⟨y', aux_lem_26553 hs hy' ?_ ?_ ?_, ?_⟩
      iterate 3 exact le_of_eq (by push_cast; ring)
      rw [mul_pow, sq] at aux_sym_9646
      linarith [mul_le_mul_of_nonneg_right (hs.aux_le_lem_7001 (show 2 * b < b + (2 * b + 3) by omega)) (sq_nonneg s.lam),
        mul_pos hε0 (pow_pos hl 2)]
theorem _root_.aux_sym_5167.aux_sym_57.aux_sym_105 {j : ℕ} (hj : j < n) (a' : ℕ)
    [aux_sym_5167.aux_sym_57.aux_sym_5701 (n : ℝ)] [aux_sym_5167.aux_sym_57.aux_sym_5701 (C₀ : ℝ)] [aux_sym_5167.aux_sym_57.aux_sym_5701 (C : ℝ)] (h_step_10728 : 9 * a' + 27 ≤ aux_sym_5167.aux_sym_57.AuxNs34.al) :
    ∃ a : ℕ, a = 13 * a' + 34 ∧ (∀ c : ℕ, 2 * c + 900 ≤ aux_sym_5167.aux_sym_57.AuxNs34.be → ∃ C' : ℕ, C' = 2 * c + 899 ∧ (aux_sym_5167.aux_sym_57.AuxNs4656 d n C₀ j a c → aux_sym_5167.aux_sym_57.AuxNs21 d n C₀ j a' C')) := by
  obtain ⟨a, h_step_21568, aux_sym_6565⟩ := aux_sym_5167.aux_sym_57.iterate (n := n) hA h₀ (a' + 1) a'.succ_pos (aux_sym_5167.aux_sym_57.aux_sym_326 (by intro _ _; omega))
  refine ⟨a + (a' + 1), by omega, fun c h_step_16647 => ?_⟩
  obtain ⟨C', h_step_5753, aux_sym_6565⟩ := aux_sym_6565 c (aux_sym_5167.aux_sym_57.aux_sym_326 (by intro _ _; omega))
  refine ⟨C', by omega, fun h => ?_⟩
  filter_upwards [aux_sym_5167.aux_sym_57.eventually_lem_20,
    aux_sym_5167.aux_sym_57.aux_sym_5549 (n := n) h₀ h,
    aux_sym_6565,
    aux_sym_5167.aux_sym_57.aux_sym_5201 (d := d) (n := n) h₀,
    aux_sym_5167.aux_sym_57.eventually_le_lem_59 (a' + 1) (aux_sym_5167.aux_sym_57.aux_sym_326 (by intro _ _; omega))]
    with s hs h_step_32568 aux_sym_6565 hper one 𝒮
  clear h_step_10728 h_step_16647 h_step_21568 h_step_5753
  obtain ⟨B, G, hG⟩ := h_step_32568 𝒮
  obtain ⟨y, hy, move⟩ := aux_sym_6565 𝒮 j hj B G (aux_lem_30396 hG (hs.aux_le_lem_9100 (by omega)))
  have small := mul_le_mul_of_nonneg_right (hs.aux_le_lem_1042 a') hs.aux_sym_9855.le
  refine ⟨B.aux_sym_7812, y, hy.rat, (hper 𝒮 j hj B G y _ _ _ _ _ _ _ (aux_lem_30396 hG (hs.aux_le_lem_9100 (show a' + 1 ≤ _ by omega)))
    hy move).mono (by linarith [hs.aux_le_lem_1042 a', hs.aux_lt_lem_457 (a' + 1)]) fun p ⟨yo, sh, hp, aux_sym_3679⟩ =>
      ⟨yo, sh.mono (by linarith), hp.mono (by linarith), aux_sym_3679.trans (by linarith)⟩⟩
end aux_sym_4249.aux_sym_1256.AuxNs423
