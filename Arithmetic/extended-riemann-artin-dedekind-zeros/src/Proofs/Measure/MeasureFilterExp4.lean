module
public import Proofs.Measure.MeasureZmodFilter23
public import Proofs.Measure.MeasurableMeasureMatrix12
public import Proofs.Measure.MeasureExpLogLe3
public import Proofs.Finset.ExpLogNnrealLe6
public import Proofs.Measure.MeasurableMeasureExp10

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.aux_sym_142.MeasureFilterNs26
open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_10207.AuxNs829 aux_sym_10207.Filter aux_sym_10207.aux_sym_142 aux_sym_10207.aux_sym_142.MeasurableMeasureNs121

theorem nnreal_lem_63 (n : ℕ) : AuxNs5949 n (0 : ℕ → ℝ → ℝ≥0) :=
  ⟨fun _ => measurable_zero, ⟨0, fun _ _ => by simp⟩, fun _ _ => by simp, fun _ _ => rfl⟩

theorem nnreal_lem_66 (g : aux_sym_6503) : g.AuxNs4445 (0 : ℕ → ℝ → ℝ≥0) :=
  ⟨fun _ _ _ _ _ _ _ => rfl, fun _ _ _ => rfl⟩

theorem aux_lem_20473 (g : aux_sym_6503) (f : ℕ → ℕ) : g.AuxNs4445 (nnrealFinsetIndicatorDef_6 g f) := by
  refine ⟨fun m i₀ _ μ hμ μ' hμ' => ?_, fun m μ hμ => ?_⟩
  · unfold nnrealFinsetIndicatorDef_6
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs
    · by_cases hi : i = i₀
      · subst hi
        rw [Set.indicator_of_mem hμ, Set.indicator_of_mem hμ']
        rfl
      · rw [Set.indicator_of_notMem (fun h => hi (aux_sym_9833.MeasurableMeasureNs49.aux_eq_lem_7828 g h hμ)),
          Set.indicator_of_notMem (fun h => hi (aux_sym_9833.MeasurableMeasureNs49.aux_eq_lem_7828 g h hμ'))]
    · rfl
  · unfold nnrealFinsetIndicatorDef_6
    refine Finset.sum_eq_zero fun i hi => ?_
    split_ifs
    · exact Set.indicator_of_notMem (hμ i (Finset.mem_range.1 hi)) _
    · rfl

theorem nnreal_le_lem (g : aux_sym_6503) (f : ℕ → ℕ) {n : ℕ} (aux_sym_875 : ∀ i, f i ≤ n) (p : Prop) [Decidable p] :
    AuxNs5949 n (if p then (0 : ℕ → ℝ → ℝ≥0) else nnrealFinsetIndicatorDef_6 g f) ∧
      g.AuxNs4445 (if p then (0 : ℕ → ℝ → ℝ≥0) else nnrealFinsetIndicatorDef_6 g f) ∧
      ∀ m μ, (if p then (0 : ℕ → ℝ → ℝ≥0) else nnrealFinsetIndicatorDef_6 g f) m μ ≤ 1 := by
  split_ifs
  · exact ⟨nnreal_lem_63 n, nnreal_lem_66 g, fun _ _ => by simp⟩
  · exact ⟨aux_lem_10314 g aux_sym_875, aux_lem_20473 g f, aux_le_lem_3636 g f⟩

theorem aux_le_lem_8907 {a b c a' b' c' : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h1 : a ≤ a') (h2 : b ≤ b')
    (h3 : c ≤ c') : a * b * c ≤ a' * b' * c' :=
  mul_le_mul (mul_le_mul h1 h2 hb (ha.trans h1)) h3 hc (mul_nonneg (ha.trans h1) (hb.trans h2))

theorem aux_le_lem_7666 {x E : ℝ} {k : ℕ} (hx : 1 ≤ x) (hE : 2 ≤ E) (h : x ≤ E ^ k) :
    ∃ m : ℕ, 0 < m ∧ x ≤ m ∧ (m : ℝ) ≤ E ^ (k + 1) := by
  refine ⟨⌈x⌉₊, Nat.ceil_pos.mpr (by linarith), Nat.le_ceil x, ?_⟩
  have h1 := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ x by linarith)
  have h_step_19626 : 0 ≤ E ^ k := pow_nonneg (by linarith) k
  calc (⌈x⌉₊ : ℝ) ≤ 2 * x := by linarith
    _ ≤ E * E ^ k := mul_le_mul hE h (by linarith) (by linarith)
    _ = E ^ (k + 1) := by ring

theorem log_le_lem_708 {m : ℕ} {Θ E : ℝ} {K : ℕ} (hE : E = Real.exp Θ) (hm : 0 < m) (h : (m : ℝ) ≤ E ^ K) :
    Real.log m ≤ K * Θ := by
  subst hE
  have := Real.log_le_log (by exact_mod_cast hm) h
  rwa [Real.log_pow, Real.log_exp] at this

theorem aux_le_lem_6996 {r : ℕ} {Θ E : ℝ} (hr : (r : ℝ) ≤ Θ) (hE : E = Real.exp Θ) :
    (3 : ℝ) ^ r * ((r : ℝ) + 1) ≤ E ^ 3 := by
  subst hE
  have h2 : (r : ℝ) + 1 ≤ 2 ^ r := by
    have := Nat.lt_iff_add_one_le.mp (Nat.lt_two_pow_self (n := r))
    exact_mod_cast this
  have aux_sym_10106 : (6 : ℝ) ≤ Real.exp 3 := by
    have h1 := Real.add_one_le_exp (1 : ℝ)
    have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    have h_step_21241 : (2 : ℝ) ^ 3 ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
    rw [h3]
    norm_num at h_step_21241
    linarith
  calc (3 : ℝ) ^ r * ((r : ℝ) + 1) ≤ 3 ^ r * 2 ^ r := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = 6 ^ r := by rw [← mul_pow]; norm_num
    _ ≤ Real.exp 3 ^ r := pow_le_pow_left₀ (by norm_num) aux_sym_10106 r
    _ = Real.exp (r * 3) := (Real.exp_nat_mul 3 r).symm
    _ ≤ Real.exp (3 * Θ) := Real.exp_le_exp.mpr (by linarith)
    _ = Real.exp Θ ^ 3 := by rw [← Real.exp_nat_mul]; norm_num

theorem log_le_lem_170 (h_step_8873 : aux_sym_9833.expNnrealDef_4) : ∀ ce : ℕ, ∃ c K : ℕ, 1 ≤ K ∧
    ∀ (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503), g.β⁻¹ ≤ sc.τ → aux_sym_4585 c sc g sc.T → (g.β * sc.T) ^ c ≤ sc.G →
    aux_sym_7357.auxDef_12108 sc → sc.e = (sc.T ^ ce)⁻¹ →
    ∀ (Θ : ℝ) (r k : ℕ), 1 ≤ r → k ≤ r → r ≤ sc.n → (r : ℝ) ≤ Θ → 100 ≤ Θ → Θ ^ c ≤ sc.T →
      sc.n * Real.log sc.Y ≤ Θ → Real.log (g.β * sc.T) ≤ Θ →
    ∀ f : ℕ → ℕ, (∀ i, f i ≤ sc.n) →
    ∃ (q' q Q' Q q₀ : ℕ) (_ : NeZero q') (_ : NeZero q) (_ : NeZero Q') (_ : NeZero Q) (_ : NeZero q₀),
      10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * q' ∧
      (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ q ∧
      (q' : ℝ) * sc.T ^ 10 ≤ Q' ∧ (q : ℝ) * sc.T ^ 10 ≤ Q ∧
      (Q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ Q ∧
      (Q' : ℝ) * sc.T ≤ sc.τ * q₀ ∧
      Real.log q' ≤ K * Θ ∧ Real.log q ≤ K * Θ ∧ Real.log Q' ≤ K * Θ ∧ Real.log Q ≤ K * Θ ∧
      Real.log q₀ ≤ K * Θ ∧
      Nonempty (w.AuxNs3805 sc q (nnrealFinsetIndicatorDef_6 g f)) ∧
      Nonempty (∀ α, w.AuxNs3805 sc Q (nnrealDef_126 g f r k α)) ∧
      Nonempty (∀ α, w.AuxNs3805 sc Q (nnrealDef_209 g f r (r - k) α)) ∧
      Nonempty (∀ α, w.AuxNs3805 sc q₀ (nnrealDef_54 r k g f α)) := by
  intro ce
  obtain ⟨cF, hF⟩ := aux_sym_10207.aux_sym_5838.AuxNs5409.log_nnreal_le_lem_10 h_step_8873 ce
  refine ⟨cF + 31, cF + 30, by omega, ?_⟩
  intro w sc g h_step_37521 hW hG h_step_17620 he Θ r k hr hk h_step_44660 h_step_8765 hΘ h_step_41210 h_step_55190 h_step_45884 f hf
  have h_step_49552 : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith
  have h_step_31128 : 0 < sc.τ := sc.aux_sym_3445
  have hτi : 0 ≤ sc.τ⁻¹ := inv_nonneg.mpr h_step_31128.le
  have h_step_10953 : (1 : ℝ) ≤ g.β := (one_le_pow₀ aux_sym_9572).trans hW.2.2.1
  have h_step_45916 : 0 < g.β := g.fld_2271
  have hB1 : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
  have hB0 : 0 < g.β * sc.T := by linarith
  obtain ⟨E, h_step_41183⟩ : ∃ E : ℝ, E = Real.exp Θ := ⟨_, rfl⟩
  have hE : Θ + 1 ≤ E := by rw [h_step_41183]; exact Real.add_one_le_exp Θ
  have aux_sym_2947 : (2 : ℝ) ≤ E := by linarith
  have aux_sym_4735 : (1 : ℝ) ≤ E := by linarith
  have h_step_4308 : (0 : ℝ) ≤ E := by linarith
  have h_step_36968 : ∀ a b : ℕ, a ≤ b → E ^ a ≤ E ^ b := fun a b h => pow_le_pow_right₀ aux_sym_4735 h
  have h_step_19626 : ∀ a : ℕ, 1 ≤ E ^ a := fun a => one_le_pow₀ aux_sym_4735
  have h_step_31046 : g.β * sc.T ≤ E := by rw [h_step_41183]; exact (Real.log_le_iff_le_exp hB0).mp h_step_45884
  have h_step_42701 : sc.T ≤ E := by nlinarith
  have h_step_20004 : sc.τ⁻¹ ≤ E := ((inv_le_comm₀ h_step_31128 h_step_45916).mpr h_step_37521).trans (by nlinarith)
  have hYE : sc.Y ^ sc.n ≤ E := by
    rcases le_or_gt (sc.Y ^ sc.n) 0 with h | h
    · linarith
    · rw [h_step_41183]
      refine (Real.log_le_iff_le_exp h).mp ?_
      rw [Real.log_pow]
      exact h_step_55190
  have h_step_53901 : sc.T ^ 10 ≤ E ^ 10 := pow_le_pow_left₀ aux_sym_4786.le h_step_42701 10
  have h_step_8104 : 0 ≤ sc.T ^ 10 := pow_nonneg aux_sym_4786.le 10
  have hD : (3 : ℝ) ^ r * ((r : ℝ) + 1) ≤ E ^ 3 := aux_le_lem_6996 h_step_8765 h_step_41183
  have h_step_30864 : (0 : ℝ) ≤ 3 ^ r * ((r : ℝ) + 1) := by positivity
  have hA : sc.Y ^ sc.n * (g.β * sc.T) ^ cF ≤ E ^ (cF + 1) := by
    have h1 : (g.β * sc.T) ^ cF ≤ E ^ cF := pow_le_pow_left₀ hB0.le h_step_31046 cF
    calc sc.Y ^ sc.n * (g.β * sc.T) ^ cF ≤ E * E ^ cF :=
          (mul_le_mul_of_nonneg_right hYE (pow_nonneg hB0.le cF)).trans (mul_le_mul_of_nonneg_left h1 h_step_4308)
      _ = E ^ (cF + 1) := by ring
  have hx1 : max (10 * sc.Y ^ sc.n * sc.T / sc.τ) 1 ≤ E ^ 4 := by
    refine max_le ?_ (h_step_19626 4)
    rw [div_eq_mul_inv]
    have h1 : 10 * sc.Y ^ sc.n ≤ E * E := by
      nlinarith [mul_le_mul_of_nonneg_right (show (10 : ℝ) ≤ E by linarith) h_step_4308]
    calc 10 * sc.Y ^ sc.n * sc.T * sc.τ⁻¹ ≤ (E * E) * sc.T * sc.τ⁻¹ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 aux_sym_4786.le) hτi
      _ ≤ (E * E) * E * E := aux_le_lem_8907 (mul_nonneg h_step_4308 h_step_4308) aux_sym_4786.le hτi le_rfl h_step_42701 h_step_20004
      _ = E ^ 4 := by ring
  obtain ⟨q', h_step_53183, h_step_19420, h_step_31901⟩ := aux_le_lem_7666 (le_max_right _ _) aux_sym_2947 hx1
  have h_step_48507 : (0 : ℝ) ≤ q' := Nat.cast_nonneg _
  have h1 : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * q' := by
    have h := le_trans (le_max_left _ _) h_step_19420
    rw [div_le_iff₀ h_step_31128] at h
    linarith
  have hx2 : max (max ((q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10) (sc.Y ^ sc.n * (g.β * sc.T) ^ cF)) 1 ≤
      E ^ (cF + 18) := by
    refine max_le (max_le ?_ (hA.trans (h_step_36968 _ _ (by omega)))) (h_step_19626 _)
    calc (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 = q' * (3 ^ r * (r + 1)) * sc.T ^ 10 := by ring
      _ ≤ E ^ (4 + 1) * E ^ 3 * E ^ 10 := aux_le_lem_8907 h_step_48507 h_step_30864 h_step_8104 h_step_31901 hD h_step_53901
      _ = E ^ 18 := by ring
      _ ≤ E ^ (cF + 18) := h_step_36968 _ _ (by omega)
  obtain ⟨q, aux_sym_2439, h_step_14307, h_step_49614⟩ := aux_le_lem_7666 (le_max_right _ _) aux_sym_2947 hx2
  have h2 : (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ q :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) h_step_14307
  have h_step_37499 : sc.Y ^ sc.n * (g.β * sc.T) ^ cF ≤ q :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) h_step_14307
  have hx3 : max ((q' : ℝ) * sc.T ^ 10) 1 ≤ E ^ 15 := by
    refine max_le ?_ (h_step_19626 _)
    calc (q' : ℝ) * sc.T ^ 10 ≤ E ^ (4 + 1) * E ^ 10 := mul_le_mul h_step_31901 h_step_53901 h_step_8104 (pow_nonneg h_step_4308 _)
      _ = E ^ 15 := by ring
  obtain ⟨Q', h_step_54612, h_step_45806, h_step_21875⟩ := aux_le_lem_7666 (le_max_right _ _) aux_sym_2947 hx3
  have h_step_11392 : (0 : ℝ) ≤ Q' := Nat.cast_nonneg _
  have h3 : (q' : ℝ) * sc.T ^ 10 ≤ Q' := le_trans (le_max_left _ _) h_step_45806
  have h_step_28230 : max (max (max ((q : ℝ) * sc.T ^ 10) ((Q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10))
      (sc.Y ^ sc.n * (g.β * sc.T) ^ cF)) 1 ≤ E ^ (cF + 29) := by
    refine max_le (max_le (max_le ?_ ?_) (hA.trans (h_step_36968 _ _ (by omega)))) (h_step_19626 _)
    · calc (q : ℝ) * sc.T ^ 10 ≤ E ^ (cF + 18 + 1) * E ^ 10 :=
            mul_le_mul h_step_49614 h_step_53901 h_step_8104 (pow_nonneg h_step_4308 _)
        _ = E ^ (cF + 29) := by ring
    · calc (Q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 = Q' * (3 ^ r * (r + 1)) * sc.T ^ 10 := by ring
        _ ≤ E ^ (15 + 1) * E ^ 3 * E ^ 10 := aux_le_lem_8907 h_step_11392 h_step_30864 h_step_8104 h_step_21875 hD h_step_53901
        _ = E ^ 29 := by ring
        _ ≤ E ^ (cF + 29) := h_step_36968 _ _ (by omega)
  obtain ⟨Q, h_step_17208, hQx, h_step_852⟩ := aux_le_lem_7666 (le_max_right _ _) aux_sym_2947 h_step_28230
  have h4 : (q : ℝ) * sc.T ^ 10 ≤ Q :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hQx
  have h5 : (Q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ Q :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hQx
  have h_step_43385 : sc.Y ^ sc.n * (g.β * sc.T) ^ cF ≤ Q :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hQx
  have h_step_13333 : max (max ((Q' : ℝ) * sc.T / sc.τ) (sc.Y ^ sc.n * (g.β * sc.T) ^ cF)) 1 ≤ E ^ (cF + 18) := by
    refine max_le (max_le ?_ (hA.trans (h_step_36968 _ _ (by omega)))) (h_step_19626 _)
    rw [div_eq_mul_inv]
    calc (Q' : ℝ) * sc.T * sc.τ⁻¹ ≤ E ^ (15 + 1) * E * E := aux_le_lem_8907 h_step_11392 aux_sym_4786.le hτi h_step_21875 h_step_42701 h_step_20004
      _ = E ^ 18 := by ring
      _ ≤ E ^ (cF + 18) := h_step_36968 _ _ (by omega)
  obtain ⟨q₀, h_step_36020, h_step_43038, h_step_30501⟩ := aux_le_lem_7666 (le_max_right _ _) aux_sym_2947 h_step_13333
  have aux_sym_10106 : (Q' : ℝ) * sc.T ≤ sc.τ * q₀ := by
    have h := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) h_step_43038
    rw [div_le_iff₀ h_step_31128] at h
    linarith
  have h_step_38719 : sc.Y ^ sc.n * (g.β * sc.T) ^ cF ≤ q₀ :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) h_step_43038
  have aux_sym_2961 : Real.log q' ≤ ((cF + 30 : ℕ) : ℝ) * Θ :=
    log_le_lem_708 h_step_41183 h_step_53183 (h_step_31901.trans (h_step_36968 _ _ (by omega)))
  have aux_sym_7560 : Real.log q ≤ ((cF + 30 : ℕ) : ℝ) * Θ :=
    log_le_lem_708 h_step_41183 aux_sym_2439 (h_step_49614.trans (h_step_36968 _ _ (by omega)))
  have h_step_27671 : Real.log Q' ≤ ((cF + 30 : ℕ) : ℝ) * Θ :=
    log_le_lem_708 h_step_41183 h_step_54612 (h_step_21875.trans (h_step_36968 _ _ (by omega)))
  have h_step_2231 : Real.log Q ≤ ((cF + 30 : ℕ) : ℝ) * Θ :=
    log_le_lem_708 h_step_41183 h_step_17208 (h_step_852.trans (h_step_36968 _ _ (by omega)))
  have h_step_20083 : Real.log q₀ ≤ ((cF + 30 : ℕ) : ℝ) * Θ :=
    log_le_lem_708 h_step_41183 h_step_36020 (h_step_30501.trans (h_step_36968 _ _ (by omega)))
  have h_step_2236 : ((cF + 30 : ℕ) : ℝ) * Θ ≤ sc.T := by
    have hK : ((cF + 30 : ℕ) : ℝ) ≤ Θ ^ (cF + 30) := by
      have h2p : ((cF + 30 : ℕ) : ℝ) ≤ 2 ^ (cF + 30) := by
        exact_mod_cast (Nat.lt_two_pow_self (n := cF + 30)).le
      exact h2p.trans (pow_le_pow_left₀ (by norm_num) (by linarith) _)
    calc ((cF + 30 : ℕ) : ℝ) * Θ ≤ Θ ^ (cF + 30) * Θ := mul_le_mul_of_nonneg_right hK (by linarith)
      _ = Θ ^ (cF + 31) := by ring
      _ ≤ sc.T := h_step_41210
  have h_step_16388 : aux_sym_4585 cF sc g sc.T := aux_sym_9833.AuxNs3631.aux_lem_15531 hW (by omega)
  have h_step_32086 : (g.β * sc.T) ^ cF ≤ sc.G := (pow_le_pow_right₀ hB1 (by omega)).trans hG
  have aux_sym_5952 : ∀ (b : ℕ → ℝ → ℝ≥0) (m : ℕ) [NeZero m], AuxNs5949 sc.n b → g.AuxNs4445 b → (∀ j μ, b j μ ≤ 1) →
      sc.Y ^ sc.n * (g.β * sc.T) ^ cF ≤ m → Real.log m ≤ ((cF + 30 : ℕ) : ℝ) * Θ →
      Nonempty (w.AuxNs3805 sc m b) :=
    fun b m _ hb h_step_23016 hle hm hl => hF w sc g h_step_16388 h_step_32086 he h_step_37521 b m hb h_step_23016 hle hm (hl.trans h_step_2236)
  haveI : NeZero q := ⟨aux_sym_2439.ne'⟩
  haveI : NeZero Q := ⟨h_step_17208.ne'⟩
  haveI : NeZero q₀ := ⟨h_step_36020.ne'⟩
  refine ⟨q', q, Q', Q, q₀, ⟨h_step_53183.ne'⟩, inferInstance, ⟨h_step_54612.ne'⟩, inferInstance, inferInstance,
    h1, h2, h3, h4, h5, aux_sym_10106, aux_sym_2961, aux_sym_7560, h_step_27671, h_step_2231, h_step_20083,
    aux_sym_5952 _ q (aux_lem_10314 g hf) (aux_lem_20473 g f) (aux_le_lem_3636 g f) h_step_37499 aux_sym_7560, ?_, ?_, ?_⟩
  · refine ⟨fun α => Classical.choice ?_⟩
    obtain ⟨hs, ho, hl⟩ := nnreal_le_lem g f hf ((α.2 : ℕ) < k)
    exact aux_sym_5952 (nnrealDef_126 g f r k α) Q hs ho hl h_step_43385 h_step_2231
  · refine ⟨fun α => Classical.choice ?_⟩
    obtain ⟨hs, ho, hl⟩ := nnreal_le_lem g f hf (r - k < (α.2 : ℕ))
    exact aux_sym_5952 (nnrealDef_209 g f r (r - k) α) Q hs ho hl h_step_43385 h_step_2231
  · exact ⟨fun α => Classical.choice (aux_sym_5952 (nnrealDef_54 r k g f α) q₀ (aux_lem_28600 k g hf α)
      (aux_lem_13684 r k g f α) (aux_le_lem_3516 hr hk g f α) h_step_38719 h_step_20083)⟩

end aux_sym_10207.aux_sym_142.MeasureFilterNs26
