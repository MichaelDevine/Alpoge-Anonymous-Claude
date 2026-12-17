module
public import Proofs.Measure.MeasureLogNnrealLe9
public import Proofs.Measure.MeasureZmodPrimeNeZero
public import Proofs.Measure.MeasureExpLogLe3
public import Proofs.Finset.FinsetLe13

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.aux_sym_142.AuxNs1394.AuxNs2957

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207

private theorem aux_ne_zero_lem_597 {n m : ℕ} {g : aux_sym_6503} {a : ℕ → ℝ → ℝ≥0} {f : ℝ≥0 → ℝ≥0}
    (hf : Continuous f) (hmono : Monotone f) (h0 : f 0 = 0) (hle : ∀ x, f x ≤ x) (hmn : m ≤ n)
    (ha : AuxNs5949 m a) (aux_sym_4153 : ∀ j μ, a j μ ≤ 1) (hon : g.AuxNs4445 a) :
    AuxNs5949 m (fun j μ => f (a j μ)) ∧ AuxNs5949 n (fun j μ => f (a j μ)) ∧ (∀ j μ, f (a j μ) ≤ 1) ∧
      g.AuxNs4445 (fun j μ => f (a j μ)) ∧ ∀ j μ, f (a j μ) ≠ 0 → a j μ ≠ 0 := by
  have hs : AuxNs5949 m (fun j μ => f (a j μ)) := by
    obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
    refine ⟨fun j => hf.measurable.comp (hm j), ⟨f B, fun j μ => hmono (hB j μ)⟩,
      fun j μ => hmono (hd j μ), fun j hj => ?_⟩
    funext μ
    simp [hz j hj, h0]
  refine ⟨hs, ⟨hs.1, hs.2.1, hs.2.2.1, fun j hj => hs.2.2.2 j (hmn.trans hj)⟩,
    fun j μ => (hle _).trans (aux_sym_4153 j μ),
    ⟨fun j i hi μ hμ μ' hμ' => congrArg f (hon.1 j i hi μ hμ μ' hμ'),
      fun j μ hμ => by simp only [hon.2 j μ hμ, h0]⟩,
    fun j μ h h' => h (by rw [h', h0])⟩

private theorem aux_le_lem_4538 {x : ℝ} (hx : 1 ≤ x) : ∃ k : ℕ, x ≤ 2 ^ k ∧ (2 : ℝ) ^ k ≤ 2 * x := by
  classical
  have hex : ∃ k : ℕ, x ≤ 2 ^ k := by
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt x (by norm_num : (1 : ℝ) < 2)
    exact ⟨k, hk.le⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  rcases h : Nat.find hex with _ | k
  · rw [pow_zero]
    linarith
  · have hlt : (2 : ℝ) ^ k < x := not_le.mp (Nat.find_min hex (by omega))
    rw [pow_succ]
    linarith

private theorem aux_le_lem_9395 {q' : ℕ} (hq' : ∃ e' : ℕ, q' = 2 ^ e') {X A : ℝ} (hX : 1 ≤ X)
    (hA : 1 ≤ A) (h : 2 * X * A ≤ q') :
    ∃ d : ℕ, 0 < d ∧ d ∣ q' ∧ X ≤ d ∧ (d : ℝ) * A ≤ q' := by
  obtain ⟨e', rfl⟩ := hq'
  obtain ⟨k, aux_sym_6640, aux_sym_969⟩ := aux_le_lem_4538 hX
  push_cast at h
  have h_step_27813 : 2 * X ≤ 2 * X * A := le_mul_of_one_le_right (by linarith) hA
  refine ⟨2 ^ k, by positivity, ?_, by exact_mod_cast aux_sym_6640, ?_⟩
  · apply Nat.pow_dvd_pow
    have hk : (2 : ℝ) ^ k ≤ 2 ^ e' := by linarith
    exact (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hk
  · push_cast
    have h_step_37854 : 0 ≤ A := by linarith
    calc (2 : ℝ) ^ k * A ≤ 2 * X * A := mul_le_mul_of_nonneg_right aux_sym_969 h_step_37854
      _ ≤ 2 ^ e' := h

private theorem aux_le_lem_5179 {T : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) :
    T ^ (1 / 1000 : ℝ) ≤ T / 4 := by
  have aux_sym_4786 : 0 ≤ T := le_trans (by positivity) hT
  obtain ⟨x, h_step_5469⟩ : ∃ x : ℝ, x = T ^ (1 / 1000 : ℝ) := ⟨_, rfl⟩
  rw [← h_step_5469]
  have hx0 : 0 ≤ x := h_step_5469 ▸ Real.rpow_nonneg aux_sym_4786 _
  have hx : T = x ^ (1000 : ℕ) := by
    rw [h_step_5469, ← Real.rpow_natCast, ← Real.rpow_mul aux_sym_4786]
    norm_num
  have h_step_28230 : 4 ≤ x := by
    by_contra hlt'
    have hlt := not_le.mp hlt'
    have h1 : x ^ (1000 : ℕ) < 4 ^ (1000 : ℕ) := pow_lt_pow_left₀ hlt hx0 (by norm_num)
    have h2 : (4 : ℝ) ^ (1000 : ℕ) ≤ 10 ^ (5000 : ℕ) :=
      (pow_le_pow_left₀ (by norm_num) (by norm_num) 1000).trans (pow_le_pow_right₀ (by norm_num) (by norm_num))
    exact (h1.trans_le (h2.trans hT)).ne hx.symm
  have h3 : x ^ 2 ≤ x ^ (1000 : ℕ) := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h5 : 4 * x ≤ x ^ 2 := by nlinarith
  linarith

theorem exp_log_ne_zero_lem_4 (h_step_8873 : aux_sym_9833.expNnrealDef_4) : ∃ c₀ : ℕ, ∀ ce : ℕ, c₀ ≤ ce → ∃ c : ℕ,
    ∀ (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503), AuxNs1240 c₀ sc g → aux_sym_4585 c sc g sc.T → (g.β * sc.T) ^ c ≤ sc.G →
      aux_sym_7357.auxDef_12108 sc → sc.e = (sc.T ^ ce)⁻¹ →
    ∀ (a : ℕ → ℝ → ℝ≥0) (m : ℕ), m ≤ sc.n → AuxNs5949 m a → (∀ j μ, a j μ ≤ 1) → g.AuxNs4445 a →
    ∀ l L : ℕ, l + L ≤ g.K → Real.exp (L * g.η) ≤ 2 * (1 - 1 / sc.T) →
      (∀ j μ, a j μ ≠ 0 → ∃ i ∈ Finset.Ico l (l + L), μ ∈ g.aux_sym_2084 i) →
    ∀ (q q' : ℕ) [NeZero q] [NeZero q'], (∃ e' : ℕ, q' = 2 ^ e') → (q' : ℝ) * sc.T ^ 10 ≤ q →
      Real.log q + Real.log q' ≤ sc.T ^ (1 / 1000 : ℝ) → sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q' →
    ∀ (J : w.AuxNs3805 sc q' a) (J' : w.AuxNs3805 sc q' fun m μ => a m μ - 1 / 2),
      aux_sym_7087 (aux_sym_1960 (1 / 2) J.toAuxStruct96.toAuxStruct302) J'.toAuxStruct96.toAuxStruct302 (aux_sym_7357.aux_decl_302 sc 4) := by
  obtain ⟨cH, hH⟩ := aux_sym_10207.aux_sym_7357.log_nnreal_le_lem_20
  obtain ⟨cG, hG⟩ := aux_sym_10207.AuxNs204.prime_exp_ne_zero_lem h_step_8873
  refine ⟨cG, fun ce _ => ?_⟩
  obtain ⟨cF, hF⟩ := aux_sym_10207.aux_sym_5838.AuxNs5409.log_nnreal_le_lem_10 h_step_8873 ce
  obtain ⟨cc, hcF, h_step_4155, h_step_42554⟩ : ∃ cc : ℕ, cF ≤ cc ∧ cG + cH + 1 ≤ cc ∧ 10 ≤ cc :=
    ⟨max (max cF (cG + cH + 1)) 10, (le_max_left _ _).trans (le_max_left _ _),
      (le_max_right _ _).trans (le_max_left _ _), le_max_right _ _⟩
  have aux_sym_4071 : cG ≤ cc := by omega
  refine ⟨cc, ?_⟩
  intro w sc g hR hW h_step_32086 h_step_50137 he a m hm ha aux_sym_4153 hon l L h_step_40477 aux_sym_4200 h_step_3053 q q' _ _ h_step_9395 h_step_40849 aux_sym_5417 h_step_31950 J J'
  have h_step_49552 : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have aux_sym_4786 : 0 ≤ sc.T := by linarith
  have aux_sym_9572 : 1 ≤ sc.T := by linarith
  have h_step_10953 : 1 ≤ g.β := le_trans (one_le_pow₀ aux_sym_9572) hW.2.2.1
  have h_step_45884 : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le h_step_10953 aux_sym_9572
  have h_step_12965 : sc.T ≤ g.β * sc.T := le_mul_of_one_le_left aux_sym_4786 h_step_10953
  have h_step_10118 := aux_le_lem_7825 sc
  have h_step_29851 : 1 ≤ sc.Y ^ sc.n := one_le_pow₀ (by linarith)
  have h_step_23350 : 0 ≤ sc.Y ^ sc.n := by linarith
  have h_step_10908 : (2 : ℝ) ^ m ≤ sc.Y ^ sc.n :=
    (pow_le_pow_left₀ (by norm_num) (by linarith) m).trans (pow_le_pow_right₀ (by linarith) hm)
  have h_step_39069 : (1 : ℝ) ≤ q' := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q')
  have aux_sym_1386 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have h_step_12648 : 0 ≤ Real.log q' := Real.log_nonneg h_step_39069
  have hlq : 0 ≤ Real.log q := Real.log_nonneg aux_sym_1386
  have h_step_41736 := aux_le_lem_5179 h_step_50137.1
  have h_step_7959 : Real.log q ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have h_step_26291 : Real.log q' ≤ sc.T / 4 := by linarith
  have h_step_37798 : Real.log q ≤ sc.T := by linarith
  have h_step_49989 : Real.log q' ≤ sc.T := by linarith
  have h_step_42374 : (2 : ℝ) ^ m * sc.T ^ cc ≤ q' :=
    calc (2 : ℝ) ^ m * sc.T ^ cc ≤ sc.Y ^ sc.n * (g.β * sc.T) ^ cc :=
          mul_le_mul h_step_10908 (pow_le_pow_left₀ aux_sym_4786 h_step_12965 cc) (by positivity) h_step_23350
      _ ≤ q' := h_step_31950
  have h_step_53901 : sc.T ^ 10 ≤ (q' : ℝ) :=
    calc sc.T ^ 10 ≤ sc.T ^ cc := pow_le_pow_right₀ aux_sym_9572 h_step_42554
      _ ≤ (2 : ℝ) ^ m * sc.T ^ cc := le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
      _ ≤ q' := h_step_42374
  have h_step_22689 : (q' : ℝ) ≤ q := by
    have : (q' : ℝ) ≤ q' * sc.T ^ 10 := le_mul_of_one_le_right (by linarith) (one_le_pow₀ aux_sym_9572)
    linarith
  have h_step_34706 : ((q * q' : ℕ) : ℝ) = (q : ℝ) * q' := by push_cast; ring
  have h_step_9895 : (q' : ℝ) ≤ ((q * q' : ℕ) : ℝ) := by
    rw [h_step_34706]; exact le_mul_of_one_le_left (by linarith) aux_sym_1386
  have hQ₂ : (q : ℝ) * sc.T ^ 10 ≤ ((q * q' : ℕ) : ℝ) := by
    rw [h_step_34706]; exact mul_le_mul_of_nonneg_left h_step_53901 (by linarith)
  have h_step_44939 : Real.log ((q * q' : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    rw [h_step_34706, Real.log_mul (lt_of_lt_of_le one_pos aux_sym_1386).ne' (lt_of_lt_of_le one_pos h_step_39069).ne']
    linarith
  have h_step_30523 : Real.log ((q * q' : ℕ) : ℝ) ≤ sc.T := by linarith
  have h_step_51983 : ∀ (b : ℕ → ℝ → ℝ≥0) (Q : ℕ) [NeZero Q], AuxNs5949 sc.n b → g.AuxNs4445 b →
      (∀ j μ, b j μ ≤ 1) → (q' : ℝ) ≤ Q → Real.log Q ≤ sc.T → Nonempty (w.AuxNs3805 sc Q b) := by
    intro b Q _ hb hbt hb1 hQ h_step_28002
    exact hF w sc g (aux_lem_15531 hcF hW) ((pow_le_pow_right₀ h_step_45884 hcF).trans h_step_32086) he hR.1.2 b Q hb hbt hb1
      ((mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h_step_45884 hcF) h_step_23350).trans (h_step_31950.trans hQ)) h_step_28002
  have h_step_6410 : ∀ (b : ℕ → ℝ → ℝ≥0) (Q : ℕ) [NeZero Q], AuxNs5949 m b → (∀ j μ, b j μ ≤ 1) →
      g.AuxNs4445 b → (∀ j μ, b j μ ≠ 0 → ∃ i ∈ Finset.Ico l (l + L), μ ∈ g.aux_sym_2084 i) →
      (2 : ℝ) ^ m * sc.T ^ cG ≤ Q → Real.log Q ≤ sc.T / 4 →
      ∃ ζ : aux_sym_10207.ZmodDistLogStruct2 w sc Q b, aux_sym_10207.aux_sym_7357.ZmodNnrealStruct ζ := by
    intro b Q _ hb hb1 hbt hbw hQ h_step_28002
    exact hG w sc g hR ((pow_le_pow_right₀ h_step_45884 aux_sym_4071).trans h_step_32086) 2 Nat.prime_two
      (by exact_mod_cast (show (2 : ℝ) ≤ sc.T by linarith)) l L h_step_40477 (by exact_mod_cast aux_sym_4200) b m hm hb hb1
      hbt hbw Q (by exact_mod_cast hQ) h_step_28002
  have h_step_9917 : AuxNs5949 sc.n a := ⟨ha.1, ha.2.1, ha.2.2.1, fun j hj => ha.2.2.2 j (hm.trans hj)⟩
  obtain ⟨h_step_25755, h_step_52401, h_step_36860, h_step_11164, h_step_45283⟩ := aux_ne_zero_lem_597 (n := sc.n)
    (f := fun x : ℝ≥0 => min x (1 / 2)) (by fun_prop) (fun x y h => min_le_min_right _ h)
    (min_eq_left zero_le) (fun x => min_le_left _ _) hm ha aux_sym_4153 hon
  obtain ⟨-, h_step_30898, h_step_43231, h_step_15827, -⟩ := aux_ne_zero_lem_597 (n := sc.n)
    (f := fun x : ℝ≥0 => x - 1 / 2) (by fun_prop) (fun x y h => tsub_le_tsub_right h _)
    (zero_tsub _) (fun x => tsub_le_self) hm ha aux_sym_4153 hon
  have h_step_21790 : ∀ x : ℝ≥0, (1 / 2 : ℝ≥0) * (x + min x (1 / 2)) ≤ x := by
    intro x
    calc (1 / 2 : ℝ≥0) * (x + min x (1 / 2)) ≤ (1 / 2 : ℝ≥0) * (x + x) :=
          mul_le_mul_of_nonneg_left (add_le_add le_rfl (min_le_left _ _)) zero_le
      _ = x := by rw [← two_mul, ← mul_assoc]; norm_num
  obtain ⟨h_step_20355, h_step_37231, h_step_28335, h_step_22296, h_step_50160⟩ := aux_ne_zero_lem_597 (n := sc.n)
    (f := fun x : ℝ≥0 => (1 / 2 : ℝ≥0) * (x + min x (1 / 2))) (by fun_prop)
    (fun x y h => mul_le_mul_of_nonneg_left (add_le_add h (min_le_min_right _ h)) zero_le)
    (by show (1 / 2 : ℝ≥0) * (0 + min 0 (1 / 2)) = 0; rw [min_eq_left zero_le]; simp) h_step_21790
    hm ha aux_sym_4153 hon
  have h_step_21434 : ((1 / 2 : ℝ≥0) • (a + fun j μ => min (a j μ) (1 / 2 : ℝ≥0))) =
      fun j μ => (1 / 2 : ℝ≥0) * (a j μ + min (a j μ) (1 / 2)) := rfl
  have hX1 : (1 : ℝ) ≤ 2 ^ m * sc.T ^ cG :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ aux_sym_9572)
  have h_step_30471 : 2 * ((2 : ℝ) ^ m * sc.T ^ cG) * sc.T ^ cH ≤ q' := by
    have h1 : sc.T ^ (cG + cH + 1) ≤ sc.T ^ cc := pow_le_pow_right₀ aux_sym_9572 h_step_4155
    have h2 : sc.T ^ (cG + cH + 1) = sc.T ^ cG * sc.T ^ cH * sc.T := by rw [pow_succ, pow_add]
    have h3 : 0 ≤ sc.T ^ cG * sc.T ^ cH := by positivity
    have h5 : sc.T ^ cG * sc.T ^ cH * 2 ≤ sc.T ^ cG * sc.T ^ cH * sc.T :=
      mul_le_mul_of_nonneg_left (by linarith) h3
    have aux_sym_10106 : 2 * (sc.T ^ cG * sc.T ^ cH) ≤ sc.T ^ cc := by linarith
    calc 2 * ((2 : ℝ) ^ m * sc.T ^ cG) * sc.T ^ cH = 2 ^ m * (2 * (sc.T ^ cG * sc.T ^ cH)) := by ring
      _ ≤ 2 ^ m * sc.T ^ cc := mul_le_mul_of_nonneg_left aux_sym_10106 (by positivity)
      _ ≤ q' := h_step_42374
  obtain ⟨d, aux_sym_6653, h_step_49406, h_step_37235, h_step_8017⟩ := aux_le_lem_9395 h_step_9395 hX1 (one_le_pow₀ aux_sym_9572) h_step_30471
  have : NeZero d := ⟨aux_sym_6653.ne'⟩
  have : NeZero (q * q') := ⟨Nat.mul_ne_zero (NeZero.ne q) (NeZero.ne q')⟩
  have h_step_20261 : (d : ℝ) ≤ q' := le_trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ aux_sym_9572)) h_step_8017
  have h_step_53074 : (2 : ℝ) ^ m * sc.T ^ cG ≤ q' := h_step_37235.trans h_step_20261
  have h_step_40286 : Real.log d ≤ sc.T / 4 :=
    (Real.log_le_log (by exact_mod_cast aux_sym_6653) h_step_20261).trans h_step_26291
  have h_step_29395 : ∀ j μ, min (a j μ) (1 / 2 : ℝ≥0) ≠ 0 → ∃ i ∈ Finset.Ico l (l + L), μ ∈ g.aux_sym_2084 i :=
    fun j μ h => h_step_3053 j μ (h_step_45283 j μ h)
  have h_step_8028 : Nonempty (w.AuxNs3805 sc q ((1 / 2 : ℝ≥0) • (a + fun j μ => min (a j μ) (1 / 2 : ℝ≥0)))) := by
    rw [h_step_21434]
    exact h_step_51983 _ q h_step_37231 h_step_22296 h_step_28335 h_step_22689 h_step_37798
  have h_step_6615 : ∃ ζ : aux_sym_10207.ZmodDistLogStruct2 w sc q' ((1 / 2 : ℝ≥0) • (a + fun j μ => min (a j μ) (1 / 2 : ℝ≥0))),
      aux_sym_10207.aux_sym_7357.ZmodNnrealStruct ζ := by
    rw [h_step_21434]
    exact h_step_6410 _ q' h_step_20355 h_step_28335 h_step_22296 (fun j μ h => h_step_3053 j μ (h_step_50160 j μ h)) h_step_53074 h_step_26291
  exact hH (w := w) (sc := sc) (q := q') (q' := d) (Q := q) (a := a) (θ := 1 / 2) h_step_50137 (by norm_num) h_step_49406 h_step_8017
    h_step_40849 h_step_7959 (h_step_51983 a q h_step_9917 hon aux_sym_4153 h_step_22689 h_step_37798) (h_step_51983 _ q h_step_52401 h_step_11164 h_step_36860 h_step_22689 h_step_37798)
    (h_step_51983 _ q h_step_30898 h_step_15827 h_step_43231 h_step_22689 h_step_37798) (h_step_6410 _ d h_step_25755 h_step_36860 h_step_11164 h_step_29395 h_step_37235 h_step_40286)
    (Q₂ := q * q') hQ₂ h_step_44939 (h_step_51983 a (q * q') h_step_9917 hon aux_sym_4153 h_step_9895 h_step_30523)
    (h_step_51983 _ (q * q') h_step_52401 h_step_11164 h_step_36860 h_step_9895 h_step_30523) h_step_8028 h_step_6615
    (h_step_51983 _ q' h_step_52401 h_step_11164 h_step_36860 le_rfl h_step_49989) J J'

end aux_sym_10207.aux_sym_142.AuxNs1394.AuxNs2957
