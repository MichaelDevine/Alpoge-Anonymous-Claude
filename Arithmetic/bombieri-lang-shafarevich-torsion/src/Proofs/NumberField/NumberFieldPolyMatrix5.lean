import Proofs.General.AuxLemmas80

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace AuxNs4446
open AuxNs604 AuxNs604.AuxStruct23 AuxNs604.M Polynomial NumberField Module Height Filter Topology
open scoped Classical

def aux_sym_7170 (de : ℕ) : ℕ := (4 * de + 1) * (4 * de + 2)

theorem aux_le_lem_9278 (de : ℕ) : (1 : ℝ) ≤ aux_sym_7170 de := by
  exact_mod_cast Nat.mul_pos (by omega : 0 < 4 * de + 1) (by omega : 0 < 4 * de + 2)

theorem aux_lem_13978 {de : ℕ} (hde : 1 ≤ de) (K : Type) [Field K] [NumberField K] (f : AuxNs2124 K de) (v : Fin 2 → K)
    (aux_sym_6589 : v ≠ 0) : |logHeight (f.aux_sym_47 v) - de * logHeight v| ≤ aux_sym_7170 de * aux_decl_53 f := by
  have h4 := C.aux_lem_2668
  have h0 := aux_lem_26207
  obtain ⟨n, rfl⟩ : ∃ n, de = n + 1 := ⟨de - 1, by omega⟩
  rw [show (aux_sym_7170 (n + 1) : ℝ) = (4 * (n : ℝ) + 5) ^ 2 + 4 * n + 5 by rw [aux_sym_7170]; push_cast; ring]
  have hL := aux_decl_171 h4 h0 n f v aux_sym_6589
  have hU := aux_decl_293 h0 n f v aux_sym_6589
  have h_step_35628 : 0 ≤ mvpolyDef_161 (n + 1) ![f.F, f.G] := logHeight_nonneg _
  have aux_sym_6653 : (0 : ℝ) ≤ finrank ℚ K := by positivity
  have aux_sym_2965 : AuxStruct23.aux_decl_53 f = finrank ℚ K + mvpolyDef_161 (n + 1) ![f.F, f.G] := rfl
  have aux_sym_2961 : Real.log (((n : ℝ) + 1) * 2) ≤ ((n : ℝ) + 1) * 2 - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have aux_sym_7560 : Real.log ((n : ℝ) + 2) ≤ (n : ℝ) + 2 - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have aux_sym_1930 : (0 : ℝ) ≤ n := by positivity
  rw [aux_sym_2965, abs_le]
  push_cast
  constructor
  · nlinarith [mul_nonneg aux_sym_6653 aux_sym_1930, mul_nonneg h_step_35628 aux_sym_1930, mul_nonneg aux_sym_6653 (mul_nonneg aux_sym_1930 aux_sym_1930),
      mul_nonneg h_step_35628 (mul_nonneg aux_sym_1930 aux_sym_1930), mul_le_mul_of_nonneg_left aux_sym_2961 aux_sym_6653]
  · nlinarith [mul_nonneg aux_sym_6653 aux_sym_1930, mul_nonneg h_step_35628 aux_sym_1930, mul_nonneg aux_sym_6653 (mul_nonneg aux_sym_1930 aux_sym_1930),
      mul_nonneg h_step_35628 (mul_nonneg aux_sym_1930 aux_sym_1930), mul_le_mul_of_nonneg_left aux_sym_7560 aux_sym_6653]

def AuxNs263 (de : ℕ) (C : ℝ) : Prop := ∀ (K : Type) [Field K] [NumberField K] (f : AuxNs2124 K de)
  (v : Fin 2 → K), v ≠ 0 → Tendsto (fun n : ℕ => logHeight (f.aux_sym_47^[n] v) / (de : ℝ) ^ n) atTop (𝓝 (aux_sym_6589 f v)) ∧
    0 ≤ aux_sym_6589 f v ∧ |aux_sym_6589 f v - logHeight v| ≤ C * aux_decl_53 f ∧ aux_sym_6589 f (f.aux_sym_47 v) = de * aux_sym_6589 f v ∧
    (∀ c : K, c ≠ 0 → aux_sym_6589 f (c • v) = aux_sym_6589 f v) ∧ aux_sym_6589 f (aux_sym_8458 (auxDef_3596 v)) = aux_sym_6589 f v

theorem aux_sym_8186 {de : ℕ} (hde : 2 ≤ de) : AuxNs263 de (aux_sym_7170 de) := by
  have m0 := aux_lem_26207
  have aux_sym_1112 := aux_lem_13978 (de := de) (by omega)
  rw [← max_eq_left (aux_le_lem_9278 de)]
  generalize (aux_sym_7170 de : ℝ) = C at aux_sym_1112
  have D2 : (2 : ℝ) ≤ de := by exact_mod_cast hde
  have aux_sym_1531 : (0 : ℝ) < de := by linarith
  intro K _ _ f
  obtain ⟨-, -, -, -, -, -, -, ne, aux_sym_10448⟩ := m0 K de f
  have it : ∀ v, v ≠ 0 → ∀ n, f.aux_sym_47^[n] v ≠ 0 := fun v aux_sym_6589 n => by
    induction n with
    | zero => exact aux_sym_6589
    | succ n ih => rw [Function.iterate_succ_apply']; exact ne _ ih
  have s0 : 0 ≤ aux_decl_53 f := add_nonneg (Nat.cast_nonneg _) (logHeight_nonneg _)
  have aux_sym_9577 : 0 ≤ max C 1 * aux_decl_53 f := by positivity
  have step : ∀ v, v ≠ 0 → ∀ n : ℕ, dist (logHeight (f.aux_sym_47^[n] v) / (de : ℝ) ^ n)
      (logHeight (f.aux_sym_47^[n + 1] v) / (de : ℝ) ^ (n + 1)) ≤ max C 1 * aux_decl_53 f / 2 / 2 ^ n := fun v aux_sym_6589 n => by
    have h := (aux_sym_1112 K f _ (it v aux_sym_6589 n)).trans (mul_le_mul_of_nonneg_right (le_max_left C 1) s0)
    rw [dist_comm, Real.dist_eq, Function.iterate_succ_apply', show logHeight (f.aux_sym_47 (f.aux_sym_47^[n] v)) / (de : ℝ) ^ (n + 1) -
      logHeight (f.aux_sym_47^[n] v) / (de : ℝ) ^ n = (logHeight (f.aux_sym_47 (f.aux_sym_47^[n] v)) - de * logHeight (f.aux_sym_47^[n] v)) /
        (de : ℝ) ^ (n + 1) by field_simp; ring, abs_div, abs_of_pos (pow_pos aux_sym_1531 _), div_div, ← pow_succ']
    exact div_le_div₀ aux_sym_9577 h (by positivity) (pow_le_pow_left₀ zero_le_two D2 _)
  have lim : ∀ v, v ≠ 0 → Tendsto (fun n : ℕ => logHeight (f.aux_sym_47^[n] v) / (de : ℝ) ^ n) atTop (𝓝 (aux_sym_6589 f v)) :=
    fun v aux_sym_6589 => (cauchySeq_of_le_geometric_two (step v aux_sym_6589)).tendsto_limUnder
  have scale : ∀ v (c : K), c ≠ 0 → aux_sym_6589 f (c • v) = aux_sym_6589 f v := fun v c hc => by
    have : ∀ n, ∃ c' : K, c' ≠ 0 ∧ f.aux_sym_47^[n] (c • v) = c' • f.aux_sym_47^[n] v := fun n => by
      induction n with
      | zero => exact ⟨c, hc, rfl⟩
      | succ n ih =>
        obtain ⟨c', h', e⟩ := ih
        exact ⟨c' ^ de, pow_ne_zero _ h', by rw [Function.iterate_succ_apply', Function.iterate_succ_apply', e, aux_sym_10448]⟩
    unfold aux_sym_6589
    congr 1
    funext n
    obtain ⟨c', h', e⟩ := this n
    rw [e, logHeight_smul_eq_logHeight _ h']
  intro v h0
  refine ⟨lim v h0, ge_of_tendsto' (lim v h0) fun n => div_nonneg (logHeight_nonneg _) (by positivity), ?_, ?_,
    scale v, ?_⟩
  · have := dist_le_of_le_geometric_two_of_tendsto₀ (step v h0) (lim v h0)
    rwa [dist_comm, Real.dist_eq, Function.iterate_zero_apply, pow_zero, div_one] at this
  · refine tendsto_nhds_unique (lim _ (ne v h0)) ?_
    refine ((((tendsto_add_atTop_iff_nat 1).2 (lim v h0))).const_mul (de : ℝ)).congr fun n => ?_
    rw [Function.iterate_succ_apply, pow_succ]
    field_simp
  · obtain ⟨c, hc, e⟩ := aux_sym_3628.aux_lem_11091 h0
    rw [e, scale v c hc]

theorem aux_sym_8401 {de : ℕ} (hde : 2 ≤ de) : AuxNs2680 de (4 * aux_sym_7170 de) := by
  have t := aux_lem_30598
  have m0 := t.m0
  have aux_sym_8362 := t.aux_sym_8362
  have aux_sym_4723 := t.aux_sym_4723 m0
  have aux_sym_7018 := t.aux_sym_7018
  have aux_sym_7996 := t.aux_sym_7996 m0 t.m1 (t.aux_sym_9946 m0 (t.aux_sym_1112 aux_lem_5093.aux_sym_10046 m0))
  have h3 := aux_sym_8186 hde
  have aux_sym_2909 := aux_le_lem_9278 de
  generalize (aux_sym_7170 de : ℝ) = aux_sym_6164 at h3 aux_sym_2909
  have fac : ∀ (K : Type) [Field K] [NumberField K] (f : AuxNs2124 K de) (v : Fin 2 → K), v ≠ 0 →
      0 ≤ AuxStruct23.aux_sym_6589 f v ∧ |AuxStruct23.aux_sym_6589 f v - logHeight v| ≤ aux_sym_6164 * AuxStruct23.aux_decl_53 f ∧ AuxStruct23.aux_sym_6589 f (f.aux_sym_47 v) = de * AuxStruct23.aux_sym_6589 f v :=
    fun K _ _ f v aux_sym_6589 => ⟨(h3 K f v aux_sym_6589).2.1, (h3 K f v aux_sym_6589).2.2.1, (h3 K f v aux_sym_6589).2.2.2.1⟩
  have aux_sym_8036 : ∀ (K : Type) [Field K] (f : AuxNs2124 K de) (v : Fin 2 → K), v ≠ 0 → f.aux_sym_47 v ≠ 0 :=
    fun K _ f => (m0 K de f).2.2.2.2.2.2.2.1
  have h_step_24707 : ∀ (K : Type) [Field K] [NumberField K] (f : AuxNs2124 K de), 0 ≤ AuxStruct23.aux_decl_53 f := by
    intro K _ _ f
    unfold AuxStruct23.aux_decl_53 mvpolyDef_161
    have := logHeight_nonneg (coeffDef_3 de ![f.F, f.G])
    positivity
  intro K _ _ f U hU
  have h_step_2288 : (0 : ℝ) < finrank ℚ K := by exact_mod_cast Module.finrank_pos
  refine ⟨fun i hi => le_of_number_field_lem_26 aux_sym_8362 aux_sym_4723 hde f aux_sym_6164 _ (aux_sym_8036 K f) (fac K f) (by linarith) i hi, ?_⟩
  intro P i₀ i₁ J X hs₀ hs₁ hE hX L _ _ s
  obtain ⟨g, hlift⟩ := aux_sym_7018 K L s de f
  obtain ⟨aux_sym_2965, -, hvs⟩ := aux_sym_7996 de hde K L s f g hlift
  obtain ⟨g', hg'⟩ := aux_sym_8362 L de J g
  obtain ⟨h_step_28935, h_step_17269, hcop, htop, -, -, h_step_39476, -, -⟩ := m0 L (de ^ J) g'
  have h_step_40507 : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have hUg : 4 * aux_sym_6164 * AuxStruct23.aux_decl_53 g ≤ U * finrank ℚ L := by
    have h : (finrank ℚ K : ℝ) * (4 * aux_sym_6164 * AuxStruct23.aux_decl_53 g) ≤ finrank ℚ K * (U * finrank ℚ L) := by
      calc (finrank ℚ K : ℝ) * (4 * aux_sym_6164 * AuxStruct23.aux_decl_53 g) = 4 * aux_sym_6164 * (finrank ℚ K * AuxStruct23.aux_decl_53 g) := by ring
        _ = 4 * aux_sym_6164 * (finrank ℚ L * AuxStruct23.aux_decl_53 f) := by rw [aux_sym_2965]
        _ = finrank ℚ L * (4 * aux_sym_6164 * AuxStruct23.aux_decl_53 f) := by ring
        _ ≤ finrank ℚ L * (U * finrank ℚ K) := mul_le_mul_of_nonneg_left hU h_step_40507.le
        _ = _ := by ring
    exact le_of_mul_le_mul_left h h_step_2288
  have aux_sym_4735 : 1 ≤ de ^ J := Nat.one_le_pow _ _ (by omega)
  obtain ⟨hB₁, hB₀⟩ := ne_zero_of_poly_coeff_lem_2 (AuxStruct23.aux_sym_3151 g'.F) (AuxStruct23.aux_sym_3151 g'.G) (de ^ J) aux_sym_4735 hcop htop
  have h_step_56000 := fac L g
  have h_step_25556 := ne_zero_of_number_field_lem_7 g (aux_sym_8036 L g) (fun v aux_sym_6589 => (h_step_56000 v aux_sym_6589).2.2)
  have hi₀ : 1 ≤ i₀ := by
    rcases Nat.eq_zero_or_pos i₀ with h | h
    · exfalso
      have h1 := P.hm
      have h2 := P.aux_sym_1236
      rw [hs₀, h, pow_zero, one_pow] at h1
      omega
    · exact h
  have hi₁ : 1 ≤ i₁ := by
    rcases Nat.eq_zero_or_pos i₁ with h | h
    · exfalso
      have h1 := P.hs₁
      have h2 := P.aux_sym_1236
      rw [hs₁, h, pow_zero] at h1
      omega
    · exact h
  have h_step_21544 := h_step_24707 L g
  refine ⟨⟨fun x => AuxStruct23.aux_sym_6589 g ![x, 1], fun x => (h_step_56000 _ (aux_ne_zero_lem_1108 x)).1, fun x => ?_,
    AuxStruct23.aux_sym_3151 g'.F, AuxStruct23.aux_sym_3151 g'.G, by rw [hE]; exact h_step_28935, by rw [hE]; exact h_step_17269, hB₁, hB₀,
    fun x hx => ?_, ?_, ?_⟩, ?_⟩
  ·
    show |AuxStruct23.aux_sym_6589 g ![x, 1] - logHeight₁ x| ≤ U * finrank ℚ L
    rw [logHeight₁_eq_logHeight]
    have h := (h_step_56000 _ (aux_ne_zero_lem_1108 x)).2.1
    nlinarith
  ·
    have hw : (![(AuxStruct23.aux_sym_3151 g'.F).eval x, (AuxStruct23.aux_sym_3151 g'.G).eval x] : Fin 2 → L) ≠ 0 := fun h =>
      hx (by simpa using congrFun h 1)
    have e1 : (![(AuxStruct23.aux_sym_3151 g'.F).eval x / (AuxStruct23.aux_sym_3151 g'.G).eval x, 1] : Fin 2 → L) =
        ((AuxStruct23.aux_sym_3151 g'.G).eval x)⁻¹ • ![(AuxStruct23.aux_sym_3151 g'.F).eval x, (AuxStruct23.aux_sym_3151 g'.G).eval x] := by
      funext i
      fin_cases i
      · simp [div_eq_inv_mul]
      · simp [hx]
    show AuxStruct23.aux_sym_6589 g ![(AuxStruct23.aux_sym_3151 g'.F).eval x / (AuxStruct23.aux_sym_3151 g'.G).eval x, 1] = (P.E : ℝ) * AuxStruct23.aux_sym_6589 g ![x, 1]
    rw [e1, (h3 L g _ hw).2.2.2.2.1 _ (inv_ne_zero hx), ← h_step_39476, hg', (h_step_25556 J _ (aux_ne_zero_lem_1108 x)).2, hE]
    push_cast
    ring
  ·
    show AuxNs5479 (U * finrank ℚ L) P.s₀ {x | (P.s₀ : ℝ) * AuxStruct23.aux_sym_6589 g ![x, 1] ≤ U * finrank ℚ L}
    rw [hs₀]
    exact le_of_number_field_lem_26 aux_sym_8362 aux_sym_4723 hde g aux_sym_6164 _ (aux_sym_8036 L g) h_step_56000 hUg i₀ hi₀
  ·
    show AuxNs5479 (U * finrank ℚ L) P.s₁ {x | (P.s₁ : ℝ) * AuxStruct23.aux_sym_6589 g ![x, 1] ≤ U * finrank ℚ L}
    rw [hs₁]
    exact le_of_number_field_lem_26 aux_sym_8362 aux_sym_4723 hde g aux_sym_6164 _ (aux_sym_8036 L g) h_step_56000 hUg i₁ hi₁
  ·
    intro x hx
    obtain ⟨hx1, hxh⟩ := hX x hx
    obtain ⟨h_step_51869, aux_sym_6565⟩ := hvs ![x, 1] (aux_ne_zero_lem_1108 x)
    have aux_sym_4847 : (fun i => s ((![x, 1] : Fin 2 → K) i)) = ![s x, 1] := by
      funext i
      fin_cases i <;> simp
    rw [aux_sym_4847] at h_step_51869 aux_sym_6565
    obtain ⟨c, hc, h_step_8070⟩ := aux_sym_6565 J
    have hB : (![(AuxStruct23.aux_sym_3151 g'.F).eval (s x), (AuxStruct23.aux_sym_3151 g'.G).eval (s x)] : Fin 2 → L) =
        c • fun i => s (f.aux_sym_47^[J] ![x, 1] i) := by
      rw [← h_step_39476, hg', h_step_8070]
    have hb1 := congrFun hB 1
    have aux_sym_989 := congrFun hB 0
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul] at aux_sym_989 hb1
    refine ⟨?_, ?_, ?_⟩
    · show (AuxStruct23.aux_sym_3151 g'.G).eval (s x) ≠ 0
      rw [hb1]
      exact mul_ne_zero hc ((_root_.map_ne_zero s).mpr hx1)
    · show s (f.aux_sym_47^[J] ![x, 1] 0 / f.aux_sym_47^[J] ![x, 1] 1) =
        (AuxStruct23.aux_sym_3151 g'.F).eval (s x) / (AuxStruct23.aux_sym_3151 g'.G).eval (s x)
      rw [aux_sym_989, hb1, map_div₀, mul_div_mul_left _ _ hc]
    · show (P.E : ℝ) * P.s₀ * AuxStruct23.aux_sym_6589 g ![s x, 1] ≤ U * finrank ℚ L
      have h : (finrank ℚ K : ℝ) * ((P.E : ℝ) * P.s₀ * AuxStruct23.aux_sym_6589 g ![s x, 1]) ≤
          finrank ℚ K * (U * finrank ℚ L) := by
        calc _ = (P.E : ℝ) * P.s₀ * (finrank ℚ K * AuxStruct23.aux_sym_6589 g ![s x, 1]) := by ring
          _ = (P.E : ℝ) * P.s₀ * (finrank ℚ L * AuxStruct23.aux_sym_6589 f ![x, 1]) := by rw [h_step_51869]
          _ = finrank ℚ L * ((P.E : ℝ) * P.s₀ * AuxStruct23.aux_sym_6589 f ![x, 1]) := by ring
          _ ≤ finrank ℚ L * (U * finrank ℚ K) := mul_le_mul_of_nonneg_left hxh         h_step_40507.le
          _ = _ := by ring
      exact le_of_mul_le_mul_left h h_step_2288

end AuxNs4446
