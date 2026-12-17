import Proofs.NumberField.NumberFieldMvpolyPoly28

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace AuxNs604.M
open Polynomial NumberField Height Module

theorem aux_ne_zero_lem_1108 {E : Type} [Field E] (x : E) : (![x, 1] : Fin 2 → E) ≠ 0 := fun h => by
  simpa using congrFun h 1

theorem ne_zero_of_number_field_lem_7 {K : Type} [Field K] [NumberField K] {de : ℕ} (f : AuxNs2124 K de)
    (aux_sym_8036 : ∀ v : Fin 2 → K, v ≠ 0 → f.aux_sym_47 v ≠ 0)
    (hmul : ∀ v : Fin 2 → K, v ≠ 0 → AuxStruct23.aux_sym_6589 f (f.aux_sym_47 v) = de * AuxStruct23.aux_sym_6589 f v) :
    ∀ (i : ℕ) (v : Fin 2 → K), v ≠ 0 →
      f.aux_sym_47^[i] v ≠ 0 ∧ AuxStruct23.aux_sym_6589 f (f.aux_sym_47^[i] v) = (de : ℝ) ^ i * AuxStruct23.aux_sym_6589 f v := by
  intro i
  induction i with
  | zero => intro v aux_sym_6589; simp [aux_sym_6589]
  | succ i ih =>
    intro v aux_sym_6589
    obtain ⟨h1, h2⟩ := ih v aux_sym_6589
    rw [Function.iterate_succ_apply']
    exact ⟨aux_sym_8036 _ h1, by rw [hmul _ h1, h2, pow_succ]; ring⟩

theorem le_of_number_field_lem_26 (aux_sym_8362 : AuxStruct23.AuxNs693) (aux_sym_4723 : AuxStruct23.AuxNs2628) {K : Type} [Field K] [NumberField K] {de : ℕ}
    (hde : 2 ≤ de) (f : AuxNs2124 K de) (aux_sym_6164 V : ℝ)
    (aux_sym_8036 : ∀ v : Fin 2 → K, v ≠ 0 → f.aux_sym_47 v ≠ 0)
    (h3 : ∀ v : Fin 2 → K, v ≠ 0 → 0 ≤ AuxStruct23.aux_sym_6589 f v ∧ |AuxStruct23.aux_sym_6589 f v - logHeight v| ≤ aux_sym_6164 * AuxStruct23.aux_decl_53 f ∧
      AuxStruct23.aux_sym_6589 f (f.aux_sym_47 v) = de * AuxStruct23.aux_sym_6589 f v)
    (hV : 4 * aux_sym_6164 * AuxStruct23.aux_decl_53 f ≤ V) (i : ℕ) (hi : 1 ≤ i) :
    AuxNs5479 V (de ^ i) {x : K | ((de ^ i : ℕ) : ℝ) * AuxStruct23.aux_sym_6589 f ![x, 1] ≤ V} := by
  obtain ⟨g, hg⟩ := aux_sym_8362 K de i f
  refine aux_sym_4723 K (de ^ i) g V _ (Nat.one_le_pow _ _ (by omega)) fun x hx => ?_
  obtain ⟨hn, aux_sym_6565⟩ := ne_zero_of_number_field_lem_7 f aux_sym_8036 (fun v aux_sym_6589 => (h3 v aux_sym_6589).2.2) i _ (aux_ne_zero_lem_1108 x)
  obtain ⟨h0, hab, -⟩ := h3 _ (aux_ne_zero_lem_1108 x)
  obtain ⟨-, hab', -⟩ := h3 _ hn
  rw [hg, logHeight₁_eq_logHeight]
  have hx' : ((de ^ i : ℕ) : ℝ) * AuxStruct23.aux_sym_6589 f ![x, 1] ≤ V := hx
  have h2 : (2 : ℝ) ≤ ((de ^ i : ℕ) : ℝ) := by
    have : 2 ≤ de ^ i := le_trans hde (Nat.le_self_pow (by omega) de)
    exact_mod_cast this
  push_cast at hx' h2
  rw [abs_le] at hab hab'
  rw [aux_sym_6565] at hab'
  nlinarith [mul_le_mul_of_nonneg_right h2 h0]

theorem ne_zero_of_poly_coeff_lem_2 {E : Type} [Field E] (A B : E[X]) (N : ℕ) (hN : 1 ≤ N) (hcop : IsCoprime A B)
    (htop : A.coeff N ≠ 0 ∨ B.coeff N ≠ 0) : B ≠ 0 ∧ ∀ c : E, A - C c * B ≠ 0 := by
  have hconst : ∀ p : E[X], IsUnit p → p.coeff N = 0 := fun p hp => by
    rw [eq_C_of_natDegree_eq_zero (natDegree_eq_zero_of_isUnit hp), coeff_C, if_neg (by omega)]
  refine ⟨fun h => ?_, fun c h => ?_⟩
  · subst h
    have hu : IsUnit A := isCoprime_zero_right.mp hcop
    rcases htop with h | h
    · exact h (hconst A hu)
    · exact h (by simp)
  · have hAB : A = C c * B := sub_eq_zero.mp h
    have hu : IsUnit B := by
      rw [hAB] at hcop
      obtain ⟨u, v, huv⟩ := hcop
      exact isUnit_iff_exists_inv.mpr ⟨u * C c + v, by rw [← huv]; ring⟩
    rcases htop with h' | h'
    · exact h' (by rw [hAB, coeff_C_mul, hconst B hu, mul_zero])
    · exact h' (hconst B hu)

theorem aux_lem_14455 (m0 : AuxStruct23.aux_sym_67) (aux_sym_9946 : AuxStruct23.aux_sym_7414) (aux_sym_8362 : AuxStruct23.AuxNs693) (aux_sym_4723 : AuxStruct23.AuxNs2628) (aux_sym_7018 : AuxStruct23.numberFieldRingHomDef_10) (aux_sym_7996 : AuxStruct23.numberFieldFinrankRingHomDef_44) :
    AuxStruct23.aux_sym_6446 := by
  intro de hde
  obtain ⟨aux_sym_6164, aux_sym_2909, h3⟩ := aux_sym_9946 de hde
  refine ⟨4 * aux_sym_6164, by linarith, ?_⟩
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

end AuxNs604.M
