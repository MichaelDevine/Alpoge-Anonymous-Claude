module

public import Proofs.Measure.MeasureGaloisNumberField61
public import Proofs.Galois.GaloisNumberFieldAlgHomLe21
public import Proofs.Galois.GaloisNumberFieldAlgHomLe33
public import Proofs.Measure.MeasureGaloisNumberFieldLe193
public import Proofs.Measure.MeasureGaloisNumberField95
public import Proofs.Measure.MeasurableMeasureGalois3
public import Proofs.Measure.MeasureFilterDistEqZero4
public import Proofs.Metric.DistNnreal4

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace aux_sym_10207.AuxNs4097

open aux_sym_9833 aux_sym_9833.Field aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem dist_le_lem_180 {h : AuxStruct6 L} {c : FinsetStruct h.toExt} {p : aux_sym_360 L} (S : AuxNs2966 h c p) (y y' : h.W.M.F) {n : S.X}
    (hn : S.aux_sym_10069 n = 0) : |S.b y n - S.b y' n| ≤ dist y y' * dist n AuxNs423.o := by
  have h_step_42243 : aux_sym_4249.aux_sym_127 (h.W.M.Sub Unit) = 1 := by rw [aux_sym_3844.aux_sym_10508]; exact h.W.mass
  have key := (S.aux_sym_195.dist_nnreal_eq_zero_lem y y').2.2.2.2 n AuxNs423.o hn S.aux_sym_195.aux_eq_zero_lem_1065
  rw [S.aux_sym_195.aux_eq_zero_lem_492, S.aux_sym_195.aux_eq_zero_lem_492, sub_zero, sub_zero] at key
  exact key.trans (mul_le_mul_of_nonneg_right (aux_sym_4249.aux_sym_6440.dist_le_lem_184 h_step_42243 y y') dist_nonneg)

theorem dist_le_lem_151 {h : AuxStruct6 L} {c : FinsetStruct h.toExt} {p : aux_sym_360 L} (S : AuxNs2966 h c p) (y : h.W.M.F) :
    dist (S.aux_sym_344 y) AuxNs423.o ≤ aux_sym_2804 y := by
  have h_step_42243 : aux_sym_4249.aux_sym_127 (h.W.M.Sub Unit) = 1 := by rw [aux_sym_3844.aux_sym_10508]; exact h.W.mass
  exact le_trans (le_of_eq (S.aux_sym_195.dist_eq_lem_21 y)) (aux_sym_4249.aux_sym_6440.aux_le_lem_2853 h_step_42243 y)

theorem aux_le_lem_4999 {x a : ℝ} (hx : 1 ≤ x) (ha : 0 ≤ a) : x ^ (120 : ℕ) ≤ x ^ (4 * (a + 30)) := by
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le hx (by push_cast; linarith)

theorem log_le_lem_309 {x : ℝ} (hx : 16 ≤ x) :
    ⌈x⌉₊ ≤ ⌈x * Real.log x ^ 2⌉₊ ∧ ((⌈x * Real.log x ^ 2⌉₊ : ℕ) : ℝ) ≤ 2 * x ^ 3 := by
  have hx0 : 0 < x := by linarith
  have aux_sym_2961 : 1 ≤ Real.log x := by
    have h := Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9] : Real.exp 1 ≤ x)
    rwa [Real.log_exp] at h
  have h_step_13788 : Real.log x ≤ x := by linarith [Real.log_le_sub_one_of_pos hx0]
  have hsq : 1 ≤ Real.log x ^ 2 := by nlinarith
  have h_step_12763 : Real.log x ^ 2 ≤ x ^ 2 := by nlinarith
  refine ⟨Nat.ceil_mono (by nlinarith), ?_⟩
  have hc := Nat.ceil_lt_add_one (by positivity : 0 ≤ x * Real.log x ^ 2)
  have hx3 : x * Real.log x ^ 2 ≤ x ^ 3 := by nlinarith
  have h1 : 1 ≤ x ^ 3 := one_le_pow₀ (by linarith)
  linarith

theorem le_of_sqrt_lem_3 {x I d r s : ℝ} (hx : 16 ≤ x) (hI : 0 ≤ I) (hr0 : 0 ≤ r) (hs : 0 ≤ s)
    (aux_sym_5488 : d ^ 2 ≤ I * x ^ (-25 : ℝ)) (hr : r ≤ s * Real.sqrt I * x ^ 2) :
    d * r ≤ I * s * x ^ (-8 : ℝ) / 8 := by
  have hx0 : 0 < x := by linarith
  have hu : x ^ (-25 : ℝ) = (x ^ (-(25 : ℝ) / 2)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num
  have h0 : 0 ≤ Real.sqrt I * x ^ (-(25 : ℝ) / 2) := by positivity
  have h_step_27260 : d ≤ Real.sqrt I * x ^ (-(25 : ℝ) / 2) := by
    have h2 : d ^ 2 ≤ (Real.sqrt I * x ^ (-(25 : ℝ) / 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hI, ← hu]; exact aux_sym_5488
    nlinarith
  have h_step_2030 : x ^ (-(25 : ℝ) / 2) * x ^ 2 ≤ x ^ (-8 : ℝ) / 8 := by
    have h2 : x ^ 2 = x ^ (2 : ℝ) := by rw [← Real.rpow_natCast]; norm_num
    have aux_sym_1561 : 16 ≤ x ^ ((5 : ℝ) / 2) := by
      calc (16 : ℝ) ≤ x := hx
        _ = x ^ (1 : ℝ) := (Real.rpow_one x).symm
        _ ≤ x ^ ((5 : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have h_step_47032 : x ^ (-(25 : ℝ) / 2) * x ^ (2 : ℝ) = x ^ (-8 : ℝ) * (x ^ ((5 : ℝ) / 2))⁻¹ := by
      rw [← Real.rpow_add hx0, ← Real.rpow_neg hx0.le, ← Real.rpow_add hx0]; norm_num
    have hinv : (x ^ ((5 : ℝ) / 2))⁻¹ ≤ 1 / 8 := by
      rw [inv_eq_one_div]
      exact (one_div_le_one_div_of_le (by norm_num) aux_sym_1561).trans (by norm_num)
    have h_step_21241 : 0 ≤ x ^ (-8 : ℝ) := by positivity
    rw [h2, h_step_47032]
    nlinarith
  have h_step_52889 : Real.sqrt I * Real.sqrt I = I := Real.mul_self_sqrt hI
  calc d * r ≤ (Real.sqrt I * x ^ (-(25 : ℝ) / 2)) * (s * Real.sqrt I * x ^ 2) :=
        mul_le_mul h_step_27260 hr hr0 h0
    _ = (Real.sqrt I * Real.sqrt I) * s * (x ^ (-(25 : ℝ) / 2) * x ^ 2) := by ring
    _ = (I * s) * (x ^ (-(25 : ℝ) / 2) * x ^ 2) := by rw [h_step_52889]
    _ ≤ (I * s) * (x ^ (-8 : ℝ) / 8) := mul_le_mul_of_nonneg_left h_step_2030 (by positivity)
    _ = I * s * x ^ (-8 : ℝ) / 8 := by ring

theorem aux_le_lem_6973 {x Z q₀ P I aux_sym_3042 h β : ℝ} (hx : 16 ≤ x) (aux_sym_5944 : x ^ (120 : ℕ) ≤ Z) (hq₀ : 1 ≤ q₀)
    (hP : P ≤ q₀ ^ 2) (hP0 : 0 < P) (hI : 1 ≤ I) (aux_sym_1714 : 1 ≤ aux_sym_3042) (hh : 0 < h) (hβ : β = h * x / q₀ ^ 3) :
    β * Z * (Z ^ 2)⁻¹ ≤ I * (aux_sym_3042 * (h * x) / P) * x ^ (-8 : ℝ) / 8 := by
  have hx0 : 0 < x := by linarith
  have h_step_23563 : 0 < x ^ 8 := by positivity
  have h_step_33594 : 8 * x ^ 8 ≤ Z := by
    have hsplit : x ^ (120 : ℕ) = x ^ 8 * x ^ 112 := by rw [← pow_add]
    have h_step_43663 : 8 ≤ x ^ 112 := le_trans (by linarith) (le_self_pow₀ (by linarith : (1 : ℝ) ≤ x) (by norm_num))
    nlinarith
  have h_step_1054 : 0 < Z := by linarith
  have aux_sym_2439 : 0 < q₀ := by linarith
  have hneg : x ^ (-8 : ℝ) = (x ^ 8)⁻¹ := by rw [Real.rpow_neg hx0.le]; norm_cast
  have hq3 : q₀ ^ 2 ≤ q₀ ^ 3 := pow_le_pow_right₀ hq₀ (by norm_num)
  have hlhs : β * Z * (Z ^ 2)⁻¹ = h * x / (q₀ ^ 3 * Z) := by rw [hβ]; field_simp
  rw [hlhs, hneg]
  have hc : P * (8 * x ^ 8) ≤ q₀ ^ 3 * Z := mul_le_mul (hP.trans hq3) h_step_33594 (by positivity) (by positivity)
  calc h * x / (q₀ ^ 3 * Z) ≤ h * x / (P * (8 * x ^ 8)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hc
    _ ≤ (I * aux_sym_3042) * (h * x / (P * (8 * x ^ 8))) := le_mul_of_one_le_left (by positivity) (by nlinarith)
    _ = I * (aux_sym_3042 * (h * x) / P) * (x ^ 8)⁻¹ / 8 := by field_simp

theorem sqrt_le_lem_90 {x Z T q₀ P I aux_sym_3042 h a : ℝ} (hx : 16 ≤ x) (ha : 0 ≤ a)
    (aux_sym_5944 : q₀ ^ 3 * x ^ (4 * (a + 30)) ≤ Z) (hT : Z ≤ T) (hq₀ : 1 ≤ q₀) (hP : 1 ≤ P) (hI1 : 1 ≤ I)
    (hI : I ≤ x ^ a) (h_step_33743 : 0 ≤ aux_sym_3042) (aux_sym_1714 : aux_sym_3042 ≤ 2 * x ^ 3) (hh : 0 < h) :
    aux_sym_3042 * (h * x) / P * Real.sqrt I * x ^ 2 ≤ h * x / q₀ ^ 3 * Z * T := by
  have hx0 : 0 < x := by linarith
  have aux_sym_2439 : 0 < q₀ := by linarith
  have hq3 : 0 < q₀ ^ 3 := by positivity
  have hhx : 0 < h * x := by positivity
  have h_step_52889 : Real.sqrt I ≤ I := by
    nlinarith [Real.sq_sqrt (by linarith : (0 : ℝ) ≤ I), Real.sqrt_nonneg I]
  have hxa : 0 < x ^ a := Real.rpow_pos_of_pos hx0 a
  have h_step_34892 : x ^ (4 * (a + 30)) = x ^ a * x ^ (3 * a + 120) := by
    rw [← Real.rpow_add hx0]; ring_nf
  have h120 : x ^ (120 : ℕ) ≤ x ^ (3 * a + 120) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; linarith)
  have h5 : 2 * x ^ 5 ≤ x ^ (120 : ℕ) := by
    have hsplit : x ^ (120 : ℕ) = x ^ 5 * x ^ 115 := by rw [← pow_add]
    have h_step_9112 : 2 ≤ x ^ 115 := le_trans (by linarith) (le_self_pow₀ (by linarith : (1 : ℝ) ≤ x) (by norm_num))
    have : 0 < x ^ 5 := by positivity
    nlinarith
  have aux_sym_1266 : x ^ (4 * (a + 30)) ≤ Z / q₀ ^ 3 := by rw [le_div_iff₀ hq3]; linarith
  have aux_sym_9572 : 1 ≤ T := by
    have : 1 ≤ q₀ ^ 3 * x ^ (4 * (a + 30)) := by
      have h1 : 1 ≤ q₀ ^ 3 := one_le_pow₀ hq₀
      have h2 : 1 ≤ x ^ (4 * (a + 30)) := Real.one_le_rpow (by linarith) (by linarith)
      nlinarith
    linarith
  have hs0 : 0 ≤ Real.sqrt I := Real.sqrt_nonneg I
  have h_step_21906 : 0 ≤ Z := (mul_nonneg hq3.le (Real.rpow_nonneg hx0.le _)).trans aux_sym_5944
  calc aux_sym_3042 * (h * x) / P * Real.sqrt I * x ^ 2 ≤ aux_sym_3042 * (h * x) * I * x ^ 2 := by
        have : aux_sym_3042 * (h * x) / P ≤ aux_sym_3042 * (h * x) := div_le_self (by positivity) hP
        gcongr
    _ ≤ 2 * x ^ 3 * (h * x) * x ^ a * x ^ 2 := by gcongr
    _ = (h * x) * (x ^ a * (2 * x ^ 5)) := by ring
    _ ≤ (h * x) * (x ^ a * x ^ (3 * a + 120)) := by gcongr; linarith
    _ = (h * x) * x ^ (4 * (a + 30)) := by rw [h_step_34892]
    _ ≤ (h * x) * (Z / q₀ ^ 3) := by gcongr
    _ ≤ (h * x) * (Z / q₀ ^ 3) * T :=
        le_mul_of_one_le_right (mul_nonneg hhx.le (div_nonneg h_step_21906 hq3.le)) aux_sym_9572
    _ = h * x / q₀ ^ 3 * Z * T := by ring

theorem aux_le_lem_875 (hH : aux_sym_9833.Field.AuxNs305.expNnrealDef_4 L) :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ h_step_22687 : ℕ, c₀ ≤ h_step_22687 → ∀ (aux_sym_10075 aux_sym_1105 c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (AuxStruct101 : aux_sym_2318 L β₀ A a c B) (R : AuxNs3715 AuxStruct101 K₀ Q cH aux_sym_10075 h_step_22687 aux_sym_1105), x₀ ≤ AuxStruct101.x →
    ∀ p ∈ R.aux_sym_4293, ∀ v : Fin AuxStruct101.I → AuxNs3964.AuxNs4072 L, (∀ b, (R.L' p).auxDef_13387 AuxStruct101.aux_sym_3042 (AuxStruct101.aux_sym_2818 p.1) (v b)) →
    ∀ (X : R.AuxStruct203 → aux_sym_1797 → aux_sym_8728 AuxStruct101.w.D AuxStruct101.q) (aux_sym_7894 : Fin AuxStruct101.I → aux_sym_1797 → aux_sym_8728 AuxStruct101.w.D R.q'), R.auxDef_12946 X aux_sym_7894 →
      haveI := AuxStruct101.fld_337
      ∑ k, (R.fld_382 p.1).b (R.ℛ.aux_sym_3555 ((R.L' p).aux_sym_205 ((R.L' p).flat AuxStruct101.a₀ (R.S k))) AuxStruct101.q (X k))
          ((R.fld_382 p.1).aux_sym_344 (R.auxDef_2135 p.1 p.2 v X aux_sym_7894)) - AuxStruct101.I * AuxStruct101.aux_sym_2818 p.1 * AuxStruct101.x ^ (-8 : ℝ) / 4 ≤
        (R.fld_382 p.1).b (R.auxDef_9476 X) ((R.fld_382 p.1).aux_sym_344 (R.auxDef_2135 p.1 p.2 v X aux_sym_7894)) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨cS, hS⟩ := aux_sym_10207.AuxNs1799.dist_card_eq_zero_lem (L := L) 1 2
  obtain ⟨cF, hF⟩ := aux_sym_10207.AuxNs3715.aux_lem_53 (L := L) β₀ A a K₀ Q cH
  obtain ⟨aux_sym_10316, hD⟩ := aux_sym_10207.GaloisNumberFieldNs85.aux_le_lem_7161 (L := L) β₀ A a K₀ Q cH
  obtain ⟨aux_sym_6792, hP⟩ := aux_sym_10207.MeasureGaloisNs114.sqrt_le_lem_53 (L := L) β₀ A a K₀ Q cH
  refine ⟨max (max cS cF) (max (max aux_sym_10316 aux_sym_6792) 1), fun h_step_22687 h_step_21470 aux_sym_10075 aux_sym_1105 c B => ?_⟩
  have h_step_45050 : cS ≤ h_step_22687 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) h_step_21470
  have h_step_51027 : cF ≤ h_step_22687 := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) h_step_21470
  have aux_sym_9857 : aux_sym_10316 ≤ h_step_22687 :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)) h_step_21470
  have h_step_25143 : aux_sym_6792 ≤ h_step_22687 :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)) h_step_21470
  have h_step_3590 : 1 ≤ h_step_22687 := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) h_step_21470
  obtain ⟨aux_sym_10451, hxF⟩ := hF h_step_22687 h_step_51027 aux_sym_10075 aux_sym_1105 c B
  obtain ⟨aux_sym_6866, hxD⟩ := hD h_step_22687 aux_sym_9857 aux_sym_10075 aux_sym_1105 c B
  obtain ⟨aux_sym_1780, hxP⟩ := hP h_step_22687 h_step_25143 aux_sym_10075 aux_sym_1105 c B
  refine ⟨max (max aux_sym_10451 aux_sym_6866) (max aux_sym_1780 16), ?_⟩
  intro AuxStruct101 R hx p hp v aux_sym_6589 X aux_sym_7894 h_step_4137
  have := AuxStruct101.fld_337
  have h_step_9102 : aux_sym_10451 ≤ AuxStruct101.x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have h_step_36541 : aux_sym_6866 ≤ AuxStruct101.x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have h_step_45598 : aux_sym_1780 ≤ AuxStruct101.x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have h_step_49250 : 16 ≤ AuxStruct101.x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  have hx0 : 0 < AuxStruct101.x := by linarith
  obtain ⟨aux_sym_10493, -, -, -, h_step_12497, -, -, -, -, -, hcard, -⟩ := hxF AuxStruct101 R h_step_9102
  have hp' := hp
  simp only [AuxNs3715.aux_sym_4293, Finset.mem_filter, Finset.mem_attach, true_and] at hp'
  have h_step_8840 : ((p.1.1.P : ℕ) : ℝ) ≤ (R.q₀ : ℝ) ^ 2 := by
    rcases (R.mem_supp p.1).1 p.2 with h | h
    · exact_mod_cast h.2
    · exfalso; have := R.fld_1327; omega
  have h5 : 5 ≤ (p.1.1.P : ℕ) := (R.L' p).aux_sym_10850
  have hP1 : (1 : ℝ) ≤ ((p.1.1.P : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ (p.1.1.P : ℕ))
  have h_step_30075 : (1 : ℝ) ≤ R.q₀ := by exact_mod_cast R.prime_fld_3.one_lt.le
  have hI1 : (1 : ℝ) ≤ AuxStruct101.I := by exact_mod_cast R.I_pos
  have h_step_1054 : (0 : ℝ) < R.Z := by linarith [R.aux_sym_5516]
  have hh : 0 < AuxStruct101.h := lt_of_lt_of_le (pow_pos h_step_1054 _) R.fld_2191
  have h_step_15793 : 0 < Fintype.card (L ≃ₐ[ℚ] L) := Fintype.card_pos
  have h_step_51894 : (R.q₀ : ℝ) ^ 3 * AuxStruct101.x ^ (4 * (a + 30)) ≤ R.Z := by
    have h1 : (R.q₀ : ℝ) ^ 3 ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) :=
      pow_le_pow_right₀ h_step_30075 (by omega)
    have h2 : 0 ≤ AuxStruct101.x ^ (4 * (a + 30)) := by positivity
    exact (mul_le_mul_of_nonneg_right h1 h2).trans R.alg_hom_card_fld
  have hq3 : (1 : ℝ) ≤ (R.q₀ : ℝ) ^ 3 := one_le_pow₀ h_step_30075
  have h_step_52480 : AuxStruct101.x ^ (120 : ℕ) ≤ R.Z := by
    have h1 := aux_le_lem_4999 (by linarith : (1 : ℝ) ≤ AuxStruct101.x) R.fld_404
    exact h1.trans ((le_mul_of_one_le_left (by positivity) hq3).trans h_step_51894)
  obtain ⟨h_step_14378, h_step_37417⟩ := log_le_lem_309 h_step_49250
  have h_step_27755 : ⌈AuxStruct101.x⌉₊ ≤ AuxStruct101.aux_sym_3042 := h_step_14378
  have h_step_46336 : (AuxStruct101.aux_sym_3042 : ℝ) ≤ 2 * AuxStruct101.x ^ 3 := h_step_37417
  have h_step_14225 : 1 ≤ AuxStruct101.aux_sym_3042 := lt_of_lt_of_le (Nat.ceil_pos.2 hx0) h_step_27755
  have h3 : 2 * AuxStruct101.x ^ 3 ≤ AuxStruct101.x ^ (120 : ℕ) := by
    have hsplit : AuxStruct101.x ^ (120 : ℕ) = AuxStruct101.x ^ 3 * AuxStruct101.x ^ 117 := by rw [← pow_add]
    have h_step_43561 : 2 ≤ AuxStruct101.x ^ 117 :=
      le_trans (by linarith) (le_self_pow₀ (by linarith : (1 : ℝ) ≤ AuxStruct101.x) (by norm_num))
    have : 0 < AuxStruct101.x ^ 3 := by positivity
    nlinarith
  have h_step_9870 : (AuxStruct101.aux_sym_3042 : ℝ) ≤ R.Z := (h_step_46336.trans h3).trans h_step_52480
  have h_step_20527 : ∀ k, (R.L' p).AuxNs2627 AuxStruct101.aux_sym_3042 ((R.L' p).aux_sym_205 ((R.L' p).flat AuxStruct101.a₀ (R.S k))) AuxStruct101.q := by
    intro k
    unfold AuxNs3964.AuxNs2627
    refine ⟨h_step_14225, ?_, h_step_9870, ?_, h_step_12497⟩
    · have : (AuxStruct101.aux_sym_3042 : ℝ) ≤ (R.sc'.n : ℝ) := h_step_9870.trans R.aux_sym_10437
      exact_mod_cast this
    · refine aux_sym_10207.AuxNs3964.AuxNs3630.aux_sym_7704 _ (fun τ j => ?_)
      have h := aux_sym_10207.AuxNs3964.aux_lem_8200 (aux_sym_10493 p (R.auxDef_8728 k)) ⟨k, rfl⟩ τ j
      have hn : AuxStruct101.sc.n ≤ AuxStruct101.aux_sym_3042 := by rw [AuxStruct101.aux_sym_4392.n_eq]; exact h_step_27755
      exact h.trans hn
  have h_step_35671 := h_step_4137
  unfold AuxNs3715.auxDef_12946 at h_step_35671
  have h_step_38983 : (R.L' p).auxDef_4480 (q := fun _ => AuxStruct101.q) X := by
    unfold AuxNs3964.auxDef_4480
    first
      | exact aux_sym_4249.aux_sym_1256.aux_sym_1069.aux_sym_9113 h_step_35671
      | exact aux_sym_4249.aux_sym_1256.aux_sym_9113 h_step_35671
      | exact aux_sym_4249.aux_sym_1256.AuxNs2909.aux_decl_90 h_step_35671
  have h_step_1921 : (R.L' p).AuxNs149 cS := AuxNs3964.AuxNs149.mono h_step_45050 (R.fld_1504 p.1 p.2)
  have h_step_42509 : (Fintype.card R.AuxStruct203 : ℝ) ≤ (R.L' p).Z ^ 1 := by rw [pow_one]; exact hcard
  have hvol : (R.fld_382 p.1).aux_sym_10069 ((R.fld_382 p.1).aux_sym_344 (R.auxDef_2135 p.1 p.2 v X aux_sym_7894)) = 0 :=
    ((R.fld_382 p.1).aux_sym_195.dist_nnreal_eq_zero_lem (R.auxDef_2135 p.1 p.2 v X aux_sym_7894) 0).2.1
  have hr : dist ((R.fld_382 p.1).aux_sym_344 (R.auxDef_2135 p.1 p.2 v X aux_sym_7894)) AuxNs423.o ≤
      AuxStruct101.aux_sym_2818 p.1 * Real.sqrt AuxStruct101.I * AuxStruct101.x ^ 2 :=
    (dist_le_lem_151 _ _).trans (hxP AuxStruct101 R h_step_45598 p hp v aux_sym_6589 X aux_sym_7894 h_step_4137)
  have h_step_49034 : 0 < R.β := by
    rw [R.β_eq]; exact div_pos (mul_pos hh hx0) (pow_pos (by linarith) 3)
  have h_step_25880 : ((R.L' p).A : ℝ) = R.β * R.Z := by
    unfold AuxNs3964.A
    have hg : (R.L' p).g.β = R.β := R.fld_551 p.1 p.2
    rw [hg]
    exact Real.coe_toNNReal _ (mul_pos h_step_49034 h_step_1054).le
  have h_step_37116 : R.Z ≤ R.sc'.T := by
    have h_step_43090 : h_step_22687 ≤ (R.L' p).aux_sym_2847 ∧ R.Z ^ h_step_22687 ≤ R.sc'.T ∧ _ := R.fld_1504 p.1 p.2
    exact (le_self_pow₀ (by linarith [R.aux_sym_5516]) (by omega)).trans h_step_43090.2.1
  have h_step_27993 : AuxStruct101.aux_sym_2818 p.1 = AuxStruct101.aux_sym_3042 * (AuxStruct101.h * AuxStruct101.x) / ((p.1.1.P : ℕ) : ℝ) := rfl
  have hT : dist ((R.fld_382 p.1).aux_sym_344 (R.auxDef_2135 p.1 p.2 v X aux_sym_7894)) AuxNs423.o ≤
      ((R.L' p).A : ℝ) * (R.L' p).sc.T := by
    rw [h_step_25880]
    refine hr.trans ?_
    rw [h_step_27993, R.β_eq]
    exact sqrt_le_lem_90 h_step_49250 R.fld_404 h_step_51894 h_step_37116 h_step_30075 hP1 hI1 AuxStruct101.aux_sym_4974 (Nat.cast_nonneg _) h_step_46336 hh
  have h1 : ∑ k, (R.fld_382 p.1).b (R.ℛ.aux_sym_3555 ((R.L' p).aux_sym_205 ((R.L' p).flat AuxStruct101.a₀ (R.S k))) AuxStruct101.q (X k))
        ((R.fld_382 p.1).aux_sym_344 (R.auxDef_2135 p.1 p.2 v X aux_sym_7894)) - ((R.L' p).A : ℝ) * ((R.L' p).Z ^ 2)⁻¹ ≤
      (R.fld_382 p.1).b (aux_sym_4518 Finset.univ fun k =>
          R.ℛ.aux_sym_3555 ((R.L' p).aux_sym_205 ((R.L' p).flat AuxStruct101.a₀ (R.S k))) AuxStruct101.q (X k))
        ((R.fld_382 p.1).aux_sym_344 (R.auxDef_2135 p.1 p.2 v X aux_sym_7894)) :=
    hS (R.L' p) h_step_1921 AuxStruct101.aux_sym_3042 (fun k => (R.L' p).aux_sym_205 ((R.L' p).flat AuxStruct101.a₀ (R.S k))) (fun _ => AuxStruct101.q) X
      h_step_42509 h_step_20527 h_step_38983 _ hvol hT
  have h2 := dist_le_lem_180 (R.fld_382 p.1) (R.auxDef_9476 X) (aux_sym_4518 Finset.univ fun k =>
      R.ℛ.aux_sym_3555 ((R.L' p).aux_sym_205 ((R.L' p).flat AuxStruct101.a₀ (R.S k))) AuxStruct101.q (X k)) hvol
  have h2' := (abs_le.1 h2).1
  have aux_sym_5488 := hxD AuxStruct101 R h_step_36541 p X aux_sym_7894 h_step_4137
  have h_step_14106 : 0 ≤ AuxStruct101.aux_sym_2818 p.1 := by
    rw [h_step_27993]; exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (mul_pos hh hx0).le) (Nat.cast_nonneg _)
  have aux_sym_8200 := le_of_sqrt_lem_3 h_step_49250 (by linarith) dist_nonneg h_step_14106 aux_sym_5488 hr
  have hbase : ((R.L' p).A : ℝ) * ((R.L' p).Z ^ 2)⁻¹ ≤ AuxStruct101.I * AuxStruct101.aux_sym_2818 p.1 * AuxStruct101.x ^ (-8 : ℝ) / 8 := by
    rw [h_step_25880]
    exact aux_le_lem_6973 h_step_49250 h_step_52480 h_step_30075 h_step_8840 (by linarith) hI1 (by exact_mod_cast h_step_14225) hh R.β_eq
  linarith

end aux_sym_10207.AuxNs4097

end
