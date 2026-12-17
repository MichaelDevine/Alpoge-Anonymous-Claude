import Proofs.Topology.ZmodFilterDist3
import Proofs.Measure.MeasureFilterDistLe3
import Proofs.Measure.MeasureZmodEventuallyDefs3

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxNs6906
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020
open aux_sym_5167.aux_sym_2357 (AuxNs34 aux_decl_268 aux_sym_36 aux_sym_5656 AuxNs336)

section Order
variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {Γ : Type} [Fintype Γ] [AddCommGroup Γ]

private theorem of_nnreal_lem_308 {δ : ℝ} {x y : (aux_sym_1797 → Γ) → W.M.F} (h : distDef_23 δ x y) (c : ℝ≥0) :
    distDef_23 (c * δ) (fun E => c • x E) fun E => c • y E := fun E E' hE => by
  rw [← aux_sym_7451, ← aux_sym_7451, aux_sym_10020.dist_eq_of_nnreal_lem]
  exact mul_le_mul_of_nonneg_left (h E E' hE) c.2

private theorem aux_lem_29936 {δ δ' : ℝ} {x y : (aux_sym_1797 → Γ) → W.M.F} (h : distDef_23 δ x y) (hδ : δ ≤ δ') :
    distDef_23 δ' x y :=
  fun E E' hE => (h E E' hE).trans hδ

omit [AddCommGroup Γ] in
private theorem of_nnreal_lem_44 {x : (aux_sym_1797 → Γ) → W.M.F} (hx : AuxStruct273 x) (c : ℝ≥0) : AuxStruct273 fun E => c • x E :=
  ⟨AuxNs5947.of_nnreal_lem_157 hx.eqv c, fun E hE => (hx.aux_sym_3123 E hE).smul c⟩

variable [NeZero p] [W.IsDense]

private theorem aux_lem_32944 (hT : primeDef_141) {b : ℝ} {x y z : (aux_sym_1797 → Γ) → W.M.F} (hx : Eqv x)
    (hy : AuxStruct273 y)
    (hz : Eqv z) (h : Le x y) (h' : distDef_23 b y z) : distDef_23 (2 * b) x z :=
  aux_iff_lem_910.2 fun E' h_step_42058 => by
    simpa using hT hx hy (hz.aux_sym_35 h_step_42058) (aux_sym_85.1 h) (aux_iff_lem_910.1 h' E' h_step_42058)

private theorem aux_lem_16036 (hT : primeDef_141) {b : ℝ} {x y z : (aux_sym_1797 → Γ) → W.M.F} (hx : Eqv x)
    (hy : AuxStruct273 y)
    (hz : Eqv z) (h : distDef_23 b x y) (h' : Le y z) : distDef_23 (2 * b) x z :=
  aux_iff_lem_910.2 fun E' h_step_42058 => by
    simpa using hT hx hy (hz.aux_sym_35 h_step_42058) h (aux_iff_lem_910.1 (aux_sym_85.1 h') E' h_step_42058)

omit [NeZero p] in
private theorem log_card_le_of_nnreal_lem_6 {x : (aux_sym_1797 → Γ) → W.M.F} {R : ℝ≥0} (hR : 0 < R) (hx : AuxStruct273 x)
    (h : Le x fun E => R • aux_sym_9505 W E) {E : aux_sym_1797 → Γ} (hE : AuxNs2909 E) :
    aux_sym_2804 (x E) ≤ R * √(Real.log (Fintype.card Γ)) := by
  have h' : Le (fun E => R⁻¹ • x E) (aux_sym_9505 W) := by
    simpa [smul_smul, inv_mul_cancel₀ hR.ne'] using h.smul R⁻¹
  have key := AuxNs5947.log_card_le_lem_110 (of_nnreal_lem_44 hx R⁻¹) h' hE
  rw [aux_eq_lem_14871] at key
  have hR' : (0 : ℝ) < R := hR
  calc aux_sym_2804 (x E) = R * (((R⁻¹ : ℝ≥0) : ℝ) * aux_sym_2804 (x E)) := by push_cast; field_simp
    _ ≤ _ := by gcongr
end Order

section AuxStruct286
variable [AuxNs34] {n a : ℕ} {s : Sc}

private theorem aux_lem_14300 (h : AuxNs331 n a s) :
    (10 : ℝ) ^ 6 ≤ aux_decl_268 s ∧ (2 : ℝ) ^ n ≤ s.J ∧ aux_decl_268 s ^ 2 ≤ s.lam ∧ 1 ≤ s.lam ∧ s.lam ^ 530 ≤ s.J ∧
      aux_decl_268 s ^ ((12 * a + 12) * (n + 1) + 9) ≤ s.lam := by
  obtain ⟨hT, aux_sym_8854, hbe, -⟩ := h.ok
  have ht : (10 : ℝ) ^ 6 ≤ aux_decl_268 s := (aux_sym_5167.aux_sym_2357.aux_le_lem_720 le_rfl).trans hT
  have aux_sym_799 : 1 ≤ aux_decl_268 s := le_trans (by norm_num) ht
  have hE : aux_decl_268 s ^ ((12 * a + 12) * (n + 1) + 9) ≤ s.lam :=
    (pow_le_pow_right₀ aux_sym_799 h.exponent).trans aux_sym_8854
  have aux_sym_2961 : 1 ≤ s.lam := (one_le_pow₀ aux_sym_799).trans hE
  have h_step_17263 : s.lam ^ 530 ≤ s.J := (pow_le_pow_right₀ aux_sym_2961 AuxNs34.fld_299).trans hbe
  have hl : s.lam ≤ s.lam ^ 530 := le_self_pow₀ aux_sym_2961 (by norm_num)
  refine ⟨ht, ?_, (pow_le_pow_right₀ aux_sym_799 (by nlinarith)).trans hE, aux_sym_2961, h_step_17263, hE⟩
  calc (2 : ℝ) ^ n ≤ aux_decl_268 s ^ n := pow_le_pow_left₀ (by norm_num) (by linarith) n
    _ ≤ aux_decl_268 s ^ ((12 * a + 12) * (n + 1) + 9) := pow_le_pow_right₀ aux_sym_799 (by nlinarith)
    _ ≤ s.J := hE.trans (hl.trans h_step_17263)

private theorem of_zmod_lem_137 (h : AuxNs331 n a s) {q : ℕ} [NeZero q] {X : aux_sym_1797 → ZMod q} (hX : AuxNs2909 X)
    (hq : s.aux_decl_53 n 10 1 ≤ q) : AuxNs2627 s n 10 (aux_sym_1850 X) := by
  obtain ⟨-, h_step_36780, -, aux_sym_2961, h_step_17263, -⟩ := aux_lem_14300 h
  have aux_sym_5952 : 1 ≤ s.J := aux_sym_2961.trans ((le_self_pow₀ aux_sym_2961 (by norm_num)).trans h_step_17263)
  refine ⟨hX.1.comp fun x => (x.val : ℤ), fun p => ?_⟩
  have : NeZero ((p.1 : ℕ) ^ n) := ⟨(pow_pos p.1.2.pos n).ne'⟩
  have hbase : s.J ^ (10 * n + 60) ≤ (q : ℝ) := by
    have h1 : (s.aux_decl_53 n 10 1 : ℝ) ≤ q := by exact_mod_cast hq
    refine le_trans ?_ h1
    simp only [Sc.aux_decl_53, Sc.aux_sym_363, pow_one]
    push_cast
    have := Nat.le_ceil (s.J ^ ((n + 4) * 10 + 20))
    rw [show (n + 4) * 10 + 20 = 10 * n + 60 by ring] at this ⊢
    linarith
  have hp : ((p.1 : ℕ) : ℝ) ≤ 2 * s.J ^ 10 := p.2.2
  have hpn : (((p.1 : ℕ) ^ n : ℕ) : ℝ) * s.J ^ 5 ≤ q := by
    push_cast
    calc ((p.1 : ℕ) : ℝ) ^ n * s.J ^ 5 ≤ (2 * s.J ^ 10) ^ n * s.J ^ 5 := by gcongr
      _ = 2 ^ n * s.J ^ (10 * n + 5) := by ring
      _ ≤ s.J * s.J ^ (10 * n + 5) := by gcongr
      _ = s.J ^ (10 * n + 6) := by ring
      _ ≤ s.J ^ (10 * n + 60) := pow_le_pow_right₀ aux_sym_5952 (by omega)
      _ ≤ q := hbase
  have hm : (p.1 : ℕ) ^ n ≤ q := by
    have : (((p.1 : ℕ) ^ n : ℕ) : ℝ) ≤ q :=
      (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ aux_sym_5952)).trans hpn
    exact_mod_cast this
  obtain ⟨E, hE, -, hτ⟩ := AuxNs325.aux_lem_8555 hm hX (AuxNs325.aux_lem_29309 hX.1)
  refine ⟨E, hE, ?_⟩
  have hrs : aux_sym_4713 ((p.1 : ℕ) ^ n) (aux_sym_1850 X) = fun ω => ((X ω).val : ZMod ((p.1 : ℕ) ^ n)) :=
    funext fun ω => by simp [aux_sym_4713, aux_sym_1850]
  rw [hrs]
  refine hτ.trans ?_
  have aux_sym_2439 : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have h_step_39318 : (0 : ℝ) < s.J ^ 5 := by positivity
  rw [div_le_iff₀ aux_sym_2439, inv_pow]
  have key : (((p.1 : ℕ) ^ n : ℕ) : ℝ) ≤ q / s.J ^ 5 := by rw [le_div_iff₀ h_step_39318]; exact hpn
  have : q / s.J ^ 5 ≤ 2 * (s.J ^ 5)⁻¹ * q := by
    rw [div_eq_inv_mul]
    nlinarith [inv_pos.2 h_step_39318]
  linarith
end AuxStruct286

section AuxNs4519

private theorem aux_le_lem_2920 {x c : ℝ} (hc : 0 ≤ c) (h : x ≤ c ^ 2) : √x ≤ c :=
  (Real.sqrt_le_sqrt h).trans (Real.sqrt_sq hc).le

private theorem aux_le_lem_9626 {P Θ ε ρ t l J σ e d : ℝ} (ht : 10 ^ 6 ≤ t) (hρ : 1 ≤ ρ)
    (hΘ : 202 * ρ ≤ Θ)
    (hε : 0 < ε) (aux_sym_10106 : t ^ 6 ≤ ε ^ 3 * l) (h_step_41279 : 0 ≤ σ) (hσ1 : σ ≤ 1) (h_step_2389 : σ ^ 2 = t * ε)
    (hP : 1 ≤ P)
    (hl : 40 * ρ * P * t ^ 2 ≤ l) (aux_sym_5952 : l ^ 530 ≤ J) (he : e = P * ε * l) (hd : d = P * σ * l) :
    30 ≤ e ∧ 3 * (6 * P * l * t ^ 2) ≤ l ^ 2 ∧ 3 * (3 * P * l ^ 255) ≤ J ∧
    ρ * (6 * (6 * P * l * t ^ 2) + 4 * l * t ^ 2) ≤ l ^ 2 ∧
    ρ * (6 * (3 * P * l ^ 255) + 2 * l ^ 255) ≤ J ∧
    ρ * (6 * (6 * P * l * t ^ 2) + 4 * l * t ^ 2) + l * t ^ 2 + 2 ≤ 6 * (P * Θ) * l * t ^ 2 ∧
    ρ * (6 * (3 * P * l ^ 255) + 2 * l ^ 255) + l ^ 138 ≤ 3 * (P * Θ) * l ^ 255 ∧
    9 * P * ε + 9 * P * ε + (2 * (9 * P * ε) + l⁻¹ ^ 1) +
        (2 * (9 * P * ε) + l⁻¹ ^ 1 + 3 * l⁻¹ ^ 1) ≤
      9 * (P * Θ) * ε ∧
    2 * (9 * P * ε) + l⁻¹ ^ 1 + 2 * l⁻¹ ^ 1 ≤ 9 * (P * Θ) * ε ∧
    2 * (ρ * (6 * d + 2 * √(20 * l * t * (19 * e)))) + 2 * ρ * (12 * e) + 1 + 1 ≤ P * Θ * σ * l ∧
    2 * (ρ * (6 * d + 2 * √(20 * l * t * (19 * e)) + 2 * (12 * e)) + 1 +
      2 * √(6 * ρ * l * t * (ρ * (7 * e) + 2 * ρ * (12 * e) + 5))) ≤ P * Θ * σ * l ∧
    ρ * (7 * e) + 2 * ρ * (12 * e) + 5 ≤ 2 * (P * Θ * ε * l) ∧
    ρ * (7 * e) + 2 * ρ * (12 * e) + 4 ≤ P * Θ * ε * l := by
  have aux_sym_799 : 1 ≤ t := le_trans (by norm_num) ht
  have aux_sym_4050 : 1 ≤ t ^ 2 := one_le_pow₀ aux_sym_799
  have hP0 : 0 ≤ P := by linarith
  have h_step_22640 : 0 ≤ ρ := by linarith
  have h_step_23845 : 0 ≤ Θ := by linarith
  have h_step_15519 : t * ε ≤ 1 := by rw [← h_step_2389]; nlinarith
  have aux_sym_3785 : ε ≤ 1 := by nlinarith
  have h_step_50823 : ε ≤ σ := (pow_le_pow_iff_left₀ hε.le h_step_41279 two_ne_zero).1 (by rw [h_step_2389]; nlinarith)
  have h_step_26073 : P * t ^ 2 ≤ ρ * P * t ^ 2 := by
    linarith [mul_le_mul_of_nonneg_right hρ (by positivity : 0 ≤ P * t ^ 2)]
  have h_step_1489 : ρ * P ≤ ρ * P * t ^ 2 := le_mul_of_one_le_right (by positivity) aux_sym_4050
  have hA : 1 ≤ ρ * P := one_le_mul_of_one_le_of_one_le hρ hP
  have aux_sym_2961 : 1 ≤ l := by linarith
  have h_step_17229 : 0 ≤ l := by linarith
  have h_step_11661 : ε ^ 3 ≤ ε := by
    have : ε ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have h_step_402 : t ^ 6 ≤ ε * l := aux_sym_10106.trans (mul_le_mul_of_nonneg_right h_step_11661 h_step_17229)
  have h_step_2560 : 10 ^ 6 ≤ t ^ 6 := le_trans ht (le_self_pow₀ aux_sym_799 (by norm_num))
  have h_step_33932 : ε * l ≤ P * (ε * l) := le_mul_of_one_le_left (by linarith) hP
  subst he hd
  have h_step_26553 : 30 ≤ P * ε * l := by linarith
  have hed : P * ε * l ≤ P * σ * l := by gcongr
  have h_step_52065 : 30 ≤ P * σ * l := h_step_26553.trans hed
  have h_step_54927 : l * t * (P * ε * l) ≤ (P * σ * l) ^ 2 := by
    have h_step_40482 : P ≤ P ^ 2 := by nlinarith
    have : l * t * (P * ε * l) = P * (σ ^ 2 * l ^ 2) := by rw [h_step_2389]; ring
    rw [this]
    linarith [mul_le_mul_of_nonneg_right h_step_40482 (by positivity : 0 ≤ σ ^ 2 * l ^ 2)]
  have hlt : 30 * (l * t) ≤ (P * σ * l) ^ 2 := by
    linarith [mul_le_mul_of_nonneg_left h_step_26553 (by positivity : 0 ≤ l * t)]
  have hs1 : √(20 * l * t * (19 * (P * ε * l))) ≤ 20 * (P * σ * l) :=
    aux_le_lem_2920 (by positivity) (by linarith [sq_nonneg (P * σ * l)])
  have aux_sym_4074 : √(6 * ρ * l * t * (ρ * (7 * (P * ε * l)) + 2 * ρ * (12 * (P * ε * l)) + 5)) ≤
      14 * (ρ * (P * σ * l)) := by
    refine aux_le_lem_2920 (by positivity) ?_
    have e1 : 6 * ρ * l * t * (ρ * (7 * (P * ε * l)) + 2 * ρ * (12 * (P * ε * l)) + 5) =
        186 * (ρ ^ 2 * (l * t * (P * ε * l))) + ρ * (30 * (l * t)) := by ring
    rw [e1]
    have f1 := mul_le_mul_of_nonneg_left h_step_54927 (sq_nonneg ρ)
    have f2 := mul_le_mul_of_nonneg_left hlt h_step_22640
    have aux_sym_2616 : ρ * (P * σ * l) ^ 2 ≤ ρ ^ 2 * (P * σ * l) ^ 2 := by
      have : ρ ≤ ρ ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
    linarith [mul_nonneg (sq_nonneg ρ) (sq_nonneg (P * σ * l))]
  have h_step_25798 : P * σ * l ≤ ρ * (P * σ * l) := le_mul_of_one_le_left (by positivity) hρ
  have h_step_10896 : ρ * (P * ε * l) ≤ ρ * (P * σ * l) := mul_le_mul_of_nonneg_left hed h_step_22640
  have h_step_19195 : 30 ≤ ρ * (P * ε * l) := h_step_26553.trans (le_mul_of_one_le_left (by positivity) hρ)
  have h_step_10273 := mul_le_mul_of_nonneg_right hΘ (by positivity : 0 ≤ P * σ * l)
  have h_step_15447 := mul_le_mul_of_nonneg_right hΘ (by positivity : 0 ≤ P * ε * l)
  have h_step_51046 := mul_le_mul_of_nonneg_left hs1 h_step_22640
  have hinv : l⁻¹ ^ 1 ≤ P * ε := by
    rw [pow_one, inv_le_iff_one_le_mul₀ (by linarith)]
    linarith
  have hPε : 0 ≤ P * ε := by positivity
  have h_step_29082 : P * ε ≤ ρ * (P * ε) := le_mul_of_one_le_left hPε hρ
  have hX := mul_le_mul_of_nonneg_left hP (by positivity : 0 ≤ ρ * (l * t ^ 2))
  have hY := mul_le_mul_of_nonneg_left hP (by positivity : 0 ≤ ρ * l ^ 255)
  have h_step_28252 : 1 ≤ l * t ^ 2 := one_le_mul_of_one_le_of_one_le aux_sym_2961 aux_sym_4050
  have h_step_41156 : 1 ≤ l ^ 255 := one_le_pow₀ aux_sym_2961
  have h_step_24602 : l ^ 138 ≤ l ^ 255 := pow_le_pow_right₀ aux_sym_2961 (by norm_num)
  have h_step_25718 : l * l ^ 255 ≤ J := by
    calc l * l ^ 255 = l ^ 256 := by ring
      _ ≤ l ^ 530 := pow_le_pow_right₀ aux_sym_2961 (by norm_num)
      _ ≤ J := aux_sym_5952
  have h_step_31645 : 0 ≤ ρ * P * t ^ 2 := by positivity
  have h_step_27895 : P ≤ P * t ^ 2 := le_mul_of_one_le_right hP0 aux_sym_4050
  have h_step_36220 : 18 * P * t ^ 2 ≤ l := by linarith
  have h_step_41701 : 20 * (ρ * P) ≤ l := by linarith
  have h_step_256 : 9 * P ≤ l := by linarith
  have h_step_13706 := mul_le_mul_of_nonneg_right h_step_36220 h_step_17229
  have h_step_31637 := mul_le_mul_of_nonneg_right hl h_step_17229
  have h_step_29473 := mul_le_mul_of_nonneg_right h_step_41701 (by positivity : 0 ≤ l ^ 255)
  have h_step_15540 := mul_le_mul_of_nonneg_right h_step_256 (by positivity : 0 ≤ l ^ 255)
  have h_step_34477 := mul_le_mul_of_nonneg_right hA (by positivity : 0 ≤ l * t ^ 2)
  have h_step_44914 := mul_le_mul_of_nonneg_right hA (by positivity : 0 ≤ l ^ 255)
  have h_step_39412 := mul_le_mul_of_nonneg_right hΘ (by positivity : 0 ≤ P * (l * t ^ 2))
  have h_step_8717 := mul_le_mul_of_nonneg_right hΘ (by positivity : 0 ≤ P * l ^ 255)
  have h_step_35555 := mul_le_mul_of_nonneg_right hΘ hPε
  refine ⟨h_step_26553, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by
      linarith,
    by linarith, by linarith, by linarith, by linarith, by linarith⟩
end AuxNs4519

private theorem le_of_zmod_lem_12 {q : ℕ} [NeZero q] (X : aux_sym_1797 → ZMod q)
    (ω : aux_sym_1797) : |(aux_sym_1850 X ω : ℝ)| ≤ q := by
  simp only [aux_sym_1850]
  push_cast
  rw [abs_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast (ZMod.val_lt _).le

theorem aux_lem_9615 (h_step_19843 : auxDef_11911) (h_step_31005 : logDef_124)
    (h_step_4096 : AuxNs6729)
    (h_step_33721 : AuxNs6589) (h_step_29333 : AuxNs1999) (h_step_45535 : AuxNs4215)
    (h_step_43195 : AuxNs765)
    (h_step_5534 : AuxNs4209) (h_step_25370 : primeDef_141) (h_step_28109 : zmodPrimeDistDef_5)
    (h_step_31890 : AuxNs2732) (h_step_36318 : zmodPrimeNnrealDef_8) (h_step_5760 : zmodPrimeNnrealDef_9) :
        auxDef_12816 := by
  intro _ A d C n a s _ _ _ 𝒮 T hA hadm k j hkj hjn h1 h0
  obtain ⟨y, h_step_40408, h_step_9341, hyL⟩ := h1
  obtain ⟨y', h_step_12879, h_step_28771, h_step_47577⟩ := h0
  have aux_sym_476 := h_step_19843 hadm
  obtain ⟨h_step_36804, h_step_55629, aux_sym_10106, hsq, -, -, h_step_25477, aux_sym_5417⟩ := h_step_31005 hadm
  obtain ⟨ht, -, h_step_17809, aux_sym_2961, h_step_17263, aux_sym_4200⟩ := aux_lem_14300 hadm
  have aux_sym_799 : 1 ≤ aux_decl_268 s := le_trans (by norm_num) ht
  have aux_sym_9449 : 0 ≤ aux_decl_268 s := by linarith
  have h_step_9398 : (1 : ℝ) ≤ aux_sym_2818 n a s := by exact_mod_cast h_step_36804
  have hε : 0 < aux_decl_401 n a s := pow_pos (inv_pos.2 (by linarith)) _
  have h_step_36657 : 1 ≤ aux_sym_5421 a s := by linarith
  have h_step_41279 := Real.sqrt_nonneg (aux_decl_268 s * aux_decl_401 n a s)
  have hσ1 : √(aux_decl_268 s * aux_decl_401 n a s) ≤ 1 := by nlinarith [one_le_pow₀ (n := n + 1) h_step_36657]
  have h_step_2389 : √(aux_decl_268 s * aux_decl_401 n a s) ^ 2 = aux_decl_268 s * aux_decl_401 n a s := Real.sq_sqrt (by positivity)
  have h_step_8977 : (s.aux_sym_9989 : ℝ) = s.lam := Real.coe_toNNReal _ (by linarith)
  have hn : (n : ℝ) ≤ aux_decl_268 s := (aux_sym_5167.aux_sym_2357.aux_le_lem_3223 (n : ℝ)).trans hadm.ok.1
  have h_step_34892 : 40 * (aux_sym_2818 n a s : ℝ) * aux_sym_5421 a s ^ k * aux_decl_268 s ^ 2 ≤ s.lam := by
    have h_step_4450 : (aux_sym_2818 n a s : ℝ) = 8 * n * aux_decl_268 s ^ (2 * a) := Real.coe_toNNReal _ (by positivity)
    have hk : aux_sym_5421 a s ^ k ≤ aux_decl_268 s ^ ((2 * a + 2) * n) := by
      rw [aux_sym_5421, ← pow_mul]
      exact pow_le_pow_right₀ aux_sym_799 (Nat.mul_le_mul_left _ (by omega))
    have h_step_23190 : (320 : ℝ) ≤ aux_decl_268 s ^ 3 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) ht 3)
    rw [h_step_4450]
    calc 40 * (8 * n * aux_decl_268 s ^ (2 * a)) * aux_sym_5421 a s ^ k * aux_decl_268 s ^ 2
        ≤ 40 * (8 * aux_decl_268 s * aux_decl_268 s ^ (2 * a)) * aux_decl_268 s ^ ((2 * a + 2) * n) * aux_decl_268 s ^ 2 := by gcongr
      _ = 320 * aux_decl_268 s ^ (2 * a + (2 * a + 2) * n + 3) := by ring
      _ ≤ aux_decl_268 s ^ 3 * aux_decl_268 s ^ (2 * a + (2 * a + 2) * n + 3) := by gcongr
      _ = aux_decl_268 s ^ (2 * a + (2 * a + 2) * n + 6) := by ring
      _ ≤ aux_decl_268 s ^ ((12 * a + 12) * (n + 1) + 9) := pow_le_pow_right₀ aux_sym_799 (by nlinarith)
      _ ≤ s.lam := aux_sym_4200
  obtain ⟨n1, aux_sym_6544, aux_sym_1186, aux_sym_9071, aux_sym_9878, aux_sym_6223, aux_sym_9923, h_step_30105, h_step_11793, h_step_132, h_step_15870, h_step_46777, h_step_48573⟩ :=
    aux_le_lem_9626 (e := aux_sym_5421 a s ^ k * aux_decl_401 n a s * s.lam)
        (d := aux_sym_5421 a s ^ k * √(aux_decl_268 s * aux_decl_401 n a s) * s.lam) ht h_step_9398
      h_step_55629 hε aux_sym_10106 h_step_41279 hσ1 h_step_2389 (one_le_pow₀ h_step_36657) h_step_34892 h_step_17263 rfl rfl
  rw [← show s.aux_sym_1530 1 = s.lam⁻¹ ^ 1 from rfl] at h_step_30105 h_step_11793
  set θ := nnrealDef_214 (aux_sym_3741 n a s) s.aux_sym_9989 with h_step_34178
  have h7 : ∀ p : aux_sym_4191 10 s.J, 7 ≤ (p.1 : ℕ) := fun p => (aux_sym_476 p).1.aux_sym_650
  choose y₄ h_step_54157 using fun p => h_step_29333 (W := (𝒮 p).W) θ (h7 p) (h_step_40408 p) (h_step_12879 p)
  have hθ : (θ : ℝ) ≤ 2 * s.lam := by
    have hη : 0 ≤ aux_sym_3741 n a s := add_nonneg (by unfold aux_sym_36; positivity) (by positivity)
    rw [h_step_34178, nnrealDef_214, Real.coe_toNNReal', h_step_8977]
    exact max_le (by nlinarith) (by linarith)
  have h_step_25276 : ∀ {i i' : ℕ}, i ≤ i' → s.aux_decl_53 n 10 i ≤ s.aux_decl_53 n 10 i' := fun h => by
    have hb : 1 ≤ s.aux_sym_363 n 10 := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by
      have : (1 : ℝ) ≤ s.J := aux_sym_2961.trans ((le_self_pow₀ aux_sym_2961 (by norm_num)).trans h_step_17263)
      positivity)).ne'
    exact Nat.add_le_add_right (Nat.pow_le_pow_right hb h) 2
  have h_step_26024 := s.aux_le_lem_3922 n 10 1
  have h_step_52468 := s.aux_le_lem_3922 n 10 (2 * n + 50 - k)
  have : NeZero (s.aux_decl_53 n 10 1) := ⟨by omega⟩
  have : NeZero (s.aux_decl_53 n 10 (2 * n + 50 - k)) := ⟨by omega⟩
  obtain ⟨B, -, -⟩ := aux_lem_2581 h_step_52468 h_step_26024 (aux_sym_7812 := 0) (aux_sym_4378 := 1) fun h =>
      Nat.zero_ne_one (congrArg Prod.snd h)
  have hX : AuxNs2909 B.X := AuxNs423.aux_lem_9040 h_step_52468 B.aux_sym_7812
  have hY : AuxNs2909 B.Y := AuxNs423.aux_lem_9040 h_step_26024 B.aux_sym_4378
  have h_step_40211 : AuxNs2909 B.aux_sym_9640 := hX.aux_decl_574 _
  have h1K : s.aux_decl_53 n 10 1 ≤ s.aux_decl_53 n 10 (2 * n + 50 - k) := h_step_25276 (by omega)
  obtain ⟨u1, h_step_14068, h_step_39634⟩ := hyL (aux_sym_1850 B.X) (of_zmod_lem_137 hadm hX h1K) (le_of_zmod_lem_12 B.X)
  obtain ⟨u0, h_step_36016, h_step_7844⟩ := h_step_47577 (aux_sym_1850 B.Y) (of_zmod_lem_137 hadm hY le_rfl)
    fun ω => (le_of_zmod_lem_12 B.Y ω).trans (by exact_mod_cast h_step_25276 (by omega))
  obtain ⟨u, b, hu, h_step_30964, h_step_43635⟩ := h_step_4096 (𝒮 := 𝒮) (k := 2 * n + 50 - k) (j := j) B (θ := θ)
      (y := y) (y₄ := y₄)
    (y' := y') hA hadm (by omega) (by omega) hjn hθ h_step_14068 h_step_36016 aux_sym_6544 aux_sym_1186 n1
        (fun p => ⟨h_step_40408 p, h_step_12879 p⟩) h_step_54157 h_step_39634 h_step_7844
  have hJ1 : (1 : ℝ) ≤ s.J := aux_sym_2961.trans ((le_self_pow₀ aux_sym_2961 (by norm_num)).trans h_step_17263)
  have hj1 : j + 1 ≤ n := hjn
  have hK' : 2 * n + 49 - k + 1 = 2 * n + 50 - k := by omega
  have hpn : ∀ p : aux_sym_4191 10 s.J, ((p.1 : ℕ) : ℝ) ^ n ≤ 2 * (s.aux_decl_53 n 10 (2 * n + 49 - k) : ℝ) := fun p =>
    (aux_sym_476 p).2.2.2.trans (by
      have : (s.aux_decl_53 n 10 1 : ℝ) ≤ s.aux_decl_53 n 10 (2 * n + 49 - k) := by exact_mod_cast h_step_25276 (by omega)
      linarith only [this, (by positivity : (0 : ℝ) ≤ s.aux_decl_53 n 10 1)])
  have hsize : ∀ p : aux_sym_4191 10 s.J, 2 * ((p.1 : ℕ) : ℝ) ^ (j + 1) ≤
      2 * (s.aux_decl_53 n 10 (2 * n + 49 - k) : ℝ) ∧
      2 * (s.aux_decl_53 n 10 (2 * n + 49 - k) : ℝ) * s.J ^ 5 ≤ (s.aux_decl_53 n 10 (2 * n + 50 - k) : ℕ) ∧
      Real.log (s.aux_decl_53 n 10 (2 * n + 50 - k) : ℕ) ≤ s.J := fun p => by
    have hp1 : (1 : ℝ) ≤ (p.1 : ℕ) := by exact_mod_cast (p.1.2.one_lt).le
    refine ⟨?_, ?_, ?_⟩
    · have := (aux_sym_476 p).2.2.2
      have h2 : ((p.1 : ℕ) : ℝ) ^ (j + 1) ≤ ((p.1 : ℕ) : ℝ) ^ n := pow_le_pow_right₀ hp1 hj1
      have h3 : (s.aux_decl_53 n 10 1 : ℝ) ≤ s.aux_decl_53 n 10 (2 * n + 49 - k) := by
        exact_mod_cast h_step_25276 (by omega)
      linarith only [this, h2, h3]
    · have := h_step_25477 (2 * n + 49 - k)
      rw [hK'] at this
      calc 2 * (s.aux_decl_53 n 10 (2 * n + 49 - k) : ℝ) * s.J ^ 5 ≤
            2 * (s.aux_decl_53 n 10 (2 * n + 49 - k) : ℝ) * s.J ^ 45 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hJ1 (by norm_num)) (by positivity)
        _ ≤ _ := this
    · have hle : (s.aux_decl_53 n 10 (2 * n + 50 - k) : ℝ) ≤ (size n s 0 : ℕ) := by
        exact_mod_cast h_step_25276 (by omega)
      have hpos : (0 : ℝ) < s.aux_decl_53 n 10 (2 * n + 50 - k) := by
        exact_mod_cast (by omega : 0 < s.aux_decl_53 n 10 (2 * n + 50 - k))
      have h_step_17229 : 0 ≤ Real.log (size n s 0 : ℕ) := Real.log_nonneg (by
        exact_mod_cast le_trans (by norm_num : 1 ≤ 2) (s.aux_le_lem_3922 n 10 (3 * n + 51 - 0)))
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hadm.order
      have h_step_30278 : s.lam ≤ s.J := (le_self_pow₀ aux_sym_2961 (by norm_num)).trans h_step_17263
      calc Real.log (s.aux_decl_53 n 10 (2 * n + 50 - k) : ℕ) ≤ Real.log (size n s 0 : ℕ) :=
            Real.log_le_log hpos hle
        _ ≤ 400 * n * Real.log (size n s 0 : ℕ) :=
            le_mul_of_one_le_left h_step_17229 (by linarith only [hn1])
        _ ≤ s.J := by linarith only [aux_sym_5417, h_step_17809, h_step_30278]
  have h_step_40156 : ∀ p, AuxNs86 B.aux_sym_9640 id (b p) (j + 1) (2 * (s.aux_decl_53 n 10 (2 * n + 49 - k) : ℝ)) s.J :=
      fun p =>
    ⟨h_step_40211.1, h_step_40211, h_step_30964 p, hsize p⟩
  have h_step_6047 : ∀ p, AuxNs86 B.aux_sym_9640 id (aux_sym_2818 n a s • b p) (j + 1)
      (2 * (s.aux_decl_53 n 10 (2 * n + 49 - k) : ℝ)) s.J := fun p =>
    ⟨h_step_40211.1, h_step_40211, AuxNs5947.of_nnreal_lem_478 (h_step_30964 p) _, hsize p⟩
  have h_step_38805 := fun p (hp : ∀ E : aux_sym_1797 → ZMod ((p.1 : ℕ) ^ n), AuxNs2909 E →
      aux_sym_297 (fun ω => E ω ≠ aux_sym_4713 _ (aux_sym_1850 B.aux_sym_9640) ω) ≤ s.J⁻¹ ^ 4 / 2 →
      dist (b p) ((y₄ p).up n E) ≤ 12 * (aux_sym_5421 a s ^ k * aux_decl_401 n a s * s.lam)) =>
    h_step_28109 (aux_sym_2818 n a s) (aux_sym_476 p).1 hj1 (h_step_40156 p) (h_step_54157 p).1 (hpn p) hp
  choose Y h_step_31370 using fun p => h_step_31890 (W := (𝒮 p).W) s.aux_sym_9989 (h_step_6047 p)
  have h_step_50292 : AuxNs6603 (2 * (9 * aux_sym_5421 a s ^ k * aux_decl_401 n a s) + s.aux_sym_1530 1) fun p =>
      dist (A.auxDef_6224 p.1 (aux_sym_2818 n a s • u)) ((𝒮 p).aux_decl_62 (aux_sym_2818 n a s • b p)) ≤
        aux_sym_2818 n a s * (7 * (aux_sym_5421 a s ^ k * aux_decl_401 n a s * s.lam)) ∧
      AuxStruct325 B.aux_sym_9640 id (aux_sym_2818 n a s • b p) (j + 1) (2 * (s.aux_decl_53 n 10 (2 * n + 49 - k) : ℝ)) s.J
        (2 * aux_sym_2818 n a s * (12 * (aux_sym_5421 a s ^ k * aux_decl_401 n a s * s.lam))) :=
    h_step_43635.mono le_rfl fun p hp => ⟨by
      rw [aux_sym_279.eq_of_nnreal_lem_449, AuxNs2966.eq_of_nnreal_lem_250, aux_sym_10020.dist_eq_of_nnreal_lem]
      exact mul_le_mul_of_nonneg_left hp.1 (aux_sym_2818 n a s).2, (h_step_38805 p hp.2.2).1⟩
  obtain ⟨h_step_54149, h_step_39210⟩ := h_step_33721 (𝒮 := 𝒮) (k := 2 * n + 49 - k) (j := j + 1)
      (Q := s.aux_decl_53 n 10 (2 * n + 50 - k))
    (Z := B.aux_sym_9640) (x := id) (v := aux_sym_2818 n a s • u) (b := fun p => aux_sym_2818 n a s • b p) (Y := Y) hA hadm
        (by omega) (by omega)
    hj1 (h_step_25276 (by omega)) (hu.smul hA _) aux_sym_9071 aux_sym_9878 h_step_6047 h_step_31370 h_step_50292
  refine ⟨Y, fun p => (h_step_31370 p).1, ?_, fun V hV h_step_13759 => ?_⟩
  swap
  · rw [show 2 * n + 50 - (k + 1) = 2 * n + 49 - k by omega] at h_step_13759
    obtain ⟨w, hw, h_step_10583⟩ := h_step_39210 V hV h_step_13759
    rw [pow_succ (aux_sym_5421 a s) k]
    exact ⟨w, hw.mono aux_sym_6223 aux_sym_9923, h_step_10583.mono h_step_11793 h_step_48573⟩
  rw [pow_succ (aux_sym_5421 a s) k, Nat.add_sub_add_right]
  refine (((h_step_9341.aux_decl_400 h_step_28771).aux_decl_400 h_step_43635).aux_decl_400 h_step_54149).mono h_step_30105 fun p ⟨⟨⟨H1, H0⟩, Hc⟩, Hp⟩ =>
      ⟨?_, ?_, fun E hE => (Hp E hE).trans h_step_46777⟩
  ·
    obtain ⟨aux_sym_5937, h_step_960, h_step_19728⟩ := h_step_43195 (L := T.low p) (aux_sym_476 p).1 (aux_sym_476 p).2.2.1
        (aux_sym_476 p).2.1 h_step_36804 rfl hjn
    have h_step_36261 := (h_step_45535 (h7 p) h_step_960 (h_step_40408 p) (h_step_12879 p) (h_step_54157 p) aux_sym_9449 Hc.2.1).1 H1.1 H0.1
    have r := of_nnreal_lem_44 h_step_960.aux_sym_2841.1 s.aux_sym_9989
    have aux_sym_1954 := aux_lem_32944 h_step_25370 r.eqv (of_nnreal_lem_44 h_step_960.aux_sym_2841.2.2 _)
      (AuxNs5947.of_nnreal_lem_157 (h_step_54157 p).1 _) h_step_19728 (of_nnreal_lem_308 h_step_36261 (aux_sym_2818 n a s))
    have lm := h_step_36318 (aux_sym_476 p).1 hj1 (h_step_6047 p) (h_step_31370 p) r (h_step_960.le.1.smul s.aux_sym_9989)
      ((h_step_38805 p Hc.2.2).2.1 _ _ r.eqv (h_step_960.le.1.smul s.aux_sym_9989) aux_sym_1954)
    exact aux_lem_29936 lm (by rw [h_step_8977]; exact h_step_132)
  ·
    obtain ⟨aux_sym_2186, h_step_51167, h_step_12483, h_step_21969⟩ := h_step_5534 (L := T.high p) (i := j - k) (j := j) (aux_sym_476 p).1
        (aux_sym_476 p).2.2.1 h_step_36804
      (Nat.sub_le j k) hjn
    have h_step_15371 := H1.2.1
    rw [show j + 1 - k = j - k + 1 by omega] at h_step_15371
    have aux_sym_485 := (h_step_45535 (h7 p) h_step_51167 (h_step_40408 p) (h_step_12879 p) (h_step_54157 p) aux_sym_9449 Hc.2.1).2 h_step_15371 H0.2.1
    have hR : (0 : ℝ≥0) < aux_sym_11024 (aux_sym_3741 n a s) s.aux_sym_9989 :=
      lt_of_lt_of_le (by rw [← NNReal.coe_pos, h_step_8977]; linarith) (aux_sym_476 p).1.le.2.1
    have hcard : √(Real.log (Fintype.card (ZMod ((p.1 : ℕ) ^ (j + 1))))) ≤ aux_decl_268 s := by
      refine aux_le_lem_2920 aux_sym_9449 ?_
      rw [ZMod.card, Nat.cast_pow, Real.log_pow]
      have hp0 : 0 ≤ Real.log ((p.1 : ℕ) : ℝ) :=
          Real.log_nonneg (by exact_mod_cast (p.1.2.one_lt).le)
      have h_step_54661 : ((j + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hj1
      exact (mul_le_mul_of_nonneg_right h_step_54661 hp0).trans (aux_sym_476 p).1.aux_sym_6188.1
    have h_step_14260 : ∀ E : aux_sym_1797 → ZMod ((p.1 : ℕ) ^ (j + 1)), AuxNs2909 E →
        aux_sym_2804 (aux_sym_2818 n a s • aux_sym_2186 E) ≤ 2 * aux_sym_2818 n a s * s.aux_sym_9989 * aux_decl_268 s := fun E hE => by
      rw [aux_eq_lem_14871, h_step_8977]
      have h1 := log_card_le_of_nnreal_lem_6 hR h_step_51167.aux_sym_2841.2.2 h_step_51167.le.2.2 hE
      have h2 : (aux_sym_11024 (aux_sym_3741 n a s) s.aux_sym_9989 : ℝ) ≤ 2 * s.lam := by
        rw [← h_step_8977]; exact_mod_cast (aux_sym_476 p).1.le.2.2
      have h3 : aux_sym_2804 (aux_sym_2186 E) ≤ 2 * s.lam * aux_decl_268 s :=
        h1.trans (mul_le_mul h2 hcard (Real.sqrt_nonneg _) (by linarith))
      calc (aux_sym_2818 n a s : ℝ) * aux_sym_2804 (aux_sym_2186 E) ≤ aux_sym_2818 n a s * (2 * s.lam * aux_decl_268 s) :=
            mul_le_mul_of_nonneg_left h3 (aux_sym_2818 n a s).2
        _ = _ := by ring
    have h_step_44521 := h_step_5760 (aux_sym_476 p).1 hj1 (h_step_6047 p) (h_step_31370 p) (of_nnreal_lem_44 h_step_51167.aux_sym_2841.2.2 _) h_step_36804 h_step_14260 h_step_12483
      ((h_step_38805 p Hc.2.2).2.2 aux_sym_2186 _ aux_sym_485) Hp
    have hz : AuxStruct273 (aux_decl_293 (T.high p) (j - k) (j + 1)) := by
      rcases Nat.eq_zero_or_pos (j - k) with h | h
      · rw [h]
        exact ((T.high p).good (j + 1)).aux_sym_2841
      · obtain ⟨i, hi⟩ : ∃ i, j - k = i + 1 := ⟨j - k - 1, by omega⟩
        rw [hi]
        exact (h_step_5534 (L := T.high p) (i := i) (j := j) (aux_sym_476 p).1 (aux_sym_476 p).2.2.1 h_step_36804
            (by omega) hjn).choose_spec.1.aux_sym_2841.1
    have aux_sym_3485 := aux_lem_16036 h_step_25370 (h_step_31370 p).1 h_step_12483 (AuxNs5947.of_nnreal_lem_157 hz.eqv _) h_step_44521 h_step_21969
    exact aux_lem_29936 aux_sym_3485 (by rw [h_step_8977]; exact h_step_15870)

end aux_sym_5167.E.AuxNs6906
