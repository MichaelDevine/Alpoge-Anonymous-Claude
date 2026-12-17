module

public import Proofs.Measure.MeasureZmodLog8
public import Proofs.Measure.MeasureExpLogDefs
public import Proofs.Measure.MeasureZmodPrime118
public import Proofs.Measure.MeasurableMeasureIntegrable69
public import Proofs.Measure.MeasureZmodLog16
public import Proofs.Measure.MeasureNnrealLe5
public import Proofs.Measure.MeasureZmodNnreal6
public import Proofs.Measure.MeasureZmodFilterLe36
public import Proofs.Measure.MeasureMatrixZmodEq16
public import Proofs.Measure.MeasureFilterNnrealLe9
public import Proofs.Measure.MeasureDistSqrt2
public import Proofs.Measure.MeasureZmodDistDefs

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace aux_sym_10207.AuxNs200.AuxNs1422.MeasureZmodNs35
open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207

theorem of_zmod_dist_lem_7 {w : aux_sym_9833.AuxNs1686} {P : Nat.Primes} {σ : Type} [Fintype σ] [DecidableEq σ] {n : ℕ}
    {x y y' : (aux_sym_1797 → σ → ZMod ((P : ℕ) ^ n)) → (w.core P).W'.M.F} {δ d : ℝ} (hxy : distDef_23 δ x y)
    (hd : ∀ E, AuxNs2909 E → dist (y E) (y' E) ≤ d) : distDef_23 (δ + 2 * d) x y' := by
  intro E E' hE
  have hy := hd E' hE.snd
  have h1 := hxy E E' hE
  have a1 : dist (x (fun ω => E ω + E' ω) ⊞₂ y' E') (x (fun ω => E ω + E' ω) ⊞₂ y E') ≤ d := by
    have := dist_lem_19 (x (fun ω => E ω + E' ω)) (y' E') (x (fun ω => E ω + E' ω)) (y E')
    rw [dist_self, zero_add] at this
    exact this.trans (by rw [dist_comm]; exact hy)
  have a3 : dist (x E ⊞₂ y E') (x E ⊞₂ y' E') ≤ d := by
    have := dist_lem_19 (x E) (y E') (x E) (y' E')
    rw [dist_self, zero_add] at this
    exact this.trans hy
  linarith [dist_triangle4 (x (fun ω => E ω + E' ω) ⊞₂ y' E') (x (fun ω => E ω + E' ω) ⊞₂ y E')
    (x E ⊞₂ y E') (x E ⊞₂ y' E')]

theorem of_zmod_lem_26 {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ}
    [∀ α, NeZero (q α)] {τ' e e' : ℝ} {y : AuxStruct302 w (∀ α, ZMod (q α))}
    {yp : ∀ P : Nat.Primes, (aux_sym_1797 → σ → ZMod ((P : ℕ) ^ sc.n)) → (w.core P).W'.M.F}
    (h : aux_sym_142.auxDef_258 sc τ' y yp e) (he : e ≤ e') : aux_sym_142.auxDef_258 sc τ' y yp e' :=
  fun X hX => aux_sym_9833.AuxNs26.AuxNs6603.mono _ (h X hX) he fun _ _ hP E hE hτ => (hP E hE hτ).trans he

theorem aux_lem_19816 {w : aux_sym_9833.AuxNs1686} {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act : Γ → Δ → Γ}
    {ξ : AuxStruct302 w Γ} {y : AuxStruct302 w Δ} {δ : ℝ} (h : Le act ξ (AuxStruct302.smul 1 y) δ) : Le act ξ y δ := by
  refine ⟨h.1, fun A X h_step_34477 => ?_⟩
  have e : (AuxStruct302.smul 1 y).Y X = y.Y X := one_smul _ _
  have := h.2 A X h_step_34477
  rwa [e] at this

end aux_sym_10207.AuxNs200.AuxNs1422.MeasureZmodNs35

namespace aux_sym_10207.AuxNs200.AuxNs1422
open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.AuxNs829 aux_sym_10207.AuxNs200 aux_sym_10207.aux_sym_86.AuxNs4733

theorem aux_sym_1373 : ∃ c : ℕ, ∃ C : ℝ, ∀ {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {k₀ : ℤ} {Θ z lo U h_step_38513 US zc : ℝ} {aux_sym_3342 Q Q₂ : ℕ} [NeZero aux_sym_3342] [NeZero Q] [NeZero Q₂],
    aux_sym_25 h η β r k₀ → AuxNs1240 c Θ w sc h η β r Φ k₀ z lo U h_step_38513 US zc 0 0 0 0 0 → AuxNs6424 β r sc h_step_38513 US aux_sym_3342 Q →
    h * sc.T ^ 2 * Q₂ ≤ Q → zc ≤ Real.log Q₂ → h_step_38513 ≤ Real.log Q₂ → Real.log Q₂ ≤ US →
    10 * sc.Y ^ sc.n * sc.T ^ 2 ≤ sc.τ * Q₂ →
    ∀ (aux_sym_2506 : ∀ x : aux_sym_4585 Φ β r, w.AuxNs3805 sc aux_sym_3342 (aux_sym_8570 h η β r k₀ (x.1.2 : ℕ) (x.2 : ℕ)))
      (J₂ : ∀ x : aux_sym_4585 Φ β r, w.AuxNs3805 sc Q₂ ((auxDef_1082 (β := β) h η k₀ x).aux_sym_3831 h η)) (α : Φ × Fin (r + 1)),
      Le zmodDef_292 (aux_sym_7739 h η β r k₀ Q aux_sym_2506 α) (AuxStruct302.aux_decl_151 fun b : Unit × Fin (aux_sym_637 β r + 1) => (J₂ (α, b.2)).toAuxStruct96.toAuxStruct302)
        (C * aux_sym_7357.aux_decl_302 sc 6 + C * η * Real.sqrt (r * Θ * (aux_sym_637 β r + 1))) := by
  obtain ⟨cS, hS⟩ := aux_sym_10207.AuxNs200.MeasureNnrealNs4.aux_sym_244
  obtain ⟨cF, hF⟩ := nnreal_mem_lem_2
  obtain ⟨aux_sym_10075, h_step_37502⟩ := MeasurableMeasureNs52.zmod_dist_le_lem_18
  obtain ⟨aux_sym_519, hB⟩ := aux_exists_lem_525
  refine ⟨max 1000 (max cS (max cF (max aux_sym_10075 aux_sym_519))), 100, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_step_38513 US zc aux_sym_3342 Q Q₂ _ _ _ hN hR hSd hQ₂ h_step_18139 h_step_47601 h_step_375 hY aux_sym_2506 J₂ α
  have hRS := hR.mono ((le_max_left cS _).trans (le_max_right 1000 _))
  have h_step_47733 := hR.mono (((le_max_left cF _).trans (le_max_right cS _)).trans (le_max_right 1000 _))
  have hRT := hR.mono ((((le_max_left aux_sym_10075 aux_sym_519).trans (le_max_right cF _)).trans (le_max_right cS _)).trans
    (le_max_right 1000 _))
  have h_step_30675 := hR.mono ((((le_max_right aux_sym_10075 aux_sym_519).trans (le_max_right cF _)).trans (le_max_right cS _)).trans
    (le_max_right 1000 _))
  obtain ⟨h_step_7438, h_step_25288⟩ := hB hN h_step_30675 hSd aux_sym_2506 α
  obtain ⟨-, -, -, -, h_step_14040, h_step_7494, -, h_step_18935⟩ := hS hN hRS.env hRS.fld_2346 hRS.fld_472
  obtain ⟨h_step_31429, -, -, h_step_31031, -⟩ := hSd
  have aux_sym_9897 : aux_sym_7357.auxDef_12108 sc := hR.env.aux_sym_4140
  have aux_sym_4786 : 0 < sc.T := lt_of_lt_of_le (by positivity) aux_sym_9897.1
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) aux_sym_9897.1
  obtain ⟨aux_sym_1800, h_step_46001, h_step_1258, -, -, -⟩ := aux_le_lem_1936 aux_sym_9897
  have h_step_40939 : aux_sym_7357.aux_decl_302 sc 7 ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos aux_sym_9572 (by norm_num)
  have h_step_24773 : 0 ≤ aux_sym_7357.aux_decl_302 sc 6 := Real.rpow_nonneg aux_sym_4786.le _
  have h_step_51316 : (1 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := Real.one_le_rpow aux_sym_9572 (by norm_num)
  have h_step_43739 : aux_sym_7357.aux_decl_302 sc 5 ≤ aux_sym_7357.aux_decl_302 sc 6 / 200 := le_trans (le_mul_of_one_le_left h_step_18935 h_step_51316) aux_sym_1800
  have h_step_12721 : 1 / sc.T ≤ aux_sym_7357.aux_decl_302 sc 5 := by
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
  have h_step_17208 : (0 : ℝ) < Q := Nat.cast_pos.mpr (NeZero.pos Q)
  have h_step_11263 : (0 : ℝ) < Q₂ := Nat.cast_pos.mpr (NeZero.pos Q₂)
  have hr1 : (1 : ℝ) ≤ (aux_sym_637 β r : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (aux_sym_637 β r)]
  have h_step_40299 : (Q : ℝ) ≤ aux_sym_3342 := by
    refine le_trans ?_ h_step_31429
    have h4 : (1 : ℝ) ≤ 4 ^ aux_sym_637 β r := one_le_pow₀ (by norm_num)
    have h_step_53901 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ aux_sym_9572
    have h1 : (1 : ℝ) ≤ 4 ^ aux_sym_637 β r * ((aux_sym_637 β r : ℝ) + 1) * sc.T ^ 10 := by
      have := mul_le_mul h4 hr1 zero_le_one (by linarith)
      have := mul_le_mul this h_step_53901 zero_le_one (by linarith)
      linarith
    calc (Q : ℝ) = 1 * Q := (one_mul _).symm
      _ ≤ 4 ^ aux_sym_637 β r * ((aux_sym_637 β r : ℝ) + 1) * sc.T ^ 10 * Q := mul_le_mul_of_nonneg_right h1 h_step_17208.le
  have h_step_9732 : 0 ≤ Real.log aux_sym_3342 := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne aux_sym_3342))
  have h_step_6634 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have := Real.log_le_log h_step_17208 h_step_40299
    linarith
  have h_step_44939 : Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ) := h_step_375.trans hR.fld_2164
  have h_step_23329 : sc.T ≤ sc.T ^ 2 := by
    calc sc.T = sc.T * 1 := (mul_one _).symm
      _ ≤ sc.T * sc.T := mul_le_mul_of_nonneg_left aux_sym_9572 aux_sym_4786.le
      _ = sc.T ^ 2 := (sq _).symm
  have h_step_55934 : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q₂ := by
    rcases le_or_gt 0 (sc.Y ^ sc.n) with hy | hy
    · exact le_trans (mul_le_mul_of_nonneg_left h_step_23329 (mul_nonneg (by norm_num) hy)) hY
    · have h0 : 10 * sc.Y ^ sc.n * sc.T ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) aux_sym_4786.le
      exact h0.trans (mul_pos sc.aux_sym_3445 h_step_11263).le
  have hnm : (Fintype.card (Unit × Fin (aux_sym_637 β r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have hr : (1 : ℝ) ≤ r := by exact_mod_cast hN.fld_2639
    have := h_step_14040
    have hi : (0 : ℝ) ≤ (((aux_sym_3513 β r : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
    have h_step_27763 : ((2 * r : ℝ≥0) : ℝ) = 2 * (r : ℝ) := by push_cast; ring
    rw [h_step_27763] at this
    simp only [Fintype.card_prod, Fintype.card_unit, Fintype.card_fin, one_mul, Nat.cast_add, Nat.cast_one]
    linarith
  obtain ⟨hyS, hyR⟩ := of_log_nnreal_lem_2 aux_sym_9897 Q₂ 1 (by rw [NNReal.coe_one]; exact h_step_51316)
    (a' := fun b : Unit × Fin (aux_sym_637 β r + 1) => (auxDef_1082 (β := β) h η k₀ (α, b.2)).aux_sym_3831 h η)
    (fun b => (J₂ (α, b.2)).aux_sym_3831) (fun b => (J₂ (α, b.2)).le_one) (fun b => J₂ (α, b.2)) hnm h_step_55934
    (fun _ => h_step_44939)
  have hε : 11 * aux_sym_7357.aux_decl_302 sc 6 ≤ 1 / 10 := by linarith
  have h_step_6475 : 0 ≤ 4 * aux_sym_7357.aux_decl_302 sc 5 := by linarith
  have h_step_6791 : 4 * aux_sym_7357.aux_decl_302 sc 5 ≤ 1 := by linarith
  have h_step_2159 := AuxNs207.aux_lem_32701 hyR le_rfl le_rfl (show 1 / sc.T ≤ 4 * aux_sym_7357.aux_decl_302 sc 5 by linarith)
  have h_step_22319 := MeasureZmodNs35.of_zmod_lem_26 hyS (show aux_sym_7357.aux_decl_302 sc 6 ≤ 11 * aux_sym_7357.aux_decl_302 sc 6 by linarith)
  have hτ : 0 < sc.τ / sc.T := div_pos sc.aux_sym_3445 aux_sym_4786
  have h_step_52148 : sc.τ / sc.T ≤ sc.τ := div_le_self sc.aux_sym_3445.le aux_sym_9572
  have hq : ∀ _ : Unit × Fin (aux_sym_637 β r + 1), 10 * sc.Y ^ sc.n ≤ sc.τ / sc.T * Q₂ := fun _ => by
    rw [div_mul_eq_mul_div, le_div_iff₀ aux_sym_4786]
    exact h_step_55934
  have h_step_23650 : (1 : ℝ) ≤ h := le_trans (one_le_pow₀ aux_sym_9572) hR.env.aux_sym_10381
  have hQ' : ∀ _ : Unit × Fin (aux_sym_637 β r + 1), (Q₂ : ℝ) ≤ sc.τ / sc.T * Q := fun _ => by
    rw [div_mul_eq_mul_div, le_div_iff₀ aux_sym_4786]
    have aux_sym_8602 : 0 < h := by linarith
    have h_step_55097 : h⁻¹ * Q ≤ sc.τ * Q := mul_le_mul_of_nonneg_right hR.env.fld_2017 h_step_17208.le
    have h2 : sc.T ^ 2 * Q₂ ≤ h⁻¹ * Q := by
      rw [le_inv_mul_iff₀ aux_sym_8602]
      linarith
    have h3 := mul_le_mul_of_nonneg_left h_step_23329 h_step_11263.le
    linarith
  have aux_sym_4939 : (1 : ℝ) ≤ sc.G := aux_sym_9572.trans sc.aux_sym_10381
  have hΛ : sc.G ^ 1000 ≤ sc.ω.Λ :=
    le_trans (pow_le_pow_right₀ aux_sym_4939 (le_max_left 1000 _)) hR.env.fld_2092
  have h_step_45840 : ∀ P : Nat.Primes, Eqv fun E : aux_sym_1797 → Unit × Fin (aux_sym_637 β r + 1) → ZMod ((P : ℕ) ^ sc.n) =>
      zmodNnrealFinsetDef_2 h η β r k₀ w sc.n (α.2 : ℕ) P E := fun P =>
    MeasureZmodNs29.zmod_finset_of_nnreal_lem_2 (w := w) P sc.n auxDef_8627 (fun v => some (auxDef_8627 v)) (aux_sym_8043 h β r)
      (fun _ => (aux_sym_3513 β r : ℝ≥0)⁻¹) (fun _ => (2 * r : ℝ≥0)) (fun _ b => aux_sym_8570 h η β r k₀ (α.2 : ℕ) (b.2 : ℕ))
      (fun _ b => (aux_sym_2506 (α, b.2)).aux_sym_3831) _ (0, 1)
  have h_step_40408 := fun P : Nat.Primes => MeasureZmodNs29.zmod_of_nnreal_lem_17 (w := w) P sc.n
    (fun b : Unit × Fin (aux_sym_637 β r + 1) => (auxDef_1082 (β := β) h η k₀ (α, b.2)).aux_sym_3831 h η)
    (fun b => (J₂ (α, b.2)).aux_sym_3831) 1 (some 0)
  have hD : sc.ω.AuxNs6603 (1 / 4) fun P => distDef_23 (aux_sym_7357.aux_decl_302 sc 1 + 2 * (10 * η * Real.sqrt (r * Θ * (aux_sym_637 β r + 1))))
      (fun E : aux_sym_1797 → Unit × Fin (aux_sym_637 β r + 1) → ZMod ((P : ℕ) ^ sc.n) => zmodNnrealFinsetDef_2 h η β r k₀ w sc.n (α.2 : ℕ) P E)
      (fun E => (1 : ℝ≥0) • aux_sym_86.aux_sym_8110 (w := w) P sc.n
        (fun φ l => (auxDef_1082 (β := β) h η k₀ (α, l)).aux_sym_3831 h η) E (some 0)) := by
    refine aux_sym_9833.AuxNs26.AuxNs6603.mono _ (aux_sym_9833.AuxNs26.aux_lem_2689 _ fun P hP => ?_) (by norm_num) fun _ _ hQ => hQ
    refine MeasureZmodNs35.of_zmod_dist_lem_7 (hF hN h_step_47733 P hP (α.2 : ℕ)).1 fun E hE => ?_
    rw [one_smul]
    exact h_step_37502 hN hRT P hP (α.2 : ℕ) E hE
  have h_step_36575 := aux_sym_142.of_zmod_log_lem_8 aux_sym_9897 hτ h_step_52148 hnm hq (fun _ => h_step_44939) hQ' (fun _ => h_step_6634) hΛ hε h_step_6475 h_step_6791
    h_step_25288 h_step_2159 h_step_45840 h_step_40408 h_step_7438 h_step_22319 hD
  refine AuxNs207.aux_lem_29511 (MeasureZmodNs35.aux_lem_19816 h_step_36575) ?_
  have hS0 : 0 ≤ η * Real.sqrt (r * Θ * (aux_sym_637 β r + 1)) := mul_nonneg hN.fld_2681.le (Real.sqrt_nonneg _)
  linarith

end aux_sym_10207.AuxNs200.AuxNs1422
