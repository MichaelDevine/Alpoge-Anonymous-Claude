import Proofs.Metric.DistExpNnreal
import Proofs.Measure.MeasurableMeasureExp5

open scoped NNReal
noncomputable section
namespace aux_sym_4781.AuxStruct286
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020

section
variable {A : aux_sym_279} {q : Nat.Primes} {σ : Type} [Fintype σ] {Z : σ → aux_sym_4781.auxDef_3536} {pt : A.X q}

theorem aux_lem_19139 : AuxNs1235 Z pt id 0 0 :=
  ⟨1, (by simp [aux_sym_4781.auxDef_8549, aux_sym_1256.aux_sym_297] : auxDef_8549 Z Z 0), by simp⟩

theorem AuxNs1235.mono {φ : (σ → ℤ) → σ → ℤ} {p δ p' δ' : ℝ}
    (hφ : AuxNs1235 Z pt φ p δ) (hp : p ≤ p') (hδ : δ ≤ δ') : AuxNs1235 Z pt φ p' δ' :=
  let ⟨g, hg, hd⟩ := hφ
  ⟨g, hg.trans hp, hd.trans hδ⟩

theorem AuxNs1235.comp (aux_sym_5944 : ∀ α, Loc (Z α)) {φ φ' : (σ → ℤ) → σ → ℤ} {p δ p' δ' : ℝ}
    (hφ : AuxNs1235 Z pt φ p δ) (hφ' : AuxNs1235 Z pt φ' p' δ') :
    AuxNs1235 Z pt (φ' ∘ φ) (p + p') (δ + δ') := by
  obtain ⟨g, hg, hd⟩ := hφ
  obtain ⟨g', hg', hd'⟩ := hφ'
  refine ⟨g * g', ?_, ?_⟩
  · have hloc : ∀ β, Loc (aux_sym_10771 φ' Z β) := fun β =>
      (aux_sym_1256.Loc.aux_decl_151 aux_sym_5944).comp fun v => φ' v β
    rw [aux_lem_6764, add_comm]
    exact aux_lem_17291 _ _ _ _ _ (aux_lem_17776 _ _ _ g (fun α => (aux_sym_5944 α).aux_decl_574 g') hloc hg')
      (aux_lem_16210 _ _ _ hg fun β v => φ' v β)
  · calc dist ((g * g') • pt) pt ≤ dist (g • g' • pt) (g • pt) + dist (g • pt) pt := by
          rw [mul_smul]; exact dist_triangle _ _ _
      _ ≤ δ + δ' := by rw [_root_.dist_smul]; linarith

theorem AuxNs1235.aux_sym_4025 {φ : (σ → ℤ) → σ → ℤ} {p δ : ℝ} (aux_sym_2431 : A.X q)
    (hφ : AuxNs1235 Z pt φ p δ) : AuxNs1235 Z aux_sym_2431 φ p (δ + 2 * dist pt aux_sym_2431) := by
  obtain ⟨g, hg, hd⟩ := hφ
  refine ⟨g, hg, ?_⟩
  calc dist (g • aux_sym_2431) aux_sym_2431 ≤ dist (g • aux_sym_2431) (g • pt) + dist (g • pt) pt + dist pt aux_sym_2431 :=
        dist_triangle4 _ _ _ _
    _ ≤ δ + 2 * dist pt aux_sym_2431 := by rw [_root_.dist_smul, dist_comm aux_sym_2431]; linarith

end

section
variable {A : aux_sym_279}

private theorem dist_nnreal_le_lem_20 (q : Nat.Primes) (m : ℕ) (x y : A.M.F) :
    dist ((A.pl q).aux_sym_344 ((m : ℝ≥0) • x)) ((A.pl q).aux_sym_344 ((m : ℝ≥0) • y)) ≤ m * dist x y := by
  refine ((A.pl q).dist_nnreal_eq_zero_lem _ _).1.trans ?_
  rw [aux_sym_6440.eq_of_nnreal_lem_268, aux_sym_6440.eq_of_nnreal_lem_268, aux_sym_10020.dist_eq_of_nnreal_lem, NNReal.coe_natCast]
  exact mul_le_mul_of_nonneg_left (aux_sym_6440.dist_le_lem_184 (A.pl q).aux_sym_1852 x y) (Nat.cast_nonneg m)

private theorem dist_nnreal_le_lem_15 {k : ℕ} (hk : 1 ≤ k) {e : ℝ} (he : 1 ≤ e) {x z : A.M.F}
    (h : dist ((k : ℝ≥0) • x) z ≤ k * e + k * (2 * e) + 1) :
    dist x ((k : ℝ≥0)⁻¹ • z) ≤ 4 * e := by
  have hk' : (k : ℝ≥0) ≠ 0 := by positivity
  have aux_sym_6640 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  conv_lhs => rw [← one_smul ℝ≥0 x, ← inv_mul_cancel₀ hk', mul_smul]
  rw [aux_sym_10020.dist_eq_of_nnreal_lem, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_le_iff₀ (by linarith)]
  nlinarith [mul_le_mul aux_sym_6640 he zero_le_one (by linarith : (0 : ℝ) ≤ k)]

end

namespace AuxNs3387
variable {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} {K : AuxNs3387 d n}

theorem AuxNs1447.log_nnreal_le_lem_31 (h : K.AuxNs1447) {σ : Type} [Fintype σ]
    [DecidableEq σ] {Z : σ → aux_sym_4781.auxDef_3536} {z : σ → ℝ} {α γ : σ} {a : σ × Fin n → ℝ≥0}
    {y : A.M.F}
    (hc : K.NnrealCardSumStruct Z z α γ a y) :
    K.level.AuxNs6862 K.μ fun q => ∀ m : ℕ, m * Real.log (q : ℕ) + z γ + K.aux_sym_6269 ≤ z α →
      m * Real.log (q : ℕ) ≤ K.J → AuxNs1235 (A := A) (q := q) Z
        ((A.pl q).aux_sym_344 ((m : ℝ≥0) • y)) (fun v => Function.update v α (v α + ((q : ℕ) : ℤ) ^ m * v γ))
        (K.π / (K.Q : ℝ) ^ 20) (m * K.auxDef_10380 59) := by
  have hb := h.aux_sym_3841
  obtain ⟨f, hf, B, hB, aux_sym_5024⟩ := h.aux_sym_5227 Z z α γ a y hc
  refine ⟨B, hB, fun q hqW h_step_40234 m aux_sym_3898 aux_sym_5952 => ?_⟩
  have aux_sym_5024 := aux_sym_5024 q hqW h_step_40234 m
  have hq : (1 : ℝ) < ((q : ℕ) : ℝ) := by exact_mod_cast q.2.one_lt
  have h_step_28394 : (((q : ℕ) ^ m : ℕ) : ℝ) = Real.exp (m * Real.log (q : ℕ)) := by
    rw [Real.exp_nat_mul, Real.exp_log (by linarith), Nat.cast_pow]
  set u : ℕ := (q : ℕ) ^ m with hu
  have h_step_41736 : 2 * |((u : ℤ) : ℝ)| * Real.exp (z γ - z α) ≤ K.π / (K.Q : ℝ) ^ 20 := by
    have h1 : |((u : ℤ) : ℝ)| * Real.exp (z γ - z α) ≤ Real.exp (-K.aux_sym_6269) := by
      rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _), h_step_28394, ← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
    have h2 : Real.exp (-K.aux_sym_6269) ≤ K.π / (K.Q : ℝ) ^ 60 := by
      rw [le_div_iff₀ (hb.aux_lt_lem_170 60), mul_comm]
      exact hb.aux_sym_10912.2.1
    have h3 := hb.aux_le_lem_4366 hb.aux_sym_10912.1.le (show 20 < 60 by norm_num)
    have h4 : 0 ≤ K.π / (K.Q : ℝ) ^ 60 := div_nonneg hb.aux_sym_10912.1.le (hb.aux_lt_lem_170 60).le
    rw [mul_assoc]
    linarith
  obtain ⟨g, hg⟩ := aux_lem_14507 Z (auxDef_9074 Z α γ 1 (u : ℤ))
    z 0 _ hc.aux_sym_662
    (aux_lem_29931 Z z 0 hc.aux_sym_662 α γ hc.ne (u : ℤ))
  have aux_sym_5603 : aux_sym_4781.auxDef_8549 (auxDef_14037 g Z) (auxDef_9074 Z α γ 1 (u : ℤ)) (K.π / (K.Q : ℝ) ^ 20) :=
    le_trans hg (by linarith)
  have h_step_17971 : aux_sym_4781.auxDef_8549 (auxDef_14037 g Z) (auxDef_9074 Z α γ 1 (u : ℤ)) K.π :=
    le_trans aux_sym_5603 (div_le_self hb.aux_sym_10912.1.le (hb.aux_le_lem_4665 20))
  have happ : aux_sym_10771 (fun v => Function.update v α (v α + ((q : ℕ) : ℤ) ^ m * v γ)) Z =
      auxDef_9074 Z α γ 1 (u : ℤ) := by
    funext β ω
    by_cases hβ : β = α
    · subst hβ
      simp [aux_sym_10771, auxDef_9074, hu]
    · simp [aux_sym_10771, auxDef_9074, hβ]
  refine ⟨g, happ ▸ aux_sym_5603, ?_⟩
  have aux_sym_6640 : 1 ≤ K.k := le_trans (by norm_num) hb.nodes.1
  have he1 : 1 ≤ K.auxDef_10380 60 := hb.aux_le_lem_8925 le_rfl
  have aux_sym_10797 := of_card_lem_104 hb (Z' := auxDef_9074 Z α γ 1 (u : ℤ)) g hc.aux_sym_662 hc.aux_sym_7269 hc.card
  have hcc : 1 + 2 ≤ K.Q ^ 59 :=
    le_trans (by norm_num) (hb.aux_le_lem_8804 (show 0 < 59 by norm_num))
  have hy := AuxNs6121.nnreal_lem_8 hb hc.aux_sym_5339 hc.rep
  have h_step_25113 : auxDef_9074 Z α γ 1 ((0 : ℕ) : ℤ) = Z := by simp [auxDef_9074]
  have h0 := hf 0 (by simpa using (Real.exp_pos K.J).le)
  rw [h_step_25113] at h0
  have d0 := AuxNs6121.dist_eq_zero_of_nnreal_lem_4 hb aux_sym_10797.2.1 hy h0 (by norm_num) (by norm_num) hcc
  have aux_sym_2105 : dist y ((K.k : ℝ≥0)⁻¹ • f 0) ≤ 4 * K.auxDef_10380 60 :=
    dist_nnreal_le_lem_15 aux_sym_6640 he1 ((le_abs_self _).trans (by simpa [d0.2.2.2.2] using d0.1))
  have hgy : K.AuxNs6121 (auxDef_9074 Z α γ 1 (u : ℤ)) ((K.k : ℝ≥0) • a) (g • ((K.k : ℝ≥0) • y))
      (K.k * K.auxDef_10380 60) 99 1 :=
    AuxNs6121.aux_lem_20695 hb h_step_17971 (AuxNs6121.smul hb g hc.aux_sym_662.1 hy)
  have hU := hf u (by rw [h_step_28394]; exact Real.exp_le_exp.2 aux_sym_5952)
  have d1 := AuxNs6121.dist_eq_zero_of_nnreal_lem_4 hb (aux_sym_10797.2.2 h_step_17971) hgy hU (by norm_num) (by norm_num) hcc
  have hcomm : g • ((K.k : ℝ≥0) • y) = (K.k : ℝ≥0) • (g • y) := A.eq_of_nnreal_lem_290 g _ y
  have A1 : dist (g • y) ((K.k : ℝ≥0)⁻¹ • f u) ≤ 4 * K.auxDef_10380 60 :=
    dist_nnreal_le_lem_15 aux_sym_6640 he1 (hcomm ▸ (le_abs_self _).trans (by simpa [d1.2.2.2.2] using d1.1))
  have h_step_13830 : g • (A.pl q).aux_sym_344 ((m : ℝ≥0) • y) = (A.pl q).aux_sym_344 ((m : ℝ≥0) • (g • y)) := by
    rw [← (A.aux_eq_lem_8588 q g ((m : ℝ≥0) • y) 0 ((A.pl q).aux_sym_344 0)).1]
    exact congrArg _ (A.eq_of_nnreal_lem_290 g _ y)
  have e1 := (dist_nnreal_le_lem_20 q m (g • y) ((K.k : ℝ≥0)⁻¹ • f u)).trans
    (mul_le_mul_of_nonneg_left A1 (Nat.cast_nonneg m))
  have aux_sym_7858 := (dist_nnreal_le_lem_20 q m y ((K.k : ℝ≥0)⁻¹ • f 0)).trans
    (mul_le_mul_of_nonneg_left aux_sym_2105 (Nat.cast_nonneg m))
  rw [dist_comm] at aux_sym_7858 aux_sym_5024
  have h_step_34948 := mul_le_mul_of_nonneg_left (hb.aux_le_lem_731 (show 59 < 60 by norm_num))
    (Nat.cast_nonneg (α := ℝ) m)
  have h_step_2717 : 0 ≤ (m : ℝ) * K.auxDef_10380 60 :=
    mul_nonneg (Nat.cast_nonneg m) (hb.aux_lt_lem_1327 60).le
  rw [h_step_13830]
  calc _ ≤ _ := dist_triangle4 _ ((A.pl q).aux_sym_344 ((m : ℝ≥0) • (K.k : ℝ≥0)⁻¹ • f u))
        ((A.pl q).aux_sym_344 ((m : ℝ≥0) • (K.k : ℝ≥0)⁻¹ • f 0)) _
    _ ≤ m * (4 * K.auxDef_10380 60) + m * K.auxDef_10380 60 + m * (4 * K.auxDef_10380 60) := by gcongr
    _ ≤ m * K.auxDef_10380 59 := by linarith

end AuxNs3387

end aux_sym_4781.AuxStruct286
