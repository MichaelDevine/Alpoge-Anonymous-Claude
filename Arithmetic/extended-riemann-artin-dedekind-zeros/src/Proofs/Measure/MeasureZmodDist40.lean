module

public import Proofs.Measure.MeasureZmodExp8
public import Proofs.Measure.MeasureMatrixDetEqZero5
public import Proofs.Measure.MeasureDistLogLe9
public import Proofs.Metric.ZmodDistLogEq2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.aux_sym_5838.AuxNs4733

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207

variable {w : aux_sym_9833.AuxNs1686}

theorem log_lem_25 (ω : AuxNs26) {x y : w.A.M.F} {R R' B B' e e' S : ℝ} (hS : 100 ≤ S) (hR : R ≤ S)
    (hR' : R' ≤ S) (hB : B ≤ S) (hB' : B' ≤ S) (hΛ : S ^ 10 ≤ ω.Λ) (hx : w.aux_sym_49 x R B e)
    (hy : w.aux_sym_49 y R' B' e') :
    w.aux_sym_49 (x ⊞₂ y) (R + R' + 1 / S) (B + B' + 10 ^ 4 * (R + R' + 1) * Real.log S) (e + e' + 1 / S) := by
  obtain ⟨u, hu, hdu⟩ := hx
  obtain ⟨v, aux_sym_6589, h_step_37899⟩ := hy
  have hS0 : 0 < S := by linarith
  obtain ⟨z, hz, h_step_24935, -⟩ := dist_log_le_lem_26 w.aux_sym_8186 ω hS le_rfl (by rw [div_le_one hS0]; linarith)
    hR hR' hB hB' hΛ hu aux_sym_6589
  refine ⟨z, hz, ?_⟩
  calc dist z (x ⊞₂ y) ≤ dist z (u ⊞₂ v) + dist (u ⊞₂ v) (x ⊞₂ y) := dist_triangle _ _ _
    _ ≤ 1 / S + (dist u x + dist v y) := add_le_add h_step_24935 (dist_lem_19 _ _ _ _)
    _ ≤ e + e' + 1 / S := by linarith

private theorem aux_le_lem_4123 {T : ℝ} (hT : 100 ≤ T) : aux_sym_406 (2 * (3 * (T ^ 4)⁻¹)) T ≤ T⁻¹ / 2 := by
  have aux_sym_4786 : 0 < T := by linarith
  unfold aux_sym_406
  have r : (2 * (3 * (T ^ 4)⁻¹)) ^ ((3 : ℝ) / 4) ≤ 6 * (T ^ 3)⁻¹ := by
    rw [show 2 * (3 * (T ^ 4)⁻¹) = 6 * (T ^ 4)⁻¹ by ring, Real.mul_rpow (by norm_num) (by positivity)]
    have e1 : (6 : ℝ) ^ ((3 : ℝ) / 4) ≤ 6 := by
      calc (6 : ℝ) ^ ((3 : ℝ) / 4) ≤ 6 ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 6 := Real.rpow_one 6
    have e2 : ((T ^ 4)⁻¹) ^ ((3 : ℝ) / 4) = (T ^ 3)⁻¹ := by
      rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast T 4, ← Real.rpow_mul aux_sym_4786.le]
      norm_num
    rw [e2]; exact mul_le_mul_of_nonneg_right e1 (by positivity)
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have aux_sym_7858 : 2 * (3 * (T ^ 4)⁻¹) * T = 6 * (T ^ 3)⁻¹ := by field_simp; ring
  have aux_sym_755 : (T⁻¹ / 2) ^ 2 = (T ^ 3)⁻¹ * (T / 4) := by field_simp; ring
  rw [aux_sym_7858, aux_sym_755]
  have h3 : 0 < (T ^ 3)⁻¹ := by positivity
  have h4 := mul_le_mul_of_nonneg_left (show (24 : ℝ) ≤ T / 4 by linarith) h3.le
  linarith

theorem zmod_dist_le_of_nnreal_lem_8 {sc : AuxStruct286} (he : sc.e ≤ (sc.T ^ 2)⁻¹) {h_step_24266 h_step_1566 : ℕ} [NeZero h_step_24266] [NeZero h_step_1566]
    {a c : ℕ → ℝ → ℝ≥0} (aux_sym_6957 : w.AuxNs3805 sc h_step_24266 a) (aux_sym_3313 : w.AuxNs3805 sc h_step_1566 c) {B : aux_sym_1797 → ZMod h_step_24266} {V : aux_sym_1797 → ZMod h_step_1566}
    (hB : AuxNs2909 B) (hV : AuxNs2909 V) :
    sc.ω.AuxNs6603 (3 / sc.T) fun P =>
      ∀ E F : aux_sym_1797 → ZMod ((P : ℕ) ^ sc.n), AuxNs2909 E → AuxNs2909 F →
        aux_sym_297 (fun o => E o ≠ aux_sym_4713 _ (aux_sym_1850 B) o) ≤ 3 * (sc.T ^ 4)⁻¹ →
        aux_sym_297 (fun o => F o ≠ aux_sym_4713 _ (aux_sym_1850 V) o) ≤ 3 * (sc.T ^ 4)⁻¹ →
        dist (w.A.auxDef_6224 P (aux_sym_6957.Y B ⊞₂ aux_sym_3313.Y V)) (w.aux_decl_194 P sc.n a E ⊞₂ w.aux_decl_194 P sc.n c F) ≤ 5 / sc.T := by
  classical
  have hT := sc.aux_sym_5686
  have aux_sym_4786 : 0 < sc.T := by linarith
  have he0 := sc.aux_sym_1729
  have hG : sc.T ≤ sc.G := sc.aux_sym_10381
  have hTi : sc.T⁻¹ ≤ 1 / 100 := by rw [one_div]; exact inv_anti₀ (by norm_num) hT
  have h_step_10087 : 0 < sc.T⁻¹ := by positivity
  have he1 : sc.e ≤ sc.T⁻¹ / 100 := by
    have : (sc.T ^ 2)⁻¹ = sc.T⁻¹ * sc.T⁻¹ := by rw [sq, mul_inv]
    rw [this] at he
    nlinarith
  have hτ' : sc.τ ≤ 3 * (sc.T ^ 4)⁻¹ := by
    have h0 : 0 ≤ sc.e / sc.T := by positivity
    have h1 : sc.e / sc.T ≤ sc.T⁻¹ := by
      rw [div_le_iff₀ aux_sym_4786]
      have : sc.T⁻¹ * sc.T = 1 := inv_mul_cancel₀ aux_sym_4786.ne'
      nlinarith
    have h2 := pow_le_pow_left₀ h0 h1 4
    have h3 : (0 : ℝ) ≤ (sc.T ^ 4)⁻¹ := by positivity
    rw [← inv_pow] at h3 ⊢
    linarith [sc.fld_2523]
  have hτ2 : 2 * (3 * (sc.T ^ 4)⁻¹) ≤ 1 := by
    have : (sc.T ^ 4)⁻¹ ≤ sc.T⁻¹ := by
      rw [← inv_pow]; exact pow_le_of_le_one h_step_10087.le (by linarith) (by norm_num)
    linarith
  have hP0 : ∀ P ∈ sc.ω.S, (0 : ℝ) < ((P : ℕ) : ℝ) := fun P _ => by exact_mod_cast P.prop.pos
  have h_step_43370 : ∀ P ∈ sc.ω.S, ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := fun P hP =>
    pow_le_pow_left₀ (hP0 P hP).le (sc.aux_sym_7862 P hP).2 _
  have hq : ∀ (Q : ℕ) [NeZero Q], 10 * sc.Y ^ sc.n ≤ sc.τ * Q →
      ∀ P ∈ sc.ω.S, ((P : ℕ) : ℝ) ^ sc.n / Q ≤ sc.τ := by
    intro Q _ hQ P hP
    have h_step_17208 : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
    rw [div_le_iff₀ h_step_17208]
    have := h_step_43370 P hP
    have : (0 : ℝ) ≤ ((P : ℕ) : ℝ) ^ sc.n := by have := hP0 P hP; positivity
    linarith
  have hh : ∀ P ∈ sc.ω.S, (sc.n : ℝ) * Real.log P ≤ sc.T := by
    intro P hP
    have h1 : Real.log ((P : ℕ) : ℝ) ≤ Real.log sc.Y := Real.log_le_log (hP0 P hP) (sc.aux_sym_7862 P hP).2
    have h2 : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
    calc (sc.n : ℝ) * Real.log P ≤ sc.n * Real.log sc.Y := mul_le_mul_of_nonneg_left h1 h2
      _ ≤ sc.T := sc.log_fld_46
  obtain ⟨h_step_14906, h_step_32875⟩ := AuxNs1686.AuxStruct96.aux_sym_1710 w aux_sym_6957.toAuxStruct96 aux_sym_6957.aux_sym_3831 aux_sym_6957.le_one hτ' hτ2 (hq h_step_24266 aux_sym_6957.hat) hh
  obtain ⟨h_step_14094, h_step_14627⟩ := AuxNs1686.AuxStruct96.aux_sym_1710 w aux_sym_3313.toAuxStruct96 aux_sym_3313.aux_sym_3831 aux_sym_3313.le_one hτ' hτ2 (hq h_step_1566 aux_sym_3313.hat) hh
  have h_step_21100 := h_step_14906.names B hB
  have h_step_25476 := h_step_14094.names V hV
  rw [h_step_32875] at h_step_21100
  rw [h_step_14627] at h_step_25476
  obtain ⟨yx, hyx, hdx⟩ := aux_sym_6957.approx B hB
  obtain ⟨aux_sym_6666, h_step_17688, hdy⟩ := aux_sym_3313.approx V hV
  set S := sc.G * sc.T ^ 2 with h_step_38171
  have aux_sym_10464 : 100 * sc.T ≤ sc.T ^ 2 := by nlinarith
  have h_step_41509 : 0 ≤ sc.G := by linarith
  have h_step_13020 : sc.G * (100 * sc.T) ≤ S := mul_le_mul_of_nonneg_left aux_sym_10464 h_step_41509
  have hS1 : 100 * sc.T ≤ S := by nlinarith
  have hS : 100 ≤ S := by nlinarith
  have hS0 : 0 < S := by linarith
  have h_step_39906 : sc.G ≤ S := by nlinarith
  have hΛ : S ^ 10 ≤ sc.ω.Λ := by
    have h1 : S ≤ sc.G / sc.e := by
      rw [le_div_iff₀ he0, h_step_38171]
      have : sc.e * sc.T ^ 2 ≤ 1 := by
        have h := mul_le_mul_of_nonneg_right he (by positivity : (0 : ℝ) ≤ sc.T ^ 2)
        rwa [inv_mul_cancel₀ (by positivity)] at h
      nlinarith
    have h2 : S ^ 10 ≤ (sc.G / sc.e) ^ 10 := pow_le_pow_left₀ hS0.le h1 10
    have h3 : (sc.G / sc.e) ^ 10 ≤ (sc.G / sc.e) ^ 20 :=
      pow_le_pow_right₀ (by linarith) (by norm_num)
    linarith [sc.fld_1990]
  have hδ1 : 1 / S ≤ 1 := by rw [div_le_one hS0]; linarith
  obtain ⟨z, -, hz, h_step_50292⟩ := dist_log_le_lem_26 w.aux_sym_8186 sc.ω hS le_rfl hδ1 h_step_39906 h_step_39906 h_step_39906 h_step_39906 hΛ hyx h_step_17688
  have hδ : 1 / S ≤ sc.T⁻¹ / 100 := by
    rw [div_le_iff₀ hS0]
    have : sc.T⁻¹ * sc.T = 1 := inv_mul_cancel₀ aux_sym_4786.ne'
    nlinarith
  have hk := aux_le_lem_4123 hT
  have aux_sym_3246 := AuxNs26.AuxNs6603.aux_decl_400 sc.ω (AuxNs26.AuxNs6603.aux_decl_400 sc.ω h_step_21100 h_step_25476) h_step_50292
  refine AuxNs26.AuxNs6603.mono sc.ω aux_sym_3246 ?_ ?_
  · rw [show (3 : ℝ) / sc.T = 3 * sc.T⁻¹ from div_eq_mul_inv _ _]; linarith
  rintro P - ⟨⟨hx, hy⟩, aux_sym_10234, -⟩ E F hE hF h_step_36968 h_step_34296
  have hxE := hx E ⟨hE, h_step_36968⟩
  have aux_sym_8175 := hy F ⟨hF, h_step_34296⟩
  have d1 : dist (w.A.auxDef_6224 P (aux_sym_6957.Y B ⊞₂ aux_sym_3313.Y V)) (w.A.auxDef_6224 P z) ≤ sc.e + sc.e + 1 / S := by
    refine (w.dist_le_lem_162 P _ _).trans ?_
    calc dist (aux_sym_6957.Y B ⊞₂ aux_sym_3313.Y V) z ≤ dist (aux_sym_6957.Y B ⊞₂ aux_sym_3313.Y V) (yx ⊞₂ aux_sym_6666) + dist (yx ⊞₂ aux_sym_6666) z :=
          dist_triangle _ _ _
      _ ≤ (dist (aux_sym_6957.Y B) yx + dist (aux_sym_3313.Y V) aux_sym_6666) + 1 / S := by
          refine add_le_add (dist_lem_19 _ _ _ _) ?_
          rw [dist_comm]; exact hz
      _ ≤ sc.e + sc.e + 1 / S := by rw [dist_comm (aux_sym_6957.Y B), dist_comm (aux_sym_3313.Y V)]; linarith
  have d3 : dist (w.A.auxDef_6224 P yx ⊞₂ w.A.auxDef_6224 P aux_sym_6666) (w.A.auxDef_6224 P (aux_sym_6957.Y B) ⊞₂ w.A.auxDef_6224 P (aux_sym_3313.Y V)) ≤
      sc.e + sc.e :=
    (dist_lem_19 _ _ _ _).trans (add_le_add ((w.dist_le_lem_162 P _ _).trans hdx) ((w.dist_le_lem_162 P _ _).trans hdy))
  have aux_sym_5663 : dist (w.A.auxDef_6224 P (aux_sym_6957.Y B) ⊞₂ w.A.auxDef_6224 P (aux_sym_3313.Y V)) (w.aux_decl_194 P sc.n a E ⊞₂ w.aux_decl_194 P sc.n c F) ≤
      (sc.e + 4 * aux_sym_406 (2 * (3 * (sc.T ^ 4)⁻¹)) sc.T) + (sc.e + 4 * aux_sym_406 (2 * (3 * (sc.T ^ 4)⁻¹)) sc.T) :=
    (dist_lem_19 _ _ _ _).trans (add_le_add hxE aux_sym_8175)
  have d := dist_triangle4 (w.A.auxDef_6224 P (aux_sym_6957.Y B ⊞₂ aux_sym_3313.Y V)) (w.A.auxDef_6224 P z)
    (w.A.auxDef_6224 P yx ⊞₂ w.A.auxDef_6224 P aux_sym_6666) (w.aux_decl_194 P sc.n a E ⊞₂ w.aux_decl_194 P sc.n c F)
  have h_step_1805 := dist_triangle (w.A.auxDef_6224 P yx ⊞₂ w.A.auxDef_6224 P aux_sym_6666)
    (w.A.auxDef_6224 P (aux_sym_6957.Y B) ⊞₂ w.A.auxDef_6224 P (aux_sym_3313.Y V)) (w.aux_decl_194 P sc.n a E ⊞₂ w.aux_decl_194 P sc.n c F)
  rw [show (5 : ℝ) / sc.T = 5 * sc.T⁻¹ from div_eq_mul_inv _ _]
  linarith

end aux_sym_10207.aux_sym_5838.AuxNs4733
