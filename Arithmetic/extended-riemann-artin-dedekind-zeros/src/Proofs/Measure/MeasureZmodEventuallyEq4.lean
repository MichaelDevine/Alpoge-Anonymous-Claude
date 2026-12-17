module
public import Proofs.Measure.MeasureExpLog7
public import Proofs.Measure.MeasureExpLogDefs
public import Proofs.Measure.MeasureZmodFilter11
public import Proofs.Measure.MeasurableMeasureIntegrable95
public import Proofs.Metric.DistNnrealFinsetEq5

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200.AuxNs3270

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.AuxNs829 aux_sym_10207.AuxNs200

theorem eq_of_nnreal_lem_333 (n : ℕ) (c d : ℝ≥0) (a b : ℕ → ℝ → ℝ≥0) :
    integralNnrealFinsetDef n (c • a) (d • b) = (c : ℝ) * d * integralNnrealFinsetDef n a b := by
  unfold integralNnrealFinsetDef
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  ring

theorem of_nnreal_lem_3 (c : ℝ≥0) (P : aux_sym_2427) (h η : ℝ) : (c • P).aux_sym_3831 h η = c • P.aux_sym_3831 h η := by
  funext j μ
  by_cases hμ : 0 < μ <;> simp [aux_sym_2427.aux_sym_3831, hμ]

theorem dist_le_of_zmod_nnreal_lem_11 {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {q : ℕ} [NeZero q] {a b : ℕ → ℝ → ℝ≥0}
    (J : w.AuxNs3805 sc q a) (J' : w.AuxNs3805 sc q b) (c d : ℝ≥0) (hcd : c • a = d • b) {X : aux_sym_1797 → ZMod q} (hX : AuxNs2909 X) :
    dist (c • J.Y X) (d • J'.Y X) ≤ ((c : ℝ) + d) * Real.sqrt (100 * sc.e * sc.T) := by
  have h1 := J.le_of_nnreal_lem_24 w hX
  have h2 := J'.le_of_nnreal_lem_24 w hX
  have h3 := J.aux_le_lem_3977 w J' hX
  set E := 100 * sc.e * sc.T with hE
  have h_step_4308 : 0 ≤ E := by
    have := sc.aux_sym_1729
    have : (0 : ℝ) ≤ sc.T := by linarith [sc.aux_sym_5686]
    positivity
  have hG : (c : ℝ) ^ 2 * integralNnrealFinsetDef sc.n a a + (d : ℝ) ^ 2 * integralNnrealFinsetDef sc.n b b -
      2 * (c * d * integralNnrealFinsetDef sc.n a b) = 0 := by
    have e1 : (c : ℝ) ^ 2 * integralNnrealFinsetDef sc.n a a = integralNnrealFinsetDef sc.n (c • a) (c • a) := by
      rw [eq_of_nnreal_lem_333]; ring
    have e2 : (d : ℝ) ^ 2 * integralNnrealFinsetDef sc.n b b = integralNnrealFinsetDef sc.n (d • b) (d • b) := by
      rw [eq_of_nnreal_lem_333]; ring
    have aux_sym_7858 : (c : ℝ) * d * integralNnrealFinsetDef sc.n a b = integralNnrealFinsetDef sc.n (c • a) (d • b) := by
      rw [eq_of_nnreal_lem_333]
    rw [e1, e2, aux_sym_7858, hcd]
    ring
  have aux_sym_5488 : dist (c • J.Y X) (d • J'.Y X) ^ 2 =
      (c : ℝ) ^ 2 * aux_sym_2804 (J.Y X) ^ 2 + (d : ℝ) ^ 2 * aux_sym_2804 (J'.Y X) ^ 2 - 2 * (c * d * aux_sym_6129 (J.Y X) (J'.Y X)) := by
    have hip : aux_sym_6129 (c • J.Y X) (d • J'.Y X) = c * d * aux_sym_6129 (J.Y X) (J'.Y X) := by
      rw [aux_sym_3973]
    rw [← hip]
    unfold aux_sym_6129
    rw [aux_eq_lem_14871, aux_eq_lem_14871]
    ring
  have hc0 : (0 : ℝ) ≤ c := c.2
  have aux_sym_6653 : (0 : ℝ) ≤ d := d.2
  have hb1 := abs_le.1 h1
  have hb2 := abs_le.1 h2
  have h_step_52102 := abs_le.1 h3
  have hsq : dist (c • J.Y X) (d • J'.Y X) ^ 2 ≤ (((c : ℝ) + d) * Real.sqrt E) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt h_step_4308, aux_sym_5488]
    have aux_sym_5336 : (c : ℝ) ^ 2 * aux_sym_2804 (J.Y X) ^ 2 ≤ (c : ℝ) ^ 2 * (integralNnrealFinsetDef sc.n a a + E) :=
      mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    have aux_sym_5555 : (d : ℝ) ^ 2 * aux_sym_2804 (J'.Y X) ^ 2 ≤ (d : ℝ) ^ 2 * (integralNnrealFinsetDef sc.n b b + E) :=
      mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    have aux_sym_3657 : (c : ℝ) * d * (integralNnrealFinsetDef sc.n a b - E) ≤ c * d * aux_sym_6129 (J.Y X) (J'.Y X) :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hc0 aux_sym_6653)
    nlinarith [hG]
  exact (pow_le_pow_iff_left₀ dist_nonneg (mul_nonneg (add_nonneg hc0 aux_sym_6653) (Real.sqrt_nonneg _))
    (by norm_num)).1 hsq

theorem log_sqrt_le_lem_24 : ∃ c : ℕ, ∀ {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {k₀ : ℤ} {Θ z lo U h_step_38513 US zc : ℝ} {Q : ℕ} [NeZero Q],
    aux_sym_25 h η β r k₀ → AuxNs1240 c Θ w sc h η β r Φ k₀ z lo U h_step_38513 US zc 0 0 0 0 0 →
    h_step_38513 ≤ Real.log Q → Real.log Q ≤ US →
    ∀ J : ∀ x : aux_sym_4585 Φ β r, w.AuxNs3805 sc Q ((auxDef_11121 (β := β) h η k₀ x).aux_sym_3831 h η),
      ∃ aux_sym_2506 : ∀ x : aux_sym_4585 Φ β r, w.AuxNs3805 sc Q ((nnrealDef_40 h η β r k₀ x).aux_sym_3831 h η),
        aux_sym_7087 (AuxStruct302.smul (aux_sym_3513 β r : ℝ≥0) (AuxStruct302.aux_decl_151 fun x => (J x).toAuxStruct96.toAuxStruct302))
          (aux_sym_86.zmodNnrealDef_29 (2 * r : ℝ≥0) aux_sym_2506)
          ((aux_sym_3513 β r : ℝ) * aux_sym_7357.aux_decl_302 sc 1 * Real.sqrt (Fintype.card (aux_sym_4585 Φ β r))) := by
  refine ⟨3, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_step_38513 US zc Q _ hN hR hlo aux_sym_10764 J
  have aux_sym_2506 : ∀ x : aux_sym_4585 Φ β r, w.AuxNs3805 sc Q ((nnrealDef_40 h η β r k₀ x).aux_sym_3831 h η) := fun x =>
    Classical.choice ((hR.aux_sym_8401 _ (aux_lem_20273 hN x)).1 Q hlo aux_sym_10764)
  refine ⟨aux_sym_2506, fun X hX => ?_⟩
  set ρ : ℝ≥0 := (aux_sym_3513 β r : ℝ≥0) with h_step_44124
  set aux_sym_822 : aux_sym_4585 Φ β r → ℝ≥0 := fun x => ((aux_sym_637 β r - (x.2 : ℕ) : ℕ) : ℝ≥0) + (2 * r : ℝ≥0) with hcx
  have hX' : AuxNs2909 fun o (x : aux_sym_4585 Φ β r) => (fun x o => X o x) x o := hX
  obtain ⟨hu, hI⟩ := aux_iff_lem_1763.1 hX'
  have h_step_40752 : (AuxStruct302.smul ρ (AuxStruct302.aux_decl_151 fun x => (J x).toAuxStruct96.toAuxStruct302)).Y X =
      aux_sym_4518 Finset.univ fun x => ρ • (J x).Y fun o => X o x := by
    show ρ • aux_sym_4518 _ _ = _
    rw [aux_sym_4366.aux_sym_670]
    rfl
  have h_step_33477 : (aux_sym_86.zmodNnrealDef_29 (2 * r : ℝ≥0) aux_sym_2506).Y X = aux_sym_4518 Finset.univ fun x => aux_sym_822 x • (aux_sym_2506 x).Y fun o => X o x := rfl
  rw [h_step_40752, h_step_33477]
  have hfx : ∀ (x : aux_sym_4585 Φ β r) (t : ℝ≥0) (y : w.A.M.F), aux_sym_34 (fun o => X o x) y → y.aux_sym_181 = 0 →
      aux_sym_34 (fun o => X o x) (t • y) ∧ (t • y).aux_sym_181 = 0 := fun x t y hy hm =>
    ⟨(aux_lem_5172 _).1.smul t _ hy, by rw [aux_sym_6440.aux_sym_1080, hm, mul_zero]⟩
  obtain ⟨hd, -, -⟩ := dist_finset_eq_lem_2 w.A hI (x := fun x => ρ • (J x).Y fun o => X o x)
    (x' := fun x => aux_sym_822 x • (aux_sym_2506 x).Y fun o => X o x)
    (fun x => hfx x ρ _ ((J x).fix _ (hu x)) ((J x).mean _ (hu x)))
    (fun x => hfx x (aux_sym_822 x) _ ((aux_sym_2506 x).fix _ (hu x)) ((aux_sym_2506 x).mean _ (hu x)))
  set E : ℝ := 100 * sc.e * sc.T with hE
  have hT : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have h_step_4308 : 0 ≤ E := by have := sc.aux_sym_1729; positivity
  have h_step_22640 : (0 : ℝ) ≤ ρ := ρ.2
  have h_step_45071 : ∀ x, (aux_sym_822 x : ℝ) ≤ ρ := by
    intro x
    have hle : aux_sym_822 x ≤ ρ := by
      rw [hcx, h_step_44124]
      dsimp only
      unfold aux_sym_3513
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      gcongr
      exact_mod_cast Nat.sub_le _ _
    exact_mod_cast hle
  have h_step_43767 : ∀ x, dist (ρ • (J x).Y fun o => X o x) (aux_sym_822 x • (aux_sym_2506 x).Y fun o => X o x) ≤ 2 * ρ * Real.sqrt E := by
    intro x
    have hrel : ρ • (auxDef_11121 (β := β) h η k₀ x).aux_sym_3831 h η = aux_sym_822 x • (nnrealDef_40 h η β r k₀ x).aux_sym_3831 h η := by
      rw [← of_nnreal_lem_3, ← of_nnreal_lem_3, nnreal_lem_41 hN x]
    refine (dist_le_of_zmod_nnreal_lem_11 (J x) (aux_sym_2506 x) ρ (aux_sym_822 x) hrel (hu x)).trans ?_
    have := h_step_45071 x
    have := Real.sqrt_nonneg E
    nlinarith
  have hsum : ∑ x, dist (ρ • (J x).Y fun o => X o x) (aux_sym_822 x • (aux_sym_2506 x).Y fun o => X o x) ^ 2 ≤
      (Fintype.card (aux_sym_4585 Φ β r) : ℝ) * (2 * ρ * Real.sqrt E) ^ 2 := by
    have : ∀ x ∈ (Finset.univ : Finset (aux_sym_4585 Φ β r)),
        dist (ρ • (J x).Y fun o => X o x) (aux_sym_822 x • (aux_sym_2506 x).Y fun o => X o x) ^ 2 ≤ (2 * ρ * Real.sqrt E) ^ 2 :=
      fun x _ => pow_le_pow_left₀ dist_nonneg (h_step_43767 x) 2
    refine (Finset.sum_le_sum this).trans ?_
    simp
  have he : sc.e ≤ (sc.T ^ 3)⁻¹ := by exact_mod_cast hR.env.aux_sym_2272
  have aux_sym_4786 : 0 < sc.T := by linarith
  have h_step_29637 : E ≤ 100 / sc.T ^ 2 := by
    rw [hE]
    have h1 : sc.e * sc.T ≤ (sc.T ^ 3)⁻¹ * sc.T := mul_le_mul_of_nonneg_right he aux_sym_4786.le
    have h2 : (sc.T ^ 3)⁻¹ * sc.T = 1 / sc.T ^ 2 := by field_simp
    rw [h2] at h1
    have : 100 * sc.e * sc.T = 100 * (sc.e * sc.T) := by ring
    rw [this, div_eq_mul_one_div 100]
    linarith
  have h_step_2048 : Real.sqrt E ≤ 10 / sc.T := by
    rw [Real.sqrt_le_left (by positivity)]
    calc E ≤ 100 / sc.T ^ 2 := h_step_29637
      _ = (10 / sc.T) ^ 2 := by ring
  set t := sc.T ^ (1 / 3 : ℝ) with ht
  have aux_sym_9449 : 0 < t := Real.rpow_pos_of_pos aux_sym_4786 _
  have aux_sym_393 : t ^ 3 = sc.T := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul aux_sym_4786.le]
    norm_num
  have h_step_32704 : 20 ≤ t := by
    by_contra hlt
    push Not at hlt
    have : t ^ 3 < 20 ^ 3 := pow_lt_pow_left₀ hlt aux_sym_9449.le (by norm_num)
    have h2 : (20 : ℝ) ^ 3 ≤ 10 ^ 5000 :=
      (show (20 : ℝ) ^ 3 ≤ 10 ^ 4 by norm_num).trans (pow_le_pow_right₀ (by norm_num) (by norm_num))
    have h1 : (20 : ℝ) ^ 3 ≤ sc.T := h2.trans hR.env.aux_sym_4140.1
    linarith
  have h_step_1806 : aux_sym_7357.aux_decl_302 sc 1 = t⁻¹ := by
    unfold aux_sym_7357.aux_decl_302
    rw [ht, ← Real.rpow_neg aux_sym_4786.le]
    norm_num
  have h_step_26089 : 2 * Real.sqrt E ≤ aux_sym_7357.aux_decl_302 sc 1 := by
    rw [h_step_1806]
    have h1 : 2 * Real.sqrt E ≤ 20 / sc.T := by
      have : (20 : ℝ) / sc.T = 2 * (10 / sc.T) := by ring
      linarith
    refine h1.trans ?_
    rw [← aux_sym_393, div_le_iff₀ (by positivity)]
    have e : t⁻¹ * t ^ 3 = t ^ 2 := by field_simp
    rw [e]
    nlinarith
  have aux_sym_7333 : (0 : ℝ) ≤ Fintype.card (aux_sym_4585 Φ β r) := by positivity
  have hfin : dist (aux_sym_4518 Finset.univ fun x => ρ • (J x).Y fun o => X o x)
      (aux_sym_4518 Finset.univ fun x => aux_sym_822 x • (aux_sym_2506 x).Y fun o => X o x) ^ 2 ≤
      ((aux_sym_3513 β r : ℝ) * aux_sym_7357.aux_decl_302 sc 1 * Real.sqrt (Fintype.card (aux_sym_4585 Φ β r))) ^ 2 := by
    rw [hd]
    refine hsum.trans ?_
    have hρr : (ρ : ℝ) = aux_sym_3513 β r := by simp [h_step_44124]
    have hk : (2 * ρ * Real.sqrt E) ^ 2 ≤ ((ρ : ℝ) * aux_sym_7357.aux_decl_302 sc 1) ^ 2 := by
      have : 0 ≤ 2 * (ρ : ℝ) * Real.sqrt E := by positivity
      refine pow_le_pow_left₀ this ?_ 2
      nlinarith
    have e : ((aux_sym_3513 β r : ℝ) * aux_sym_7357.aux_decl_302 sc 1 * Real.sqrt (Fintype.card (aux_sym_4585 Φ β r))) ^ 2 =
        (Fintype.card (aux_sym_4585 Φ β r) : ℝ) * ((ρ : ℝ) * aux_sym_7357.aux_decl_302 sc 1) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt aux_sym_7333, hρr]
      ring
    rw [e]
    exact mul_le_mul_of_nonneg_left hk aux_sym_7333
  have hr0 : 0 ≤ (aux_sym_3513 β r : ℝ) * aux_sym_7357.aux_decl_302 sc 1 * Real.sqrt (Fintype.card (aux_sym_4585 Φ β r)) := by
    have : 0 ≤ aux_sym_7357.aux_decl_302 sc 1 := by rw [h_step_1806]; positivity
    positivity
  exact (pow_le_pow_iff_left₀ dist_nonneg hr0 (by norm_num)).1 hfin

end aux_sym_10207.AuxNs200.AuxNs3270
