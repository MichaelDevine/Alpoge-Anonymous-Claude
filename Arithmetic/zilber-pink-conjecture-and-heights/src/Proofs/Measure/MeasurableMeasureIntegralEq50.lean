module
public import Proofs.Measure.MeasureZmodNnreal33
public import Proofs.Measure.MeasureDistLogLe22

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_10020 aux_sym_4249.aux_sym_1256.aux_sym_1069 aux_sym_4249.aux_sym_1256.AuxNs325

variable (w : AuxNs1686)

theorem eq_of_measurable_prime_lem (hW : auxDef_5356) (P : Nat.Primes) [Fact (P : ℕ).Prime] {n : ℕ}
    {a : ℕ → ℝ → ℝ≥0} {lo : ℝ} (hmeas : ∀ m, Measurable (a m)) (hsupp : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < lo) (hlo : lo ≤ P) :
    aux_sym_9833.Cone.aux_sym_127 P n a = integralNnrealFinsetDef_3 n a := by
  unfold aux_sym_9833.Cone.aux_sym_127 integralNnrealFinsetDef_3
  refine Finset.sum_congr rfl fun i _ => ?_
  have h_step_26491 : aux_sym_9833.aux_sym_23 P (a i) = a i := by
    funext μ
    unfold aux_sym_9833.aux_sym_23
    rw [hW.1 P]
    by_cases h : a i μ = 0
    · simp [h]
    · have hμ := hsupp i μ h
      exact Set.indicator_of_mem (show μ ∈ Set.Ioo 1 (P : ℝ) from ⟨hμ.1, lt_of_lt_of_le hμ.2 hlo⟩) _
  rw [h_step_26491]
  show ∫ μ, (a i μ : ℝ) ∂((volume.restrict (Set.Ico (1 : ℝ) P)).withDensity
      fun μ => (((μ⁻¹).toNNReal : ℝ≥0) : ℝ≥0∞)) = _
  rw [integral_withDensity_eq_integral_smul (measurable_inv.real_toNNReal)]
  have aux_sym_6647 : ∀ μ, (a i μ : ℝ) ≠ 0 → 1 < μ ∧ μ < P := fun μ h => by
    have hμ := hsupp i μ (by exact_mod_cast h)
    exact ⟨hμ.1, lt_of_lt_of_le hμ.2 hlo⟩
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero, setIntegral_eq_integral_of_forall_compl_eq_zero]
  · refine integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
    by_cases h : (a i μ : ℝ) = 0
    · simp [h]
    · have hμ := aux_sym_6647 μ h
      simp only [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (inv_nonneg.mpr (by linarith))]
      rw [div_eq_inv_mul]
  · intro μ hμ
    by_contra h
    exact hμ (lt_trans zero_lt_one (aux_sym_6647 μ (by intro h0; simp [h0] at h)).1)
  · intro μ hμ
    by_contra h
    have := aux_sym_6647 μ (by intro h0; simp [h0] at h)
    exact hμ ⟨this.1.le, this.2⟩

theorem zmod_le_lem_36 {q : ℕ} [NeZero q] {X : aux_sym_1797 → ZMod q} (hX : AuxNs2909 X) {m : ℕ} [NeZero m] (hm : m ≤ q) :
    ∃ (E : aux_sym_1797 → ZMod m) (Q : aux_sym_1797 → Fin (q / m)), AuxNs2909 (aux_sym_352 E Q) ∧ AuxNs2068 ((m : ℝ) / q) E (aux_sym_1850 X) ∧
      aux_sym_297 (fun ω => X ω ≠ (((E ω).val + m * (Q ω : ℕ) : ℕ) : ZMod q)) ≤ m / q := by
  obtain ⟨E, Q, h_step_4984, -, hpr⟩ := aux_lem_18055 hm hX (aux_lem_29309 hX.1)
  refine ⟨E, Q, h_step_4984, ⟨aux_sym_9113 h_step_4984, le_trans (aux_le_lem_3747 ?_) hpr⟩, le_trans (aux_le_lem_3747 ?_) hpr⟩
  · intro ω aux_sym_8036
    contrapose! aux_sym_8036
    show E ω = ((aux_sym_1850 X ω : ℤ) : ZMod m)
    rw [aux_sym_8036]
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, add_zero]
    show E ω = ((((E ω).val : ℕ) : ℤ) : ZMod m)
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  · intro ω aux_sym_8036
    contrapose! aux_sym_8036
    have aux_sym_6589 : ((X ω).val : ℤ) = ((E ω).val : ℤ) + m * ((Q ω : ℕ) : ℤ) := aux_sym_8036
    rw [← ZMod.natCast_zmod_val (X ω)]
    congr 1
    exact_mod_cast aux_sym_6589

theorem zmod_eq_lem_159 {K : Type} [Field K] (W : AuxStruct53 K) {q m : ℕ} [NeZero q] [NeZero m] (E : aux_sym_1797 → ZMod m)
    (Q : aux_sym_1797 → Fin (q / m)) :
    aux_sym_9505 W (fun ω => (((E ω).val + m * (Q ω : ℕ) : ℕ) : ZMod q)) = aux_sym_9505 W (aux_sym_352 E Q) := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hlt : ∀ ω, (E ω).val + m * (Q ω : ℕ) < q := fun ω => by
    have h1 : (E ω).val < m := ZMod.val_lt _
    have h2 : (Q ω : ℕ) + 1 ≤ q / m := (Q ω).isLt
    have h3 : m * (q / m) ≤ q := Nat.mul_div_le q m
    nlinarith
  refine aux_eq_lem_12077 (fun ω ω' h => ?_) (fun ω ω' h => ?_)
  · simp only [aux_sym_352, Prod.mk.injEq] at h
    rw [h.1, h.2]
  · have aux_sym_6589 := congrArg ZMod.val h
    simp only [ZMod.val_cast_of_lt (hlt ω), ZMod.val_cast_of_lt (hlt ω')] at aux_sym_6589
    have hE : (E ω).val = (E ω').val := by
      have := congrArg (· % m) aux_sym_6589
      simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt _)] at this
      exact this
    have hQ : (Q ω : ℕ) = Q ω' := by
      have := congrArg (· / m) aux_sym_6589
      simp only [Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt (ZMod.val_lt _), zero_add] at this
      exact this
    simp only [aux_sym_352, Prod.mk.injEq]
    exact ⟨ZMod.val_injective _ hE, Fin.ext hQ⟩

theorem AuxNs1686.eq_of_zmod_prime_lem_23 (P : Nat.Primes) [Fact (P : ℕ).Prime] (hP : 7 ≤ (P : ℕ)) {n : ℕ}
    {a : ℕ → ℝ → ℝ≥0} (ha : AuxNs5949 n a) {E : aux_sym_1797 → ZMod ((P : ℕ) ^ n)} (hE : AuxNs2909 E) {Δ : Type} {Z : aux_sym_1797 → Δ}
    (h_step_26938 : Indep E Z) : aux_sym_6129 (aux_sym_9505 (w.A.res P) (aux_sym_352 E Z)) (w.aux_decl_194 P n a E) = aux_sym_9833.Cone.aux_sym_127 P n a := by
  unfold AuxNs1686.aux_decl_194
  rw [dif_pos hP]
  have hL : Loc (aux_sym_352 E Z) := Loc.aux_sym_352 h_step_26938.1 h_step_26938.2.1
  rw [← (w.core P).aux_eq_lem_12468 hL, ((w.core P).aux_eq_lem_14581 _ _).1]
  exact aux_sym_9833.Cone.aux_eq_lem_3433 (w.sys P hP) ha hE h_step_26938

theorem aux_le_lem_6175 {τ₀ T e : ℝ} (hT : 100 ≤ T) (he : 0 < e) (he1 : e ≤ 1 / T) (h0 : 0 ≤ τ₀)
    (hτ : τ₀ ≤ (e / T) ^ 4) : aux_sym_2300 τ₀ T ≤ 2 * e / T := by
  have aux_sym_4786 : 0 < T := by linarith
  have h_step_14050 : e * T ≤ 1 := by rwa [le_div_iff₀ aux_sym_4786] at he1
  have hr0 : 0 ≤ e / T := by positivity
  have hr1 : e / T ≤ 1 / 100 := by
    rw [div_le_iff₀ aux_sym_4786]
    nlinarith
  have hτ2 : τ₀ ≤ 1 / 2 := by
    have : (e / T) ^ 4 ≤ (1 / 100) ^ 4 := pow_le_pow_left₀ hr0 hr1 4
    linarith
  have hsq : √τ₀ ≤ (e / T) ^ 2 := by
    rw [show (e / T) ^ 2 = √(((e / T) ^ 2) ^ 2) by rw [Real.sqrt_sq (by positivity)]]
    exact Real.sqrt_le_sqrt (by rw [← pow_mul]; exact hτ)
  have hb := aux_le_lem_1358 h0 hτ2
  have h_step_53543 : τ₀ * T ≤ (e / T) ^ 2 := by
    have h1 : τ₀ * T ≤ (e / T) ^ 4 * T := mul_le_mul_of_nonneg_right hτ aux_sym_4786.le
    have h2 : (e / T) ^ 4 * T = (e / T) ^ 2 * (e * (e / T)) := by field_simp
    have h3 : e * (e / T) ≤ 1 := by
      have : e / T ≤ 1 := by linarith
      nlinarith
    have h4 : (e / T) ^ 2 * (e * (e / T)) ≤ (e / T) ^ 2 := by
      have : 0 ≤ (e / T) ^ 2 := by positivity
      nlinarith
    linarith
  unfold aux_sym_2300
  rw [show 2 * e / T = √((2 * e / T) ^ 2) by rw [Real.sqrt_sq (by positivity)]]
  apply Real.sqrt_le_sqrt
  have : (2 * e / T) ^ 2 = 4 * (e / T) ^ 2 := by ring
  rw [this]
  linarith

theorem AuxNs1686.AuxNs3805.zmod_dist_le_of_nnreal_lem_5 {sc : AuxStruct286} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.AuxNs3805 sc q a)
    {X : aux_sym_1797 → ZMod q} (hX : AuxNs2909 X) {P : Nat.Primes} (hP : P ∈ sc.ω.S)
    (hQ : ∀ E : aux_sym_1797 → ZMod ((P : ℕ) ^ sc.n), AuxNs2068 sc.τ E (aux_sym_1850 X) →
      dist (w.A.auxDef_6224 P (J.Y X)) (w.aux_decl_194 P sc.n a E) ≤ sc.e) :
    ∃ E : aux_sym_1797 → ZMod ((P : ℕ) ^ sc.n), dist (w.A.auxDef_6224 P (J.Y X)) (w.aux_decl_194 P sc.n a E) ≤ sc.e ∧
      |aux_sym_6129 (aux_sym_9505 (w.A.res P) X) (w.aux_decl_194 P sc.n a E) - integralNnrealFinsetDef_3 sc.n a| ≤
        (aux_sym_2804 (J.Y X) + sc.e) * (4 * sc.e / sc.T) := by
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  haveI : NeZero ((P : ℕ) ^ sc.n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  have hT := sc.aux_sym_5686
  have he := sc.aux_sym_1729
  have he1 := sc.aux_sym_2272
  have aux_sym_4786 : 0 < sc.T := by linarith
  have hτ := sc.aux_sym_3445
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have h_step_43370 : (P : ℝ) ≤ sc.Y := (sc.aux_sym_7862 P hP).2
  have h_step_344 : sc.lo ≤ P := (sc.aux_sym_7862 P hP).1
  have hP0 : (0 : ℝ) ≤ P := by positivity
  have h_step_43576 : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ hP0 h_step_43370 _
  have aux_sym_903 := J.hat
  have h_step_13443 := sc.fld_2523
  have h_step_14050 : sc.e * sc.T ≤ 1 := by rwa [le_div_iff₀ aux_sym_4786] at he1
  have hτ1 : sc.τ ≤ 1 := by
    have h1 : sc.e / sc.T ≤ 1 := by rw [div_le_one aux_sym_4786]; nlinarith
    have h2 : (sc.e / sc.T) ^ 4 ≤ 1 := pow_le_one₀ (by positivity) h1
    linarith
  have aux_sym_1714 : (P : ℕ) ^ sc.n ≤ q := by
    have : ((P : ℕ) : ℝ) ^ sc.n ≤ q := by nlinarith
    exact_mod_cast this
  obtain ⟨E, aux_sym_4709, h_step_4984, h_step_29080, h_step_33117⟩ := zmod_le_lem_36 hX aux_sym_1714
  have h_step_31128 : (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q ≤ sc.τ := by
    rw [div_le_iff₀ hq]; push_cast; nlinarith
  refine ⟨E, hQ E (h_step_29080.mono h_step_31128), ?_⟩
  have h_step_7542 : 7 ≤ (P : ℕ) := sc.ω.aux_sym_9979 P hP
  have h_step_9352 : Indep E aux_sym_4709 := (aux_sym_3104.mp h_step_4984).2.2
  have h_step_7890 := w.eq_of_zmod_prime_lem_23 P h_step_7542 J.aux_sym_3831 (aux_sym_9113 h_step_4984) h_step_9352
  rw [eq_of_measurable_prime_lem w.aux_sym_545 P J.aux_sym_3831.1 J.supp h_step_344, ← zmod_eq_lem_159 (w.A.res P) E aux_sym_4709] at h_step_7890
  have h_step_16090 : Loc (fun ω => (((E ω).val + (P : ℕ) ^ sc.n * (aux_sym_4709 ω : ℕ) : ℕ) : ZMod q)) :=
    h_step_4984.1.comp fun p : ZMod ((P : ℕ) ^ sc.n) × Fin (q / (P : ℕ) ^ sc.n) =>
      (((p.1.val + (P : ℕ) ^ sc.n * (p.2 : ℕ) : ℕ)) : ZMod q)
  have hcard : Real.log (Fintype.card (ZMod q)) ≤ sc.T := by rw [ZMod.card]; exact J.log_fld_15
  have h_step_14999 : sc.e / sc.T ≤ 1 / 100 := by rw [div_le_iff₀ aux_sym_4786]; nlinarith
  have h_step_45546 : (sc.e / sc.T) ^ 4 ≤ (1 / 100) ^ 4 := pow_le_pow_left₀ (by positivity) h_step_14999 4
  have h_step_27691 : (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q ≤ 1 / 2 := by
    have : ((1 : ℝ) / 100) ^ 4 ≤ 1 / 2 := by norm_num
    linarith
  have h_step_35405 := dist_le_of_log_card_lem_3 (w.A.res P) hX.1 h_step_16090 h_step_33117 h_step_27691 hcard
  have aux_sym_6822 := aux_le_lem_6175 hT he he1 (by positivity) (le_trans h_step_31128 h_step_13443)
  have hnc : aux_sym_2804 (w.aux_decl_194 P sc.n a E) ≤ aux_sym_2804 (J.Y X) + sc.e := by
    have h_step_35581 := dist_triangle (w.aux_decl_194 P sc.n a E) (w.A.auxDef_6224 P (J.Y X)) 0
    have h_step_48525 : dist (w.aux_decl_194 P sc.n a E) (w.A.auxDef_6224 P (J.Y X)) ≤ sc.e := by
      rw [dist_comm]; exact hQ E (h_step_29080.mono h_step_31128)
    have hr : aux_sym_2804 (w.A.auxDef_6224 P (J.Y X)) = aux_sym_2804 (J.Y X) := aux_sym_279.aux_eq_lem_7953 P _
    have hc0 : aux_sym_2804 (w.aux_decl_194 P sc.n a E) = dist (w.aux_decl_194 P sc.n a E) 0 := rfl
    have hr0 : aux_sym_2804 (w.A.auxDef_6224 P (J.Y X)) = dist (w.A.auxDef_6224 P (J.Y X)) 0 := rfl
    linarith
  have habs := aux_sym_4249.aux_sym_10020.aux_le_lem_3977 (w.aux_decl_194 P sc.n a E) (aux_sym_9505 (w.A.res P) X)
    (aux_sym_9505 (w.A.res P) fun ω => (((E ω).val + (P : ℕ) ^ sc.n * (aux_sym_4709 ω : ℕ) : ℕ) : ZMod q))
  rw [aux_sym_876 (w.aux_decl_194 P sc.n a E), aux_sym_876 (w.aux_decl_194 P sc.n a E), h_step_7890] at habs
  have hd : dist (aux_sym_9505 (w.A.res P) X)
      (aux_sym_9505 (w.A.res P) fun ω => (((E ω).val + (P : ℕ) ^ sc.n * (aux_sym_4709 ω : ℕ) : ℕ) : ZMod q)) ≤ 4 * sc.e / sc.T := by
    have : 2 * aux_sym_2300 ((((P : ℕ) ^ sc.n : ℕ) : ℝ) / q) sc.T ≤ 2 * (2 * sc.e / sc.T) := by linarith
    calc _ ≤ _ := h_step_35405
      _ ≤ 2 * (2 * sc.e / sc.T) := this
      _ = 4 * sc.e / sc.T := by ring
  have h_step_10671 : 0 ≤ aux_sym_2804 (J.Y X) + sc.e := by have := aux_sym_6881 (J.Y X); linarith
  calc _ ≤ aux_sym_2804 (w.aux_decl_194 P sc.n a E) * dist (aux_sym_9505 (w.A.res P) X)
        (aux_sym_9505 (w.A.res P) fun ω => (((E ω).val + (P : ℕ) ^ sc.n * (aux_sym_4709 ω : ℕ) : ℕ) : ZMod q)) := habs
    _ ≤ (aux_sym_2804 (J.Y X) + sc.e) * (4 * sc.e / sc.T) :=
      mul_le_mul hnc hd dist_nonneg h_step_10671

end aux_sym_9833
