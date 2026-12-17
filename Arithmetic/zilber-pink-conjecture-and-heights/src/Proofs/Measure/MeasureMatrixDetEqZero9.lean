module
public import Proofs.Measure.MeasureMatrixDet36
public import Proofs.Prime.PrimeLogNnrealEq2
public import Proofs.Finset.LogNnrealFinsetLe9
public import Proofs.Measure.MeasureDistNnreal21
public import Proofs.Matrix.MatrixLogNnreal2
public import Proofs.Measure.MeasureFilterDistEqZero4
public import Proofs.Measure.MeasureMatrixDet34

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {A : aux_sym_279} {d : AuxNs273 A}

set_option maxHeartbeats 800000 in
open Classical in
theorem dist_log_eq_zero_of_matrix_lem_2 (hA : d.aux_decl_646 2000) (ω : AuxNs26) {S δ : ℝ} (hS : 100 ≤ S) (hδ : 1 / S ≤ δ) (hδ₁ : δ ≤ 1)
    {k : ℕ} (hk : 1 ≤ k) (aux_sym_9587 : Fin k → Matrix (Fin 2) (Fin 2) ℤ) (aux_sym_6395 : ∀ v, (aux_sym_9587 v).det = 1)
    (hap : Pairwise fun v w => aux_sym_9587 v 0 0 * aux_sym_9587 w 0 1 - aux_sym_9587 v 0 1 * aux_sym_9587 w 0 0 ≠ 0) {Hn : ℕ} (h_step_38948 : 1 ≤ Hn)
    (hH : ∀ v, aux_sym_109 (aux_sym_9587 v) ≤ Hn) (aux_sym_5417 : Real.log Hn ≤ S) (hoff : ∀ v, aux_sym_9587 v 0 1 ≠ 0)
    {u : A.M.F} (aux_sym_4002 : A.AuxNs1526 u) {h_step_15821 : ℝ} (hu : aux_sym_740 u h_step_15821) {t ρ₀ : ℝ} (ht : 1 ≤ t) (h_step_8417 : 1 ≤ ρ₀)
    {y : Fin k → A.M.F} {R : ℝ} {B : Fin k → ℝ} (hy : ∀ v, IsRat d (y v) R (B v))
    (h_step_37640 : ∀ v a, u.step (a / t + ρ₀) ≤ (y v).step a ∧ (y v).step a ≤ u.step (a / t - ρ₀))
    (hρ : (k : ℝ) * (R + 3) ≤ S) (hB : ∑ v, B v ≤ S) (hΛ : S ^ 20 ≤ ω.Λ) :
    ∃ w, IsRat d w (k * (R + 3) + 2 * k)
        (∑ v, B v + 240 * (k * t * (ρ₀ + 1)) ^ 2 * Real.log (2 * Hn) +
          80 * (k * t) * (h_step_15821 + 8 * (ρ₀ + 1)) * Real.log (48 * (k * t) * (ρ₀ + 1))) ∧
      ω.AuxNs6603 δ fun P => ∀ nd : Fin k → OnePoint (aux_sym_7243 P), Function.Injective nd →
        (∀ v, aux_sym_4479 (aux_sym_9587 v) (aux_sym_10033.aux_sym_283 (nd v)) = 0) → ∀ s : OnePoint (aux_sym_7243 P), s ∉ Set.range nd →
        (aux_sym_10033.aux_sym_283 s).1 = 0 → ∀ z : OnePoint (aux_sym_7243 P) → (A.res P).M.F,
          dist (A.auxDef_6224 P w) (aux_sym_10283 (P : ℕ) (Finset.univ.image nd) z s) ≤
            ∑ v, dist (A.auxDef_6224 P (y v)) (z (nd v)) + 2 * k + δ + |∑ v, (z (nd v)).aux_sym_181| := by
  have aux_sym_6142 : (0 : ℝ) < k := by exact_mod_cast hk
  have h_step_12408 : 0 ≤ R := MatrixLogNs2.aux_le_lem_2880 (aux_eq_lem_4943 A) (hy ⟨0, hk⟩).range
  have h_step_45499 : 0 ≤ h_step_15821 := MatrixLogNs2.aux_le_lem_2880 (aux_eq_lem_4943 A) hu
  have hS0 : 0 < S := by linarith
  have aux_sym_6035 : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  set R' : ℕ := ⌈R⌉₊ + 2 with h_step_37750
  have h_step_25986 : R + 2 * 1 ≤ (R' : ℝ) := by
    have := Nat.le_ceil R
    rw [h_step_37750]
    push_cast
    linarith
  have h_step_29233 : (R' : ℝ) ≤ R + 3 := by
    have := Nat.ceil_lt_add_one h_step_12408
    rw [h_step_37750]
    push_cast
    linarith
  choose z h_step_45221 h_step_55564 h_step_11302 h_step_52794 h_step_17109 h_step_22372 using
    fun v => dist_le_lem_76 hA (hy v) one_pos h_step_25986
  simp only [mul_one] at h_step_52794 h_step_17109 h_step_22372
  unfold AuxNs751 at h_step_22372
  have hzint : ∀ v, aux_sym_10033.AuxNs2652 (z v) R' := fun v => MatrixLogNs2.aux_lem_32095 (h_step_55564 v)
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  set nd : Fin k → OnePoint ℚ := fun v => MatrixLogNs2.matrixDef_244 (aux_sym_9587 v) with h_step_22977
  have hnd : ∀ v, aux_sym_4479 (aux_sym_9587 v) (aux_sym_10033.aux_sym_283 (nd v)) = 0 := fun v => MatrixLogNs2.eq_zero_of_matrix_lem_32 (aux_sym_9587 v)
  have h_step_40971 : Function.Injective nd := MatrixLogNs2.injective_of_matrix_lem_4 hap
  set Z : OnePoint ℚ → A.M.F := fun s => z (Function.invFun nd s) with h_step_28647
  have aux_sym_5944 : ∀ v, Z (nd v) = z v := fun v => by simp only [h_step_28647, Function.leftInverse_invFun h_step_40971 v]
  set s₀ : OnePoint ℚ := ((0 : ℚ) : OnePoint ℚ) with h_step_50689
  have h_step_50548 : aux_sym_10033.aux_sym_283 s₀ = (0, 1) := rfl
  have h_step_43009 : ∀ v, aux_sym_9587 v 0 0 * (0, 1).1 + aux_sym_9587 v 0 1 * (0, 1).2 ≠ 0 := fun v => by simpa using hoff v
  obtain ⟨h_step_30989, h_step_19478, h_step_10805, aux_sym_3986, h_step_10247, h_step_29427, h_step_42539⟩ :=
    dist_log_of_matrix_lem (p := (0, 1)) hA aux_sym_9587 aux_sym_6395 hap hH (by simp [isCoprime_zero_left]) h_step_43009 nd hnd Z
      (fun v => by rw [aux_sym_5944]; exact h_step_45221 v) (fun v => by rw [aux_sym_5944]; exact hzint v) s₀ (by simp [h_step_50548])
  set F := aux_decl_476 nd Z R' s₀ with h_step_29193
  let E : A.AuxNs3693 k :=
    { g := fun v => aux_sym_9362 ℚ (aux_sym_9587 v)
      det := fun v => by
        have h := aux_sym_6395 v
        rw [Matrix.det_fin_two] at h
        rw [Matrix.det_fin_two]
        change ((aux_sym_9587 v 0 0 : ℚ) * aux_sym_9587 v 1 1 - aux_sym_9587 v 0 1 * aux_sym_9587 v 1 0) ≠ 0
        exact_mod_cast h.symm ▸ one_ne_zero
      aux_sym_6434 := fun v w hvw => by
        change ((aux_sym_9587 v 0 0 : ℚ) * aux_sym_9587 w 0 1) ≠ aux_sym_9587 v 0 1 * aux_sym_9587 w 0 0
        intro e
        exact hap hvw (by exact_mod_cast sub_eq_zero.2 e)
      z := z
      R := fun _ => R'
      int := hzint
      aux_sym_9587 := aux_sym_9587
      cast := fun _ => rfl
      one := aux_sym_6395
      fin := h_step_45221
      H := Hn
      bound := hH }
  have aux_sym_5603 : E.aux_sym_10349 (0, 1) := by
    refine ⟨by simp, fun v => ?_⟩
    change (aux_sym_9587 v 0 0 : ℚ) * 0 + (aux_sym_9587 v 0 1 : ℚ) * 1 ≠ 0
    simpa using hoff v
  have hFE : F = E.aux_sym_347 (0, 1) := by
    rw [h_step_29193]
    unfold aux_decl_476
    rw [aux_eq_lem_453 E.toAuxStruct29 _ Z R' nd (fun x => by simp) (fun v => hnd v) (fun v => (aux_sym_5944 v).symm)
      (fun v => le_rfl) s₀, h_step_50548]
    exact E.toAuxStruct29.aux_eq_lem_13012 aux_sym_5603
  set t' : ℝ≥0 := ⟨t, by linarith⟩ with h_step_30283
  have h_step_46944 : (t' : ℝ) = t := rfl
  have h_step_42759 : t' ≠ 0 := by
    intro h
    have := congrArg (fun x : ℝ≥0 => (x : ℝ)) h
    simp only [h_step_46944, NNReal.coe_zero] at this
    linarith
  have aux_sym_9449 : 0 < t := by linarith
  set h_step_33572 : ℕ := ⌈t * ρ₀⌉₊ + 2 with h_step_23184
  have h_step_4139 : t * ρ₀ + 2 ≤ (h_step_33572 : ℝ) := by
    have := Nat.le_ceil (t * ρ₀)
    rw [h_step_23184]
    push_cast
    linarith
  have h_step_3997 : (h_step_33572 : ℝ) ≤ 2 * t * (ρ₀ + 1) := by
    have := Nat.ceil_lt_add_one (by positivity : 0 ≤ t * ρ₀)
    rw [h_step_23184]
    push_cast
    have := one_le_mul_of_one_le_of_one_le ht h_step_8417
    linarith
  have aux_sym_5024 : ∀ a, (t' • u).step a = u.step (a / t) := fun a => aux_sym_6440.aux_sym_10291 h_step_42759 u a
  have hlo : ∀ v a, ((t' • u).aux_sym_366 (-(h_step_33572 : ℝ))).step a ≤ (E.z v).step a := by
    intro v a
    rw [aux_sym_6440.aux_sym_3903, aux_sym_5024]
    refine le_trans (u.anti ?_) (le_trans (h_step_37640 v (a + 2)).1 ((h_step_22372 v) a).1)
    have e : (a + 2) / t + ρ₀ = (a + 2 + t * ρ₀) / t := by field_simp
    rw [e, sub_neg_eq_add]
    exact div_le_div_of_nonneg_right (by linarith) aux_sym_9449.le
  have hhi : ∀ v a, (E.z v).step a ≤ ((t' • u).aux_sym_366 (h_step_33572 : ℝ)).step a := by
    intro v a
    rw [aux_sym_6440.aux_sym_3903, aux_sym_5024]
    refine le_trans ((h_step_22372 v) a).2 (le_trans (h_step_37640 v (a - 2)).2 (u.anti ?_))
    have e : (a - 2) / t - ρ₀ = (a - 2 - t * ρ₀) / t := by field_simp
    rw [e]
    exact div_le_div_of_nonneg_right (by linarith) aux_sym_9449.le
  have h_step_2240 := log_sum_le_lem_27 d hk E aux_sym_5603 (u := t' • u) (R := t * h_step_15821) (ρ := h_step_33572) (by rw [h_step_23184]; omega)
    (aux_sym_4002.smul t') (hu.smul t') hlo hhi
  have h_step_12313 : (1 : ℝ) ≤ Hn := by exact_mod_cast h_step_38948
  have h_step_8325 : (1 : ℝ) ≤ h_step_33572 := by linarith [mul_pos aux_sym_9449 (by linarith : (0 : ℝ) < ρ₀)]
  have hDF : d.D F ≤ ∑ v, B v + 240 * (k * t * (ρ₀ + 1)) ^ 2 * Real.log (2 * Hn) +
      80 * (k * t) * (h_step_15821 + 8 * (ρ₀ + 1)) * Real.log (48 * (k * t) * (ρ₀ + 1)) := by
    rw [hFE]
    refine h_step_2240.trans ?_
    have h1 : ∑ v, d.D (E.z v) ≤ ∑ v, B v := Finset.sum_le_sum fun v _ => h_step_11302 v
    have h_step_34656 : (k : ℝ) * h_step_33572 ≤ 2 * (k * t * (ρ₀ + 1)) :=
      calc (k : ℝ) * h_step_33572 ≤ k * (2 * t * (ρ₀ + 1)) := mul_le_mul_of_nonneg_left h_step_3997 aux_sym_6142.le
        _ = 2 * (k * t * (ρ₀ + 1)) := by ring
    have hL : 0 ≤ Real.log (2 * (Hn : ℝ)) := Real.log_nonneg (by linarith)
    have h2 : 60 * ((k : ℝ) * h_step_33572) ^ 2 * Real.log (2 * (E.H : ℝ)) ≤
        240 * (k * t * (ρ₀ + 1)) ^ 2 * Real.log (2 * Hn) := by
      change 60 * ((k : ℝ) * h_step_33572) ^ 2 * Real.log (2 * (Hn : ℝ)) ≤ _
      have hsq : ((k : ℝ) * h_step_33572) ^ 2 ≤ 4 * (k * t * (ρ₀ + 1)) ^ 2 := by
        have h0 : 0 ≤ (k : ℝ) * h_step_33572 := by positivity
        calc ((k : ℝ) * h_step_33572) ^ 2 ≤ (2 * (k * t * (ρ₀ + 1))) ^ 2 := pow_le_pow_left₀ h0 h_step_34656 2
          _ = 4 * (k * t * (ρ₀ + 1)) ^ 2 := by ring
      have := mul_le_mul_of_nonneg_right hsq hL
      linarith
    have h3 : 80 * (k : ℝ) * (t * h_step_15821 + 4 * h_step_33572) * Real.log (24 * k * h_step_33572) ≤
        80 * (k * t) * (h_step_15821 + 8 * (ρ₀ + 1)) * Real.log (48 * (k * t) * (ρ₀ + 1)) := by
      have hpos : (0 : ℝ) < 24 * k * h_step_33572 := by positivity
      have h_step_28299 : Real.log (24 * k * h_step_33572) ≤ Real.log (48 * (k * t) * (ρ₀ + 1)) :=
        Real.log_le_log hpos (by linarith)
      have h_step_46413 : 0 ≤ Real.log (24 * k * h_step_33572) := Real.log_nonneg (by
        have := one_le_mul_of_one_le_of_one_le (by exact_mod_cast hk : (1 : ℝ) ≤ k) h_step_8325
        linarith)
      have ha : 0 ≤ (k : ℝ) * (t * h_step_15821 + 4 * h_step_33572) := by positivity
      have hb : (k : ℝ) * (t * h_step_15821 + 4 * h_step_33572) ≤ k * t * (h_step_15821 + 8 * (ρ₀ + 1)) := by linarith
      calc 80 * (k : ℝ) * (t * h_step_15821 + 4 * h_step_33572) * Real.log (24 * k * h_step_33572)
          = 80 * ((k : ℝ) * (t * h_step_15821 + 4 * h_step_33572)) * Real.log (24 * k * h_step_33572) := by ring
        _ ≤ 80 * (k * t * (h_step_15821 + 8 * (ρ₀ + 1))) * Real.log (48 * (k * t) * (ρ₀ + 1)) := by
          apply mul_le_mul (by linarith) h_step_28299 h_step_46413 (by positivity)
        _ = 80 * (k * t) * (h_step_15821 + 8 * (ρ₀ + 1)) * Real.log (48 * (k * t) * (ρ₀ + 1)) := by ring
    linarith
  have h_step_25964 : |F.aux_sym_181| ≤ 2 * k := by
    rw [h_step_10805]
    calc |∑ v, (Z (nd v)).aux_sym_181| ≤ ∑ v, |(Z (nd v)).aux_sym_181| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _v : Fin k, (2 : ℝ) := Finset.sum_le_sum fun v _ => by rw [aux_sym_5944]; exact h_step_17109 v
      _ = 2 * k := by simp [mul_comm]
  have hmono : ∀ {x : A.M.F} {r r' : ℝ}, aux_sym_740 x r → r ≤ r' → aux_sym_740 x r' := fun {x r r'} h hr =>
    ⟨top_unique (by rw [← h.1]; exact x.anti (by linarith)), fun a ha => h.2 a (by linarith)⟩
  have h_step_53081 : (k : ℝ) * R' ≤ k * (R + 3) := mul_le_mul_of_nonneg_left h_step_29233 aux_sym_6142.le
  refine ⟨F.aux_sym_2728, ⟨h_step_30989.aux_sym_366 _, aux_sym_6440.aux_eq_zero_lem_991 (aux_eq_lem_4943 A) F, ?_, ?_⟩, ?_⟩
  · refine hmono (h_step_19478.aux_sym_366 (-F.aux_sym_181)) ?_
    rw [abs_neg]
    linarith
  · have hc : d.D F.aux_sym_2728 = d.D F := by simpa [aux_sym_6440.aux_sym_2728] using d.aux_sym_2338 1 (-F.aux_sym_181) F
    rw [hc]
    exact hDF
  set aux_sym_1882 := (Finset.univ : Finset (Fin k × Fin k)).filter (fun aux_sym_3482 => aux_sym_3482.1 ≠ aux_sym_3482.2) with h_step_12206
  set cr : Fin k × Fin k → ℤ := fun aux_sym_3482 => aux_sym_9587 aux_sym_3482.1 0 0 * aux_sym_9587 aux_sym_3482.2 0 1 - aux_sym_9587 aux_sym_3482.1 0 1 * aux_sym_9587 aux_sym_3482.2 0 0 with h_step_36781
  have hm1 := AuxNs26.mem_of_finset_lem_74 ω aux_sym_1882 (fun aux_sym_3482 => Real.log |(cr aux_sym_3482 : ℝ)| / ω.Λ)
    (fun aux_sym_3482 P => ¬ ((P : ℕ) : ℤ) ∣ cr aux_sym_3482)
    fun aux_sym_3482 hvw => MatrixLogNs2.aux_lem_7048 ω (hap (Finset.mem_filter.1 hvw).2)
  have aux_sym_3668 := AuxNs26.mem_of_finset_lem_74 ω Finset.univ (fun v => Real.log |(aux_sym_9587 v 0 1 : ℝ)| / ω.Λ)
    (fun v P => ¬ ((P : ℕ) : ℤ) ∣ aux_sym_9587 v 0 1) fun v _ => MatrixLogNs2.aux_lem_7048 ω (hoff v)
  have h_step_28969 : (0 : ℝ) < R' := by linarith
  set K := δ ^ 2 / (4 * k * R') with h_step_23840
  have hK : 0 < K := by positivity
  have aux_sym_1236 := AuxNs26.lt_of_log_sum_lem ω aux_sym_3986 h_step_10247 hK (h_step_29427 ω.S)
  have hm := AuxNs26.AuxNs6603.aux_decl_400 ω (AuxNs26.AuxNs6603.aux_decl_400 ω hm1 aux_sym_3668) aux_sym_1236
  refine AuxNs26.AuxNs6603.mono ω hm ?_ ?_
  · have h_step_16911 : (k : ℝ) ≤ S := by nlinarith [mul_nonneg aux_sym_6142.le h_step_12408]
    have h_step_5965 : (k : ℝ) * R' ≤ S := by linarith
    have hS1 : (1 : ℝ) ≤ S := by linarith
    have h_step_33535 : S ^ 2 ≤ S ^ 7 := pow_le_pow_right₀ hS1 (by norm_num)
    have h_step_51428 : S ^ 3 ≤ S ^ 7 := pow_le_pow_right₀ hS1 (by norm_num)
    have e1 : ∑ aux_sym_3482 ∈ aux_sym_1882, Real.log |(cr aux_sym_3482 : ℝ)| / ω.Λ ≤ δ / 3 := by
      rw [← Finset.sum_div]
      apply MatrixLogNs2.aux_le_lem_9905 hS hδ hΛ
      have hcard : (aux_sym_1882.card : ℝ) ≤ S ^ 2 := by
        have h1 : aux_sym_1882.card ≤ k * k := (Finset.card_filter_le _ _).trans (by simp)
        have h2 : (aux_sym_1882.card : ℝ) ≤ k * k := by exact_mod_cast h1
        nlinarith
      calc ∑ aux_sym_3482 ∈ aux_sym_1882, Real.log |(cr aux_sym_3482 : ℝ)| ≤ ∑ aux_sym_3482 ∈ aux_sym_1882, (1 + 2 * S) :=
            Finset.sum_le_sum fun aux_sym_3482 hvw =>
              (MatrixLogNs2.log_le_of_matrix_lem_6 h_step_38948 (hH _) (hH _) (hap (Finset.mem_filter.1 hvw).2)).trans
                (by linarith)
        _ = aux_sym_1882.card * (1 + 2 * S) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ S ^ 2 * (1 + 2 * S) := mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = S ^ 2 + 2 * S ^ 3 := by ring
        _ ≤ 10 ^ 5 * S ^ 7 := by linarith
    have e2 : ∑ v, Real.log |(aux_sym_9587 v 0 1 : ℝ)| / ω.Λ ≤ δ / 3 := by
      rw [← Finset.sum_div]
      apply MatrixLogNs2.aux_le_lem_9905 hS hδ hΛ
      calc ∑ v, Real.log |(aux_sym_9587 v 0 1 : ℝ)| ≤ ∑ _v : Fin k, S :=
            Finset.sum_le_sum fun v _ => (MatrixLogNs2.log_le_of_matrix_lem_2 (hH v) (hoff v)).trans aux_sym_5417
        _ = k * S := by simp
        _ ≤ S * S := mul_le_mul_of_nonneg_right h_step_16911 hS0.le
        _ = S ^ 2 := by ring
        _ ≤ 10 ^ 5 * S ^ 7 := by linarith [pow_pos hS0 7]
    have hD : ∑ v, d.D (Z (nd v)) ≤ S := by
      simp only [aux_sym_5944]
      exact (Finset.sum_le_sum fun v _ => h_step_11302 v).trans hB
    have h_step_43976 : (0 : ℝ) < k * R' := mul_pos aux_sym_6142 h_step_28969
    have h_step_14704 : 0 ≤ Real.log (2 * Hn * k * R') := by
      apply Real.log_nonneg
      have h1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      have h2 : (1 : ℝ) ≤ R' := by linarith
      have := one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (by linarith : (1 : ℝ) ≤ 2 * Hn) h1) h2
      linarith
    have hL : Real.log (2 * Hn * k * R') ≤ 2 * S + 1 := by
      rw [show (2 : ℝ) * Hn * k * R' = (2 * Hn) * (k * R') by ring,
        Real.log_mul (by positivity) h_step_43976.ne', Real.log_mul (by norm_num) (by positivity)]
      have := Real.log_le_sub_one_of_pos h_step_43976
      linarith [Real.log_two_lt_d9]
    have hX : ∑ v, d.D (Z (nd v)) + 2000 * ((k : ℝ) * R') ^ 2 * Real.log (2 * Hn * k * R') ≤
        5000 * S ^ 3 := by
      have hsq : ((k : ℝ) * R') ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ h_step_43976.le h_step_5965 2
      have h1 : ((k : ℝ) * R') ^ 2 * Real.log (2 * Hn * k * R') ≤ S ^ 2 * (2 * S + 1) :=
        mul_le_mul hsq hL h_step_14704 (by positivity)
      have hS2 : 100 * S ^ 2 ≤ S ^ 3 := by
        calc 100 * S ^ 2 ≤ S * S ^ 2 := mul_le_mul_of_nonneg_right hS (sq_nonneg S)
          _ = S ^ 3 := by ring
      have h_step_24237 : 100 * S ≤ S ^ 2 := by
        calc 100 * S ≤ S * S := mul_le_mul_of_nonneg_right hS hS0.le
          _ = S ^ 2 := by ring
      linarith
    have aux_sym_7858 := MatrixLogNs2.aux_le_lem_3156 hS hδ hΛ h_step_43976 h_step_5965 hX
    linarith
  · rintro P - ⟨⟨hP1, hP2⟩, h_step_9506⟩ aux_sym_3183 hinj aux_sym_10077 s hs hs1 aux_sym_5578
    have h_step_8187 : Pairwise fun v w => ¬ ((P : ℕ) : ℤ) ∣ aux_sym_9587 v 0 0 * aux_sym_9587 w 0 1 - aux_sym_9587 v 0 1 * aux_sym_9587 w 0 0 :=
      fun v w hvw => hP1 (v, w) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hvw⟩)
    have h_step_21208 : ∀ v, ¬ ((P : ℕ) : ℤ) ∣ aux_sym_9587 v 0 0 * (0, 1).1 + aux_sym_9587 v 0 1 * (0, 1).2 := fun v => by
      simpa using hP2 v (Finset.mem_univ v)
    set h_step_48239 : OnePoint (aux_sym_7243 P) → (A.res P).M.F := fun x => A.auxDef_6224 P (z (Function.invFun aux_sym_3183 x))
      with h_step_51033
    have h_step_27525 : ∀ v, h_step_48239 (aux_sym_3183 v) = A.auxDef_6224 P (Z (nd v)) := fun v => by
      simp only [h_step_51033, Function.leftInverse_invFun hinj v, aux_sym_5944]
    have h_step_20283 := h_step_42539 P h_step_8187 h_step_21208 aux_sym_3183 aux_sym_10077 h_step_48239 h_step_27525 s (by simp [hs1])
    have hint : aux_sym_10283 (P : ℕ) (Finset.univ.image aux_sym_3183) h_step_48239 s = aux_decl_476 aux_sym_3183 h_step_48239 R' s := by
      unfold aux_decl_476
      refine aux_eq_lem_4451 (P : ℕ) _ h_step_48239 s fun x hx => ?_
      obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hx
      rw [h_step_27525, aux_sym_5944]
      exact aux_sym_279.aux_lem_9393 P (hzint v)
    have aux_sym_1538 : dist (A.auxDef_6224 P F) (aux_decl_476 aux_sym_3183 h_step_48239 R' s) ≤ δ := by
      have hlt : 4 * k * R' * aux_sym_3986 P < δ ^ 2 := by
        have h := h_step_9506
        rw [h_step_23840, lt_div_iff₀ (by positivity)] at h
        linarith
      by_contra hgt
      push Not at hgt
      have := pow_lt_pow_left₀ hgt aux_sym_6035.le two_ne_zero
      linarith
    set G := aux_sym_10283 (P : ℕ) (Finset.univ.image aux_sym_3183) aux_sym_5578 s with h_step_15761
    have aux_sym_5488 : dist (aux_decl_476 aux_sym_3183 h_step_48239 R' s) G ≤ ∑ v, dist (A.auxDef_6224 P (y v)) (aux_sym_5578 (aux_sym_3183 v)) + 2 * k := by
      rw [← hint]
      refine (dist_sum_le_lem_6 (P : ℕ) _ h_step_48239 aux_sym_5578 s).trans ?_
      rw [Finset.sum_image fun v _ w _ h => hinj h]
      calc ∑ v, dist (h_step_48239 (aux_sym_3183 v)) (aux_sym_5578 (aux_sym_3183 v)) ≤ ∑ v, (dist (A.auxDef_6224 P (y v)) (aux_sym_5578 (aux_sym_3183 v)) + 2) := by
            refine Finset.sum_le_sum fun v _ => ?_
            rw [h_step_27525, aux_sym_5944]
            have h1 := aux_lem_20003 P (z v) (y v)
            have h2 := dist_triangle (A.auxDef_6224 P (z v)) (A.auxDef_6224 P (y v)) (aux_sym_5578 (aux_sym_3183 v))
            linarith [h_step_52794 v]
        _ = ∑ v, dist (A.auxDef_6224 P (y v)) (aux_sym_5578 (aux_sym_3183 v)) + 2 * k := by
            rw [Finset.sum_add_distrib]
            simp [mul_comm]
    have h_step_15664 : G.aux_sym_181 = ∑ v, (aux_sym_5578 (aux_sym_3183 v)).aux_sym_181 := by
      rw [h_step_15761, sum_eq_lem_879, Finset.sum_image fun v _ w _ h => hinj h]
    have h_step_16459 : aux_sym_127 ((A.res P).M.Sub Unit) = 1 := (A.res P).mass
    rw [Lift.aux_eq_lem_12875]
    calc dist (A.auxDef_6224 P F).aux_sym_2728 G ≤ dist (A.auxDef_6224 P F).aux_sym_2728 G.aux_sym_2728 + dist G.aux_sym_2728 G := dist_triangle _ _ _
      _ ≤ dist (A.auxDef_6224 P F) G + |G.aux_sym_181| :=
          add_le_add (aux_sym_6440.dist_le_lem_184 h_step_16459 _ _) (le_of_eq (Lift.dist_eq_lem_154 h_step_16459 G))
      _ ≤ dist (A.auxDef_6224 P F) (aux_decl_476 aux_sym_3183 h_step_48239 R' s) + dist (aux_decl_476 aux_sym_3183 h_step_48239 R' s) G + |G.aux_sym_181| := by
          gcongr
          exact dist_triangle _ _ _
      _ ≤ _ := by
          rw [h_step_15664]
          linarith

end aux_sym_9833
