module
public import Proofs.Measure.MeasureGaloisNumberField380
public import Proofs.Prime.PrimeLogNnrealEq2
public import Proofs.Galois.GaloisNumberFieldLogLe14
public import Proofs.Measure.MeasureGaloisNumberFieldLe397
public import Proofs.Matrix.MatrixLogNnreal2
public import Proofs.Measure.MeasureFilterDistEqZero4
public import Proofs.Measure.MeasureMatrixDet34
public import Proofs.Measure.MeasureGaloisNumberFieldEq146
public import Proofs.Measure.MeasureGaloisNumberFieldLe405
public import Proofs.Galois.GaloisNumberFieldMatrix43
public import Proofs.Galois.GaloisNumberFieldMatrixLe22

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]


set_option maxHeartbeats 800000 in
open Classical in
theorem dist_log_eq_zero_of_matrix_lem_2 (w : AuxNs1686 L) (ω : AuxNs26) {S δ : ℝ} (hS : 100 ≤ S) (hω : w.AuxStruct101 ω)
    (hc : w.aux_sym_9065 ≤ S) (hδ : 1 / S ≤ δ) (hδ₁ : δ ≤ 1) {k : ℕ} (hk : 1 ≤ k)
    (aux_sym_9587 : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)) (aux_sym_6395 : ∀ v, (aux_sym_9587 v).det = 1)
    (hap : Pairwise fun v v' => aux_sym_9587 v 0 0 * aux_sym_9587 v' 0 1 - aux_sym_9587 v 0 1 * aux_sym_9587 v' 0 0 ≠ 0) {Hn : ℕ} (h_step_38948 : 1 ≤ Hn)
    (hH : ∀ v i j, NumberField.house ((aux_sym_9587 v i j : 𝓞 L) : L) ≤ Hn) (aux_sym_5417 : Real.log Hn ≤ S)
    (hoff : ∀ v, aux_sym_9587 v 0 1 ≠ 0) {u : w.W.M.F} (aux_sym_4002 : w.AuxNs1526 u) {h_step_15821 : ℝ} (hu : aux_sym_740 u h_step_15821) {t ρ₀ : ℝ}
    (ht : 1 ≤ t) (h_step_8417 : 1 ≤ ρ₀) {y : Fin k → w.W.M.F} {R : ℝ} {B : Fin k → ℝ}
    (hy : ∀ v, w.IsRat (y v) R (B v))
    (h_step_37640 : ∀ v a, u.step (a / t + ρ₀) ≤ (y v).step a ∧ (y v).step a ≤ u.step (a / t - ρ₀))
    (hρ : (k : ℝ) * (R + 3) ≤ S) (hB : ∑ v, B v ≤ S) (hΛ : S ^ 20 ≤ ω.Λ) :
    ∃ x, w.IsRat x (k * (R + 3) + 2 * k)
        (∑ v, B v + 4 * w.aux_sym_9065 * (k * t * (ρ₀ + 1)) ^ 2 * Real.log (2 * Hn) +
          w.aux_sym_9065 * (k * t) * (h_step_15821 + 8 * (ρ₀ + 1)) * Real.log (48 * (k * t) * (ρ₀ + 1))) ∧
      ω.AuxNs6603 δ fun P => ∀ hP : P ∈ w.aux_sym_5458, ∀ nd : Fin k → OnePoint (aux_sym_7243 P), Function.Injective nd →
        (∀ v, matrixRingHomDef_4 (w.ι P hP) (aux_sym_9587 v) (aux_sym_10033.aux_sym_283 (nd v)) = 0) → ∀ s : OnePoint (aux_sym_7243 P),
        s ∉ Set.range nd → (aux_sym_10033.aux_sym_283 s).1 = 0 → ∀ z : OnePoint (aux_sym_7243 P) → (w.A.res P).M.F,
          dist (w.aux_sym_27 P x) (aux_sym_10283 (P : ℕ) (Finset.univ.image nd) z s) ≤
            ∑ v, dist (w.aux_sym_27 P (y v)) (z (nd v)) + 2 * k + δ + |∑ v, (z (nd v)).aux_sym_181| := by
  have aux_sym_6142 : (0 : ℝ) < k := by exact_mod_cast hk
  have h_step_11741 : aux_sym_127 (w.W.M.Sub Unit) = 1 := by rw [aux_sym_3844.aux_sym_10508]; exact w.W.mass
  have h_step_12408 : 0 ≤ R := MatrixLogNs2.aux_le_lem_2880 h_step_11741 (hy ⟨0, hk⟩).range
  have h_step_45499 : 0 ≤ h_step_15821 := MatrixLogNs2.aux_le_lem_2880 h_step_11741 hu
  have hS0 : 0 < S := by linarith
  have aux_sym_6035 : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have h_step_35407 : 0 ≤ w.aux_sym_9065 := by linarith [w.fld_2853.hundred]
  have aux_sym_6653 : (0 : ℝ) ≤ Fintype.card w.D := by positivity
  have h_step_17771 : (Fintype.card w.D : ℝ) ≤ S := w.card_le_lem_138.trans hc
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
    fun v => dist_le_lem_76 w (hy v) one_pos h_step_25986
  simp only [mul_one] at h_step_52794 h_step_17109 h_step_22372
  unfold AuxNs751 at h_step_22372
  have hzint : ∀ v, aux_sym_10033.AuxNs2652 (z v) R' := fun v => MatrixLogNs2.aux_lem_32095 (h_step_55564 v)
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  set nd : Fin k → OnePoint L := fun v => GaloisNumberFieldNs120.matrixDef_244 (algebraMap (𝓞 L) L) (aux_sym_9587 v) with h_step_22977
  have hnd : ∀ v, matrixRingHomDef_4 (algebraMap (𝓞 L) L) (aux_sym_9587 v) (aux_sym_10033.aux_sym_283 (nd v)) = 0 := fun v =>
    GaloisNumberFieldNs120.eq_zero_of_matrix_ring_hom_lem_2 _ (aux_sym_9587 v)
  have h_step_40971 : Function.Injective nd := GaloisNumberFieldNs120.injective_of_matrix_lem_4 hap
  set Z : OnePoint L → w.W.M.F := fun s => z (Function.invFun nd s) with h_step_28647
  have aux_sym_5944 : ∀ v, Z (nd v) = z v := fun v => by simp only [h_step_28647, Function.leftInverse_invFun h_step_40971 v]
  set s₀ : OnePoint L := ((0 : L) : OnePoint L) with h_step_50689
  have h_step_50548 : aux_sym_10033.aux_sym_283 s₀ = (0, 1) := rfl
  have h_step_43009 : ∀ v, aux_sym_9587 v 0 0 * (0, 1).1 + aux_sym_9587 v 0 1 * (0, 1).2 ≠ 0 := fun v => by simpa using hoff v
  have h_step_12313 : (1 : ℝ) ≤ Hn := by exact_mod_cast h_step_38948
  have aux_sym_8602 : NumberField.house (((0 : 𝓞 L) : L)) ≤ Hn := by
    have := NumberField.house_intCast (K := L) 0
    simp only [Int.cast_zero, abs_zero] at this
    simp only [map_zero, ZeroMemClass.coe_zero, this]
    positivity
  have h_step_23650 : NumberField.house (((1 : 𝓞 L) : L)) ≤ Hn := by
    have := NumberField.house_intCast (K := L) 1
    simp only [Int.cast_one, abs_one] at this
    have e1 : ((1 : 𝓞 L) : L) = 1 := map_one (algebraMap (𝓞 L) L)
    rw [e1, this]
    exact_mod_cast h_step_38948
  have hcop : IsCoprime ((0, 1) : 𝓞 L × 𝓞 L).1 ((0, 1) : 𝓞 L × 𝓞 L).2 := isCoprime_zero_left.2 isUnit_one
  obtain ⟨h_step_30989, h_step_19478, h_step_10805, aux_sym_3986, h_step_10247, h_step_29427, h_step_42539⟩ :=
    dist_log_of_matrix_lem w (p := (0, 1)) aux_sym_9587 aux_sym_6395 hap h_step_38948 hH hcop aux_sym_8602 h_step_23650 h_step_43009 nd hnd Z
      (fun v => by rw [aux_sym_5944]; exact h_step_45221 v) (fun v => by rw [aux_sym_5944]; exact hzint v) s₀ (by simp [h_step_50548])
  set F := aux_decl_476 nd Z R' s₀ with h_step_29193
  let E : w.AuxNs4061 k :=
    { matrixDetDef_15 w aux_sym_9587 aux_sym_6395 hap z R' hzint with
      aux_sym_9587 := aux_sym_9587
      cast := fun _ => rfl
      one := aux_sym_6395
      fin := h_step_45221
      H := Hn
      one_le := h_step_38948
      bound := hH }
  have aux_sym_5603 : E.aux_sym_10349 (0, 1) := by
    have h := of_matrix_det_lem_11 w aux_sym_6395 hap hcop h_step_43009 z R' hzint
    simpa using h
  have hFE : F = E.aux_sym_347 (0, 1) := by
    have h := eq_of_matrix_det_lem_15 w aux_sym_6395 hap hcop h_step_43009 (nd := nd) (fun v => hnd v) (N := Finset.univ.image nd)
      (fun u => by simp) Z (R := R') (fun v => by rw [aux_sym_5944]; exact hzint v) (s := s₀) (by simp [h_step_50548])
    rw [h_step_29193]
    unfold aux_decl_476
    rw [h]
    have key : ∀ (y₁ : Fin k → w.W.M.F) (h₁ : ∀ v, aux_sym_10033.AuxNs2652 (y₁ v) R'), y₁ = z →
        (matrixDetDef_15 w aux_sym_9587 aux_sym_6395 hap y₁ R' h₁).aux_sym_347 (((0 : 𝓞 L) : L), ((1 : 𝓞 L) : L)) = E.aux_sym_347 (0, 1) := by
      rintro y₁ h₁ rfl
      simp only [map_zero, map_one, ZeroMemClass.coe_zero, OneMemClass.coe_one]
      rfl
    exact key _ _ (funext aux_sym_5944)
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
  have h_step_11341 : w.AuxNs1526 (t' • u) := by
    refine ⟨aux_sym_4002.1.subset ?_, fun a => ?_⟩
    · rintro _ ⟨a, rfl⟩
      exact ⟨a / t, (aux_sym_5024 a).symm⟩
    · rw [aux_sym_5024]
      exact aux_sym_4002.2 _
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
  have h_step_2240 := log_sum_le_lem_27 w hk E aux_sym_5603 (u := t' • u) (R := t * h_step_15821) (ρ := h_step_33572) (by rw [h_step_23184]; omega)
    h_step_11341 (hu.smul t') hlo hhi
  have hDF : w.aux_decl_136 F ≤ ∑ v, B v + 4 * w.aux_sym_9065 * (k * t * (ρ₀ + 1)) ^ 2 * Real.log (2 * Hn) +
      w.aux_sym_9065 * (k * t) * (h_step_15821 + 8 * (ρ₀ + 1)) * Real.log (48 * (k * t) * (ρ₀ + 1)) := by
    rw [hFE]
    refine h_step_2240.trans ?_
    have h1 : ∑ v, w.aux_decl_136 (E.z v) ≤ ∑ v, B v := Finset.sum_le_sum fun v _ => h_step_11302 v
    have h2 := GaloisNumberFieldNs6.log_le_lem_860 (c := w.aux_sym_9065) (k := (k : ℝ)) (h_step_15821 := h_step_15821) (Hn := (Hn : ℝ)) h_step_35407
      (by exact_mod_cast hk) ht h_step_8417 h_step_45499 h_step_12313 h_step_4139 h_step_3997
    change _ + w.aux_sym_9065 * ((k : ℝ) * h_step_33572) ^ 2 * Real.log (2 * (Hn : ℝ)) +
      w.aux_sym_9065 * k * (t * h_step_15821 + 4 * h_step_33572) * Real.log (24 * k * h_step_33572) ≤ _
    linarith
  have h_step_25964 : |F.aux_sym_181| ≤ 2 * k := by
    rw [h_step_10805]
    calc |∑ v, (Z (nd v)).aux_sym_181| ≤ ∑ v, |(Z (nd v)).aux_sym_181| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _v : Fin k, (2 : ℝ) := Finset.sum_le_sum fun v _ => by rw [aux_sym_5944]; exact h_step_17109 v
      _ = 2 * k := by simp [mul_comm]
  have h_step_53081 : (k : ℝ) * R' ≤ k * (R + 3) := mul_le_mul_of_nonneg_left h_step_29233 aux_sym_6142.le
  refine ⟨F.aux_sym_2728, (Ext.IsRat.aux_sym_2728 h_step_30989 h_step_19478).mono (by linarith) hDF, ?_⟩
  set aux_sym_1882 := (Finset.univ : Finset (Fin k × Fin k)).filter (fun aux_sym_3482 => aux_sym_3482.1 ≠ aux_sym_3482.2) with h_step_12206
  set cr : Fin k × Fin k → 𝓞 L := fun aux_sym_3482 => aux_sym_9587 aux_sym_3482.1 0 0 * aux_sym_9587 aux_sym_3482.2 0 1 - aux_sym_9587 aux_sym_3482.1 0 1 * aux_sym_9587 aux_sym_3482.2 0 0 with h_step_36781
  have h_step_43562 : (1 : ℝ) ≤ 2 * (Hn : ℝ) ^ 2 := by nlinarith
  have hm1 := AuxNs26.mem_of_finset_lem_74 ω aux_sym_1882 (fun _ => (Fintype.card w.D : ℝ) * Real.log (2 * (Hn : ℝ) ^ 2) / ω.Λ)
    (fun aux_sym_3482 P => ∀ hP : P ∈ w.aux_sym_5458, w.ι P hP (cr aux_sym_3482) ≠ 0)
    fun aux_sym_3482 hvw => w.log_card_ne_zero_of_number_field_lem hω (hap (Finset.mem_filter.1 hvw).2)
      (GaloisNumberFieldNs6.number_field_le_of_matrix_lem_2 (hH aux_sym_3482.1) (hH aux_sym_3482.2)) h_step_43562
  have aux_sym_3668 := AuxNs26.mem_of_finset_lem_74 ω Finset.univ (fun _ => (Fintype.card w.D : ℝ) * Real.log Hn / ω.Λ)
    (fun v P => ∀ hP : P ∈ w.aux_sym_5458, w.ι P hP (aux_sym_9587 v 0 1) ≠ 0) fun v _ => w.log_card_ne_zero_of_number_field_lem hω (hoff v) (hH v 0 1) h_step_12313
  have h_step_28969 : (0 : ℝ) < R' := by linarith
  set K := δ ^ 2 / (4 * k * R') with h_step_23840
  have hK : 0 < K := by positivity
  have aux_sym_1236 := w.card_lt_of_finset_sum_lem_2 hω aux_sym_3986 h_step_10247 h_step_29427 hK
  have hm := AuxNs26.AuxNs6603.aux_decl_400 ω (AuxNs26.AuxNs6603.aux_decl_400 ω hm1 aux_sym_3668) aux_sym_1236
  refine AuxNs26.AuxNs6603.mono ω hm ?_ ?_
  · have h_step_16911 : (k : ℝ) ≤ S := by nlinarith [mul_nonneg aux_sym_6142.le h_step_12408]
    have h_step_5965 : (k : ℝ) * R' ≤ S := by linarith
    have hS1 : (1 : ℝ) ≤ S := by linarith
    have h_step_33535 : S ^ 2 ≤ S ^ 7 := pow_le_pow_right₀ hS1 (by norm_num)
    have h_step_51428 : S ^ 3 ≤ S ^ 7 := pow_le_pow_right₀ hS1 (by norm_num)
    have h_step_45833 : S ^ 4 ≤ S ^ 7 := pow_le_pow_right₀ hS1 (by norm_num)
    have h_step_51101 : 0 ≤ Real.log (Hn   : ℝ) := Real.log_nonneg h_step_12313
    have h_step_11388 : Real.log (2 * (Hn  : ℝ) ^ 2) ≤ 1 + 2 * S := by
      rw [Real.log_mul (by norm_num)  (by positivity), Real.log_pow]
      push_cast
      linarith [Real.log_two_lt_d9]
    have h_step_27933 : 0 ≤ Real.log (2    * (Hn : ℝ) ^ 2) := Real.log_nonneg h_step_43562
    have e1 : ∑ h_step_46000 ∈ aux_sym_1882, (Fintype.card w.D : ℝ) * Real.log (2 * (Hn : ℝ) ^ 2) / ω.Λ ≤ δ / 3 := by
      rw [Finset.sum_const, nsmul_eq_mul, ← mul_div_assoc]
      apply MatrixLogNs2.aux_le_lem_9905 hS hδ hΛ
      have hcard : (aux_sym_1882.card : ℝ) ≤ S ^ 2 := by
        have h1 : aux_sym_1882.card ≤ k * k := (Finset.card_filter_le _ _).trans (by simp)
        have h2 : (aux_sym_1882.card : ℝ) ≤ k * k := by exact_mod_cast h1
        nlinarith
      calc (aux_sym_1882.card : ℝ) * ((Fintype.card w.D : ℝ) * Real.log (2 * (Hn : ℝ) ^ 2))
          ≤ S ^ 2 * (S * (1 + 2 * S)) :=
            mul_le_mul hcard (mul_le_mul h_step_17771 h_step_11388 h_step_27933 hS0.le) (by positivity) (by positivity)
        _ = S ^ 3 + 2 * S ^ 4 := by ring
        _ ≤ 10 ^ 5 * S ^ 7 := by linarith [pow_pos hS0 7]
    have e2 : ∑ _v : Fin k, (Fintype.card w.D : ℝ) * Real.log Hn / ω.Λ ≤ δ / 3 := by
      rw [Finset.sum_const, nsmul_eq_mul, ← mul_div_assoc]
      apply MatrixLogNs2.aux_le_lem_9905 hS hδ hΛ
      rw [Finset.card_univ, Fintype.card_fin]
      calc (k : ℝ) * ((Fintype.card w.D : ℝ) * Real.log Hn) ≤ S * (S * S) :=
            mul_le_mul h_step_16911 (mul_le_mul h_step_17771 aux_sym_5417 h_step_51101 hS0.le) (by positivity) hS0.le
        _ = S ^ 3 := by ring
        _ ≤ 10 ^ 5 * S ^ 7 := by linarith [pow_pos hS0 7]
    have hD : ∑ v, w.aux_decl_136 (Z (nd v)) ≤ S := by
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
    have hX : ∑ v, w.aux_decl_136 (Z (nd v)) + w.aux_sym_9065 * ((k : ℝ) * R') ^ 2 * Real.log (2 * Hn * k * R') ≤
        5 * S ^ 4 := by
      have hsq : ((k : ℝ) * R') ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ h_step_43976.le h_step_5965 2
      have h1 : ((k : ℝ) * R') ^ 2 * Real.log (2 * Hn * k * R') ≤ S ^ 2 * (2 * S + 1) :=
        mul_le_mul hsq hL h_step_14704 (by positivity)
      have h2 : w.aux_sym_9065 * (((k : ℝ) * R') ^ 2 * Real.log (2 * Hn * k * R')) ≤ S * (S ^ 2 * (2 * S + 1)) :=
        mul_le_mul hc h1 (by positivity) hS0.le
      have h_step_31469 : S ≤ S ^ 4 := by
        calc S = S ^ 1 := (pow_one S).symm
          _ ≤ S ^ 4 := pow_le_pow_right₀ hS1 (by norm_num)
      have h_step_50159 : S ^ 3 ≤ S ^ 4 := pow_le_pow_right₀ hS1 (by norm_num)
      have e : S * (S ^ 2 * (2 * S + 1)) = 2 * S ^ 4 + S ^ 3 := by ring
      have e' : w.aux_sym_9065 * ((k : ℝ) * R') ^ 2 * Real.log (2 * Hn * k * R') =
          w.aux_sym_9065 * (((k : ℝ) * R') ^ 2 * Real.log (2 * Hn * k * R')) := by ring
      linarith
    have aux_sym_7858 := GaloisNumberFieldNs6.aux_le_lem_3156 hS hδ hΛ h_step_43976 h_step_5965 aux_sym_6653 h_step_17771 hX
    have h_step_25258 : (Fintype.card w.D : ℝ) * (2 * k * R' * (∑ v, w.aux_decl_136 (Z (nd v)) +
        w.aux_sym_9065 * ((k : ℝ) * R') ^ 2 * Real.log (2 * Hn * k * R'))) / (K * ω.Λ) ≤ δ / 3 := by
      rw [h_step_23840]
      have aux_sym_2758 : (4 : ℝ) * k * R' = 4 * (k * R') := by ring
      rw [aux_sym_2758]
      have ee' : (2 : ℝ) * k * R' = 2 * (k * R') := by ring
      rw [ee']
      exact aux_sym_7858
    linarith
  · rintro P - ⟨⟨hP1, hP2⟩, h_step_9506⟩ hP aux_sym_3183 hinj aux_sym_10077 s hs hs1 aux_sym_5578
    have h_step_8187 : Pairwise fun v v' => (w.auxDef_7721 P hP).1.ι (aux_sym_9587 v 0 0 * aux_sym_9587 v' 0 1 - aux_sym_9587 v 0 1 * aux_sym_9587 v' 0 0) ≠ 0 :=
      fun v v' h_step_51869 => hP1 (v, v') (Finset.mem_filter.2 ⟨Finset.mem_univ _, h_step_51869⟩) hP
    have h_step_21208 : ∀ v, (w.auxDef_7721 P hP).1.ι (aux_sym_9587 v 0 0 * (0, 1).1 + aux_sym_9587 v 0 1 * (0, 1).2) ≠ 0 := fun v => by
      show w.ι P hP (aux_sym_9587 v 0 0 * (0, 1).1 + aux_sym_9587 v 0 1 * (0, 1).2) ≠ 0
      simpa using hP2 v (Finset.mem_univ v) hP
    set h_step_48239 : OnePoint (aux_sym_7243 P) → (w.A.res P).M.F := fun x => w.aux_sym_27 P (z (Function.invFun aux_sym_3183 x))
      with h_step_51033
    have h_step_15397 : ∀ v, h_step_48239 (aux_sym_3183 v) = w.aux_sym_27 P (z v) := fun v => by
      simp only [h_step_51033, Function.leftInverse_invFun hinj v]
    have h_step_27525 : ∀ v, h_step_48239 (aux_sym_3183 v) = w.auxDef_6224 (w.auxDef_7721 P hP) (Z (nd v)) := fun v => by
      rw [h_step_15397, aux_sym_5944, w.aux_sym_4429 hP]
    have h_step_20283 := h_step_42539 (w.auxDef_7721 P hP) h_step_8187 h_step_21208 aux_sym_3183 aux_sym_10077 h_step_48239 h_step_27525 s
      (by show (aux_sym_10033.aux_sym_283 s).1 * w.ι P hP 1 = (aux_sym_10033.aux_sym_283 s).2 * w.ι P hP 0; rw [hs1]; simp)
    have h_step_44896 : dist (w.auxDef_6224 (w.auxDef_7721 P hP) F) (aux_decl_476 aux_sym_3183 h_step_48239 R' s) ^ 2 ≤
        4 * k * R' * aux_sym_3986 (w.auxDef_7721 P hP) := h_step_20283
    have hint : aux_sym_10283 (P : ℕ) (Finset.univ.image aux_sym_3183) h_step_48239 s = aux_decl_476 aux_sym_3183 h_step_48239 R' s := by
      unfold aux_decl_476
      refine aux_eq_lem_4451 (P : ℕ) _ h_step_48239 s fun x hx => ?_
      obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hx
      rw [h_step_15397]
      exact w.aux_lem_27502 hP (hzint v)
    have h_step_47959 : dist (w.auxDef_6224 (w.auxDef_7721 P hP) F) (aux_decl_476 aux_sym_3183 h_step_48239 R' s) ≤ δ := by
      have hlt : 4 * k * R' * aux_sym_3986 (w.auxDef_7721 P hP) < δ ^ 2 := by
        have h := h_step_9506 hP
        rw [h_step_23840, lt_div_iff₀ (by positivity)] at h
        linarith
      by_contra hgt
      push Not at hgt
      have := pow_lt_pow_left₀ hgt aux_sym_6035.le two_ne_zero
      linarith
    have aux_sym_1538 : dist (w.aux_sym_27 P F) (aux_decl_476 aux_sym_3183 h_step_48239 R' s) ≤ δ := by
      rw [w.aux_sym_4429 hP]
      exact h_step_47959
    set G := aux_sym_10283 (P : ℕ) (Finset.univ.image aux_sym_3183) aux_sym_5578 s with h_step_15761
    have aux_sym_5488 : dist (aux_decl_476 aux_sym_3183 h_step_48239 R' s) G ≤ ∑ v, dist (w.aux_sym_27 P (y v)) (aux_sym_5578 (aux_sym_3183 v)) + 2 * k := by
      rw [← hint]
      refine (dist_sum_le_lem_6 (P : ℕ) _ h_step_48239 aux_sym_5578 s).trans ?_
      rw [Finset.sum_image fun v _ v' _ h => hinj h]
      calc ∑ v, dist (h_step_48239 (aux_sym_3183 v)) (aux_sym_5578 (aux_sym_3183 v)) ≤ ∑ v, (dist (w.aux_sym_27 P (y v)) (aux_sym_5578 (aux_sym_3183 v)) + 2) := by
            refine Finset.sum_le_sum fun v _ => ?_
            rw [h_step_15397]
            have h1 := w.dist_le_lem_245 P (z v) (y v)
            have h2 := dist_triangle (w.aux_sym_27 P (z v)) (w.aux_sym_27 P (y v)) (aux_sym_5578 (aux_sym_3183 v))
            linarith [h_step_52794 v]
        _ = ∑ v, dist (w.aux_sym_27 P (y v)) (aux_sym_5578 (aux_sym_3183 v)) + 2 * k := by
            rw [Finset.sum_add_distrib]
            simp [mul_comm]
    have h_step_15664 : G.aux_sym_181 = ∑ v, (aux_sym_5578 (aux_sym_3183 v)).aux_sym_181 := by
      rw [h_step_15761, sum_eq_lem_879, Finset.sum_image fun v _ v' _ h => hinj h]
    have h_step_16459 : aux_sym_127 ((w.A.res P).M.Sub Unit) = 1 := (w.A.res P).mass
    rw [w.aux_eq_lem_16332 P]
    calc dist (w.aux_sym_27 P F).aux_sym_2728 G ≤ dist (w.aux_sym_27 P F).aux_sym_2728 G.aux_sym_2728 + dist G.aux_sym_2728 G := dist_triangle _ _ _
      _ ≤ dist (w.aux_sym_27 P F) G + |G.aux_sym_181| :=
          add_le_add (aux_sym_6440.dist_le_lem_184 h_step_16459 _ _) (le_of_eq (Lift.dist_eq_lem_154 h_step_16459 G))
      _ ≤ dist (w.aux_sym_27 P F) (aux_decl_476 aux_sym_3183 h_step_48239 R' s) + dist (aux_decl_476 aux_sym_3183 h_step_48239 R' s) G + |G.aux_sym_181| := by
          gcongr
          exact dist_triangle _ _ _
      _ ≤ _ := by
          rw [h_step_15664]
          linarith

end aux_sym_9833.Field.AuxNs305
