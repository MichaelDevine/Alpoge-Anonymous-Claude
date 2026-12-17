module
public import Proofs.Measure.MeasureGaloisNumberField348
public import Proofs.Measure.MeasureGaloisNumberField313
public import Proofs.Measure.MeasureGaloisNumberField320
public import Proofs.Measure.MeasurableLe
public import Proofs.General.AuxLemmas1444

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field

private theorem measurable_lem_118 (k : ℕ) (lam : ℝ) : Measurable (aux_sym_9833.auxDef_1231 k lam) :=
  (((measurable_const.min ((measurable_id.mul_const _).div_const _)).const_mul 2).sub_const 1).sub
    ((measurable_id.const_mul 2).div_const _)

private theorem aux_le_lem_7619 {k : ℕ} (hk : 1 ≤ k) {lam : ℝ} (aux_sym_6910 : 0 < lam) (μ : ℝ) :
    aux_sym_9833.auxDef_1231 k lam μ ≤ 1 := by
  unfold aux_sym_9833.auxDef_1231
  rcases le_total 0 μ with hμ | hμ
  · have h1 : min 1 (μ * k / lam) ≤ 1 := min_le_left _ _
    have h2 : 0 ≤ 2 * μ / lam := div_nonneg (by linarith) aux_sym_6910.le
    linarith
  · have h1 : min 1 (μ * k / lam) ≤ μ * k / lam := min_le_right _ _
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have h3 : μ * k ≤ μ * 1 := mul_le_mul_of_nonpos_left hk' hμ
    have h2 : μ * k / lam ≤ μ / lam := by
      rw [div_le_div_iff_of_pos_right aux_sym_6910]
      linarith
    have h4 : 2 * μ / lam = 2 * (μ / lam) := by ring
    linarith

private theorem aux_le_lem_3695 {k : ℕ} (hk : 1 ≤ k) {lam : ℝ} (aux_sym_6910 : 0 < lam) (D N m : ℕ) (μ : ℝ) :
    (aux_sym_9833.aux_sym_338 (aux_sym_9833.auxDef_1231 k lam) (1 / (2 * D)) N m μ : ℝ) ≤ N / 4 := by
  have he : (0 : ℝ) ≤ 1 / (2 * D) := by positivity
  show ((AuxNs5789.aux_sym_338 (aux_sym_9833.auxDef_1231 k lam μ) (1 / (2 * D)) N m).toNNReal : ℝ) ≤ N / 4
  rw [Real.coe_toNNReal _ (AuxNs5789.aux_le_lem_5804 _ _ _ _)]
  exact AuxNs5789.aux_le_lem_10187 (aux_le_lem_7619 hk aux_sym_6910 μ) he N m

private theorem aux_lem_29108 {k : ℕ} (hk : 1 ≤ k) {lam : ℝ} (aux_sym_6910 : 0 < lam) {D n : ℕ}
    (hD : 1 ≤ D) (h_step_30864 : D ≤ n) (N : ℕ) : AuxNs5949 n (aux_sym_9833.aux_sym_338 (aux_sym_9833.auxDef_1231 k lam) (1 / (2 * D)) N) := by
  have he : (0 : ℝ) ≤ 1 / (2 * D) := by positivity
  refine ⟨fun m => (AuxNs5789.measurable_lem_155 (measurable_lem_118 k lam) _ N m).real_toNNReal,
    ⟨(N / 4 : ℝ).toNNReal, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · exact Real.toNNReal_le_toNNReal (AuxNs5789.aux_le_lem_10187 (aux_le_lem_7619 hk aux_sym_6910 μ) he N m)
  · exact Real.toNNReal_le_toNNReal (AuxNs5789.aux_lem_11652 he N (Nat.le_succ m))
  · funext μ
    show (AuxNs5789.aux_sym_338 (aux_sym_9833.auxDef_1231 k lam μ) (1 / (2 * D)) N m).toNNReal = 0
    rw [AuxNs5789.aux_eq_zero_lem_238 (aux_le_lem_7619 hk aux_sym_6910 μ) hD N (h_step_30864.trans hm), Real.toNNReal_zero]

private theorem nnreal_lem_44 (n : ℕ) : AuxNs5949 n (0 : ℕ → ℝ → ℝ≥0) :=
  ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩

private theorem of_nnreal_lem_62 {n : ℕ} {a b : ℕ → ℝ → ℝ≥0} (ha : AuxNs5949 n a) (hb : AuxNs5949 n b) :
    AuxNs5949 n (a + b) := by
  obtain ⟨ham, ⟨A, hA⟩, h_step_21690, h_step_48051⟩ := ha
  obtain ⟨aux_sym_4348, ⟨B, hB⟩, h_step_53368, hbz⟩ := hb
  refine ⟨fun m => (ham m).add (aux_sym_4348 m), ⟨A + B, fun m μ => add_le_add (hA m μ) (hB m μ)⟩,
    fun m μ => add_le_add (h_step_21690 m μ) (h_step_53368 m μ), fun m hm => ?_⟩
  rw [Pi.add_apply, h_step_48051 m hm, hbz m hm, add_zero]

private theorem of_nnreal_lem_443 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : AuxNs5949 n a) (t : ℝ≥0) :
    AuxNs5949 n (t • a) := by
  obtain ⟨ham, ⟨A, hA⟩, h_step_21690, h_step_48051⟩ := ha
  refine ⟨fun m => (ham m).const_smul t, ⟨t * A, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · exact mul_le_mul_of_nonneg_left (hA m μ) (zero_le : (0 : ℝ≥0) ≤ t)
  · exact mul_le_mul_of_nonneg_left (h_step_21690 m μ) (zero_le : (0 : ℝ≥0) ≤ t)
  · rw [Pi.smul_apply, h_step_48051 m hm, _root_.smul_zero]

private theorem sum_mem_of_nnreal_finset_lem_4 {n : ℕ} (s : Finset ℕ) {a : ℕ → ℕ → ℝ → ℝ≥0}
    (ha : ∀ B ∈ s, AuxNs5949 n (a B)) : AuxNs5949 n (∑ B ∈ s, a B) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact nnreal_lem_44 n
  | insert B s hB ih =>
    rw [Finset.sum_insert hB]
    exact of_nnreal_lem_62 (ha B (Finset.mem_insert_self B s))
      (ih fun B' hB' => ha B' (Finset.mem_insert_of_mem hB'))

private theorem of_log_nnreal_lem_4 {ω : AuxNs26} {S : ℝ} {n : ℕ} {r : ℕ → ℝ → ℝ≥0} (hr : AuxNs5949 n r)
    (hrS : ∀ m μ, (r m μ : ℝ) ≤ S) (hS : 1 ≤ S) (hn : ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S) :
    AuxNs2219 ω S n (fun (_ : Nat.Primes) (_ : Unit) => r) :=
  ⟨fun _ _ => ⟨fun _ => hr, fun _ => hrS⟩, by simpa using hS, hn⟩

private theorem log_le_lem_420 {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : AuxNs1686 L}
    {ω : AuxNs26} {S : ℝ} {n q : ℕ} (hS : 1 ≤ S) (hq : w.AuxNs2627 ω S n (fun _ : Unit => q)) :
    ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S := by
  intro P hP
  have h_step_8840 : 4 * (P : ℝ) ^ n * S ^ 20 ≤ q := (hq ()).2 P hP
  have hP1 : (1 : ℝ) ≤ P := by exact_mod_cast P.2.one_lt.le
  have hpos : (0 : ℝ) < (P : ℝ) ^ n := pow_pos (by linarith) n
  have h4 : (1 : ℝ) ≤ 4 * S ^ 20 := by
    have : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ hS
    linarith
  have h5 := mul_le_mul_of_nonneg_left h4 hpos.le
  have h1 : (P : ℝ) ^ n ≤ q := by linarith
  have h_step_12648 : (Fintype.card w.D : ℝ) * Real.log (q : ℝ) ≤ S := (hq ()).1
  have aux_sym_1386 : (1 : ℝ) ≤ q := (one_le_pow₀ hP1).trans h1
  have h_step_46413 : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg aux_sym_1386
  have aux_sym_8036 : Nonempty w.D := Module.Basis.index_nonempty w.ω
  have hd : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast Fintype.card_pos_iff.mpr aux_sym_8036
  have hlq : Real.log (q : ℝ) ≤ S := by nlinarith
  calc (n : ℝ) * Real.log P = Real.log ((P : ℝ) ^ n) := (Real.log_pow _ _).symm
    _ ≤ Real.log q := Real.log_le_log hpos h1
    _ ≤ S := hlq

theorem log_sqrt_le_lem_43 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (hR : logSqrtDef_2 L) :
    ∃ c : ℕ, ∀ (w : AuxNs1686 L) (ω : AuxNs26) (β : L ≃ₐ[ℚ] L) (S G aux_sym_899 z : ℝ)
    (Y n k q : ℕ) [NeZero q] (s : Finset ℕ) (lam : ℕ → ℝ) (D N : ℕ → ℕ) (wt : ℕ → ℝ≥0),
    w.AuxNs6363 ω S G → w.aux_sym_9065 ≤ aux_sym_899 → w.AuxNs1736 ω Y (S ^ c)⁻¹ → 2 ≤ aux_sym_899 → Real.log S ≤ aux_sym_899 → Real.log G ≤ aux_sym_899 →
    Real.log Y ≤ aux_sym_899 → (n : ℝ) ≤ Real.sqrt S → S ^ c ≤ k → w.AuxNs2627 ω S n (fun _ : Unit => q) → 1 ≤ z →
    Real.log q ≤ z → z ≤ Real.sqrt S → (s.card : ℝ) ≤ S →
    (∀ B ∈ s, 2 ≤ D B ∧ 2 * D B + 5 ≤ n ∧ (N B : ℝ) ≤ Real.sqrt S ∧ ((k : ℝ) * S) ^ c ≤ lam B / k ∧
      lam B ^ c ≤ Y ∧ lam B ^ 3 ≤ G ∧ (wt B : ℝ) ≤ S ∧ wt B * (10 * N B / S) ≤ 1 / 2 ∧
      N B * lam B * z * aux_sym_899 ^ c ≤ G) →
    ∑ B ∈ s, (wt B : ℝ) * N B ≤ S →
    ∑ B ∈ s, wt B * (N B * lam B * z * aux_sym_899 ^ c) ≤ G →
    w.AuxNs346 ω S n
      (fun (_ : Nat.Primes) (_ : Unit) =>
        ∑ B ∈ s, wt B • aux_sym_9833.aux_sym_338 (aux_sym_9833.auxDef_1231 k (lam B)) (1 / (2 * D B)) (N B)) β
      (fun _ => q) (∑ B ∈ s, wt B * (N B * lam B * z * aux_sym_899 ^ c) + S ^ 30)
      (∑ B ∈ s, (wt B * (10 * N B / S) + 1 / S) + 1 / S) := by
  obtain ⟨c, hc⟩ := hR
  refine ⟨c, ?_⟩
  intro w ω β S G aux_sym_899 z Y n k q _ s lam D N wt hreg aux_sym_10160 h_step_12496 hL h_step_8232 h_step_22934 h_step_22339 hn hk hq hz h_step_50983 h_step_3067 hs hB h_step_22641
    h_step_31584
  have hS : (100 : ℝ) ≤ S := hreg.1.1
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hS0 : (0 : ℝ) < S := by linarith
  have aux_sym_6640 : 1 ≤ k := by
    have : (1 : ℝ) ≤ S ^ c := one_le_pow₀ hS1
    exact_mod_cast this.trans hk
  have aux_sym_6142 : (0 : ℝ) < k := by exact_mod_cast aux_sym_6640
  have aux_sym_6910 : ∀ B ∈ s, 0 < lam B := fun B hBs =>
    (div_pos_iff_of_pos_right aux_sym_6142).mp (lt_of_lt_of_le (pow_pos (mul_pos aux_sym_6142 hS0) c) (hB B hBs).2.2.2.1)
  have hnl := log_le_lem_420 hS1 hq
  have hsq : (10 : ℝ) ≤ Real.sqrt S := by
    nlinarith [Real.sqrt_nonneg S, Real.mul_self_sqrt hS0.le]
  have h_step_13399 : ∀ B ∈ s, 10 * (N B : ℝ) ≤ S := fun B hBs => by
    have h := mul_le_mul hsq (hB B hBs).2.2.1 (Nat.cast_nonneg _) (Real.sqrt_nonneg S)
    rw [Real.mul_self_sqrt hS0.le] at h
    exact h
  have hinv : 1 / S ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) hS
  have hst : ∀ B ∈ s, AuxNs5949 n (aux_sym_9833.aux_sym_338 (aux_sym_9833.auxDef_1231 k (lam B)) (1 / (2 * D B)) (N B)) :=
    fun B hBs => aux_lem_29108 aux_sym_6640 (aux_sym_6910 B hBs) (by have := (hB B hBs).1; omega)
      (by have := (hB B hBs).2.1; omega) (N B)
  have h_step_19891 : ∀ B ∈ s, ∀ m μ,
      (aux_sym_9833.aux_sym_338 (aux_sym_9833.auxDef_1231 k (lam B)) (1 / (2 * D B)) (N B) m μ : ℝ) ≤ N B := fun B hBs m μ => by
    have h := aux_le_lem_3695 aux_sym_6640 (aux_sym_6910 B hBs) (D B) (N B) m μ
    have : (0 : ℝ) ≤ N B := Nat.cast_nonneg _
    linarith
  have h_step_35341 : ∀ B ∈ s, (wt B : ℝ) * N B ≤ S := fun B hBs =>
    (Finset.single_le_sum (f := fun B => (wt B : ℝ) * N B)
      (fun i _ => mul_nonneg (NNReal.coe_nonneg _) (Nat.cast_nonneg _)) hBs).trans h_step_22641
  have h_step_32011 : ∀ B ∈ s, AuxNs2219 ω S n (fun (_ : Nat.Primes) (_ : Unit) =>
      wt B • aux_sym_9833.aux_sym_338 (aux_sym_9833.auxDef_1231 k (lam B)) (1 / (2 * D B)) (N B)) := by
    intro B hBs
    refine of_log_nnreal_lem_4 (of_nnreal_lem_443 (hst B hBs) (wt B)) (fun m μ => ?_) hS1 hnl
    rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
    exact (mul_le_mul_of_nonneg_left (h_step_19891 B hBs m μ) (NNReal.coe_nonneg _)).trans (h_step_35341 B hBs)
  have h_step_12338 : ∀ B ∈ s, w.AuxNs346 ω S n (fun (_ : Nat.Primes) (_ : Unit) =>
      wt B • aux_sym_9833.aux_sym_338 (aux_sym_9833.auxDef_1231 k (lam B)) (1 / (2 * D B)) (N B)) β
      (fun _ => q) (wt B * (N B * lam B * z * aux_sym_899 ^ c)) (wt B * (10 * N B / S) + 1 / S) := by
    intro B hBs
    obtain ⟨hD, h_step_30864, hN, aux_sym_8910, h_step_5984, h_step_40934, h_step_53232, hwe, h_step_41074⟩ := hB B hBs
    have h1 := hc w ω β S G aux_sym_899 z (lam B) Y n (D B) (N B) k q hreg aux_sym_10160 h_step_12496 hL h_step_8232 h_step_22934 h_step_22339 hD h_step_30864 hn hN hk
      aux_sym_8910 h_step_5984 h_step_40934 hq hz h_step_50983 h_step_3067
    have ha : AuxNs2219 ω S n
        (fun (_ : Nat.Primes) (_ : Unit) => aux_sym_9833.aux_sym_338 (aux_sym_9833.auxDef_1231 k (lam B)) (1 / (2 * D B)) (N B)) :=
      of_log_nnreal_lem_4 (hst B hBs) (fun m μ => by linarith [h_step_19891 B hBs m μ, h_step_13399 B hBs]) hS1 hnl
    have hca : AuxNs2219 ω S n (wt B • fun (_ : Nat.Primes) (_ : Unit) =>
        aux_sym_9833.aux_sym_338 (aux_sym_9833.auxDef_1231 k (lam B)) (1 / (2 * D B)) (N B)) :=
      h_step_32011 B hBs
    have he : 10 * (N B : ℝ) / S ≤ 1 := by
      rw [div_le_one hS0]
      exact h_step_13399 B hBs
    exact aux_sym_9833.Field.AuxNs305.AuxNs1686.AuxNs346.smul hreg ha h_step_53232 hca hq h_step_41074 he (by linarith) h1
  have heq : (∑ B ∈ s, fun (_ : Nat.Primes) (_ : Unit) =>
      wt B • aux_sym_9833.aux_sym_338 (aux_sym_9833.auxDef_1231 k (lam B)) (1 / (2 * D B)) (N B)) =
      fun (_ : Nat.Primes) (_ : Unit) =>
        ∑ B ∈ s, wt B • aux_sym_9833.aux_sym_338 (aux_sym_9833.auxDef_1231 k (lam B)) (1 / (2 * D B)) (N B) := by
    funext P α
    simp only [Finset.sum_apply]
  have h_step_44816 : AuxNs2219 ω S n (∑ B ∈ s, fun (_ : Nat.Primes) (_ : Unit) =>
      wt B • aux_sym_9833.aux_sym_338 (aux_sym_9833.auxDef_1231 k (lam B)) (1 / (2 * D B)) (N B)) := by
    rw [heq]
    refine of_log_nnreal_lem_4
      (sum_mem_of_nnreal_finset_lem_4 s fun B hBs => of_nnreal_lem_443 (hst B hBs) (wt B)) (fun m μ => ?_) hS1 hnl
    rw [Finset.sum_apply, Finset.sum_apply, NNReal.coe_sum]
    refine le_trans (Finset.sum_le_sum fun B hBs => ?_) h_step_22641
    rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
    exact mul_le_mul_of_nonneg_left (h_step_19891 B hBs m μ) (NNReal.coe_nonneg _)
  have h_step_27561 : ∀ B ∈ s, (wt B : ℝ) * (N B * lam B * z * aux_sym_899 ^ c) ≤ G := fun B hBs => by
    have h_step_18726 : 0 ≤ z := by linarith
    have h_step_14704 : 0 ≤ aux_sym_899 ^ c := pow_nonneg (by linarith) c
    exact (Finset.single_le_sum (f := fun B => (wt B : ℝ) * (N B * lam B * z * aux_sym_899 ^ c))
      (fun i hi => mul_nonneg (NNReal.coe_nonneg _) (mul_nonneg (mul_nonneg (mul_nonneg
        (Nat.cast_nonneg _) (aux_sym_6910 i hi).le) h_step_18726) h_step_14704)) hBs).trans h_step_31584
  have hsum := aux_sym_9833.Field.AuxNs305.AuxNs1686.AuxNs346.aux_sym_39 hreg s hs (β := β)
    (a := fun B => fun (_ : Nat.Primes) (_ : Unit) =>
      wt B • aux_sym_9833.aux_sym_338 (aux_sym_9833.auxDef_1231 k (lam B)) (1 / (2 * D B)) (N B))
    (B := fun B => (wt B : ℝ) * (N B * lam B * z * aux_sym_899 ^ c)) (e := fun B => wt B * (10 * N B / S) + 1 / S)
    h_step_32011 h_step_44816 hq h_step_27561 h_step_31584 (fun B hBs => by linarith [(hB B hBs).2.2.2.2.2.2.2.1]) h_step_12338
  rw [← heq]
  exact hsum

end aux_sym_9833.Field.AuxNs305
