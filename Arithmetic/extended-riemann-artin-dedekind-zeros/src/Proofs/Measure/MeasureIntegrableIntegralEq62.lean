module

public import Proofs.Measure.MeasureGaloisIntermediateField3
public import Proofs.Measure.MeasurableMeasureIntegralIff4
public import Proofs.Matrix.MatrixDetFinsetMem
public import Proofs.Measure.MeasureGaloisNumberFieldEq18
public import Proofs.Measure.MeasureZmodPrime68

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace aux_sym_10207.AuxNs214.MeasureIntegrableNs29

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

theorem aux_eq_lem_5656 {R : Type*} [CommRing R] {r : ℕ} (s : R) (Z : Fin (r + 1) → R) :
    AuxNs829.aux_sym_8814 (-s) (AuxNs829.aux_sym_8814 s Z) = Z := by
  unfold AuxNs829.aux_sym_8814
  rw [Matrix.mulVec_mulVec, AuxNs829.aux_eq_lem_11843, neg_add_cancel, AuxNs829.aux_eq_lem_9915, Matrix.one_mulVec]

theorem aux_eq_lem_5719 {R : Type*} [CommRing R] {r : ℕ} (s : R) (Z : Fin (r + 1) → R) :
    AuxNs829.aux_sym_8814 s (AuxNs829.aux_sym_8814 (-s) Z) = Z := by
  unfold AuxNs829.aux_sym_8814
  rw [Matrix.mulVec_mulVec, AuxNs829.aux_eq_lem_11843, add_neg_cancel, AuxNs829.aux_eq_lem_9915, Matrix.one_mulVec]

theorem aux_le_lem_2961 (g : ℤ → ℕ) (h η : ℝ) (j : ℕ) (μ : ℝ) : aux_sym_2427.aux_sym_3831 (aux_sym_2427.aux_decl_583 g) h η j μ ≤ 1 := by
  simp only [aux_sym_2427.aux_sym_3831, aux_sym_2427.aux_decl_583]
  split_ifs <;> simp

theorem aux_lem_20649 {β₀ η h : ℝ} {n : ℕ} {g : ℤ → ℕ} (hg : auxDef_10122 β₀ η n g) (hη : 0 < η) (hh : 0 < h)
    (k' : ℕ) {j : ℕ} {μ : ℝ} (aux_sym_8036 : aux_sym_2427.aux_sym_3831 (aux_sym_2427.aux_decl_583 fun k => g k - k') h η j μ ≠ 0) :
    j < n ∧ h < μ ∧ μ ≤ h * Real.exp β₀ := by
  simp only [aux_sym_2427.aux_sym_3831, aux_sym_2427.aux_decl_583] at aux_sym_8036
  by_cases hμ : 0 < μ
  swap
  · rw [if_neg hμ] at aux_sym_8036
    exact absurd rfl aux_sym_8036
  rw [if_pos hμ] at aux_sym_8036
  set x := Real.log (μ / h) / η with hx
  set k : ℤ := ⌈x⌉ - 1 with hk
  by_cases hj : j < g k - k'
  swap
  · rw [if_neg hj] at aux_sym_8036
    exact absurd rfl aux_sym_8036
  have hgk : g k ≠ 0 := by omega
  obtain ⟨aux_sym_6142, h_step_55275⟩ := hg.2 k hgk
  have hgn := hg.1 k
  have hx0 : 0 < x := Int.one_le_ceil_iff.1 (by omega)
  have hx1 : x ≤ (k : ℝ) + 1 := by
    have h1 := Int.le_ceil x
    have h2 : ((⌈x⌉ : ℤ) : ℝ) = (k : ℝ) + 1 := by rw [hk]; push_cast; ring
    linarith
  have h_step_27654 : 0 < μ / h := div_pos hμ hh
  have h_step_13788 : Real.log (μ / h) = x * η := by rw [hx]; field_simp
  have h_step_17229 : 0 < Real.log (μ / h) := by rw [h_step_13788]; exact mul_pos hx0 hη
  have aux_sym_2961 : Real.log (μ / h) ≤ β₀ := by
    have := mul_le_mul_of_nonneg_right hx1 hη.le
    rw [h_step_13788]
    linarith
  have he := Real.exp_log h_step_27654
  refine ⟨by omega, ?_, ?_⟩
  · have h1 : 1 < μ / h := by
      rw [← he, ← Real.exp_zero]
      exact Real.exp_lt_exp.2 h_step_17229
    exact (one_lt_div hh).1 h1
  · have h1 : μ / h ≤ Real.exp β₀ := by
      rw [← he]
      exact Real.exp_le_exp.2 aux_sym_2961
    rw [div_le_iff₀ hh] at h1
    linarith

theorem aux_lem_24601 {β₀ η : ℝ} {n m : ℕ} {g : ℤ → ℕ} (hg : auxDef_10122 β₀ η n g) (hη : 0 < η) (hnm : n ≤ m)
    (k' : ℕ) : (aux_sym_2427.aux_decl_583 fun k => g k - k').AuxNs149 m 0 (auxDef_7627 β₀ η) := by
  refine ⟨fun k a b hab => ?_, fun j k => ?_, fun j k hj => ?_, fun j k aux_sym_8036 => ?_⟩
  · simp only [aux_sym_2427.aux_decl_583]
    split_ifs <;> first | exact le_rfl | exact zero_le_one | (exfalso; omega)
  · simp only [aux_sym_2427.aux_decl_583]
    split_ifs <;> simp
  · simp only [aux_sym_2427.aux_decl_583]
    have := hg.1 k
    rw [if_neg (by omega)]
  · simp only [aux_sym_2427.aux_decl_583] at aux_sym_8036
    by_cases hj : j < g k - k'
    · obtain ⟨aux_sym_6142, h_step_55275⟩ := hg.2 k (by omega)
      refine ⟨aux_sym_6142, ?_⟩
      unfold auxDef_7627
      rw [Int.lt_ceil, lt_div_iff₀ hη]
      linarith
    · rw [if_neg hj] at aux_sym_8036
      exact absurd rfl aux_sym_8036

theorem sum_mem_of_nnreal_finset_lem_6 {m : ℕ} {ι : Type} (t : Finset ι) {a : ι → ℕ → ℝ → ℝ≥0} (ha : ∀ i, AuxNs5949 m (a i)) :
    AuxNs5949 m (∑ i ∈ t, a i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact ⟨fun _ => measurable_const, ⟨0, fun _ _ => by simp⟩, fun _ _ => by simp, fun _ _ => rfl⟩
  | insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact (ha i).add ih

section AuxNs5479

variable {N n M : ℕ} (f : Fin N → ℤ → ℕ) (h η : ℝ)

theorem nnreal_sum_lem_3 (r : ℕ) (β : Fin N × Fin n × Fin M) (i : Fin (r + 1)) (j : ℕ) (μ : ℝ) :
    aux_sym_3673 (n := n) f h η r β i j μ =
      ((r - (i : ℕ) : ℕ) : ℝ≥0) * aux_sym_2427.aux_sym_3831 (aux_sym_2427.aux_decl_583 fun k => f β.1 k - β.2.1) h η j μ +
        ∑ k' : Fin n, aux_sym_2427.aux_sym_3831 (aux_sym_2427.aux_decl_583 fun k => f β.1 k - k') h η j μ := by
  simp only [aux_sym_3673, nnrealDef_146, aux_sym_9270, nnrealSumDef_2, Finset.sum_apply]

theorem exp_le_lem_155 {β₀ : ℝ} (hw : ∀ t, auxDef_10122 β₀ η n (f t)) (hη : 0 < η) (hh : 0 < h) (r : ℕ)
    (β : Fin N × Fin n × Fin M) (i : Fin (r + 1)) {j : ℕ} {μ : ℝ} (aux_sym_8036 : aux_sym_3673 (n := n) f h η r β i j μ ≠ 0) :
    j < n ∧ h < μ ∧ μ ≤ h * Real.exp β₀ := by
  by_contra hc
  have hz : ∀ k' : ℕ, aux_sym_2427.aux_sym_3831 (aux_sym_2427.aux_decl_583 fun k => f β.1 k - k') h η j μ = 0 := fun k' => by
    by_contra h'
    exact hc (aux_lem_20649 (hw β.1) hη hh k' h')
  apply aux_sym_8036
  rw [nnreal_sum_lem_3]
  simp only [hz, mul_zero, Finset.sum_const_zero, add_zero]

theorem aux_le_lem_5022 (β : Fin N × Fin n × Fin M) (i : Fin (aux_sym_74 n + 1)) (j : ℕ) (μ : ℝ) :
    (aux_sym_3673 (n := n) f h η (aux_sym_74 n) β i j μ : ℝ) ≤ 51 * n := by
  rw [nnreal_sum_lem_3]
  have h1 := aux_le_lem_2961 (fun k => f β.1 k - β.2.1) h η j μ
  have h2 : ∑ k' : Fin n, aux_sym_2427.aux_sym_3831 (aux_sym_2427.aux_decl_583 fun k => f β.1 k - k') h η j μ ≤ n := by
    calc _ ≤ ∑ h_step_42205 : Fin n, (1 : ℝ≥0) := Finset.sum_le_sum fun k' _ => aux_le_lem_2961 _ h η j μ
      _ = n := by simp
  have h3 : ((aux_sym_74 n - (i : ℕ) : ℕ) : ℝ≥0) ≤ 50 * n := by
    have : aux_sym_74 n - (i : ℕ) ≤ 50 * n := by unfold aux_sym_74; omega
    exact_mod_cast this
  have key : ((aux_sym_74 n - (i : ℕ) : ℕ) : ℝ≥0) * aux_sym_2427.aux_sym_3831 (aux_sym_2427.aux_decl_583 fun k => f β.1 k - β.2.1) h η j μ +
      ∑ k' : Fin n, aux_sym_2427.aux_sym_3831 (aux_sym_2427.aux_decl_583 fun k => f β.1 k - k') h η j μ ≤ 51 * n := by
    have h5 := add_le_add (mul_le_mul' h3 h1) h2
    have aux_sym_10106 : (50 * n : ℝ≥0) * 1 + n = 51 * n := by ring
    rw [aux_sym_10106] at h5
    exact h5
  exact_mod_cast key

theorem aux_lem_24893 {β₀ : ℝ} {m : ℕ} (hw : ∀ t, auxDef_10122 β₀ η n (f t)) (hη : 0 < η) (hnm : n ≤ m) (r : ℕ)
    (β : Fin N × Fin n × Fin M) (i : Fin (r + 1)) : AuxNs5949 m (aux_sym_3673 (n := n) f h η r β i) := by
  have e : aux_sym_3673 (n := n) f h η r β i = ((r - (i : ℕ) : ℕ) : ℝ≥0) • aux_sym_9270 f h η β + nnrealSumDef_2 (n := n) f h η β.1 := by
    funext j μ
    rfl
  rw [e]
  refine (AuxNs5949.smul (aux_sym_2427.aux_lem_32991 (aux_lem_24601 (hw β.1) hη hnm _) h η) _).add ?_
  unfold nnrealSumDef_2
  exact sum_mem_of_nnreal_finset_lem_6 _ fun k' => aux_sym_2427.aux_lem_32991 (aux_lem_24601 (hw β.1) hη hnm _) h η

end AuxNs5479

theorem le_of_exp_nnreal_lem_2 {aux_sym_10849 n : ℕ} {a : ℕ → ℝ → ℝ≥0} {C h β : ℝ} (hh : 0 < h) (hβ : 0 ≤ β)
    (hC : ∀ m μ, (a m μ : ℝ) ≤ C) (hs : ∀ m μ, a m μ ≠ 0 → m < n ∧ h < μ ∧ μ ≤ h * Real.exp β) :
    integralNnrealFinsetDef aux_sym_10849 a a ≤ n * (C ^ 2 * β) := by
  set H := h * Real.exp β with hH
  have aux_sym_4586 : h ≤ H := by rw [hH]; exact le_mul_of_one_le_right hh.le (Real.one_le_exp hβ)
  have key : ∀ m, ∫ μ in Set.Ioi (0 : ℝ), (a m μ : ℝ) * a m μ / μ ≤ if m < n then C ^ 2 * β else 0 := by
    intro m
    by_cases hm : m < n
    · rw [if_pos hm]
      have hg : Integrable ((Set.Ioc h H).indicator fun μ => C ^ 2 * μ⁻¹) (volume.restrict (Set.Ioi 0)) := by
        refine (IntegrableOn.integrable_indicator ?_ measurableSet_Ioc).restrict
        exact ((continuousOn_const.mul (continuousOn_inv₀.mono fun μ (hμ : μ ∈ Set.Icc h H) =>
          (ne_of_gt (lt_of_lt_of_le hh hμ.1)))).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
      calc ∫ μ in Set.Ioi (0 : ℝ), (a m μ : ℝ) * a m μ / μ
          ≤ ∫ μ in Set.Ioi (0 : ℝ), (Set.Ioc h H).indicator (fun μ => C ^ 2 * μ⁻¹) μ := by
            refine integral_mono_of_nonneg ?_ hg ?_
            · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
              exact div_nonneg (mul_nonneg (a m μ).2 (a m μ).2) (le_of_lt hμ)
            · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
              have hμ0 : (0 : ℝ) < μ := hμ
              by_cases h0 : a m μ = 0
              · simp only [h0, NNReal.coe_zero, zero_mul, zero_div]
                exact Set.indicator_nonneg
                  (fun x hx => mul_nonneg (sq_nonneg C) (inv_nonneg.2 (lt_trans hh hx.1).le)) μ
              · obtain ⟨-, h1, h2⟩ := hs m μ h0
                show (a m μ : ℝ) * a m μ / μ ≤ (Set.Ioc h H).indicator (fun μ => C ^ 2 * μ⁻¹) μ
                rw [Set.indicator_of_mem (show μ ∈ Set.Ioc h H from ⟨h1, h2⟩), div_eq_mul_inv]
                have ha0 : (0 : ℝ) ≤ a m μ := (a m μ).2
                have aux_sym_10452 := hC m μ
                have hsq : (a m μ : ℝ) * a m μ ≤ C ^ 2 := by nlinarith
                exact mul_le_mul_of_nonneg_right hsq (inv_nonneg.2 hμ0.le)
        _ = C ^ 2 * β := by
            rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
              Set.inter_eq_left.2 (show Set.Ioc h H ⊆ Set.Ioi 0 from fun x hx => lt_trans hh hx.1), ← intervalIntegral.integral_of_le aux_sym_4586,
              intervalIntegral.integral_const_mul, integral_inv_of_pos hh (lt_of_lt_of_le hh aux_sym_4586), hH,
              mul_div_cancel_left₀ _ hh.ne', Real.log_exp]
    · rw [if_neg hm]
      have h0 : ∀ μ, a m μ = 0 := fun μ => by
        by_contra h'
        exact hm (hs m μ h').1
      simp [h0]
  unfold integralNnrealFinsetDef
  calc ∑ m ∈ Finset.range aux_sym_10849, ∫ μ in Set.Ioi (0 : ℝ), (a m μ : ℝ) * a m μ / μ
      ≤ ∑ m ∈ Finset.range aux_sym_10849, (if m < n then C ^ 2 * β else 0) := Finset.sum_le_sum fun m _ => key m
    _ ≤ n * (C ^ 2 * β) := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (sq_nonneg C) hβ)
      have hcard : ((Finset.range aux_sym_10849).filter fun m => m < n).card ≤ n := by
        calc _ ≤ (Finset.range n).card := Finset.card_le_card fun m hm => by
              simp only [Finset.mem_filter, Finset.mem_range] at hm ⊢
              exact hm.2
          _ = n := Finset.card_range n
      exact_mod_cast hcard

theorem aux_le_lem_4588 {N n M d : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M) {β : ℝ} (h_step_45916 : 0 ≤ β) (h_step_10953 : β ≤ 1 / 100) :
    ((N * (n * M) * (aux_sym_74 n + 1) * d : ℕ) : ℝ) * ((n : ℝ) * (((aux_sym_2818 N n M : ℝ) * (51 * n)) ^ 2 * β)) ≤
      2000 * d * (n : ℝ) ^ 4 := by
  rcases Nat.eq_zero_or_pos n with aux_sym_1930 | hnpos
  · subst aux_sym_1930
    simp
  have hX : (0 : ℝ) < ((N * n * M : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (Nat.mul_pos hN hnpos) hM
  have h_step_27993 : ((aux_sym_2818 N n M : ℝ)) ^ 2 = (((N * n * M : ℕ) : ℝ))⁻¹ := by
    unfold aux_sym_2818
    rw [Real.coe_toNNReal _ (Real.rpow_nonneg hX.le _), ← Real.rpow_natCast, ← Real.rpow_mul hX.le,
      show (-(1 / 2 : ℝ)) * ((2 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one]
  have hcast : ((N * (n * M) * (aux_sym_74 n + 1) * d : ℕ) : ℝ) = ((N * n * M : ℕ) : ℝ) * (50 * n + 1) * d := by
    unfold aux_sym_74
    push_cast
    ring
  have h_step_26865 : ((N * n * M : ℕ) : ℝ) * ((N * n * M : ℕ) : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hX.ne'
  have aux_sym_6653 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hnpos
  rw [hcast, mul_pow, h_step_27993]
  calc ((N * n * M : ℕ) : ℝ) * (50 * n + 1) * d * (n * ((((N * n * M : ℕ) : ℝ))⁻¹ * (51 * n) ^ 2 * β))
      = (((N * n * M : ℕ) : ℝ) * ((N * n * M : ℕ) : ℝ)⁻¹) * ((50 * n + 1) * d * n * (51 * n) ^ 2 * β) := by
        ring
    _ = (50 * n + 1) * d * n * (51 * n) ^ 2 * β := by rw [h_step_26865, one_mul]
    _ ≤ (50 * n + 1) * d * n * (51 * n) ^ 2 * (1 / 100) := by gcongr
    _ ≤ 2000 * d * (n : ℝ) ^ 4 := by
        have key : 0 ≤ (d : ℝ) * (n : ℝ) ^ 3 * (6995 * n - 260.1) :=
          mul_nonneg (mul_nonneg aux_sym_6653 (pow_nonneg (by linarith) 3)) (by linarith)
        nlinarith [key]

end aux_sym_10207.AuxNs214.MeasureIntegrableNs29

namespace aux_sym_10207.AuxNs214

open aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem alg_hom_card_le_of_zmod_lem_3 (w : AuxNs1686 L) (sc : AuxStruct286) {N n M : ℕ} (f : Fin N → ℤ → ℕ) (β₀ h η : ℝ)
    (h_step_3053 : AuxNs6111 sc.ω sc.n n f β₀ h η) (hN : 1 ≤ N) (hM : 1 ≤ M) (P : Nat.Primes) (hP : P ∈ sc.ω.S)
    (s : ZMod ((P : ℕ) ^ sc.n))
    (E : ((Fin N × Fin n × Fin M) × Fin (aux_sym_74 n + 1)) × (L ≃ₐ[ℚ] L) → aux_sym_1797 → ZMod ((P : ℕ) ^ sc.n))
    (hE : AuxNs2909 (fun o i => E i o)) :
    aux_sym_2804 (algHomZmodNnrealDef w P sc.n (fun β i => aux_sym_2818 N n M • aux_sym_3673 (n := n) f h η (aux_sym_74 n) β i) (fun _ => s) E) ^ 2 ≤
      2000 * Fintype.card (L ≃ₐ[ℚ] L) * (n : ℝ) ^ 4 := by
  obtain ⟨aux_sym_8602, hη, -, hnn, hwf, hβ, h_step_23650, h_step_18055⟩ := h_step_3053
  have h7 := sc.ω.aux_sym_9979 P hP
  set A : ((Fin N × Fin n × Fin M) × Fin (aux_sym_74 n + 1)) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0 :=
    fun ν => aux_sym_2818 N n M • aux_sym_3673 (n := n) f h η (aux_sym_74 n) ν.1.1 ν.1.2 with hA
  have hU : AuxNs2909 fun o (ν : ((Fin N × Fin n × Fin M) × Fin (aux_sym_74 n + 1)) × (L ≃ₐ[ℚ] L)) =>
      AuxNs829.aux_sym_8814 s (fun i => E ((ν.1.1, i), ν.2) o) ν.1.2 := by
    let Φ : ((((Fin N × Fin n × Fin M) × Fin (aux_sym_74 n + 1)) × (L ≃ₐ[ℚ] L)) → ZMod ((P : ℕ) ^ sc.n)) ≃
        ((((Fin N × Fin n × Fin M) × Fin (aux_sym_74 n + 1)) × (L ≃ₐ[ℚ] L)) → ZMod ((P : ℕ) ^ sc.n)) :=
      { toFun := fun x ν => AuxNs829.aux_sym_8814 s (fun i => x ((ν.1.1, i), ν.2)) ν.1.2
        invFun := fun x ν => AuxNs829.aux_sym_8814 (-s) (fun i => x ((ν.1.1, i), ν.2)) ν.1.2
        left_inv := fun x => by
          funext ν
          show AuxNs829.aux_sym_8814 (-s) (AuxNs829.aux_sym_8814 s fun i => x ((ν.1.1, i), ν.2)) ν.1.2 = x ν
          rw [MeasureIntegrableNs29.aux_eq_lem_5656]
        right_inv := fun x => by
          funext ν
          show AuxNs829.aux_sym_8814 s (AuxNs829.aux_sym_8814 (-s) fun i => x ((ν.1.1, i), ν.2)) ν.1.2 = x ν
          rw [MeasureIntegrableNs29.aux_eq_lem_5719] }
    exact aux_sym_1069.aux_lem_17925 hE Φ
  have hst : ∀ ν, AuxNs5949 sc.n (A ν) := fun ν =>
    (MeasureIntegrableNs29.aux_lem_24893 f h η hwf hη hnn (aux_sym_74 n) ν.1.1 ν.1.2).smul _
  have hip := aux_sym_10207.AuxNs205.MeasureGaloisNs193.sum_eq_of_zmod_nnreal_lem w.aux_sym_345 h7 hst hst
    (E := fun ν o => AuxNs829.aux_sym_8814 s (fun i => E ((ν.1.1, i), ν.2) o) ν.1.2) (by convert hU)
  have hsupp : ∀ ν j μ, A ν j μ ≠ 0 → j < n ∧ h < μ ∧ μ ≤ h * Real.exp (max β₀ 0) := by
    intro ν j μ aux_sym_8036
    have hne' : aux_sym_3673 (n := n) f h η (aux_sym_74 n) ν.1.1 ν.1.2 j μ ≠ 0 := by
      intro h0
      apply aux_sym_8036
      simp [hA, h0]
    obtain ⟨h1, h2, h3⟩ := MeasureIntegrableNs29.exp_le_lem_155 f h η hwf hη aux_sym_8602 (aux_sym_74 n) ν.1.1 ν.1.2 hne'
    exact ⟨h1, h2, h3.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (le_max_left _ _)) aux_sym_8602.le)⟩
  have aux_sym_4200 : Real.exp (max β₀ 0) < 2 := by
    calc Real.exp (max β₀ 0) ≤ Real.exp (1 / 100) := Real.exp_le_exp.2 (max_le hβ (by norm_num))
      _ < Real.exp (Real.log 2) := Real.exp_lt_exp.2 (by have := Real.log_two_gt_d9; linarith)
      _ = 2 := Real.exp_log two_pos
  have aux_sym_4074 : ∀ ν j μ, A ν j μ ≠ 0 → 1 < μ ∧ μ < 2 * h := by
    intro ν j μ aux_sym_8036
    obtain ⟨-, h2, h3⟩ := hsupp ν j μ aux_sym_8036
    have h4 := mul_lt_mul_of_pos_left aux_sym_4200 aux_sym_8602
    exact ⟨lt_of_le_of_lt h_step_23650 h2, by linarith⟩
  have aux_sym_1515 : ∀ ν j μ, (A ν j μ : ℝ) ≤ (aux_sym_2818 N n M : ℝ) * (51 * n) := by
    intro ν j μ
    have h1 := MeasureIntegrableNs29.aux_le_lem_5022 f h η ν.1.1 ν.1.2 j μ
    simp only [hA, Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
    exact mul_le_mul_of_nonneg_left h1 (aux_sym_2818 N n M).2
  have h_step_8739 : ∀ ν, aux_sym_9833.Cone.aux_decl_156 (P : ℕ) sc.n (A ν) (A ν) ≤
      n * (((aux_sym_2818 N n M : ℝ) * (51 * n)) ^ 2 * max β₀ 0) := by
    intro ν
    rw [aux_sym_10207.AuxNs205.MeasureGaloisNs193.eq_of_prime_nnreal_lem_5 w.aux_sym_545 (h_step_18055 P hP) (aux_sym_4074 ν) (aux_sym_4074 ν)]
    exact MeasureIntegrableNs29.le_of_exp_nnreal_lem_2 aux_sym_8602 (le_max_right _ _) (aux_sym_1515 ν) (hsupp ν)
  rw [← aux_sym_2604]
  refine (le_of_eq hip).trans ?_
  calc ∑ ν, aux_sym_9833.Cone.aux_decl_156 (P : ℕ) sc.n (A ν) (A ν)
      ≤ ∑ h_step_15438 : ((Fin N × Fin n × Fin M) × Fin (aux_sym_74 n + 1)) × (L ≃ₐ[ℚ] L),
          (n : ℝ) * (((aux_sym_2818 N n M : ℝ) * (51 * n)) ^ 2 * max β₀ 0) :=
        Finset.sum_le_sum fun ν _ => h_step_8739 ν
    _ = ((N * (n * M) * (aux_sym_74 n + 1) * Fintype.card (L ≃ₐ[ℚ] L) : ℕ) : ℝ) *
          ((n : ℝ) * (((aux_sym_2818 N n M : ℝ) * (51 * n)) ^ 2 * max β₀ 0)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        simp only [Fintype.card_prod, Fintype.card_fin]
    _ ≤ 2000 * Fintype.card (L ≃ₐ[ℚ] L) * (n : ℝ) ^ 4 :=
        MeasureIntegrableNs29.aux_le_lem_4588 hN hM (le_max_right _ _) (max_le hβ (by norm_num))

end aux_sym_10207.AuxNs214
