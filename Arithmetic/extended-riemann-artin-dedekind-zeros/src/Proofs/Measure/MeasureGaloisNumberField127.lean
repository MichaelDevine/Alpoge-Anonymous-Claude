module

public import Proofs.Measure.MeasureGaloisNumberFieldLe
public import Proofs.Measure.MeasureGaloisNumberFieldMem10
public import Proofs.Measure.MeasureGaloisNumberField163
import Proofs.Measure.MeasurableMeasureNumberField4
import Proofs.Measure.MeasureGaloisNumberFieldMem6

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace aux_sym_10207.AuxNs214.AuxNs3052
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_10207.AuxNs214

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000

open Classical in
theorem card_of_log_nnreal_lem_3 {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {S G : ℝ} (hreg : AuxNs6363 sc.ω S G) (hST : S ≤ sc.T)
    (h_step_6125 : sc.e ≤ S⁻¹ ^ 14) (h_step_32063 : sc.τ ≤ aux_sym_358 S) {N k M r : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M) (hk : 1 ≤ k)
    (hr : r = 50 * k) (f : Fin N → ℤ → ℕ) {β₀ h η : ℝ} (h_step_3053 : AuxNs6111 sc.ω sc.n k f β₀ h η)
    {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
    (hcard : ((N * k * M * (r + 1) * Fintype.card D : ℕ) : ℝ) * 26 ≤ S)
    {q : ℕ} [NeZero q] (hq : Real.log q ≤ S) (h_step_34892 : ∀ P ∈ sc.ω.S, 4 * ((P : ℕ) : ℝ) ^ sc.n * S ^ 20 ≤ q)
    {c₀ : ℝ≥0} (hc₀ : (c₀ : ℝ) = ((N * k * M : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)))
    (sc' : AuxStruct286) (h_step_22505 : sc'.ω = sc.ω) (hn' : sc'.n = sc.n) (hT' : S ≤ sc'.T) (aux_sym_7719 : sc'.e ≤ S⁻¹ ^ 14)
    (hτ' : sc'.τ ≤ aux_sym_358 S) {R aux_sym_8132 h_step_37924 : ℝ} (hR : R ≤ S ^ 7) (hε : 0 ≤ h_step_37924) (hε₁ : h_step_37924 ≤ 1) (h_step_36950 : 0 ≤ aux_sym_8132)
    (h_step_30293 : aux_sym_8132 ≤ G)
    (hB : ((Fintype.card D * (r * (r + 1) / 2 + (r + 1) * k) : ℕ) : ℝ) * (c₀ * aux_sym_8132) + S ^ 30 ≤ G)
    (he : ((Fintype.card D * (r * (r + 1) / 2 + (r + 1) * k) : ℕ) : ℝ) * (h_step_37924 + 1 / S) ≤ 1)
    (h_step_48060 : ∀ J : ∀ α : Fin N × Fin k × Fin M, w.AuxNs3805 sc' q (aux_sym_9270 f h η α), w.AuxNs5885 J R aux_sym_8132 h_step_37924)
    (aux_sym_8036 : Nonempty (∀ α : Fin N × Fin k × Fin M, w.AuxNs3805 sc' q (aux_sym_9270 f h η α))) :
    w.AuxNs346 sc.ω S sc.n (fun _ (ν : (Fin N × Fin k × Fin M) × Fin (r + 1) × D) =>
        c₀ • aux_sym_3673 (n := k) f h η r ν.1 ν.2.1) (fun _ => q)
      (((Fintype.card D * (r * (r + 1) / 2 + (r + 1) * k) : ℕ) : ℝ) * (c₀ * aux_sym_8132) + S ^ 30)
      (((Fintype.card D * (r * (r + 1) / 2 + (r + 1) * k) : ℕ) : ℝ) * (h_step_37924 + 1 / S) + 1 / S) := by
  classical
  have aux_sym_6142 : 0 < k := hk
  have hS1 : (1 : ℝ) ≤ S := by have := hreg.1; linarith
  have hS0 : (0 : ℝ) ≤ S := by linarith
  have h_step_36264 : 1 ≤ Fintype.card D := Fintype.card_pos
  have h_step_42529 : 1 ≤ N * k * M := Nat.mul_pos (Nat.mul_pos hN hk) hM
  have hX : ((N * k * M * (r + 1) * Fintype.card D : ℕ) : ℝ) ≤ S := by
    have h0 : (0 : ℝ) ≤ ((N * k * M * (r + 1) * Fintype.card D : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  have h_step_53387 : ∀ m : ℕ, m ≤ 26 * (N * k * M * (r + 1) * Fintype.card D) → (m : ℝ) ≤ S := by
    intro m hm
    have := (Nat.cast_le (α := ℝ)).mpr hm
    push_cast at this hcard ⊢
    linarith
  have h_step_723 : k * (r + 1) ≤ N * k * M * (r + 1) * Fintype.card D := by
    calc k * (r + 1) = 1 * k * 1 * (r + 1) * 1 := by ring
      _ ≤ N * k * M * (r + 1) * Fintype.card D := by gcongr
  have h_step_36334 : (Fintype.card (Fin N × Fin k × Fin M) : ℝ) ≤ S := by
    apply h_step_53387
    simp only [Fintype.card_prod, Fintype.card_fin]
    calc N * (k * M) = N * k * M * 1 * 1 := by ring
      _ ≤ N * k * M * (r + 1) * Fintype.card D := by gcongr <;> omega
      _ ≤ _ := by omega
  have hσ : (Fintype.card ((Fin N × Fin k × Fin M) × Fin (r + 1) × D) : ℝ) ≤ S := by
    apply h_step_53387
    simp only [Fintype.card_prod, Fintype.card_fin]
    calc N * (k * M) * ((r + 1) * Fintype.card D) = N * k * M * (r + 1) * Fintype.card D := by ring
      _ ≤ _ := by omega
  have hrk : ((r + k : ℕ) : ℝ) ≤ S := by
    apply h_step_53387
    have h2 : 2 ≤ r + 1 := by omega
    have : r + k ≤ 26 * (k * (r + 1)) := by nlinarith
    omega
  have h_step_56121 : ∀ P ∈ sc.ω.S, (sc.n : ℝ) * Real.log P ≤ S := by
    intro P hP
    have hP1 : (1 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast P.2.one_lt.le
    have hpn : (0 : ℝ) ≤ ((P : ℕ) : ℝ) ^ sc.n := by positivity
    have aux_sym_5406 : ((P : ℕ) : ℝ) ^ sc.n ≤ q := by
      have h4 := h_step_34892 P hP
      have h_step_14798 : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ hS1
      nlinarith
    have aux_sym_2439 : (0 : ℝ) < ((P : ℕ) : ℝ) ^ sc.n := by positivity
    calc (sc.n : ℝ) * Real.log P = Real.log (((P : ℕ) : ℝ) ^ sc.n) := by rw [Real.log_pow]
      _ ≤ Real.log q := Real.log_le_log aux_sym_2439 aux_sym_5406
      _ ≤ S := hq
  have h_step_34073 : AuxNs2627 sc.ω S sc.n (fun _ : (Fin N × Fin k × Fin M) × Fin (r + 1) × D => q) :=
    fun _ => ⟨hq, h_step_34892⟩
  have h_step_47675 : AuxNs2627 sc.ω S sc.n (fun _ : Fin N × Fin k × Fin M => q) := fun _ => ⟨hq, h_step_34892⟩
  have aux_sym_1338 : ∀ (g : ℤ → ℕ) (j : ℕ) (μ : ℝ), aux_sym_2427.aux_sym_3831 (aux_sym_2427.aux_decl_583 g) h η j μ ≤ 1 := by
    intro g j μ
    unfold aux_sym_2427.aux_sym_3831 aux_sym_2427.aux_decl_583
    split_ifs <;> simp
  have h_step_23559 : ∀ (β : Fin N × Fin k × Fin M) (j : ℕ) (μ : ℝ), aux_sym_9270 f h η β j μ ≤ 1 :=
    fun β j μ => aux_sym_1338 _ j μ
  have h_step_1083 : ∀ (t : Fin N) (j : ℕ) (μ : ℝ), nnrealSumDef_2 (n := k) f h η t j μ ≤ k := by
    intro t j μ
    unfold nnrealSumDef_2
    simp only [Finset.sum_apply]
    exact (Finset.sum_le_sum fun c _ => aux_sym_1338 _ j μ).trans (by simp)
  have h_step_19800 : (c₀ : ℝ) ≤ 1 := by
    rw [hc₀]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast h_step_42529) (by norm_num)
  have h_step_46499 : ∀ (β : Fin N × Fin k × Fin M) (i : Fin (r + 1)) (j : ℕ) (μ : ℝ),
      ((c₀ • aux_sym_3673 (n := k) f h η r β i) j μ : ℝ) ≤ S := by
    intro β i j μ
    have e : (c₀ • aux_sym_3673 (n := k) f h η r β i) j μ =
        c₀ * (((r - (i : ℕ) : ℕ) : ℝ≥0) * aux_sym_9270 f h η β j μ + nnrealSumDef_2 (n := k) f h η β.1 j μ) := rfl
    have h1 : ((r - (i : ℕ) : ℕ) : ℝ≥0) * aux_sym_9270 f h η β j μ + nnrealSumDef_2 (n := k) f h η β.1 j μ ≤
        ((r + k : ℕ) : ℝ≥0) := by
      have h3 : ((r - (i : ℕ) : ℕ) : ℝ≥0) ≤ r := by exact_mod_cast Nat.sub_le r i
      calc _ ≤ (r : ℝ≥0) * 1 + k := add_le_add (mul_le_mul' h3 (h_step_23559 β j μ)) (h_step_1083 β.1 j μ)
        _ = ((r + k : ℕ) : ℝ≥0) := by push_cast; ring
    rw [e, NNReal.coe_mul]
    have h4 : (((r - (i : ℕ) : ℕ) : ℝ≥0) * aux_sym_9270 f h η β j μ + nnrealSumDef_2 (n := k) f h η β.1 j μ : ℝ≥0) ≤
        ((r + k : ℕ) : ℝ) := by exact_mod_cast h1
    calc (c₀ : ℝ) * _ ≤ 1 * ((r + k : ℕ) : ℝ) :=
          mul_le_mul h_step_19800 h4 (NNReal.coe_nonneg _) zero_le_one
      _ ≤ S := by linarith
  have h_step_18244 : AuxNs2219 sc.ω S sc.n (fun (_ : Nat.Primes) (α : Fin N × Fin k × Fin M) => c₀ • aux_sym_9270 f h η α) := by
    refine ⟨fun P _ => ⟨fun α => AuxNs6437.of_nnreal_lem_302 (AuxNs6437.aux_lem_16932 h_step_3053 α) c₀,
      fun α m μ => ?_⟩, h_step_36334, h_step_56121⟩
    have e : ((c₀ • aux_sym_9270 f h η α) m μ : ℝ) = c₀ * aux_sym_9270 f h η α m μ := rfl
    have h1 : (aux_sym_9270 f h η α m μ : ℝ) ≤ 1 := by exact_mod_cast h_step_23559 α m μ
    rw [e]
    nlinarith [NNReal.coe_nonneg (aux_sym_9270 f h η α m μ), NNReal.coe_nonneg c₀]
  have h_step_6606 : AuxNs2219 sc.ω S sc.n
      (fun (_ : Nat.Primes) (ν : (Fin N × Fin k × Fin M) × Fin (r + 1) × D) =>
        c₀ • aux_sym_3673 (n := k) f h η r ν.1 ν.2.1) :=
    ⟨fun P _ => ⟨fun ν => AuxNs6437.of_nnreal_lem_302 (AuxNs6437.of_nnreal_lem_35
      (AuxNs6437.aux_lem_16932 h_step_3053 ν.1) (AuxNs6437.aux_lem_13792 h_step_3053 ν.1.1) ν.2.1) c₀,
      fun ν m μ => h_step_46499 ν.1 ν.2.1 m μ⟩, hσ, h_step_56121⟩
  obtain ⟨J⟩ := aux_sym_8036
  haveI : Nonempty (Fin N × Fin k × Fin M) := ⟨(⟨0, hN⟩, ⟨0, hk⟩, ⟨0, hM⟩)⟩
  have h_step_37913 : (c₀ : ℝ) = (Fintype.card (Fin N × Fin k × Fin M) : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [hc₀, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin,
      mul_assoc]
  have hst' : AuxNs2219 sc'.ω S sc'.n
      (fun (_ : Nat.Primes) (α : Fin N × Fin k × Fin M) => aux_sym_9270 f h η α) := by
    rw [h_step_22505, hn']
    refine ⟨fun P _ => ⟨fun α => AuxNs6437.aux_lem_16932 h_step_3053 α, fun α m μ => ?_⟩, h_step_36334, h_step_56121⟩
    have : (aux_sym_9270 f h η α m μ : ℝ) ≤ 1 := by exact_mod_cast h_step_23559 α m μ
    linarith
  have h_step_9430 : AuxNs2627 sc'.ω S sc'.n (fun _ : Fin N × Fin k × Fin M => q) := by rw [h_step_22505, hn']; exact h_step_47675
  have h_step_30317 : AuxNs6363 sc'.ω S G := by rw [h_step_22505]; exact hreg
  have Hp := of_nnreal_card_lem_8 (w := w) (sc := sc') h_step_30317 hT' aux_sym_7719 hτ' h_step_9430 hst' J hR h_step_30293 hε hε₁ (h_step_48060 J) h_step_37913
  rw [h_step_22505, hn'] at Hp
  set s : Finset (Σ _ : Fin (r + 1) × D, ℕ) :=
    Finset.univ.sigma fun x : Fin (r + 1) × D => Finset.range (r - (x.1 : ℕ) + k) with h_step_18713
  set emb : (Σ _ : Fin (r + 1) × D, ℕ) → (Fin N × Fin k × Fin M) ↪ (Fin N × Fin k × Fin M) × Fin (r + 1) × D :=
    fun x => ⟨aux_sym_195 x.1.1 x.1.2 x.2 aux_sym_6142, aux_injective_lem_382 x.1.1 x.1.2 x.2 aux_sym_6142⟩ with h_step_13798
  have hG : ∑ i ∈ Finset.range (r + 1), (r - i) = r * (r + 1) / 2 := by
    have h1 := Finset.sum_range_reflect (fun j => j) (r + 1)
    simp only [Nat.add_sub_cancel] at h1
    rw [h1, Finset.sum_range_id, Nat.add_sub_cancel, mul_comm]
  have h_step_50541 : s.card = Fintype.card D * (r * (r + 1) / 2 + (r + 1) * k) := by
    rw [h_step_18713, Finset.card_sigma]
    simp only [Finset.card_range]
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun i => r - i + k) (r + 1), Finset.sum_add_distrib, hG]
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hsN : s.card ≤ 26 * (N * k * M * (r + 1) * Fintype.card D) := by
    rw [h_step_50541]
    have h1 : r * (r + 1) / 2 ≤ 25 * k * (r + 1) :=
      Nat.div_le_of_le_mul (by rw [hr]; nlinarith)
    have h2 : r * (r + 1) / 2 + (r + 1) * k ≤ 26 * (k * (r + 1)) := by nlinarith
    calc Fintype.card D * (r * (r + 1) / 2 + (r + 1) * k) ≤ Fintype.card D * (26 * (k * (r + 1))) :=
          Nat.mul_le_mul_left _ h2
      _ = 26 * (k * (r + 1) * Fintype.card D) := by ring
      _ ≤ 26 * (N * k * M * (r + 1) * Fintype.card D) := by
          have h3 : k * (r + 1) * Fintype.card D ≤ N * k * M * (r + 1) * Fintype.card D := by
            calc k * (r + 1) * Fintype.card D = 1 * k * 1 * (r + 1) * Fintype.card D := by ring
              _ ≤ N * k * M * (r + 1) * Fintype.card D := by gcongr
          omega
  have hs : (s.card : ℝ) ≤ S := h_step_53387 _ hsN
  have hcs : (s.card : ℝ) = ((Fintype.card D * (r * (r + 1) / 2 + (r + 1) * k) : ℕ) : ℝ) := by rw [h_step_50541]
  have hc1 : (1 : ℝ) ≤ ((Fintype.card D * (r * (r + 1) / 2 + (r + 1) * k) : ℕ) : ℝ) := by
    have : 0 < (r + 1) * k := Nat.mul_pos (Nat.succ_pos r) hk
    exact_mod_cast Nat.mul_pos h_step_36264 (Nat.lt_of_lt_of_le this (Nat.le_add_left _ _))
  have hBs : (s.card : ℝ) * (c₀ * aux_sym_8132) ≤ G := by
    rw [hcs]; linarith [pow_nonneg hS0 30]
  have hS' : (0 : ℝ) ≤ 1 / S := by positivity
  have aux_sym_10470 : h_step_37924 + 1 / S ≤ 1 := by
    have h0 : (0 : ℝ) ≤ h_step_37924 + 1 / S := by linarith
    have := mul_le_mul_of_nonneg_right hc1 h0
    linarith
  have key : (fun (_ : Nat.Primes) => ∑ x ∈ s, Function.extend (emb x) (fun α => c₀ • aux_sym_9270 f h η α) 0) =
      fun (_ : Nat.Primes) (ν : (Fin N × Fin k × Fin M) × Fin (r + 1) × D) =>
        c₀ • aux_sym_3673 (n := k) f h η r ν.1 ν.2.1 := by
    funext P ν
    have hx : ∀ (y : Fin (r + 1) × D) (c : ℕ),
        Function.extend (aux_sym_195 y.1 y.2 c aux_sym_6142) (fun α => c₀ • aux_sym_9270 f h η α) 0 ν =
          c₀ • Function.extend (aux_sym_195 y.1 y.2 c aux_sym_6142) (aux_sym_9270 f h η) 0 ν := by
      intro y c
      simp only [Function.extend_def]
      split_ifs <;> simp
    rw [Finset.sum_apply, h_step_18713, Finset.sum_sigma]
    simp only [h_step_13798, Function.Embedding.coeFn_mk]
    rw [Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun c _ => hx y c]
    have hy : ∀ y : Fin (r + 1) × D, ∑ c ∈ Finset.range (r - (y.1 : ℕ) + k),
        c₀ • Function.extend (aux_sym_195 y.1 y.2 c aux_sym_6142) (aux_sym_9270 f h η) 0 ν =
          c₀ • (if ν.2 = (y.1, y.2) then aux_sym_3673 (n := k) f h η r ν.1 y.1 else 0) := by
      intro y
      rw [← Finset.smul_sum, sum_eq_lem_564]
    rw [Finset.sum_congr rfl fun y _ => hy y, ← Finset.smul_sum]
    congr 1
    simp only [Prod.mk.eta]
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
  have hsum : AuxNs2219 sc.ω S sc.n
      (fun (_ : Nat.Primes) => ∑ x ∈ s, Function.extend (emb x) (fun α => c₀ • aux_sym_9270 f h η α) 0) :=
    by rw [key]; exact h_step_6606
  have aux_sym_4240 : w.AuxNs346 sc.ω S sc.n
      (fun (_ : Nat.Primes) => ∑ x ∈ s, Function.extend (emb x) (fun α => c₀ • aux_sym_9270 f h η α) 0)
      (fun _ => q) (s.card * (c₀ * aux_sym_8132) + S ^ 30) (s.card * (h_step_37924 + 1 / S) + 1 / S) :=
    aux_sym_10207.AuxNs214.AuxNs346.finset_aux_2 (q₀ := fun _ => q) (q := fun _ => q) hreg s hs emb (fun _ _ _ => rfl) h_step_34073 h_step_18244
      hsum hBs aux_sym_10470 Hp
  rw [← hcs]
  rw [key] at aux_sym_4240
  exact aux_sym_4240

end aux_sym_10207.AuxNs214.AuxNs3052
