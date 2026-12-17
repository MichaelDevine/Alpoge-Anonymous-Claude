module

public import Proofs.Measure.MeasureGaloisNumberField139
public import Proofs.Measure.MeasureGaloisNumberField167
public import Proofs.Measure.MeasureIntegralGalois2
public import Proofs.Measure.MeasureGaloisNumberField163
public import Proofs.Measure.MeasurableMeasureNumberField3
public import Proofs.Measure.MeasureGaloisNumberField135
public import Proofs.Measure.MeasureGaloisNumberFieldEq60

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace aux_sym_10207.AuxNs214.AuxNs3052
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_10207.AuxNs214

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace MeasureGaloisNs51

theorem of_nnreal_lem_244 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : AuxNs5949 n a) (c : ℝ≥0) : AuxNs5949 n (c • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hanti, hz⟩ := ha
  refine ⟨fun m => (hm m).const_smul c, ⟨c * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm' => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hB m μ) (by positivity)
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hanti m μ) (by positivity)
  · simp [hz m hm']

theorem aux_lem_3515 {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : AuxNs1686 L} {ω : AuxNs26} {S : ℝ}
    {n : ℕ} (hS : 100 ≤ S) {q Q : ℕ} [NeZero q] (h_step_3981 : q ≤ Q) (h_step_34892 : aux_sym_6058 ω S n q)
    (aux_sym_5417 : (Fintype.card w.D : ℝ) * Real.log Q ≤ S) (σ : Type) [Fintype σ] [DecidableEq σ] :
    w.AuxNs2627 ω S n (fun _ : σ => q) ∧ w.AuxNs2627 ω S n (fun _ : σ => Q) := by
  have aux_sym_2439 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have h_step_43537 : (q : ℝ) ≤ Q := by exact_mod_cast h_step_3981
  have hd : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  have hS0 : (0 : ℝ) ≤ S := by linarith
  have h_step_41701 : 4 * S ^ 20 ≤ S ^ 80 := by
    have h1 : (1 : ℝ) ≤ S ^ 60 := one_le_pow₀ (by linarith)
    have h2 : (4 : ℝ) ≤ S ^ 60 := by
      have : (100 : ℝ) ≤ S ^ 60 := le_trans hS (le_self_pow₀ (by linarith) (by norm_num))
      linarith
    have : S ^ 80 = S ^ 20 * S ^ 60 := by ring
    rw [this]
    nlinarith [pow_nonneg hS0 20]
  have hP : ∀ P ∈ ω.S, 4 * (P : ℝ) ^ n * S ^ 20 ≤ q := fun P hP => by
    have hb := h_step_34892 P hP
    have h_step_43576 : (0 : ℝ) ≤ (P : ℝ) ^ n := by positivity
    calc 4 * (P : ℝ) ^ n * S ^ 20 = (P : ℝ) ^ n * (4 * S ^ 20) := by ring
      _ ≤ (P : ℝ) ^ n * S ^ 80 := mul_le_mul_of_nonneg_left h_step_41701 h_step_43576
      _ ≤ q := by exact_mod_cast hb
  have hlq : (Fintype.card w.D : ℝ) * Real.log q ≤ S :=
    le_trans (mul_le_mul_of_nonneg_left (Real.log_le_log aux_sym_2439 h_step_43537) hd) aux_sym_5417
  exact ⟨fun _ => ⟨hlq, hP⟩, fun _ => ⟨aux_sym_5417, fun P hP' => (hP P hP').trans h_step_43537⟩⟩

end MeasureGaloisNs51

set_option maxHeartbeats 800000

open Classical in
theorem aux_sym_249 {w : AuxNs1686 L} {sc : AuxStruct286} {S G : ℝ} (hreg : w.AuxNs6363 sc.ω S G) (aux_sym_10160 : w.aux_sym_9065 ≤ sc.T)
    (hST : S ≤ sc.T) (h_step_6125 : sc.e ≤ S⁻¹ ^ 14) (h_step_32063 : sc.τ ≤ aux_sym_358 S) {N k M r g : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M) (hk : 1 ≤ k)
    (hr : r = 50 * k) (h_step_2469 : (2 : ℝ) ^ g ≤ S ^ ((1 : ℝ) / 4))
    (hcard : ((N * k * M * (r + 1) * 2 ^ g * Fintype.card (L ≃ₐ[ℚ] L) : ℕ) : ℝ) * 2 ^ (g + 1) ≤ S)
    (f : Fin N → ℤ → ℕ) {β₀ h η : ℝ} (h_step_3053 : AuxNs6111 sc.ω sc.n k f β₀ h η)
    {c₀ : ℝ≥0} (hc₀ : 0 < c₀) (h_step_20149 : c₀ ≤ 1) (h_step_25790 : (c₀ : ℝ)⁻¹ ≤ S)
    {q : ℕ} [NeZero q] [NeZero (q * ⌈S ^ 20⌉₊ ^ (2 * g))] (h_step_34892 : aux_sym_6058 sc.ω S sc.n q)
    (aux_sym_5417 : (Fintype.card w.D : ℝ) * Real.log (q * ⌈S ^ 20⌉₊ ^ (2 * g)) ≤ S)
    {B e : ℝ} (he₀ : 0 ≤ e) (he : (2 : ℝ) ^ g * (e + 3 * g / S) ≤ 1) (hB : B + g * S ^ 46 ≤ G)
    (hB' : (2 : ℝ) ^ g / (64 * k) * (B + g * S ^ 46) ≤ G) (τ : L ≃ₐ[ℚ] L)
    (hL : AuxNs6885 w sc.ω S sc.n (fun _ (ν : ((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) =>
        c₀ • auxDef_8707 (n := k) f h η r h ν.1.1 (if ν.2 = τ then ν.1.2 else Fin.rev ν.1.2))
      (fun _ => q * ⌈S ^ 20⌉₊ ^ (2 * g)) B e)
    {σ : Type} [Fintype σ] [DecidableEq σ] (h_step_5853 : ((Fin N × Fin k × Fin M) × Fin (r + 1)) × Fin (2 ^ g) ≃ σ)
    {a : σ → (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (J : ∀ ν, w.AuxNs3532 sc q (a ν)) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hd : ∀ P ∈ sc.ω.S, ∑ i : σ × (L ≃ₐ[ℚ] L), aux_sym_9833.Cone.aux_sym_6029 (P : ℕ) sc.n
        (slice (2 ^ g) (64 * k) (auxDef_8707 (n := k) f h η r h (h_step_5853.symm i.1).1.1
          (if i.2 = τ then (h_step_5853.symm i.1).1.2 else Fin.rev (h_step_5853.symm i.1).1.2)) (h_step_5853.symm i.1).2)
        (a i.1 i.2) ≤ ρ ^ 2) :
    ∀ X : ∀ ν, aux_sym_1797 → aux_sym_8728 w.D q, AuxNs2909 (fun o ν => X ν o) →
      w.aux_sym_49 (w.algHomNnrealFinsetDef J X) (S ^ 3 / c₀) ((2 : ℝ) ^ g / (64 * k) * (B + g * S ^ 46) / c₀)
        (3 * ((2 : ℝ) ^ g / (64 * k) * (e + 3 * g / S) + 1 / S) / c₀ + ρ + 1) := by
  classical
  have h_step_4953 : (100 : ℝ) ≤ S := hreg.1.1
  have hS0 : (0 : ℝ) < S := by linarith
  have aux_sym_6640 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h_step_23845 : (0 : ℝ) < 64 * k := by linarith
  have h_step_54585 : 0 < Fintype.card (L ≃ₐ[ℚ] L) := Fintype.card_pos
  have h_step_40848 : Fintype.card ((Fin N × Fin k × Fin M) × Fin (r + 1)) = N * k * M * (r + 1) := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    ring
  have h_step_12348 : Fintype.card σ = N * k * M * (r + 1) * 2 ^ g := by
    rw [← Fintype.card_congr h_step_5853, Fintype.card_prod, h_step_40848, Fintype.card_fin]
  have hg1 : (2 : ℝ) ≤ 2 ^ (g + 1) := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (g + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hK0 : (0 : ℝ) ≤ ((N * k * M * (r + 1) * 2 ^ g * Fintype.card (L ≃ₐ[ℚ] L) : ℕ) : ℝ) := Nat.cast_nonneg _
  have h_step_46499 : ((N * k * M * (r + 1) * 2 ^ g * Fintype.card (L ≃ₐ[ℚ] L) : ℕ) : ℝ) ≤ S :=
    le_trans (le_mul_of_one_le_right hK0 (by linarith)) hcard
  have h_step_56146 : Fintype.card (((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) ≤
      N * k * M * (r + 1) * 2 ^ g * Fintype.card (L ≃ₐ[ℚ] L) := by
    rw [Fintype.card_prod, h_step_40848]
    calc N * k * M * (r + 1) * Fintype.card (L ≃ₐ[ℚ] L) =
        N * k * M * (r + 1) * 1 * Fintype.card (L ≃ₐ[ℚ] L) := by ring
      _ ≤ N * k * M * (r + 1) * 2 ^ g * Fintype.card (L ≃ₐ[ℚ] L) := by
        gcongr
        exact Nat.one_le_two_pow
  have h_step_31486 : Fintype.card (σ × (L ≃ₐ[ℚ] L)) = N * k * M * (r + 1) * 2 ^ g * Fintype.card (L ≃ₐ[ℚ] L) := by
    rw [Fintype.card_prod, h_step_12348]
  have h_step_50845 : Fintype.card ((((Fin N × Fin k × Fin M) × Fin (r + 1)) × Fin (2 ^ g)) × (L ≃ₐ[ℚ] L)) =
      N * k * M * (r + 1) * 2 ^ g * Fintype.card (L ≃ₐ[ℚ] L) := by
    rw [Fintype.card_prod, Fintype.card_prod, h_step_40848, Fintype.card_fin]
  have h_step_29773 : (Fintype.card (((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S :=
    le_trans (by exact_mod_cast h_step_56146) h_step_46499
  have h_step_23319 : (Fintype.card (σ × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S := by rw [h_step_31486]; exact h_step_46499
  have h_step_55360 : (Fintype.card ((((Fin N × Fin k × Fin M) × Fin (r + 1)) × Fin (2 ^ g)) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S := by
    rw [h_step_50845]; exact h_step_46499
  have h_step_27942 : (2 : ℝ) ^ (g + 1) * Fintype.card (((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) ≤ S := by
    have h1 : (Fintype.card (((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) : ℝ) ≤
        ((N * k * M * (r + 1) * 2 ^ g * Fintype.card (L ≃ₐ[ℚ] L) : ℕ) : ℝ) := by exact_mod_cast h_step_56146
    have h2 : (0 : ℝ) ≤ 2 ^ (g + 1) := by positivity
    calc (2 : ℝ) ^ (g + 1) * Fintype.card (((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L))
        ≤ 2 ^ (g + 1) * ((N * k * M * (r + 1) * 2 ^ g * Fintype.card (L ≃ₐ[ℚ] L) : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left h1 h2
      _ = ((N * k * M * (r + 1) * 2 ^ g * Fintype.card (L ≃ₐ[ℚ] L) : ℕ) : ℝ) * 2 ^ (g + 1) := by ring
      _ ≤ S := hcard
  have h_step_16911 : 64 * (k : ℝ) ≤ S := by
    have hpos : 1 ≤ N * M * 2 ^ g * Fintype.card (L ≃ₐ[ℚ] L) :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hN hM) (pow_pos (by norm_num) g)) h_step_54585
    have h_step_20869 : k * (r + 1) ≤ N * k * M * (r + 1) * 2 ^ g * Fintype.card (L ≃ₐ[ℚ] L) := by
      calc k * (r + 1) = k * (r + 1) * 1 := by ring
        _ ≤ k * (r + 1) * (N * M * 2 ^ g * Fintype.card (L ≃ₐ[ℚ] L)) := Nat.mul_le_mul_left _ hpos
        _ = N * k * M * (r + 1) * 2 ^ g * Fintype.card (L ≃ₐ[ℚ] L) := by ring
    have h_step_22148 : ((k * (r + 1) : ℕ) : ℝ) * 2 ≤ S := by
      have : ((k * (r + 1) : ℕ) : ℝ) ≤ ((N * k * M * (r + 1) * 2 ^ g * Fintype.card (L ≃ₐ[ℚ] L) : ℕ) : ℝ) := by
        exact_mod_cast h_step_20869
      nlinarith
    rw [hr] at h_step_22148
    push_cast at h_step_22148
    nlinarith
  have h_step_3981 : q ≤ q * ⌈S ^ 20⌉₊ ^ (2 * g) :=
    le_mul_of_one_le_right (Nat.zero_le _) (Nat.one_le_pow _ _ (Nat.ceil_pos.2 (pow_pos hS0 20)))
  have h_step_22923 : (Fintype.card w.D : ℝ) * Real.log ((q * ⌈S ^ 20⌉₊ ^ (2 * g) : ℕ) : ℝ) ≤ S := by
    push_cast
    exact aux_sym_5417
  have h_step_34073 := (MeasureGaloisNs51.aux_lem_3515 (w := w) (ω := sc.ω) (n := sc.n) h_step_4953 h_step_3981 h_step_34892 h_step_22923
    (((Fin N × Fin k × Fin M) × Fin (r + 1)) × Fin (2 ^ g))).1
  have h_step_40412 := (MeasureGaloisNs51.aux_lem_3515 (w := w) (ω := sc.ω) (n := sc.n) h_step_4953 h_step_3981 h_step_34892 h_step_22923
    ((Fin N × Fin k × Fin M) × Fin (r + 1))).2
  have h_step_6440 := (MeasureGaloisNs51.aux_lem_3515 (w := w) (ω := sc.ω) (n := sc.n) h_step_4953 h_step_3981 h_step_34892 h_step_22923 σ).1
  have h_step_56121 : ∀ P ∈ sc.ω.S, (sc.n : ℝ) * Real.log P ≤ S := fun P hP => by
    have hb := h_step_34892 P hP
    have hP0 : (0 : ℝ) < (P : ℝ) := by exact_mod_cast P.prop.pos
    have aux_sym_2439 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    have aux_sym_1386 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    have h_step_48765 : (1 : ℝ) ≤ S ^ 80 := one_le_pow₀ (by linarith)
    have h_step_43576 : (P : ℝ) ^ sc.n ≤ q := by
      have : (0 : ℝ) ≤ (P : ℝ) ^ sc.n := by positivity
      calc (P : ℝ) ^ sc.n ≤ (P : ℝ) ^ sc.n * S ^ 80 := le_mul_of_one_le_right this h_step_48765
        _ ≤ q := by exact_mod_cast hb
    have hl : (sc.n : ℝ) * Real.log P ≤ Real.log q := by
      rw [← Real.log_pow]
      exact Real.log_le_log (by positivity) h_step_43576
    have hlq : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg aux_sym_1386
    have aux_sym_1538 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_le_lem_2
    have h_step_49406 : (Fintype.card w.D : ℝ) * Real.log q ≤ S :=
      le_trans (mul_le_mul_of_nonneg_left (Real.log_le_log aux_sym_2439 (by exact_mod_cast h_step_3981)) (Nat.cast_nonneg _)) h_step_22923
    nlinarith
  let A : Nat.Primes → ((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0 :=
    fun _ ν => auxDef_8707 (n := k) f h η r h ν.1.1 (if ν.2 = τ then ν.1.2 else Fin.rev ν.1.2)
  have hAst : ∀ P ∈ sc.ω.S, ∀ i, AuxNs5949 sc.n (A P i) ∧ ∀ m μ, (A P i m μ : ℝ) ≤ 51 * k :=
    fun P hP i => MeasurableMeasureNs37.aux_le_lem_4783 w.aux_sym_545 h_step_3053 hk hr hP i.1.1 _
  have h_step_109 : AuxNs2219 sc.ω S sc.n A :=
    ⟨fun P hP => ⟨fun i => (hAst P hP i).1, fun i m μ => ((hAst P hP i).2 m μ).trans (by linarith)⟩,
      h_step_29773, h_step_56121⟩
  have h_step_7818 : ∀ P ∈ sc.ω.S, ∀ i m μ, (A P i m μ : ℝ) ≤ 64 * k :=
    fun P hP i m μ => ((hAst P hP i).2 m μ).trans (by linarith)
  have h_step_22457 : ∀ _α : (Fin N × Fin k × Fin M) × Fin (r + 1), ∀ P ∈ sc.ω.S,
      (Fintype.card w.D : ℝ) * (P : ℝ) ^ sc.n * S ^ 20 ≤ q := fun _ P hP => by
    have hb := h_step_34892 P hP
    have hP1 : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast P.prop.one_lt.le
    have h_step_51406 : (0 : ℝ) ≤ (P : ℝ) ^ sc.n := by positivity
    have h_step_10981 : (1 : ℝ) ≤ (P : ℝ) ^ sc.n := one_le_pow₀ hP1
    have h_step_48765 : S ^ 80 ≤ (q : ℝ) :=
      le_trans (le_mul_of_one_le_left (by positivity) h_step_10981) hb
    have h_step_13264 : S ≤ S ^ 80 := by
      calc S = S ^ 1 := (pow_one S).symm
        _ ≤ S ^ 80 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have hq' : (q : ℝ) ≤ ((q * ⌈S ^ 20⌉₊ ^ (2 * g) : ℕ) : ℝ) := by exact_mod_cast h_step_3981
    have aux_sym_4200 : Real.exp 1 ≤ ((q * ⌈S ^ 20⌉₊ ^ (2 * g) : ℕ) : ℝ) := by
      have := Real.exp_one_lt_d9
      linarith
    have h_step_28299 : 1 ≤ Real.log ((q * ⌈S ^ 20⌉₊ ^ (2 * g) : ℕ) : ℝ) := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) aux_sym_4200
    have h_step_36264 : (Fintype.card w.D : ℝ) ≤ S :=
      le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) h_step_28299) h_step_22923
    calc (Fintype.card w.D : ℝ) * (P : ℝ) ^ sc.n * S ^ 20 ≤ S * (P : ℝ) ^ sc.n * S ^ 20 := by gcongr
      _ = (P : ℝ) ^ sc.n * S ^ 21 := by ring
      _ ≤ (P : ℝ) ^ sc.n * S ^ 80 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by norm_num)) h_step_51406
      _ ≤ q := hb
  have h_step_8232 := aux_sym_10207.AuxNs214.AuxNs6885.alg_hom_of_nnreal_card_lem_2 (Θ := 64 * (k : ℝ)) (n := sc.n) (g := g) hreg h_step_2469 (by linarith) h_step_16911
    (σ := (Fin N × Fin k × Fin M) × Fin (r + 1)) h_step_27942 (q := fun _ => q)
    (q₁ := fun _ => q * ⌈S ^ 20⌉₊ ^ (2 * g)) (fun _ => rfl) h_step_34073 h_step_40412 h_step_22457 (a := A) h_step_109 h_step_7818 hc₀ h_step_20149 hB he hL
  let s : Nat.Primes → σ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0 := fun P i =>
    slice (2 ^ g) (64 * k) (A P ((h_step_5853.symm i.1).1, i.2)) (h_step_5853.symm i.1).2
  have hs : AuxNs2219 sc.ω S sc.n s :=
    ⟨fun P hP => ⟨fun i => (MeasurableMeasureNs37.le_of_nnreal_lem_142 (hAst P hP ((h_step_5853.symm i.1).1, i.2)).1 (2 ^ g) h_step_23845 _).1,
      fun i m μ => by
        have := (MeasurableMeasureNs37.le_of_nnreal_lem_142 (hAst P hP ((h_step_5853.symm i.1).1, i.2)).1 (2 ^ g) h_step_23845 (h_step_5853.symm i.1).2).2 m μ
        have h1 : ((s P i m μ : ℝ≥0) : ℝ) ≤ 1 := by simp only [s]; exact_mod_cast this
        linarith⟩, h_step_23319, h_step_56121⟩
  have aux_sym_7719 : 0 ≤ (2 : ℝ) ^ g / (64 * k) * (e + 3 * g / S) + 1 / S :=
    add_nonneg (mul_nonneg (div_nonneg (by positivity) h_step_23845.le) (add_nonneg he₀ (div_nonneg (by positivity) hS0.le)))
      (one_div_nonneg.2 hS0.le)
  have hM : AuxNs6885 w sc.ω S sc.n (fun P i => c₀ • s P i) (fun _ : σ => q)
      ((2 : ℝ) ^ g / (64 * k) * (B + g * S ^ 46)) ((2 : ℝ) ^ g / (64 * k) * (e + 3 * g / S) + 1 / S) := by
    intro X hX
    have h_step_36059 : AuxNs2909 (fun o α => X α o) := by convert hX
    let X' : ∀ i : ((Fin N × Fin k × Fin M) × Fin (r + 1)) × Fin (2 ^ g), aux_sym_1797 → aux_sym_8728 w.D q := fun i => X (h_step_5853 i)
    have hX' : AuxNs2909 fun o i => X' i o :=
      aux_sym_4249.aux_sym_1256.aux_sym_1069.aux_lem_17925 h_step_36059 (Equiv.arrowCongr h_step_5853.symm (Equiv.refl _))
    have h1 := h_step_8232 X' (by convert hX')
    have hst : AuxNs2219 sc.ω S sc.n (fun P (i : (((Fin N × Fin k × Fin M) × Fin (r + 1)) × Fin (2 ^ g)) ×
        (L ≃ₐ[ℚ] L)) m μ => c₀ * min 1 (Real.toNNReal ((2 : ℝ) ^ g * A P (i.1.1, i.2) m μ / (64 * k) - i.1.2))) := by
      refine ⟨fun P hP => ⟨fun i => ?_, fun i m μ => ?_⟩, h_step_55360, h_step_56121⟩
      · convert MeasureGaloisNs51.of_nnreal_lem_244 (MeasurableMeasureNs37.le_of_nnreal_lem_142 (hAst P hP (i.1.1, i.2)).1 (2 ^ g) h_step_23845 i.1.2).1 c₀
          using 1
        funext m μ
        simp only [slice, Pi.smul_apply, smul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      · have h2 : c₀ * min 1 (Real.toNNReal ((2 : ℝ) ^ g * A P (i.1.1, i.2) m μ / (64 * k) - i.1.2)) ≤ 1 :=
          mul_le_one' h_step_20149 (min_le_left _ _)
        have h3 : ((c₀ * min 1 (Real.toNNReal ((2 : ℝ) ^ g * A P (i.1.1, i.2) m μ / (64 * k) - i.1.2)) : ℝ≥0) : ℝ)
            ≤ 1 := by exact_mod_cast h2
        linarith
    letI : DecidableEq (((Fin N × Fin k × Fin M) × Fin (r + 1)) × Fin (2 ^ g)) :=
      fun a b => Classical.propDecidable (a = b)
    have h2 := AuxNs1686.AuxNs3528.aux_sym_89 hst h1 (Equiv.prodCongr h_step_5853 (Equiv.refl (L ≃ₐ[ℚ] L)))
    convert h2 using 1
    · funext P i
      obtain ⟨α, τ'⟩ := i
      funext m μ
      simp only [Function.comp, Equiv.prodCongr_symm, Equiv.prodCongr_apply, Equiv.refl_symm, Equiv.coe_refl,
        Prod.map, id, s, slice, Pi.smul_apply, smul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    · funext i o
      obtain ⟨α, τ'⟩ := i
      have hx : X (h_step_5853 (h_step_5853.symm α)) = X α := by rw [Equiv.apply_symm_apply]
      show τ' • w.algHomDef_175 1 (X α) o = τ' • w.algHomDef_175 1 (X (h_step_5853 (h_step_5853.symm α))) o
      rw [hx]
  exact aux_sym_10207.AuxNs214.AuxNs6885.exit hreg aux_sym_10160 hST h_step_6125 h_step_32063 (σ := σ) (q := fun _ => q) h_step_6440 J hc₀ h_step_20149 h_step_25790 h_step_23319
    (s := s) hs hB' aux_sym_7719 hρ hd hM

end aux_sym_10207.AuxNs214.AuxNs3052
