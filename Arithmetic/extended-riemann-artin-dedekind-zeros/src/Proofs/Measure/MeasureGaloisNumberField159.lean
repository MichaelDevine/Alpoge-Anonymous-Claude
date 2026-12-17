module

public import Proofs.Measure.MeasureGaloisNumberField172
public import Proofs.Measure.MeasureGaloisNumberField243
public import Proofs.Measure.MeasureGaloisNumberField187
public import Proofs.Measure.MeasureGaloisNumberField36

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace aux_sym_10207.AuxNs214.AuxNs2980

open aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs214

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem of_alg_hom_nnreal_lem_13 {w : AuxNs1686 L} {ω : AuxNs26} {S : ℝ} (hS : 1 ≤ S) (hω : w.AuxStruct101 ω) {n : ℕ} {σ : Type}
    [Fintype σ] {a : Nat.Primes → σ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (ha : AuxNs2219 ω S n a) {q : σ → ℕ}
    [∀ α, NeZero (q α)] (h_step_8840 : ∀ α, ∀ P ∈ ω.S, (P : ℕ) ^ n ≤ q α)
    (h_step_34892 : ∀ α, ∀ P ∈ ω.S, (Fintype.card w.D : ℝ) * (P : ℝ) ^ n * S ^ 20 ≤ q α)
    {X : ∀ α, aux_sym_1797 → aux_sym_8728 w.D (q α)} (hX : AuxNs2909 fun o α => X α o) :
    w.AuxNs5212 ω S n a (auxDef_9001 w X) := by
  obtain ⟨hA, hcard, aux_sym_5417⟩ := ha
  have hV : ∀ α : σ × (L ≃ₐ[ℚ] L), Loc (auxDef_9001 w X α) := fun α => by
    obtain ⟨I, hI⟩ := Loc.comp hX.1 fun v => v α.1
    exact ⟨I, fun o o' ho => by
      have h' : X α.1 o = X α.1 o' := hI ho
      show α.2 • aux_sym_1850 (w.aux_decl_33 1) (X α.1 o) = α.2 • aux_sym_1850 (w.aux_decl_33 1) (X α.1 o')
      rw [h']⟩
  refine ⟨hV, hcard, fun P hP => ⟨(hA P hP).1, (hA P hP).2, aux_sym_5417 P hP, ?_⟩⟩
  have hSp : P ∈ w.aux_sym_5458 := hω (Finset.mem_coe.2 hP)
  set Q : ℕ := max ((P : ℕ) ^ n) ⌈(Fintype.card w.D : ℝ) * (P : ℝ) ^ n * S ^ 20⌉₊ with h_step_49587
  have hPQ : (P : ℕ) ^ n ≤ Q := le_max_left _ _
  have hQ : ∀ α, Q ≤ q α := fun α => max_le (h_step_8840 α P hP) (Nat.ceil_le.2 (h_step_34892 α P hP))
  obtain ⟨E, hE⟩ := w.alg_hom_zmod_exists_lem_4 hSp n Q hPQ hQ X hX
  have h_step_17208 : (0 : ℝ) < Q := by
    have : 0 < (P : ℕ) ^ n := pow_pos P.2.pos n
    exact_mod_cast lt_of_lt_of_le this hPQ
  have hceil : ⌈(Fintype.card w.D : ℝ) * (P : ℝ) ^ n * S ^ 20⌉₊ ≤ Q := le_max_right _ _
  have h_step_8207 : (Fintype.card w.D : ℝ) * (P : ℝ) ^ n * S ^ 20 ≤ Q :=
    (Nat.le_ceil _).trans (by exact_mod_cast hceil)
  have h_step_1806 : (Fintype.card w.D : ℝ) * (((P : ℕ) ^ n : ℕ) : ℝ) / Q ≤ aux_sym_358 S := by
    rw [div_le_iff₀ h_step_17208, aux_sym_9833.aux_sym_358, inv_pow]
    have h_step_14798 : (0 : ℝ) < S ^ 20 := by positivity
    push_cast
    calc (Fintype.card w.D : ℝ) * ((P : ℝ) ^ n)
        = (S ^ 20)⁻¹ * ((Fintype.card w.D : ℝ) * (P : ℝ) ^ n * S ^ 20) := by field_simp
      _ ≤ (S ^ 20)⁻¹ * Q := mul_le_mul_of_nonneg_left h_step_8207 (inv_nonneg.2 h_step_14798.le)
  refine ⟨E, by convert hE.1, fun α => ?_⟩
  exact (hE.2 α.1 α.2).trans h_step_1806

open Classical in
theorem of_alg_hom_nnreal_lem_23 {w : AuxNs1686 L} {ω : AuxNs26} {S G : ℝ} (hreg : w.AuxNs6363 ω S G) {n : ℕ} {σ : Type}
    [Fintype σ] {a : Nat.Primes → σ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (ha : AuxNs2219 ω S n a) {c : ℝ≥0}
    (hc : (c : ℝ) ≤ S) (hca : AuxNs2219 ω S n (c • a)) {q : σ → ℕ} [∀ α, NeZero (q α)] (hq : w.AuxNs2627 ω S n q)
    (h_step_34892 : ∀ α, ∀ P ∈ ω.S, (Fintype.card w.D : ℝ) * (P : ℝ) ^ n * S ^ 20 ≤ q α)
    {B e : ℝ} (hB : B ≤ G) (he : e ≤ 1) (hce : c * e ≤ 1) (h : AuxNs6885 w ω S n a q B e) :
    AuxNs6885 w ω S n (c • a) q (c * B) (c * e + 1 / S) := by
  have hS : (1 : ℝ) ≤ S := by linarith [hreg.1.1]
  have h_step_8840 : ∀ α, ∀ P ∈ ω.S, (P : ℕ) ^ n ≤ q α := fun α P hP => by
    have h_step_34073 := (hq α).2 P hP
    have hP0 : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.2 P.2.pos
    have h_step_43576 := pow_pos hP0 n
    have h_step_14798 : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ hS
    have : ((P : ℕ) : ℝ) ^ n ≤ q α := by push_cast; nlinarith
    exact_mod_cast this
  intro X hX
  exact AuxNs1686.AuxNs3528.smul hreg (of_alg_hom_nnreal_lem_13 hS hreg.2.1 ha h_step_8840 h_step_34892 hX) hc (of_alg_hom_nnreal_lem_13 hS hreg.2.1 hca h_step_8840 h_step_34892 hX)
    hB he hce (h X hX)

end aux_sym_10207.AuxNs214.AuxNs2980
