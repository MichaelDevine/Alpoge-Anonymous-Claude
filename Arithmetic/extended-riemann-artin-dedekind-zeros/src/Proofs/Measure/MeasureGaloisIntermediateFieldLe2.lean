module

public import Proofs.Measure.MeasureGaloisNumberField163
public import Proofs.Measure.MeasureGaloisNumberField66
public import Proofs.Measure.MeasureGaloisNumberFieldLe269
public import Proofs.Finset.FinsetCardIUnionNe
public import Proofs.Measure.MeasureGaloisNumberField142
public import Proofs.Measure.MeasureGaloisNumberField181
public import Proofs.Measure.MeasureGaloisNumberFieldLe69
public import Proofs.Measure.MeasureGaloisNumberFieldEq52
public import Proofs.Measure.MeasureGaloisNumberFieldEq9
public import Proofs.Measure.MeasureGaloisNumberFieldLe42
public import Proofs.Measure.MeasureGaloisNumberFieldLe131
public import Proofs.Measure.MeasureGaloisNumberFieldEq60
public import Proofs.Measure.MeasureGaloisNumberFieldEq42
public import Proofs.Measure.MeasureGaloisNumberField135
public import Proofs.Metric.ZmodDistLog2
public import Proofs.Measure.MeasureGaloisNumberFieldLe188
public import Proofs.Measure.MeasureGaloisNumberField74

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace aux_sym_10207.AuxNs214

open aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
open Classical in
theorem nnreal_card_le_lem_3 (w₀ : AuxNs1686 L) {ϖ : 𝓞 L} (hgen : IntermediateField.adjoin ℚ {((ϖ : 𝓞 L) : L)} = ⊤)
    (hconj : ∀ τ τ' : L ≃ₐ[ℚ] L, τ ≠ τ' → τ • ϖ ≠ τ' • ϖ) :
    ∃ C : ℝ, 0 < C ∧ ∀ w : AuxNs1686 L, w.toAuxStruct6 = w₀.toAuxStruct6 →
    ∀ {ω : AuxNs26} {S G : ℝ}, w.AuxNs6363 ω S G → (∀ P ∈ ω.S, C ≤ (P : ℝ)) →
    ∀ {n N k M r : ℕ} (f : Fin N → ℤ → ℕ) (h η : ℝ) {c₀ : ℝ≥0}, 0 < c₀ → c₀ ≤ 1 →
    (Fintype.card (((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S →
    (∀ P ∈ ω.S, r < (P : ℕ)) → ∀ {β₀ : ℝ}, AuxNs6111 ω n k f β₀ h η →
    ∀ {q₁ q₂ m : ℕ} [NeZero q₁] [NeZero q₂], q₂ = q₁ * m → C ^ r * S ^ 30 ≤ m → aux_sym_6058 ω S n q₁ →
    w.AuxNs2627 ω S n (fun _ : (Fin N × Fin k × Fin M) × Fin (r + 1) => q₁) →
    w.AuxNs2627 ω S n (fun _ : (Fin N × Fin k × Fin M) × Fin (r + 1) => q₂) →
    AuxNs2219 ω S n (fun _ (ν : ((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) =>
      c₀ • auxDef_8707 (n := k) f h η r h ν.1.1 ν.1.2) →
    ∀ {R B e δ : ℝ}, R ≤ S ^ 6 → B + S ^ 40 ≤ G → 0 ≤ e → e ≤ 1 → δ ≤ S⁻¹ ^ 10 →
    ∀ τ : L ≃ₐ[ℚ] L,
    aux_sym_7087 w ω S n (κ := Fin N × Fin k × Fin M) q₂ (fun β i => c₀ • auxDef_8707 (n := k) f h η r h β i) (fun P _ => w.aux_sym_3555 P n (τ • ϖ)) R B e δ →
    AuxNs6885 w ω S n (fun _ (ν : ((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) =>
        c₀ • auxDef_8707 (n := k) f h η r h ν.1.1 (if ν.2 = τ then ν.1.2 else Fin.rev ν.1.2))
      (fun _ => q₁) (B + S ^ 40) (e + 1 / S) := by
  letI : DecidableEq (L ≃ₐ[ℚ] L) := fun a b => Classical.propDecidable (a = b)
  obtain ⟨C₁, hC₁, hfr⟩ := AuxNs3323.aux_lem_30523 w₀ ϖ
  obtain ⟨C₂, hC₂, h_step_51652⟩ := AuxNs3323.alg_hom_le_lem_8 ϖ hconj
  refine ⟨max (max C₁ C₂) 8, by positivity, ?_⟩
  intro w hw ω S G hreg h_step_29835 n N k M r f h η c₀ hc₀ h_step_19800 hcard h_step_29253 β₀ h_step_3053 q₁ q₂ m _ _ hq hm h_step_34892 h_step_40412 h_step_1642
    hst R B e δ hR h_step_27561 he0 he1 hδ τ h_step_42453
  subst hq
  have hS : (100 : ℝ) ≤ S := hreg.1.1
  have hS0 : (0 : ℝ) < S := by linarith
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hinv : S⁻¹ ≤ 1 / 100 := by rw [inv_le_comm₀ hS0 (by norm_num)]; linarith
  have h_step_6343 : (0 : ℝ) ≤ S⁻¹ := by positivity
  have aux_sym_5406 : ∀ a b : ℕ, a ≤ b → S⁻¹ ^ b ≤ S⁻¹ ^ a := fun a b hab =>
    pow_le_pow_of_le_one h_step_6343 (by linarith) hab
  have h_step_41095 : ∀ a : ℕ, S * S⁻¹ ^ (a + 1) = S⁻¹ ^ a := fun a => by
    rw [pow_succ, mul_comm (S⁻¹ ^ a), ← mul_assoc, mul_inv_cancel₀ hS0.ne', one_mul]
  have hω : w.AuxStruct101 ω := hreg.2.1
  have hD : (Fintype.card w.D : ℝ) ≤ S := hreg.aux_lem_451
  have h_step_50758 : 1 ≤ Fintype.card (L ≃ₐ[ℚ] L) := Fintype.card_pos
  have h_step_9238 : (Fintype.card ((Fin (r + 1) × (Fin N × Fin k × Fin M)) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S := by
    have e1 : Fintype.card ((Fin (r + 1) × (Fin N × Fin k × Fin M)) × (L ≃ₐ[ℚ] L)) =
        Fintype.card (((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) := by
      simp only [Fintype.card_prod]; ring
    rw [e1]; exact hcard
  have h_step_12348 : (Fintype.card (Fin (r + 1) × (Fin N × Fin k × Fin M)) : ℝ) ≤ S := by
    refine le_trans ?_ h_step_9238
    rw [Fintype.card_prod (Fin (r + 1) × (Fin N × Fin k × Fin M))]
    exact_mod_cast Nat.le_mul_of_pos_right _ h_step_50758
  set C := max (max C₁ C₂) 8 with h_step_29206
  have aux_sym_9197 : C₁ ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have aux_sym_2752 : C₂ ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have h_step_3777 : (8 : ℝ) ≤ C := le_max_right _ _
  have h_step_2826 : (1 : ℝ) ≤ C ^ r := one_le_pow₀ (by linarith)
  have aux_sym_10051 : C ^ r * S ^ 30 ≤ (m : ℝ) := hm
  have h_step_52864 : (1 : ℝ) ≤ S ^ 30 := one_le_pow₀ hS1
  have hm1 : (1 : ℝ) ≤ m := by nlinarith
  haveI : NeZero m := ⟨by intro h0; rw [h0] at hm1; norm_num at hm1⟩
  have hrS : ∀ _ : (Fin N × Fin k × Fin M), ((r : ℝ) + 1) ≤ S := by
    intro aux_sym_6518
    have hf := (h_step_1642 (aux_sym_6518, 0)).1
    have hD1 : (1 : ℝ) ≤ Fintype.card w.D := by
      have : Nonempty w.D := (w.aux_decl_33 1).index_nonempty
      exact_mod_cast Fintype.card_pos
    have aux_sym_1386 : (1 : ℝ) ≤ q₁ := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne q₁)
    have aux_sym_1714 : (m : ℝ) ≤ ((q₁ * m : ℕ) : ℝ) := by
      push_cast
      exact le_mul_of_one_le_left (by positivity) aux_sym_1386
    have h_step_7959 : Real.log m ≤ Real.log ((q₁ * m : ℕ) : ℝ) := Real.log_le_log (by linarith) aux_sym_1714
    have h_step_46413 : 0 ≤ Real.log ((q₁ * m : ℕ) : ℝ) := Real.log_nonneg (by linarith)
    have h_step_39578 : Real.log ((q₁ * m : ℕ) : ℝ) ≤ S := le_trans (le_mul_of_one_le_left h_step_46413 hD1) hf
    have h_step_31278 : (8 : ℝ) ^ r ≤ m := by
      have h1 : (8 : ℝ) ^ r ≤ C ^ r := pow_le_pow_left₀ (by norm_num) h_step_3777 r
      exact h1.trans (le_trans (le_mul_of_one_le_right (by positivity) h_step_52864) aux_sym_10051)
    have h_step_27957 : (r : ℝ) * Real.log 8 ≤ Real.log m := by
      rw [← Real.log_pow]
      exact Real.log_le_log (by positivity) h_step_31278
    have h_step_21241 : (2 : ℝ) < Real.log 8 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      have he := Real.exp_one_lt_d9
      have he0 := Real.exp_pos 1
      have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      rw [this]
      nlinarith
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    have h_step_27763 : (r : ℝ) * 2 ≤ (r : ℝ) * Real.log 8 := mul_le_mul_of_nonneg_left h_step_21241.le hr0
    linarith
  obtain ⟨X₀, T, aux_sym_8534, J, -, -, hU, -, h_step_31667, hoff⟩ :=
    finset_le_lem_32 (r := r) (ν := (Fin N × Fin k × Fin M)) (Θ := Fin (r + 1) × (Fin N × Fin k × Fin M) → aux_sym_8728 w.D m) (Γ := aux_sym_8728 w.D q₁) ∅
  set a'' : Nat.Primes → (Fin (r + 1) × (Fin N × Fin k × Fin M)) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0 :=
    fun _ x => c₀ • auxDef_8707 (n := k) f h η r h x.1.2 (if x.2 = τ then x.1.1 else Fin.rev x.1.1) with ha''
  have h_step_373 : AuxNs2219 ω S n a'' := by
    refine ⟨fun P hP => ⟨fun x => ?_, fun x j μ => ?_⟩, h_step_9238, hst.2.2⟩
    · exact (hst.1 P hP).1 ((x.1.2, if x.2 = τ then x.1.1 else Fin.rev x.1.1), x.2)
    · exact (hst.1 P hP).2 ((x.1.2, if x.2 = τ then x.1.1 else Fin.rev x.1.1), x.2) j μ
  have hXs : AuxNs2909 fun o (y : (Fin N × Fin k × Fin M) × Fin (r + 1)) => X₀ (y.2, y.1) o :=
    AuxNs2909.aux_sym_89 (E := fun x o => X₀ x o) hU.aux_decl_90 (i := fun y : (Fin N × Fin k × Fin M) × Fin (r + 1) => (y.2, y.1))
      (fun y y' h_step_17688 => by
        simp only [Prod.mk.injEq] at h_step_17688
        exact Prod.ext h_step_17688.2 h_step_17688.1)
  have h_step_2092 : AuxNs2219 ω S n (fun _ (ν : ((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) =>
      c₀ • auxDef_8707 (n := k) f h η r h ν.1.1 (if ν.2 = τ then ν.1.2 else Fin.rev ν.1.2)) := by
    refine ⟨fun P hP => ⟨fun x => ?_, fun x j μ => ?_⟩, hcard, hst.2.2⟩
    · exact (hst.1 P hP).1 ((x.1.1, if x.2 = τ then x.1.2 else Fin.rev x.1.2), x.2)
    · exact (hst.1 P hP).2 ((x.1.1, if x.2 = τ then x.1.2 else Fin.rev x.1.2), x.2) j μ
  refine AuxNs3323.of_alg_hom_nnreal_lem_5 (X := fun y => X₀ (y.2, y.1)) h_step_2092 hω hXs ?_
  let eqv : (Fin (r + 1) × (Fin N × Fin k × Fin M)) × (L ≃ₐ[ℚ] L) ≃ ((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L) :=
    (Equiv.prodComm _ _).prodCongr (Equiv.refl _)
  suffices h_step_7688 : w.AuxNs3528 ω S n a'' (auxDef_9001 w X₀) (B + S ^ 40) (e + 1 / S) by
    exact AuxNs1686.AuxNs3528.aux_sym_89 h_step_373 h_step_7688 eqv
  obtain ⟨Z, c, h_step_18853, h_step_44011⟩ := hfr w hw X₀ T hU
  obtain ⟨y, hy, aux_sym_446⟩ := h_step_42453 Z (by convert h_step_18853)
  have hH : H (aux_sym_352 (fun o x => X₀ x o) T) ≤ S ^ 2 := by
    have aux_sym_2439 : (0 : ℝ) < q₁ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q₁)
    have hm0 : (0 : ℝ) < m := by linarith
    have hqm : (1 : ℝ) ≤ (q₁ : ℝ) * m := by
      have aux_sym_1386 : (1 : ℝ) ≤ q₁ := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne q₁)
      nlinarith
    have hcd : (Fintype.card ((Fin (r + 1) × (Fin N × Fin k × Fin M) → aux_sym_8728 w.D q₁) ×
        (Fin (r + 1) × (Fin N × Fin k × Fin M) → aux_sym_8728 w.D m)) : ℝ) =
        (((q₁ : ℝ) * m) ^ Fintype.card w.D) ^ Fintype.card (Fin (r + 1) × (Fin N × Fin k × Fin M)) := by
      simp only [Fintype.card_prod, Fintype.card_fun, w.card_eq_lem_11]
      push_cast
      rw [mul_pow, mul_pow]
    rw [AuxNs2909.H hU, hcd, Real.log_pow, Real.log_pow]
    rcases Nat.eq_zero_or_pos (Fintype.card (Fin (r + 1) × (Fin N × Fin k × Fin M))) with h0 | hpos
    · rw [h0]; simp only [Nat.cast_zero, zero_mul]; positivity
    · obtain ⟨x₀⟩ : Nonempty (Fin (r + 1) × (Fin N × Fin k × Fin M)) := Fintype.card_pos_iff.1 hpos
      have hf : (Fintype.card w.D : ℝ) * Real.log ((q₁ * m : ℕ) : ℝ) ≤ S := (h_step_1642 (x₀.2, 0)).1
      rw [Nat.cast_mul] at hf
      have h_step_17229 : 0 ≤ (Fintype.card w.D : ℝ) * Real.log ((q₁ : ℝ) * m) :=
        mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hqm)
      calc (Fintype.card (Fin (r + 1) × (Fin N × Fin k × Fin M)) : ℝ) *
            ((Fintype.card w.D : ℝ) * Real.log ((q₁ : ℝ) * m)) ≤ S * S := mul_le_mul h_step_12348 hf h_step_17229 hS0.le
        _ = S ^ 2 := by ring
  have h_step_2868 : ∀ P : Nat.Primes, ∃ F : (Fin (r + 1) × (Fin N × Fin k × Fin M)) × (L ≃ₐ[ℚ] L) → aux_sym_1797 → ZMod ((P : ℕ) ^ n),
      P ∈ ω.S →
      w.algHomZmodDef_5 P n ((Fintype.card w.D : ℝ) * ((P : ℕ) ^ n : ℕ) / q₁) F (fun x => w.algHomDef_175 1 (X₀ x)) ∧
      Indep (fun o i => F i o) T ∧
      ∀ (A : (Fin (r + 1) × (Fin N × Fin k × Fin M)) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0), (∀ i, AuxNs5949 n (A i)) →
      ∀ ϱ : ℝ≥0, (ϱ : ℝ) ≤ S → (∀ i, ∀ μ ∈ aux_sym_4249.AuxNs4096.aux_decl_165 (P : ℕ), A i 0 μ ≤ ϱ) →
      ∀ (u : (Fin (r + 1) × (Fin N × Fin k × Fin M)) × (L ≃ₐ[ℚ] L) → (ZMod ((P : ℕ) ^ n))ˣ)
        (φ : (Fin (r + 1) × (Fin N × Fin k × Fin M)) × (L ≃ₐ[ℚ] L) → (Fin (r + 1) × (Fin N × Fin k × Fin M) → aux_sym_8728 w.D m) →
          ((Fin (r + 1) × (Fin N × Fin k × Fin M)) × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) → ZMod ((P : ℕ) ^ n)),
        (∀ i t (Y Y' : (Fin (r + 1) × (Fin N × Fin k × Fin M)) × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)),
          (∀ j, j.1.1 < i.1.1 → Y j = Y' j) → φ i t Y = φ i t Y') →
        dist (nnrealListDef (w.A.res P) aux_sym_8534 ϱ (w.aux_sym_345.aux_decl_413 P n A fun i o =>
            (u i : ZMod ((P : ℕ) ^ n)) * F i o + φ i (T o) (fun j => F j o)))
          (w.aux_sym_345.aux_decl_413 P n A F) ≤ 6 * (r + 1) * S ^ (-13 : ℝ) := by
    intro P
    by_cases hP : P ∈ ω.S
    · haveI : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
      obtain ⟨F, Q, hF, h_step_7463, h_step_13266⟩ := alg_hom_zmod_le_lem_2 w (hω hP) (ω.aux_sym_9979 P hP) (n := n) (r := r) (ν := (Fin N × Fin k × Fin M))
        (Θ := Fin (r + 1) × (Fin N × Fin k × Fin M) → aux_sym_8728 w.D m) (S := S) hS (q₁ := q₁) (h_step_34892 P hP) h_step_9238 X₀ (T := T) hU hH aux_sym_8534 h_step_31667 hoff
      refine ⟨F, fun _ => ⟨hF, ?_, fun A hA ϱ h_step_2350 h_step_37854 u φ hφ => ?_⟩⟩
      · exact h_step_7463.aux_lem_150.mono (aux_sym_1069.aux_sym_10186 _ _) (aux_sym_1069.aux_lem_22342 T)
      · exact h_step_13266 A hA ϱ h_step_2350 h_step_37854 u (fun i t Y _ => φ i t Y)
          (fun i t Y Y' _ _ hY _ => hφ i t Y Y' hY)
    · exact ⟨fun _ _ => 0, fun h => absurd h hP⟩
  choose F hF using h_step_2868
  have hε₁ : ∀ P ∈ ω.S, (Fintype.card w.D : ℝ) * (((P : ℕ) ^ n : ℕ) : ℝ) / q₁ ≤ S⁻¹ ^ 30 := by
    intro P hP
    have hb := h_step_34892 P hP
    have h_step_43576 : (0 : ℝ) < ((P : ℕ) : ℝ) ^ n := by
      have : (0 : ℝ) < ((P : ℕ) : ℝ) := by exact_mod_cast P.2.pos
      positivity
    have aux_sym_2439 : (0 : ℝ) < q₁ := lt_of_lt_of_le (by positivity) hb
    rw [div_le_iff₀ aux_sym_2439]
    push_cast
    have h31 : S ^ 31 ≤ S ^ 80 := pow_le_pow_right₀ hS1 (by norm_num)
    have hs : S⁻¹ ^ 30 * S ^ 31 = S := by
      rw [inv_pow, ← div_eq_inv_mul, div_eq_iff (by positivity)]; ring
    calc (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ n ≤ S * ((P : ℕ) : ℝ) ^ n := by gcongr
      _ = S⁻¹ ^ 30 * (((P : ℕ) : ℝ) ^ n * S ^ 31) := by
          rw [show S⁻¹ ^ 30 * (((P : ℕ) : ℝ) ^ n * S ^ 31) = (S⁻¹ ^ 30 * S ^ 31) * ((P : ℕ) : ℝ) ^ n by ring, hs]
      _ ≤ S⁻¹ ^ 30 * q₁ := by
          gcongr
          exact (mul_le_mul_of_nonneg_left h31 h_step_43576.le).trans hb
  have hε₂ : 4 * ((Fintype.card (Fin (r + 1) × (Fin N × Fin k × Fin M)) : ℝ) * Fintype.card w.D) * C₁ ^ r / m ≤ 4 * S⁻¹ ^ 28 := by
    have hm0 : (0 : ℝ) < m := by linarith
    rw [div_le_iff₀ hm0]
    have h_step_15784 : C₁ ^ r ≤ C ^ r := pow_le_pow_left₀ (by linarith) aux_sym_9197 r
    have hs : S⁻¹ ^ 28 * S ^ 30 = S * S := by
      rw [inv_pow, ← div_eq_inv_mul, div_eq_iff (by positivity)]; ring
    calc 4 * ((Fintype.card (Fin (r + 1) × (Fin N × Fin k × Fin M)) : ℝ) * Fintype.card w.D) * C₁ ^ r
        ≤ 4 * (S * S) * C ^ r := by gcongr
      _ = 4 * S⁻¹ ^ 28 * (C ^ r * S ^ 30) := by
          rw [show 4 * S⁻¹ ^ 28 * (C ^ r * S ^ 30) = 4 * (S⁻¹ ^ 28 * S ^ 30) * C ^ r by ring, hs]
      _ ≤ 4 * S⁻¹ ^ 28 * m := by gcongr
  have h_step_29080 : ∀ P ∈ ω.S, w.algHomZmodDef_5 P n (aux_sym_9833.aux_sym_358 S)
      (fun y o => AuxNs829.aux_sym_8814 (-w.aux_sym_3555 P n (y.2 • ϖ)) (fun i => F P ((i, y.1.1), y.2) o +
        w.aux_sym_3555 P n (y.2 • ((q₁ : 𝓞 L) * aux_sym_1850 (w.aux_decl_33 1) (T o (i, y.1.1)) -
          ((q₁ * m : ℕ) : 𝓞 L) * c (T o) (i, y.1.1)))) y.1.2)
      (fun ν => w.algHomDef_175 1 (Z ν)) := by
    intro P hP
    haveI : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
    have aux_sym_2568 : AuxNs2909 (fun o i => F P i o) := by convert (hF P hP).1.1
    have h_step_33908 := aux_sym_3104.2 ⟨aux_sym_2568, hU.snd, (hF P hP).2.1⟩
    have h1 := AuxNs3323.of_alg_hom_zmod_lem_10 w (hω hP) ϖ X₀ T Z c h_step_44011 (F P) (hF P hP).1 h_step_33908
    refine ⟨h1.1, fun α τ' => (h1.2 α τ').trans ?_⟩
    have hr : ((r : ℝ) + 1) ≤ S := hrS α.1
    have e1 := hε₁ P hP
    have e2 : ((r : ℝ) + 1) * ((Fintype.card w.D : ℝ) * (((P : ℕ) ^ n : ℕ) : ℝ) / q₁) ≤ S⁻¹ ^ 29 := by
      rw [← h_step_41095 29]
      exact mul_le_mul hr e1 (by positivity) hS0.le
    have aux_sym_7858 : S⁻¹ ^ 28 ≤ S⁻¹ ^ 20 * (1 / 100) := by
      rw [show (28 : ℕ) = 20 + 8 from rfl, pow_add]
      exact mul_le_mul_of_nonneg_left ((aux_sym_5406 1 8 (by norm_num)).trans (by rw [pow_one]; exact hinv))
        (by positivity)
    have aux_sym_755 : S⁻¹ ^ 29 ≤ S⁻¹ ^ 28 := aux_sym_5406 28 29 (by norm_num)
    have aux_sym_6595 := hε₂
    refine le_trans (add_le_add aux_sym_6595 e2) ?_
    have aux_sym_8197 : (0 : ℝ) ≤ S⁻¹ ^ 20 := by positivity
    unfold aux_sym_9833.aux_sym_358
    linarith
  obtain ⟨aux_sym_5432, h_step_4308⟩ : ∃ aux_sym_5432 : ∀ P : Nat.Primes, ((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L) → aux_sym_1797 →
      ZMod ((P : ℕ) ^ n), ∀ P, aux_sym_5432 P = fun y o => AuxNs829.aux_sym_8814 (-w.aux_sym_3555 P n (y.2 • ϖ)) (fun i => F P ((i, y.1.1), y.2) o +
        w.aux_sym_3555 P n (y.2 • ((q₁ : 𝓞 L) * aux_sym_1850 (w.aux_decl_33 1) (T o (i, y.1.1)) -
          ((q₁ * m : ℕ) : 𝓞 L) * c (T o) (i, y.1.1)))) y.1.2 := ⟨_, fun _ => rfl⟩
  have hc0 := aux_sym_446 aux_sym_5432 (fun P hP => by rw [h_step_4308 P]; exact h_step_29080 P hP)
  have aux_sym_2202 : ∀ P ∈ ω.S, ∃ (u : (Fin (r + 1) × (Fin N × Fin k × Fin M)) × (L ≃ₐ[ℚ] L) → (ZMod ((P : ℕ) ^ n))ˣ)
      (φ : (Fin (r + 1) × (Fin N × Fin k × Fin M)) × (L ≃ₐ[ℚ] L) →
        (Fin (r + 1) × (Fin N × Fin k × Fin M) → aux_sym_8728 w.D m) →
        ((Fin (r + 1) × (Fin N × Fin k × Fin M)) × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) → ZMod ((P : ℕ) ^ n)),
      (∀ i t (Y Y' : (Fin (r + 1) × (Fin N × Fin k × Fin M)) × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)),
        (∀ j, j.1.1 < i.1.1 → Y j = Y' j) → φ i t Y = φ i t Y') ∧
      algHomZmodNnrealDef w P n (fun β i => c₀ • auxDef_8707 (n := k) f h η r h β i) (fun _ => w.aux_sym_3555 P n (τ • ϖ)) (aux_sym_5432 P) =
        w.aux_sym_345.aux_decl_413 P n (a'' P) (fun x o => (u x : ZMod ((P : ℕ) ^ n)) * F P x o + φ x (T o) fun j => F P j o) := by
    intro P hP
    haveI : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
    have aux_sym_2568 : AuxNs2909 (fun o i => F P i o) := by convert (hF P hP).1.1
    have h_step_33908 := aux_sym_3104.2 ⟨aux_sym_2568, hU.snd, (hF P hP).2.1⟩
    rw [h_step_4308 P]
    exact AuxNs3323.alg_hom_zmod_lt_of_nnreal_lem w (ω.aux_sym_9979 P hP) (fun β i => c₀ • auxDef_8707 (n := k) f h η r h β i)
      (fun κ i => (hst.1 P hP).1 ((κ, i), τ)) (fun κ => AuxNs3323.of_nnreal_lem_94 h_step_3053 c₀ r κ P)
      (fun τ' => w.aux_sym_3555 P n (τ' • ϖ)) τ
      (fun τ' aux_sym_8036 => h_step_51652 w P (hω hP) (aux_sym_2752.trans (h_step_29835 P hP)) n τ τ' (Ne.symm aux_sym_8036)) (F P) T
      (fun y t => w.aux_sym_3555 P n (y.2 • ((q₁ : 𝓞 L) * aux_sym_1850 (w.aux_decl_33 1) (t y.1) - ((q₁ * m : ℕ) : 𝓞 L) * c t y.1))) h_step_33908
  have h_step_42554 : S⁻¹ ^ 10 ≤ S⁻¹ ^ 9 * (1 / 100) := by
    rw [pow_succ]; exact mul_le_mul_of_nonneg_left hinv (by positivity)
  have h_step_11541 := aux_sym_5406 10 11 (by norm_num)
  have h_step_256 : (0 : ℝ) ≤ S⁻¹ ^ 9 := by positivity
  have h12 := aux_sym_5406 10 12 (by norm_num)
  have h_step_33792 := aux_sym_5406 2 9 (by norm_num)
  have h_step_1873 : ((S.toNNReal : ℝ≥0) : ℝ) ≤ S := by rw [Real.coe_toNNReal _ hS0.le]
  have h_step_14537 : (0 : ℝ) ≤ S ^ 40 := by positivity
  have h_step_52959 : S ^ 6 ≤ S ^ 7 := pow_le_pow_right₀ hS1 (by norm_num)
  obtain ⟨y₂, hy₂, hc₂⟩ : ∃ y₂ : w.W.M.F, w.IsRat y₂ (S ^ 7) (B + S ^ 40) ∧
      AuxNs5183 w ω y₂ (fun P => w.aux_sym_345.aux_decl_413 P n (a'' P) (F P)) e (S⁻¹ ^ 9) := by
    rcases isEmpty_or_nonempty (Fin N × Fin k × Fin M) with hν | ⟨⟨aux_sym_6518⟩⟩
    · refine ⟨y, ⟨hy.fin, hy.mean, hy.range.mono (hR.trans h_step_52959), hy.ht.trans (le_add_of_nonneg_right h_step_14537)⟩,
        MeasureGaloisNs179.of_dist_lem_14 (η := 0) hc0 (fun P hP => ?_) le_rfl (by linarith)⟩
      obtain ⟨u, φ, -, heq⟩ := aux_sym_2202 P hP
      have hfe : (fun x o => (u x : ZMod ((P : ℕ) ^ n)) * F P x o + φ x (T o) fun j => F P j o) = F P :=
        funext fun x => isEmptyElim x.1.2
      dsimp only
      rw [heq, hfe]
      exact (dist_self _).le
    · have hr1 : ((r : ℝ) + 1) ≤ S := hrS aux_sym_6518
      have h_step_12852 : ∀ j, aux_sym_2804 ((aux_sym_8534 j).top w.W) ^ 2 ≤ S ^ 2 := fun j =>
        MeasureGaloisNs20.aux_le_lem_6343 w X₀ T hU hH (aux_sym_8534 j) j (h_step_31667 j)
      have h_step_23733 : ∀ b ∈ (List.finRange (r + 1)).map (fun j => (aux_sym_8534 j, S.toNNReal)),
          aux_sym_2804 (b.1.top w.W) ^ 2 ≤ S ^ 2 ∧ (b.2 : ℝ) ≤ S := by
        intro b hb
        obtain ⟨j, -, rfl⟩ := List.mem_map.1 hb
        exact ⟨h_step_12852 j, h_step_1873⟩
      have hlen : (((List.finRange (r + 1)).map fun j => (aux_sym_8534 j, S.toNNReal)).length : ℝ) = (r : ℝ) + 1 := by
        simp
      have h31 : ((r : ℝ) + 1) * S ^ 30 ≤ S ^ 40 :=
        calc ((r : ℝ) + 1) * S ^ 30 ≤ S * S ^ 30 := mul_le_mul_of_nonneg_right hr1 (by positivity)
          _ = S ^ 31 := by ring
          _ ≤ S ^ 40 := pow_le_pow_right₀ hS1 (by norm_num)
      have h5 : ((r : ℝ) + 1) * S ^ 4 ≤ S ^ 5 :=
        calc ((r : ℝ) + 1) * S ^ 4 ≤ S * S ^ 4 := mul_le_mul_of_nonneg_right hr1 (by positivity)
          _ = S ^ 5 := by ring
      have h_step_1224 : S ^ 5 ≤ S ^ 6 := pow_le_pow_right₀ hS1 (by norm_num)
      have h_step_16626 : S ^ 6 + S ^ 6 ≤ S ^ 7 := by
        have : S ^ 7 = S * S ^ 6 := by ring
        have aux_sym_10106 : 0 ≤ S ^ 6 := by positivity
        have h2 : 2 * S ^ 6 ≤ S * S ^ 6 := mul_le_mul_of_nonneg_right (by linarith) aux_sym_10106
        linarith
      obtain ⟨y', hy', hc'⟩ := AuxNs5183.exists_of_nnreal_list_lem hreg hy hR (by linarith) hc0
        ((List.finRange (r + 1)).map fun j => (aux_sym_8534 j, S.toNNReal)) (by rw [hlen]; exact hr1) h_step_23733
        (by rw [hlen]; linarith)
      have h13 : S ^ (-13 : ℝ) = S⁻¹ ^ 13 := by
        rw [Real.rpow_neg hS0.le, show (13 : ℝ) = ((13 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, inv_pow]
      have h_step_37854 : ∀ P ∈ ω.S, ∀ i, ∀ μ ∈ aux_sym_4249.AuxNs4096.aux_decl_165 (P : ℕ), a'' P i 0 μ ≤ S.toNNReal :=
        fun P hP i μ _ => by
          rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hS0.le]
          exact (h_step_373.1 P hP).2 i 0 μ
      have h_step_13266 : ∀ P ∈ ω.S, dist (((List.finRange (r + 1)).map fun j => (aux_sym_8534 j, S.toNNReal)).foldr
            (fun b z => aux_sym_10207.AuxNs214.aux_sym_314 (w.A.res P) b.1 b.2 z)
            (algHomZmodNnrealDef w P n (fun β i => c₀ • auxDef_8707 (n := k) f h η r h β i) (fun _ => w.aux_sym_3555 P n (τ • ϖ)) (aux_sym_5432 P)))
          (w.aux_sym_345.aux_decl_413 P n (a'' P) (F P)) ≤ 6 * ((r : ℝ) + 1) * S⁻¹ ^ 13 := by
        intro P hP
        obtain ⟨u, φ, hφ, heq⟩ := aux_sym_2202 P hP
        rw [heq]
        have h1 := (hF P hP).2.2 (a'' P) (fun i => (h_step_373.1 P hP).1 i) S.toNNReal h_step_1873 (h_step_37854 P hP) u φ hφ
        have h2 : ∀ z, ((List.finRange (r + 1)).map fun j => (aux_sym_8534 j, S.toNNReal)).foldr
            (fun b z => aux_sym_10207.AuxNs214.aux_sym_314 (w.A.res P) b.1 b.2 z) z = nnrealListDef (w.A.res P) aux_sym_8534 S.toNNReal z := by
          intro z
          simp only [nnrealListDef, List.foldl_reverse, List.foldr_map]
        have h3 := h2 (w.aux_sym_345.aux_decl_413 P n (a'' P) fun x o => (u x : ZMod ((P : ℕ) ^ n)) * F P x o + φ x (T o) fun j => F P j o)
        refine (le_of_eq (congrArg (fun z => dist z (w.aux_sym_345.aux_decl_413 P n (a'' P) (F P))) h3)).trans ?_
        refine h1.trans (le_of_eq ?_)
        rw [h13]
      have h_step_52943 : 6 * ((r : ℝ) + 1) * S⁻¹ ^ 13 ≤ 6 * S⁻¹ ^ 12 := by
        have := mul_le_mul_of_nonneg_right hr1 (show (0 : ℝ) ≤ S⁻¹ ^ 13 by positivity)
        rw [h_step_41095 12] at this
        linarith
      have h_step_49162 : ((r : ℝ) + 1) * S⁻¹ ^ 12 ≤ S⁻¹ ^ 11 := by
        have := mul_le_mul_of_nonneg_right hr1 (show (0 : ℝ) ≤ S⁻¹ ^ 12 by positivity)
        rw [h_step_41095 11] at this
        exact this
      have h_step_35063 : w.IsRat y' (S ^ 7) (B + S ^ 40) := ⟨hy'.fin, hy'.mean, hy'.range.mono ?_, hy'.ht.trans ?_⟩
      · refine ⟨y', h_step_35063, MeasureGaloisNs179.of_dist_lem_14 hc' h_step_13266 (by positivity) ?_⟩
        rw [hlen]; linarith
      · rw [hlen]; linarith
      · rw [hlen]; linarith
  obtain ⟨g, hg0, aux_sym_1561, hm⟩ := hc₂
  have hε : ∀ P ∈ ω.S, (Fintype.card w.D : ℝ) * (((P : ℕ) ^ n : ℕ) : ℝ) / q₁ ≤ aux_sym_9833.aux_sym_358 S := fun P hP => by
    unfold aux_sym_9833.aux_sym_358; exact (hε₁ P hP).trans (aux_sym_5406 20 30 (by norm_num))
  have h_step_46249 : ∀ α, Loc (auxDef_9001 w X₀ α) := fun α => (hU.aux_decl_90).1.aux_decl_1006 (fun o o' h_step_49727 => by
    have h' : X₀ α.1 o = X₀ α.1 o' := congrFun h_step_49727 α.1
    simp only [auxDef_9001, AuxNs1686.algHomDef_175, h'])
  have h_step_42701 : ∀ P ∈ ω.S, ∃ E : (Fin (r + 1) × (Fin N × Fin k × Fin M)) × (L ≃ₐ[ℚ] L) → aux_sym_1797 → ZMod ((P : ℕ) ^ n),
      w.AuxNs1163 P n (aux_sym_9833.aux_sym_358 S) E (auxDef_9001 w X₀) := fun P hP =>
    ⟨F P, by convert (hF P hP).1.1, fun i => ((hF P hP).1.2 i.1 i.2).trans (hε P hP)⟩
  have aux_sym_4384 : ∀ P ∈ ω.S, w.AuxNs1163 P n (4 * aux_sym_9833.aux_sym_358 S) (F P) (auxDef_9001 w X₀) := fun P hP =>
    ⟨by convert (hF P hP).1.1, fun i => ((hF P hP).1.2 i.1 i.2).trans ((hε P hP).trans (by unfold aux_sym_9833.aux_sym_358; linarith [show (0 : ℝ) ≤ S⁻¹ ^ 20 by positivity]))⟩
  exact w.of_zmod_dist_lem_12 hreg ⟨h_step_46249, h_step_373.2.1, fun P hP => ⟨(h_step_373.1 P hP).1, (h_step_373.1 P hP).2, h_step_373.2.2 P hP, h_step_42701 P hP⟩⟩ hy₂ le_rfl F aux_sym_4384 hg0 (by linarith) aux_sym_1561
    (AuxNs26.AuxNs6603.mono (ω := ω) hm le_rfl fun P _ hd => hd.trans (by linarith))

end aux_sym_10207.AuxNs214
