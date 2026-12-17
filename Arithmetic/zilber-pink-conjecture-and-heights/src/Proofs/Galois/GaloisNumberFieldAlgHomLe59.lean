module
public import Proofs.Measure.MeasureGaloisNumberField347
public import Proofs.Measure.MeasurableMeasureGalois14
public import Proofs.Measure.MeasureGaloisNumberFieldEq162
public import Proofs.Measure.MeasureGaloisNumberFieldEq119
public import Proofs.Galois.GaloisNumberFieldAlgHomEqZero8
public import Proofs.Measure.MeasureGaloisNumberField379
public import Proofs.Galois.GaloisNumberFieldAlgHom42
public import Proofs.Measure.MeasureGaloisNumberField377
public import Proofs.Measure.MeasureGaloisNumberFieldLe379
public import Proofs.Measure.MeasureGaloisNumberField280
public import Proofs.General.LogLe43
public import Proofs.General.LogLe54
public import Proofs.Measure.MeasureIntegrableIntegralEq77
public import Proofs.Prime.PrimeLogNnrealEq2

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10033 aux_sym_9833.Field

open Classical in
theorem alg_hom_zmod_le_of_galois_lem {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (hH : expNnrealDef_4 L) :
    ∃ c' : ℕ, 1 ≤ c' ∧ ∀ (w : AuxNs1686 L) (sc : AuxStruct286) (g : aux_sym_6503), w.AuxNs3444 c' sc g → w.AuxStruct101 sc.ω →
      w.aux_sym_9065 ≤ sc.T →
    ∀ (σ₀ σ₁ : Type) [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁]
      (h_step_41925 h_step_39495 : Type) [Fintype h_step_41925] [DecidableEq h_step_41925] [Fintype h_step_39495] [DecidableEq h_step_39495]
      (N : ℕ) [NeZero N] (aux_sym_4014 : σ₀ ⊕ σ₁ → ℕ) [∀ γ, NeZero (aux_sym_4014 γ)] (aux_sym_7877 : AuxNs4655 w sc g c' σ₀ σ₁ h_step_41925 h_step_39495 N aux_sym_4014),
    ∀ (k : ℕ), (k : ℝ) ≤ sc.T ^ 61 →
    ∀ v : ℤ, |v| ≤ (k : ℤ) + 2 →
    ∃ z : w.W.M.F, w.AuxNs1526 z ∧ AuxNs2652 z (⌈2 * aux_sym_7877.aux_sym_998 * sc.T ^ 4⌉₊ + 4) ∧ w.aux_decl_136 z ≤ (g.β * sc.T) ^ c' ∧
      sc.ω.AuxNs6603 (sc.T ^ 190)⁻¹ fun P =>
        ∀ E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → aux_sym_1797 → ZMod ((P : ℕ) ^ sc.n),
          w.algHomZmodDef_5 P sc.n (sc.τ / 4) E aux_sym_7877.V →
          dist (w.aux_sym_27 P z) (w.aux_sym_345.aux_decl_413 P sc.n aux_sym_7877.b
            (zmodDef_11 E (none, aux_sym_7877.τ) (some (.inr aux_sym_7877.j), aux_sym_7877.τ) (v : ZMod ((P : ℕ) ^ sc.n)))) ≤
            g.β * (sc.T ^ 190)⁻¹ := by
  obtain ⟨cH, h_step_39626⟩ := hH 200
  refine ⟨3 * cH + 1001, by omega, ?_⟩
  intro w sc g h_step_30198 hIn h_step_45000 σ₀ σ₁ _ _ _ _ h_step_41925 h_step_39495 _ _ _ _ N _ aux_sym_4014 _ aux_sym_7877 k hk v aux_sym_6589
  have h_step_15071 : w.AuxNs5751 cH sc g sc.T := (AuxNs1686.AuxNs3444.mono w (by omega) h_step_30198).2
  obtain ⟨⟨he, -⟩, -, -, h_step_49283, hlo, hΛ, -, -, -⟩ := h_step_30198.1
  have hT := sc.aux_sym_5686
  have aux_sym_4786 : 0 < sc.T := by linarith
  have aux_sym_9572 : 1 ≤ sc.T := by linarith
  have h_step_20842 : sc.T ^ 200 ≤ g.β := le_trans (pow_le_pow_right₀ aux_sym_9572 (by omega)) h_step_49283
  have h_step_10953 : 1 ≤ g.β := le_trans (one_le_pow₀ aux_sym_9572) h_step_20842
  have h_step_45884 : 100 ≤ g.β * sc.T := by nlinarith
  have h_step_17974 : 1 ≤ g.β * sc.T := by linarith
  have h_step_15998 := aux_sym_7877.fld_529
  have h_step_37753 := aux_sym_7877.fld_901
  have h_step_47831 : 0 ≤ aux_sym_7877.aux_sym_998 := by linarith
  have h_step_45720 : ((aux_sym_7877.aux_sym_998.toNNReal : ℝ)) = aux_sym_7877.aux_sym_998 := Real.coe_toNNReal _ h_step_47831
  have aux_sym_4939 : 1 ≤ (g.β * sc.T) ^ (3 * cH + 1001) := one_le_pow₀ h_step_17974
  have h_step_29575 : 1000 ≤ 3 * cH + 1000 := by omega
  have hD1 : 1 ≤ Fintype.card w.D := w.card_le_lem_2
  have h_step_23847 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast hD1
  have h_step_50758 : Fintype.card (L ≃ₐ[ℚ] L) = Fintype.card w.D := by
    rw [w.finrank_card_eq_lem, ← Nat.card_eq_fintype_card]; exact IsGalois.card_aut_eq_finrank ℚ L
  have h_step_45970 : (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ sc.T := by
    rw [Fintype.card_prod, h_step_50758]; push_cast; linarith [aux_sym_7877.card]
  have h_step_22466 : 1 ≤ Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) := Fintype.card_pos
  have h_step_29584 : (1 : ℝ) ≤ Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) := by exact_mod_cast h_step_22466
  have h_step_24382 : (Fintype.card w.D : ℝ) ≤ sc.T := by
    have h1 : (1 : ℝ) ≤ Fintype.card (Option (σ₀ ⊕ σ₁)) := by exact_mod_cast Fintype.card_pos
    exact le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) h1) aux_sym_7877.card
  have h_step_35407 : 0 ≤ w.aux_sym_9065 := le_trans (by positivity) w.card_le_lem_138
  have hinv : (sc.T ^ 1000)⁻¹ ≤ (sc.T ^ (4 * 200 + 4))⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ aux_sym_9572 (by norm_num))
  have h_step_6768 : sc.τ ≤ (sc.T ^ 1000)⁻¹ := aux_le_lem_9589 hT (by omega : 1000 ≤ 3 * cH + 1001) sc.aux_sym_1729 he sc.fld_2523
  have h_step_7542 : ∀ P ∈ sc.ω.S, 7 ≤ (P : ℕ) := by
    intro P hP
    have h1 := (sc.aux_sym_7862 P hP).1
    have h2 : g.β * sc.T ≤ (g.β * sc.T) ^ (3 * cH + 1001) := by
      calc g.β * sc.T = (g.β * sc.T) ^ 1 := (pow_one _).symm
        _ ≤ _ := pow_le_pow_right₀ h_step_17974 (by omega)
    have : (7 : ℝ) ≤ (P : ℕ) := by linarith
    exact_mod_cast this
  have h_step_18853 : ∀ α, AuxNs2909 (AuxNs6897.aux_sym_8101 aux_sym_7877 v α) := fun α => by
    cases α with
    | none => exact AuxNs6897.aux_lem_10075 aux_sym_7877 v
    | some γ => exact aux_sym_7877.fld_499 γ
  have h_step_39531 : ∀ x : ℕ, 0 < x → (Fintype.card w.D : ℝ) * Real.log x ≤ sc.T → (x : ℝ) ≤ Real.exp sc.T := by
    intro x hx h
    have hx' : (0 : ℝ) < x := by exact_mod_cast hx
    have h_step_17229 : 0 ≤ Real.log x := Real.log_nonneg (by exact_mod_cast hx)
    have : Real.log x ≤ sc.T := le_trans (le_mul_of_one_le_left h_step_17229 h_step_23847) h
    exact (Real.log_le_iff_le_exp hx').1 this
  have h_step_38577 : ∀ x : ℝ, sc.Y ^ sc.n * (g.β * sc.T) ^ (3 * cH + 1001) ≤ x → 0 ≤ x →
      sc.Y ^ sc.n * (g.β * sc.T) ^ cH ≤ x := by
    intro x hx hx0
    rcases le_or_gt (sc.Y ^ sc.n) 0 with h | h
    · have : sc.Y ^ sc.n * (g.β * sc.T) ^ cH ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h (by positivity)
      linarith
    · have := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h_step_17974 (by omega : cH ≤ 3 * cH + 1001)) h.le
      linarith
  have h_step_49332 : (aux_sym_4014 (.inr aux_sym_7877.j) : ℝ) ≤ N := by
    have : (aux_sym_4014 (.inr aux_sym_7877.j) : ℝ) ≤ aux_sym_4014 (.inr aux_sym_7877.j) * sc.T ^ (3 * cH + 1001) :=
      le_mul_of_one_le_right (by positivity) (one_le_pow₀ aux_sym_9572)
    linarith [aux_sym_7877.log_card_fld_4.1]
  have h_step_46304 : ∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ cH ≤ (AuxNs6897.aux_sym_9275 N aux_sym_4014 α : ℝ) := fun α => by
    cases α with
    | none => exact h_step_38577 _ (((aux_sym_7877.log_card_fld_3 _).1).trans h_step_49332) (by positivity)
    | some γ => exact h_step_38577 _ (aux_sym_7877.log_card_fld_3 γ).1 (by positivity)
  have h_step_44543 : ∀ α, (AuxNs6897.aux_sym_9275 N aux_sym_4014 α : ℝ) ≤ Real.exp sc.T := fun α => by
    cases α with
    | none => exact h_step_39531 N (NeZero.pos N) aux_sym_7877.log_card_fld_4.2
    | some γ => exact h_step_39531 _ (NeZero.pos _) (aux_sym_7877.log_card_fld_3 γ).2
  have J : ∀ i : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L), w.AuxStruct96 sc.ω i.2 (AuxNs6897.aux_sym_9275 N aux_sym_4014 i.1) sc.n (aux_sym_7877.a i)
      (sc.T ^ cH) (g.β * sc.T ^ cH) (sc.T ^ 200)⁻¹ (sc.T ^ (4 * 200 + 4))⁻¹ (sc.T ^ 200)⁻¹ := fun i =>
    Classical.choice (h_step_39626 w i.2 sc g h_step_15071 (aux_sym_7877.a i) (AuxNs6897.aux_sym_9275 N aux_sym_4014 i.1) (aux_sym_7877.aux_sym_3831 i) (aux_sym_7877.fld_2634 i)
      (aux_sym_7877.le_one i) (h_step_46304 i.1) (h_step_44543 i.1))
  have h_step_45916 := g.fld_2271
  have h_step_46660 : (g.β * sc.T) ^ (3 * cH + 1000) ≤ sc.ω.Λ := le_trans (pow_le_pow_right₀ h_step_17974 (by omega)) hΛ
  obtain ⟨-, ⟨y, hyR, -, h_step_40733⟩, -⟩ := w.dist_log_eq_zero_of_nnreal_lem (δ := (sc.T ^ 200)⁻¹) J aux_sym_7877.aux_sym_3831
    (AuxNs6897.aux_sym_8101 aux_sym_7877 v) h_step_18853 (fun _ => 1) (fun _ => le_rfl)
    (N := Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) le_rfl h_step_22466 (one_le_pow₀ aux_sym_9572) (by positivity)
    (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ aux_sym_9572)) (by positivity) (by positivity) hIn
    (AuxNs6897.log_le_lem_608 hT h_step_10953 h_step_29584 h_step_45970 (Nat.cast_nonneg _) h_step_24382 h_step_35407 h_step_45000 h_step_46660)
  simp only [one_mul] at h_step_40733
  have h_step_9945 := AuxNs1686.aux_sym_1065.smul w aux_sym_7877.aux_sym_3831 h_step_40733 aux_sym_7877.aux_sym_998.toNNReal
  have hy1 := IsRat.aux_sym_7795 hyR aux_sym_7877.aux_sym_998.toNNReal
  have hb : ∀ i, AuxNs5949 sc.n (aux_sym_7877.b i) := fun i => AuxNs5949.smul (aux_sym_7877.aux_sym_3831 i) aux_sym_7877.aux_sym_998.toNNReal
  have h_step_3873 : (Fintype.card w.D : ℝ) * ((((k + 2) * aux_sym_4014 (.inr aux_sym_7877.j) : ℕ)) : ℝ) / N ≤ 3 * (sc.T ^ 939)⁻¹ := by
    have h_step_17208 : (0 : ℝ) < aux_sym_4014 (.inr aux_sym_7877.j) := by exact_mod_cast NeZero.pos _
    have hD0 : (0 : ℝ) < Fintype.card w.D := by linarith
    have aux_sym_6804 : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
    have h_step_17581 : (aux_sym_4014 (.inr aux_sym_7877.j) : ℝ) * sc.T ^ (3 * cH + 1000) ≤ N / Fintype.card w.D := by
      rw [le_div_iff₀ hD0]
      have h1 := aux_sym_7877.log_card_fld_4.1
      have e1 : sc.T ^ (3 * cH + 1001) = sc.T ^ (3 * cH + 1000) * sc.T := pow_succ _ _
      rw [e1] at h1
      have hp : 0 ≤ (aux_sym_4014 (.inr aux_sym_7877.j) : ℝ) * sc.T ^ (3 * cH + 1000) := by positivity
      calc (aux_sym_4014 (.inr aux_sym_7877.j) : ℝ) * sc.T ^ (3 * cH + 1000) * Fintype.card w.D
          ≤ (aux_sym_4014 (.inr aux_sym_7877.j) : ℝ) * sc.T ^ (3 * cH + 1000) * sc.T := mul_le_mul_of_nonneg_left h_step_24382 hp
        _ = (aux_sym_4014 (.inr aux_sym_7877.j) : ℝ) * (sc.T ^ (3 * cH + 1000) * sc.T) := by ring
        _ ≤ N := h1
    have h2 := aux_le_lem_1278 hT h_step_29575 hk h_step_17208 h_step_17581
    have e : (Fintype.card w.D : ℝ) * ((((k + 2) * aux_sym_4014 (.inr aux_sym_7877.j) : ℕ)) : ℝ) / N
        = ((k : ℝ) + 2) * aux_sym_4014 (.inr aux_sym_7877.j) / (N / Fintype.card w.D) := by
      push_cast
      field_simp
    rw [e]
    exact h2
  have hsum : 2 * (sc.τ / 4) + Fintype.card w.D * ((((k + 2) * aux_sym_4014 (.inr aux_sym_7877.j) : ℕ)) : ℝ) / N ≤
      (sc.T ^ (4 * 200 + 4))⁻¹ := by
    have := aux_le_lem_336 hT sc.aux_sym_3445.le h_step_6768 h_step_3873
    linarith
  have hmono : ∀ (P : Nat.Primes) {ε ε' : ℝ}
      (E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → aux_sym_1797 → ZMod ((P : ℕ) ^ sc.n)) (V : Option (σ₀ ⊕ σ₁) → aux_sym_1797 → 𝓞 L),
      w.algHomZmodDef_5 P sc.n ε E V → ε ≤ ε' → w.algHomZmodDef_5 P sc.n ε' E V :=
    fun P _ _ E V h hle => ⟨h.1, fun α τ' => (h.2 α τ').trans hle⟩
  have h_step_49203 := AuxNs6897.card_le_lem_367 aux_sym_7877 v aux_sym_6589
  have h_step_4305 : ∀ P ∈ sc.ω.S, ∃ E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → aux_sym_1797 → ZMod ((P : ℕ) ^ sc.n),
      w.algHomZmodDef_5 P sc.n (sc.T ^ (4 * 200 + 4))⁻¹ E (fun α => w.algHomDef_175 1 (AuxNs6897.aux_sym_8101 aux_sym_7877 v α)) := by
    intro P hP
    obtain ⟨E, hE⟩ := AuxNs1686.alg_hom_zmod_mem_lem (by omega) h_step_30198 hIn aux_sym_7877 P hP
    exact ⟨_, hmono P _ _ (AuxNs6897.zmod_of_alg_hom_option_lem aux_sym_7877 P sc.n v E hE h_step_49203) hsum⟩
  have h_step_14260 : ∀ P ∈ sc.ω.S, ∀ E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → aux_sym_1797 → ZMod ((P : ℕ) ^ sc.n),
      AuxNs2909 (fun o i => E i o) → aux_sym_2804 (w.aux_sym_345.aux_decl_413 P sc.n aux_sym_7877.b E) ≤ aux_sym_7877.aux_sym_998 * sc.T := by
    intro P hP E hE
    refine (w.aux_sym_345.log_card_le_of_nnreal_lem_3 P (h_step_7542 P hP) hb (ϱ := aux_sym_7877.aux_sym_998.toNNReal) (fun i μ _ => ?_) hE).trans ?_
    · show aux_sym_7877.aux_sym_998.toNNReal * aux_sym_7877.a i 0 μ ≤ aux_sym_7877.aux_sym_998.toNNReal
      exact mul_le_of_le_one_right (by positivity) (aux_sym_7877.le_one i 0 μ)
    · rw [h_step_45720]
      apply mul_le_mul_of_nonneg_left _ h_step_47831
      have hP1 : (1 : ℝ) ≤ (P : ℕ) := by
        have := h_step_7542 P hP
        exact_mod_cast (by omega : 1 ≤ (P : ℕ))
      have h_step_43370 : ((P : ℕ) : ℝ) ≤ sc.Y := (sc.aux_sym_7862 P hP).2
      have h_step_660 : Real.log ((P : ℕ) : ℝ) ≤ Real.log sc.Y := Real.log_le_log (by linarith) h_step_43370
      have h_step_17229 : 0 ≤ Real.log ((P : ℕ) : ℝ) := Real.log_nonneg hP1
      have hnl : (sc.n : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ sc.T :=
        le_trans (mul_le_mul_of_nonneg_left h_step_660 (Nat.cast_nonneg _)) sc.log_fld_46
      have key := mul_le_mul h_step_45970 hnl (mul_nonneg (Nat.cast_nonneg _) h_step_17229) aux_sym_4786.le
      calc Real.sqrt (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) * sc.n * Real.log ((P : ℕ) : ℝ))
          ≤ Real.sqrt (sc.T * sc.T) := Real.sqrt_le_sqrt (by rw [mul_assoc]; exact key)
        _ = sc.T := Real.sqrt_mul_self aux_sym_4786.le
  obtain ⟨h_step_45126, h_step_24277⟩ := aux_le_lem_9532 hT h_step_45970
  obtain ⟨he1, hfin⟩ := aux_le_lem_1264 hT (Nat.cast_nonneg _) h_step_45970 h_step_20842 h_step_37753
  obtain ⟨z, h_step_45221, h_step_36988, h_step_11302, -, hzy⟩ := w.dist_le_of_zmod_nnreal_lem_17 (ζ := sc.T) hb hy1 h_step_9945 hIn
    (lt_of_le_of_lt h_step_45126 h_step_24277) h_step_4305 (fun P hP E hE => h_step_14260 P hP E (by convert hE)) (le_trans h_step_10953 h_step_15998) hT aux_sym_4786.le le_rfl (by positivity)
    (by rw [h_step_45720]; exact mul_le_of_le_one_right h_step_47831 he1)
  refine ⟨z, h_step_45221, h_step_36988, ?_, ?_⟩
  · refine h_step_11302.trans (hy1.ht.trans ?_)
    rw [h_step_45720]
    refine le_trans (AuxNs6897.log_le_lem_528 hT h_step_10953 h_step_29584 h_step_45970 h_step_35407 h_step_45000 h_step_47831 h_step_37753) ?_
    exact pow_le_pow_right₀ h_step_17974 (by omega)
  ·
    refine AuxNs26.AuxNs6603.mono _ h_step_9945 h_step_45126 (fun P hP hQ E hE => ?_)
    have h_step_42058 := hmono P _ _ (AuxNs6897.zmod_of_alg_hom_option_lem aux_sym_7877 P sc.n v E hE h_step_49203) hsum
    have hd := hQ _ h_step_42058
    change dist _ (w.aux_sym_345.aux_decl_413 P sc.n aux_sym_7877.b _) ≤ _ at hd
    rw [AuxNs6897.of_alg_hom_zmod_lem_11 aux_sym_7877 P (h_step_7542 P hP) E (by convert hE.1), h_step_45720] at hd
    have hz' := hzy
    rw [h_step_45720] at hz'
    calc dist (w.aux_sym_27 P z) (w.aux_sym_345.aux_decl_413 P sc.n aux_sym_7877.b
          (zmodDef_11 E (none, aux_sym_7877.τ) (some (.inr aux_sym_7877.j), aux_sym_7877.τ) (v : ZMod ((P : ℕ) ^ sc.n))))
        ≤ dist (w.aux_sym_27 P z) (w.aux_sym_27 P (aux_sym_7877.aux_sym_998.toNNReal • y)) + dist (w.aux_sym_27 P (aux_sym_7877.aux_sym_998.toNNReal • y))
          (w.aux_sym_345.aux_decl_413 P sc.n aux_sym_7877.b
            (zmodDef_11 E (none, aux_sym_7877.τ) (some (.inr aux_sym_7877.j), aux_sym_7877.τ) (v : ZMod ((P : ℕ) ^ sc.n)))) :=
          dist_triangle _ _ _
      _ ≤ dist z (aux_sym_7877.aux_sym_998.toNNReal • y) +
          aux_sym_7877.aux_sym_998 * (41 * (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) : ℝ) * (sc.T ^ 200)⁻¹ +
            (sc.T ^ 200)⁻¹) := add_le_add (w.dist_le_lem_245 P z _) hd
      _ ≤ g.β * (sc.T ^ 190)⁻¹ := by linarith

end aux_sym_9833.Field.AuxNs305
