module

public import Proofs.Measure.MeasureGaloisNumberField172
public import Proofs.Measure.MeasureGaloisNumberFieldLe224
public import Proofs.Measure.MeasureGaloisNumberField213
public import Proofs.Measure.MeasureGaloisNumberFieldLe270
public import Proofs.ZMod.ZmodPrimeNnrealEq11

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace aux_sym_10207.AuxNs214.AuxNs1078

open aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem dist_le_lem_292 {X : Type} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] (u v a b c d : X) :
    dist ((((u ⊞₂ a) ⊞₂ b) ⊞₂ c) ⊞₂ d) ((((v ⊞₂ a) ⊞₂ b) ⊞₂ c) ⊞₂ d) ≤ dist u v := by
  have h1 := dist_lem_19 (((u ⊞₂ a) ⊞₂ b) ⊞₂ c) d (((v ⊞₂ a) ⊞₂ b) ⊞₂ c) d
  have h2 := dist_lem_19 ((u ⊞₂ a) ⊞₂ b) c ((v ⊞₂ a) ⊞₂ b) c
  have h3 := dist_lem_19 (u ⊞₂ a) b (v ⊞₂ a) b
  have h4 := dist_lem_19 u a v a
  simp only [dist_self, add_zero] at h1 h2 h3 h4
  linarith

open Classical in
theorem alg_hom_zmod_le_of_card_lem {w : AuxNs1686 L} {ω : AuxNs26} {S G : ℝ} (hreg : w.AuxNs6363 ω S G) {n : ℕ} {σ : Type}
    [Fintype σ] {a : Nat.Primes → σ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (ha : AuxNs2219 ω S n a)
    (hσ : 2 * (Fintype.card (σ × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S) {q q' : σ → ℕ} [∀ α, NeZero (q α)]
    [∀ α, NeZero (q' α)] (hq : w.AuxNs2627 ω S n q) (hq' : w.AuxNs2627 ω S n q') (h_step_55426 : ∀ α, (q' α : ℝ) * S ^ 20 ≤ q α)
    (h_step_34892 : ∀ α, ∀ P ∈ ω.S, (Fintype.card w.D : ℝ) * (P : ℝ) ^ n * S ^ 20 ≤ q' α)
    {θ T : ℝ≥0} (hθ : (θ : ℝ) ≤ S) (hTS : (T : ℝ) = S)
    {Z : aux_sym_1797 → (α : σ) → aux_sym_8728 w.D (q α)} {X' : aux_sym_1797 → (α : σ) → aux_sym_8728 w.D (q' α)} {I I' : Finset aux_sym_247}
    (hd : Disjoint I I') (h_step_24688 : AuxNs2909 (aux_sym_352 Z X')) (h_step_42346 : auxDef_10189 Z (aux_sym_9859 I)) (h_step_5212 : auxDef_10189 (aux_sym_9859 I) Z)
    (hXI : auxDef_10189 X' (aux_sym_9859 I')) (hIX : auxDef_10189 (aux_sym_9859 I') X') {y₀ : w.W.M.F} {f₀ : Nat.Primes → ℝ}
    (h_step_27967 : ∀ P ∈ ω.S, ∀ E : σ × (L ≃ₐ[ℚ] L) → aux_sym_1797 → ZMod ((P : ℕ) ^ n),
      w.AuxNs1163 P n (aux_sym_358 S) E (auxDef_9001 w fun α o => auxDef_3892 (w.aux_decl_33 1) (Z o α) (aux_sym_1850 (w.aux_decl_33 1) (X' o α))) →
        dist (w.aux_sym_27 P y₀) (w.aux_sym_345.aux_decl_413 P n (a P) E) ≤ f₀ P)
    (y : w.W.M.F) {P : Nat.Primes} (hP : P ∈ ω.S) :
    ∃ E : (σ ⊕ σ) × (L ≃ₐ[ℚ] L) → aux_sym_1797 → ZMod ((P : ℕ) ^ n),
      w.AuxNs1163 P n (4 * aux_sym_358 S) E (auxDef_9001 w fun γ o => AuxStruct11.auxDef_2921 Z X' γ o) ∧
      (dist (w.aux_sym_27 P y) ((((w.aux_sym_27 P y₀ ⊞₂ θ • aux_sym_9505 (w.A.res P) X') ⊞₂ T • aux_sym_9505 (w.A.res P) Z) ⊞₂
          T • finsetDef_215 (w.A.res P) I) ⊞₂ θ • finsetDef_215 (w.A.res P) I') ≤ S⁻¹ ^ 8 →
        dist (w.aux_sym_27 P y) (w.aux_sym_345.aux_decl_413 P n (algHomNnrealDef_8 a θ P) E) ≤ f₀ P + S⁻¹ ^ 2) := by
  classical
  have h_step_4953 : (100 : ℝ) ≤ S := hreg.1.1
  have hS0 : (0 : ℝ) < S := by linarith
  have hω : w.AuxStruct101 ω := hreg.2.1
  have hD : (Fintype.card w.D : ℝ) ≤ S := hreg.aux_lem_451
  have h_step_10088 : (Fintype.card (σ × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S := by
    have := (Nat.cast_nonneg (Fintype.card (σ × (L ≃ₐ[ℚ] L))) : (0 : ℝ) ≤ _); linarith
  have hcard : (Fintype.card σ : ℝ) ≤ S := by
    have hG : 1 ≤ Fintype.card (L ≃ₐ[ℚ] L) := Fintype.card_pos
    have h1 : (Fintype.card σ : ℝ) ≤ Fintype.card (σ × (L ≃ₐ[ℚ] L)) := by
      rw [Fintype.card_prod]; exact_mod_cast Nat.le_mul_of_pos_right _ hG
    linarith
  have h_step_13495 : 0 ≤ aux_sym_9833.aux_sym_358 S := by unfold aux_sym_9833.aux_sym_358; positivity
  have h_step_4159 : aux_sym_9833.aux_sym_358 S ≤ 1 / 10 := by
    have hinv : S⁻¹ ≤ 1 / 100 := by rw [inv_le_comm₀ hS0 (by norm_num)]; linarith
    unfold aux_sym_9833.aux_sym_358
    calc S⁻¹ ^ 20 ≤ S⁻¹ ^ 1 := pow_le_pow_of_le_one (by positivity) (by linarith) (by norm_num)
      _ ≤ 1 / 10 := by rw [pow_one]; linarith
  have h_step_20967 : S * aux_sym_9833.aux_sym_358 S ≤ 1 / 100 := by
    have hinv : S⁻¹ ≤ 1 / 100 := by rw [inv_le_comm₀ hS0 (by norm_num)]; linarith
    have : S * aux_sym_9833.aux_sym_358 S = S⁻¹ ^ 19 := by unfold aux_sym_9833.aux_sym_358; field_simp
    rw [this]
    calc S⁻¹ ^ 19 ≤ S⁻¹ ^ 1 := pow_le_pow_of_le_one (by positivity) (by linarith) (by norm_num)
      _ ≤ 1 / 100 := by rw [pow_one]; linarith
  have h_step_8925 : aux_sym_9833.aux_sym_358 S ≤ S * aux_sym_9833.aux_sym_358 S := le_mul_of_one_le_left h_step_13495 (by linarith)
  have h_step_14798 : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ (by linarith)
  have aux_sym_2075 : ∀ x y : ℝ, 0 ≤ x → x * S ^ 20 ≤ y → x / y ≤ aux_sym_9833.aux_sym_358 S := by
    intro x y hx hxy
    rcases eq_or_lt_of_le hx with hx0 | hx0
    · rw [← hx0, zero_div]; exact h_step_13495
    have hy : 0 < y := lt_of_lt_of_le (by positivity) hxy
    rw [div_le_iff₀ hy]
    unfold aux_sym_9833.aux_sym_358
    rw [inv_pow]
    calc x = (S ^ 20)⁻¹ * (x * S ^ 20) := by field_simp
      _ ≤ (S ^ 20)⁻¹ * y := mul_le_mul_of_nonneg_left hxy (by positivity)
  have hSp : P ∈ w.aux_sym_5458 := hω hP
  have h_step_7542 : 7 ≤ (P : ℕ) := ω.aux_sym_9979 P hP
  haveI hm0 : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero n P.2.ne_zero⟩
  have h_step_18853 : AuxNs2909 Z := (aux_sym_3104.1 h_step_24688).1
  have h_step_45997 : AuxNs2909 X' := (aux_sym_3104.1 h_step_24688).2.1
  have h_step_22689 : ∀ α, (q' α : ℝ) ≤ q α := fun α =>
    (le_mul_of_one_le_right (Nat.cast_nonneg _) h_step_14798).trans (h_step_55426 α)
  have h_step_17116 : ∀ α, (Fintype.card w.D : ℝ) * (((P : ℕ) ^ n : ℕ) : ℝ) * S ^ 20 ≤ q' α := fun α => by
    rw [Nat.cast_pow]; exact h_step_34892 α P hP
  have h_step_51071 : ∀ α, (Fintype.card w.D : ℝ) * (((P : ℕ) ^ n : ℕ) : ℝ) / q' α ≤ aux_sym_9833.aux_sym_358 S := fun α =>
    aux_sym_2075 _ _ (by positivity) (h_step_17116 α)
  have h_step_23464 : ∀ α, (Fintype.card w.D : ℝ) * (((P : ℕ) ^ n : ℕ) : ℝ) / q α ≤ aux_sym_9833.aux_sym_358 S := fun α =>
    aux_sym_2075 _ _ (by positivity) ((h_step_17116 α).trans (h_step_22689 α))
  have h_step_3873 : ∀ α, (Fintype.card w.D : ℝ) * q' α / q α ≤ S * aux_sym_9833.aux_sym_358 S := fun α => by
    rw [mul_div_assoc]
    exact mul_le_mul hD (aux_sym_2075 _ _ (Nat.cast_nonneg _) (h_step_55426 α)) (by positivity) hS0.le
  have h_step_3379 : ∀ α, 4 * (((P : ℕ) ^ n : ℕ) : ℝ) * S ^ 20 ≤ q α := fun α => by
    rw [Nat.cast_pow]; exact (hq α).2 P hP
  have h_step_35802 : ∀ α, 4 * (((P : ℕ) ^ n : ℕ) : ℝ) * S ^ 20 ≤ q' α := fun α => by
    rw [Nat.cast_pow]; exact (hq' α).2 P hP
  obtain ⟨Θ, aux_sym_2771, _, _, _, _, _, _, dec, aux_sym_10547, F, F', Q, Q', hinj, h_step_21209, h_step_31253, h_step_45849, hU, h_step_27221, h_step_55304⟩ :=
    zmod_card_le_lem_2 h_step_24688 (m := (P : ℕ) ^ n) (fun α => aux_sym_9833.AuxStruct11.aux_le_lem_891 h_step_4953 (h_step_3379 α))
      (fun α => aux_sym_9833.AuxStruct11.aux_le_lem_891 h_step_4953 (h_step_35802 α))
  have h_step_4308 := MeasureGaloisNs65.of_zmod_lem_136 w hSp h_step_31253 h_step_45849 hU (t := 4 * aux_sym_9833.aux_sym_358 S)
    (fun α => (h_step_27221 α).trans ((h_step_23464 α).trans (by linarith)))
    (fun α => (h_step_55304 α).trans ((h_step_51071 α).trans (by linarith)))
  refine ⟨_, h_step_4308, fun h_step_52168 => ?_⟩
  obtain ⟨hA, -, aux_sym_5417⟩ := id ha
  have h_step_47097 : ∀ i, AuxNs5949 n (a P i) := (hA P hP).1
  have h_step_37541 : ∀ i j μ, (a P i j μ : ℝ) ≤ S := (hA P hP).2
  have h_step_56121 : (n : ℝ) * Real.log P ≤ S := aux_sym_5417 P hP
  have h_step_8840 : ∀ α, ∀ P' ∈ ω.S, (P' : ℕ) ^ n ≤ q α := fun α P' hP' =>
    aux_sym_9833.AuxStruct11.aux_le_lem_891 h_step_4953 (by rw [Nat.cast_pow]; exact (hq α).2 P' hP')
  have h_step_46654 : ∀ α, ∀ P' ∈ ω.S, (Fintype.card w.D : ℝ) * (P' : ℝ) ^ n * S ^ 20 ≤ q α := fun α P' hP' =>
    (h_step_34892 α P' hP').trans (h_step_22689 α)
  obtain ⟨-, -, htP⟩ := of_alg_hom_nnreal_lem_12 (by linarith) hω ha h_step_8840 h_step_46654
    (X := fun α o => auxDef_3892 (w.aux_decl_33 1) (Z o α) (aux_sym_9833.Field.aux_sym_1850 (w.aux_decl_33 1) (X' o α))) (AuxStruct11.aux_lem_21056 (w.aux_decl_33 1) h_step_24688)
  obtain ⟨-, -, -, E'', h_step_311⟩ := htP P hP
  obtain ⟨aux_sym_10045, h_step_27417⟩ := MeasureGaloisNs65.alg_hom_card_le_of_zmod_lem_5 w hSp h_step_31253 h_step_45849 h_step_24688 hU h_step_27221 h_step_55304
  have h_step_660 : 0 ≤ (n : ℝ) * Real.log P :=
    mul_nonneg (Nat.cast_nonneg n) (Real.log_nonneg (by exact_mod_cast (Nat.Prime.one_lt P.2).le))
  have h_step_29808 : ∀ t h : ℝ, 0 ≤ aux_sym_406 t h := fun t h => Real.sqrt_nonneg _
  have h1 : dist (w.aux_sym_27 P y₀) (w.aux_sym_345.aux_decl_413 P n (a P) (fun i o => sumDef_37 (w.aux_decl_33 1) (MeasureGaloisNs65.aux_sym_7793 w P hSp n) (F o i.1) i.2 + sumDef_37 (w.aux_decl_33 1) (MeasureGaloisNs65.aux_sym_7793 w P hSp n) (F' o i.1) i.2)) ≤
      f₀ P + S⁻¹ ^ 4 := by
    have h_step_45830 : ∀ i : σ × (L ≃ₐ[ℚ] L), aux_sym_297 (fun o => E'' i o ≠ sumDef_37 (w.aux_decl_33 1) (MeasureGaloisNs65.aux_sym_7793 w P hSp n) (F o i.1) i.2 + sumDef_37 (w.aux_decl_33 1) (MeasureGaloisNs65.aux_sym_7793 w P hSp n) (F' o i.1) i.2) ≤
        aux_sym_9833.aux_sym_358 S + (aux_sym_9833.aux_sym_358 S + aux_sym_9833.aux_sym_358 S + S * aux_sym_9833.aux_sym_358 S) := fun i =>
      (aux_sym_9833.AuxStruct11.aux_le_lem_6000 (E'' i)
        (fun o => w.aux_sym_3555 P n (i.2 • aux_sym_9833.Field.aux_sym_1850 (w.aux_decl_33 1)
          (auxDef_3892 (w.aux_decl_33 1) (Z o i.1) (aux_sym_9833.Field.aux_sym_1850 (w.aux_decl_33 1) (X' o i.1)))))
        (fun o => sumDef_37 (w.aux_decl_33 1) (MeasureGaloisNs65.aux_sym_7793 w P hSp n) (F o i.1) i.2 + sumDef_37 (w.aux_decl_33 1) (MeasureGaloisNs65.aux_sym_7793 w P hSp n) (F' o i.1) i.2)).trans
          (add_le_add (h_step_311.2 i) ((h_step_27417 i.1 i.2).trans (by linarith [h_step_23464 i.1, h_step_51071 i.1, h_step_3873 i.1])))
    have h_step_54295 := w.aux_sym_345.dist_log_le_of_zmod_lem P h_step_47097 h_step_37541 h_step_311.1 aux_sym_10045 (by positivity) (by linarith) h_step_45830
    have h_step_54248 : dist (w.aux_sym_345.aux_decl_413 P n (a P) E'')
        (w.aux_sym_345.aux_decl_413 P n (a P) (fun i o => sumDef_37 (w.aux_decl_33 1) (MeasureGaloisNs65.aux_sym_7793 w P hSp n) (F o i.1) i.2 + sumDef_37 (w.aux_decl_33 1) (MeasureGaloisNs65.aux_sym_7793 w P hSp n) (F' o i.1) i.2)) ≤ S⁻¹ ^ 4 := by
      refine h_step_54295.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_step_10088 (by linarith))
        (h_step_29808 _ _)).trans ?_)
      exact SqrtNs4.aux_le_lem_4754 h_step_4953 (by positivity) (by linarith) h_step_660 h_step_56121
    calc dist (w.aux_sym_27 P y₀) (w.aux_sym_345.aux_decl_413 P n (a P) (fun i o => sumDef_37 (w.aux_decl_33 1) (MeasureGaloisNs65.aux_sym_7793 w P hSp n) (F o i.1) i.2 + sumDef_37 (w.aux_decl_33 1) (MeasureGaloisNs65.aux_sym_7793 w P hSp n) (F' o i.1) i.2))
        ≤ dist (w.aux_sym_27 P y₀) (w.aux_sym_345.aux_decl_413 P n (a P) E'') + dist (w.aux_sym_345.aux_decl_413 P n (a P) E'')
            (w.aux_sym_345.aux_decl_413 P n (a P) (fun i o => sumDef_37 (w.aux_decl_33 1) (MeasureGaloisNs65.aux_sym_7793 w P hSp n) (F o i.1) i.2 + sumDef_37 (w.aux_decl_33 1) (MeasureGaloisNs65.aux_sym_7793 w P hSp n) (F' o i.1) i.2)) :=
          dist_triangle _ _ _
      _ ≤ f₀ P + S⁻¹ ^ 4 := add_le_add (h_step_27967 P hP E'' h_step_311) h_step_54248
  have h_step_41095 : S⁻¹ ^ 19 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))
  have hct : (Fintype.card σ : ℝ) * aux_sym_9833.aux_sym_358 S ≤ S⁻¹ ^ 19 := by
    calc (Fintype.card σ : ℝ) * aux_sym_9833.aux_sym_358 S ≤ S * aux_sym_9833.aux_sym_358 S := mul_le_mul_of_nonneg_right hcard h_step_13495
      _ = S⁻¹ ^ 19 := by unfold aux_sym_9833.aux_sym_358; field_simp
  have h_step_44536 : ∑ α, (Fintype.card w.D : ℝ) * (((P : ℕ) ^ n : ℕ) : ℝ) / q α ≤ S⁻¹ ^ 19 :=
    (Finset.sum_le_sum fun α _ => h_step_23464 α).trans (by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; exact hct)
  have h_step_9505 : ∑ α, (Fintype.card w.D : ℝ) * (((P : ℕ) ^ n : ℕ) : ℝ) / q' α ≤ S⁻¹ ^ 19 :=
    (Finset.sum_le_sum fun α _ => h_step_51071 α).trans (by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; exact hct)
  have h_step_29535 := AuxStruct11.log_card_le_lem_13 h_step_18853 hS0.le (fun α => (hq α).1) hcard
  have h_step_37984 := AuxStruct11.log_card_le_lem_13 h_step_45997 hS0.le (fun α => (hq' α).1) hcard
  have h_step_47768 : 0 ≤ Real.log (Fintype.card ((α : σ) → aux_sym_8728 w.D (q α))) :=
    Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
  have h_step_35217 : 0 ≤ Real.log (Fintype.card ((α : σ) → aux_sym_8728 w.D (q' α))) :=
    Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
  have h_step_35516 := (w.alg_hom_bijective_lem hSp n).1
  have hη := (MeasureGaloisNs65.dist_log_le_of_zmod_lem_2 (w.core P).W' (w.aux_decl_33 1) (MeasureGaloisNs65.aux_sym_7793 w P hSp n) h_step_35516
    h_step_18853 hinj (aux_sym_3104.1 hU).1 h_step_27221 (h_step_44536.trans h_step_41095)).trans
      (aux_sym_9833.AuxStruct11.aux_le_lem_8708 h_step_4953 (Finset.sum_nonneg fun α _ => by positivity) h_step_44536 h_step_47768 h_step_29535.2)
  have aux_sym_600 := (MeasureGaloisNs65.dist_log_le_of_zmod_lem_2 (w.core P).W' (w.aux_decl_33 1) (MeasureGaloisNs65.aux_sym_7793 w P hSp n) h_step_35516
    h_step_45997 h_step_21209 (aux_sym_3104.1 hU).2.1 h_step_55304 (h_step_9505.trans h_step_41095)).trans
      (aux_sym_9833.AuxStruct11.aux_le_lem_8708 h_step_4953 (Finset.sum_nonneg fun α _ => by positivity) h_step_9505 h_step_35217 h_step_37984.2)
  have h_step_48215 : AuxNs2909 (aux_sym_352 (aux_sym_352 (fun o (i : σ × (L ≃ₐ[ℚ] L)) => sumDef_37 (w.aux_decl_33 1) (MeasureGaloisNs65.aux_sym_7793 w P hSp n) (F o i.1) i.2) Q)
      (aux_sym_352 (fun o (i : σ × (L ≃ₐ[ℚ] L)) => sumDef_37 (w.aux_decl_33 1) (MeasureGaloisNs65.aux_sym_7793 w P hSp n) (F' o i.1) i.2) Q')) := by
    let aux_sym_3783 : aux_sym_8728 w.D ((P : ℕ) ^ n) ≃ ((L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) :=
      Equiv.ofBijective _ (w.alg_hom_bijective_lem hSp n)
    let Φ : (σ → aux_sym_8728 w.D ((P : ℕ) ^ n)) ≃ (σ × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) :=
      (Equiv.arrowCongr (Equiv.refl σ) aux_sym_3783).trans (Equiv.curry _ _ _).symm
    convert aux_sym_1069.aux_lem_17925 hU
      ((Φ.prodCongr (Equiv.refl _)).prodCongr (Φ.prodCongr (Equiv.refl _))) using 1 <;> (funext o; rfl)
  have h_step_24761 : ∀ i j μ, a P i j μ ≤ T := fun i j μ => by
    rw [← NNReal.coe_le_coe, hTS]; exact h_step_37541 i j μ
  have h3 := w.aux_sym_345.dist_log_le_of_zmod_lem_7 P h_step_7542 (θ := θ) h_step_47097 (fun i μ => h_step_24761 i 0 μ) h_step_24761 hd h_step_18853.1 h_step_45997.1 h_step_42346 h_step_5212
    hXI hIX h_step_48215 hη aux_sym_600
    (f := fun i z => w.aux_sym_3555 P n (i.2 • aux_sym_9833.Field.aux_sym_1850 (w.aux_decl_33 1) (z i.1)))
    (f' := fun i z => w.aux_sym_3555 P n (i.2 • aux_sym_9833.Field.aux_sym_1850 (w.aux_decl_33 1) (z i.1))) (τ' := aux_sym_9833.aux_sym_358 S) h_step_13495 (by linarith)
    (fun i => (MeasureGaloisNs65.le_of_alg_hom_zmod_lem_2 w hSp h_step_31253 (Q := Q) i.1 i.2).trans ((h_step_27221 i.1).trans (h_step_23464 i.1)))
    (fun i => (MeasureGaloisNs65.le_of_alg_hom_zmod_lem_2 w hSp h_step_45849 (Q := Q') i.1 i.2).trans ((h_step_55304 i.1).trans (h_step_51071 i.1)))
  have h4 : 4 * S * Fintype.card (σ × (L ≃ₐ[ℚ] L)) * aux_sym_406 (2 * aux_sym_9833.aux_sym_358 S) (n * Real.log P) ≤ S⁻¹ ^ 4 := by
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_step_10088 (by linarith)) (h_step_29808 _ _)).trans ?_
    exact aux_le_lem_2922 h_step_4953 (by positivity) (by linarith) h_step_660 h_step_56121
  have hsplit : w.aux_sym_345.aux_decl_413 P n (algHomNnrealDef_8 a θ P) (fun i o => sumDef_37 (w.aux_decl_33 1) (MeasureGaloisNs65.aux_sym_7793 w P hSp n)
        (Sum.elim (fun α => F o α) (fun α => F' o α) i.1) i.2) =
      w.aux_sym_345.aux_decl_413 P n (fun i j μ => min (a P i j μ) θ) (fun i o => sumDef_37 (w.aux_decl_33 1) (MeasureGaloisNs65.aux_sym_7793 w P hSp n) (F o i.1) i.2) ⊞₂
        w.aux_sym_345.aux_decl_413 P n (fun i j μ => a P i j μ - θ) (fun i o => sumDef_37 (w.aux_decl_33 1) (MeasureGaloisNs65.aux_sym_7793 w P hSp n) (F' o i.1) i.2) := by
    have h_step_12117 := ((of_alg_hom_nnreal_lem_14 ha hσ θ).1 P hP).1
    rw [← aux_sym_9833.AuxNs1686.eq_of_zmod_nnreal_lem_17 w.aux_sym_345 P n (Equiv.sumProdDistrib σ σ (L ≃ₐ[ℚ] L)).symm h_step_12117 h_step_4308.1]
    rw [aux_sym_9833.AuxNs1686.eq_of_zmod_nnreal_lem_35 w.aux_sym_345 P h_step_7542 (fun k => h_step_12117 _) ?_]
    · rfl
    · convert aux_sym_1069.aux_lem_17925 h_step_4308.1
        (Equiv.arrowCongr (Equiv.sumProdDistrib σ σ (L ≃ₐ[ℚ] L)) (Equiv.refl (ZMod ((P : ℕ) ^ n)))) using 1 <;>
        (funext o; rfl)
  rw [hsplit]
  have h2 := dist_le_lem_292 (w.aux_sym_27 P y₀)
    (w.aux_sym_345.aux_decl_413 P n (a P) (fun i o => sumDef_37 (w.aux_decl_33 1) (MeasureGaloisNs65.aux_sym_7793 w P hSp n) (F o i.1) i.2 + sumDef_37 (w.aux_decl_33 1) (MeasureGaloisNs65.aux_sym_7793 w P hSp n) (F' o i.1) i.2))
    (θ • aux_sym_9505 (w.A.res P) X') (T • aux_sym_9505 (w.A.res P) Z) (T • finsetDef_215 (w.A.res P) I) (θ • finsetDef_215 (w.A.res P) I')
  have hfin := aux_sym_9833.AuxStruct11.aux_sym_6813 (f := f₀ P) h_step_4953 θ.2 hθ
  have h_step_50466 := dist_triangle4 (w.aux_sym_27 P y)
    ((((w.aux_sym_27 P y₀ ⊞₂ θ • aux_sym_9505 (w.A.res P) X') ⊞₂ T • aux_sym_9505 (w.A.res P) Z) ⊞₂ T • finsetDef_215 (w.A.res P) I) ⊞₂
      θ • finsetDef_215 (w.A.res P) I')
    ((((w.aux_sym_345.aux_decl_413 P n (a P) (fun i o => sumDef_37 (w.aux_decl_33 1) (MeasureGaloisNs65.aux_sym_7793 w P hSp n) (F o i.1) i.2 + sumDef_37 (w.aux_decl_33 1) (MeasureGaloisNs65.aux_sym_7793 w P hSp n) (F' o i.1) i.2) ⊞₂
      θ • aux_sym_9505 (w.A.res P) X') ⊞₂ T • aux_sym_9505 (w.A.res P) Z) ⊞₂ T • finsetDef_215 (w.A.res P) I) ⊞₂ θ • finsetDef_215 (w.A.res P) I')
    (w.aux_sym_345.aux_decl_413 P n (fun i j μ => min (a P i j μ) θ) (fun i o => sumDef_37 (w.aux_decl_33 1) (MeasureGaloisNs65.aux_sym_7793 w P hSp n) (F o i.1) i.2) ⊞₂
      w.aux_sym_345.aux_decl_413 P n (fun i j μ => a P i j μ - θ) (fun i o => sumDef_37 (w.aux_decl_33 1) (MeasureGaloisNs65.aux_sym_7793 w P hSp n) (F' o i.1) i.2))
  rw [hTS] at h3
  have h5 := h_step_50466.trans (add_le_add (add_le_add h_step_52168 h2) h3)
  have aux_sym_10106 := h5.trans (add_le_add (add_le_add le_rfl h1)
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left h4 (by norm_num))))
  exact aux_sym_10106.trans hfin

end aux_sym_10207.AuxNs214.AuxNs1078
