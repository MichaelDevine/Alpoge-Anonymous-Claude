module
public import Proofs.Measure.MeasureGaloisNumberField364
public import Proofs.Measure.MeasureGaloisNumberFieldLe356
public import Proofs.Measure.MeasureGaloisNumberField327
public import Proofs.Measure.MeasureGaloisNumberFieldLe312
public import Proofs.Ideal.IdealRingHomNnrealEq
public import Proofs.Measure.MeasureMatrixZmod30
public import Proofs.Measure.MeasureMatrixZmod29
public import Proofs.Measure.MeasureZmodDistLe73
public import Proofs.Measure.MeasureZmodNnreal37
public import Proofs.Measure.MeasureZmodPrimeEq75
public import Proofs.Measure.MeasureMatrixEventuallyMem2

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field
namespace AuxNs3554
open aux_sym_9833.AuxNs3554 (nnrealDef_152 of_nnreal_lem_190)
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem of_zmod_lem_208 {σ : Type} [Fintype σ] [DecidableEq σ] {w : AuxNs1686 L} {P : Nat.Primes} {n : ℕ} {τ τ' : ℝ}
    {E : σ → aux_sym_1797 → ZMod ((P : ℕ) ^ n)} {V : σ → aux_sym_1797 → 𝓞 L} (h : w.AuxNs1163 P n τ E V) (hτ : τ ≤ τ') :
    w.AuxNs1163 P n τ' E V :=
  ⟨h.1, fun α => (h.2 α).trans hτ⟩

private theorem of_zmod_lem_134 {σ : Type} [Fintype σ] [DecidableEq σ] {w : AuxNs1686 L} {P : Nat.Primes} {n : ℕ}
    {τ : ℝ} {E : σ → aux_sym_1797 → ZMod ((P : ℕ) ^ n)} {V : σ → aux_sym_1797 → 𝓞 L} (h : w.AuxNs1163 P n τ E V)
    (hV : ∀ α, Loc (V α)) (g : auxDef_4947) : w.AuxNs1163 P n τ (fun α => aux_decl_574 g (E α)) (fun α => aux_decl_574 g (V α)) := by
  refine ⟨?_, fun α => ?_⟩
  · exact h.1.aux_decl_574 g
  · have hloc : Loc fun o => E α o ≠ w.aux_sym_3555 P n (V α o) :=
      ((h.1.1.comp fun x => x α).aux_sym_352 ((hV α).comp fun v => w.aux_sym_3555 P n v)).comp fun p => p.1 ≠ p.2
    have := aux_eq_lem_7317 g hloc
    calc aux_sym_297 (fun o => aux_decl_574 g (E α) o ≠ w.aux_sym_3555 P n (aux_decl_574 g (V α) o)) =
          aux_sym_297 (aux_decl_574 g fun o => E α o ≠ w.aux_sym_3555 P n (V α o)) := rfl
      _ = aux_sym_297 (fun o => E α o ≠ w.aux_sym_3555 P n (V α o)) := this
      _ ≤ τ := h.2 α

private theorem aux_eq_lem_8484 (w : AuxNs1686 L) (P : Nat.Primes) (t : ℝ≥0) (y : w.W.M.F) :
    w.aux_sym_27 P (t • y) = t • w.aux_sym_27 P y := by
  unfold AuxNs1686.aux_sym_27
  split_ifs with hP
  · exact aux_sym_9833.Field.aux_sym_5890.eq_of_nnreal_lem_449 _ t y
  · exact (aux_sym_10020.eq_zero_of_nnreal_lem t).symm

theorem of_log_lem_22 (w : AuxNs1686 L) {ω : AuxNs26} {S G : ℝ} (hreg : w.AuxNs6363 ω S G) {n : ℕ} {V : Fin 2 → aux_sym_1797 → 𝓞 L}
    {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] (hR : w.zmodDef_130 ω S n V β q) (hn : ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S) :
    w.nnrealDef_144 ω S G n V := by
  obtain ⟨hloc, ⟨U, hU, hV0⟩, ⟨g, hg0, hg1⟩, h_step_50477⟩ := hR
  obtain ⟨h_step_6056, hω, aux_sym_10160⟩ := id hreg
  intro a c B e ha hc haS hca hB he h
  obtain ⟨hS, h_step_50900, h_step_46111, hΛ⟩ := id h_step_6056
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hS0 : (0 : ℝ) < S := by linarith
  have h_step_17680 : S ≤ G := (le_self_pow₀ hS1 (by norm_num : (50 : ℕ) ≠ 0)).trans h_step_50900
  have hG : (100 : ℝ) ≤ G := hS.trans h_step_17680
  have h_step_13127 : w.aux_sym_9065 ≤ S := by
    rcases le_or_gt w.aux_sym_9065 1 with h1 | h1
    · linarith
    · exact (le_self_pow₀ h1.le (by norm_num : (10 : ℕ) ≠ 0)).trans aux_sym_10160
  have aux_sym_4071 : w.aux_sym_9065 ≤ G := h_step_13127.trans h_step_17680
  have hab : ∀ α, AuxNs5949 n (![a, c] α) := by
    intro α
    fin_cases α
    · exact ha
    · exact hc
  have aux_sym_7917 : ∀ α m μ, ((![a, c] α m μ : ℝ≥0) : ℝ) ≤ S := by
    intro α m μ
    fin_cases α
    · exact haS m μ
    · exact (NNReal.coe_le_coe.2 (hca m μ)).trans (haS m μ)
  have hcard : ((Fintype.card (Fin 2) : ℕ) : ℝ) ≤ S := by
    simp only [Fintype.card_fin, Nat.cast_ofNat]
    linarith
  have hst : AuxNs2219 ω S n (fun _ => ![a, c]) := ⟨fun P _ => ⟨hab, aux_sym_7917⟩, hcard, hn⟩
  have h_step_9502 : ∀ P ∈ ω.S, ∃ E : Fin 2 → aux_sym_1797 → ZMod ((P : ℕ) ^ n), w.AuxNs1163 P n (aux_sym_358 S) E V := by
    intro P hP
    obtain ⟨E, hE, -⟩ := h_step_50477 P hP
    exact ⟨E, hE⟩
  choose! E hE using h_step_9502
  have aux_sym_4717 := AuxNs1686.AuxNs3528.move hst hω hloc h g
  obtain ⟨y, f, hy, aux_sym_706, hfe, hfy⟩ := h
  obtain ⟨y₂, f₂, hy₂, h_step_14392, h_step_52657, h_step_42015⟩ := aux_sym_4717
  have h_step_6520 : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
  have hyh := hy.smul (1 / 2 : ℝ≥0)
  have h_step_39471 := hy₂.smul (1 / 2 : ℝ≥0)
  rw [h_step_6520] at hyh h_step_39471
  have aux_sym_6639 : S ^ 3 + 1 ≤ S ^ 4 := by
    have h3 : (1 : ℝ) ≤ S ^ 3 := one_le_pow₀ hS1
    nlinarith [show S ^ 4 = S * S ^ 3 by ring]
  have h_step_46178 : S ^ 3 ≤ G := (pow_le_pow_right₀ hS1 (by norm_num : 3 ≤ 50)).trans h_step_50900
  have h_step_46660 : G ^ 10 ≤ ω.Λ :=
    (pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ G) (by norm_num : 10 ≤ 1000)).trans hΛ
  obtain ⟨z, hz, -, h_step_9658⟩ := dist_log_le_lem_26 w ω hω (S := G) (δ := G⁻¹) hG aux_sym_4071 (by rw [one_div])
    (inv_le_one_of_one_le₀ (by linarith)) (by linarith : 1 / 2 * S ^ 3 ≤ G) (by linarith : 1 / 2 * S ^ 3 ≤ G)
    (by linarith : 1 / 2 * B ≤ G) (by linarith : 1 / 2 * B ≤ G) h_step_46660 hyh h_step_39471
  have hb : AuxNs5949 n (nnrealDef_152 a c) := of_nnreal_lem_190 ha hc
  have h_step_23559 : ∀ m μ, ((nnrealDef_152 a c m μ : ℝ≥0) : ℝ) ≤ S := by
    intro m μ
    have h1 := haS m μ
    have h2 : ((c m μ : ℝ≥0) : ℝ) ≤ S := (NNReal.coe_le_coe.2 (hca m μ)).trans h1
    simp only [nnrealDef_152, NNReal.coe_div, NNReal.coe_add, NNReal.coe_ofNat]
    linarith
  have h_step_6903 : w.AuxNs5212 ω S n (fun _ => ![nnrealDef_152 a c, nnrealDef_152 a c]) V := by
    refine ⟨hloc, hcard, fun P hP => ⟨?_, ?_, hn P hP, E P, hE P hP⟩⟩
    · intro α
      fin_cases α <;> exact hb
    · intro α m μ
      fin_cases α <;> exact h_step_23559 m μ
  have h_step_31128 : 0 ≤ aux_sym_358 S := by unfold aux_sym_358; positivity
  have hτ1 : 3 * aux_sym_358 S ≤ 1 := by
    have : aux_sym_358 S ≤ 1 / 100 := by
      unfold aux_sym_358
      have hi : S⁻¹ ≤ 1 / 100 := by rw [inv_le_comm₀ hS0 (by norm_num)]; linarith
      calc S⁻¹ ^ 20 ≤ S⁻¹ ^ 1 := pow_le_pow_of_le_one (by positivity) (by linarith) (by norm_num)
        _ ≤ 1 / 100 := by simpa using hi
    linarith
  have hx0 : (0 : ℝ) ≤ S⁻¹ := by positivity
  have hx1 : S⁻¹ ≤ 1 / 100 := by rw [inv_le_comm₀ hS0 (by norm_num)]; linarith
  have aux_sym_8491 : G⁻¹ ≤ S⁻¹ ^ 9 := by
    rw [inv_pow]
    exact inv_anti₀ (by positivity) ((pow_le_pow_right₀ hS1 (by norm_num : 9 ≤ 50)).trans h_step_50900)
  have h_step_41736 : S⁻¹ ^ 9 + 1 / 2 * S⁻¹ ^ 4 ≤ S⁻¹ ^ 2 := by
    have h_step_42300 : S⁻¹ ^ 9 ≤ S⁻¹ ^ 4 := pow_le_pow_of_le_one hx0 (by linarith) (by norm_num)
    have h42 : S⁻¹ ^ 4 ≤ S⁻¹ ^ 2 * (1 / 100) ^ 2 := by
      rw [show S⁻¹ ^ 4 = S⁻¹ ^ 2 * S⁻¹ ^ 2 by ring]
      gcongr
    nlinarith [pow_nonneg hx0 2]
  have key : ∀ P ∈ ω.S,
      dist (w.aux_sym_27 P z) (w.aux_sym_27 P ((1 / 2 : ℝ≥0) • y) ⊞₂ w.aux_sym_27 P ((1 / 2 : ℝ≥0) • y₂)) ≤ G⁻¹ →
      dist (w.aux_sym_27 P z) (w.aux_sym_345.aux_decl_413 P n ![nnrealDef_152 a c, nnrealDef_152 a c] (E P)) ≤
        (f P + f₂ P) / 2 + S⁻¹ ^ 2 := by
    intro P hP h_step_7754
    have h_step_7542 : 7 ≤ (P : ℕ) := ω.aux_sym_9979 P hP
    have h_step_11403 := hE P hP
    set E₀ := E P 0 with h_step_35869
    set E₁ := E P 1 with h_step_20940
    have h_step_55701 : E P = ![E₀, E₁] := aux_sym_9833.AuxNs3554.aux_eq_lem_417 _
    have h_step_50981 : AuxNs2909 fun o α => ![E₀, E₁] α o := by rw [← h_step_55701]; exact h_step_11403.1
    set β : (ZMod ((P : ℕ) ^ n))ˣ := 1 with h_step_28129
    have hβ : (β : ZMod ((P : ℕ) ^ n)) = 1 := Units.val_one
    set h_step_21666 : aux_sym_1797 → ZMod ((P : ℕ) ^ n) := fun o => (β : ZMod ((P : ℕ) ^ n)) * E₁ o + 1 * E₀ o with h_step_4528
    have d1 : dist (w.aux_sym_27 P y) (w.aux_sym_345.aux_decl_413 P n ![a, c] ![E₀, h_step_21666]) ≤ f P := by
      rw [aux_sym_9833.AuxNs3554.zmod_eq_of_nnreal_lem_5 w.aux_sym_345 h_step_7542 ha hc (fun m μ => hca m μ) h_step_50981 β 1, ← h_step_55701]
      exact hfy P hP (E P) h_step_11403
    set G' : Fin 2 → aux_sym_1797 → ZMod ((P : ℕ) ^ n) := fun α => aux_decl_574 g (E P α) with hG'
    have h_step_8612 : w.AuxNs1163 P n (aux_sym_358 S) G' (fun α => aux_decl_574 g (V α)) := of_zmod_lem_134 h_step_11403 hloc g
    have h_step_55257 := h_step_42015 P hP G' h_step_8612
    set F' : Fin 2 → aux_sym_1797 → ZMod ((P : ℕ) ^ n) := ![h_step_21666, fun o => -E₁ o] with hF'
    have h_step_33284 : AuxNs2909 fun o α => F' α o := by
      have h1 := h_step_50981.comp (aux_lem_18682 (aux_sym_9833.AuxNs3554.zmodDef_158 β))
      convert h1 using 1
      funext o α
      fin_cases α <;> rfl
    have hvm : ∀ o, aux_decl_574 g (V 0) o = V 0 o + V 1 o := fun o => congrFun hg0 o
    have h_step_16328 : ∀ o, aux_decl_574 g (V 1) o = -V 1 o := fun o => congrFun hg1 o
    have hpr : ∀ α, aux_sym_297 (fun o => G' α o ≠ F' α o) ≤ 3 * aux_sym_358 S := by
      have aux_sym_10642 := h_step_8612.2 0
      have hv1 := h_step_8612.2 1
      have he0 := h_step_11403.2 0
      have he1 := h_step_11403.2 1
      intro α
      fin_cases α
      · have hsub := (AuxNs4126.aux_le_lem_2945 (A := fun o => G' 0 o ≠ F' 0 o)
          (B := fun o => G' 0 o ≠ w.aux_sym_3555 P n (aux_decl_574 g (V 0) o))
          (C := fun o => E P 0 o ≠ w.aux_sym_3555 P n (V 0 o) ∨ E P 1 o ≠ w.aux_sym_3555 P n (V 1 o)) fun o ho => by
            by_contra hno
            simp only [not_or, not_not] at hno
            obtain ⟨h1, h2, h3⟩ := hno
            apply ho
            rw [h1, hvm o, map_add]
            simp only [hF', h_step_4528, Matrix.cons_val_zero, hβ]
            linear_combination -h2 - h3).trans (add_le_add le_rfl (AuxNs4126.aux_le_lem_2945 fun o ho => ho))
        simp only [Fin.zero_eta, Fin.isValue] at hsub ⊢
        linarith
      · have hsub := (AuxNs4126.aux_le_lem_2945 (A := fun o => G' 1 o ≠ F' 1 o)
          (B := fun o => G' 1 o ≠ w.aux_sym_3555 P n (aux_decl_574 g (V 1) o))
          (C := fun o => E P 1 o ≠ w.aux_sym_3555 P n (V 1 o)) fun o ho => by
            by_contra hno
            simp only [not_or, not_not] at hno
            obtain ⟨h1, h3⟩ := hno
            apply ho
            rw [h1, h_step_16328 o, map_neg]
            simp only [hF', Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_zero]
            linear_combination h3)
        simp only [Fin.mk_one, Fin.isValue] at hsub ⊢
        linarith
    have h_step_30959 : dist (w.aux_sym_345.aux_decl_413 P n ![a, c] G') (w.aux_sym_345.aux_decl_413 P n ![a, c] F') ≤ S⁻¹ ^ 4 := by
      have h_step_660 : 0 ≤ (n : ℝ) * Real.log P :=
        mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast P.2.one_lt.le))
      have hM := w.aux_sym_345.dist_log_le_of_zmod_lem P hab aux_sym_7917 h_step_8612.1 h_step_33284 (τ' := 3 * aux_sym_358 S) (by linarith) hτ1 hpr
      have hk := aux_le_lem_2922 (τ' := 3 * aux_sym_358 S) (h := (n : ℝ) * Real.log P) hS (by linarith)
        (by linarith) h_step_660 (hn P hP)
      have hκ : 0 ≤ aux_sym_406 (3 * aux_sym_358 S) (n * Real.log P) := Real.sqrt_nonneg _
      have hmul : 4 * S * ((Fintype.card (Fin 2) : ℕ) : ℝ) * aux_sym_406 (3 * aux_sym_358 S) (n * Real.log P) ≤
          4 * S * S * aux_sym_406 (3 * aux_sym_358 S) (n * Real.log P) := by
        have h0 : 0 ≤ 4 * S * aux_sym_406 (3 * aux_sym_358 S) (n * Real.log P) := mul_nonneg (by linarith) hκ
        have h_step_6083 : ((Fintype.card (Fin 2) : ℕ) : ℝ) ≤ S := by simp; linarith
        nlinarith
      exact hM.trans (hmul.trans hk)
    have h_step_8306 : w.aux_sym_345.aux_decl_413 P n ![a, c] F' = w.aux_sym_345.aux_decl_413 P n ![c, a] ![E₀, h_step_21666] := by
      have hs := aux_sym_9833.AuxNs3554.zmod_eq_of_nnreal_lem_5 w.aux_sym_345 h_step_7542 ha hc (fun m μ => hca m μ) h_step_33284 β 1
      have h_step_55675 : (fun o => (β : ZMod ((P : ℕ) ^ n)) * (fun o => -E₁ o) o + 1 * h_step_21666 o) = E₀ := by
        funext o
        simp only [h_step_4528]
        ring
      rw [h_step_55675] at hs
      rw [hF', ← hs, aux_sym_9833.AuxNs3554.eq_of_zmod_nnreal_lem_30 w.aux_sym_345 h_step_7542]
    have d2 : dist (w.aux_sym_27 P y₂) (w.aux_sym_345.aux_decl_413 P n ![c, a] ![E₀, h_step_21666]) ≤ f₂ P + S⁻¹ ^ 4 := by
      rw [← h_step_8306]
      exact (dist_triangle _ _ _).trans (add_le_add h_step_55257 h_step_30959)
    have h_step_28441 : AuxNs2909 fun o α => ![E₀, h_step_21666] α o := by
      have h1 := h_step_50981.comp (aux_lem_18682 (aux_sym_9833.AuxNs3554.zmodDef_219 β))
      convert h1 using 1
      funext o α
      fin_cases α <;> rfl
    have h_step_47938 := aux_sym_9833.AuxNs3554.nnreal_of_zmod_lem_6 w.aux_sym_345 h_step_7542 ha hc h_step_28441
    have hT : w.aux_sym_345.aux_decl_413 P n ![nnrealDef_152 a c, nnrealDef_152 a c] (E P) =
        w.aux_sym_345.aux_decl_413 P n ![nnrealDef_152 a c, nnrealDef_152 a c] ![E₀, h_step_21666] := by
      rw [h_step_55701, aux_sym_9833.AuxNs3554.zmod_eq_of_nnreal_lem_5 w.aux_sym_345 h_step_7542 hb hb (fun _ _ => le_rfl) h_step_50981 β 1]
    rw [hT, ← h_step_47938]
    calc dist (w.aux_sym_27 P z) ((1 / 2 : ℝ≥0) • w.aux_sym_345.aux_decl_413 P n ![a, c] ![E₀, h_step_21666] ⊞₂
          (1 / 2 : ℝ≥0) • w.aux_sym_345.aux_decl_413 P n ![c, a] ![E₀, h_step_21666])
        ≤ dist (w.aux_sym_27 P z) (w.aux_sym_27 P ((1 / 2 : ℝ≥0) • y) ⊞₂ w.aux_sym_27 P ((1 / 2 : ℝ≥0) • y₂)) +
          dist (w.aux_sym_27 P ((1 / 2 : ℝ≥0) • y) ⊞₂ w.aux_sym_27 P ((1 / 2 : ℝ≥0) • y₂))
            ((1 / 2 : ℝ≥0) • w.aux_sym_345.aux_decl_413 P n ![a, c] ![E₀, h_step_21666] ⊞₂
              (1 / 2 : ℝ≥0) • w.aux_sym_345.aux_decl_413 P n ![c, a] ![E₀, h_step_21666]) :=
          dist_triangle _ _ _
      _ ≤ G⁻¹ + (dist (w.aux_sym_27 P ((1 / 2 : ℝ≥0) • y)) ((1 / 2 : ℝ≥0) • w.aux_sym_345.aux_decl_413 P n ![a, c] ![E₀, h_step_21666]) +
          dist (w.aux_sym_27 P ((1 / 2 : ℝ≥0) • y₂)) ((1 / 2 : ℝ≥0) • w.aux_sym_345.aux_decl_413 P n ![c, a] ![E₀, h_step_21666])) :=
          add_le_add h_step_7754 (dist_lem_19 _ _ _ _)
      _ = G⁻¹ + (1 / 2 * dist (w.aux_sym_27 P y) (w.aux_sym_345.aux_decl_413 P n ![a, c] ![E₀, h_step_21666]) +
          1 / 2 * dist (w.aux_sym_27 P y₂) (w.aux_sym_345.aux_decl_413 P n ![c, a] ![E₀, h_step_21666])) := by
          rw [aux_eq_lem_8484, aux_eq_lem_8484]
          erw [aux_sym_10020.dist_eq_of_nnreal_lem, aux_sym_10020.dist_eq_of_nnreal_lem]
          rw [h_step_6520]
      _ ≤ G⁻¹ + (1 / 2 * f P + 1 / 2 * (f₂ P + S⁻¹ ^ 4)) := by gcongr
      _ ≤ (f P + f₂ P) / 2 + S⁻¹ ^ 2 := by linarith
  have h_step_10590 : ∀ P, 0 ≤ (f P + f₂ P) / 2 := fun P => by
    have := aux_sym_706 P
    have := h_step_14392 P
    positivity
  have aux_sym_1561 : ∑ P ∈ ω.S, ω.w P * ((f P + f₂ P) / 2) ≤ e := by
    have h1 : ∑ P ∈ ω.S, ω.w P * ((f P + f₂ P) / 2) =
        (∑ P ∈ ω.S, ω.w P * f P + ∑ P ∈ ω.S, ω.w P * f₂ P) / 2 := by
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun P _ => by ring
    rw [h1]
    linarith
  have h_step_10338 : 1 / 2 * S ^ 3 + 1 / 2 * S ^ 3 + G⁻¹ ≤ S ^ 7 := by
    have h1 : G⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have h2 : S ^ 4 ≤ S ^ 7 := pow_le_pow_right₀ hS1 (by norm_num)
    linarith
  have h_step_18966 : ω.AuxNs6603 (S⁻¹ ^ 9) fun P =>
      dist (w.aux_sym_27 P z) (w.aux_sym_345.aux_decl_413 P n ((fun _ => ![nnrealDef_152 a c, nnrealDef_152 a c]) P) (E P)) ≤
        (f P + f₂ P) / 2 + S⁻¹ ^ 2 :=
    AuxNs26.AuxNs6603.mono ω h_step_9658 aux_sym_8491 fun P hP h_step_7754 => key P hP h_step_7754.1
  have h_step_7746 : ∀ P ∈ ω.S, w.AuxNs1163 P n (4 * aux_sym_358 S) (E P) V := fun P hP => of_zmod_lem_208 (hE P hP) (by linarith)
  have hfin := w.of_zmod_dist_lem_12 hreg h_step_6903 hz h_step_10338 E h_step_7746 h_step_10590 (by linarith) aux_sym_1561 h_step_18966
  refine hfin.mono ?_ ?_
  · have h_step_46413 : 0 ≤ Real.log G := Real.log_nonneg (by linarith)
    have h_step_37854 : 0 ≤ 1 / 2 * S ^ 3 + 1 / 2 * S ^ 3 + 1 := by positivity
    have hA : 1 / 2 * S ^ 3 + 1 / 2 * S ^ 3 + 1 ≤ S ^ 4 := by linarith
    have h1 : 10 * w.aux_sym_9065 ≤ S ^ 2 := by nlinarith
    have h2 : 10 * w.aux_sym_9065 * (1 / 2 * S ^ 3 + 1 / 2 * S ^ 3 + 1) * Real.log G ≤ S ^ 2 * S ^ 4 * S := by
      calc 10 * w.aux_sym_9065 * (1 / 2 * S ^ 3 + 1 / 2 * S ^ 3 + 1) * Real.log G =
            (10 * w.aux_sym_9065) * ((1 / 2 * S ^ 3 + 1 / 2 * S ^ 3 + 1) * Real.log G) := by ring
        _ ≤ S ^ 2 * ((1 / 2 * S ^ 3 + 1 / 2 * S ^ 3 + 1) * Real.log G) :=
            mul_le_mul_of_nonneg_right h1 (mul_nonneg h_step_37854 h_step_46413)
        _ ≤ S ^ 2 * (S ^ 4 * S) := by
            gcongr
        _ = S ^ 2 * S ^ 4 * S := by ring
    have h4 : S ^ 2 * S ^ 4 * S ≤ S ^ 30 := by
      rw [show S ^ 2 * S ^ 4 * S = S ^ 7 by ring]
      exact pow_le_pow_right₀ hS1 (by norm_num)
    linarith
  · have h1 : 0 ≤ 1 / S := by positivity
    have h2 : (2 : ℝ) / S = 2 * (1 / S) := by ring
    linarith

end AuxNs3554
end aux_sym_9833.Field.AuxNs305
