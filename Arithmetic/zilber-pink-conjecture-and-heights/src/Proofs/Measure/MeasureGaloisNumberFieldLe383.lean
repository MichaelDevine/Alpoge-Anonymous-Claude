module
public import Proofs.Measure.MeasureGaloisNumberFieldEq130
public import Proofs.Galois.GaloisNumberFieldLog10
public import Proofs.Measure.MeasureSubgroupZmodLe9
public import Proofs.Measure.MeasureSubgroupZmodEq4

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace aux_sym_9833.Field.AuxNs305.MeasureGaloisNs120
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305

theorem sqrt_card_le_lem_12 {ι : Type} [Fintype ι] [Nonempty ι] (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (∑ i, f i) / Fintype.card ι ≤ Real.sqrt ((∑ i, f i ^ 2) / Fintype.card ι) := by
  have hN : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have h0 : 0 ≤ (∑ i, f i) / Fintype.card ι := div_nonneg (Finset.sum_nonneg fun i _ => hf i) hN.le
  apply Real.le_sqrt_of_sq_le
  have hcs : (∑ i, f i) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i, f i ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := f)
    simpa using this
  rw [div_pow, div_le_div_iff₀ (by positivity) hN]
  nlinarith [hcs]

open Classical in
theorem dist_finset_le_of_galois_lem {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : AuxNs1686 L} {ω : AuxNs26} {Y : ℕ}
    {ζ : ℝ} (T : w.AuxNs6106 ω Y ζ) (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] {P : Nat.Primes}
    (h7 : 7 ≤ (P : ℕ)) {n : ℕ} (hIn : w.AuxStruct101 ω) (hP : P ∈ ω.S) (hn : 1 ≤ n) {S t e : ℝ} {k i₀ : ℕ}
    {om : ℕ → ℝ → ℝ≥0} {E : Fin 2 → aux_sym_1797 → ZMod ((P : ℕ) ^ n)} (hE : AuxNs2909 (aux_sym_352 (E 0) (E 1)))
    {G : Subgroup auxDef_4947} [Fintype G] {ε₁ δ' δ η h_step_565 ζ' : ℝ}
    (F : AuxStruct27.SubgroupZmodDistStruct (w.sys P h7) n (E 0) (T.aux_sym_3736 P n (E 1)) t ((k : ℝ) * t) e S k i₀ om (w.finsetDef_213 Y N') G
      (T.algHomZmodFinsetDef β P n (w.auxDef_7095 Y S) k) (w.auxDef_10354 β (H' := w.auxDef_7095 Y S)) (w.aux_sym_10696 β (H' := w.auxDef_7095 Y S))
      (T.algHomDef_253 β P (H' := w.auxDef_7095 Y S)) (T.aux_sym_120 P n) (T.AuxNs34 β N') ε₁ δ' δ S η h_step_565 ζ' (1 / (w.auxDef_7095 Y S : ℝ)))
    (hY : 2 ≤ Y) (hN : 2 ≤ N') (hD : 0 < Fintype.card w.D) (hk : k ≤ w.auxDef_7095 Y S)
    (hθ : 0 < (1 / 2 + e.toNNReal : ℝ≥0)) (hθ₁ : (1 / 2 + e.toNNReal : ℝ≥0) ≤ 1)
    (h_step_6378 : ∀ b : Bool × (w.D → Fin (w.auxDef_7095 Y S)),
      NumberField.house ((T.aux_sym_118 (w.auxDef_10354 β b) : 𝓞 L) : L) ≤ (Y : ℝ) ^ 2)
    (h_step_31698 : ∀ b : Bool × (w.D → Fin (w.auxDef_7095 Y S)), T.aux_sym_118 (w.auxDef_10354 β b) ≠ 0)
    (h_step_44430 : Real.sqrt (10 ^ 6 * S ^ 4 * (δ + ζ' + (k : ℝ)⁻¹ + t⁻¹ + (k : ℝ) ^ 3 / w.auxDef_7095 Y S)) ≤
      S⁻¹ ^ 8 / 2)
    (h_step_1770 : (k : ℝ) * (k + 1) / w.auxDef_7095 Y S * (20 * S ^ 2) ≤ S⁻¹ ^ 8 / 2) (hS : 1 ≤ S) :
    ((Finset.univ.filter fun x : Fin k → (Bool × (w.D → Fin (w.auxDef_7095 Y S))) × G =>
        ¬ (T.numberFieldMatrixAlgHomDef β N' t (1 / 2 + e.toNNReal) hY hN hD hk hθ hθ₁ h_step_6378 h_step_31698 x).aux_sym_8606 P).card : ℝ) /
        Fintype.card (Fin k → (Bool × (w.D → Fin (w.auxDef_7095 Y S))) × G) ≤ S⁻¹ ^ 8 ∧
    (∑ x : Fin k → (Bool × (w.D → Fin (w.auxDef_7095 Y S))) × G,
        if (T.numberFieldMatrixAlgHomDef β N' t (1 / 2 + e.toNNReal) hY hN hD hk hθ hθ₁ h_step_6378 h_step_31698 x).aux_sym_8606 P then
          dist ((T.numberFieldMatrixAlgHomDef β N' t (1 / 2 + e.toNNReal) hY hN hD hk hθ hθ₁ h_step_6378 h_step_31698 x).aux_sym_8408 P
              (w.A.res P) (w.aux_sym_345.aux_decl_413 P n ![om, om] E))
            (w.aux_sym_345.aux_decl_413 P n ![aux_sym_9833.auxDef_4841 (auxDef_8876 t ((k : ℝ) * t)) e om, aux_sym_9833.auxDef_2225 e om] E)
        else 0) / Fintype.card (Fin k → (Bool × (w.D → Fin (w.auxDef_7095 Y S))) × G) ≤ S⁻¹ ^ 8 := by
  classical
  set H' := w.auxDef_7095 Y S with h_step_47210
  set aux_sym_2727 := T.numberFieldMatrixAlgHomDef (G := G) β N' t (1 / 2 + e.toNNReal) hY hN hD hk hθ hθ₁ h_step_6378 h_step_31698 with h_step_14152
  set finrankDef_59 : (Fin k → (Bool × (w.D → Fin H')) × G) → Prop := fun x =>
    auxDef_8977 (AuxStruct27.subgroupZmodPrimeDef (P : ℕ) (T.aux_sym_120 P n ∘ w.auxDef_10354 β) G) (AuxStruct27.zmodPrimeDef_18 (P : ℕ) (T.algHomZmodFinsetDef β P n H' k)) x
    with h_step_30293
  have h_step_31240 : ∀ x, finrankDef_59 x → (aux_sym_2727 x).aux_sym_8606 P := fun x hx =>
    (T.iff_of_number_field_alg_hom_lem β hY hN hD hk hθ hθ₁ h_step_6378 h_step_31698 hIn hP hn F.lifts.off x).2
      (by rw [T.eq_of_alg_hom_zmod_lem_11 β hk hx]; exact hx)
  have h_step_29987 := AuxStruct27.finset_card_le_lem_38 (G := G) (k := k) F.lifts.atom F.lifts.off
  have := F.lifts.fld_2478
  have h_step_43623 : (0 : ℝ) < Fintype.card (Fin k → (Bool × (w.D → Fin H')) × G) := by
    exact_mod_cast Fintype.card_pos
  have hS2 : (1 : ℝ) ≤ 20 * S ^ 2 := by nlinarith
  have aux_sym_2439 : 0 ≤ (k : ℝ) * (k + 1) / H' := by positivity
  have aux_sym_1386 : (k : ℝ) * (k + 1) / H' ≤ S⁻¹ ^ 8 / 2 := by
    calc (k : ℝ) * (k + 1) / H' ≤ (k : ℝ) * (k + 1) / H' * (20 * S ^ 2) := le_mul_of_one_le_right aux_sym_2439 hS2
      _ ≤ S⁻¹ ^ 8 / 2 := h_step_1770
  have h_step_589 : ((Finset.univ.filter fun x => ¬ finrankDef_59 x).card : ℝ) /
      Fintype.card (Fin k → (Bool × (w.D → Fin H')) × G) ≤ (k : ℝ) * (k + 1) / H' := by
    refine h_step_29987.trans (le_of_eq ?_)
    rw [mul_one_div]
  have h_step_27421 : ((Finset.univ.filter fun x => ¬ (aux_sym_2727 x).aux_sym_8606 P).card : ℝ) ≤
      (Finset.univ.filter fun x => ¬ finrankDef_59 x).card := by
    exact_mod_cast Finset.card_le_card fun x hx => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact fun h => hx (h_step_31240 x h)
  refine ⟨?_, ?_⟩
  · calc ((Finset.univ.filter fun x => ¬ (aux_sym_2727 x).aux_sym_8606 P).card : ℝ) /
          Fintype.card (Fin k → (Bool × (w.D → Fin H')) × G)
        ≤ (Finset.univ.filter fun x => ¬ finrankDef_59 x).card / Fintype.card (Fin k → (Bool × (w.D → Fin H')) × G) :=
          div_le_div_of_nonneg_right h_step_27421 h_step_43623.le
      _ ≤ (k : ℝ) * (k + 1) / H' := h_step_589
      _ ≤ S⁻¹ ^ 8 := by have : (0 : ℝ) ≤ S⁻¹ ^ 8 := by positivity
                        linarith
  · have hi₀ : i₀ ≤ n := by
      have h1 := F.hyps.fld_2754
      have h2 : (0 : ℝ) < 1 / (2 * e) := by have := F.hyps.aux_sym_1729; positivity
      exact_mod_cast (show (i₀ : ℝ) ≤ n by linarith)
    have hom : AuxNs5949 n om := aux_sym_9833.Cone.MeasureZmodNs46.of_nnreal_lem_328 F.hyps.aux_sym_3831 hi₀
    have hst := aux_sym_9833.AuxNs6633.aux_lem_1513 F.hyps
    set h_step_15497 := zmodPrimeNnrealDef_6 (w.sys P h7) n (aux_sym_9833.AuxNs1532.nnrealDef_49 t ((k : ℝ) * t) e om) (E 0) ⊞₂
      zmodPrimeNnrealDef_6 (w.sys P h7) n (aux_sym_9833.AuxNs1532.nnrealDef_77 e om) (T.aux_sym_3736 P n (E 1)) with h_step_4473
    have h_step_16357 : w.aux_sym_345.aux_decl_413 P n ![aux_sym_9833.auxDef_4841 (auxDef_8876 t ((k : ℝ) * t)) e om, aux_sym_9833.auxDef_2225 e om] E =
        (w.core P).aux_decl_62 h_step_15497 := by
      rw [T.of_zmod_nnreal_lem_76 h7 hIn hP hn hst.1 hst.2 hE, h_step_4473, (w.core P).aux_eq_lem_1073]
      rfl
    set d : (Fin k → (Bool × (w.D → Fin H')) × G) → ℝ := fun y => dist (((k : ℝ) * t).toNNReal⁻¹ •
        (finsetDef_241 (P : ℕ) (AuxStruct27.subgroupZmodPrimeDef (P : ℕ) (T.aux_sym_120 P n ∘ w.auxDef_10354 β) G)
          (AuxStruct27.subgroupZmodNnrealDef_2 (w.sys P h7) n om (E 0) (T.aux_sym_3736 P n (E 1)) t e (w.finsetDef_213 Y N') G (T.AuxNs34 β N' ∘ w.auxDef_10354 β))
            y).aux_sym_347 ((0 : aux_sym_7932 (P : ℕ)) : OnePoint (aux_sym_7932 (P : ℕ)))) h_step_15497 with hd
    have aux_sym_5024 : ∀ x, (aux_sym_2727 x).aux_sym_8606 P → dist ((aux_sym_2727 x).aux_sym_8408 P (w.A.res P) (w.aux_sym_345.aux_decl_413 P n ![om, om] E))
        (w.aux_sym_345.aux_decl_413 P n ![aux_sym_9833.auxDef_4841 (auxDef_8876 t ((k : ℝ) * t)) e om, aux_sym_9833.auxDef_2225 e om] E) =
          d (T.algHomDef_110 β hk x) := by
      intro x hx
      rw [h_step_14152, T.of_number_field_alg_hom_lem_4 β h7 hIn hP hn hom hE hY hN hD hk hθ hθ₁ h_step_6378 h_step_31698 x hx, h_step_16357,
        (w.core P).aux_lem_6748.dist_eq]
    have h_step_19546 : ∀ y, d y ≤ 20 * S ^ 2 := fun y => AuxStruct27.dist_le_lem_23 F y
    have aux_sym_6653 : ∀ y, 0 ≤ d y := fun y => dist_nonneg
    have h_step_14798 : (0 : ℝ) ≤ 20 * S ^ 2 := by positivity
    have h_step_12338 : ∀ x, (if (aux_sym_2727 x).aux_sym_8606 P then dist ((aux_sym_2727 x).aux_sym_8408 P (w.A.res P) (w.aux_sym_345.aux_decl_413 P n ![om, om] E))
        (w.aux_sym_345.aux_decl_413 P n ![aux_sym_9833.auxDef_4841 (auxDef_8876 t ((k : ℝ) * t)) e om, aux_sym_9833.auxDef_2225 e om] E) else 0) ≤
        (if finrankDef_59 x then d x else 0) + (if finrankDef_59 x then 0 else 20 * S ^ 2) := by
      intro x
      by_cases hg : (aux_sym_2727 x).aux_sym_8606 P <;> by_cases hx : finrankDef_59 x
      · rw [if_pos hg, if_pos hx, if_pos hx, aux_sym_5024 x hg, T.eq_of_alg_hom_zmod_lem_11 β hk hx, add_zero]
      · rw [if_pos hg, if_neg hx, if_neg hx, aux_sym_5024 x hg, zero_add]; exact h_step_19546 _
      · rw [if_neg hg, if_pos hx, if_pos hx, add_zero]; exact aux_sym_6653 x
      · rw [if_neg hg, if_neg hx, if_neg hx, zero_add]; exact h_step_14798
    have hsum := Finset.sum_le_sum fun x
      (_ : x ∈ (Finset.univ : Finset (Fin k → (Bool × (w.D → Fin H')) × G))) => h_step_12338 x
    rw [Finset.sum_add_distrib] at hsum
    have h2 : (∑ x : Fin k → (Bool × (w.D → Fin H')) × G, if finrankDef_59 x then (0 : ℝ) else 20 * S ^ 2) =
        20 * S ^ 2 * (Finset.univ.filter fun x => ¬ finrankDef_59 x).card := by
      rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul]; ring
    rw [h2] at hsum
    have h_step_20283 := AuxStruct27.dist_le_lem_258 F
    rw [Finset.expect_eq_sum_div_card, Finset.card_univ] at h_step_20283
    have hj := sqrt_card_le_lem_12 (fun x => if finrankDef_59 x then d x else 0)
      (fun x => by by_cases hx : finrankDef_59 x <;> simp only [hx, if_true, if_false] <;> [exact aux_sym_6653 x; exact le_rfl])
    have hsq : ∀ x, (if finrankDef_59 x then d x else 0) ^ 2 = if finrankDef_59 x then d x ^ 2 else 0 := fun x => by
      by_cases hx : finrankDef_59 x <;> simp [hx]
    simp only [hsq] at hj
    have e1 : (10 : ℝ) ^ 6 * S ^ 4 * (δ + ζ' + 1 / (k : ℝ) + 1 / t + (k : ℝ) ^ 3 * (1 / (H' : ℝ))) =
        10 ^ 6 * S ^ 4 * (δ + ζ' + (k : ℝ)⁻¹ + t⁻¹ + (k : ℝ) ^ 3 / H') := by ring
    have hA : (∑ x, if finrankDef_59 x then d x else 0) / Fintype.card (Fin k → (Bool × (w.D → Fin H')) × G) ≤
        S⁻¹ ^ 8 / 2 := by
      refine hj.trans ((Real.sqrt_le_sqrt ?_).trans h_step_44430)
      rw [← e1]
      exact h_step_20283
    have hB : (20 * S ^ 2) * (((Finset.univ.filter fun x => ¬ finrankDef_59 x).card : ℝ) /
        Fintype.card (Fin k → (Bool × (w.D → Fin H')) × G)) ≤ S⁻¹ ^ 8 / 2 := by
      calc (20 * S ^ 2) * (((Finset.univ.filter fun x => ¬ finrankDef_59 x).card : ℝ) /
            Fintype.card (Fin k → (Bool × (w.D → Fin H')) × G)) ≤ (20 * S ^ 2) * ((k : ℝ) * (k + 1) / H') :=
            mul_le_mul_of_nonneg_left h_step_589 h_step_14798
        _ = (k : ℝ) * (k + 1) / H' * (20 * S ^ 2) := by ring
        _ ≤ S⁻¹ ^ 8 / 2 := h_step_1770
    calc _ ≤ ((∑ x, if finrankDef_59 x then d x else 0) + 20 * S ^ 2 * (Finset.univ.filter fun x => ¬ finrankDef_59 x).card) /
          Fintype.card (Fin k → (Bool × (w.D → Fin H')) × G) := div_le_div_of_nonneg_right hsum h_step_43623.le
      _ = (∑ x, if finrankDef_59 x then d x else 0) / Fintype.card (Fin k → (Bool × (w.D → Fin H')) × G) +
          (20 * S ^ 2) * (((Finset.univ.filter fun x => ¬ finrankDef_59 x).card : ℝ) /
            Fintype.card (Fin k → (Bool × (w.D → Fin H')) × G)) := by ring
      _ ≤ S⁻¹ ^ 8 / 2 + S⁻¹ ^ 8 / 2 := add_le_add hA hB
      _ = S⁻¹ ^ 8 := by ring

end aux_sym_9833.Field.AuxNs305.MeasureGaloisNs120
