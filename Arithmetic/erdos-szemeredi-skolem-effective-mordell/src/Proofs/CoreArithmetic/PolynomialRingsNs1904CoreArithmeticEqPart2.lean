module
public import Proofs.WittSubspace.PolynomialRingsNs1904PolynomialRingsNs958
public import Proofs.CoreArithmetic.EffectiveFormNext

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.PolynomialRingsNs1904
open Arithmetic2.V.EffectiveForm Arithmetic2.ArtinGaloisNs1256

theorem core_arithmetic_eq_lem_13874 {g M s s' : ℕ} (hs : s ≤ s') (h : IsIdealMatrixNormExistsPred g M s) : IsIdealMatrixNormExistsPred g M s' := by
  have hb : ∀ {ι D : Type} {H : Set D} {F : ι → D → ℂ}, PolynomialRingsNs958 s H F → PolynomialRingsNs958 s' H F :=
    fun ⟨P, hP, hB, core_arithmetic_eq_lem_15176⟩ => ⟨P, hP, ⟨hB.1.trans hs, hB.2.trans (Nat.pow_le_pow_right two_pos hs)⟩, core_arithmetic_eq_lem_15176⟩
  exact ⟨fun a f => hb (h.1 a f), fun f f' => hb (h.2.1 f f'), fun E f => hb (h.2.2.1 E f),
    fun f c => hb (h.2.2.2 f c)⟩

theorem sum_mem_lem_1770 (hT : PolynomialRingsNs54) (R : ℕ → ℕ) :
    CoreArithmeticNs3170 fun b => matrixLinearDef_1368 b + ∑ j ∈ Finset.range (b + 1), R j := by
  refine ⟨fun a b hab => Nat.add_le_add (hT.2.1.1 hab) ?_, fun b => (hT.2.1.2 b).trans (Nat.le_add_right _ _)⟩
  exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))

theorem computable_prop_lem_142 (hT : PolynomialRingsNs54) (matrix_eq_zero_lem_168 : IsComputableEqPred2) {R : ℕ → ℕ} (hR : Computable R) :
    Computable (sumDef_410 R) := by
  have hsum : Computable fun b => ∑ j ∈ Finset.range (b + 1), R j := by
    have h := Computable.nat_rec (f := fun b : ℕ => b) (g := fun _ => R 0)
      (h := fun _ (p : ℕ × ℕ) => p.2 + R (p.1 + 1)) Computable.id (Computable.const _)
      (Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.snd)
        (hR.comp (Computable.succ.comp (Computable.fst.comp Computable.snd))))
    refine h.of_eq fun b => ?_
    induction b with
    | zero => simp
    | succ b ih => rw [Finset.sum_range_succ, ← ih]
  have h₀ : Computable fun b => matrixLinearDef_1368 b + ∑ j ∈ Finset.range (b + 1), R j :=
    Primrec.nat_add.to_comp.comp hT.2.2.1 hsum
  rw [sumDef_410, Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_one]
  exact matrix_eq_zero_lem_168 _ (matrix_eq_zero_lem_168 _ (matrix_eq_zero_lem_168 _ h₀))

theorem core_arithmetic_prop_lem_2962 (hT : PolynomialRingsNs54) (matrix_eq_zero_lem_168 : IsComputableEqPred2) (h_step_hyp_18522 : IsWittSubspaceMemPred6)
    (h_eq_hyp_9734 : IsWittSubspaceEqPred522) (hpres : PolynomialRingsNs738) (h_step_hyp_18170 : IsWittSubspaceEqPred390) (hcone : IsWittSubspaceEqPred1446) (h_mem_hyp_1406 : IsWittSubspaceEqPred524)
    (sumDef_588 : IsWittSubspaceEqPred462) (h_step_hyp_7254 : IsWittSubspaceEqPred344) (h_eq_hyp_2670 : IsWittSubspaceExistsPred2) (hbelow : IsWittSubspaceEqPred570) : IsComputableEqPred44 := by
  intro M₁ M₂ R hL hR
  refine ⟨?_, computable_prop_lem_142 hT matrix_eq_zero_lem_168⟩
  have h₀ := sum_mem_lem_1770 hT R
  have hR₀ : ∀ j, R j ≤ (fun b => matrixLinearDef_1368 b + ∑ i ∈ Finset.range (b + 1), R i) j := fun j =>
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_self j))).trans
      (Nat.le_add_left _ _)
  have hT₀ : ∀ j, matrixLinearDef_1368 j ≤ (fun b => matrixLinearDef_1368 b + ∑ i ∈ Finset.range (b + 1), R i) j := fun _ =>
    Nat.le_add_right _ _
  unfold sumDef_410
  generalize (fun b => matrixLinearDef_1368 b + ∑ i ∈ Finset.range (b + 1), R i) = G₀ at h₀ hR₀ hT₀ ⊢
  have hH := h₀.jump
  have IsMatrixLinearExistsPred212 : ∀ G', (∀ b, G₀ b ≤ G' b) → IsWittSubspaceEqPred448 G' := fun G' h => hT.2.2.2.2 G' fun b => (hT₀ b).trans (h b)
  have tt : CoreArithmeticNs3494 (jump G₀)^[99 ^ 0] IsWittSubspaceEqPred448 := fun G' h => IsMatrixLinearExistsPred212 G' fun b => (h₀.core_arithmetic_le_lem_3312 b).trans (by simpa using h b)
  have va : CoreArithmeticNs3494 (jump G₀)^[99 ^ 0] IsWittSubspaceNeZeroPred8 :=
    fun G' h => h_mem_hyp_1406 _ G' ⟨h₀, fun b => by simpa using h b⟩ (IsMatrixLinearExistsPred212 _ fun _ => le_rfl)
  have fa := hH.core_arithmetic_eq_lem_22326 0 fun _ h => sumDef_588 _ _ h (tt.at hH 0) (va.at hH 0)
  have pa := hH.core_arithmetic_eq_lem_22326 0 fun _ h => h_step_hyp_18170 _ _ h (tt.at hH 0)
  have fn := hH.core_arithmetic_eq_lem_22326 1 fun _ h => h_eq_hyp_9734 _ _ h
  have pr := hH.core_arithmetic_eq_lem_22326 1 fun _ h => hpres h_step_hyp_18522 _ _ h (tt.at hH 1)
  have co := hH.core_arithmetic_eq_lem_22326 1 fun _ h => hcone _ _ h (tt.at hH 1) (pa.at hH 1)
  have polynomial_rings_eq_lem_2330 := hH.core_arithmetic_eq_lem_22326 1 fun _ h => h_step_hyp_7254 _ _ h (tt.at hH 1) (fa.at hH 1)
  have hle : ∀ b, G₀ b ≤ (jump G₀)^[99 ^ 2] b := fun b => by
    have h := hH.core_arithmetic_le_lem_2330 (i := 1) (j := 99 ^ 2) (b := b) (b' := b) (by norm_num) le_rfl
    rw [Function.iterate_one] at h
    exact (h₀.core_arithmetic_le_lem_3312 b).trans h
  have re : IsPolynomialRingsLtPred86 M₂ (jump G₀)^[99 ^ 2] := fun g =>
    ⟨(hR g).1, fun M hM hd => core_arithmetic_eq_lem_13874 ((hR₀ _).trans (hle _)) ((hR g).2 M hM hd)⟩
  have li : Lift (jump G₀)^[99 ^ 2] (jump^[3] G₀) := hH.core_arithmetic_le_lem_572 2 fun b =>
    (hH.core_arithmetic_le_lem_926 (i := 3) (by norm_num) b).trans
      (by simpa only [Function.iterate_succ_apply', Function.iterate_zero_apply] using h₀.core_arithmetic_le_lem_2706 2 1 b)
  exact hbelow h_eq_hyp_2670 M₁ M₂ _ _ li hL re (fn.at hH 2) (pr.at hH 2) (co.at hH 2) (polynomial_rings_eq_lem_2330.at hH 2)

end Arithmetic2.AbelianHeights.PolynomialRingsNs1904
