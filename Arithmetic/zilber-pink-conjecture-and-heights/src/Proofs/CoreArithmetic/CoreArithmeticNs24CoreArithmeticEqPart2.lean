module

public import Proofs.CoreArithmetic.PlaquetteModelsCoreArithmeticNs3738Part2
public import Proofs.CoreArithmetic.CoreArithmeticNs24CoreArithmeticEqPart3

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs24
open Finset CombinatoricsGraphNs1028 Classical
open TensorSpectrum (BitHypercube)
open W (F)
open Comp (LinearRecurrenceNs152)
open Fintype (card)
noncomputable section

lemma core_arithmetic_eq_of_sum_lem_18 {MatrixLinearNs2282 Λ A MatrixLinearNs1586 : Type} [Fintype MatrixLinearNs2282] [Fintype A] [Fintype MatrixLinearNs1586] {sd : Λ → Bool} (G : (Λ → F) → A → ConvexMeasureNs1494)
    (nm : (Λ → F) → A → MatrixLinearNs1586 → F) (b : (MatrixLinearNs1586 → F) → ℝ)
    (hb : ∀ ν, CutOutInWeight sd (b ν) fun z => ∑ a, propIndicator (nm z a = ν) * G z a) (P : (MatrixLinearNs2282 → Λ → F) → (MatrixLinearNs2282 → A) → Prop)
    (hP : ∀ z a z' a', (∀ t, nm (z t) (a t) = nm (z' t) (a' t)) → P z a → P z' a') {B : ℝ}
    (hB : ∀ z a, P z a → (∀ t, G (z t) (a t) ≠ 0) → ∑ t, b (nm (z t) (a t)) ≤ B) :
    CutOutInWeight (fun p : MatrixLinearNs2282 × Λ => sd p.2) (B + (card MatrixLinearNs2282 * card MatrixLinearNs1586 : ℕ)) fun z =>
      ∑ a : MatrixLinearNs2282 → A, propIndicator (P (fun t l => z (t, l)) a) * ∏ t, G (fun l => z (t, l)) (a t) := by
  let IsCoreArithmeticEqZeroPred40 : (MatrixLinearNs2282 → MatrixLinearNs1586 → F) → Prop := fun ν =>
    ∃ z a, (∀ t, nm (z t) (a t) = ν t) ∧ P z a ∧ ∀ t, G (z t) (a t) ≠ 0
  have one : ∀ ν, CutOutInWeight (fun p : MatrixLinearNs2282 × Λ => sd p.2) B fun z => propIndicator (IsCoreArithmeticEqZeroPred40 ν) *
      ∏ t, ∑ a, propIndicator (nm (fun l => z (t, l)) a = ν t) * G (fun l => z (t, l)) a := fun ν => by
    by_cases hν : IsCoreArithmeticEqZeroPred40 ν
    · obtain ⟨z, a, e, p, g⟩ := id hν
      refine ((CutOutInWeight.sum_prod_mem_of_mvpoly_poly_lem fun t => (hb (ν t)).core_arithmetic_eq_lem_22754 (t, ·) fun _ => rfl).mono ?_).congr fun _ => by
        rw [core_arithmetic_eq_zero_lem_194 hν, one_mul]
      simpa only [e] using hB z a p g
    · exact CutOutInWeight.mvpoly_poly_eq_lem_20.congr fun _ => by rw [core_arithmetic_eq_zero_lem_742 hν, zero_mul]
  refine (CutOutInWeight.sum_eq_lem_2612 (by simp [← pow_mul, mul_comm]) one).congr fun z => ?_
  simp only [← sum_prod_eq_lem_138, mul_sum, prod_mul_distrib, prod_eq_lem_438, ← funext_iff]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  simp only [mul_left_comm (propIndicator (IsCoreArithmeticEqZeroPred40 _)), sum_eq_lem_2570]
  by_cases g : ∀ t, G (fun l => z (t, l)) (a t) ≠ 0
  · exact congrArg (· * _)
      (core_arithmetic_eq_lem_7614 ⟨fun p => ⟨_, _, fun _ => rfl, p, g⟩, fun ⟨z', a', e, p, _⟩ => hP _ _ _ _ e p⟩)
  · obtain ⟨t, ht⟩ := not_forall.1 g
    rw [prod_eq_zero (mem_univ t) (not_not.1 ht), mul_zero, mul_zero]

variable {T : ℕ} {Q Λ S : Type}

def IsCoreArithmeticEqPred10 (q : Q) : Λ ⊕ Bool × S → Q × Λ ⊕ Bool × Q × S := Sum.map (q, ·) fun p => (p.1, q, p.2)
def artin_galois_prop_lem_26 (x : BitHypercube T → Q × Λ ⊕ Bool × Q × S → F) (t : BitHypercube T × Q) : Λ ⊕ Bool × S → F := fun v => x t.1 (IsCoreArithmeticEqPred10 t.2 v)

lemma core_arithmetic_eq_lem_4576 [Fintype Q] [Fintype S] {Δ : ℕ} {B : ℝ} {Φ : ((BitHypercube T × Q) × (Λ ⊕ Bool × S) → F) → ConvexMeasureNs1494} (c : Bool)
    (H : CutOutInWeight (fun p => Sum.elim (fun _ => false) (fun q : Bool × S => q.1 == c) p.2) B Φ)
    (hB : B ≤ (card (Q × S) * 2 ^ T : ℕ) - Δ) :
    CoreArithmeticNs2044 (card (BitHypercube T → Q × S → F) / 2 ^ Δ) (fun (q : (BitHypercube T → Q × Λ → F) × (BitHypercube T → Q × S → F)) b =>
      Φ fun p => artin_galois_prop_lem_26 (core_arithmetic_eq_lem_224 q.1 (cond c q.2 b) (cond c b q.2)) p.1 p.2) := by
  refine ((CoreArithmeticNs2044.comp H (fun q p => artin_galois_prop_lem_26 (core_arithmetic_eq_lem_224 q.1 q.2 q.2) p.1 p.2) fun b p => artin_galois_prop_lem_26 (core_arithmetic_eq_lem_224 0 b b) p.1 p.2).mono
    ?_).congr fun q b => congrArg Φ (funext fun p => ?_)
  · refine (Real.rpow_le_rpow_of_exponent_le one_le_two hB).trans_eq ?_
    rw [Real.rpow_sub two_pos, Real.rpow_natCast, Real.rpow_natCast, card_eq_lem_586, card_eq_lem_586]
    simp [pow_mul]
  · rcases p with ⟨t, l | ⟨_ | _, s⟩⟩ <;> cases c <;> rfl

lemma core_arithmetic_prop_lem_1654 [Fintype Q] [Fintype Λ] [Fintype S] {A MatrixLinearNs1586 : Type} [Fintype A] [Fintype MatrixLinearNs1586] {MatrixLinearNs718 : Frame}
    {h i c m m' : ℕ} (hF : MatrixLinearNs718.Flat i (i + 1) h) (G : (Λ ⊕ Bool × S → F) → A → ConvexMeasureNs1494)
    (nm : (Λ ⊕ Bool × S → F) → A → MatrixLinearNs1586 → F) (b : (MatrixLinearNs1586 → F) → Bool → ℝ)
    (hG : ∀ z a, WittSubspaceNs1200 0 i (G z a) ∧ norm_integral_eq_of_measurable_lem MatrixLinearNs718.D (G z a) ≤ 2 ^ m) (hA : card A ≤ 2 ^ m')
    (hc : c + card (BitHypercube T × Q) * (m' + m) ≤ h)
    (hb : ∀ ν c, CutOutInWeight (Sum.elim (fun _ => false) fun q : Bool × S => q.1 == c) (b ν c)
      fun z => ∑ a, propIndicator (nm z a = ν) * G z a)
    (AbelianHeightsNs314 ArtinGaloisNs636 : (BitHypercube T × Q → Λ ⊕ Bool × S → F) → (BitHypercube T × Q → A) → Prop)
    (hP : ∀ z a z' a', (∀ t, nm (z t) (a t) = nm (z' t) (a' t)) → (AbelianHeightsNs314 z a → AbelianHeightsNs314 z' a') ∧ (ArtinGaloisNs636 z' a' → ArtinGaloisNs636 z a))
    (hB : ∀ z a, AbelianHeightsNs314 z a → ¬ ArtinGaloisNs636 z a → (∀ t, G (z t) (a t) ≠ 0) →
      ∑ t, (b (nm (z t) (a t)) false + b (nm (z t) (a t)) true) ≤
        2 * ((card (Q × S) * 2 ^ T : ℕ) - MatrixLinearNs718.Δ - (card (BitHypercube T × Q) * card MatrixLinearNs1586 : ℕ))) :
    CoreArithmeticNs1732 MatrixLinearNs718 h i 1 c
      (fun z a a' => ∑ y, propIndicator (AbelianHeightsNs314 (artin_galois_prop_lem_26 (core_arithmetic_eq_lem_224 z a a')) y) * ∏ t, G (artin_galois_prop_lem_26 (core_arithmetic_eq_lem_224 z a a') t) (y t))
      fun z a a' => ∑ y, propIndicator (AbelianHeightsNs314 (artin_galois_prop_lem_26 (core_arithmetic_eq_lem_224 z a a')) y ∧ ArtinGaloisNs636 (artin_galois_prop_lem_26 (core_arithmetic_eq_lem_224 z a a')) y) *
        ∏ t, G (artin_galois_prop_lem_26 (core_arithmetic_eq_lem_224 z a a') t) (y t) := by
  let sd : (BitHypercube T × Q → Λ ⊕ Bool × S → F) → (BitHypercube T × Q → A) → Bool := fun z a =>
    decide (∑ t, b (nm (z t) (a t)) true ≤ ∑ t, b (nm (z t) (a t)) false)
  let P := fun c z a => AbelianHeightsNs314 z a ∧ ¬ ArtinGaloisNs636 z a ∧ sd z a = c
  have cut := fun c => core_arithmetic_eq_lem_4576 (Δ := MatrixLinearNs718.Δ) c (core_arithmetic_eq_of_sum_lem_18 G nm (b · c) (hb · c) (P c)
    (B := (card (Q × S) * 2 ^ T : ℕ) - MatrixLinearNs718.Δ - (card (BitHypercube T × Q) * card MatrixLinearNs1586 : ℕ))
    (fun z a z' a' e p => ⟨(hP _ _ _ _ e).1 p.1, mt (hP _ _ _ _ e).2 p.2.1, by simpa only [sd, e] using p.2.2⟩)
    fun z a p g => by
      have := hB z a p.1 p.2.1 g
      have e := p.2.2
      rw [sum_add_distrib] at this
      cases c <;> simp only [sd, decide_eq_true_eq, decide_eq_false_iff_not, not_le] at e <;> linarith)
    (by linarith)
  have tensor_liouville_eq_lem : ∀ (R : (BitHypercube T × Q → A) → Prop) (z : BitHypercube T × Q → _), WittSubspaceNs1200 0 i (∑ y, propIndicator (R y) * ∏ t, G (z t) (y t)) :=
    fun R z => WittSubspaceNs1200.core_arithmetic_prop_lem_8 fun _ _ => (TensorLiouvilleNs178.propIndicator _).tensor_liouville_eq_lem.mul (WittSubspaceNs1200.sum_prod_mem_of_mvpoly_poly_lem fun _ _ => (hG _ _).1)
  have norm_sum_eq_lem_28 : ∀ (R : (BitHypercube T × Q → A) → Prop) (z : BitHypercube T × Q → _),
      norm_integral_eq_of_measurable_lem MatrixLinearNs718.D (∑ y, propIndicator (R y) * ∏ t, G (z t) (y t)) ≤ 2 ^ (card (BitHypercube T × Q) * (m' + m)) := fun R z => by
    refine (sum_prod_le_lem_34 _ _).trans ((sum_le_card_nsmul _ _ ((2 ^ m) ^ card (BitHypercube T × Q)) fun y _ => ?_).trans ?_)
    · refine card_le_of_matrix_lem_6.trans ((mul_le_of_le_one_left (convex_measure_eq_zero_lem_728 _ _) (convex_measure_le_lem_1518 _)).trans ?_)
      refine (abs_prod_le_lem_24 _ _).trans ((prod_le_prod₀ (fun _ _ => convex_measure_eq_zero_lem_728 _ _) fun _ _ => (hG _ _).2).trans_eq ?_)
      rw [prod_const, card_univ]
    · rw [card_univ, card_eq_lem_586, nsmul_eq_mul, mul_comm _ (m' + m), pow_mul, pow_add, mul_pow]
      gcongr
      exact_mod_cast Nat.pow_le_pow_left hA _
  refine CoreArithmeticNs1732.drop (abelianHeightsDef_396 := fun z a a' => ∑ y, propIndicator (P false (artin_galois_prop_lem_26 (core_arithmetic_eq_lem_224 z a a')) y) * ∏ t, G (artin_galois_prop_lem_26 (core_arithmetic_eq_lem_224 z a a') t) (y t))
    (MatrixLinearRingNs4 := fun z a a' => ∑ y, propIndicator (P true (artin_galois_prop_lem_26 (core_arithmetic_eq_lem_224 z a a')) y) * ∏ t, G (artin_galois_prop_lem_26 (core_arithmetic_eq_lem_224 z a a') t) (y t)) hF
    (fun z a a' => ?_) (fun _ _ _ => ⟨tensor_liouville_eq_lem _ _, tensor_liouville_eq_lem _ _, tensor_liouville_eq_lem _ _⟩) (fun _ _ _ => ⟨norm_sum_eq_lem_28 _ _, norm_sum_eq_lem_28 _ _⟩) hc (cut false).swap
    (cut true)
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  rw [← add_mul, ← add_mul]
  generalize artin_galois_prop_lem_26 (core_arithmetic_eq_lem_224 z a a') = x
  by_cases h1 : AbelianHeightsNs314 x y <;> by_cases h2 : ArtinGaloisNs636 x y <;> cases h3 : sd x y <;> simp [P, h1, h2, h3]

end
end PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs24
