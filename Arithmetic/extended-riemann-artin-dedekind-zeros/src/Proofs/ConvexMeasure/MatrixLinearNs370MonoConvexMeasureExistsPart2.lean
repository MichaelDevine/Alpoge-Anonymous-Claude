module

public import Proofs.ConvexMeasure.MatrixLinearNs370NormLe278Part2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart40
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureNs554Part2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureNs860Part2
import Proofs.ConvexMeasure.ConvexMeasureImagesNsCoreArithmeticEventuallyPart2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable [IsAlgClosed K]
open ConvexMeasureNs34
theorem convex_measure_exists_lem_428 (O : ConvexMeasureNs4 K (MatrixLinearNs2728 p)) (X : ConvexMeasureNs34 O.a) :
    ∃ (O' : ConvexMeasureNs4 K (MatrixLinearNs2728 p)) (d : ConvexMeasureNs552 O.a O'.a) (X' : ConvexMeasureNs34 O'.a) (𝒟 : Set (ConvexMeasureNs34 O'.a)),
      d.CoreArithmeticNs3616 X X' ∧ X' ∈ 𝒟 ∧ (∀ Y ∈ 𝒟, ∀ Z ∈ 𝒟, ConvexMeasureNs92 Y Z) ∧
      (∀ Y ∈ 𝒟, ∀ Z ∈ 𝒟, ∀ s t : ℚ≥0, ∃ W ∈ 𝒟,
        ConvexMeasureNs1172 ((s : ℝ≥0) • Y) ((t : ℝ≥0) • Z) W) ∧
      ∀ Y ∈ 𝒟, ∃ P ∈ 𝒟, ConvexMeasureNs2172 Y P := by
  obtain ⟨τ, hτ⟩ := ConvexMeasureImagesNs.convex_measure_exists_lem_342
  obtain ⟨Ω, d, Y, hX, hY, h_step_hyp_7322⟩ := ConvexMeasureImagesNs.convex_measure_exists_lem_328 O X τ
  have mvpoly_poly_eventually_lem_2 : ∀ t m, ∃ n ≥ m, ConvexMeasureImagesNs.ConvexMeasureNs718 Y n t := fun t m => by
    obtain ⟨n, hnm, rfl⟩ := hτ t m
    exact ⟨n, hnm, h_step_hyp_7322 n⟩
  refine ⟨Ω, d, Y 0, Set.range Y, hX, Set.mem_range_self 0, ?_, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩; exact hY i j
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ s t
    obtain ⟨n, hn, h⟩ := mvpoly_poly_eventually_lem_2 (.comb i j s t) (i + j)
    exact ⟨Y (n + 1), Set.mem_range_self _, h (by omega) (by omega)⟩
  · rintro _ ⟨i, rfl⟩
    obtain ⟨n, hn, h⟩ := mvpoly_poly_eventually_lem_2 (.adj i) i
    exact ⟨Y (n + 1), Set.mem_range_self _, h hn⟩
private theorem convex_measure_eq_lem_5662 : Dense (Set.range (NNRat.cast : ℚ≥0 → ℝ≥0)) := by
  refine dense_of_exists_between fun a b hab => ?_
  obtain ⟨q, haq, hqb⟩ := exists_rat_btwn (NNReal.coe_lt_coe.2 hab)
  have hq : (0 : ℚ) ≤ q := by exact_mod_cast a.2.trans haq.le
  refine ⟨_, ⟨⟨q, hq⟩, rfl⟩, ?_, ?_⟩ <;> rw [← NNReal.coe_lt_coe] <;>
    simpa using by assumption
section Mono
variable {M : ConvexMeasureNs826.{0} K} {a : ConvexMeasureNs1594 (MatrixLinearNs2728 p) M} (hM : M.mass_2 = 1) {X Y P P' : ConvexMeasureNs34 a}
include hM
private theorem convex_measure_eq_lem_7222 (h : ConvexMeasureNs2172 X P) (e : Eqv X Y) : ConvexMeasureNs2172 Y P :=
  ⟨h.compat.congr e ⟨rfl, rfl⟩, h.injDef_56, by rw [← e.S hM, h.eq, abelian_heights_eq_lem_3072, abelian_heights_eq_lem_3072, e.convex_measure_eq_lem_6218]⟩
private theorem convex_measure_prop_lem_814 {l l' c c' : ℝ≥0} (h : ConvexMeasureNs2172 (l • X) P) (h' : ConvexMeasureNs2172 (l' • X) P')
    (hc : ConvexMeasureNs92 P P') (e : c * (p * l) = c' * l') : Le (c • P) (c' • P') := by
  have up := (h.le hM).2.smul c
  have down := (h'.le hM).1.smul c'
  rw [ConvexMeasureNs34.convex_measure_eq_lem_70, ConvexMeasureNs34.convex_measure_eq_lem_70, mul_assoc c, e, ← ConvexMeasureNs34.convex_measure_eq_lem_70] at up
  exact up.trans down (hc.smul c c')
private theorem convex_measure_prop_lem_1472 {l l' : ℝ≥0} (h : ConvexMeasureNs2172 (l • X) P) (h' : ConvexMeasureNs2172 (l' • X) P')
    (hc : ConvexMeasureNs92 P P')
    (sat : ∀ s t : ℚ≥0, ∃ Y Q : ConvexMeasureNs34 a, ConvexMeasureNs1172 ((s : ℝ≥0) • P) ((t : ℝ≥0) • P') Y ∧
      ConvexMeasureNs2172 Y Q ∧ ConvexMeasureNs92 P Q ∧ ConvexMeasureNs92 P' Q)
    (h0 : 0 < l) (h₁ : l < l') (h₂ : l' < p * l) : Le P P' ∧ Le P' ((p : ℝ≥0) • P) := by
  have hp : (p : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hl' : l' ≠ 0 := (h0.trans h₁).ne'
  have matrix_linear_eq_lem_8968 : p * l ≠ 0 := mul_ne_zero hp h0.ne'
  have lift : ∀ {Q : ConvexMeasureNs34 a}, ConvexMeasureNs92 P Q → ConvexMeasureNs92 ((p : ℝ≥0) • P) Q := fun hQ => by
    simpa only [ConvexMeasureNs34.convex_measure_eq_lem_98] using hQ.smul p 1
  refine ⟨convex_measure_prop_lem_988 hM h'.injDef_56 h.injDef_56 hc sat (θ := l' / (p * l)) ?_ ?_, ?_⟩
  · rwa [← mul_div_assoc, mul_div_mul_left _ _ hp, one_lt_div h0]
  · simpa only [ConvexMeasureNs34.convex_measure_eq_lem_98] using convex_measure_prop_lem_814 hM h h' hc (c := l' / (p * l)) (c' := 1)
      (by rw [one_mul, div_mul_cancel₀ _ matrix_linear_eq_lem_8968])
  refine convex_measure_prop_lem_988 hM ((convex_measure_iff_lem_272 hM).2 h.injDef_56) h'.injDef_56 (lift hc).symm (θ := l / l') ?_ ?_ ?_
  · intro s t
    obtain ⟨Y, Q, hY, hQ, hPQ, hP'Q⟩ := sat (t * p) s
    refine ⟨Y, Q, ?_, hQ, hP'Q, lift hPQ⟩
    rw [ConvexMeasureNs34.convex_measure_eq_lem_70]
    simpa using hY.symm
  · rwa [← mul_div_assoc, one_lt_div (h0.trans h₁)]
  · exact convex_measure_prop_lem_814 hM h' h hc.symm (by field_simp)
end Mono
theorem convex_measure_nonempty_lem_22 {M : ConvexMeasureNs826.{0} K} {a : ConvexMeasureNs1594 (MatrixLinearNs2728 p) M} (hM : M.mass_2 = 1) {X : ConvexMeasureNs34 a}
    {𝒟 : Set (ConvexMeasureNs34 a)}
    (hX : X ∈ 𝒟) (hc : ∀ Y ∈ 𝒟, ∀ Z ∈ 𝒟, ConvexMeasureNs92 Y Z)
    (hs : ∀ Y ∈ 𝒟, ∀ Z ∈ 𝒟, ∀ s t : ℚ≥0, ∃ W ∈ 𝒟,
      ConvexMeasureNs1172 ((s : ℝ≥0) • Y) ((t : ℝ≥0) • Z) W)
    (hP : ∀ Y ∈ 𝒟, ∃ P ∈ 𝒟, ConvexMeasureNs2172 Y P) : Nonempty (ConvexMeasureNs554 X) := by
  have pick : ∀ l : ℝ≥0, ∃ P ∈ 𝒟, ∀ q : ℚ≥0, (q : ℝ≥0) = l → ConvexMeasureNs2172 (l • X) P := by
    intro l
    by_cases hl : ∃ q : ℚ≥0, (q : ℝ≥0) = l
    · obtain ⟨q, rfl⟩ := hl
      obtain ⟨W, hW, hsum⟩ := hs X hX X hX q 0
      obtain ⟨P, h_step_hyp_56208, h_step_hyp_20602⟩ := hP W hW
      have e := convex_measure_eq_lem_674 X q 0; rw [add_zero] at e
      refine ⟨P, h_step_hyp_56208, fun _ _ => convex_measure_eq_lem_7222 hM h_step_hyp_20602 ?_⟩
      simp only [NNRat.cast_zero] at hsum
      exact ⟨hsum.2.1.trans e.2.1.symm, hsum.2.2.trans e.2.2.symm⟩
    · exact ⟨X, hX, fun q hq => (hl ⟨q, hq⟩).elim⟩
  choose P h_step_hyp_56208 h_eq_hyp_7576 using pick
  have prop_fld_1876 : ∀ l ∈ Set.range (NNRat.cast : ℚ≥0 → ℝ≥0), ConvexMeasureNs2172 (l • X) (P l) := by
    rintro _ ⟨q, rfl⟩; exact h_eq_hyp_7576 _ q rfl
  refine ⟨⟨_, convex_measure_eq_lem_5662, P, prop_fld_1876, fun l _ => hc X hX _ (h_step_hyp_56208 l),
    fun l _ l' _ => hc _ (h_step_hyp_56208 l) _ (h_step_hyp_56208 l'),
    fun l hl l' hl' => convex_measure_prop_lem_1472 hM (prop_fld_1876 l hl) (prop_fld_1876 l' hl') (hc _ (h_step_hyp_56208 l) _ (h_step_hyp_56208 l'))
      fun s t => ?_⟩⟩
  obtain ⟨W, hW, hsum⟩ := hs _ (h_step_hyp_56208 l) _ (h_step_hyp_56208 l') s t
  obtain ⟨Q, hQ, h_le_hyp_7042⟩ := hP W hW
  exact ⟨W, Q, hsum, h_le_hyp_7042, hc _ (h_step_hyp_56208 l) _ hQ, hc _ (h_step_hyp_56208 l') _ hQ⟩
theorem convex_measure_exists_lem_28 (O : ConvexMeasureNs4 K (MatrixLinearNs2728 p)) (X : ConvexMeasureNs34 O.a) :
    ∃ (O' : ConvexMeasureNs4 K (MatrixLinearNs2728 p)) (d : ConvexMeasureNs552 O.a O'.a) (X' : ConvexMeasureNs34 O'.a),
      d.CoreArithmeticNs3616 X X' ∧ Nonempty (ConvexMeasureNs1978 X') := by
  obtain ⟨O', d, X', 𝒟, hd, hX, hc, hs, hP⟩ := convex_measure_exists_lem_428 O X
  exact ⟨O', d, X', hd, (convex_measure_nonempty_lem_22 O'.one hX hc hs hP).elim fun P => P.convex_measure_nonempty_lem_14 O'.one⟩
end PlacedTensorLiouville.MatrixLinearNs370
