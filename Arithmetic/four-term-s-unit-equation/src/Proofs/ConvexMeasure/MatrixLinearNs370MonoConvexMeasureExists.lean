module

public import Proofs.ConvexMeasure.MatrixLinearNs370NormLe278
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart14
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureNs554
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureNs860
import Proofs.ConvexMeasure.ConvexMeasureImagesNsCoreArithmeticEventually

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable [IsAlgClosed K]
open ConvexMeasureNs34
theorem convex_measure_exists_lem_428 (O : ConvexMeasureNs4 K (MatrixLinearNs2728 p)) (X : ConvexMeasureNs34 O.a) :
    ∃ (O' : ConvexMeasureNs4 K (MatrixLinearNs2728 p)) (d : ConvexMeasureNs552 O.a O'.a) (X' : ConvexMeasureNs34 O'.a) (𝒟 : Set (ConvexMeasureNs34 O'.a)), d.CoreArithmeticNs3616 X X' ∧
      X' ∈ 𝒟 ∧ (∀ Y ∈ 𝒟, ∀ Z ∈ 𝒟, ConvexMeasureNs92 Y Z) ∧
      (∀ Y ∈ 𝒟, ∀ Z ∈ 𝒟, ∀ s t : ℚ≥0, ∃ W ∈ 𝒟, ConvexMeasureNs1172 ((s : ℝ≥0) • Y) ((t : ℝ≥0) • Z) W) ∧
      ∀ Y ∈ 𝒟, ∃ P ∈ 𝒟, ConvexMeasureNs2172 Y P := by
  obtain ⟨τ, hτ⟩ := ConvexMeasureImagesNs.convex_measure_exists_lem_342
  obtain ⟨Ω, d, Y, matrix_linear_le_lem_378, compat, done⟩ := ConvexMeasureImagesNs.convex_measure_exists_lem_328 O X τ
  refine ⟨Ω, d, Y 0, Set.range Y, matrix_linear_le_lem_378, ⟨0, rfl⟩, ?_, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    exact compat i j
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ s t
    obtain ⟨n, hn, e⟩ := hτ (.comb i j s t) (max i j)
    exact ⟨_, ⟨n + 1, rfl⟩, (e ▸ done n : ConvexMeasureImagesNs.ConvexMeasureNs718 Y n (.comb i j s t)) (le_of_max_le_left hn)
      (le_of_max_le_right hn)⟩
  · rintro _ ⟨i, rfl⟩
    obtain ⟨n, hn, e⟩ := hτ (.adj i) i
    exact ⟨_, ⟨n + 1, rfl⟩, (e ▸ done n : ConvexMeasureImagesNs.ConvexMeasureNs718 Y n (.adj i)) hn⟩
private theorem convex_measure_eq_lem_5662 : Dense (Set.range (NNRat.cast : ℚ≥0 → ℝ≥0)) := by
  refine dense_of_exists_between fun x y h => ?_
  obtain ⟨q, h₁, h₂⟩ := exists_rat_btwn (NNReal.coe_lt_coe.2 h)
  lift q to ℚ≥0 using by exact_mod_cast x.2.trans h₁.le
  exact ⟨q, ⟨q, rfl⟩, by exact_mod_cast h₁, by exact_mod_cast h₂⟩
section Mono
variable {M : ConvexMeasureNs826.{0} K} {a : ConvexMeasureNs1594 (MatrixLinearNs2728 p) M} (hM : M.mass_2 = 1) {X Y P P' : ConvexMeasureNs34 a}
include hM
private theorem convex_measure_eq_lem_7222 (h : ConvexMeasureNs2172 X P) (e : Eqv X Y) : ConvexMeasureNs2172 Y P :=
  ⟨h.compat.congr e ⟨rfl, rfl⟩, h.injDef_56, by rw [← e.S hM, h.eq, abelian_heights_eq_lem_3072, abelian_heights_eq_lem_3072, e.convex_measure_eq_lem_6218]⟩
private theorem convex_measure_prop_lem_814 {l l' c c' : ℝ≥0} (h : ConvexMeasureNs2172 (l • X) P) (h' : ConvexMeasureNs2172 (l' • X) P') (hc : ConvexMeasureNs92 P P')
    (e : c * (p * l) = c' * l') : Le (c • P) (c' • P') := by
  have h₁ := (h.le hM).2.smul c
  have h₂ := (h'.le hM).1.smul c'
  rw [ConvexMeasureNs34.convex_measure_eq_lem_70, ConvexMeasureNs34.convex_measure_eq_lem_70, mul_assoc, e] at h₁
  rw [ConvexMeasureNs34.convex_measure_eq_lem_70] at h₂
  exact h₁.trans h₂ (hc.smul c c')
private theorem convex_measure_prop_lem_1472 {l l' : ℝ≥0} (h : ConvexMeasureNs2172 (l • X) P) (h' : ConvexMeasureNs2172 (l' • X) P') (hc : ConvexMeasureNs92 P P')
    (sat : ∀ s t : ℚ≥0, ∃ Y Q : ConvexMeasureNs34 a, ConvexMeasureNs1172 ((s : ℝ≥0) • P) ((t : ℝ≥0) • P') Y ∧ ConvexMeasureNs2172 Y Q ∧
      ConvexMeasureNs92 P Q ∧ ConvexMeasureNs92 P' Q)
    (h0 : 0 < l) (h₁ : l < l') (h₂ : l' < p * l) : Le P P' ∧ Le P' ((p : ℝ≥0) • P) := by
  have hp : (p : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have h_deriv_hyp_28 : 0 < l' := h0.trans h₁
  have right : ∀ {W}, ConvexMeasureNs92 P W → ConvexMeasureNs92 ((p : ℝ≥0) • P) W := fun hW => by
    simpa only [ConvexMeasureNs34.convex_measure_eq_lem_98] using hW.smul p 1
  constructor
  · refine convex_measure_prop_lem_988 hM h'.injDef_56 h.injDef_56 hc sat (θ := l' / (p * l)) ?_ ?_
    · rwa [← mul_div_assoc, mul_div_mul_left _ _ hp, one_lt_div h0]
    · simpa only [ConvexMeasureNs34.convex_measure_eq_lem_98] using convex_measure_prop_lem_814 hM h h' hc (c := l' / (p * l)) (c' := 1)
        (by rw [div_mul_cancel₀ _ (mul_ne_zero hp h0.ne'), one_mul])
  · refine convex_measure_prop_lem_988 hM ((convex_measure_iff_lem_272 hM).2 h.injDef_56) h'.injDef_56 (right hc).symm (fun s t => ?_) (θ := l / l') ?_ ?_
    · obtain ⟨Y, Q, hY, hQ, c, c'⟩ := sat (t * p) s
      refine ⟨Y, Q, ?_, hQ, c', right c⟩
      rw [ConvexMeasureNs34.convex_measure_eq_lem_70]
      simpa using hY.symm
    · rwa [← mul_div_assoc, one_lt_div h_deriv_hyp_28]
    · exact convex_measure_prop_lem_814 hM h' h hc.symm (by field_simp)
end Mono
theorem convex_measure_nonempty_lem_22 {M : ConvexMeasureNs826.{0} K} {a : ConvexMeasureNs1594 (MatrixLinearNs2728 p) M} (hM : M.mass_2 = 1) {X : ConvexMeasureNs34 a} {𝒟 : Set (ConvexMeasureNs34 a)}
    (hX : X ∈ 𝒟) (hc : ∀ Y ∈ 𝒟, ∀ Z ∈ 𝒟, ConvexMeasureNs92 Y Z)
    (hs : ∀ Y ∈ 𝒟, ∀ Z ∈ 𝒟, ∀ s t : ℚ≥0, ∃ W ∈ 𝒟, ConvexMeasureNs1172 ((s : ℝ≥0) • Y) ((t : ℝ≥0) • Z) W)
    (hP : ∀ Y ∈ 𝒟, ∃ P ∈ 𝒟, ConvexMeasureNs2172 Y P) : Nonempty (ConvexMeasureNs554 X) := by
  have ex : ∀ l : ℝ≥0, ∃ P ∈ 𝒟, l ∈ Set.range (NNRat.cast : ℚ≥0 → ℝ≥0) → ConvexMeasureNs2172 (l • X) P := fun l => by
    by_cases hl : l ∈ Set.range (NNRat.cast : ℚ≥0 → ℝ≥0)
    · obtain ⟨q, rfl⟩ := hl
      obtain ⟨W, hW, sum⟩ := hs X hX X hX q 0
      obtain ⟨P, hP, prop_fld_1876⟩ := hP W hW
      have e := convex_measure_eq_lem_674 X q ((0 : ℚ≥0) : ℝ≥0)
      rw [show (q : ℝ≥0) + ((0 : ℚ≥0) : ℝ≥0) = q by simp] at e
      exact ⟨P, hP, fun _ => convex_measure_eq_lem_7222 hM prop_fld_1876 ⟨sum.2.1.trans e.2.1.symm, sum.2.2.trans e.2.2.symm⟩⟩
    · exact ⟨X, hX, fun h => absurd h hl⟩
  choose P mem prop_fld_1876 using ex
  refine ⟨⟨Set.range NNRat.cast, convex_measure_eq_lem_5662, P, prop_fld_1876, fun l _ => hc X hX _ (mem l),
    fun l _ l' _ => hc _ (mem l) _ (mem l'), fun l hl l' hl' => ?_⟩⟩
  refine convex_measure_prop_lem_1472 hM (prop_fld_1876 l hl) (prop_fld_1876 l' hl') (hc _ (mem l) _ (mem l')) fun s t => ?_
  obtain ⟨W, hW, sum⟩ := hs _ (mem l) _ (mem l') s t
  obtain ⟨Q, hQ, h_step_hyp_36108⟩ := hP W hW
  exact ⟨W, Q, sum, h_step_hyp_36108, hc _ (mem l) _ hQ, hc _ (mem l') _ hQ⟩
theorem convex_measure_exists_lem_28 (O : ConvexMeasureNs4 K (MatrixLinearNs2728 p)) (X : ConvexMeasureNs34 O.a) :
    ∃ (O' : ConvexMeasureNs4 K (MatrixLinearNs2728 p)) (d : ConvexMeasureNs552 O.a O'.a) (X' : ConvexMeasureNs34 O'.a), d.CoreArithmeticNs3616 X X' ∧ Nonempty (ConvexMeasureNs1978 X') := by
  obtain ⟨O', d, X', 𝒟, h, hX, hc, hs, hP⟩ := convex_measure_exists_lem_428 O X
  obtain ⟨P⟩ := convex_measure_nonempty_lem_22 O'.one hX hc hs hP
  exact ⟨O', d, X', h, P.convex_measure_nonempty_lem_14 O'.one⟩

end PlacedTensorLiouville.MatrixLinearNs370
