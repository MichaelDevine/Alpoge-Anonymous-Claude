module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618FamilyConvexMeasureNs2052
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEq
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart10
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureShapes
import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticEqPart26
import Proofs.ConvexMeasure.EqvModelMvpolyPolyEq

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem CombinatoricsGraphNs232.ArtinGaloisNs110.mono {w : CombinatoricsGraphNs232 L} {ω : ConvexMeasureNs10} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    {V : σ → towerBound → 𝓞 L} {R R' B B' e e' : ℝ} (h : w.ArtinGaloisNs110 ω S n a V R B e) (hR : R ≤ R') (hB : B ≤ B')
    (he : e ≤ e') : w.ArtinGaloisNs110 ω S n a V R' B' e' := by
  obtain ⟨y, f, hy, hf, hs, hd⟩ := h
  exact ⟨y, f, hy.mono hR hB, hf, hs.trans he, hd⟩

theorem CombinatoricsGraphNs232.ConvexMeasureNs1088.mono {w : CombinatoricsGraphNs232 L} {ω : ConvexMeasureNs10} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    {V : σ → towerBound → 𝓞 L} {B B' e e' : ℝ} (h : w.ConvexMeasureNs1088 ω S n a V B e) (hB : B ≤ B') (he : e ≤ e') :
    w.ConvexMeasureNs1088 ω S n a V B' e' := by
  exact AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232.ArtinGaloisNs110.mono (w := w) h le_rfl hB he

theorem CombinatoricsGraphNs232.artin_galois_prop_lem_682 (w : CombinatoricsGraphNs232 L) (ω : ConvexMeasureNs10) {S : ℝ} (hS : 0 ≤ S) (n : ℕ) (V : σ → towerBound → 𝓞 L) :
    w.ConvexMeasureNs1088 ω S n 0 V 0 0 := by
  refine ⟨0, fun _ => 0, (show w.IsRat (0 : w.W.M.F) 0 0 from Ext.IsRat.mvpoly_poly_eq_lem_20 ..).mono (pow_nonneg hS 3) le_rfl,
    fun _ => le_rfl, by simp, ?_⟩
  intro P hP E hE
  have h7 : 7 ≤ (P : ℕ) := ω.prop_fld_2172 P hP
  have hz : w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n ((0 : Nat.Primes → σ → ℕ → ℝ → ℝ≥0) P) E = 0 := w.combinatoricsGraphDef_32.convex_measure_eq_zero_of_zmod_lem_26 P h7 hE.1
  rw [hz]
  show norm_integral_eq_of_measurable_lem (w.zmodZmodDef P 0) ≤ 0
  unfold CombinatoricsGraphNs232.zmodZmodDef
  split_ifs with hSp
  · rw [(w.convex_measure_eq_lem_1674 _ 0).2, convex_measure_iff_lem_362]
  · rw [convex_measure_iff_lem_362]

private theorem artin_galois_eq_of_prime_zmod_lem_6 (w : CombinatoricsGraphNs232 L) {P : Nat.Primes} {n : ℕ} {τ : ℝ}
    {E : σ → towerBound → ZMod ((P : ℕ) ^ n)} {V : σ → towerBound → 𝓞 L} (hV : ∀ α, Loc (V α)) (g : convexMeasureDef_312)
    (h : w.CombinatoricsGraphNs150 P n τ E fun α => convex_measure_eq_lem_1760 g (V α)) : w.CombinatoricsGraphNs150 P n τ (fun α => convex_measure_eq_lem_1760 g⁻¹ (E α)) V := by
  refine ⟨h.1.convex_measure_eq_lem_1760 g⁻¹, fun α => ?_⟩
  have hE : Loc (E α) := Loc.comp h.1.1 fun v => v α
  have hA : Loc fun o => E α o ≠ w.matrix_linear_exists_lem_470 P n (convex_measure_eq_lem_1760 g (V α) o) := by
    obtain ⟨I, hI⟩ := hE
    obtain ⟨J, matrix_eq_zero_lem_168⟩ := (hV α).convex_measure_eq_lem_1760 g
    refine ⟨I ∪ J, fun o o' ho => ?_⟩
    have h1 : E α o = E α o' := hI fun i hi => ho i (by simp only [Finset.coe_union, Set.mem_union]; exact Or.inl hi)
    have h2 : convex_measure_eq_lem_1760 g (V α) o = convex_measure_eq_lem_1760 g (V α) o' :=
      matrix_eq_zero_lem_168 fun i hi => ho i (by simp only [Finset.coe_union, Set.mem_union]; exact Or.inr hi)
    simp only [h1, h2]
  have e : (fun o => convex_measure_eq_lem_1760 g⁻¹ (E α) o ≠ w.matrix_linear_exists_lem_470 P n (V α o)) =
      convex_measure_eq_lem_1760 g⁻¹ (fun o => E α o ≠ w.matrix_linear_exists_lem_470 P n (convex_measure_eq_lem_1760 g (V α) o)) := by
    conv_lhs => rw [← CombinatoricsGraphNs104.convex_measure_eq_lem_930 g⁻¹ (V α), inv_inv]
    rfl
  rw [e, convex_measure_eq_lem_3330 g⁻¹ hA]
  exact h.2 α

theorem CombinatoricsGraphNs232.ConvexMeasureNs1088.move {w : CombinatoricsGraphNs232 L} {ω : ConvexMeasureNs10} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    (hst : ConvexMeasureShapesNs ω S n a) (hω : w.ArtinGaloisNs846 ω) {V : σ → towerBound → 𝓞 L} (hV : ∀ α, Loc (V α)) {B e : ℝ}
    (h : w.ConvexMeasureNs1088 ω S n a V B e) (g : convexMeasureDef_312) : w.ConvexMeasureNs1088 ω S n a (fun α => convex_measure_eq_lem_1760 g (V α)) B e := by
  obtain ⟨y, f, hy, hf, hs, hd⟩ := h
  refine ⟨w.W.matrix_linear_eq_lem_120 g y, f, hy.matrix_linear_eq_lem_120 g, hf, hs, fun P hP E hE => ?_⟩
  have hSp : P ∈ w.IsMultiplicativeSpectrumPoint := hω hP
  have h_exp_le_hyp_114 := artin_galois_eq_of_prime_zmod_lem_6 w hV g hE
  have hm : g • w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n (a P) (fun α => convex_measure_eq_lem_1760 g⁻¹ (E α)) = w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n (a P) E := by
    rw [w.combinatoricsGraphDef_32.convex_measure_eq_of_zmod_lem_664 P (ω.prop_fld_2172 P hP) (hst.1 P hP).1 g h_exp_le_hyp_114.1]
    simp only [CombinatoricsGraphNs104.convex_measure_eq_lem_930]
  have hr : w.zmodZmodDef P (w.W.matrix_linear_eq_lem_120 g y) = g • w.zmodZmodDef P y := by
    unfold CombinatoricsGraphNs232.zmodZmodDef
    rw [dif_pos hSp, dif_pos hSp, ConvexMeasureReductionNs.convex_measure_eq_lem_7158]
    rfl
  rw [hr, ← hm]
  exact (_root_.dist_smul g _ _).trans_le (hd P hP _ h_exp_le_hyp_114)

theorem CombinatoricsGraphNs232.artin_galois_prop_of_prime_lem_20 {w : CombinatoricsGraphNs232 L} {ω : ConvexMeasureNs10} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    (hst : ConvexMeasureShapesNs ω S n a) (hω : w.ArtinGaloisNs846 ω) {β : L ≃ₐ[ℚ] L} {q : σ → ℕ} [∀ α, NeZero (q α)]
    {X : (α : σ) → towerBound → convexMeasureDef_696 w.D (q α)} (hX : MatrixLinearNs1134 fun o α => X α o) {B e : ℝ}
    (h : w.ConvexMeasureNs1088 ω S n a (fun α => w.artinGaloisDef_1058 β (X α)) B e) : w.ConvexMeasureNs74 ω S n a β q B e := by
  intro X' hX'
  obtain ⟨g, hg⟩ := MatrixLinearNs1134.conj hX hX'
  have hV : ∀ α, Loc (w.artinGaloisDef_1058 β (X α)) := fun α => by
    obtain ⟨I, hI⟩ := Loc.comp hX.1 fun v => v α
    exact ⟨I, fun o o' ho => by
      have h' : X α o = X α o' := hI ho
      show core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem β) (X α o) = core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem β) (X α o')
      rw [h']⟩
  have key := CombinatoricsGraphNs232.ConvexMeasureNs1088.move hst hω hV h g
  have e : (fun α o => core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem β) (X' α o)) = fun α => convex_measure_eq_lem_1760 g (w.artinGaloisDef_1058 β (X α)) := by
    funext α
    have hx : X' α = fun o => (convex_measure_eq_lem_1760 g fun o α => X α o) o α := by rw [hg]
    rw [hx]
    rfl
  rw [e]
  exact key

theorem CombinatoricsGraphNs232.ConvexMeasureNs1088.tensor_liouville_eq_of_matrix_lem {w : CombinatoricsGraphNs232 L} {ω : ConvexMeasureNs10} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    (hst : ConvexMeasureShapesNs ω S n a) {V : σ → towerBound → 𝓞 L} {B e : ℝ} (h : w.ConvexMeasureNs1088 ω S n a V B e) {σ' : Type} [Fintype σ']
    [DecidableEq σ'] (eq : σ ≃ σ') :
    w.ConvexMeasureNs1088 ω S n (fun P => a P ∘ eq.symm) (V ∘ eq.symm) B e := by
  obtain ⟨y, f, hy, hf, hs, hd⟩ := h
  refine ⟨y, f, hy, hf, hs, fun P hP E hE => ?_⟩
  have h7 : 7 ≤ (P : ℕ) := ω.prop_fld_2172 P hP
  have h_step_hyp_40588 : w.CombinatoricsGraphNs150 P n (tau_2 S) (fun α => E (eq α)) V :=
    ⟨MatrixLinearNs1134.tensor_liouville_eq_of_matrix_lem hE.1 eq.injective, fun α => by simpa using hE.2 (eq α)⟩
  have hm : w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n (a P ∘ eq.symm) E = w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n (a P) fun α => E (eq α) := by
    rw [w.combinatoricsGraphDef_32.convex_measure_eq_of_zmod_lem_160 P h7, w.combinatoricsGraphDef_32.convex_measure_eq_of_zmod_lem_160 P h7]
    congr 1
    obtain ⟨ℒ, h_step_hyp_57356, hmem, -, -⟩ := (w.combinatoricsGraphDef_32.sys P h7).convex_measure_eq_zero_of_zmod_lem_32 (E := fun α o => E α o) hE.1
    have hu : ∀ α', primeZmodDef_20 (w.combinatoricsGraphDef_32.sys P h7) n ((a P ∘ eq.symm) α') (fun o => E α' o) ∈ ℒ :=
      fun α' => hmem α' _ (Cone.abs_mem_lem_258 _ ((hst.1 P hP).1 _))
    unfold Cone.ideal_mem_of_mvpoly_poly_lem
    rw [← Finset.map_univ_equiv eq, h_step_hyp_57356.core_arithmetic_eq_lem_5520 eq.toEmbedding fun i _ => hu _]
    simp
  rw [hm]
  exact hd P hP _ h_step_hyp_40588

theorem CombinatoricsGraphNs232.ConvexMeasureNs1088.tensorLiouvilleDef_6 {w : CombinatoricsGraphNs232 L} {ω : ConvexMeasureNs10} {S₁ S : ℝ} (h₁ : 1 ≤ S₁) (h_le_hyp_13508 : S₁ ≤ S) {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {V : σ → towerBound → 𝓞 L} {B e : ℝ} (h : w.ConvexMeasureNs1088 ω S₁ n a V B e) :
    w.ConvexMeasureNs1088 ω S n a V B e := by
  obtain ⟨y, f, hy, hf, hs, hd⟩ := h
  have hS0 : 0 ≤ S₁ := by linarith
  have hτ : tau_2 S ≤ tau_2 S₁ := by
    unfold tau_2
    have h1 : S⁻¹ ≤ S₁⁻¹ := inv_anti₀ (by linarith) h_le_hyp_13508
    exact pow_le_pow_left₀ (inv_nonneg.2 (by linarith)) h1 20
  refine ⟨y, f, hy.mono (pow_le_pow_left₀ hS0 h_le_hyp_13508 3) le_rfl, hf, hs, fun P hP E hE => ?_⟩
  exact hd P hP E ⟨hE.1, fun α => (hE.2 α).trans hτ⟩

end AnalyticZeroFree.Field.Quantitative
