module
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureCoprimePart2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureNs512Part2
import Proofs.CoreArithmetic.CoreArithmeticNs298CoreArithmeticLtPart2

@[expose] public section

open Filter Topology Polynomial
open scoped NNReal
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs298
open CoreArithmeticNs3666 ConvexMeasureNs2026 Matrix
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K}

theorem core_arithmetic_eq_lem_3486 (u : M.toCoreArithmeticNs170.matrixLinearDef_1282ˣ) {x : M.F} {R : ℕ} (h : ConvexMeasureNs836 x R) : ConvexMeasureNs836 (convexMeasureDef_570 u x) R := by
  obtain ⟨hint, htop, hbot⟩ := h
  refine ⟨fun a => ?_, ?_, ?_⟩
  · rw [convex_measure_eq_lem_3418, convex_measure_eq_lem_3418, hint a]
  · rw [convex_measure_eq_lem_3418, htop]
    exact ConvexMeasureNs826.core_arithmetic_le_lem_3452 le_top (convex_measure_prop_lem_414 u _).ge
  · rw [convex_measure_eq_lem_3418, hbot, CoreArithmeticNs170.Sub.core_arithmetic_le_lem_1906]

theorem core_arithmetic_prop_lem_3316 {S : ConvexMeasureNs906 M} {m : ℕ} (hS : S.toCoreArithmeticNs506.ConvexMeasureCalculusNs m) (n : ℕ) (l : OnePoint K) :
    ConvexMeasureNs836 (((2 * n : ℕ) : ℝ≥0) • S.mvpoly_poly_weighted_homog_le_lem_2 l) (2 * n * m) := by
  rw [ConvexMeasureNs906.mvpoly_poly_weighted_homog_le_lem_2, ← convex_measure_eq_lem_5990]
  exact core_arithmetic_eq_lem_3486 _ (hS.abs_lt_lem_104 n)

theorem prime_card_zmod_eq_lem (S : ConvexMeasureNs906 M) (l : OnePoint K) : norm_integral_eq_of_measurable_lem (S.mvpoly_poly_weighted_homog_le_lem_2 l) = norm_integral_eq_of_measurable_lem S.toCoreArithmeticNs506.convexMeasureDef_8 := by
  have h := convex_measure_eq_lem_5900 (S.ρ (detDef_18 l)) S.toCoreArithmeticNs506.convexMeasureDef_8 S.toCoreArithmeticNs506.convexMeasureDef_8
  rw [convex_measure_eq_zero_lem_266, convex_measure_eq_zero_lem_266] at h
  exact (pow_left_inj₀ (convex_measure_eq_zero_lem_728 _) (convex_measure_eq_zero_lem_728 _) two_ne_zero).1 h

variable (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K] [IsAlgClosed K]

theorem core_arithmetic_eq_of_card_zmod_lem [DecidableEq K] (C : Finset (OnePoint (ZMod p))) {γ : GL (Fin 2) K}
    {b : OnePoint (ZMod p) → K} (hb : ∀ v, γ • (b v : OnePoint K) = linear_recurrence_le_lem p v) (z : OnePoint K → CoreArithmeticNs2402 M)
    (D : Data2 M C.card) (hg : ∀ v, D.g v = matrixDef_26 (b (C.equivFin.symm v) : OnePoint K))
    (hz : ∀ v, D.z v = z (linear_recurrence_le_lem p (C.equivFin.symm v))) (s : OnePoint (ZMod p)) :
    convexMeasureDef_844 p (C.map (linear_recurrence_le_lem p)) z (linear_recurrence_le_lem p s) = D.matrixLinearDef_38.convex_measure_eq_lem_120 (b s, 1) := by
  classical
  have back : ∀ v, γ⁻¹ • linear_recurrence_le_lem (K := K) p v = (b v : OnePoint K) := fun v => by rw [← hb, inv_smul_smul]
  have key := convex_measure_eq_lem_5206 (p := p) (N := (C.map (linear_recurrence_le_lem p)).image (γ⁻¹ • ·)) (z := fun v => z (γ • v))
    (s := ((b s : K) : OnePoint K)) γ
  simp only [Finset.image_image, Function.comp_def, smul_inv_smul, Finset.image_id', hb] at key
  rw [key, convex_measure_eq_lem_7620 (p := p) (D := D) (nd := fun v => (b (C.equivFin.symm v) : OnePoint K))]
  · rfl
  · intro w
    simp only [Finset.mem_image, Finset.mem_map, Set.mem_range]
    constructor
    · rintro ⟨_, ⟨v, core_arithmetic_eq_lem_15176, rfl⟩, rfl⟩
      exact ⟨C.equivFin ⟨v, core_arithmetic_eq_lem_15176⟩, by simp [back]⟩
    · rintro ⟨i, rfl⟩
      exact ⟨_, ⟨_, (C.equivFin.symm i).2, rfl⟩, back _⟩
  · intro v
    simp [Data2.matrix_linear_prop_of_mvpoly_poly_lem_16, hg, matrixDef_26, IsConvexMeasureExistsPred2]
  · intro v
    simp [hz, hb]

omit [CharP K p] [IsAlgClosed K] in
theorem card_eq_of_inj_zmod_lem (C : Finset (OnePoint (ZMod p))) {b : OnePoint (ZMod p) → K} (hb : Function.Injective b)
    (z : OnePoint K → CoreArithmeticNs2402 M) (hz : ∀ v ∈ C, ∃ R, ConvexMeasureNs836 (z (linear_recurrence_le_lem p v)) R) : ∃ D : Data2 M C.card,
      (∀ v, D.g v = matrixDef_26 (b (C.equivFin.symm v) : OnePoint K)) ∧ ∀ v, D.z v = z (linear_recurrence_le_lem p (C.equivFin.symm v)) := by
  choose! R hR using hz
  refine ⟨⟨fun v => matrixDef_26 (b (C.equivFin.symm v) : OnePoint K), fun v => ?_, fun v w hvw => ?_,
    fun v => z (linear_recurrence_le_lem p (C.equivFin.symm v)), fun v => R (C.equivFin.symm v),
    fun v => hR _ (C.equivFin.symm v).2⟩, fun _ => rfl, fun _ => rfl⟩
  · simp [matrixDef_26, Matrix.det_fin_two]
  · intro h
    apply hb.ne fun e => hvw (C.equivFin.symm.injective (Subtype.ext e))
    simpa [matrixDef_26] using h.symm

theorem core_arithmetic_prop_of_zmod_lem_44 {S : ConvexMeasureNs906 M} {m : ℕ} (hS : S.toCoreArithmeticNs506.ConvexMeasureCalculusNs m) (C : Finset (OnePoint (ZMod p)))
    {n : OnePoint (ZMod p) → ℕ} {f g : (ZMod p)[X]} (matrix_linear_mem_of_val_lem_10 : IsCoprimeLePred18 (fun v => 2 * n v) C f g)
    {z z' : OnePoint K → CoreArithmeticNs2402 M} (int : ∀ v ∈ C, ∃ R, ConvexMeasureNs836 (z (linear_recurrence_le_lem p v)) R)
    (hy : ∀ v ∈ C, ∀ a, S.CoreArithmeticNs50 ((z (linear_recurrence_le_lem p v)).step a))
    (hz : ∀ v ∈ C, z' (linear_recurrence_le_lem p v) = ((2 * n v : ℕ) : ℝ≥0) • S.mvpoly_poly_weighted_homog_le_lem_2 (linear_recurrence_le_lem p v) ⊞₂ z (linear_recurrence_le_lem p v)) (s : OnePoint (ZMod p)) :
    convexMeasureDef_844 p (C.map (linear_recurrence_le_lem p)) z' (linear_recurrence_le_lem p s) = ((convexMeasureDef_200 (fun v => 2 * n v) C f g).toNat : ℝ≥0) •
      S.mvpoly_poly_weighted_homog_le_lem_2 (linear_recurrence_le_lem p (coeffDef_78 f g s)) ⊞₂ convexMeasureDef_844 p (C.map (linear_recurrence_le_lem p)) z (linear_recurrence_le_lem p s) := by
  classical
  obtain ⟨γ, b, hb⟩ := core_arithmetic_exists_lem_350 (algebraMap (ZMod p) K)
  have hb' : ∀ v, γ • (b v : OnePoint K) = linear_recurrence_le_lem p v := hb
  have h_inj_hyp_338 : Function.Injective b := fun v w h => (linear_recurrence_le_lem p).injective (by rw [← hb', ← hb', h])
  have convex_measure_eq_lem_2568 : ∀ v ∈ C, ∃ R, ConvexMeasureNs836 (z' (linear_recurrence_le_lem p v)) R := fun v core_arithmetic_eq_lem_15176 => by
    obtain ⟨R, hR⟩ := int v core_arithmetic_eq_lem_15176
    rw [hz v core_arithmetic_eq_lem_15176]
    exact ⟨_, (core_arithmetic_prop_lem_3316 hS (n v) _).box hR⟩
  obtain ⟨D, hg, h_step_hyp_12788⟩ := card_eq_of_inj_zmod_lem p C h_inj_hyp_338 z int
  obtain ⟨D', hg', h_step_hyp_47062⟩ := card_eq_of_inj_zmod_lem p C h_inj_hyp_338 z' convex_measure_eq_lem_2568
  obtain ⟨F, G, hFG, val_fld_2332, zmodDef_48, h_step_hyp_7160⟩ :=
    tensor_liouville_prop_lem_14 (algebraMap (ZMod p) K) matrix_linear_mem_of_val_lem_10 γ (fun v => (b v : OnePoint K)) hb
  have log_height_finrank_le_lem_62 : ∀ v, linear_recurrence_le_lem (K := K) p v = v.map (algebraMap (ZMod p) K) := fun _ => rfl
  have polynomial_rings_eq_lem_944 := fun F' G' : K[X] => core_arithmetic_eq_lem_8078 (fun v => 2 * n v) C (fun v => (b v : OnePoint K))
      (fun v => v.map (algebraMap (ZMod p) K)) F' G'
  have key := ConvexMeasureNs906.convex_measure_prop_of_coprime_lem S hS D D' (fun v => b (C.equivFin.symm v))
    (fun v => (C.equivFin.symm v : OnePoint (ZMod p)).map (algebraMap (ZMod p) K))
    (fun v => n (C.equivFin.symm v)) hg (funext fun v => by rw [hg, hg'])
    (fun v a => by rw [h_step_hyp_12788]; exact hy _ (C.equivFin.symm v).2 a)
    (fun v => by rw [h_step_hyp_47062, h_step_hyp_12788, ← log_height_finrank_le_lem_62]; exact hz _ (C.equivFin.symm v).2) hFG
    (fun f' g' h => by rw [polynomial_rings_eq_lem_944, polynomial_rings_eq_lem_944, val_fld_2332]; exact h_step_hyp_7160 f' g' h) (b s)
  rw [core_arithmetic_eq_of_card_zmod_lem p C hb' z' D' hg' h_step_hyp_47062 s, core_arithmetic_eq_of_card_zmod_lem p C hb' z D hg h_step_hyp_12788 s, key, polynomial_rings_eq_lem_944, val_fld_2332, zmodDef_48, log_height_finrank_le_lem_62]

end PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs298
