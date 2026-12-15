module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureCoprime
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureNs512
import Proofs.CoreArithmetic.CoreArithmeticNs298CoreArithmeticLt

@[expose] public section

open Filter Topology Polynomial
open scoped NNReal
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs298
open CoreArithmeticNs3666 ConvexMeasureNs2026 Matrix
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K}

theorem core_arithmetic_eq_lem_3486 (u : M.toCoreArithmeticNs170.matrixLinearDef_1282ˣ) {x : M.F} {R : ℕ} (h : ConvexMeasureNs836 x R) : ConvexMeasureNs836 (convexMeasureDef_570 u x) R := by
  refine ⟨fun a => by rw [convex_measure_eq_lem_3418, convex_measure_eq_lem_3418, ← h.1], ?_, ?_⟩
  · rw [convex_measure_eq_lem_3418, h.2.1]
    exact ConvexMeasureNs826.core_arithmetic_le_lem_3452 le_top (convex_measure_prop_lem_414 u _).ge
  · rw [convex_measure_eq_lem_3418, h.2.2, CoreArithmeticNs170.Sub.core_arithmetic_le_lem_1906]

theorem core_arithmetic_prop_lem_3316 {S : ConvexMeasureNs906 M} {m : ℕ} (hS : S.toCoreArithmeticNs506.ConvexMeasureCalculusNs m) (n : ℕ) (l : OnePoint K) :
    ConvexMeasureNs836 (((2 * n : ℕ) : ℝ≥0) • S.mvpoly_poly_weighted_homog_le_lem_2 l) (2 * n * m) := by
  rw [ConvexMeasureNs906.mvpoly_poly_weighted_homog_le_lem_2, ← convex_measure_eq_lem_5990]
  exact core_arithmetic_eq_lem_3486 _ (hS.abs_lt_lem_104 n)

theorem prime_card_zmod_eq_lem (S : ConvexMeasureNs906 M) (l : OnePoint K) : norm_integral_eq_of_measurable_lem (S.mvpoly_poly_weighted_homog_le_lem_2 l) = norm_integral_eq_of_measurable_lem S.toCoreArithmeticNs506.convexMeasureDef_8 := by
  rw [← sq_eq_sq₀ (convex_measure_eq_zero_lem_728 _) (convex_measure_eq_zero_lem_728 _), ← convex_measure_eq_zero_lem_266, ← convex_measure_eq_zero_lem_266, ConvexMeasureNs906.mvpoly_poly_weighted_homog_le_lem_2, convex_measure_eq_lem_5900]

variable (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K] [IsAlgClosed K]

theorem core_arithmetic_eq_of_card_zmod_lem [DecidableEq K] (C : Finset (OnePoint (ZMod p))) {γ : GL (Fin 2) K}
    {b : OnePoint (ZMod p) → K} (hb : ∀ v, γ • (b v : OnePoint K) = linear_recurrence_le_lem p v) (z : OnePoint K → CoreArithmeticNs2402 M)
    (D : Data2 M C.card) (hg : ∀ v, D.g v = matrixDef_26 (b (C.equivFin.symm v) : OnePoint K))
    (hz : ∀ v, D.z v = z (linear_recurrence_le_lem p (C.equivFin.symm v))) (s : OnePoint (ZMod p)) :
    convexMeasureDef_844 p (C.map (linear_recurrence_le_lem p)) z (linear_recurrence_le_lem p s) = D.matrixLinearDef_38.convex_measure_eq_lem_120 (b s, 1) := by
  classical
  have back : ∀ v, γ⁻¹ • linear_recurrence_le_lem p v = (b v : OnePoint K) := fun v => by rw [← hb, inv_smul_smul]
  rw [← convex_measure_eq_lem_5206 p _ z _ γ⁻¹, back]
  refine convex_measure_eq_lem_7620 p _ _ _ D (fun v => (b (C.equivFin.symm v) : OnePoint K)) (fun v => ?_) (fun v => ?_) fun v => ?_
  · simp only [Finset.mem_image, Finset.mem_map, Set.mem_range]
    constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      exact ⟨C.equivFin ⟨u, hu⟩, by rw [Equiv.symm_apply_apply, back]⟩
    · rintro ⟨u, rfl⟩
      exact ⟨_, ⟨_, (C.equivFin.symm u).2, rfl⟩, back _⟩
  · simp [Data2.matrix_linear_prop_of_mvpoly_poly_lem_16, hg, matrixDef_26, IsConvexMeasureExistsPred2]
  · rw [hz, inv_inv, hb]

omit [CharP K p] [IsAlgClosed K] in
theorem card_eq_of_inj_zmod_lem (C : Finset (OnePoint (ZMod p))) {b : OnePoint (ZMod p) → K} (hb : Function.Injective b)
    (z : OnePoint K → CoreArithmeticNs2402 M) (hz : ∀ v ∈ C, ∃ R, ConvexMeasureNs836 (z (linear_recurrence_le_lem p v)) R) : ∃ D : Data2 M C.card,
      (∀ v, D.g v = matrixDef_26 (b (C.equivFin.symm v) : OnePoint K)) ∧ ∀ v, D.z v = z (linear_recurrence_le_lem p (C.equivFin.symm v)) := by
  choose R hR using fun v : Fin C.card => hz _ (C.equivFin.symm v).2
  refine ⟨⟨fun v => matrixDef_26 (b (C.equivFin.symm v) : OnePoint K), fun v => ?_, fun v w h => ?_, _, R, hR⟩,
    fun _ => rfl, fun _ => rfl⟩
  · rw [det_ne_zero_lem_108]; exact one_ne_zero
  · simpa [matrixDef_26, hb.eq_iff, Subtype.val_inj, eq_comm] using h

theorem core_arithmetic_prop_of_zmod_lem_44 {S : ConvexMeasureNs906 M} {m : ℕ} (hS : S.toCoreArithmeticNs506.ConvexMeasureCalculusNs m) (C : Finset (OnePoint (ZMod p)))
    {n : OnePoint (ZMod p) → ℕ} {f g : (ZMod p)[X]} (matrix_linear_mem_of_val_lem_10 : IsCoprimeLePred18 (fun v => 2 * n v) C f g)
    {z z' : OnePoint K → CoreArithmeticNs2402 M} (int : ∀ v ∈ C, ∃ R, ConvexMeasureNs836 (z (linear_recurrence_le_lem p v)) R)
    (hy : ∀ v ∈ C, ∀ a, S.CoreArithmeticNs50 ((z (linear_recurrence_le_lem p v)).step a))
    (hz : ∀ v ∈ C, z' (linear_recurrence_le_lem p v) = ((2 * n v : ℕ) : ℝ≥0) • S.mvpoly_poly_weighted_homog_le_lem_2 (linear_recurrence_le_lem p v) ⊞₂ z (linear_recurrence_le_lem p v)) (s : OnePoint (ZMod p)) :
    convexMeasureDef_844 p (C.map (linear_recurrence_le_lem p)) z' (linear_recurrence_le_lem p s) = ((convexMeasureDef_200 (fun v => 2 * n v) C f g).toNat : ℝ≥0) •
      S.mvpoly_poly_weighted_homog_le_lem_2 (linear_recurrence_le_lem p (coeffDef_78 f g s)) ⊞₂ convexMeasureDef_844 p (C.map (linear_recurrence_le_lem p)) z (linear_recurrence_le_lem p s) := by
  classical
  obtain ⟨γ, b, hb⟩ := core_arithmetic_exists_lem_350 (algebraMap (ZMod p) K)
  have inj : Function.Injective b := fun v w h => (linear_recurrence_le_lem (K := K) p).injective (by
    rw [← show γ • (b v : OnePoint K) = linear_recurrence_le_lem p v from hb v, h]; exact hb w)
  obtain ⟨F, G, co, abelian_heights_eq_lem_3072, val, max⟩ := tensor_liouville_prop_lem_14 (algebraMap (ZMod p) K) matrix_linear_mem_of_val_lem_10 γ (fun v => b v) hb
  obtain ⟨D, hg, hD⟩ := card_eq_of_inj_zmod_lem p C inj z int
  obtain ⟨D', hg', hD'⟩ := card_eq_of_inj_zmod_lem p C inj z' fun v core_arithmetic_eq_lem_15176 => by
    obtain ⟨R, hR⟩ := int v core_arithmetic_eq_lem_15176
    exact ⟨_, hz v core_arithmetic_eq_lem_15176 ▸ (core_arithmetic_prop_lem_3316 hS _ _).box hR⟩
  have idx := core_arithmetic_eq_lem_8078 (fun v => 2 * n v) C (fun v => (b v : OnePoint K)) (linear_recurrence_le_lem p)
  have := S.convex_measure_prop_of_coprime_lem hS D D' (fun v => b (C.equivFin.symm v)) (fun v => linear_recurrence_le_lem p (C.equivFin.symm v))
    (fun v => n (C.equivFin.symm v)) hg (funext fun v => by rw [hg, hg'])
    (fun v => hD v ▸ hy _ (C.equivFin.symm v).2) (fun v => by rw [hD, hD', hz _ (C.equivFin.symm v).2]) co
    (fun F' G' h => by rw [idx, idx]; exact (max F' G' h).trans abelian_heights_eq_lem_3072.ge) (b s)
  rw [core_arithmetic_eq_of_card_zmod_lem p C hb z D hg hD, core_arithmetic_eq_of_card_zmod_lem p C hb z' D' hg' hD', this, idx, val]
  exact congrArg (fun t : ℤ => (t.toNat : ℝ≥0) • _ ⊞₂ _) abelian_heights_eq_lem_3072

end PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs298
