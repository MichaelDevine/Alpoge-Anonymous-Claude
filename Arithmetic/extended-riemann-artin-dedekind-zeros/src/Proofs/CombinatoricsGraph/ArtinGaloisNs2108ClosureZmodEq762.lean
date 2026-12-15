module
public import Proofs.CoreArithmetic.MatrixLinearNs760ZmodZmod90
public import Proofs.CoreArithmetic.FilterZmod308

@[expose] public section

open Polynomial
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Filter.ConvexMeasureNs198.ArtinGaloisNs2108

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.ConvexMeasureNs2026 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.MatrixLinearNs760 ArtinDedekindLSeries.Filter

section Closure

variable {p : ℕ} [Fact p.Prime]

theorem zmod_eq_lem_762 (f g : (ZMod p)[X]) :
    natDegDef_16 (f.map (algebraMap (ZMod p) (AlgClosureLoc6 p))) (g.map (algebraMap (ZMod p) (AlgClosureLoc6 p))) = natDegDef_16 f g := by
  simp only [natDegDef_16, Polynomial.natDegree_map]

theorem core_arithmetic_eq_zero_lem_918 (a b : ZMod p) :
    artin_galois_eq_lem_56 (algebraMap (ZMod p) (AlgClosureLoc6 p) a) (algebraMap (ZMod p) (AlgClosureLoc6 p) b) = linear_recurrence_le_lem (K := AlgClosureLoc6 p) p (artin_galois_eq_lem_56 a b) := by
  unfold artin_galois_eq_lem_56
  by_cases ha : a = 0
  · simp [ha, linear_recurrence_le_lem]
  · have ha' : algebraMap (ZMod p) (AlgClosureLoc6 p) a ≠ 0 := (_root_.map_ne_zero _).mpr ha
    simp [ha, ha', linear_recurrence_le_lem, map_div₀]

theorem core_arithmetic_eq_lem_6088 : linear_recurrence_le_lem (K := AlgClosureLoc6 p) p (OnePoint.infty : OnePoint (ZMod p)) = OnePoint.infty := by
  simp [linear_recurrence_le_lem]

theorem zmod_eq_lem_334 (v : ZMod p) :
    linear_recurrence_le_lem (K := AlgClosureLoc6 p) p (v : OnePoint (ZMod p)) = ((algebraMap (ZMod p) (AlgClosureLoc6 p) v : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p)) := by
  simp [linear_recurrence_le_lem]

theorem combinatorics_graph_prop_of_zmod_lem_48 (f g : (ZMod p)[X]) (x : OnePoint (ZMod p)) :
    zmodZmodDef_8 f g (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p x) = linear_recurrence_le_lem (K := AlgClosureLoc6 p) p (coeffDef_78 f g x) := by
  unfold zmodZmodDef_8 zmodZmodDef_90
  cases x with
  | infty =>
    rw [core_arithmetic_eq_lem_6088]
    simp only [coeffDef_78, OnePoint.elim_infty, zmod_eq_lem_762, Polynomial.coeff_map]
    exact core_arithmetic_eq_zero_lem_918 _ _
  | coe v =>
    rw [zmod_eq_lem_334]
    simp only [coeffDef_78, OnePoint.elim_some, Polynomial.eval_map, Polynomial.eval₂_at_apply]
    exact core_arithmetic_eq_zero_lem_918 _ _

theorem combinatorics_graph_prop_of_zmod_lem_30 (f g : (ZMod p)[X]) (x : OnePoint (ZMod p)) :
    convexMeasureDef_430 (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p x) (f.map (algebraMap (ZMod p) (AlgClosureLoc6 p))) (g.map (algebraMap (ZMod p) (AlgClosureLoc6 p))) =
      (convexMeasureDef_430 x f g).map (algebraMap (ZMod p) (AlgClosureLoc6 p)) := by
  cases x with
  | infty =>
    rw [core_arithmetic_eq_lem_6088]
    simp only [convexMeasureDef_430, OnePoint.elim_infty]
  | coe v =>
    rw [zmod_eq_lem_334]
    simp only [convexMeasureDef_430, OnePoint.elim_some, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C]

theorem combinatorics_graph_prop_of_zmod_lem_12 (D : ℕ) (q : (ZMod p)[X]) (x : OnePoint (ZMod p)) :
    valPrimeSpectrumDef_6 (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p x) D (q.map (algebraMap (ZMod p) (AlgClosureLoc6 p))) = valPrimeSpectrumDef_6 x D q := by
  cases x with
  | infty =>
    rw [core_arithmetic_eq_lem_6088]
    simp only [valPrimeSpectrumDef_6, OnePoint.elim_infty, Polynomial.natDegree_map]
  | coe v =>
    rw [zmod_eq_lem_334]
    simp only [valPrimeSpectrumDef_6, OnePoint.elim_some]
    exact (Polynomial.eq_rootMultiplicity_map (algebraMap (ZMod p) (AlgClosureLoc6 p)).injective v).symm

theorem combinatorics_graph_prop_of_zmod_lem_46 (f g : (ZMod p)[X]) (x : OnePoint (ZMod p)) (hx : coeffDef_78 f g x = x) :
    zmodZmodDef_8 f g (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p x) = linear_recurrence_le_lem (K := AlgClosureLoc6 p) p x ∧
      IsZmodExistsPred14 f g (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p x) = valPrimeSpectrumDef_6 x (natDegDef_16 f g) (convexMeasureDef_430 x f g) := by
  have h1 := combinatorics_graph_prop_of_zmod_lem_48 f g x
  rw [hx] at h1
  refine ⟨h1, ?_⟩
  unfold IsZmodExistsPred14
  rw [h1]
  exact (congrArg (valPrimeSpectrumDef_6 (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p x) (natDegDef_16 f g)) (combinatorics_graph_prop_of_zmod_lem_30 f g x)).trans (combinatorics_graph_prop_of_zmod_lem_12 _ _ x)

end Closure

section Identity

variable {k : Type} [Field k]

theorem combinatorics_graph_eq_lem_776 : natDegDef_16 (1 : k[X]) X = 1 := by
  simp [natDegDef_16]

theorem poly_coeff_abs_eq_lem_2 (x : OnePoint k) : coeffDef_78 (1 : k[X]) X x = x := by
  cases x with
  | infty => simp [coeffDef_78, combinatorics_graph_eq_lem_776, artin_galois_eq_lem_56, Polynomial.coeff_one]
  | coe v => simp [coeffDef_78, artin_galois_eq_lem_56]

theorem poly_prime_inj_eq_lem (x : OnePoint k) : valPrimeSpectrumDef_6 x 1 (convexMeasureDef_430 x (1 : k[X]) X) = 1 := by
  cases x with
  | infty => simp [valPrimeSpectrumDef_6, convexMeasureDef_430]
  | coe v => simp [valPrimeSpectrumDef_6, convexMeasureDef_430, Polynomial.rootMultiplicity_X_sub_C_self]

end Identity

section CombinatoricsGraphNs822

variable {p : ℕ} [Fact p.Prime]

theorem zmod_ne_zero_of_inj_lem : Function.Injective fun v : Fin 3 => Node2.IsSubmoduleIffPred p (polynomial_rings_dvd_of_mvpoly_poly_lem v) := by
  intro i j h
  have h1 : (1 : ZMod p) ≠ 0 := one_ne_zero
  fin_cases i <;> fin_cases j <;> simp [Node2.IsSubmoduleIffPred, polynomial_rings_dvd_of_mvpoly_poly_lem] at h ⊢
  all_goals first | exact h1 (by linear_combination h) | exact h1 (by linear_combination -h)

theorem convex_measure_eq_lem_914 (v : Fin 3) : zmodDef_330 p (Node2.IsSubmoduleIffPred p (polynomial_rings_dvd_of_mvpoly_poly_lem v)) = v := by
  have hinj := zmod_ne_zero_of_inj_lem (p := p)
  unfold zmodDef_330
  split_ifs with h0 h1
  · exact (hinj h0).symm
  · exact (hinj h1).symm
  · fin_cases v
    · exact absurd rfl h0
    · exact absurd rfl h1
    · rfl

theorem sum_mem_lem_2020 {β : Type*} [AddCommMonoid β] (f : Fin 3 → β) :
    ∑ x ∈ zmodDef_308 p, f (zmodDef_330 p x) = ∑ v, f v := by
  classical
  unfold zmodDef_308
  rw [Finset.sum_image (fun a _ b _ h => zmod_ne_zero_of_inj_lem h)]
  exact Finset.sum_congr rfl fun v _ => by rw [convex_measure_eq_lem_914]

theorem card_zmod_mem_lem_8 : (zmodDef_308 p).card = 3 := by
  classical
  unfold zmodDef_308
  rw [Finset.card_image_of_injective _ zmod_ne_zero_of_inj_lem]
  simp

theorem convex_measure_eq_of_zmod_lem_8 {x : OnePoint (ZMod p)} (hx : x ∈ zmodDef_308 p) : Node2.IsSubmoduleIffPred p (polynomial_rings_dvd_of_mvpoly_poly_lem (zmodDef_330 p x)) = x := by
  classical
  unfold zmodDef_308 at hx
  obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hx
  rw [convex_measure_eq_lem_914]

theorem zmod_exists_lem_70 (v : Fin 3) : Node2.IsSubmoduleIffPred p (polynomial_rings_dvd_of_mvpoly_poly_lem v) ∈ zmodDef_308 p := by
  classical
  unfold zmodDef_308
  exact Finset.mem_image.2 ⟨v, Finset.mem_univ _, rfl⟩

theorem matrix_linear_eq_of_zmod_lem_102 (x : OnePoint (ZMod p)) : ∃ t : Node2, Node2.IsSubmoduleIffPred p t = x := by
  cases x with
  | infty => exact ⟨none, rfl⟩
  | coe k =>
    refine ⟨some ((k.val : ℕ) : ℤ), ?_⟩
    show ((((k.val : ℕ) : ℤ) : ZMod p) : OnePoint (ZMod p)) = (k : OnePoint (ZMod p))
    simp

end CombinatoricsGraphNs822

end ArtinDedekindLSeries.Filter.ConvexMeasureNs198.ArtinGaloisNs2108
