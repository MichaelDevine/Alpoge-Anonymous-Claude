module
public import Proofs.CombinatoricsGraph.AbelianHeightsMatrix596
import Proofs.CombinatoricsGraph.AbelianHeightsCombinatoricsGraphNe

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix Complex

variable {g : ℕ}

open scoped ContDiff
open Arithmetic2.PolynomialRingsNs260 TopologicalSpace

abbrev combinatoricsGraphDef_252 (g : ℕ) := matrixDef_596 g ⊕ Option (Fin g)

def absDef_116 (g : ℕ) : Opens (combinatoricsGraphDef_252 g → ℂ) :=
  ⟨{x | (fun s => x (.inl s)) ∈ absDef_104 g},
    (absDef_104 g).isOpen.preimage (f := fun (x : combinatoricsGraphDef_252 g → ℂ) s => x (.inl s)) (by fun_prop)⟩

abbrev combinatoricsGraphDef_514 (g : ℕ) := MatrixLinearNs2920 (absDef_116 g)

instance : IsDomain (combinatoricsGraphDef_514 g) := by
  refine MatrixLinearNs2920.matrix_linear_prop_of_convex_lem (fun x hx y hy a b ha hb hab => convex_matrix_abs_prop_lem hx hy ha hb hab) ?_
  obtain ⟨t, ht⟩ := abs_eq_lem_376 (g := g)
  exact ⟨Sum.elim (fun o => o.elim 0 t) 0, ht⟩

def combinatoricsGraphDef_602 (g : ℕ) : combinatoricsGraphDef_64 g →ₐ[ℂ] combinatoricsGraphDef_514 g :=
  MatrixLinearNs2920.matrixLinearDef_40 (fun x s => x (.inl s)) (by fun_prop) fun _ hx => hx

theorem combinatorics_graph_eq_lem_2726 (s : Multiset (Fin g)) (M : ℕ) (c : CoreArithmeticNs3768 g M) (r : ℂ) :
    ContDiffOn ℂ ∞ (fun x : combinatoricsGraphDef_252 g → ℂ =>
      matrixDef_900 s M (matrixDef_182 fun t => x (.inl t)) (r • fun j => x (.inr (some j))) c) (absDef_116 g) := by
  have hf : ContDiff ℂ ∞ (fun x : combinatoricsGraphDef_252 g → ℂ =>
      ((fun p => x (.inl (some p))), fun j => (r • fun j => x (.inr (some j))) j + ((c.2 j : ℕ) : ℂ) / M)) := by
    fun_prop
  have hm : Set.MapsTo (fun x : combinatoricsGraphDef_252 g → ℂ =>
      ((fun p => x (.inl (some p))), fun j => (r • fun j => x (.inr (some j))) j + ((c.2 j : ℕ) : ℂ) / M))
      (absDef_116 g) {x | Siegel (IsMatrixSumLePred2 x.1)} := fun x hx => hx
  exact ((abs_eq_lem_644 s fun j => ((c.1 j : ℕ) : ℝ) / M).comp hf.contDiffOn hm).congr fun x _ => rfl

def combinatoricsGraphDef_156 (g : ℕ) : combinatoricsGraphDef_514 g := MatrixLinearNs2920.matrixLinearDef_578 (fun x => x (.inr none)) (by fun_prop)

def combinatoricsGraphDef_94 (s : Multiset (Fin g)) (M : ℕ) (r : ℂ) (c : CoreArithmeticNs3768 g M) : combinatoricsGraphDef_514 g :=
  MatrixLinearNs2920.matrixLinearDef_578 _ (combinatorics_graph_eq_lem_2726 s M c r)

def combinatoricsGraphDef_348 (M : ℕ) (c : CoreArithmeticNs3768 g M) : combinatoricsGraphDef_514 g := combinatoricsGraphDef_156 g * combinatoricsGraphDef_94 0 M 1 c

def combinatoricsGraphDef_480 (j : Fin g) : Derivation ℂ (combinatoricsGraphDef_514 g) (combinatoricsGraphDef_514 g) :=
  (2 * Real.pi * I : ℂ)⁻¹ • MatrixLinearNs2920.matrixLinearDef_750 (absDef_116 g) (Pi.single (.inr (some j)) 1)

def combinatoricsGraphDef_398 (t : matrixDef_596 g) : Derivation ℂ (combinatoricsGraphDef_514 g) (combinatoricsGraphDef_514 g) :=
  MatrixLinearNs2920.matrixLinearDef_750 (absDef_116 g) (Pi.single (.inl t) 1)

private theorem combinatorics_graph_eq_lem_3282 (x : combinatoricsGraphDef_252 g → ℂ) (u : ℂ) (t : matrixDef_596 g) :
    (fun s => (x + u • Pi.single (.inl t) 1 : combinatoricsGraphDef_252 g → ℂ) (.inl s)) =
      (fun s => x (.inl s)) + u • Pi.single t 1 := by
  funext s
  simp [Pi.single_apply]

private theorem combinatorics_graph_eq_lem_1650 (x : combinatoricsGraphDef_252 g → ℂ) (u : ℂ) (o : Option (Fin g)) :
    (fun s => (x + u • Pi.single (.inr o) 1 : combinatoricsGraphDef_252 g → ℂ) (.inl s)) = fun s => x (.inl s) := by
  funext s
  simp

private theorem combinatorics_graph_eq_lem_5300 (y : matrixDef_596 g → ℂ) (t : ℂ) (p : matrixDef_580 g) :
    matrixDef_182 (y + t • Pi.single (some p) 1) = matrixDef_182 y + t • matrixDef_632 p := by
  simp only [matrixDef_182, IsMatrixSumLePred2, Pi.add_apply, Pi.smul_apply, add_smul, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single p]
  · simp
  · intro q _ hq
    simp [hq]
  · simp

private theorem combinatorics_graph_eq_zero_lem_568 (v : combinatoricsGraphDef_252 g → ℂ) (f : combinatoricsGraphDef_514 g)
    {F : (combinatoricsGraphDef_252 g → ℂ) → ℂ}
    (h : ∀ x : absDef_116 g, f.1 x = F x) (hF : ∀ x (t : ℂ), F (x + t • v) = F x) :
    MatrixLinearNs2920.matrixLinearDef_750 (absDef_116 g) v f = 0 := by
  refine Subtype.ext (funext fun x => ?_)
  refine MatrixLinearNs2920.matrix_linear_eq_of_has_deriv_lem_2 _ _ h x ?_
  simp only [hF]
  exact hasDerivAt_const _ _

private theorem combinatorics_graph_eq_lem_3550 (F : combinatoricsGraphDef_64 g) (x : absDef_116 g) :
    (combinatoricsGraphDef_602 g F).1 x = MatrixLinearNs2920.extend_2 F fun s => x.1 (.inl s) :=
  (MatrixLinearNs2920.matrix_linear_eq_lem_10724 F ⟨fun s => x.1 (.inl s), x.2⟩).symm

theorem inj_eq_zero_lem_2 : Function.Injective (combinatoricsGraphDef_602 g) := by
  intro F G h
  refine Subtype.ext (funext fun y => ?_)
  exact congrArg (fun f : combinatoricsGraphDef_514 g => f.1 ⟨Sum.elim y.1 0, y.2⟩) h

theorem combinatorics_graph_eq_zero_lem_156 (j : Fin g) (F : combinatoricsGraphDef_64 g) : combinatoricsGraphDef_480 j (combinatoricsGraphDef_602 g F) = 0 := by
  rw [combinatoricsGraphDef_480, Derivation.smul_apply, combinatorics_graph_eq_zero_lem_568 _ _
    (F := fun y => MatrixLinearNs2920.extend_2 F fun s => y (.inl s)) (combinatorics_graph_eq_lem_3550 F)
    fun x t => by rw [combinatorics_graph_eq_lem_1650], smul_zero]

theorem combinatorics_graph_eq_lem_3006 (t : matrixDef_596 g) (F : combinatoricsGraphDef_64 g) :
    combinatoricsGraphDef_398 t (combinatoricsGraphDef_602 g F) =
      combinatoricsGraphDef_602 g (MatrixLinearNs2920.matrixLinearDef_750 (absDef_104 g) (Pi.single t 1) F) := by
  refine Subtype.ext (funext fun x => ?_)
  have hx : (fun s => x.1 (.inl s)) ∈ absDef_104 g := x.2
  refine MatrixLinearNs2920.matrix_linear_eq_of_has_deriv_lem_2 _ _
    (F := fun y => MatrixLinearNs2920.extend_2 F fun s => y (.inl s)) (combinatorics_graph_eq_lem_3550 F) x ?_
  have hl : HasDerivAt (fun u : ℂ => (fun s => x.1 (.inl s)) + u • (Pi.single t 1 : matrixDef_596 g → ℂ))
      (Pi.single t 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const (Pi.single t 1 : matrixDef_596 g → ℂ)).const_add
      (fun s => x.1 (.inl s))
  have hF : HasFDerivAt (MatrixLinearNs2920.extend_2 F) (fderiv ℂ (MatrixLinearNs2920.extend_2 F) fun s => x.1 (.inl s))
      ((fun s => x.1 (.inl s)) + (0 : ℂ) • (Pi.single t 1 : matrixDef_596 g → ℂ)) := by
    simpa using (MatrixLinearNs2920.diff_prop_lem_32 F hx).hasFDerivAt
  simp only [combinatorics_graph_eq_lem_3282]
  exact hF.comp_hasDerivAt (0 : ℂ) hl

theorem combinatorics_graph_eq_zero_lem_430 (j : Fin g) : combinatoricsGraphDef_480 j (combinatoricsGraphDef_156 g) = 0 := by
  rw [combinatoricsGraphDef_480, Derivation.smul_apply, combinatorics_graph_eq_zero_lem_568 _ _ (F := fun x => x (.inr none))
    (fun _ => rfl) fun x t => by simp, smul_zero]

theorem combinatorics_graph_eq_zero_lem_368 (t : matrixDef_596 g) : combinatoricsGraphDef_398 t (combinatoricsGraphDef_156 g) = 0 := by
  exact combinatorics_graph_eq_zero_lem_568 _ _ (F := fun x => x (.inr none)) (fun _ => rfl) fun x t => by simp

theorem combinatorics_graph_eq_lem_4576 (j : Fin g) (s : Multiset (Fin g)) (M : ℕ) (c : CoreArithmeticNs3768 g M) :
    combinatoricsGraphDef_480 j (combinatoricsGraphDef_94 s M 1 c) = combinatoricsGraphDef_94 (j ::ₘ s) M 1 c := by
  refine Subtype.ext (funext fun x => ?_)
  have hx : Siegel (matrixDef_182 fun t => x.1 (.inl t)) := x.2
  have hD : (MatrixLinearNs2920.matrixLinearDef_750 (absDef_116 g) (Pi.single (.inr (some j)) 1) (combinatoricsGraphDef_94 s M 1 c)).1 x =
      2 * Real.pi * I * (combinatoricsGraphDef_94 (j ::ₘ s) M 1 c).1 x := by
    refine MatrixLinearNs2920.matrix_linear_eq_of_has_deriv_lem_2 _ _ (F := fun y =>
      matrixDef_900 s M (matrixDef_182 fun t => y (.inl t)) ((1 : ℂ) • fun i => y (.inr (some i))) c) (fun _ => rfl) x ?_
    have h := has_deriv_sum_eq_of_matrix_lem_4 s hx (fun i => ((c.1 i : ℕ) : ℝ) / M)
      (fun i => ((1 : ℂ) • fun i => x.1 (.inr (some i))) i + ((c.2 i : ℕ) : ℂ) / M) (Pi.single j 1) 0
    simp only [zero_smul, add_zero] at h
    simp only [matrixDef_900, combinatorics_graph_eq_lem_1650]
    convert h using 1
    · funext u
      congr 1
      funext i
      simp [Pi.single_apply]
      ring
    · simp [Pi.single_apply, matrixDef_900, combinatoricsGraphDef_94, MatrixLinearNs2920.matrixLinearDef_578]
  show (2 * Real.pi * I : ℂ)⁻¹ *
    (MatrixLinearNs2920.matrixLinearDef_750 (absDef_116 g) (Pi.single (.inr (some j)) 1) (combinatoricsGraphDef_94 s M 1 c)).1 x = _
  rw [hD, ← mul_assoc, inv_mul_cancel₀ Complex.two_pi_I_ne_zero, one_mul]

theorem combinatorics_graph_eq_zero_lem_264 (s : Multiset (Fin g)) (M : ℕ) (c : CoreArithmeticNs3768 g M) :
    combinatoricsGraphDef_398 none (combinatoricsGraphDef_94 s M 1 c) = 0 := by
  refine combinatorics_graph_eq_zero_lem_568 _ _ (F := fun y =>
    matrixDef_900 s M (matrixDef_182 fun t => y (.inl t)) ((1 : ℂ) • fun i => y (.inr (some i))) c) (fun _ => rfl) ?_
  intro x t
  simp only [combinatorics_graph_eq_lem_3282]
  simp [matrixDef_182]

theorem combinatorics_graph_eq_lem_2952 (p : matrixDef_580 g) (s : Multiset (Fin g)) (M : ℕ)
    (c : CoreArithmeticNs3768 g M) : combinatoricsGraphDef_398 (some p) (combinatoricsGraphDef_94 s M 1 c) =
      (2 * Real.pi * I : ℂ) • combinatoricsGraphDef_94 (p.1.1 ::ₘ p.1.2 ::ₘ s) M 1 c := by
  refine Subtype.ext (funext fun x => ?_)
  have hx : Siegel (matrixDef_182 fun t => x.1 (.inl t)) := x.2
  refine MatrixLinearNs2920.matrix_linear_eq_of_has_deriv_lem_2 _ _ (F := fun y =>
    matrixDef_900 s M (matrixDef_182 fun t => y (.inl t)) ((1 : ℂ) • fun i => y (.inr (some i))) c) (fun _ => rfl) x ?_
  have h := has_deriv_eq_of_matrix_lem_2 s hx (fun i => ((c.1 i : ℕ) : ℝ) / M)
    (fun i => ((1 : ℂ) • fun i => x.1 (.inr (some i))) i + ((c.2 i : ℕ) : ℂ) / M) p
  simp only [matrixDef_900, combinatorics_graph_eq_lem_3282, combinatorics_graph_eq_lem_5300]
  convert h using 1
  · funext u
    congr 1
    funext i
    simp
  · rfl

theorem combinatorics_graph_eq_lem_1666 (s : Multiset (Fin g)) (M : ℕ) (c : CoreArithmeticNs3768 g M) :
    combinatoricsGraphDef_94 s M 0 c = combinatoricsGraphDef_602 g (combinatoricsGraphDef_456 s M c) := by
  refine Subtype.ext (funext fun x => ?_)
  show matrixDef_900 s M _ ((0 : ℂ) • fun j => x.1 (.inr (some j))) c = matrixDef_900 s M _ 0 c
  rw [zero_smul]

theorem combinatorics_graph_ne_zero_lem_462 (M : ℕ) (c : CoreArithmeticNs3768 g M) : combinatoricsGraphDef_348 M c ≠ 0 := by
  obtain ⟨t, ht⟩ := abs_eq_lem_376 (g := g)
  have hτ : Siegel (IsMatrixSumLePred2 t) := ht
  obtain ⟨z₀, hz₀⟩ := combinatorics_graph_ne_zero_of_matrix_lem_2 hτ
  have key := combinatorics_graph_eq_of_matrix_lem_50 hτ.1 0 (fun j => ((c.1 j : ℕ) : ℝ) / M)
    (z₀ - IsMatrixSumLePred2 t *ᵥ fun j => (((c.1 j : ℕ) : ℝ) / M : ℝ))
  rw [zero_add, sub_add_cancel] at key
  set w : Fin g → ℂ := z₀ - (IsMatrixSumLePred2 t *ᵥ fun j => (((c.1 j : ℕ) : ℝ) / M : ℝ)) -
    fun j => ((c.2 j : ℕ) : ℂ) / M with hw
  have hx : (Sum.elim (fun o => o.elim 1 t) fun o => o.elim 1 w : combinatoricsGraphDef_252 g → ℂ) ∈ absDef_116 g := hτ
  intro h
  have h1 := congrArg (fun f : combinatoricsGraphDef_514 g => f.1 ⟨_, hx⟩) h
  have zmodDef_48 : (combinatoricsGraphDef_348 M c).1 ⟨_, hx⟩ = matrixSumMatrixDef_30 0 (IsMatrixSumLePred2 t) (fun j => ((c.1 j : ℕ) : ℝ) / M)
      (z₀ - IsMatrixSumLePred2 t *ᵥ fun j => (((c.1 j : ℕ) : ℝ) / M : ℝ)) := by
    show 1 * matrixDef_900 0 M _ ((1 : ℂ) • w) c = _
    rw [one_mul, one_smul, matrixDef_900]
    congr 1
    funext j
    simp [hw]
  have coeff_ne_zero_of_val_lem : (combinatoricsGraphDef_348 M c).1 ⟨_, hx⟩ ≠ 0 := by
    rw [zmodDef_48, key]
    exact mul_ne_zero (Complex.exp_ne_zero _) hz₀
  exact coeff_ne_zero_of_val_lem h1

end Arithmetic2.AbelianHeights
