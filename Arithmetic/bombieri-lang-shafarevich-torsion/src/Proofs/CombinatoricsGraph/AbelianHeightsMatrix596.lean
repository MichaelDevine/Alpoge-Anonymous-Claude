module
public import Proofs.MatrixLinear.AbelianHeightsMatrixSumLe
public import Proofs.MatrixLinear.PolynomialRingsNs260MatrixLinearNs2920

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix Complex

variable {g : ℕ}

open scoped ContDiff
open Arithmetic2.PolynomialRingsNs260 TopologicalSpace

abbrev matrixDef_596 (g : ℕ) := Option (matrixDef_580 g)

def matrixDef_182 (x : matrixDef_596 g → ℂ) : Matrix (Fin g) (Fin g) ℂ := IsMatrixSumLePred2 fun p => x (some p)

def absDef_104 (g : ℕ) : Opens (matrixDef_596 g → ℂ) :=
  ⟨{x | Siegel (matrixDef_182 x)},
    abs_eq_lem_1212.preimage (f := fun (x : matrixDef_596 g → ℂ) p => x (some p)) (by fun_prop)⟩

abbrev combinatoricsGraphDef_64 (g : ℕ) := MatrixLinearNs2920 (absDef_104 g)

instance : IsDomain (combinatoricsGraphDef_64 g) := by
  refine MatrixLinearNs2920.matrix_linear_prop_of_convex_lem (fun x hx y hy a b ha hb hab => convex_matrix_abs_prop_lem hx hy ha hb hab) ?_
  obtain ⟨t, ht⟩ := abs_eq_lem_376 (g := g)
  exact ⟨fun o => o.elim 0 t, ht⟩

theorem combinatorics_graph_eq_of_matrix_lem_146 {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ) (κ : ℂ) :
    ∃ x : absDef_104 g, matrixDef_182 x.1 = τ ∧ x.1 none = κ := by
  obtain ⟨t, ht⟩ := inj_abs_exists_of_matrix_lem hτ.1
  have hx : Siegel (matrixDef_182 fun o => o.elim κ t) := by
    change Siegel (IsMatrixSumLePred2 t)
    rw [ht]
    exact hτ
  exact ⟨⟨fun o => o.elim κ t, hx⟩, ht, rfl⟩

theorem combinatorics_graph_eq_lem_3144 (s : Multiset (Fin g)) (M : ℕ) (c : CoreArithmeticNs3768 g M) :
    ContDiffOn ℂ ∞ (fun x : matrixDef_596 g → ℂ => matrixDef_900 s M (matrixDef_182 x) 0 c) (absDef_104 g) := by
  have hf : ContDiff ℂ ∞ (fun x : matrixDef_596 g → ℂ =>
      ((fun p => x (some p)), fun j => (0 : Fin g → ℂ) j + ((c.2 j : ℕ) : ℂ) / M)) := by
    fun_prop
  have hm : Set.MapsTo (fun x : matrixDef_596 g → ℂ =>
      ((fun p => x (some p)), fun j => (0 : Fin g → ℂ) j + ((c.2 j : ℕ) : ℂ) / M)) (absDef_104 g)
      {x | Siegel (IsMatrixSumLePred2 x.1)} := fun x hx => hx
  have h := (abs_eq_lem_644 s fun j => ((c.1 j : ℕ) : ℝ) / M).comp hf.contDiffOn hm
  refine h.congr fun x _ => ?_
  simp only [Function.comp_apply, matrixDef_900, matrixDef_182]

def combinatoricsGraphDef_670 (g : ℕ) : combinatoricsGraphDef_64 g := MatrixLinearNs2920.matrixLinearDef_578 (fun x => x none) (by fun_prop)

def combinatoricsGraphDef_456 (s : Multiset (Fin g)) (M : ℕ) (c : CoreArithmeticNs3768 g M) : combinatoricsGraphDef_64 g :=
  MatrixLinearNs2920.matrixLinearDef_578 _ (combinatorics_graph_eq_lem_3144 s M c)

def matrixSumMatrixDef_10 (M : ℕ) (c : CoreArithmeticNs3768 g M) : combinatoricsGraphDef_64 g := combinatoricsGraphDef_670 g * combinatoricsGraphDef_456 0 M c

def matrixDetMatrixDef_14 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (E : Fin g → CoreArithmeticNs3768 g M) : ℂ :=
  (Matrix.of fun i j => matrixDef_900 {j} M τ 0 (E i)).det

def matrixDetDef_70 (M : ℕ) (E : Fin g → CoreArithmeticNs3768 g M) : combinatoricsGraphDef_64 g :=
  combinatoricsGraphDef_670 g ^ (g + 2) * (Matrix.of fun i j => combinatoricsGraphDef_456 {j} M (E i)).det

def cardDef_72 (F : matrixDef_596 g → combinatoricsGraphDef_64 g) : combinatoricsGraphDef_64 g :=
  ((2 * Real.pi * I) ^ Fintype.card (matrixDef_580 g))⁻¹ • (combinatoricsGraphDef_670 g ^ (2 * g + 3) * MatrixLinearNs2920.matrixDetDerivDef F)

def combinatoricsGraphDef_520 (M : ℕ) (f : Frame g M) : combinatoricsGraphDef_64 g := cardDef_72 fun s => matrixSumMatrixDef_10 M (f s)

def WittSubspaceNs1122 (d : ℕ) (F : combinatoricsGraphDef_64 g) : Prop :=
  ∃ f : Matrix (Fin g) (Fin g) ℂ → ℂ, ∀ x : absDef_104 g, F.1 x = x.1 none ^ d * f (matrixDef_182 x.1)

private theorem det_eq_of_matrix_lem_142 {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n (combinatoricsGraphDef_64 g)) (x : absDef_104 g) :
    A.det.1 x = (A.map fun F => F.1 x).det :=
  RingHom.map_det (MatrixLinearNs2920.value_2 x).toRingHom A

private theorem card_eq_lem_556 (g : ℕ) : Fintype.card (matrixDef_580 g) = g * (g + 1) / 2 := by
  rw [← Fintype.card_congr (Sym2.sortEquiv (α := Fin g)), Sym2.card, Fintype.card_fin, Nat.choose_two_right,
    Nat.add_sub_cancel, mul_comm]

private theorem combinatorics_graph_eq_lem_762 (x : matrixDef_596 g → ℂ) (t : ℂ) (p : matrixDef_580 g) :
    matrixDef_182 (x + t • Pi.single (some p) 1) = matrixDef_182 x + t • matrixDef_632 p := by
  simp only [matrixDef_182, IsMatrixSumLePred2, Pi.add_apply, Pi.smul_apply, add_smul, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single p]
  · simp
  · intro q _ hq
    simp [hq]
  · simp

theorem combinatorics_graph_eq_lem_210 (M : ℕ) (c : CoreArithmeticNs3768 g M) (x : absDef_104 g) :
    (matrixSumMatrixDef_10 M c).1 x = x.1 none * matrixDef_668 M (matrixDef_182 x.1) c := by
  rw [matrixDef_668, combinatorics_graph_eq_of_matrix_lem_98]
  rfl

theorem combinatorics_graph_eq_lem_3500 (M : ℕ) (E : Fin g → CoreArithmeticNs3768 g M) (x : absDef_104 g) :
    (matrixDetDef_70 M E).1 x = x.1 none ^ (g + 2) * matrixDetMatrixDef_14 M (matrixDef_182 x.1) E := by
  have core_arithmetic_eq_lem_15176 : ∀ F : combinatoricsGraphDef_64 g, F.1 x = MatrixLinearNs2920.value_2 x F := fun _ => rfl
  rw [core_arithmetic_eq_lem_15176, matrixDetDef_70, map_mul, map_pow, AlgHom.map_det]
  rfl

theorem combinatorics_graph_eq_zero_lem_424 (s : Multiset (Fin g)) (M : ℕ) (c : CoreArithmeticNs3768 g M) :
    MatrixLinearNs2920.matrixLinearDef_750 (absDef_104 g) (Pi.single none 1) (combinatoricsGraphDef_456 s M c) = 0 := by
  refine Subtype.ext (funext fun x => ?_)
  refine MatrixLinearNs2920.matrix_linear_eq_of_has_deriv_lem_2 _ _
    (F := fun y => matrixDef_900 s M (matrixDef_182 y) 0 c) (fun _ => rfl) x ?_
  have h : (fun t : ℂ => matrixDef_900 s M (matrixDef_182 (x.1 + t • Pi.single none 1)) 0 c) =
      fun _ => matrixDef_900 s M (matrixDef_182 x.1) 0 c := by
    funext t
    simp [matrixDef_182]
  exact h ▸ hasDerivAt_const _ _

theorem combinatorics_graph_eq_lem_2270 (s : Multiset (Fin g)) (M : ℕ) (c : CoreArithmeticNs3768 g M) (p : matrixDef_580 g) :
    MatrixLinearNs2920.matrixLinearDef_750 (absDef_104 g) (Pi.single (some p) 1) (combinatoricsGraphDef_456 s M c) =
      (2 * Real.pi * I : ℂ) • combinatoricsGraphDef_456 (p.1.1 ::ₘ p.1.2 ::ₘ s) M c := by
  refine Subtype.ext (funext fun x => ?_)
  refine MatrixLinearNs2920.matrix_linear_eq_of_has_deriv_lem_2 _ _
    (F := fun y => matrixDef_900 s M (matrixDef_182 y) 0 c) (fun _ => rfl) x ?_
  have hx : Siegel (matrixDef_182 x.1) := x.2
  have h := has_deriv_eq_of_matrix_lem_2 s hx (fun j => ((c.1 j : ℕ) : ℝ) / M)
    (fun j => (0 : Fin g → ℂ) j + ((c.2 j : ℕ) : ℂ) / M) p
  simp only [combinatorics_graph_eq_lem_762]
  exact h

theorem combinatorics_graph_eq_lem_1608 (t : matrixDef_596 g) :
    MatrixLinearNs2920.matrixLinearDef_750 (absDef_104 g) (Pi.single t 1) (combinatoricsGraphDef_670 g) = if t = none then 1 else 0 := by
  refine Subtype.ext (funext fun x => ?_)
  refine MatrixLinearNs2920.matrix_linear_eq_of_has_deriv_lem_2 _ _ (F := fun y => y none) (fun _ => rfl) x ?_
  have h := ((hasDerivAt_id (0 : ℂ)).mul_const ((Pi.single t 1 : matrixDef_596 g → ℂ) none)).const_add (x.1 none)
  rw [one_mul] at h
  show HasDerivAt (fun s : ℂ => x.1 none + id s * (Pi.single t 1 : matrixDef_596 g → ℂ) none) _ 0
  convert h using 1
  split_ifs with ht
  · subst ht
    rw [Pi.single_eq_same]
    rfl
  · rw [Pi.single_apply, ite_eq_right (Ne.symm ht)]
    rfl

private theorem combinatorics_graph_eq_lem_6210 (M : ℕ) (c : CoreArithmeticNs3768 g M) (t : matrixDef_596 g) (x : absDef_104 g) :
    (MatrixLinearNs2920.matrixLinearDef_750 (absDef_104 g) (Pi.single t 1) (matrixSumMatrixDef_10 M c)).1 x =
      (t.elim 1 fun _ => x.1 none * (2 * Real.pi * I)) *
        t.elim (matrixDef_668 M (matrixDef_182 x.1) c) fun p => matrixDef_464 M (matrixDef_182 x.1) c p := by
  have hx : Siegel (matrixDef_182 x.1) := x.2
  rw [matrixSumMatrixDef_10, Derivation.leibniz, combinatorics_graph_eq_lem_1608]
  cases t with
  | none =>
    rw [combinatorics_graph_eq_zero_lem_424, ite_eq_left rfl, smul_zero, zero_add, smul_eq_mul, mul_one]
    show _ = 1 * matrixDef_668 M (matrixDef_182 x.1) c
    rw [one_mul, matrixDef_668, combinatorics_graph_eq_of_matrix_lem_98]
    rfl
  | some p =>
    rw [combinatorics_graph_eq_lem_2270, ite_eq_right (Option.some_ne_none p), smul_zero, add_zero]
    show _ = x.1 none * (2 * Real.pi * I) * matrixDef_464 M (matrixDef_182 x.1) c p
    rw [combinatorics_graph_eq_of_matrix_lem_6 M hx c p]
    show x.1 none * ((2 * Real.pi * I) * matrixDef_900 (p.1.1 ::ₘ p.1.2 ::ₘ 0) M (matrixDef_182 x.1) 0 c) = _
    exact (mul_assoc _ _ _).symm

theorem combinatorics_graph_eq_lem_4014 (M : ℕ) (f : Frame g M) (x : absDef_104 g) :
    (combinatoricsGraphDef_520 M f).1 x = x.1 none ^ abelianHeightsDef_282 g * matrixDetMatrixDef_8 M (matrixDef_182 x.1) f := by
  have matrix_eq_zero_lem_168 : (MatrixLinearNs2920.matrixDetDerivDef fun s => matrixSumMatrixDef_10 M (f s)).1 x =
      (x.1 none * (2 * Real.pi * I)) ^ Fintype.card (matrixDef_580 g) * matrixDetMatrixDef_8 M (matrixDef_182 x.1) f := by
    rw [MatrixLinearNs2920.matrixDetDerivDef, det_eq_of_matrix_lem_142]
    have hA : (Matrix.of fun s t : matrixDef_596 g =>
        MatrixLinearNs2920.matrixLinearDef_750 (absDef_104 g) (Pi.single t 1) (matrixSumMatrixDef_10 M (f s))).map (fun F => F.1 x) =
        Matrix.of fun s t => (fun t : matrixDef_596 g => t.elim 1 fun _ => x.1 none * (2 * Real.pi * I)) t *
          (Matrix.of fun s t : matrixDef_596 g => t.elim (matrixDef_668 M (matrixDef_182 x.1) (f s))
            fun p => matrixDef_464 M (matrixDef_182 x.1) (f s) p) s t := by
      ext s t
      rw [Matrix.map_apply, Matrix.of_apply, combinatorics_graph_eq_lem_6210]
      rfl
    rw [hA, Matrix.det_mul_row, Fintype.prod_option]
    simp only [Option.elim_none, Option.elim_some, one_mul, Finset.prod_const, Finset.card_univ]
    rfl
  have core_arithmetic_eq_lem_15176 : ∀ F : combinatoricsGraphDef_64 g, F.1 x = MatrixLinearNs2920.value_2 x F := fun _ => rfl
  have hκ : MatrixLinearNs2920.value_2 x (combinatoricsGraphDef_670 g) = x.1 none := rfl
  have hn : abelianHeightsDef_282 g = Fintype.card (matrixDef_580 g) + (2 * g + 3) := by
    rw [card_eq_lem_556, abelianHeightsDef_282]
    ring
  have h2 : (2 * (Real.pi : ℂ) * I) ^ Fintype.card (matrixDef_580 g) ≠ 0 :=
    pow_ne_zero _ Complex.two_pi_I_ne_zero
  rw [core_arithmetic_eq_lem_15176, combinatoricsGraphDef_520, cardDef_72, map_smul, map_mul, map_pow, hκ, ← core_arithmetic_eq_lem_15176, matrix_eq_zero_lem_168, hn, smul_eq_mul, mul_pow,
    pow_add]
  field_simp
  ring

end Arithmetic2.AbelianHeights
