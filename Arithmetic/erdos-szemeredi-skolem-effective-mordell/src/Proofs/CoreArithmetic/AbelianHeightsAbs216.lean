module
public import Proofs.CombinatoricsGraph.AbelianHeightsCombinatoricsGraph252
import Mathlib.Analysis.Complex.TaylorSeries

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix Complex

variable {g : ℕ}

open scoped ContDiff
open Arithmetic2.PolynomialRingsNs260

def absDef_216 (g : ℕ) : combinatoricsGraphDef_514 g →ₐ[ℂ] combinatoricsGraphDef_64 g :=
  MatrixLinearNs2920.matrixLinearDef_40 (fun x => Sum.elim x fun t => t.elim (x none) fun _ => 0)
    (by
      refine ContDiff.contDiffOn (contDiff_pi.2 fun i => ?_)
      rcases i with s | _ | j
      · exact (by fun_prop : ContDiff ℂ ∞ fun x : matrixDef_596 g → ℂ => x s)
      · exact (by fun_prop : ContDiff ℂ ∞ fun x : matrixDef_596 g → ℂ => x none)
      · exact contDiff_const) fun _ hx => hx

theorem core_arithmetic_eq_lem_11242 (F : combinatoricsGraphDef_64 g) : absDef_216 g (combinatoricsGraphDef_602 g F) = F :=
  Subtype.ext (funext fun _ => rfl)

theorem core_arithmetic_eq_lem_15600 (M : ℕ) (c : CoreArithmeticNs3768 g M) :
    absDef_216 g (combinatoricsGraphDef_348 M c) = matrixSumMatrixDef_10 M c := by
  refine Subtype.ext (funext fun x => ?_)
  show x.1 none * matrixDef_900 0 M (matrixDef_182 fun t => x.1 t) ((1 : ℂ) • fun _ => (0 : ℂ)) c =
    x.1 none * matrixDef_900 0 M (matrixDef_182 x.1) 0 c
  rw [one_smul]
  rfl

private def coreArithmeticDef_666 (w : Fin g → ℂ) : combinatoricsGraphDef_252 g → ℂ := Sum.elim 0 fun o => o.elim 0 w

private def coreArithmeticDef_1536 (y : matrixDef_596 g → ℂ) : combinatoricsGraphDef_252 g → ℂ := Sum.elim y fun t => t.elim (y none) fun _ => 0

private theorem core_arithmetic_mem_lem_934 {y : matrixDef_596 g → ℂ} (hy : y ∈ absDef_104 g) (w : Fin g → ℂ) (t : ℂ) :
    coreArithmeticDef_1536 y + t • coreArithmeticDef_666 w ∈ absDef_116 g := by
  have h : (fun s => (coreArithmeticDef_1536 y + t • coreArithmeticDef_666 w) (.inl s)) = y := by
    funext s
    simp [coreArithmeticDef_1536, coreArithmeticDef_666]
  show (fun s => (coreArithmeticDef_1536 y + t • coreArithmeticDef_666 w) (.inl s)) ∈ absDef_104 g
  rw [h]
  exact hy

private theorem sum_eq_lem_2606 (w : Fin g → ℂ) (G : combinatoricsGraphDef_514 g) :
    MatrixLinearNs2920.matrixLinearDef_750 (absDef_116 g) (coreArithmeticDef_666 w) G =
      ∑ j, (2 * Real.pi * I * w j) • combinatoricsGraphDef_480 j G := by
  have core_arithmetic_eq_lem_15176 : coreArithmeticDef_666 w = ∑ j, w j • (Pi.single (.inr (some j)) 1 : combinatoricsGraphDef_252 g → ℂ) := by
    funext t
    rcases t with s | _ | j <;> simp [coreArithmeticDef_666, Finset.sum_apply, Pi.single_apply]
  have h2 := Complex.two_pi_I_ne_zero
  refine Subtype.ext (funext fun x => ?_)
  change fderiv ℂ (MatrixLinearNs2920.extend_2 G) x (coreArithmeticDef_666 w) =
    MatrixLinearNs2920.value_2 x (∑ j, (2 * Real.pi * I * w j) • combinatoricsGraphDef_480 j G)
  rw [map_sum, core_arithmetic_eq_lem_15176, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hD : MatrixLinearNs2920.value_2 x (combinatoricsGraphDef_480 j G) =
      (2 * Real.pi * I)⁻¹ * fderiv ℂ (MatrixLinearNs2920.extend_2 G) x (Pi.single (.inr (some j)) 1) := rfl
  rw [map_smul, map_smul, hD, smul_eq_mul, smul_eq_mul]
  linear_combination -(w j * fderiv ℂ (MatrixLinearNs2920.extend_2 G) x (Pi.single (.inr (some j)) 1)) *
    mul_inv_cancel₀ h2

private theorem has_deriv_deriv_eq_of_diff_lem_6 (G : combinatoricsGraphDef_514 g) (x v : combinatoricsGraphDef_252 g → ℂ)
    (hx : ∀ t : ℂ, x + t • v ∈ absDef_116 g) (t : ℂ) :
    HasDerivAt (fun s : ℂ => MatrixLinearNs2920.extend_2 G (x + s • v))
      (MatrixLinearNs2920.extend_2 (MatrixLinearNs2920.matrixLinearDef_750 (absDef_116 g) v G) (x + t • v)) t := by
  rw [show MatrixLinearNs2920.extend_2 _ (x + t • v) = _ from
    MatrixLinearNs2920.matrix_linear_eq_lem_10724 (MatrixLinearNs2920.matrixLinearDef_750 (absDef_116 g) v G) ⟨x + t • v, hx t⟩,
    MatrixLinearNs2920.matrix_linear_eq_lem_3016]
  have hG : HasFDerivAt (MatrixLinearNs2920.extend_2 G) (fderiv ℂ (MatrixLinearNs2920.extend_2 G) (x + t • v)) (x + t • v) :=
    (MatrixLinearNs2920.diff_prop_lem_32 G (hx t)).hasFDerivAt
  have hl : HasDerivAt (fun s : ℂ => x + s • v) v t := by
    simpa using ((hasDerivAt_id t).smul_const v).const_add x
  exact hG.comp_hasDerivAt t hl

private theorem core_arithmetic_eq_lem_17668 (x v : combinatoricsGraphDef_252 g → ℂ) (hx : ∀ t : ℂ, x + t • v ∈ absDef_116 g)
    (k : ℕ) (G : combinatoricsGraphDef_514 g) :
    iteratedDeriv k (fun s : ℂ => MatrixLinearNs2920.extend_2 G (x + s • v)) =
      fun s => MatrixLinearNs2920.extend_2 ((MatrixLinearNs2920.matrixLinearDef_750 (absDef_116 g) v)^[k] G) (x + s • v) := by
  induction k generalizing G with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ', Function.iterate_succ_apply, ← ih (MatrixLinearNs2920.matrixLinearDef_750 (absDef_116 g) v G)]
    congr 1
    funext t
    exact (has_deriv_deriv_eq_of_diff_lem_6 G x v hx t).deriv

private theorem core_arithmetic_eq_zero_lem_658 (G : combinatoricsGraphDef_514 g) (x v : combinatoricsGraphDef_252 g → ℂ)
    (hx : ∀ t : ℂ, x + t • v ∈ absDef_116 g)
    (h : ∀ k, MatrixLinearNs2920.extend_2 ((MatrixLinearNs2920.matrixLinearDef_750 (absDef_116 g) v)^[k] G) x = 0) (t : ℂ) :
    MatrixLinearNs2920.extend_2 G (x + t • v) = 0 := by
  have hd : Differentiable ℂ (fun s : ℂ => MatrixLinearNs2920.extend_2 G (x + s • v)) :=
    fun s => (has_deriv_deriv_eq_of_diff_lem_6 G x v hx s).differentiableAt
  have hk : ∀ n, iteratedDeriv n (fun s : ℂ => MatrixLinearNs2920.extend_2 G (x + s • v)) 0 = 0 := fun n => by
    rw [core_arithmetic_eq_lem_17668 x v hx]
    simp only [zero_smul, add_zero]
    exact h n
  have hs := Complex.hasSum_taylorSeries_of_entire hd 0 t
  simp only [hk, smul_zero] at hs
  exact hs.unique hasSum_zero

private def coreArithmeticDef_456 (l : List (Fin g)) : combinatoricsGraphDef_514 g →ₗ[ℂ] combinatoricsGraphDef_514 g :=
  l.foldr (fun j L => (combinatoricsGraphDef_480 j).toLinearMap ∘ₗ L) LinearMap.id

private theorem core_arithmetic_eq_lem_17732 (l : List (Fin g)) (G : combinatoricsGraphDef_514 g) :
    coreArithmeticDef_456 l G = l.foldr (fun j G => combinatoricsGraphDef_480 j G) G := by
  induction l with
  | nil => rfl
  | cons j l ih => exact congrArg (fun G => combinatoricsGraphDef_480 j G) ih

private theorem core_arithmetic_eq_zero_lem_796 {G : combinatoricsGraphDef_514 g}
    (h : ∀ l : List (Fin g), absDef_216 g (l.foldr (fun j G => combinatoricsGraphDef_480 j G) G) = 0)
    (w : Fin g → ℂ) (l : List (Fin g)) :
    absDef_216 g (l.foldr (fun j G => combinatoricsGraphDef_480 j G)
      (MatrixLinearNs2920.matrixLinearDef_750 (absDef_116 g) (coreArithmeticDef_666 w) G)) = 0 := by
  rw [← core_arithmetic_eq_lem_17732, sum_eq_lem_2606, map_sum, map_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  have hj := h (l ++ [j])
  rw [List.foldr_append] at hj
  rw [map_smul, map_smul, core_arithmetic_eq_lem_17732, smul_eq_zero]
  exact Or.inr hj

private theorem core_arithmetic_eq_zero_lem_544 {G : combinatoricsGraphDef_514 g}
    (h : ∀ l : List (Fin g), absDef_216 g (l.foldr (fun j G => combinatoricsGraphDef_480 j G) G) = 0)
    (w : Fin g → ℂ) (k : ℕ) : ∀ l : List (Fin g), absDef_216 g (l.foldr (fun j G => combinatoricsGraphDef_480 j G)
      ((MatrixLinearNs2920.matrixLinearDef_750 (absDef_116 g) (coreArithmeticDef_666 w))^[k] G)) = 0 := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact core_arithmetic_eq_zero_lem_796 ih w

theorem core_arithmetic_eq_zero_lem_176 {m : ℕ} {F : combinatoricsGraphDef_514 g}
    (hF : ∀ x x' : absDef_116 g, (∀ t, t ≠ .inr none → x.1 t = x'.1 t) →
      x'.1 (.inr none) ^ m * F.1 x = x.1 (.inr none) ^ m * F.1 x')
    (h : ∀ l : List (Fin g), absDef_216 g (l.foldr (fun j G => combinatoricsGraphDef_480 j G) F) = 0) : F = 0 := by
  have hdiag : ∀ x : absDef_116 g, x.1 (.inr none) = x.1 (.inl none) → F.1 x = 0 := by
    intro x h_norm_le_hyp_88
    have hyo : (fun s => x.1 (.inl s)) ∈ absDef_104 g := x.2
    have hmem := core_arithmetic_mem_lem_934 hyo fun j => x.1 (.inr (some j))
    have hx : x.1 = coreArithmeticDef_1536 (fun s => x.1 (.inl s)) + (1 : ℂ) • coreArithmeticDef_666 fun j => x.1 (.inr (some j)) := by
      funext t
      rcases t with s | _ | j
      · simp [coreArithmeticDef_1536, coreArithmeticDef_666]
      · simp [coreArithmeticDef_1536, coreArithmeticDef_666, h_norm_le_hyp_88]
      · simp [coreArithmeticDef_1536, coreArithmeticDef_666]
    have h_step_hyp_21172 : coreArithmeticDef_1536 (fun s => x.1 (.inl s)) ∈ absDef_116 g := by
      have h0 := hmem 0
      rwa [zero_smul, add_zero] at h0
    have hz := core_arithmetic_eq_zero_lem_658 F _ _ hmem (fun k => ?_) 1
    · rw [← hx, MatrixLinearNs2920.matrix_linear_eq_lem_10724] at hz
      exact hz
    · have h0 := congrArg (fun G : combinatoricsGraphDef_64 g => G.1 ⟨_, hyo⟩) (core_arithmetic_eq_zero_lem_544 h (fun j => x.1 (.inr (some j))) k [])
      exact (MatrixLinearNs2920.matrix_linear_eq_lem_10724 _ ⟨_, h_step_hyp_21172⟩).trans h0
  have hpos : ∀ x : absDef_116 g, x.1 (.inl none) ≠ 0 → F.1 x = 0 := by
    intro x hκ
    have he : (fun s => Function.update x.1 (.inr none) (x.1 (.inl none)) (.inl s)) = fun s => x.1 (.inl s) := by
      funext s
      exact Function.update_of_ne Sum.inl_ne_inr _ _
    have hx' : Function.update x.1 (.inr none) (x.1 (.inl none)) ∈ absDef_116 g := by
      show (fun s => Function.update x.1 (.inr none) (x.1 (.inl none)) (.inl s)) ∈ absDef_104 g
      rw [he]
      exact x.2
    have hd := hdiag ⟨_, hx'⟩ (by simp)
    have hh := hF x ⟨_, hx'⟩ fun t ht => (Function.update_of_ne ht _ _).symm
    simp only [hd, mul_zero, Function.update_self] at hh
    exact (mul_eq_zero.1 hh).resolve_left (pow_ne_zero _ hκ)
  have hκ : combinatoricsGraphDef_602 g (combinatoricsGraphDef_670 g) * F = 0 := by
    refine Subtype.ext (funext fun x => ?_)
    show x.1 (.inl none) * F.1 x = 0
    by_cases h0 : x.1 (.inl none) = 0
    · rw [h0, zero_mul]
    · rw [hpos x h0, mul_zero]
  have coeff_ne_zero_of_val_lem : combinatoricsGraphDef_602 g (combinatoricsGraphDef_670 g) ≠ 0 := by
    obtain ⟨t, ht⟩ := abs_eq_lem_376 (g := g)
    have hx : (Sum.elim (fun o => o.elim 1 t) 0 : combinatoricsGraphDef_252 g → ℂ) ∈ absDef_116 g := ht
    intro h0
    have h1 : (1 : ℂ) = 0 := congrArg (fun f : combinatoricsGraphDef_514 g => f.1 ⟨_, hx⟩) h0
    exact one_ne_zero h1
  exact (mul_eq_zero.1 hκ).resolve_left coeff_ne_zero_of_val_lem

end Arithmetic2.AbelianHeights
