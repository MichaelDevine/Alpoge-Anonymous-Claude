module
public import Proofs.Derivation.DerivationMatrixAlgHom3
import Mathlib.Analysis.Complex.TaylorSeries

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix Complex

variable {g : ℕ}

open scoped ContDiff
open aux_sym_5167.AuxStruct51

def algHomComplexDef_10 (g : ℕ) : auxDef_10433 g →ₐ[ℂ] aux_sym_765 g :=
  AuxNs6910.aux_decl_258 (fun x => Sum.elim x fun t => t.elim (x none) fun _ => 0)
    (by
      refine ContDiff.contDiffOn (contDiff_pi.2 fun i => ?_)
      rcases i with s | _ | j
      · exact (by fun_prop : ContDiff ℂ ∞ fun x : optionDef_95 g → ℂ => x s)
      · exact (by fun_prop : ContDiff ℂ ∞ fun x : optionDef_95 g → ℂ => x none)
      · exact contDiff_const) fun _ hx => hx

theorem aux_eq_lem_7222 (F : aux_sym_765 g) : algHomComplexDef_10 g (algHomComplexDef_21 g F) = F :=
  Subtype.ext (funext fun _ => rfl)

theorem aux_eq_lem_10074 (M : ℕ) (c : aux_sym_10374 g M) :
    algHomComplexDef_10 g (auxDef_6720 M c) = aux_sym_3115 M c := by
  refine Subtype.ext (funext fun x => ?_)
  show x.1 none * matrixComplexMultisetDef_6 0 M (matrixDef_67 fun t => x.1 t) ((1 : ℂ) • fun _ => (0 : ℂ)) c =
    x.1 none * matrixComplexMultisetDef_6 0 M (matrixDef_67 x.1) 0 c
  rw [one_smul]
  rfl

private def aux_sym_2435 (w : Fin g → ℂ) : optionDef_54 g → ℂ := Sum.elim 0 fun o => o.elim 0 w

private def complexDef_320 (y : optionDef_95 g → ℂ) : optionDef_54 g → ℂ := Sum.elim y fun t => t.elim (y none) fun _ => 0

private theorem mem_of_complex_lem_139 {y : optionDef_95 g → ℂ} (hy : y ∈ aux_sym_1936 g) (w : Fin g → ℂ) (t : ℂ) :
    complexDef_320 y + t • aux_sym_2435 w ∈ complexDef_120 g := by
  have h : (fun s => (complexDef_320 y + t • aux_sym_2435 w) (.inl s)) = y := by
    funext s
    simp [complexDef_320, aux_sym_2435]
  show (fun s => (complexDef_320 y + t • aux_sym_2435 w) (.inl s)) ∈ aux_sym_1936 g
  rw [h]
  exact hy

private theorem sum_of_complex_lem_35 (w : Fin g → ℂ) (G : auxDef_10433 g) :
    AuxNs6910.derivation_aux_2 (complexDef_120 g) (aux_sym_2435 w) G =
      ∑ j, (2 * Real.pi * I * w j) • aux_sym_7453 j G := by
  have aux_sym_6589 : aux_sym_2435 w = ∑ j, w j • (Pi.single (.inr (some j)) 1 : optionDef_54 g → ℂ) := by
    funext t
    rcases t with s | _ | j <;> simp [aux_sym_2435, Finset.sum_apply, Pi.single_apply]
  have h2 := Complex.two_pi_I_ne_zero
  refine Subtype.ext (funext fun x => ?_)
  change fderiv ℂ (AuxNs6910.aux_sym_383 G) x (aux_sym_2435 w) =
    AuxNs6910.aux_sym_42 x (∑ j, (2 * Real.pi * I * w j) • aux_sym_7453 j G)
  rw [map_sum, aux_sym_6589, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hD : AuxNs6910.aux_sym_42 x (aux_sym_7453 j G) =
      (2 * Real.pi * I)⁻¹ * fderiv ℂ (AuxNs6910.aux_sym_383 G) x (Pi.single (.inr (some j)) 1) := rfl
  rw [map_smul, map_smul, hD, smul_eq_mul, smul_eq_mul]
  linear_combination -(w j * fderiv ℂ (AuxNs6910.aux_sym_383 G) x (Pi.single (.inr (some j)) 1)) *
    mul_inv_cancel₀ h2

private theorem deriv_of_complex_lem_21 (G : auxDef_10433 g) (x v : optionDef_54 g → ℂ)
    (hx : ∀ t : ℂ, x + t • v ∈ complexDef_120 g) (t : ℂ) :
    HasDerivAt (fun s : ℂ => AuxNs6910.aux_sym_383 G (x + s • v))
      (AuxNs6910.aux_sym_383 (AuxNs6910.derivation_aux_2 (complexDef_120 g) v G) (x + t • v)) t := by
  rw [show AuxNs6910.aux_sym_383 _ (x + t • v) = _ from
    AuxNs6910.aux_eq_lem_12587 (AuxNs6910.derivation_aux_2 (complexDef_120 g) v G) ⟨x + t • v, hx t⟩,
    AuxNs6910.aux_eq_lem_3718]
  have hG : HasFDerivAt (AuxNs6910.aux_sym_383 G) (fderiv ℂ (AuxNs6910.aux_sym_383 G) (x + t • v)) (x + t • v) :=
    (AuxNs6910.complex_deriv_lem_153 G (hx t)).hasFDerivAt
  have hl : HasDerivAt (fun s : ℂ => x + s • v) v t := by
    simpa using ((hasDerivAt_id t).smul_const v).const_add x
  exact hG.comp_hasDerivAt t hl

private theorem complex_deriv_lem_156 (x v : optionDef_54 g → ℂ) (hx : ∀ t : ℂ, x + t • v ∈ complexDef_120 g)
    (k : ℕ) (G : auxDef_10433 g) :
    iteratedDeriv k (fun s : ℂ => AuxNs6910.aux_sym_383 G (x + s • v)) =
      fun s => AuxNs6910.aux_sym_383 ((AuxNs6910.derivation_aux_2 (complexDef_120 g) v)^[k] G) (x + s • v) := by
  induction k generalizing G with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ', Function.iterate_succ_apply, ← ih (AuxNs6910.derivation_aux_2 (complexDef_120 g) v G)]
    congr 1
    funext t
    exact (deriv_of_complex_lem_21 G x v hx t).deriv

private theorem eq_zero_of_complex_lem_111 (G : auxDef_10433 g) (x v : optionDef_54 g → ℂ)
    (hx : ∀ t : ℂ, x + t • v ∈ complexDef_120 g)
    (h : ∀ k, AuxNs6910.aux_sym_383 ((AuxNs6910.derivation_aux_2 (complexDef_120 g) v)^[k] G) x = 0) (t : ℂ) :
    AuxNs6910.aux_sym_383 G (x + t • v) = 0 := by
  have hd : Differentiable ℂ (fun s : ℂ => AuxNs6910.aux_sym_383 G (x + s • v)) :=
    fun s => (deriv_of_complex_lem_21 G x v hx s).differentiableAt
  have hk : ∀ n, iteratedDeriv n (fun s : ℂ => AuxNs6910.aux_sym_383 G (x + s • v)) 0 = 0 := fun n => by
    rw [complex_deriv_lem_156 x v hx]
    simp only [zero_smul, add_zero]
    exact h n
  have hs := Complex.hasSum_taylorSeries_of_entire hd 0 t
  simp only [hk, smul_zero] at hs
  exact hs.unique hasSum_zero

private def linearMapComplexListDef (l : List (Fin g)) : auxDef_10433 g →ₗ[ℂ] auxDef_10433 g :=
  l.foldr (fun j L => (aux_sym_7453 j).toLinearMap ∘ₗ L) LinearMap.id

private theorem eq_of_list_lem_107 (l : List (Fin g)) (G : auxDef_10433 g) :
    linearMapComplexListDef l G = l.foldr (fun j G => aux_sym_7453 j G) G := by
  induction l with
  | nil => rfl
  | cons j l ih => exact congrArg (fun G => aux_sym_7453 j G) ih

private theorem eq_zero_of_complex_list_lem_2 {G : auxDef_10433 g}
    (h : ∀ l : List (Fin g), algHomComplexDef_10 g (l.foldr (fun j G => aux_sym_7453 j G) G) = 0)
    (w : Fin g → ℂ) (l : List (Fin g)) :
    algHomComplexDef_10 g (l.foldr (fun j G => aux_sym_7453 j G)
      (AuxNs6910.derivation_aux_2 (complexDef_120 g) (aux_sym_2435 w) G)) = 0 := by
  rw [← eq_of_list_lem_107, sum_of_complex_lem_35, map_sum, map_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  have hj := h (l ++ [j])
  rw [List.foldr_append] at hj
  rw [map_smul, map_smul, eq_of_list_lem_107, smul_eq_zero]
  exact Or.inr hj

private theorem list_eq_zero_of_complex_lem {G : auxDef_10433 g}
    (h : ∀ l : List (Fin g), algHomComplexDef_10 g (l.foldr (fun j G => aux_sym_7453 j G) G) = 0)
    (w : Fin g → ℂ) (k : ℕ) : ∀ l : List (Fin g), algHomComplexDef_10 g (l.foldr (fun j G => aux_sym_7453 j G)
      ((AuxNs6910.derivation_aux_2 (complexDef_120 g) (aux_sym_2435 w))^[k] G)) = 0 := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact eq_zero_of_complex_list_lem_2 ih w

theorem eq_zero_of_list_lem_6 {m : ℕ} {F : auxDef_10433 g}
    (hF : ∀ x x' : complexDef_120 g, (∀ t, t ≠ .inr none → x.1 t = x'.1 t) →
      x'.1 (.inr none) ^ m * F.1 x = x.1 (.inr none) ^ m * F.1 x')
    (h : ∀ l : List (Fin g), algHomComplexDef_10 g (l.foldr (fun j G => aux_sym_7453 j G) F) = 0) : F = 0 := by
  have hdiag : ∀ x : complexDef_120 g, x.1 (.inr none) = x.1 (.inl none) → F.1 x = 0 := by
    intro x h_step_25373
    have hyo : (fun s => x.1 (.inl s)) ∈ aux_sym_1936 g := x.2
    have hmem := mem_of_complex_lem_139 hyo fun j => x.1 (.inr (some j))
    have hx : x.1 = complexDef_320 (fun s => x.1 (.inl s)) + (1 : ℂ) • aux_sym_2435 fun j => x.1 (.inr (some j)) := by
      funext t
      rcases t with s | _ | j
      · simp [complexDef_320, aux_sym_2435]
      · simp [complexDef_320, aux_sym_2435, h_step_25373]
      · simp [complexDef_320, aux_sym_2435]
    have h_step_18726 : complexDef_320 (fun s => x.1 (.inl s)) ∈ complexDef_120 g := by
      have h0 := hmem 0
      rwa [zero_smul, add_zero] at h0
    have hz := eq_zero_of_complex_lem_111 F _ _ hmem (fun k => ?_) 1
    · rw [← hx, AuxNs6910.aux_eq_lem_12587] at hz
      exact hz
    · have h0 := congrArg (fun G : aux_sym_765 g => G.1 ⟨_, hyo⟩) (list_eq_zero_of_complex_lem h (fun j => x.1 (.inr (some j))) k [])
      exact (AuxNs6910.aux_eq_lem_12587 _ ⟨_, h_step_18726⟩).trans h0
  have hpos : ∀ x : complexDef_120 g, x.1 (.inl none) ≠ 0 → F.1 x = 0 := by
    intro x hκ
    have he : (fun s => Function.update x.1 (.inr none) (x.1 (.inl none)) (.inl s)) = fun s => x.1 (.inl s) := by
      funext s
      exact Function.update_of_ne Sum.inl_ne_inr _ _
    have hx' : Function.update x.1 (.inr none) (x.1 (.inl none)) ∈ complexDef_120 g := by
      show (fun s => Function.update x.1 (.inr none) (x.1 (.inl none)) (.inl s)) ∈ aux_sym_1936 g
      rw [he]
      exact x.2
    have hd := hdiag ⟨_, hx'⟩ (by simp)
    have hh := hF x ⟨_, hx'⟩ fun t ht => (Function.update_of_ne ht _ _).symm
    simp only [hd, mul_zero, Function.update_self] at hh
    exact (mul_eq_zero.1 hh).resolve_left (pow_ne_zero _ hκ)
  have hκ : algHomComplexDef_21 g (auxDef_13853 g) * F = 0 := by
    refine Subtype.ext (funext fun x => ?_)
    show x.1 (.inl none) * F.1 x = 0
    by_cases h0 : x.1 (.inl none) = 0
    · rw [h0, zero_mul]
    · rw [hpos x h0, mul_zero]
  have aux_sym_8036 : algHomComplexDef_21 g (auxDef_13853 g) ≠ 0 := by
    obtain ⟨t, ht⟩ := complex_nonempty_lem (g := g)
    have hx : (Sum.elim (fun o => o.elim 1 t) 0 : optionDef_54 g → ℂ) ∈ complexDef_120 g := ht
    intro h0
    have h1 : (1 : ℂ) = 0 := congrArg (fun f : auxDef_10433 g => f.1 ⟨_, hx⟩) h0
    exact one_ne_zero h1
  exact (mul_eq_zero.1 hκ).resolve_left aux_sym_8036

end aux_sym_5167.aux_sym_6953
