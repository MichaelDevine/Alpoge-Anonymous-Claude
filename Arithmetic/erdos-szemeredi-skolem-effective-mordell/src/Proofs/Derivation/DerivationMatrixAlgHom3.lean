module
public import Proofs.Derivation.DerivationMatrixDet4
import Proofs.Matrix.MatrixComplexTendstoNeZero

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix Complex

variable {g : ℕ}

open scoped ContDiff
open aux_sym_5167.AuxStruct51 TopologicalSpace

abbrev optionDef_54 (g : ℕ) := optionDef_95 g ⊕ Option (Fin g)

def complexDef_120 (g : ℕ) : Opens (optionDef_54 g → ℂ) :=
  ⟨{x | (fun s => x (.inl s)) ∈ aux_sym_1936 g},
    (aux_sym_1936 g).isOpen.preimage (f := fun (x : optionDef_54 g → ℂ) s => x (.inl s)) (by fun_prop)⟩

abbrev auxDef_10433 (g : ℕ) := AuxNs6910 (complexDef_120 g)

instance : IsDomain (auxDef_10433 g) := by
  refine AuxNs6910.aux_lem_594 (fun x hx y hy a b ha hb hab => convex_complex_lem hx hy ha hb hab) ?_
  obtain ⟨t, ht⟩ := complex_nonempty_lem (g := g)
  exact ⟨Sum.elim (fun o => o.elim 0 t) 0, ht⟩

def algHomComplexDef_21 (g : ℕ) : aux_sym_765 g →ₐ[ℂ] auxDef_10433 g :=
  AuxNs6910.aux_decl_258 (fun x s => x (.inl s)) (by fun_prop) fun _ hx => hx

theorem complex_of_multiset_lem_3 (s : Multiset (Fin g)) (M : ℕ) (c : aux_sym_10374 g M) (r : ℂ) :
    ContDiffOn ℂ ∞ (fun x : optionDef_54 g → ℂ =>
      matrixComplexMultisetDef_6 s M (matrixDef_67 fun t => x (.inl t)) (r • fun j => x (.inr (some j))) c) (complexDef_120 g) := by
  have hf : ContDiff ℂ ∞ (fun x : optionDef_54 g → ℂ =>
      ((fun p => x (.inl (some p))), fun j => (r • fun j => x (.inr (some j))) j + ((c.2 j : ℕ) : ℂ) / M)) := by
    fun_prop
  have hm : Set.MapsTo (fun x : optionDef_54 g → ℂ =>
      ((fun p => x (.inl (some p))), fun j => (r • fun j => x (.inr (some j))) j + ((c.2 j : ℕ) : ℂ) / M))
      (complexDef_120 g) {x | AuxNs1421 (matrixComplexSumDef_14 x.1)} := fun x hx => hx
  exact ((complex_of_multiset_lem_2 s fun j => ((c.1 j : ℕ) : ℝ) / M).comp hf.contDiffOn hm).congr fun x _ => rfl

def auxDef_2393 (g : ℕ) : auxDef_10433 g := AuxNs6910.complexDef_222 (fun x => x (.inr none)) (by fun_prop)

def complexMultisetDef (s : Multiset (Fin g)) (M : ℕ) (r : ℂ) (c : aux_sym_10374 g M) : auxDef_10433 g :=
  AuxNs6910.complexDef_222 _ (complex_of_multiset_lem_3 s M c r)

def auxDef_6720 (M : ℕ) (c : aux_sym_10374 g M) : auxDef_10433 g := auxDef_2393 g * complexMultisetDef 0 M 1 c

def aux_sym_7453 (j : Fin g) : Derivation ℂ (auxDef_10433 g) (auxDef_10433 g) :=
  (2 * Real.pi * I : ℂ)⁻¹ • AuxNs6910.derivation_aux_2 (complexDef_120 g) (Pi.single (.inr (some j)) 1)

def derivationComplexDef_5 (t : optionDef_95 g) : Derivation ℂ (auxDef_10433 g) (auxDef_10433 g) :=
  AuxNs6910.derivation_aux_2 (complexDef_120 g) (Pi.single (.inl t) 1)

private theorem complex_lem_206 (x : optionDef_54 g → ℂ) (u : ℂ) (t : optionDef_95 g) :
    (fun s => (x + u • Pi.single (.inl t) 1 : optionDef_54 g → ℂ) (.inl s)) =
      (fun s => x (.inl s)) + u • Pi.single t 1 := by
  funext s
  simp [Pi.single_apply]

private theorem complex_eq_of_option_lem_3 (x : optionDef_54 g → ℂ) (u : ℂ) (o : Option (Fin g)) :
    (fun s => (x + u • Pi.single (.inr o) 1 : optionDef_54 g → ℂ) (.inl s)) = fun s => x (.inl s) := by
  funext s
  simp

private theorem eq_of_complex_lem_944 (y : optionDef_95 g → ℂ) (t : ℂ) (p : auxDef_8359 g) :
    matrixDef_67 (y + t • Pi.single (some p) 1) = matrixDef_67 y + t • matrixComplexDef_129 p := by
  simp only [matrixDef_67, matrixComplexSumDef_14, Pi.add_apply, Pi.smul_apply, add_smul, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single p]
  · simp
  · intro q _ hq
    simp [hq]
  · simp

private theorem eq_zero_of_complex_lem_158 (v : optionDef_54 g → ℂ) (f : auxDef_10433 g)
    {F : (optionDef_54 g → ℂ) → ℂ}
    (h : ∀ x : complexDef_120 g, f.1 x = F x) (hF : ∀ x (t : ℂ), F (x + t • v) = F x) :
    AuxNs6910.derivation_aux_2 (complexDef_120 g) v f = 0 := by
  refine Subtype.ext (funext fun x => ?_)
  refine AuxNs6910.eq_of_complex_deriv_lem_18 _ _ h x ?_
  simp only [hF]
  exact hasDerivAt_const _ _

private theorem aux_eq_lem_9572 (F : aux_sym_765 g) (x : complexDef_120 g) :
    (algHomComplexDef_21 g F).1 x = AuxNs6910.aux_sym_383 F fun s => x.1 (.inl s) :=
  (AuxNs6910.aux_eq_lem_12587 F ⟨fun s => x.1 (.inl s), x.2⟩).symm

theorem aux_injective_lem_58 : Function.Injective (algHomComplexDef_21 g) := by
  intro F G h
  refine Subtype.ext (funext fun y => ?_)
  exact congrArg (fun f : auxDef_10433 g => f.1 ⟨Sum.elim y.1 0, y.2⟩) h

theorem aux_eq_zero_lem_545 (j : Fin g) (F : aux_sym_765 g) : aux_sym_7453 j (algHomComplexDef_21 g F) = 0 := by
  rw [aux_sym_7453, Derivation.smul_apply, eq_zero_of_complex_lem_158 _ _
    (F := fun y => AuxNs6910.aux_sym_383 F fun s => y (.inl s)) (aux_eq_lem_9572 F)
    fun x t => by rw [complex_eq_of_option_lem_3], smul_zero]

theorem aux_lem_16343 (t : optionDef_95 g) (F : aux_sym_765 g) :
    derivationComplexDef_5 t (algHomComplexDef_21 g F) =
      algHomComplexDef_21 g (AuxNs6910.derivation_aux_2 (aux_sym_1936 g) (Pi.single t 1) F) := by
  refine Subtype.ext (funext fun x => ?_)
  have hx : (fun s => x.1 (.inl s)) ∈ aux_sym_1936 g := x.2
  refine AuxNs6910.eq_of_complex_deriv_lem_18 _ _
    (F := fun y => AuxNs6910.aux_sym_383 F fun s => y (.inl s)) (aux_eq_lem_9572 F) x ?_
  have hl : HasDerivAt (fun u : ℂ => (fun s => x.1 (.inl s)) + u • (Pi.single t 1 : optionDef_95 g → ℂ))
      (Pi.single t 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const (Pi.single t 1 : optionDef_95 g → ℂ)).const_add
      (fun s => x.1 (.inl s))
  have hF : HasFDerivAt (AuxNs6910.aux_sym_383 F) (fderiv ℂ (AuxNs6910.aux_sym_383 F) fun s => x.1 (.inl s))
      ((fun s => x.1 (.inl s)) + (0 : ℂ) • (Pi.single t 1 : optionDef_95 g → ℂ)) := by
    simpa using (AuxNs6910.complex_deriv_lem_153 F hx).hasFDerivAt
  simp only [complex_lem_206]
  exact hF.comp_hasDerivAt (0 : ℂ) hl

theorem aux_eq_zero_lem_1531 (j : Fin g) : aux_sym_7453 j (auxDef_2393 g) = 0 := by
  rw [aux_sym_7453, Derivation.smul_apply, eq_zero_of_complex_lem_158 _ _ (F := fun x => x (.inr none))
    (fun _ => rfl) fun x t => by simp, smul_zero]

theorem aux_eq_zero_lem_1291 (t : optionDef_95 g) : derivationComplexDef_5 t (auxDef_2393 g) = 0 := by
  exact eq_zero_of_complex_lem_158 _ _ (F := fun x => x (.inr none)) (fun _ => rfl) fun x t => by simp

theorem eq_of_multiset_lem_8 (j : Fin g) (s : Multiset (Fin g)) (M : ℕ) (c : aux_sym_10374 g M) :
    aux_sym_7453 j (complexMultisetDef s M 1 c) = complexMultisetDef (j ::ₘ s) M 1 c := by
  refine Subtype.ext (funext fun x => ?_)
  have hx : AuxNs1421 (matrixDef_67 fun t => x.1 (.inl t)) := x.2
  have hD : (AuxNs6910.derivation_aux_2 (complexDef_120 g) (Pi.single (.inr (some j)) 1) (complexMultisetDef s M 1 c)).1 x =
      2 * Real.pi * I * (complexMultisetDef (j ::ₘ s) M 1 c).1 x := by
    refine AuxNs6910.eq_of_complex_deriv_lem_18 _ _ (F := fun y =>
      matrixComplexMultisetDef_6 s M (matrixDef_67 fun t => y (.inl t)) ((1 : ℂ) • fun i => y (.inr (some i))) c) (fun _ => rfl) x ?_
    have h := complex_deriv_of_matrix_lem_17 s hx (fun i => ((c.1 i : ℕ) : ℝ) / M)
      (fun i => ((1 : ℂ) • fun i => x.1 (.inr (some i))) i + ((c.2 i : ℕ) : ℂ) / M) (Pi.single j 1) 0
    simp only [zero_smul, add_zero] at h
    simp only [matrixComplexMultisetDef_6, complex_eq_of_option_lem_3]
    convert h using 1
    · funext u
      congr 1
      funext i
      simp [Pi.single_apply]
      ring
    · simp [Pi.single_apply, matrixComplexMultisetDef_6, complexMultisetDef, AuxNs6910.complexDef_222]
  show (2 * Real.pi * I : ℂ)⁻¹ *
    (AuxNs6910.derivation_aux_2 (complexDef_120 g) (Pi.single (.inr (some j)) 1) (complexMultisetDef s M 1 c)).1 x = _
  rw [hD, ← mul_assoc, inv_mul_cancel₀ Complex.two_pi_I_ne_zero, one_mul]

theorem eq_zero_of_multiset_lem_2 (s : Multiset (Fin g)) (M : ℕ) (c : aux_sym_10374 g M) :
    derivationComplexDef_5 none (complexMultisetDef s M 1 c) = 0 := by
  refine eq_zero_of_complex_lem_158 _ _ (F := fun y =>
    matrixComplexMultisetDef_6 s M (matrixDef_67 fun t => y (.inl t)) ((1 : ℂ) • fun i => y (.inr (some i))) c) (fun _ => rfl) ?_
  intro x t
  simp only [complex_lem_206]
  simp [matrixDef_67]

theorem complex_of_multiset_lem_4 (p : auxDef_8359 g) (s : Multiset (Fin g)) (M : ℕ)
    (c : aux_sym_10374 g M) : derivationComplexDef_5 (some p) (complexMultisetDef s M 1 c) =
      (2 * Real.pi * I : ℂ) • complexMultisetDef (p.1.1 ::ₘ p.1.2 ::ₘ s) M 1 c := by
  refine Subtype.ext (funext fun x => ?_)
  have hx : AuxNs1421 (matrixDef_67 fun t => x.1 (.inl t)) := x.2
  refine AuxNs6910.eq_of_complex_deriv_lem_18 _ _ (F := fun y =>
    matrixComplexMultisetDef_6 s M (matrixDef_67 fun t => y (.inl t)) ((1 : ℂ) • fun i => y (.inr (some i))) c) (fun _ => rfl) x ?_
  have h := complex_deriv_of_matrix_lem_22 s hx (fun i => ((c.1 i : ℕ) : ℝ) / M)
    (fun i => ((1 : ℂ) • fun i => x.1 (.inr (some i))) i + ((c.2 i : ℕ) : ℂ) / M) p
  simp only [matrixComplexMultisetDef_6, complex_lem_206, eq_of_complex_lem_944]
  convert h using 1
  · funext u
    congr 1
    funext i
    simp
  · rfl

theorem eq_of_multiset_lem_4 (s : Multiset (Fin g)) (M : ℕ) (c : aux_sym_10374 g M) :
    complexMultisetDef s M 0 c = algHomComplexDef_21 g (multisetDef_2 s M c) := by
  refine Subtype.ext (funext fun x => ?_)
  show matrixComplexMultisetDef_6 s M _ ((0 : ℂ) • fun j => x.1 (.inr (some j))) c = matrixComplexMultisetDef_6 s M _ 0 c
  rw [zero_smul]

theorem aux_ne_zero_lem_1014 (M : ℕ) (c : aux_sym_10374 g M) : auxDef_6720 M c ≠ 0 := by
  obtain ⟨t, ht⟩ := complex_nonempty_lem (g := g)
  have hτ : AuxNs1421 (matrixComplexSumDef_14 t) := ht
  obtain ⟨z₀, hz₀⟩ := complex_ne_zero_of_matrix_lem_5 hτ
  have key := complex_eq_of_matrix_lem_45 hτ.1 0 (fun j => ((c.1 j : ℕ) : ℝ) / M)
    (z₀ - matrixComplexSumDef_14 t *ᵥ fun j => (((c.1 j : ℕ) : ℝ) / M : ℝ))
  rw [zero_add, sub_add_cancel] at key
  set w : Fin g → ℂ := z₀ - (matrixComplexSumDef_14 t *ᵥ fun j => (((c.1 j : ℕ) : ℝ) / M : ℝ)) -
    fun j => ((c.2 j : ℕ) : ℂ) / M with hw
  have hx : (Sum.elim (fun o => o.elim 1 t) fun o => o.elim 1 w : optionDef_54 g → ℂ) ∈ complexDef_120 g := hτ
  intro h
  have h1 := congrArg (fun f : auxDef_10433 g => f.1 ⟨_, hx⟩) h
  have aux_sym_1515 : (auxDef_6720 M c).1 ⟨_, hx⟩ = matrixComplexMultisetDef_5 0 (matrixComplexSumDef_14 t) (fun j => ((c.1 j : ℕ) : ℝ) / M)
      (z₀ - matrixComplexSumDef_14 t *ᵥ fun j => (((c.1 j : ℕ) : ℝ) / M : ℝ)) := by
    show 1 * matrixComplexMultisetDef_6 0 M _ ((1 : ℂ) • w) c = _
    rw [one_mul, one_smul, matrixComplexMultisetDef_6]
    congr 1
    funext j
    simp [hw]
  have aux_sym_8036 : (auxDef_6720 M c).1 ⟨_, hx⟩ ≠ 0 := by
    rw [aux_sym_1515, key]
    exact mul_ne_zero (Complex.exp_ne_zero _) hz₀
  exact aux_sym_8036 h1

end aux_sym_5167.aux_sym_6953
