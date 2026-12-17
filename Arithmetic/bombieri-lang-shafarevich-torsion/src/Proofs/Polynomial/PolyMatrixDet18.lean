import Mathlib
import Proofs.Polynomial.PolyPowerSeriesMatrixEq3
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly49

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_2662.AuxNs5951.PolyMatrixNs17

open UpperHalfPlane ModularForm aux_sym_1422.J.PolyPowerSeriesNs4
open scoped MatrixGroups Pointwise

noncomputable section

def aux_sym_139 (N : ℕ) (γ : SL(2, ℤ)) : ZMod N × ZMod N :=
  (((γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ZMod N), ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ZMod N))

theorem matrix_lem_90 (g : SL(2, ℤ)) :
    ((Matrix.SpecialLinearGroup.mapGL ℝ g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      Matrix.of fun i j => (((g : Matrix (Fin 2) (Fin 2) ℤ) i j : ℤ) : ℝ) := by
  ext i j
  rfl

theorem matrix_mem_lem_5 (n : ℕ) (δ : SL(2, ℤ))
    (h : ((n + 1 : ℕ) : ℤ) ∣ (δ : Matrix (Fin 2) (Fin 2) ℤ) 1 0) :
    Matrix.SpecialLinearGroup.mapGL ℝ δ ∈ aux_sym_9917 n := by
  obtain ⟨c, hc⟩ := h
  have aux_sym_6395 : (δ : Matrix (Fin 2) (Fin 2) ℤ).det = 1 := δ.2
  rw [Matrix.det_fin_two, hc] at aux_sym_6395
  let δ' : SL(2, ℤ) := ⟨!![(δ : Matrix (Fin 2) (Fin 2) ℤ) 0 0,
      ((n + 1 : ℕ) : ℤ) * (δ : Matrix (Fin 2) (Fin 2) ℤ) 0 1; c, (δ : Matrix (Fin 2) (Fin 2) ℤ) 1 1],
    by rw [Matrix.det_fin_two_of]; linear_combination aux_sym_6395⟩
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, inv_inv, ConjAct.toConjAct_smul]
  refine ⟨δ', ?_⟩
  rw [eq_mul_inv_iff_mul_eq]
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, matrix_lem_90, matrix_lem_90, matrix_eq_lem_35]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [δ', Matrix.mul_apply, Fin.sum_univ_two, hc] <;> ring

theorem aux_eq_lem_6257 (n : ℕ) (γ γ' : SL(2, ℤ)) (h : aux_sym_139 (n + 1) γ = aux_sym_139 (n + 1) γ') :
    matrixDef_139 n γ = matrixDef_139 n γ' := by
  unfold matrixDef_139
  refine QuotientGroup.eq.mpr ?_
  rw [Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv, ← map_inv, ← map_mul]
  apply matrix_mem_lem_5
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp only [aux_sym_139, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
  push_cast
  rw [← h1, ← h2]
  ring

theorem card_le_lem_291 (n : ℕ) : Nat.card (aux_sym_2117 n) ≤ (n + 1) ^ 2 := by
  have hinj : Function.Injective
      (fun q : aux_sym_2117 n => aux_sym_139 (n + 1) (Classical.choose (rep n q))) := by
    intro q q' hq
    calc q = matrixDef_139 n (Classical.choose (rep n q)) := Classical.choose_spec (rep n q)
      _ = matrixDef_139 n (Classical.choose (rep n q')) := aux_eq_lem_6257 n _ _ hq
      _ = q' := (Classical.choose_spec (rep n q')).symm
  have h := Nat.card_le_card_of_injective _ hinj
  rw [Nat.card_prod, Nat.card_zmod] at h
  rw [sq]
  exact h

theorem poly_eq_of_complex_lem_8 (a b : ℂ) (hb : b ≠ 0) :
    (Polynomial.C a - Polynomial.C b * Polynomial.X).natDegree = 1 ∧
      (Polynomial.C a - Polynomial.C b * Polynomial.X).leadingCoeff = -b := by
  have e : Polynomial.C a - Polynomial.C b * Polynomial.X =
      Polynomial.C (-b) * Polynomial.X + Polynomial.C a := by
    rw [Polynomial.C_neg]; ring
  rw [e]
  exact ⟨Polynomial.natDegree_linear (neg_ne_zero.mpr hb),
    Polynomial.leadingCoeff_linear (neg_ne_zero.mpr hb)⟩

theorem aux_ne_zero_lem_613 (n : ℕ) (q : aux_sym_2117 n) (τ : ℍ) : aux_sym_9137 auxDef_1517 n q τ ≠ 0 := by
  obtain ⟨γ, rfl⟩ := rep n q
  rw [eq_of_complex_lem_869, aux_eq_lem_1555]
  exact mul_ne_zero (aux_ne_zero_lem_897 n γ τ) (discriminant_ne_zero _)

theorem card_coeff_ne_zero_lem (n : ℕ) (τ : ℍ) : (polyComplexProdDef n τ).coeff (Nat.card (aux_sym_2117 n)) ≠ 0 := by
  let _ := Fintype.ofFinite (aux_sym_2117 n)
  have hd : ∀ q : aux_sym_2117 n, (Polynomial.C (aux_sym_9137 aux_sym_2639 n q τ) - Polynomial.C (aux_sym_9137 auxDef_1517 n q τ) *
      Polynomial.X).natDegree = 1 ∧ (Polynomial.C (aux_sym_9137 aux_sym_2639 n q τ) - Polynomial.C (aux_sym_9137 auxDef_1517 n q τ) *
      Polynomial.X).leadingCoeff = -aux_sym_9137 auxDef_1517 n q τ := fun q => poly_eq_of_complex_lem_8 _ _ (aux_ne_zero_lem_613 n q τ)
  have aux_sym_8036 : ∀ q ∈ (Finset.univ : Finset (aux_sym_2117 n)), (Polynomial.C (aux_sym_9137 aux_sym_2639 n q τ) -
      Polynomial.C (aux_sym_9137 auxDef_1517 n q τ) * Polynomial.X) ≠ 0 := by
    intro q _ h0
    have := (hd q).1
    rw [h0, Polynomial.natDegree_zero] at this
    exact zero_ne_one this
  have aux_sym_8921 : (polyComplexProdDef n τ).natDegree = Nat.card (aux_sym_2117 n) := by
    rw [polyComplexProdDef, Polynomial.natDegree_prod _ _ aux_sym_8036, Nat.card_eq_fintype_card]
    simp [fun q => (hd q).1]
  rw [← aux_sym_8921, Polynomial.coeff_natDegree, polyComplexProdDef, Polynomial.leadingCoeff_prod,
    Finset.prod_ne_zero_iff]
  intro q _
  rw [(hd q).2]
  exact neg_ne_zero.mpr (aux_ne_zero_lem_613 n q τ)

theorem card_coeff_lem (n : ℕ) (τ : ℍ) (i : ℕ) :
    ((AuxNs3026 n).coeff i).eval (aux_sym_1422.aux_sym_8934 τ) =
      (polyComplexProdDef n τ).coeff i * (discriminant τ ^ Nat.card (aux_sym_2117 n))⁻¹ := by
  have e : (AuxNs3026 n).map (Polynomial.evalRingHom (aux_sym_1422.aux_sym_8934 τ)) =
      polyComplexProdDef n τ * Polynomial.C (discriminant τ ^ Nat.card (aux_sym_2117 n))⁻¹ := by
    apply Polynomial.funext
    intro y
    rw [Polynomial.map_evalRingHom_eval, poly_card_of_complex_lem, Polynomial.eval_mul, Polynomial.eval_C,
      div_eq_mul_inv]
  have := congrArg (fun p => Polynomial.coeff p i) e
  simp only [Polynomial.coeff_map, Polynomial.coe_evalRingHom, Polynomial.coeff_mul_C] at this
  exact this

theorem eq_of_complex_lem_1036 (x : ℂ) : ∃ τ : ℍ, aux_sym_1422.aux_sym_8934 τ = x := aux_sym_1422.J.aux_lem_4689 x

theorem poly_complex_ne_zero_lem_2 (n : ℕ) : ∃ c : ℂ, c ≠ 0 ∧ (AuxNs3026 n).coeff (Nat.card (aux_sym_2117 n)) = Polynomial.C c := by
  set p := (AuxNs3026 n).coeff (Nat.card (aux_sym_2117 n))
  have aux_sym_5102 : ∀ x : ℂ, p.eval x ≠ 0 := by
    intro x
    obtain ⟨τ, rfl⟩ := eq_of_complex_lem_1036 x
    rw [card_coeff_lem]
    exact mul_ne_zero (card_coeff_ne_zero_lem n τ) (inv_ne_zero (pow_ne_zero _ (discriminant_ne_zero τ)))
  have h0 : p.natDegree = 0 := by
    by_contra h
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_root p (by
      rw [Polynomial.degree_eq_natDegree (fun h' => by rw [h'] at h; exact h rfl)]
      exact_mod_cast h)
    exact aux_sym_5102 z (by rw [Polynomial.IsRoot.def] at hz; exact hz)
  refine ⟨p.coeff 0, ?_, Polynomial.eq_C_of_natDegree_eq_zero h0⟩
  intro hc
  apply aux_sym_5102 0
  rw [Polynomial.eq_C_of_natDegree_eq_zero h0, hc, Polynomial.eval_C]

theorem poly_card_le_lem_8 (n : ℕ) : (AuxNs3026 n).natDegree ≤ Nat.card (aux_sym_2117 n) := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro i hi
  apply Polynomial.funext
  intro x
  obtain ⟨τ, rfl⟩ := eq_of_complex_lem_1036 x
  rw [card_coeff_lem, Polynomial.eval_zero,
    Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (poly_card_le_lem_4 n τ) (by exact_mod_cast hi)),
    zero_mul]

theorem poly_card_le_lem_14 (n i : ℕ) : ((AuxNs3026 n).coeff i).natDegree ≤ Nat.card (aux_sym_2117 n) := by
  rw [AuxNs3026, Polynomial.finsetSum_coeff]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ => ?_
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_map]
  refine (Polynomial.natDegree_mul_C_le _ _).trans ?_
  exact (Classical.choose_spec (poly_complex_le_lem_7 _ (aux_sym_349 n k))).1

theorem poly_iff_of_complex_lem (n : ℕ) (x y : ℂ) :
    Polynomial.evalEval x y (AuxNs3026 n) = 0 ↔ aux_sym_1422.complexDef_349 (n + 1) x y := by
  have hΔ : ∀ τ : ℍ, discriminant τ ^ Nat.card (aux_sym_2117 n) ≠ 0 :=
    fun τ => pow_ne_zero _ (discriminant_ne_zero τ)
  constructor
  · intro h
    obtain ⟨τ, rfl⟩ := aux_sym_1422.J.aux_lem_4689 x
    rw [poly_card_of_complex_lem, div_eq_zero_iff, or_iff_left (hΔ τ), eval_iff_of_complex_lem_2] at h
    obtain ⟨γ, hγ⟩ := h
    refine ⟨γ⁻¹ • τ, aux_sym_533 n • (γ⁻¹ • τ), ?_, ?_, hγ.symm⟩
    · exact complex_eq_lem_240 n _
    · exact ((aux_sym_1422.J.MatrixComplexNs16.matrix_complex_eq_lem_4 γ⁻¹ τ).1).symm
  · rintro ⟨σ, σ', hσ', rfl, rfl⟩
    rw [poly_card_of_complex_lem, div_eq_zero_iff, or_iff_left (hΔ σ), eval_iff_of_complex_lem_2]
    refine ⟨1, ?_⟩
    have h1 : aux_sym_533 n • ((1 : SL(2, ℤ))⁻¹ • σ) = σ' := by
      apply UpperHalfPlane.ext
      rw [inv_one, one_smul, complex_eq_lem_240, hσ']
    rw [h1]

theorem aux_lem_31671 : aux_sym_2662.AuxNs5951.AuxNs474 := by
  intro N hN
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  obtain ⟨c, hc0, hc⟩ := poly_complex_ne_zero_lem_2 n
  have aux_sym_8921 : (AuxNs3026 n).natDegree = Nat.card (aux_sym_2117 n) := by
    refine le_antisymm (poly_card_le_lem_8 n) (Polynomial.le_natDegree_of_ne_zero ?_)
    rw [hc]
    exact Polynomial.C_ne_zero.mpr hc0
  refine ⟨Nat.card (aux_sym_2117 n), AuxNs3026 n * Polynomial.C (Polynomial.C c⁻¹), ?_, ?_, ?_, ?_, ?_⟩
  · calc Nat.card (aux_sym_2117 n) ≤ (n + 1) ^ 2 := card_le_lem_291 n
      _ ≤ (n + 1) ^ 4 := Nat.pow_le_pow_right (Nat.succ_pos n) (by norm_num)
  · rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      Polynomial.leadingCoeff, aux_sym_8921, hc, ← Polynomial.C_mul, mul_inv_cancel₀ hc0, Polynomial.C_1]
  · exact (Polynomial.natDegree_mul_C_le _ _).trans (poly_card_le_lem_8 n)
  · intro i
    rw [Polynomial.coeff_mul_C]
    exact (Polynomial.natDegree_mul_C_le _ _).trans (poly_card_le_lem_14 n i)
  · intro x y
    rw [Polynomial.evalEval_mul, Polynomial.evalEval_C, Polynomial.eval_C,
      mul_eq_zero, or_iff_left (inv_ne_zero hc0)]
    exact poly_iff_of_complex_lem n x y

end

end aux_sym_2662.AuxNs5951.PolyMatrixNs17
