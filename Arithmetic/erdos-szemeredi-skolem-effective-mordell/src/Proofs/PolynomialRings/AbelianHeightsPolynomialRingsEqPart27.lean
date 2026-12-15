module

public import Proofs.PolynomialRings.AbelianHeightsMatrixDetExists

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix Complex MvPolynomial

variable {g : ℕ}

private lemma polynomial_rings_eq_of_matrix_lem_126 {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm)
    {u α' w β' b matrix_det_ne_zero_of_lin_indep_lem_4 v : Fin g → ℂ} (hw : w = u + α') (hb : matrix_det_ne_zero_of_lin_indep_lem_4 = β' + b)
    (core_arithmetic_eq_lem_15176 : v = τ *ᵥ α' + β' + b) :
    exp (Real.pi * I * (w ⬝ᵥ τ *ᵥ w) + 2 * Real.pi * I * (w ⬝ᵥ matrix_det_ne_zero_of_lin_indep_lem_4)) =
      exp (Real.pi * I * (α' ⬝ᵥ τ *ᵥ α') + 2 * Real.pi * I * (α' ⬝ᵥ (β' + b))) *
        exp (Real.pi * I * (u ⬝ᵥ τ *ᵥ u) + 2 * Real.pi * I * (u ⬝ᵥ v)) := by
  subst hw hb core_arithmetic_eq_lem_15176
  have hsym : α' ⬝ᵥ τ *ᵥ u = u ⬝ᵥ τ *ᵥ α' := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hτ.eq, dotProduct_comm]
  rw [← exp_add]
  congr 1
  simp only [mulVec_add, dotProduct_add, add_dotProduct]
  linear_combination (Real.pi * I) * hsym

private lemma polynomial_rings_lt_lem_2 {m : ℕ} (hm : 0 < m) (a b : Fin 2) :
    m * ((a : ℕ) + 2 * (b : ℕ)) < 4 * m := by
  fin_cases a <;> fin_cases b <;> simp <;> omega

private def polynomialRingsDef_318 {m : ℕ} (hm : 0 < m) (e h : CoreArithmeticNs3768 g 2) :
    CoreArithmeticNs3768 g (4 * m) :=
  (fun j => ⟨m * ((e.1 j : ℕ) + 2 * (h.1 j : ℕ)), polynomial_rings_lt_lem_2 hm _ _⟩,
    fun j => ⟨m * ((e.2 j : ℕ) + 2 * (h.2 j : ℕ)), polynomial_rings_lt_lem_2 hm _ _⟩)

private def IsMatrixLtPred34 (τ : Matrix (Fin g) (Fin g) ℂ) (e : CoreArithmeticNs3768 g 2) : Fin g → ℂ :=
  τ *ᵥ (fun j => ((e.1 j : ℕ) : ℂ) / 4) + fun j => ((e.2 j : ℕ) : ℂ) / 4

private lemma polynomial_rings_eq_lem_4874 {m : ℕ} (hm : 0 < m) (e h : CoreArithmeticNs3768 g 2) :
    polynomialRingsDef_768 (4 * m) (polynomialRingsDef_318 hm e h) = (fun j => (e.1 j : ℕ), fun j => (e.2 j : ℕ)) := by
  have key : ∀ a b : Fin 2, 4 * (m * ((a : ℕ) + 2 * (b : ℕ))) / (4 * m) % 2 = a := by
    intro a b
    rw [← mul_assoc, Nat.mul_div_cancel_left _ (by omega)]
    omega
  ext j
  · exact key (e.1 j) (h.1 j)
  · exact key (e.2 j) (h.2 j)

private lemma polynomial_rings_prop_lem_776 {m : ℕ} (hm : 0 < m) (e h : CoreArithmeticNs3768 g 2) :
    IsPolynomialRingsDvdPred2 (4 * m) (polynomialRingsDef_318 hm e h) := by
  intro j
  refine ⟨⟨(e.1 j : ℕ) + 2 * (h.1 j : ℕ), ?_⟩, ⟨(e.2 j : ℕ) + 2 * (h.2 j : ℕ), ?_⟩⟩ <;>
    simp only [polynomialRingsDef_318] <;> ring

private lemma exp_sum_eq_lem {m : ℕ} (hm : 0 < m) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : τ.IsSymm) (e h : CoreArithmeticNs3768 g 2) :
    ∃ K : ℂ, K ≠ 0 ∧ matrixDef_668 (4 * m) τ (polynomialRingsDef_318 hm e h) =
      K * matrixDef_362 2 τ (IsMatrixLtPred34 τ e) h := by
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  set α' : Fin g → ℂ := fun j => ((e.1 j : ℕ) : ℂ) / 4
  set β' : Fin g → ℂ := fun j => ((e.2 j : ℕ) : ℂ) / 4
  set b : Fin g → ℂ := fun j => ((h.2 j : ℕ) : ℂ) / 2
  refine ⟨exp (Real.pi * I * (α' ⬝ᵥ τ *ᵥ α') + 2 * Real.pi * I * (α' ⬝ᵥ (β' + b))),
    exp_ne_zero _, ?_⟩
  unfold matrixDef_668 matrixDef_362
  rw [← tsum_mul_left]
  refine tsum_congr fun n => polynomial_rings_eq_of_matrix_lem_126 hτ ?_ ?_ ?_
  · funext j
    simp only [polynomialRingsDef_318, Pi.add_apply, α']
    push_cast
    field_simp
    ring
  · funext j
    simp only [polynomialRingsDef_318, Pi.add_apply, Pi.zero_apply, β', b]
    push_cast
    field_simp
    ring
  · funext j
    simp only [IsMatrixLtPred34, Pi.add_apply, α', β', b]
    push_cast
    ring

public theorem polynomial_rings_eq_lem_938 : IsPolynomialRingsEqPred68 := by
  intro H g M hM h4 τ hτ
  obtain ⟨m, rfl⟩ := h4
  have hm : 0 < m := by omega
  choose IsCoreArithmeticExistsPred526 prop_fld_1984 using fun e : CoreArithmeticNs3768 g 2 => H g τ hτ (IsMatrixLtPred34 τ e)
  refine ⟨Finset.univ.image fun e => polynomialRingsDef_318 hm e (IsCoreArithmeticExistsPred526 e), ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro c hc
    obtain ⟨e, -, rfl⟩ := Finset.mem_image.mp hc
    exact polynomial_rings_prop_lem_776 hm e (IsCoreArithmeticExistsPred526 e)
  · intro c hc
    obtain ⟨e, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hc)
    rw [polynomial_rings_eq_lem_4874]
    exact fun j => ⟨(e.1 j).isLt, (e.2 j).isLt⟩
  · intro c hc c' hc' hcc
    obtain ⟨e, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hc)
    obtain ⟨e', -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hc')
    rw [polynomial_rings_eq_lem_4874, polynomial_rings_eq_lem_4874, Prod.mk.injEq] at hcc
    have : e = e' := Prod.ext (funext fun j => Fin.ext (congrFun hcc.1 j))
      (funext fun j => Fin.ext (congrFun hcc.2 j))
    rw [this]
  · intro p hp
    let e : CoreArithmeticNs3768 g 2 := (fun j => ⟨p.1 j, (hp j).1⟩, fun j => ⟨p.2 j, (hp j).2⟩)
    refine ⟨polynomialRingsDef_318 hm e (IsCoreArithmeticExistsPred526 e), Finset.mem_coe.mpr (Finset.mem_image_of_mem _
      (Finset.mem_univ e)), ?_⟩
    rw [polynomial_rings_eq_lem_4874]
  · simp only [mvpolyPolyProdDef_52, map_prod, eval_X, matrixDef_484]
    refine Finset.prod_ne_zero_iff.mpr fun c hc => ?_
    obtain ⟨e, -, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨K, hK, hθ⟩ := exp_sum_eq_lem hm hτ.1 e (IsCoreArithmeticExistsPred526 e)
    rw [hθ]
    exact mul_ne_zero hK (prop_fld_1984 e)

end Arithmetic2.AbelianHeights
