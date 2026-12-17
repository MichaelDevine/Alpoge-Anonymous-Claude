module

public import Proofs.MvPolynomial.MvpolyMatrixDet71

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix Complex MvPolynomial

variable {g : ℕ}

private lemma exp_of_matrix_complex_lem_12 {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm)
    {u α' w β' b aux_sym_1749 v : Fin g → ℂ} (hw : w = u + α') (hb : aux_sym_1749 = β' + b)
    (aux_sym_6589 : v = τ *ᵥ α' + β' + b) :
    exp (Real.pi * I * (w ⬝ᵥ τ *ᵥ w) + 2 * Real.pi * I * (w ⬝ᵥ aux_sym_1749)) =
      exp (Real.pi * I * (α' ⬝ᵥ τ *ᵥ α') + 2 * Real.pi * I * (α' ⬝ᵥ (β' + b))) *
        exp (Real.pi * I * (u ⬝ᵥ τ *ᵥ u) + 2 * Real.pi * I * (u ⬝ᵥ v)) := by
  subst hw hb aux_sym_6589
  have hsym : α' ⬝ᵥ τ *ᵥ u = u ⬝ᵥ τ *ᵥ α' := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hτ.eq, dotProduct_comm]
  rw [← exp_add]
  congr 1
  simp only [mulVec_add, dotProduct_add, add_dotProduct]
  linear_combination (Real.pi * I) * hsym

private lemma aux_lt_lem_29 {m : ℕ} (hm : 0 < m) (a b : Fin 2) :
    m * ((a : ℕ) + 2 * (b : ℕ)) < 4 * m := by
  fin_cases a <;> fin_cases b <;> simp <;> omega

private def auxDef_3391 {m : ℕ} (hm : 0 < m) (e h : aux_sym_10374 g 2) :
    aux_sym_10374 g (4 * m) :=
  (fun j => ⟨m * ((e.1 j : ℕ) + 2 * (h.1 j : ℕ)), aux_lt_lem_29 hm _ _⟩,
    fun j => ⟨m * ((e.2 j : ℕ) + 2 * (h.2 j : ℕ)), aux_lt_lem_29 hm _ _⟩)

private def matrixComplexDef_136 (τ : Matrix (Fin g) (Fin g) ℂ) (e : aux_sym_10374 g 2) : Fin g → ℂ :=
  τ *ᵥ (fun j => ((e.1 j : ℕ) : ℂ) / 4) + fun j => ((e.2 j : ℕ) : ℂ) / 4

private lemma aux_eq_lem_10920 {m : ℕ} (hm : 0 < m) (e h : aux_sym_10374 g 2) :
    auxDef_8465 (4 * m) (auxDef_3391 hm e h) = (fun j => (e.1 j : ℕ), fun j => (e.2 j : ℕ)) := by
  have key : ∀ a b : Fin 2, 4 * (m * ((a : ℕ) + 2 * (b : ℕ))) / (4 * m) % 2 = a := by
    intro a b
    rw [← mul_assoc, Nat.mul_div_cancel_left _ (by omega)]
    omega
  ext j
  · exact key (e.1 j) (h.1 j)
  · exact key (e.2 j) (h.2 j)

private lemma aux_lem_12291 {m : ℕ} (hm : 0 < m) (e h : aux_sym_10374 g 2) :
    auxDef_6642 (4 * m) (auxDef_3391 hm e h) := by
  intro j
  refine ⟨⟨(e.1 j : ℕ) + 2 * (h.1 j : ℕ), ?_⟩, ⟨(e.2 j : ℕ) + 2 * (h.2 j : ℕ), ?_⟩⟩ <;>
    simp only [auxDef_3391] <;> ring

private lemma complex_lem_119 {m : ℕ} (hm : 0 < m) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : τ.IsSymm) (e h : aux_sym_10374 g 2) :
    ∃ K : ℂ, K ≠ 0 ∧ matrixComplexDef_138 (4 * m) τ (auxDef_3391 hm e h) =
      K * aux_sym_3667 2 τ (matrixComplexDef_136 τ e) h := by
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  set α' : Fin g → ℂ := fun j => ((e.1 j : ℕ) : ℂ) / 4
  set β' : Fin g → ℂ := fun j => ((e.2 j : ℕ) : ℂ) / 4
  set b : Fin g → ℂ := fun j => ((h.2 j : ℕ) : ℂ) / 2
  refine ⟨exp (Real.pi * I * (α' ⬝ᵥ τ *ᵥ α') + 2 * Real.pi * I * (α' ⬝ᵥ (β' + b))),
    exp_ne_zero _, ?_⟩
  unfold matrixComplexDef_138 aux_sym_3667
  rw [← tsum_mul_left]
  refine tsum_congr fun n => exp_of_matrix_complex_lem_12 hτ ?_ ?_ ?_
  · funext j
    simp only [auxDef_3391, Pi.add_apply, α']
    push_cast
    field_simp
    ring
  · funext j
    simp only [auxDef_3391, Pi.add_apply, Pi.zero_apply, β', b]
    push_cast
    field_simp
    ring
  · funext j
    simp only [matrixComplexDef_136, Pi.add_apply, α', β', b]
    push_cast
    ring

public theorem aux_lem_4544 : auxDef_1068 := by
  intro H g M hM h4 τ hτ
  obtain ⟨m, rfl⟩ := h4
  have hm : 0 < m := by omega
  choose aux_sym_10991 aux_sym_9291 using fun e : aux_sym_10374 g 2 => H g τ hτ (matrixComplexDef_136 τ e)
  refine ⟨Finset.univ.image fun e => auxDef_3391 hm e (aux_sym_10991 e), ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro c hc
    obtain ⟨e, -, rfl⟩ := Finset.mem_image.mp hc
    exact aux_lem_12291 hm e (aux_sym_10991 e)
  · intro c hc
    obtain ⟨e, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hc)
    rw [aux_eq_lem_10920]
    exact fun j => ⟨(e.1 j).isLt, (e.2 j).isLt⟩
  · intro c hc c' hc' hcc
    obtain ⟨e, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hc)
    obtain ⟨e', -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hc')
    rw [aux_eq_lem_10920, aux_eq_lem_10920, Prod.mk.injEq] at hcc
    have : e = e' := Prod.ext (funext fun j => Fin.ext (congrFun hcc.1 j))
      (funext fun j => Fin.ext (congrFun hcc.2 j))
    rw [this]
  · intro p hp
    let e : aux_sym_10374 g 2 := (fun j => ⟨p.1 j, (hp j).1⟩, fun j => ⟨p.2 j, (hp j).2⟩)
    refine ⟨auxDef_3391 hm e (aux_sym_10991 e), Finset.mem_coe.mpr (Finset.mem_image_of_mem _
      (Finset.mem_univ e)), ?_⟩
    rw [aux_eq_lem_10920]
  · simp only [mvpolyComplexFinsetDef_19, map_prod, eval_X, aux_sym_5297]
    refine Finset.prod_ne_zero_iff.mpr fun c hc => ?_
    obtain ⟨e, -, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨K, hK, hθ⟩ := complex_lem_119 hm hτ.1 e (aux_sym_10991 e)
    rw [hθ]
    exact mul_ne_zero hK (aux_sym_9291 e)

end aux_sym_5167.aux_sym_6953
