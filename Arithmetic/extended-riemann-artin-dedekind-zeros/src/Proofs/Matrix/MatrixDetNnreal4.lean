module

public import Proofs.Measure.MeasurePolyMatrixLe10
public import Proofs.Measure.MeasurePolyFilterLe7
public import Proofs.Measure.MeasurePolyTendstoLe3
public import Proofs.Measure.MeasurePolyMatrixEq22

@[expose] public section

noncomputable section
open scoped NNReal
namespace aux_sym_9833
open aux_sym_4249 aux_sym_10020 aux_sym_4249.aux_sym_10033

variable {K : Type} [Field K] {M : aux_sym_3844.{0} K}

open Classical in
def auxDef_10989 (g : Matrix (Fin 2) (Fin 2) K) : OnePoint K :=
  if g 0 0 = 0 then OnePoint.infty else OnePoint.some (-(g 0 1) / g 0 0)

theorem eq_zero_of_matrix_lem_51 (g : Matrix (Fin 2) (Fin 2) K) :
    g 0 0 * (aux_sym_283 (auxDef_10989 g)).1 + g 0 1 * (aux_sym_283 (auxDef_10989 g)).2 = 0 := by
  unfold auxDef_10989
  by_cases h : g 0 0 = 0
  · rw [if_pos h]
    simp [aux_sym_283, h]
  · rw [if_neg h]
    simp only [aux_sym_283, OnePoint.elim_some]
    field_simp
    ring

private theorem aux_ne_zero_lem_515 (s : OnePoint K) : aux_sym_283 s ≠ 0 := by
  induction s using OnePoint.rec with
  | infty => simp [aux_sym_283]
  | coe a => simp [aux_sym_283]

theorem eq_of_matrix_det_lem_16 {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) :
    ∃ a : K, aux_sym_439 (auxDef_10989 g) 0 = a • g 0 := by
  unfold auxDef_10989
  by_cases h : g 0 0 = 0
  · have aux_sym_3145 : g 0 1 ≠ 0 := by
      intro h1
      apply hg
      rw [Matrix.det_fin_two, h, h1]
      ring
    refine ⟨(g 0 1)⁻¹, ?_⟩
    rw [if_pos h]
    ext j
    fin_cases j <;> simp [aux_sym_439, h, aux_sym_3145]
  · refine ⟨(g 0 0)⁻¹, ?_⟩
    rw [if_neg h]
    ext j
    fin_cases j <;> simp [aux_sym_439, h] <;> field_simp

theorem aux_injective_lem_186 {k : ℕ} (D : AuxStruct29 M k) : Function.Injective fun v => auxDef_10989 (D.g v) := by
  intro v w hvw
  by_contra aux_sym_8036
  apply D.aux_sym_6434 aux_sym_8036
  have h1 := eq_zero_of_matrix_lem_51 (D.g v)
  have h2 := eq_zero_of_matrix_lem_51 (D.g w)
  simp only at hvw
  rw [← hvw] at h2
  have aux_sym_2202 := aux_ne_zero_lem_515 (auxDef_10989 (D.g v))
  have e1 : (D.g v 0 0 * D.g w 0 1 - D.g v 0 1 * D.g w 0 0) * (aux_sym_283 (auxDef_10989 (D.g v))).1 = 0 := by
    linear_combination D.g w 0 1 * h1 - D.g v 0 1 * h2
  have e2 : (D.g v 0 0 * D.g w 0 1 - D.g v 0 1 * D.g w 0 0) * (aux_sym_283 (auxDef_10989 (D.g v))).2 = 0 := by
    linear_combination D.g v 0 0 * h2 - D.g w 0 0 * h1
  by_cases hp1 : (aux_sym_283 (auxDef_10989 (D.g v))).1 = 0
  · have hp2 : (aux_sym_283 (auxDef_10989 (D.g v))).2 ≠ 0 := fun h => aux_sym_2202 (Prod.ext hp1 h)
    have := (mul_eq_zero.1 e2).resolve_right hp2
    linear_combination this
  · have := (mul_eq_zero.1 e1).resolve_right hp1
    linear_combination this

theorem eq_of_matrix_det_lem_11 (c : AuxStruct209 M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (z : M.F) :
    c.aux_sym_281 (aux_sym_439 (auxDef_10989 g)) z = c.aux_sym_281 g z := by
  obtain ⟨a, ha⟩ := eq_of_matrix_det_lem_16 hg
  have hg' : (aux_sym_439 (auxDef_10989 g)).det ≠ 0 := by
    rw [det_eq_lem_43]
    exact one_ne_zero
  have aux_sym_5024 : ∀ t, (c.step t).aux_sym_281 (aux_sym_439 (auxDef_10989 g)) z = (c.step t).aux_sym_281 g z := fun t =>
    AuxNs4727.aux_lem_22116 hg (c.step t) hg' ha z
  simp only [AuxStruct209.aux_sym_281, aux_sym_5024]

theorem aux_eq_lem_237 (Λ : AuxNs1460 K) (s : OnePoint K) : Λ.aux_sym_196 0 s = s := by
  induction s using OnePoint.rec <;> rfl

theorem aux_eq_lem_3043 {c c' : AuxStruct209 M} (h : c.step = c'.step) : c = c' := by
  cases c
  cases c'
  simp only at h
  subst h
  rfl

end aux_sym_9833
