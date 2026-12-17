module

public import Proofs.Measure.MeasurePolySubmodule2
public import Proofs.Measure.MeasurePolyMatrixEq22
public import Proofs.Polynomial.PolyMatrixDet58
public import Proofs.Polynomial.PolyMatrixFinset9
public import Proofs.Matrix.MatrixDetFinsetIff
public import Proofs.MvPolynomial.MvpolyPolyMatrix161
public import Proofs.Polynomial.PolyMatrixDet46
public import Proofs.Polynomial.PolyMatrixDetIff10

@[expose] public section

noncomputable section
open MeasureTheory Polynomial
open scoped BigOperators NumberField NNReal ENNReal

namespace aux_sym_10207.AuxNs214.aux_sym_7961.AuxNs5982

open aux_sym_4249

namespace AuxNs5382

section AuxNs5246
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K}

theorem aux_le_lem_8882 {U U' : ℕ → M.Sub Unit} (hU : ∀ j, U j ≤ U' j) (e : ℕ) :
    aux_sym_10033.AuxNs2650.aux_sym_140 U e ≤ aux_sym_10033.AuxNs2650.aux_sym_140 U' e := by
  rw [AuxStruct26.Sub.aux_iff_lem_16]
  intro x hx
  simp only [aux_sym_10033.AuxNs2650.aux_sym_140] at hx ⊢
  rw [aux_sym_10033.aux_iff_lem_857] at hx ⊢
  exact fun j => AuxStruct26.Sub.aux_iff_lem_16.mp (hU j) (hx j)

theorem le_of_matrix_lem_48 (g : Matrix (Fin 2) (Fin 2) K) {U U' : ℕ → M.Sub Unit} (hU : ∀ j, U j ≤ U' j) (e : ℕ) :
    aux_sym_10033.AuxNs2650.aux_sym_118 g U e ≤ aux_sym_10033.AuxNs2650.aux_sym_118 g U' e :=
  AuxStruct26.Sub.aux_lem_91 _ (aux_le_lem_8882 hU e)

theorem eq_of_matrix_det_lem_5 {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (e : ℕ) :
    aux_sym_10033.AuxNs2650.aux_sym_118 g (fun _ => (⊤ : M.Sub Unit)) e = ⊤ := by
  have hf : aux_sym_10033.AuxNs2650.aux_sym_140 (fun _ => (⊤ : M.Sub Unit)) e = ⊤ := by
    apply top_unique
    rw [AuxStruct26.Sub.aux_iff_lem_16]
    intro x _
    simp only [aux_sym_10033.AuxNs2650.aux_sym_140]
    rw [aux_sym_10033.aux_iff_lem_857]
    intro j
    rw [AuxStruct26.Sub.aux_eq_lem_252]
    exact Submodule.mem_top
  show (aux_sym_10033.AuxNs2650.aux_sym_140 _ e).map (aux_sym_10033.matrixDef_277 g e) = ⊤
  rw [hf, aux_sym_10033.AuxNs6545.eq_of_det_lem_6 hg, AuxStruct26.Sub.eq_of_matrix_lem_10]

theorem aux_eq_lem_16022 {U : ℕ → M.Sub Unit} {q : ℕ} (hU : ∀ j < q, U j = ⊥) :
    aux_sym_10033.AuxNs2650.aux_sym_140 U q = ⊥ := by
  apply le_bot_iff.mp
  rw [AuxStruct26.Sub.aux_iff_lem_16]
  intro x hx
  simp only [aux_sym_10033.AuxNs2650.aux_sym_140] at hx
  rw [aux_sym_10033.aux_iff_lem_857] at hx
  rw [AuxStruct26.Sub.aux_eq_lem_65, Submodule.mem_bot]
  funext j
  have := hx j
  rw [hU j j.2, AuxStruct26.Sub.aux_eq_lem_65, Submodule.mem_bot] at this
  exact congrFun this ()

theorem le_of_poly_matrix_lem_3 {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {U : ℕ → M.Sub Unit} {m e e' e'' : ℕ}
    (hU : ∀ j, U (j + m) = ⊤) (Q : K[X]) (hQ : Q.natDegree + e ≤ e') (he : e'' = e' + m) :
    (⊤ : M.Sub (Fin e)).map (aux_sym_10033.polyMatrixCoeffDef_3 (aux_sym_10033.polyMatrixDef_9 g 0 ^ m * Q) e e'') ≤ aux_sym_10033.AuxNs2650.aux_sym_118 g U e'' := by
  rw [← aux_sym_10033.AuxNs777.eq_of_poly_lem_68 (aux_sym_10033.polyMatrixDef_9 g 0 ^ m) hQ e'', ← AuxStruct26.Sub.aux_eq_lem_195]
  refine (AuxStruct26.Sub.aux_lem_91 _ le_top).trans ?_
  rw [AuxStruct26.Sub.iff_of_matrix_lem_7, aux_sym_9833.eq_of_matrix_det_lem_59 hg m U e' e'' he]
  have : (fun j => U (j + m)) = fun _ => ⊤ := funext hU
  rw [this, eq_of_matrix_det_lem_5 hg]

theorem eq_zero_of_matrix_lem {n : ℕ} (B : Matrix (Fin n) (Fin n) K) (hB : ∀ i j : Fin n, i < j → B i j = 0)
    (hd : ∀ i, B i i ≠ 0) (x : Fin n → M.W) (hx : aux_sym_47 M.W B x = 0) : x = 0 := by
  have aux_sym_6395 : IsUnit B.det := by
    rw [Matrix.det_of_lowerTriangular B (by intro i j hij; exact hB i j (OrderDual.toDual_lt_toDual.mp hij))]
    exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => hd i)
  calc x = aux_sym_47 M.W (B⁻¹ * B) x := by rw [Matrix.nonsing_inv_mul B aux_sym_6395, aux_sym_324]
    _ = 0 := by rw [aux_sym_10662, hx, map_zero]

theorem eq_zero_of_matrix_det_lem_20 {k : ℕ} (g : Fin k → Matrix (Fin 2) (Fin 2) K) (hg : ∀ v, (g v).det ≠ 0)
    (aux_sym_6434 : Pairwise fun v w => g v 0 0 * g w 0 1 ≠ g v 0 1 * g w 0 0) (q N : ℕ)
    (hN : N = 0 + ∑ _v : Fin k, q) (x : Fin N → M.W) (hx : ∀ v, aux_sym_47 M.W (aux_sym_10033.matrixDef_76 (g v) q N) x = 0) :
    x = 0 := by
  subst hN
  obtain ⟨-, aux_sym_5181⟩ := aux_sym_10033.matrix_sum_of_det_lem (M := M) g hg aux_sym_6434 (fun _ => q) 0
  have aux_sym_5952 : aux_sym_47 M.W (fun (i : Σ _v : Fin k, Fin q) (j : Fin (0 + ∑ _v : Fin k, q)) =>
      aux_sym_10033.matrixDef_76 (g i.1) q (0 + ∑ _v : Fin k, q) i.2 j) x = 0 := by
    funext ⟨v, i⟩
    have := congrFun (hx v) i
    simp only [aux_sym_9294, Pi.zero_apply] at this ⊢
    exact this
  have key : ∀ S T : M.Sub (Fin (0 + ∑ _v : Fin k, q)), S = T → x ∈ S.1 → x ∈ T.1 := fun S T e hS => e ▸ hS
  have hm := key _ _ aux_sym_5181 (AuxStruct26.Sub.iff_of_matrix_lem.mpr (by rw [AuxStruct26.Sub.aux_eq_lem_65, Submodule.mem_bot]; exact aux_sym_5952))
  rw [AuxStruct26.Sub.aux_sym_206] at hm
  obtain ⟨y, -, rfl⟩ := hm
  funext j
  simp [aux_sym_9294]

end AuxNs5246

end AuxNs5382

end aux_sym_10207.AuxNs214.aux_sym_7961.AuxNs5982
