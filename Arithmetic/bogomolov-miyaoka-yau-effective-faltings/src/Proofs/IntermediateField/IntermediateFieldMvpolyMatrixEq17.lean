import Proofs.IntermediateField.IntermediateFieldValuationMvpolyEqZero3
import Proofs.IntermediateField.IntermediateFieldMvpolyFinrank21

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs4727

open Module AuxNs6291 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

theorem det_prod_eq_of_matrix_lem_2 {K σ : Type} [Field K] [Fintype σ] [DecidableEq σ] (o : aux_sym_1238 σ)
    (A : Matrix σ σ K) (h : ∀ i j, aux_sym_8865 o i j → A i j = 0) : A.det = ∏ i, A i i := by
  let _ : LinearOrder σ := LinearOrder.lift' (fun i => o.toSyn (Finsupp.single i 1))
    fun i j hij => Finsupp.single_left_injective one_ne_zero (o.toSyn.injective hij)
  convert Matrix.det_of_isLowerTriangular A (fun i j hij => h i j hij)

theorem det_le_of_matrix_lem_13 {K σ : Type} [Field K] [Fintype σ] [DecidableEq σ] (V : ValuationSubring K)
    (C : Matrix σ σ K) (h : ∀ i j, C i j ∈ V) : V.valuation C.det ≤ 1 := by
  have hC : C = V.subtype.mapMatrix (Matrix.of fun i j => (⟨C i j, h i j⟩ : V)) := by
    ext i j; rfl
  rw [hC, ← RingHom.map_det]
  exact V.valuation_le_one _

theorem matrix_det_le_of_sum_lem {K W σ : Type} [Field K] [AddCommGroup W] [Module K W] [Fintype σ]
    [DecidableEq σ] (V : ValuationSubring K) (e : Basis σ K W) (u u' : σ → W)
    (h : ∀ i, ∃ c : σ → K, (∀ j, c j ∈ V) ∧ u' i = ∑ j, c j • u j) :
    V.valuation (Matrix.of fun i j => e.repr (u' i) j).det ≤
      V.valuation (Matrix.of fun i j => e.repr (u i) j).det := by
  choose c hc hu using h
  have hm : (Matrix.of fun i j => e.repr (u' i) j) =
      Matrix.of c * Matrix.of fun i j => e.repr (u i) j := by
    ext i k
    simp [Matrix.mul_apply, hu i, map_sum, Finsupp.finsetSum_apply]
  rw [hm, Matrix.det_mul, map_mul]
  exact mul_le_of_le_one_left' (det_le_of_matrix_lem_13 V _ fun i j => hc i j)

theorem matrix_det_eq_lem_57 {K W σ : Type} [Field K] [IsAlgClosed K] [AddCommGroup W] [Module K W]
    [Fintype σ] [DecidableEq σ] (V : ValuationSubring K) (e : Basis σ K W) (o : aux_sym_1238 σ)
    (M : σ → AuxNs190 K)
    (u : σ → W) (h1 : ∀ i j, aux_sym_8865 o i j → e.repr (u i) j = 0)
    (h2 : ∀ i, V.valuation (e.repr (u i) i) = aux_decl_53 (M i) V) :
    V.valuation (Matrix.of fun i j => e.repr (u i) j).det = aux_decl_53 (∑ i, M i) V := by
  rw [det_prod_eq_of_matrix_lem_2 o _ (fun i j hij => by simpa using h1 i j hij), map_prod, sum_lem_74]
  simp [h2]

theorem aux_lem_16583 : auxDef_7397 := by
  intro hF L Ω K _ _ _ _ _ t x hL hx W σ _ _ _ o G e M hC o' M' hC' V hV
  have := hx.closed
  obtain ⟨w, hw, hg⟩ := hF L Ω K t x hL hx W σ o G e M hC V hV
  obtain ⟨w', hw', hg'⟩ := hF L Ω K t x hL hx W σ o' G e M' hC' V hV
  rw [← matrix_det_eq_lem_57 V e o M w (fun i j => (hw i).2.1 j) (fun i => (hw i).2.2),
    ← matrix_det_eq_lem_57 V e o' M' w' (fun i j => (hw' i).2.1 j) (fun i => (hw' i).2.2)]
  exact le_antisymm (matrix_det_le_of_sum_lem V e w' w fun i => hg' (w i) (hw i).1)
    (matrix_det_le_of_sum_lem V e w w' fun i => hg (w' i) (hw' i).1)

end aux_sym_5167.AuxNs6225.AuxNs4727
