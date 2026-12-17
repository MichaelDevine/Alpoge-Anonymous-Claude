module
public import Proofs.MvPolynomial.MvpolyMatrixDet82
public import Proofs.General.AuxLeLemmas21
public import Proofs.MvPolynomial.MvpolyPolyMatrix83

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs2876
open MvPolynomial aux_sym_5167.V.aux_sym_7037 Fintype Matrix
open scoped Nat

def matrixDef_185 {R μ ι κ : Type} [Zero R] [DecidableEq μ] (A : Matrix μ ι R) (f : κ → R) :
    Matrix μ (ι ⊕ μ × κ) R :=
  Matrix.of fun m s => Sum.elim (fun i => A m i) (fun p => if m = p.1 then f p.2 else 0) s

theorem eq_of_matrix_ring_hom_lem {R S μ ι κ : Type} [CommRing R] [CommRing S] [DecidableEq μ] (ρ : R →+* S)
    (A : Matrix μ ι R) (f : κ → R) : (matrixDef_185 A f).map ρ = matrixDef_185 (A.map ρ) (ρ ∘ f) := by
  ext m s
  cases s with
  | inl i => simp [matrixDef_185]
  | inr p => by_cases h : m = p.1 <;> simp [matrixDef_185, h]

theorem sum_eq_of_matrix_lem_25 {R μ ι κ : Type} [CommRing R] [DecidableEq μ] [Fintype μ] [Fintype ι] [Fintype κ]
    (A : Matrix μ ι R) (f : κ → R) (v : ι ⊕ μ × κ → R) (m : μ) :
    (matrixDef_185 A f *ᵥ v) m = (A *ᵥ (v ∘ Sum.inl)) m + ∑ j, f j * v (Sum.inr (m, j)) := by
  simp [matrixDef_185, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type_right, ite_mul]

theorem aux_sym_6620 : auxDef_14104 := by
  intro G G' hL hS g σ μ ι κ _ _ _ _ A f hA hκ hf
  classical
  have hG := hL.1
  have hg₀ : G (g + g * g) ≤ G' g := by
    have h0 : g ≤ G^[0] g := le_rfl
    have h1 : g ≤ G^[1] g := hG.up h0 (by norm_num)
    have h2 : g + g * g ≤ G^[2] g := hG.aux_sym_266 h1 (hG.aux_sym_351 h0 h0)
    exact hL.le (hG.aux_le_lem_6 h2) (by norm_num)
  have hμ : card μ ≤ g := by have := hA.1; omega
  have h_step_41736 : aux_sym_270 (g + g * g) (matrixDef_185 A f) := by
    refine ⟨?_, fun m s => ?_⟩
    · simp only [Fintype.card_sum, Fintype.card_prod]
      have := hA.1
      have := Nat.mul_le_mul hμ hκ
      omega
    · cases s with
      | inl i => exact (aux_lem_31905 σ σ g _ _ 0).1 (by omega) (hA.2 m i)
      | inr p =>
        by_cases h : m = p.1
        · simpa [matrixDef_185, h] using (aux_lem_31905 σ σ g _ _ 0).1 (by omega) (hf p.2)
        · simpa [matrixDef_185, h] using (aux_lem_31905 σ σ (g + g * g) 0 0 0).2.1
  obtain ⟨n, B', hB', hAB', h_step_2799⟩ := hS (g + g * g) σ μ (ι ⊕ μ × κ) (matrixDef_185 A f) h_step_41736
  refine ⟨n, B'.submatrix Sum.inl id, ⟨?_, fun i l => (aux_lem_31905 σ σ _ _ _ 0).1 hg₀ (hB'.2 _ _)⟩, ?_, ?_⟩
  · have := hB'.1
    simp only [Fintype.card_sum, Fintype.card_prod] at this
    omega
  · intro m l
    have key := sum_eq_of_matrix_lem_25 A f (fun s => B' s l) m
    have h0 : (matrixDef_185 A f *ᵥ fun s => B' s l) m = 0 := by
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using congrFun (congrFun hAB' m) l
    have hAB : (A * B'.submatrix Sum.inl id) m l = -∑ j, B' (Sum.inr (m, j)) l * f j := by
      have e : (A * B'.submatrix Sum.inl id) m l = (A *ᵥ ((fun s => B' s l) ∘ Sum.inl)) m := by
        simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
      rw [e, eq_neg_iff_add_eq_zero, ← h0, key]
      simp [mul_comm]
    rw [hAB]
    exact neg_mem (Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩))
  · intro Λ _ hunit x hx
    have h_step_25630 : IsUnit ((G (g + g * g))! : Λ) :=
      isUnit_of_dvd_unit (Nat.cast_dvd_cast (Nat.factorial_dvd_factorial hg₀)) hunit
    choose c hc using fun m => Ideal.mem_span_range_iff_exists_fun.mp (hx m)
    let x' : ι ⊕ μ × κ → MvPolynomial σ Λ := Sum.elim x fun p => -c p.1 p.2
    have hx' : (matrixDef_185 A f).map (aux_sym_1546 Λ) *ᵥ x' = 0 := by
      rw [eq_of_matrix_ring_hom_lem]
      funext m
      rw [sum_eq_of_matrix_lem_25]
      have e : x' ∘ Sum.inl = x := rfl
      rw [e, ← hc m]
      simp [x', mul_comm]
    obtain ⟨z, hz⟩ := h_step_2799 Λ trivial h_step_25630 x' hx'
    refine ⟨z, funext fun i => ?_⟩
    simpa [Matrix.mulVec, dotProduct, x'] using congrFun hz (Sum.inl i)

end aux_sym_5167.AuxNs2876
