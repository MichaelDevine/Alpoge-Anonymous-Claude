import Proofs.CoreArithmetic.KCoreArithmeticStruct396
import Proofs.CoreArithmetic.MatrixLinearNs352Clear
set_option autoImplicit false

namespace ProjectiveVarieties.K
open Matrix

theorem MatrixLinearNs352.sum_mem_lem_1478 {R ι Λ : Type} [CommRing R] [Fintype ι] {κ : ι → Λ} {g h : Matrix ι ι R} (hg : WittSubspaceNs122 κ g) (hh : WittSubspaceNs122 κ h) :
    WittSubspaceNs122 κ (g * h) := fun i j hij => by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun l _ => ?_
  by_cases h1 : κ i = κ l
  · rw [hh l j (h1 ▸ hij), mul_zero]
  · rw [hg i l h1, zero_mul]

theorem sum_eq_lem_2340 : MatrixDetProdStruct12 → SumStruct110 → MatrixDetSumStruct16 := by
  intro al norm_sum_eq_lem_28 Ω ι Λ _ _ _ _ m κ x hx
  have hw : ∀ (I : Fin m → ι) (n : ι → ℕ), ∑ i, wt I i * n i = ∑ s, n (I s) := fun I n => (MatrixLinearNs352.convex_measure_eq_lem_120 I n).symm
  have coeff_ne_zero_of_val_lem : ∀ h : Matrix ι ι Ω, h.det ≠ 0 → {I | arithmeticAction h x I ≠ 0}.Nonempty := by
    intro h hh
    by_contra h0
    have h1 : ∀ I, arithmeticAction h x I = 0 := fun I => by_contra fun hI => h0 ⟨I, hI⟩
    obtain ⟨h2, h3, -⟩ := al Ω ι m 0 (fun _ => 0) h⁻¹ h x
    rw [Matrix.nonsing_inv_mul h (isUnit_iff_ne_zero.2 hh), h3] at h2
    apply hx
    rw [h2]
    funext I
    exact Finset.sum_eq_zero fun J _ => by rw [h1, mul_zero]
  obtain ⟨S, ⟨h, hb, hd, rfl⟩, d, n, d0, c1, c2⟩ := MatrixLinearNs352.matrix_linear_prop_of_matrix_lem (J := Fin m → ι) (ι := ι) wt
    {S | ∃ h : Matrix ι ι Ω, WittSubspaceNs122 κ h ∧ h.det ≠ 0 ∧ S = {I | arithmeticAction h x I ≠ 0}}
    ⟨_, 1, fun i j hij => Matrix.one_apply_ne fun e => hij (by rw [e]), by simp, rfl⟩ (by
      rintro S ⟨h, -, hd, rfl⟩ _
      have := (coeff_ne_zero_of_val_lem h hd).to_subtype
      exact norm_sum_eq_lem_28 ι _ fun s i => (wt (s : {I | arithmeticAction h x I ≠ 0}).1 i : ℚ))
  simp only [hw] at c1 c2
  refine ⟨h, d, n, hb, hd, d0, c1, fun k _ φ l lb ln ld => ?_⟩
  obtain ⟨R, _, a, j, ψ, l', hj, ja, h_step_hyp_42402, rfl, core_arithmetic_prop_lem_3514⟩ := MatrixLinearNs352.spec φ l ld
  have z : ∀ i i', (l'.map j) i i' = 0 → (l'.map ψ) i i' = 0 := fun i i' h0 => by
    have h1 : l' i i' = 0 := hj (by rw [map_zero]; exact h0)
    rw [Matrix.map_apply, h1, map_zero]
  have lb' : WittSubspaceNs122 κ (l'.map ψ) := fun i i' hh => z i i' (lb i i' hh)
  have h_step_hyp_62916 : WittSubspaceNs122 n (l'.map ψ) := fun i i' hh => z i i' (ln i i' hh)
  obtain ⟨-, -, -, -, -, polynomial_rings_exists_lem_148⟩ := al Ω ι m d n (l'.map ψ) (l'.map ψ) (arithmeticAction h x)
  obtain ⟨a7, core_arithmetic_le_lem_6554⟩ := (polynomial_rings_exists_lem_148 (fun i i' hh => h_step_hyp_62916 i i' hh.ne) (fun i i' => by
    by_cases hh : n i = n i'
    · rw [if_pos hh]
    · rw [if_neg hh]; exact h_step_hyp_62916 i i' hh)).2 c1 d0
  have a1 := (al Ω ι m d n (l'.map ψ) h x).1
  obtain ⟨c, c0, submoduleDef_248, cs⟩ := c2 _ ⟨l'.map ψ * h, MatrixLinearNs352.sum_mem_lem_1478 lb' hb, by rw [Matrix.det_mul]; exact mul_ne_zero core_arithmetic_prop_lem_3514 hd, rfl⟩
    (fun I hI => core_arithmetic_le_lem_6554 I (by rw [← a1]; exact hI))
  refine ⟨c, c0, fun I hI => submoduleDef_248 I ?_, cs⟩
  rintro ⟨h1, h2⟩
  obtain ⟨-, -, -, -, polynomial_rings_le_lem_1056, -⟩ := al R ι m d n l' l' (a ∘ lead d n (arithmeticAction h x))
  have mvpoly_poly_eq_lem_1986 := congrFun (polynomial_rings_le_lem_1056 k j).1 I
  have polynomial_rings_eq_lem_4406 := congrFun (polynomial_rings_le_lem_1056 Ω ψ).1 I
  have e1 : j ∘ a ∘ lead d n (arithmeticAction h x) = φ ∘ lead d n (arithmeticAction h x) := funext fun J => ja _
  have e2 : ψ ∘ a ∘ lead d n (arithmeticAction h x) = lead d n (arithmeticAction h x) := funext fun J => h_step_hyp_42402 _
  rw [e1, hI] at mvpoly_poly_eq_lem_1986
  have polynomial_rings_eq_lem_3516 : arithmeticAction l' (a ∘ lead d n (arithmeticAction h x)) I = 0 := hj (by rw [map_zero]; exact mvpoly_poly_eq_lem_1986)
  rw [e2, ← a7, ← a1, Function.comp_apply, polynomial_rings_eq_lem_3516, map_zero] at polynomial_rings_eq_lem_4406
  apply h1
  have polynomial_rings_exists_lem_690 : lead d n (arithmeticAction (l'.map ψ * h) x) I = arithmeticAction (l'.map ψ * h) x I := if_pos h2
  rw [← polynomial_rings_exists_lem_690]; exact polynomial_rings_eq_lem_4406.symm

end ProjectiveVarieties.K
