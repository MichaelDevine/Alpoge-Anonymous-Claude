import Proofs.ArtinGalois.CombinatoricsGraphNs342SchemesCurvesEq
import Proofs.CoreArithmetic.CoreArithmeticNs3662CoreArithmeticNePart4
import Proofs.MatrixLinear.CoreArithmeticNs3662ArtinGaloisEq

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.CombinatoricsGraphNs342

open Module
open scoped NNReal Classical

theorem core_arithmetic_eq_lem_23566 : IsArtinGaloisEqPred2170 := by
  intro G K W L Ω F _ _ _ _ _ _ t hB X b S M hM S' M' hM' e he x
  have hC := G.polynomial_rings_mem_of_has_deriv_deriv_lem
  let φ : (S.ι → L) →ₗ[L] ∀ i, S.K i := .pi fun i => Algebra.linearMap L (S.K i) ∘ₗ .proj i
  let D : SchemesCurvesNs8 Ω F := Finsupp.single x (S.n + genus Ω F : ℤ)
  have hD : D.deg_ne_lem = S.n + genus Ω F := Finsupp.sum_single_index rfl
  have h1 := hC.val_fld_1850 Ω F X D
  have h2 := φ.finrank_range_le
  rw [finrank_fintype_fun_eq_card] at h2
  obtain ⟨q, hq, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ : ∃ q ∈ matrixDef_200 Ω D, (∀ i, M.v i q ≤ 1) ∧ (fun i => M.red i q) ∉ LinearMap.range φ := by
    by_contra h
    have := (W.reduce L Ω F t hB X b S M hM 1 (matrixDef_200 Ω D) (LinearMap.range φ)
      (fun h => one_ne_zero (congrFun h S.pos.some)) (hC.val_fld_3990 _ _ _) inferInstance fun q hq h1 => by
        simp only [Pi.one_apply, mul_one] at h1 ⊢
        exact not_not.mp fun h2 => h ⟨q, hq, h1, h2⟩).1
    change _ ≤ S.n at h2
    omega
  obtain ⟨γ, hγ⟩ : ∃ γ : S.CoreArithmeticNs3758, ¬γ.2.suppSumProdDef 0 (M.red γ.1 q) := by
    by_contra h
    choose c hc using fun i => hC.val_fld_4084 L (S.K i) (M.red i q) fun P => not_not.mp fun h' => h ⟨⟨i, P⟩, h'⟩
    exact core_arithmetic_exists_lem_182 ⟨c, funext fun i => (hc i).symm⟩
  have reg : ∀ y, y ≠ x → y.suppSumProdDef 0 q := fun y hy => by
    simpa [D, Finsupp.single_eq_of_ne hy] using (hC.val_fld_2362 _ _ _ q).mp hq y
  refine ⟨γ, not_not.mp fun h => hγ ((K.fill L Ω F t hB X b S M hM).value γ q
    ⟨fun y hy => reg y fun e => h (e ▸ hy), witt_subspace_eq_lem_336 _, witt_subspace_eq_lem_336 _⟩).1, not_not.mp fun h => hγ (.inr ?_)⟩
  obtain ⟨δ, hδ⟩ := e.surjective (S'.matrix_linear_eq_lem_3368 (e γ))
  rw [← ((he γ).2 q (witt_subspace_eq_lem_336 _)).1]
  rcases ((K.fill L Ω F t hB X b S' M' hM').value (e γ) q ⟨fun y hy => reg y fun e => h (e ▸ hy), (he γ).1 ▸ witt_subspace_eq_lem_336 _, by
    rw [← hδ, (he δ).1]
    exact witt_subspace_eq_lem_336 _⟩).1 with h | h
  · rw [h, Place.artin_galois_eq_zero_lem_4]
  · exact h

end Arithmetic2.CoreArithmeticNs3662.CombinatoricsGraphNs342
