import Proofs.MatrixLinear.CoreArithmeticNs2522CoreArithmeticLe
import Proofs.ArtinGalois.CoreArithmeticNs2522ArtinGaloisIff

namespace CoreArithmeticNs2522

theorem core_arithmetic_dvd_lem_78 : IsMatrixLtPred8 := by
  intro g M hM hd
  have hL : coreArithmeticDef_1530 g ∣ M := (dvd_mul_right _ _).trans hd
  have h₄ : 4 ∣ M := (Dvd.dvd.mul_right (pow_dvd_pow 2 (show 2 ≤ g + 4 by omega)) _).trans hL
  obtain ⟨δ, hδ⟩ := polynomial_rings_exists_lem_836 hM (Nat.le_of_dvd hM hL) h₄
  refine ⟨matrix_linear_eq_lem_12384 hM.ne' hd, fun τ h L _ _ i y hy hζ _ F _ _ ρ hρ s τ' σ ε h' hε ker k ⟨c, hc⟩ => ?_⟩
  exact artin_galois_mem_of_ideal_lem_2 hM h hρ (matrix_linear_eq_lem_12384 hM.ne' hd τ h L i y hy hζ).1 (artin_galois_prop_of_norm_lem_12 hM
    (even_iff_two_dvd.2 (.trans (by decide) h₄)) (hδ τ h L i y hy F ρ hρ) h' hε ker hc)

end CoreArithmeticNs2522
