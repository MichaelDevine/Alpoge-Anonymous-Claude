import Proofs.MatrixLinear.MatrixLinearNs1806WittSubspaceLe
import Proofs.MatrixLinear.MatrixLinearNs1806ArtinGaloisEq

namespace Arithmetic2.EffectiveForm
open CoreArithmeticNs3662 IntermediateField MatrixLinearNs1806

theorem artin_galois_eq_lem_5656 : IsMatrixLinearEqPred212 := by
  intro L hP h_step_hyp_56208 _ C n hC
  have hPl := hP ℂ C.K
  obtain ⟨G, hG, h_eq_hyp_7670, h_ne_zero_hyp_1506⟩ := hC
  obtain ⟨hz, -, ⟨j, hj⟩⟩ := h_step_hyp_56208 ℂ C.K C.z G n C.top hG h_eq_hyp_7670 h_ne_zero_hyp_1506
  refine ⟨fun D y => ?_, fun f D hD => ?_⟩
  · unfold ArtinGaloisNs1732.linearRecurrenceDef
    rw [div_eq_mul_inv]
    have h1 := hPl.mul (MvPolynomial.aeval C.z (matrix_linear_eq_of_mvpoly_poly_lem_274 D fun m => y (true, m)))
      (MvPolynomial.aeval C.z (matrix_linear_eq_of_mvpoly_poly_lem_274 D fun m => y (false, m)))⁻¹
    rw [hPl.inv] at h1
    have h2 := mvpoly_poly_le_lem_280 L hP C.z n hz D (fun m => y (true, m))
    have h3 := mvpoly_poly_le_lem_280 L hP C.z n hz D (fun m => y (false, m))
    have : 4 * D * n = 2 * D * n + 2 * D * n := by ring
    omega
  · have hr : Set.range C.z = {C.z 0, C.z 1} := by
      ext a; constructor
      · rintro ⟨i, rfl⟩; fin_cases i <;> simp
      · rintro (rfl | rfl) <;> exact ⟨_, rfl⟩
    have h_step_hyp_40792 : adjoin ℂ ({C.z 0, C.z 1} : Set C.K) = ⊤ := hr ▸ C.top
    have h_step_hyp_44162 : adjoin ℂ ({C.z 1, C.z 0} : Set C.K) = ⊤ := by
      rw [Set.pair_comm]; exact h_step_hyp_40792
    have h_le_hyp_7018 : n + 1 ≤ D := by nlinarith
    fin_cases j
    · replace hj : ∀ c : ℂ, C.z 0 ≠ algebraMap ℂ C.K c := hj
      have hN : Module.finrank ℂ⟮C.z 0⟯ C.K ≤ n := by rw [← (hPl.rank _ hj).1]; exact hz 0
      obtain ⟨c, c', -, hfeq⟩ := artin_galois_eq_lem_56 L hP hj h_step_hyp_40792 n hN (hz 1) f D hD
      have hR : ∀ p : Fin (D + 1) × Fin (Module.finrank ℂ⟮C.z 0⟯ C.K),
          ((p.1 : ℕ), (p.2 : ℕ)) ∈ Finset.range (D + 1) ×ˢ Finset.range (D + 1) := by
        intro p
        rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
        exact ⟨p.1.2, by have := p.2.2; omega⟩
      have hinj : Function.Injective fun p : Fin (D + 1) × Fin (Module.finrank ℂ⟮C.z 0⟯ C.K) =>
          ((p.1 : ℕ), (p.2 : ℕ)) := by
        intro a b h; simp only [Prod.mk.injEq] at h; exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)
      obtain ⟨matrix_linear_eq_lem_762, h_step_hyp_18182⟩ := polynomial_rings_eq_lem_6240 C.z D _ c _ hinj hR _ (fun p => rfl)
      obtain ⟨h_step_hyp_35780, h_step_hyp_37684⟩ := polynomial_rings_eq_lem_6240 C.z D _ c' _ hinj hR _ (fun p => rfl)
      refine ⟨fun b => cond b.1 (matrix_linear_eq_lem_762 b.2) (h_step_hyp_35780 b.2), ?_⟩
      change f = MvPolynomial.aeval C.z (matrix_linear_eq_of_mvpoly_poly_lem_274 D matrix_linear_eq_lem_762) / MvPolynomial.aeval C.z (matrix_linear_eq_of_mvpoly_poly_lem_274 D h_step_hyp_35780)
      rw [h_step_hyp_18182, h_step_hyp_37684]; exact hfeq
    · replace hj : ∀ c : ℂ, C.z 1 ≠ algebraMap ℂ C.K c := hj
      have hN : Module.finrank ℂ⟮C.z 1⟯ C.K ≤ n := by rw [← (hPl.rank _ hj).1]; exact hz 1
      obtain ⟨c, c', -, hfeq⟩ := artin_galois_eq_lem_56 L hP hj h_step_hyp_44162 n hN (hz 0) f D hD
      have hR : ∀ p : Fin (D + 1) × Fin (Module.finrank ℂ⟮C.z 1⟯ C.K),
          ((p.2 : ℕ), (p.1 : ℕ)) ∈ Finset.range (D + 1) ×ˢ Finset.range (D + 1) := by
        intro p
        rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
        exact ⟨by have := p.2.2; omega, p.1.2⟩
      have hinj : Function.Injective fun p : Fin (D + 1) × Fin (Module.finrank ℂ⟮C.z 1⟯ C.K) =>
          ((p.2 : ℕ), (p.1 : ℕ)) := by
        intro a b h; simp only [Prod.mk.injEq] at h; exact Prod.ext (Fin.ext h.2) (Fin.ext h.1)
      obtain ⟨matrix_linear_eq_lem_762, h_step_hyp_18182⟩ := polynomial_rings_eq_lem_6240 C.z D _ c _ hinj hR
        (fun p => C.z 1 ^ (p.1 : ℕ) * C.z 0 ^ (p.2 : ℕ)) (fun p => mul_comm _ _)
      obtain ⟨h_step_hyp_35780, h_step_hyp_37684⟩ := polynomial_rings_eq_lem_6240 C.z D _ c' _ hinj hR
        (fun p => C.z 1 ^ (p.1 : ℕ) * C.z 0 ^ (p.2 : ℕ)) (fun p => mul_comm _ _)
      refine ⟨fun b => cond b.1 (matrix_linear_eq_lem_762 b.2) (h_step_hyp_35780 b.2), ?_⟩
      change f = MvPolynomial.aeval C.z (matrix_linear_eq_of_mvpoly_poly_lem_274 D matrix_linear_eq_lem_762) / MvPolynomial.aeval C.z (matrix_linear_eq_of_mvpoly_poly_lem_274 D h_step_hyp_35780)
      rw [h_step_hyp_18182, h_step_hyp_37684]; exact hfeq

end Arithmetic2.EffectiveForm
