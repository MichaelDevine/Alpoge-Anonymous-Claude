import Proofs.ArtinGalois.CoreArithmeticNs3662SubmoduleStruct8
import Proofs.MatrixLinear.MatrixLinearNs1154CoreArithmeticEq

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662

open IntermediateField MatrixLinearNs1154
open scoped NNReal

theorem artin_galois_eq_lem_3152 : IsArtinGaloisEqPred1412 := by
  intro hN hM L Ω _ _ _ t hb V V' V'' _ _ _ _ _ _ N ν r e b hli log_height_finrank_le_lem_62 h_step_hyp_7594
  have hML := hM L Ω t hb
  have hU := MatrixLinearNs1822.matrix_linear_eq_lem_10084 h_step_hyp_7594
  have matrix_linear_le_lem_796 : ∀ n : ℕ, n ≠ 0 → b.1 (n : Ω) = 1 := by
    intro n hn
    have := hb.char
    simpa using b.2.1 (n : L) (Nat.cast_ne_zero.mpr hn)
  have happ : ∀ s : Finset Ω, ∃ (K : Subfield Ω) (n : ℕ) (γ : Ω ≃ₐ[N.1] Ω), 0 < n ∧ (∀ a ∈ s, a ∈ K) ∧
      b.ConvexMeasureNs1152 γ b ∧ (∀ a ∈ K, γ a ∈ K) ∧ (∀ a ∈ K, (γ ^ n) a = a) ∧
      ∀ a ∈ K, γ a = a → ∀ ε : ℝ≥0, 0 < ε → ∃ a' ∈ N.1, b.1 (a - a') < ε := by
    intro s
    obtain ⟨N', -, h_step_hyp_35308, h_step_hyp_49662⟩ := hML.level N s
    obtain ⟨w, h_le_hyp_9900, hw⟩ := (hML.deriv_norm_eventually_lem N b).2.1
    obtain ⟨n, -, -, γ, hn, -, -, h_cont_hyp_126, -, h_sum_lt_hyp, -, -, h_step_hyp_55210⟩ := hML.core_arithmetic_prop_of_prime_lem_8 N N' b w h_le_hyp_9900 hw
    have : Normal L⟮t⟯ Ω := { toIsAlgebraic := hb.alg, splits' := fun _ => hb.closed.splits _ }
    have mvpoly_poly_coeff_eq_lem_106 := (normal_iff_forall_map_le (K := N'.1)).mp h_step_hyp_49662.to_normal
      (γ.restrictScalars L⟮t⟯ : Ω →ₐ[L⟮t⟯] Ω)
    exact ⟨N'.1.toSubfield, n, γ, hn, h_step_hyp_35308, h_cont_hyp_126, fun a ha => mvpoly_poly_coeff_eq_lem_106 ⟨a, ha, rfl⟩, h_sum_lt_hyp, h_step_hyp_55210⟩
  obtain ⟨g, h_le_hyp_7400, -, hgne, h_eq_hyp_8004⟩ :=
    matrix_linear_prop_of_matrix_det_lem_12 N b (ν b) e hU (fun U hUW y hy => convex_measure_exists_lem_402 (hN Ω V V b.1) h_step_hyp_7594 hUW hy) hli
      (fun γ hγ a => log_height_finrank_le_lem_62 γ b b hγ a) matrix_linear_le_lem_796 happ r le_rfl
  have zmodDef_48 : ∀ i, ∃ c : Ω, b.1 c * ν b (∑ j, g i j • e j) = 1 := by
    intro i
    obtain ⟨r', f, hf, h_step_hyp_2712⟩ := h_step_hyp_7594
    have hmem : ∑ j, g i j • e j ∈ Submodule.span Ω (Set.range f) := by
      rw [hf]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    obtain ⟨a, ha⟩ := MatrixLinearNs1310.submodule_mem_lem_4 _ hmem
    have coeff_ne_zero_of_val_lem : (Finset.univ : Finset (Fin r')).Nonempty := by
      rw [Finset.univ_nonempty_iff]
      by_contra hemp
      rw [not_nonempty_iff] at hemp
      exact hgne i (by rw [ha]; simp)
    obtain ⟨l, -, hl⟩ := Finset.exists_mem_eq_sup _ coeff_ne_zero_of_val_lem fun l => b.1 (a l)
    have matrix_linear_ne_zero_lem_686 : a l ≠ 0 := by
      intro h0
      refine hgne i (hU.eq_zero _ ?_ ?_)
      · exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
      · rw [ha, h_step_hyp_2712, hl, h0, map_zero]
    refine ⟨(a l)⁻¹, ?_⟩
    rw [ha, h_step_hyp_2712, hl, map_inv₀, inv_mul_cancel₀ ((Valuation.ne_zero_iff _).mpr matrix_linear_ne_zero_lem_686)]
  choose c hc using zmodDef_48
  refine ⟨g, c, h_le_hyp_7400, fun a => ?_⟩
  show ν b (∑ i, a i • (c i • ∑ j, g i j • e j)) = _
  have hs : ∑ i, a i • (c i • ∑ j, g i j • e j) = ∑ i, (a i * c i) • ∑ j, g i j • e j := by
    simp only [smul_smul]
  rw [hs, h_eq_hyp_8004]
  congr 1
  funext i
  rw [map_mul, mul_assoc, hc i, mul_one]

end Arithmetic2.CoreArithmeticNs3662
