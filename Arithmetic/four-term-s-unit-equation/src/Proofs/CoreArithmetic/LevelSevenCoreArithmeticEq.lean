import Proofs.WittSubspace.LevelSevenIrredNatDeg

noncomputable section

namespace Arithmetic2.LevelSeven

open Arithmetic2.CoreArithmeticNs2070 Arithmetic2.ArtinGaloisNs304 Polynomial Equiv
open Classical

namespace CoreArithmeticNs2450

theorem core_arithmetic_eq_lem_5866 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h1 : matrixLinearDef_900 a = matrixLinearDef_900 b) (h2 : IsPolynomialRingsIffPred48 a = IsPolynomialRingsIffPred48 b) :
    a = b := by
  simp only [matrixLinearDef_900, IsPolynomialRingsIffPred48, ha, hb, ↓reduceDIte, neg_inj] at h1 h2
  rw [← WithZero.coe_unzero ha, ← WithZero.coe_unzero hb]
  congr 1
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  exact Prod.ext h1 h2

theorem core_arithmetic_eq_lem_5266 {α β : Type*} [Fintype α] [SemilatticeSup β] [OrderBot β] (e : α ≃ α)
    (f : α → β) : Finset.univ.sup (f ∘ e) = Finset.univ.sup f := by
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := f) (Finset.mem_univ (e i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := f ∘ e) (Finset.mem_univ (e.symm i))
    simpa using this

variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem combinatorics_graph_eq_lem_5604 (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) :
    norm_le_lem w (u ∘ σ) = norm_le_lem w u := by
  unfold norm_le_lem
  exact core_arithmetic_eq_lem_5266 σ (fun i => w (u i))

theorem core_arithmetic_eq_lem_16528 (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) :
    tensor_liouville_eq_lem D w (u ∘ σ) = tensor_liouville_eq_lem D w u := by
  unfold tensor_liouville_eq_lem
  have h : ∀ c : Fin 4 × Fin 4, pp D w (u ∘ σ) c.1 c.2 =
      ((fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) ∘ (σ.prodCongr σ)) c := by
    intro c
    simp only [pp, combinatorics_graph_eq_lem_5604]
    rfl
  rw [show (fun c : Fin 4 × Fin 4 => pp D w (u ∘ σ) c.1 c.2) =
    ((fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) ∘ (σ.prodCongr σ)) from funext h]
  exact core_arithmetic_eq_lem_5266 _ _

theorem core_arithmetic_prop_lem_2034 {D : Derivation K F F} {u : Fin 4 → F} (h : Arithmetic2.LevelSeven.CoreArithmeticOneNs D u)
    (σ : Perm (Fin 4)) : Arithmetic2.LevelSeven.CoreArithmeticOneNs D (u ∘ σ) where
  eq := by simpa [Function.comp] using (Equiv.sum_comp σ u).trans h.eq
  ne i := h.ne (σ i)
  off i j hij := h.off (σ i) (σ j) (σ.injective.ne hij)
  core_arithmetic_exists_lem_1016 := by
    obtain ⟨i, j, hij⟩ := h.core_arithmetic_exists_lem_1016
    exact ⟨σ.symm i, σ.symm j, by simpa using hij⟩

theorem core_arithmetic_lt_lem_238 [CharZero K] {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) :
    S.w d 2 < 1 := by
  have coeff_ne_zero_of_val_lem : (2 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 2]
    exact (_root_.map_ne_zero _).2 two_ne_zero
  have hc := S.const d 2
  rw [map_ofNat] at hc
  have e : S.w d 2 = S.polynomial_rings_lt_lem_158 2 := by
    refine core_arithmetic_eq_lem_5866 ((Valuation.ne_zero_iff _).2 coeff_ne_zero_of_val_lem) ((Valuation.ne_zero_iff _).2 coeff_ne_zero_of_val_lem)
      (S.size d 2) ?_
    rw [hc, S.prop_fld_810]
  rw [e]
  simpa only [Nat.cast_ofNat] using S.small

end CoreArithmeticNs2450

theorem CoreArithmeticNs2450 : IsWittSubspaceEqPred872 := by
  intro h_step_hyp_38768 h_le_hyp_1094 artinGaloisDef_254 hO h_step_hyp_20432 K F _ _ _ _ _ D u h_exists_hyp_20 S q0 q hb core_arithmetic_eq_zero_lem_46 hf
  have h0 : S.polynomial_rings_lt_lem_158 2 < 1 := by simpa only [Nat.cast_ofNat] using S.small
  by_cases polynomial_rings_le_of_mvpoly_poly_lem_152 : AbelianHeightsNs112 D S.polynomial_rings_lt_lem_158 S.δ0 q0 u
  · by_cases hz : IsCombinatoricsGraphExistsPred20 D S.polynomial_rings_lt_lem_158 u
    · obtain ⟨i, hi⟩ := hz
      set σ : Perm (Fin 4) := swap 1 i.succ with hσ
      have matrix_linear_eq_zero_lem_894 := (h_step_hyp_38768 K F D u h_exists_hyp_20 S.polynomial_rings_lt_lem_158 S.δ0 q0 h0 S.matrix_linear_eq_lem_1908 core_arithmetic_eq_zero_lem_46).2.1
      have h_sum_hyp_126 := CoreArithmeticNs2450.core_arithmetic_prop_lem_2034 h_exists_hyp_20 σ
      have h_eq_hyp_1262 : AbelianHeightsNs112 D S.polynomial_rings_lt_lem_158 S.δ0 q0 (u ∘ σ) := by
        intro τ E hE
        rw [matrix_linear_eq_zero_lem_894 σ]
        exact polynomial_rings_le_of_mvpoly_poly_lem_152 (σ * τ) E hE
      have hnn : polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 (u ∘ σ) < tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 (u ∘ σ) := by
        rw [CoreArithmeticNs2450.core_arithmetic_eq_lem_16528]
        exact hi
      obtain ⟨f, hf1, hf2, h_step_hyp_44570⟩ := (h_step_hyp_20432 K F D (u ∘ σ) h_sum_hyp_126 S q0 q hb core_arithmetic_eq_zero_lem_46 hf h_eq_hyp_1262 hnn).1
      refine ⟨f, hf1, fun d => ?_, h_step_hyp_44570⟩
      have e := (h_step_hyp_38768 K F D u h_exists_hyp_20 (S.w d) (S.δ d) (q d) (CoreArithmeticNs2450.core_arithmetic_lt_lem_238 S d) (S.ap d)
        (hf d)).2.1 σ
      have h := hf2 d
      unfold MatrixLinearNs108 at h ⊢
      rwa [e] at h
    · by_cases ho : IsCombinatoricsGraphLtPred26 S.polynomial_rings_lt_lem_158 u
      · exact (hO K F D u h_exists_hyp_20 S q0 q hb core_arithmetic_eq_zero_lem_46 hf polynomial_rings_le_of_mvpoly_poly_lem_152 hz ho).1
      · exact (artinGaloisDef_254 K F D u h_exists_hyp_20 S q0 q hb core_arithmetic_eq_zero_lem_46 hf polynomial_rings_le_of_mvpoly_poly_lem_152 hz ho).1
  · exact h_le_hyp_1094 K F D u h_exists_hyp_20 S q0 q hb core_arithmetic_eq_zero_lem_46 hf polynomial_rings_le_of_mvpoly_poly_lem_152

end Arithmetic2.LevelSeven
