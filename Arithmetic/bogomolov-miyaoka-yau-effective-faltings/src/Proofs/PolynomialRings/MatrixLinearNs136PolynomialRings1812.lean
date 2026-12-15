import Proofs.PolynomialRings.MatrixLinearNs136ArtinGalois50
import Proofs.PolynomialRings.MatrixLinearNs136WittSubspaceMvpoly
import Proofs.WittSubspace.CorollariesFinrankLt70

noncomputable section

namespace Arithmetic2.MatrixLinearNs136

open AbcStatement NumberField MvPolynomial Module Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs768
open Fintype (card)

namespace PolynomialRingsNs1502

theorem polynomial_rings_prop_lem_1812 {ι F : Type} [Fintype ι] [Field F] [NumberField F] {x : ι → F} {g g₁ e e₁ : ℕ} {Λ Λ₁ : ℝ}
    (hg : g ≤ g₁) (he : e₁ ≤ e) (hΛ : Λ₁ ≤ Λ) (h : IsWittSubspaceExistsPred8 g₁ e₁ Λ₁ x) : IsWittSubspaceExistsPred8 g e Λ x := by
  obtain ⟨s, hs, u, htan, h_mem_hyp_2074, heq, hinf, hfin⟩ := h
  refine ⟨s, hs.trans he, u, fun a p hp => htan a p (PolynomialRingsEvalNs.witt_subspace_prop_of_mvpoly_poly_lem_190 hg hp), fun n hn T => ?_, heq,
    fun v a l => (hinf v a l).trans (Real.exp_le_exp.2 hΛ), hfin⟩
  rcases h_mem_hyp_2074 n (hn.trans hg) T with h | h
  · exact Or.inl (PolynomialRingsEvalNs.abelian_heights_prop_lem_178 he h)
  · exact Or.inr h

theorem polynomial_rings_prop_lem_258 {ι F : Type} [Fintype ι] [Field F] [NumberField F] {x : ι → F} {g e : ℕ} (Λ : ℝ)
    (hx : ∀ l, Exceptional e fun _ : Fin 1 => x l) : IsWittSubspaceExistsPred8 g e Λ x := by
  refine ⟨0, Nat.zero_le _, fun a => a.elim0, fun a => a.elim0, fun n _ T => ?_, fun _ _ _ _ a => a.elim0,
    fun _ a => a.elim0, fun _ => ⟨fun a => a.elim0, fun a => a.elim0,
      fun _ _ _ => ⟨0, by simp, fun _ => by simp, fun a => a.elim0⟩⟩⟩
  rcases n with _ | n
  · exact Or.inr (linearIndependent_empty_type)
  · left
    obtain ⟨H, h0, hb, he⟩ := hx (T 0)
    have hf : Function.Injective fun _ : Fin 1 => (0 : Fin (n + 1)) := fun a b _ => Subsingleton.elim a b
    refine ⟨rename (fun _ : Fin 1 => (0 : Fin (n + 1))) H,
      fun h => h0 (rename_injective _ hf (h.trans (map_zero _).symm)),
      (combinatorics_graph_eq_lem_6106 (Fin 1) (Fin (n + 1)) e 0 H 0).2.2.2.2.2.2.2.2.2.1 hb _, ?_⟩
    rw [aeval_rename]
    exact he

end PolynomialRingsNs1502

open PolynomialRingsNs1502 in
theorem polynomial_rings_eq_lem_3102 : IsPolynomialRingsEqPred278 := by
  intro base artin_galois_exists_of_submodule_matrix_lem G H G' _ hGH hL adjoin deep low g ι F _ _ _ x hι hF hx0
  have hH := hL.1
  obtain ⟨J, matrix_eq_zero_lem_168⟩ : ∃ J, J = ∑ l, ht (x l) := ⟨_, rfl⟩
  rw [← matrix_eq_zero_lem_168]
  have h_lt_hyp_1466 : 0 ≤ J := matrix_eq_zero_lem_168 ▸ Finset.sum_nonneg fun l _ => Corollaries.log_height_le_lem_88 (x l)
  have hxJ : ∀ l, ht (x l) ≤ J := fun l =>
    matrix_eq_zero_lem_168 ▸ Finset.single_le_sum (fun l _ => Corollaries.log_height_le_lem_88 (x l)) (Finset.mem_univ l)
  obtain ⟨g₀, hg₀⟩ : ∃ g₀, g₀ = 2 * (g + 1) ^ 2 := ⟨_, rfl⟩
  have h_le_hyp_3748 : g ≤ g₀ := by rw [hg₀]; nlinarith
  have h1 : g + 1 ≤ H^[1] g := Nat.succ_le_of_lt (hH.core_arithmetic_le_lem_36 g)
  have h2 : 2 ≤ H^[1] g := (Nat.le_add_left 2 g).trans (hH.witt_subspace_le_lem_236 g)
  have h_le_hyp_1560 : g₀ ≤ H^[3] g := by
    rw [hg₀]
    exact hH.tensor_liouville_le_lem_8 (i := 2) (hH.up h2 (by norm_num)) (hH.artin_galois_le_of_nat_deg_lem (i := 1) h1 h2)
  have hb : H (H g₀) ≤ G' g := hL.le (hH.abelian_heights_le_lem_2 (hH.abelian_heights_le_lem_2 h_le_hyp_1560)) (by norm_num)
  by_cases h_step_hyp_47216 : J < H g₀
  · refine polynomial_rings_prop_lem_1812 le_rfl hb le_rfl (polynomial_rings_prop_lem_258 _ fun l => ?_)
    exact (low (H g₀) F (x l)).1 (hF.trans (h_le_hyp_3748.trans (hH.core_arithmetic_le_lem_36 _).le)) ((hxJ l).trans h_step_hyp_47216.le)
  · have h_eq_hyp_6070 : (H g₀ : ℝ) ≤ J := not_lt.1 h_step_hyp_47216
    have h_le_hyp_8858 : (1 : ℝ) ≤ J := (Nat.one_le_cast.2 (Nat.one_le_of_lt (hH.core_arithmetic_le_lem_36 g₀))).trans h_eq_hyp_6070
    have h_step_hyp_39358 : (finrank ℚ F : ℝ) ≤ g := by exact_mod_cast hF
    have h_le_hyp_14336 : (2 * g : ℝ) ≤ g₀ := by rw [hg₀]; push_cast; nlinarith
    obtain ⟨X₀, h_step_hyp_40824⟩ := base
    have hcard : card (ι × Fin (finrank ℚ F + 1)) ≤ g₀ := by
      rw [Fintype.card_prod, Fintype.card_fin]
      exact (Nat.mul_le_mul hι (Nat.add_le_add_right hF 1)).trans (by rw [hg₀]; nlinarith)
    have h_eq_hyp_7622 : ∀ t : ι × Fin (finrank ℚ F + 1), ht ((minpoly ℚ (x t.1)).coeff t.2) ≤ g₀ * J := fun t =>
      calc ht ((minpoly ℚ (x t.1)).coeff t.2) ≤ finrank ℚ F * (ht (x t.1) + 1) := artin_galois_exists_of_submodule_matrix_lem F (x t.1) t.2
        _ ≤ g * (J + J) := mul_le_mul h_step_hyp_39358 (add_le_add (hxJ _) h_le_hyp_8858)
          (by linarith [Corollaries.log_height_le_lem_88 (x t.1)]) (by positivity)
        _ = (2 * g) * J := by ring
        _ ≤ g₀ * J := mul_le_mul_of_nonneg_right h_le_hyp_14336 h_lt_hyp_1466
    obtain ⟨X', ε, g₁, ⟨a, ha, -⟩, hg₁, h_le_hyp_4144, h_le_hyp_13234⟩ :=
      adjoin X₀ g₀ J (ι × Fin (finrank ℚ F + 1)) (fun t => (minpoly ℚ (x t.1)).coeff t.2) hcard h_eq_hyp_7622
        (h_step_hyp_40824 H g₀ J h_eq_hyp_6070)
    have h_le_hyp_9780 : g ≤ g₁ := h_le_hyp_3748.trans hg₁
    have hD := deep X' g₁ J ι F x (fun l k => a (l, k)) h_le_hyp_13234 (hι.trans h_le_hyp_9780) (hF.trans h_le_hyp_9780) hx0
      fun l k => ha (l, k)
    refine polynomial_rings_prop_lem_1812 h_le_hyp_9780 ((hGH g₁).trans ((hH.1 h_le_hyp_4144).trans hb)) ?_ hD
    exact div_le_div_of_nonneg_left h_lt_hyp_1466 (by positivity) (by exact_mod_cast Nat.add_le_add_right h_le_hyp_9780 1)

end Arithmetic2.MatrixLinearNs136
