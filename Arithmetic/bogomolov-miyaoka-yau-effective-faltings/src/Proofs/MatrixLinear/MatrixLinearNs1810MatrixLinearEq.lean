module
public import Proofs.MatrixLinear.MatrixLinearNs1930MvpolyPolyEq
public import Proofs.MatrixLinear.GeneratedCotangentMatrixLinearExists
public import Proofs.MatrixLinear.GeneratedCotangentMatrixDetEq
public import Proofs.PolynomialRings.GeneratedCotangentSchemesCurvesEq
public import Proofs.MatrixLinear.GeneratedCotangentMatrixDetNe

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.MatrixLinearNs1810
open Module Corollaries.GeneratedCotangent

namespace MatrixLinearNs1460

private theorem matrix_linear_eq_zero_lem_1084 {K : Type} [Field K] [CharZero K] (d : Derivation ℚ K K) {x : K}
    (hx : x ∈ (⊥ : IntermediateField ℚ K)) : d x = 0 := by
  obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 hx
  exact d.map_algebraMap q

theorem matrix_linear_nonempty_lem_4 {K : Type} [Field K] [CharZero K] {n : ℕ} {T : Fin n → K}
    (hT : IsTranscendenceBasis ℚ T) : Nonempty (Basis (Fin n) K (Derivation ℚ K K)) := by
  have hbot : IsTranscendenceBasis (⊥ : IntermediateField ℚ K) T :=
    (Algebra.IsIntegral.isTranscendenceBasis_iff ℚ (⊥ : IntermediateField ℚ K)).1 hT
  obtain ⟨D, -, hD⟩ := Arithmetic2.V.MatrixLinearNs2526.mvpoly_poly_eq_lem_608 K ⊥ (Fin n) T hbot
  have hli : LinearIndependent K D := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h := congrArg (fun d : Derivation ℚ K K => d (T i)) hg
    simpa [hD, Finset.sum_ite_eq'] using h
  have mvpoly_poly_submodule_exists_lem_6 : ⊤ ≤ Submodule.span K (Set.range D) := by
    intro d _
    have witt_subspace_eq_zero_lem_174 : d - ∑ i, d (T i) • D i = 0 := by
      refine Arithmetic2.V.MatrixLinearNs2526.artin_galois_eq_lem_1400 K ⊥ K (Fin n) T hbot _ (fun x hx => ?_) (fun j => ?_)
      · simp [matrix_linear_eq_zero_lem_1084 _ hx]
      · simp [hD, Finset.sum_ite_eq']
    rw [sub_eq_zero.1 witt_subspace_eq_zero_lem_174]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  exact ⟨Basis.mk hli mvpoly_poly_submodule_exists_lem_6⟩

end MatrixLinearNs1460

open MatrixLinearNs1460 in
theorem matrix_linear_exists_of_sum_lem_6 {K : Type} [Field K] [CharZero K] (hK : (⊤ : IntermediateField ℚ K).FG)
    {p m : ℕ} (V : Fin p → Fin m → K) (z : Fin m → K) (coeff_ne_zero_of_val_lem : ∃ D : Derivation ℚ K K, D ≠ 0)
    (hinj : ∀ D : Derivation ℚ K K, (∀ i, ∑ l, V i l * D (z l) = 0) → D = 0)
    (h_scheme_eq_hyp_10 : ∀ D : Derivation ℚ K K, (∀ u : Derivation ℚ K K, ∃ s : Derivation ℚ K K,
      ∀ i, D (∑ l, V i l * u (z l)) = ∑ l, V i l * s (z l)) → D = 0) :
    ∃ (n : ℕ) (deriv_sum_eq_of_coeff_lem : Basis (Fin n) K (Derivation ℚ K K)) (J : Fin (n + 1) → Fin n → Fin p), 0 < n ∧
      (Matrix.of fun i j => ∑ l, V (J 0 i) l * deriv_sum_eq_of_coeff_lem j (z l)).det ≠ 0 ∧
      AlgebraicIndependent ℚ fun s : Fin n =>
        (Matrix.of fun i j => ∑ l, V (J s.succ i) l * deriv_sum_eq_of_coeff_lem j (z l)).det /
          (Matrix.of fun i j => ∑ l, V (J 0 i) l * deriv_sum_eq_of_coeff_lem j (z l)).det := by
  classical
  obtain ⟨W, hW⟩ : ∃ W : Fin p → Derivation ℚ K K →ₗ[K] K, ∀ i D, W i D = ∑ l, V i l * D (z l) :=
    ⟨fun i =>
      { toFun := fun D => ∑ l, V i l * D (z l)
        map_add' := fun D D' => by simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun c D => by simp [Finset.mul_sum, mul_left_comm] }, fun _ _ => rfl⟩
  obtain ⟨n, deriv_sum_eq_of_coeff_lem, -⟩ := schemes_curves_eq_lem_1916 hK
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · obtain ⟨D, hD⟩ := coeff_ne_zero_of_val_lem
      have h0 := deriv_sum_eq_of_coeff_lem.sum_repr D
      simp only [Finset.univ_eq_empty, Finset.sum_empty] at h0
      exact absurd h0.symm hD
    · exact h
  let w : Fin p → Fin n → K := fun i j => W i (deriv_sum_eq_of_coeff_lem j)
  have h_mem_hyp_2074 : Submodule.span K (Set.range w) = ⊤ := by
    by_contra h
    obtain ⟨f, core_arithmetic_eq_zero_lem_46, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 h)
    let c : Fin n → K := fun j => f fun k => if j = k then 1 else 0
    have hD : ∑ j, c j • deriv_sum_eq_of_coeff_lem j = 0 := by
      refine hinj _ fun i => ?_
      rw [← hW, map_sum]
      have h1 : f (w i) = 0 := hf (Submodule.subset_span ⟨i, rfl⟩)
      rw [LinearMap.pi_apply_eq_sum_univ] at h1
      rw [← h1]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [w, c, mul_comm]
    have hc : ∀ j, c j = 0 := Fintype.linearIndependent_iff.1 deriv_sum_eq_of_coeff_lem.linearIndependent c hD
    apply core_arithmetic_eq_zero_lem_46
    refine LinearMap.ext fun x => ?_
    rw [LinearMap.pi_apply_eq_sum_univ, LinearMap.zero_apply]
    simp [show ∀ j, (f fun k => if j = k then (1 : K) else 0) = 0 from hc]
  obtain ⟨J₀, hJ₀⟩ := matrix_det_ne_zero_of_lin_indep_lem_8 w h_mem_hyp_2074
  have h_matrix_det_ne_zero_hyp_8 : (Matrix.of fun i j => W (J₀ i) (deriv_sum_eq_of_coeff_lem j)).det ≠ 0 := hJ₀
  obtain ⟨δ, -, log_height_finrank_le_lem_62, zmodDef_48⟩ := schemes_curves_eq_of_deriv_lem_2 deriv_sum_eq_of_coeff_lem W J₀ h_matrix_det_ne_zero_hyp_8
  let r : (Fin n → Fin p) → K := fun I =>
    (Matrix.of fun i j => W (I i) (deriv_sum_eq_of_coeff_lem j)).det / (Matrix.of fun i j => W (J₀ i) (deriv_sum_eq_of_coeff_lem j)).det
  have h_mvpoly_poly_hyp_94 : ∀ a q, W a (δ q) = r (Function.update J₀ q a) := fun a q => by
    rw [zmodDef_48, ← log_height_finrank_le_lem_62]
  let K' : IntermediateField ℚ K := IntermediateField.adjoin ℚ (Set.range r)
  have h_eq_hyp_322 : ∀ D : Derivation ℚ K K, (∀ y ∈ K', D y = 0) → D = 0 := by
    intro D hD
    have h_le_hyp_5952 : ∀ a q, D (W a (δ q)) = 0 := fun a q => by
      rw [h_mvpoly_poly_hyp_94]; exact hD _ (IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩)
    refine h_scheme_eq_hyp_10 D fun u => ⟨∑ q, D (δ.repr u q) • δ q, fun i => ?_⟩
    rw [← hW, ← hW]
    conv_lhs => rw [← δ.sum_repr u]
    simp only [map_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [map_smul, smul_eq_mul, Derivation.leibniz, h_le_hyp_5952, mul_zero, zero_add]
    ring
  have halg : Algebra.IsAlgebraic K' K :=
    ⟨fun x => polynomial_rings_prop_lem_1072 K' fun D hD => by rw [h_eq_hyp_322 D hD]; rfl⟩
  haveI : Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range r)) K :=
    IntermediateField.isAlgebraic_adjoin_iff_top.1 halg
  obtain ⟨t, primeSpectrumIdealPrimeDef, ht⟩ := exists_isTranscendenceBasis_subset (R := ℚ) (Set.range r)
  haveI : Finite t := ((Set.finite_range r).subset primeSpectrumIdealPrimeDef).to_subtype
  obtain ⟨h_step_hyp_47250⟩ := matrix_linear_nonempty_lem_4 (ht.comp_equiv (Finite.equivFin t).symm)
  have hcard : Nat.card t = n := by
    have h1 := Module.finrank_eq_card_basis deriv_sum_eq_of_coeff_lem
    have h2 := Module.finrank_eq_card_basis h_step_hyp_47250
    simp only [Fintype.card_fin] at h1 h2
    omega
  let e : t ≃ Fin n := (Finite.equivFin t).trans (finCongr hcard)
  have hmem : ∀ s : Fin n, ∃ I, r I = (e.symm s : K) := fun s => primeSpectrumIdealPrimeDef (e.symm s).2
  choose I hI using hmem
  refine ⟨n, deriv_sum_eq_of_coeff_lem, Fin.cons J₀ I, hn, ?_, ?_⟩
  · simpa only [Fin.cons_zero, hW] using h_matrix_det_ne_zero_hyp_8
  · have h_eq_hyp_9734 : (fun s : Fin n =>
        (Matrix.of fun i j => ∑ l, V ((Fin.cons J₀ I : Fin (n + 1) → Fin n → Fin p) s.succ i) l * deriv_sum_eq_of_coeff_lem j (z l)).det /
          (Matrix.of fun i j => ∑ l, V ((Fin.cons J₀ I : Fin (n + 1) → Fin n → Fin p) 0 i) l * deriv_sum_eq_of_coeff_lem j (z l)).det) =
        ((↑) : t → K) ∘ e.symm := by
      funext s
      rw [Function.comp_apply, ← hI s]
      simp only [Fin.cons_succ, Fin.cons_zero, r, hW]
    rw [h_eq_hyp_9734]
    exact (ht.comp_equiv e.symm).1

end Corollaries.LogCotangent.MatrixLinearNs1810
