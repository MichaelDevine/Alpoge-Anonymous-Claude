module
public import Proofs.MatrixLinear.AbelianHeightsMatrixLinear24
public import Proofs.PolynomialRings.PolynomialRingsNs260MvpolyPolyEq
public import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticNs422

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix Complex

variable {g : ℕ}

open Arithmetic2.PolynomialRingsNs260

private def abelianHeightsDef_36 (x : absDef_104 g) : combinatoricsGraphDef_64 g →ₐ[ℂ] ℂ :=
  (Pi.evalAlgHom ℂ (fun _ : absDef_104 g => ℂ) x).comp (combinatoricsGraphDef_64 g).val

private theorem mvpoly_poly_eq_lem_910 {M : ℕ} (N : PolynomialRingsNs1976 g M) (x : absDef_104 g) :
    (abelianHeightsDef_36 x).toRingHom.comp (MvPolynomial.aeval N.sum_eq_lem_32).toRingHom =
      MvPolynomial.eval fun i => (N.sum_eq_lem_32 i).1 x := by
  refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_) <;> simp [abelianHeightsDef_36]

private theorem mvpoly_poly_eq_lem_1264 {M : ℕ} (N : PolynomialRingsNs1976 g M) (x : absDef_104 g) (y : combinatoricsGraphDef_64 g)
    (ν : Polynomial (MvPolynomial (matrixDef_596 g) ℂ)) :
    (Polynomial.eval₂ (MvPolynomial.aeval N.sum_eq_lem_32).toRingHom y ν).1 x =
      (ν.map (MvPolynomial.eval fun i => (N.sum_eq_lem_32 i).1 x)).eval (y.1 x) := by
  have := Polynomial.hom_eval₂ ν (MvPolynomial.aeval N.sum_eq_lem_32).toRingHom (abelianHeightsDef_36 x).toRingHom y
  rw [mvpoly_poly_eq_lem_910] at this
  rw [Polynomial.eval_map]
  exact this

theorem PolynomialRingsNs1976.combinatorics_graph_eq_of_mvpoly_poly_lem_10 {M : ℕ} {c : ℝ} (hL : CoreArithmeticNs422 g c M) :
    ∀ (N : PolynomialRingsNs1976 g M) (y : combinatoricsGraphDef_64 g), y ∈ polynomialRingsDef_704 g M →
      ∃ (ν : Polynomial (MvPolynomial (matrixDef_596 g) ℂ)) (δ : MvPolynomial (matrixDef_596 g) ℂ), ν.Monic ∧ δ ≠ 0 ∧
        Polynomial.eval₂ (MvPolynomial.aeval N.sum_eq_lem_32).toRingHom y ν = 0 ∧
        ∀ w₀, MvPolynomial.eval w₀ δ ≠ 0 → ∀ y₀ : ℂ, (ν.map (MvPolynomial.eval w₀)).eval y₀ = 0 →
          ∃ x : absDef_104 g, (∀ i, (N.sum_eq_lem_32 i).1 x = w₀ i) ∧ y.1 x = y₀ := by
  classical
  intro N y hy
  obtain ⟨δ, K, hδ, hcard, hdiff, hbound⟩ := PolynomialRingsNs1976.mvpoly_poly_diff_on_exists_lem_2 hL N y hy
  have hex : ∀ j, ∃ q : MvPolynomial (matrixDef_596 g) ℂ, ∀ w, MvPolynomial.eval w δ ≠ 0 →
      N.matrixLinearDef_808 y j w = MvPolynomial.eval w q := fun j => by
    obtain ⟨C, D, hb⟩ := hbound j
    exact mvpoly_poly_ne_zero_lem_262 hδ (hdiff j) hb
  choose p hp using hex
  let q : ℕ → MvPolynomial (matrixDef_596 g) ℂ := fun j => if j = 0 then 1 else p j
  have hq : ∀ w, MvPolynomial.eval w δ ≠ 0 → ∀ (hf : (N.matrixLinearDef_24 y w).Finite) (j : ℕ),
      MvPolynomial.eval w (q j) = hf.toFinset.val.esymm j := by
    intro w hw hf j
    by_cases hj : j = 0
    · subst hj; simp [q, Multiset.esymm]
    · simp [q, hj, ← hp j w hw, PolynomialRingsNs1976.matrixLinearDef_808, hf]
  let ν : Polynomial (MvPolynomial (matrixDef_596 g) ℂ) :=
    ∑ j ∈ Finset.range (K + 1), Polynomial.C ((-1) ^ j * q j) * Polynomial.X ^ (K - j)
  have hν : ∀ w, MvPolynomial.eval w δ ≠ 0 → ∀ hf : (N.matrixLinearDef_24 y w).Finite, hf.toFinset.card = K →
      ν.map (MvPolynomial.eval w) = (hf.toFinset.val.map fun t => Polynomial.X - Polynomial.C t).prod := by
    intro w hw hf hK
    rw [Multiset.prod_X_sub_X_eq_sum_esymm, Finset.card_val, hK]
    simp only [ν, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C,
      Polynomial.map_X]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [hq w hw hf j, mul_assoc]
  refine ⟨ν, δ, ?_, hδ, ?_, ?_⟩
  · have h0 : Polynomial.C ((-1 : MvPolynomial (matrixDef_596 g) ℂ) ^ 0 * q 0) * Polynomial.X ^ (K - 0) =
        Polynomial.X ^ K := by simp [q]
    simp only [ν]
    rw [Finset.sum_range_succ', h0, add_comm]
    refine (Polynomial.monic_X_pow K).add_of_left ?_
    rw [Polynomial.degree_X_pow]
    refine (Polynomial.degree_sum_le _ _).trans_lt
      ((Finset.sup_lt_iff (WithBot.bot_lt_coe K)).2 fun j hj => ?_)
    rw [Finset.mem_range] at hj
    exact (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt (Nat.cast_lt.2 (by omega))
  ·
    have hD : MvPolynomial.aeval N.sum_eq_lem_32 δ ≠ 0 := fun h0 =>
      hδ (algebraicIndependent_iff_injective_aeval.1 N.polynomial_rings_eq_lem_1436 (h0.trans (map_zero _).symm))
    have hmul : Polynomial.eval₂ (MvPolynomial.aeval N.sum_eq_lem_32).toRingHom y ν * MvPolynomial.aeval N.sum_eq_lem_32 δ = 0 := by
      refine Subtype.ext (funext fun x => ?_)
      show (Polynomial.eval₂ (MvPolynomial.aeval N.sum_eq_lem_32).toRingHom y ν).1 x * (MvPolynomial.aeval N.sum_eq_lem_32 δ).1 x = 0
      have h_coeff_ne_zero_hyp_14 := RingHom.congr_fun (mvpoly_poly_eq_lem_910 N x) δ
      change (MvPolynomial.aeval N.sum_eq_lem_32 δ).1 x = _ at h_coeff_ne_zero_hyp_14
      rw [h_coeff_ne_zero_hyp_14, mvpoly_poly_eq_lem_1264]
      by_cases hw : MvPolynomial.eval (fun i => (N.sum_eq_lem_32 i).1 x) δ = 0
      · rw [hw, mul_zero]
      obtain ⟨hf, hK⟩ := hcard _ hw
      rw [hν _ hw hf hK, Polynomial.eval_multiset_prod, Multiset.prod_eq_zero, zero_mul]
      rw [Multiset.map_map, Multiset.mem_map]
      exact ⟨y.1 x, hf.mem_toFinset.2 ⟨x, fun i => rfl, rfl⟩, by simp⟩
    exact (mul_eq_zero.1 hmul).resolve_right hD
  · intro w₀ hw₀ y₀ hy₀
    obtain ⟨hf, hK⟩ := hcard w₀ hw₀
    rw [hν w₀ hw₀ hf hK, Polynomial.eval_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.map_map,
      Multiset.mem_map] at hy₀
    obtain ⟨v, core_arithmetic_eq_lem_15176, abs_sum_le_lem_246⟩ := hy₀
    have hyv : y₀ = v := by simpa [sub_eq_zero] using abs_sum_le_lem_246
    obtain ⟨x, hx, hxv⟩ := hf.mem_toFinset.1 (Finset.mem_def.2 core_arithmetic_eq_lem_15176)
    exact ⟨x, hx, hxv.trans hyv.symm⟩

theorem PolynomialRingsNs1976.combinatorics_graph_eq_of_mvpoly_poly_lem_32 (h : IsMatrixLinearExistsPred10) (g : ℕ) : ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
    0 < M → 4 ∣ M → ∀ (N : PolynomialRingsNs1976 g M) (y : combinatoricsGraphDef_64 g), y ∈ polynomialRingsDef_704 g M →
      ∃ (ν : Polynomial (MvPolynomial (matrixDef_596 g) ℂ)) (δ : MvPolynomial (matrixDef_596 g) ℂ), ν.Monic ∧ δ ≠ 0 ∧
        Polynomial.eval₂ (MvPolynomial.aeval N.sum_eq_lem_32).toRingHom y ν = 0 ∧
        ∀ w₀, MvPolynomial.eval w₀ δ ≠ 0 → ∀ y₀ : ℂ, (ν.map (MvPolynomial.eval w₀)).eval y₀ = 0 →
          ∃ x : absDef_104 g, (∀ i, (N.sum_eq_lem_32 i).1 x = w₀ i) ∧ y.1 x = y₀ := by
  obtain ⟨c, M₀, h_step_hyp_8892⟩ := core_arithmetic_le_lem_1884 h g
  exact ⟨M₀, fun M hM prop_fld_1538 h_le_hyp_9894 => PolynomialRingsNs1976.combinatorics_graph_eq_of_mvpoly_poly_lem_10 (h_step_hyp_8892 M hM prop_fld_1538 h_le_hyp_9894)⟩

end Arithmetic2.AbelianHeights
