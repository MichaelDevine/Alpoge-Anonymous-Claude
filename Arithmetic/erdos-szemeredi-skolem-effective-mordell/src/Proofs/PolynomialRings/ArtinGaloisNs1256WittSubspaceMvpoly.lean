module
public import Proofs.MatrixLinear.ArtinGaloisNs1256MatrixLinearNs1432
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe

@[expose] public section

noncomputable section
namespace Arithmetic2.ArtinGaloisNs1256
open MvPolynomial Arithmetic2.V.EffectiveForm Fintype Matrix
open scoped Nat

private theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded2 g P) :
    Bounded2 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem ideal_mem_lem_18 {R S κ : Type} [CommRing R] [CommRing S] (F : R →+* S) (f : κ → R) {p : R}
    (hp : p ∈ Ideal.span (Set.range f)) : F p ∈ Ideal.span (Set.range (F ∘ f)) := by
  have := Ideal.mem_map_of_mem F hp
  rwa [Ideal.map_span, ← Set.range_comp] at this

theorem polynomial_rings_prop_lem_130 {Λ : Type} [CommRing Λ] {N M : ℕ} (hN : 0 < N) (hNM : N ≤ M)
    (hM : IsUnit ((M ! : ℕ) : Λ)) : IsUnit (N : Λ) :=
  isUnit_of_dvd_unit (Nat.cast_dvd_cast (Nat.dvd_factorial hN hNM)) hM

theorem polynomial_rings_eq_lem_5158 : IsMatrixLinearEqPred570 := by
  intro G G' hL hSM hS g σ κ _ _ f h hcard hf hh hreg Λ _ hunit x hx
  have hG := hL.1
  have h1 : g + 2 ≤ G^[1] g := hG.witt_subspace_le_lem_236 g
  have h2 : G (g + 2) ≤ G^[2] g := hG.abelian_heights_le_lem_2 h1
  have h3 : G (G (g + 2)) ≤ G^[3] g := hG.abelian_heights_le_lem_2 h2
  have hg2 : g + 2 ≤ G (g + 2) := hG.witt_subspace_le_lem_236 (g + 2) |>.trans' (by omega)
  have hB' : G (g + 2) ≤ G' g := hL.le h2 (by norm_num)
  have hN' : G (G (g + 2)) ≤ G' g := hL.le h3 (by norm_num)
  obtain ⟨m, B, hBs, hAB, h_ne_zero_hyp_872⟩ := hSM (g + 2) σ Unit Unit κ (Matrix.of fun _ _ => h) f
    ⟨by simp only [card_unit]; omega, fun _ _ => witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega) hh⟩ (by omega)
    (fun j => witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega) (hf j))
  have h_step_hyp_48802 : IsUnit (((G (g + 2))! : ℕ) : Λ) :=
    isUnit_of_dvd_unit (Nat.cast_dvd_cast (Nat.factorial_dvd_factorial hB')) hunit
  obtain ⟨z, hz⟩ := h_ne_zero_hyp_872 Λ h_step_hyp_48802 (fun _ => x) (fun _ => by
    simpa [Matrix.mulVec, dotProduct] using hx)
  have hgen : ∀ j, mvpolyPolyIdealDef_42 Λ (B () j) ∈ mvpolyPolyIdealDef_16 Λ f := by
    intro j
    have hj : h * B () j ∈ Ideal.span (Set.range f) := by
      simpa [Matrix.mul_apply] using hAB () j
    have hQ : mvpolyPolyIdealDef_42 ℚ (B () j) ∈ mvpolyPolyIdealDef_16 ℚ f := by
      apply hreg
      have := ideal_mem_lem_18 (mvpolyPolyIdealDef_42 ℚ) f hj
      rw [map_mul] at this
      exact this
    obtain ⟨c, hc⟩ := (Ideal.mem_span_range_iff_exists_fun).1 hQ
    obtain ⟨N, y, val_fld_4070, h_abs_le_hyp_192, -, hy⟩ := hS (G (g + 2)) σ Unit κ (Matrix.of fun _ k => f k) (fun _ => B () j)
      ⟨by simp only [card_unit]; omega, fun _ k => witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega) (hf k)⟩
      (fun _ => hBs.2 () j)
      ⟨c, by funext u; simp [Matrix.mulVec, dotProduct, ← hc, mul_comm]⟩
    have h_mvpoly_poly_mem_hyp_6 : (N : MvPolynomial σ Λ) * mvpolyPolyIdealDef_42 Λ (B () j) ∈ mvpolyPolyIdealDef_16 Λ f := by
      have e := congrArg (mvpolyPolyIdealDef_42 Λ) (congrFun hy ())
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.smul_apply, map_sum, map_mul, map_natCast,
        nsmul_eq_mul] at e
      rw [← e]
      exact Ideal.sum_mem _ fun k _ => Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨k, rfl⟩)
    have h_le_hyp_1094 : IsUnit (N : MvPolynomial σ Λ) := by
      rw [← map_natCast (C : Λ →+* MvPolynomial σ Λ)]
      exact (polynomial_rings_prop_lem_130 val_fld_4070 (h_abs_le_hyp_192.trans hN') hunit).map C
    exact (Ideal.unit_mul_mem_iff_mem _ h_le_hyp_1094).1 h_mvpoly_poly_mem_hyp_6
  have hxz := congrFun hz ()
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply] at hxz
  rw [← hxz]
  exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_right _ _ (hgen j)

end Arithmetic2.ArtinGaloisNs1256
