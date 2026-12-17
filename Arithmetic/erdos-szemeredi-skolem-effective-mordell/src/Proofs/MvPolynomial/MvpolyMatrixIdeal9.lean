module
public import Proofs.MvPolynomial.MvpolyMatrixDet82
public import Proofs.General.AuxLeLemmas21

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs2876
open MvPolynomial aux_sym_5167.V.aux_sym_7037 Fintype Matrix
open scoped Nat

private theorem aux_sym_6714 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : aux_sym_388 g P) :
    aux_sym_388 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem ideal_mem_of_ring_hom_lem {R S κ : Type} [CommRing R] [CommRing S] (F : R →+* S) (f : κ → R) {p : R}
    (hp : p ∈ Ideal.span (Set.range f)) : F p ∈ Ideal.span (Set.range (F ∘ f)) := by
  have := Ideal.mem_map_of_mem F hp
  rwa [Ideal.map_span, ← Set.range_comp] at this

theorem aux_lem_2107 {Λ : Type} [CommRing Λ] {N M : ℕ} (hN : 0 < N) (hNM : N ≤ M)
    (hM : IsUnit ((M ! : ℕ) : Λ)) : IsUnit (N : Λ) :=
  isUnit_of_dvd_unit (Nat.cast_dvd_cast (Nat.dvd_factorial hN hNM)) hM

theorem aux_sym_7686 : auxDef_4578 := by
  intro G G' hL hSM hS g σ κ _ _ f h hcard hf hh hreg Λ _ hunit x hx
  have hG := hL.1
  have h1 : g + 2 ≤ G^[1] g := hG.aux_le_lem_2123 g
  have h2 : G (g + 2) ≤ G^[2] g := hG.aux_le_lem_6 h1
  have h3 : G (G (g + 2)) ≤ G^[3] g := hG.aux_le_lem_6 h2
  have hg2 : g + 2 ≤ G (g + 2) := hG.aux_le_lem_2123 (g + 2) |>.trans' (by omega)
  have hB' : G (g + 2) ≤ G' g := hL.le h2 (by norm_num)
  have hN' : G (G (g + 2)) ≤ G' g := hL.le h3 (by norm_num)
  obtain ⟨m, B, hBs, hAB, h_step_24503⟩ := hSM (g + 2) σ Unit Unit κ (Matrix.of fun _ _ => h) f
    ⟨by simp only [card_unit]; omega, fun _ _ => aux_sym_6714 (by omega) hh⟩ (by omega)
    (fun j => aux_sym_6714 (by omega) (hf j))
  have h_step_43187 : IsUnit (((G (g + 2))! : ℕ) : Λ) :=
    isUnit_of_dvd_unit (Nat.cast_dvd_cast (Nat.factorial_dvd_factorial hB')) hunit
  obtain ⟨z, hz⟩ := h_step_24503 Λ h_step_43187 (fun _ => x) (fun _ => by
    simpa [Matrix.mulVec, dotProduct] using hx)
  have hgen : ∀ j, aux_sym_1546 Λ (B () j) ∈ mvpolyIdealDef_4 Λ f := by
    intro j
    have hj : h * B () j ∈ Ideal.span (Set.range f) := by
      simpa [Matrix.mul_apply] using hAB () j
    have hQ : aux_sym_1546 ℚ (B () j) ∈ mvpolyIdealDef_4 ℚ f := by
      apply hreg
      have := ideal_mem_of_ring_hom_lem (aux_sym_1546 ℚ) f hj
      rw [map_mul] at this
      exact this
    obtain ⟨c, hc⟩ := (Ideal.mem_span_range_iff_exists_fun).1 hQ
    obtain ⟨N, y, aux_sym_6804, h_step_41110, -, hy⟩ := hS (G (g + 2)) σ Unit κ (Matrix.of fun _ k => f k) (fun _ => B () j)
      ⟨by simp only [card_unit]; omega, fun _ k => aux_sym_6714 (by omega) (hf k)⟩
      (fun _ => hBs.2 () j)
      ⟨c, by funext u; simp [Matrix.mulVec, dotProduct, ← hc, mul_comm]⟩
    have h_step_12668 : (N : MvPolynomial σ Λ) * aux_sym_1546 Λ (B () j) ∈ mvpolyIdealDef_4 Λ f := by
      have e := congrArg (aux_sym_1546 Λ) (congrFun hy ())
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.smul_apply, map_sum, map_mul, map_natCast,
        nsmul_eq_mul] at e
      rw [← e]
      exact Ideal.sum_mem _ fun k _ => Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨k, rfl⟩)
    have h_step_3933 : IsUnit (N : MvPolynomial σ Λ) := by
      rw [← map_natCast (C : Λ →+* MvPolynomial σ Λ)]
      exact (aux_lem_2107 aux_sym_6804 (h_step_41110.trans hN') hunit).map C
    exact (Ideal.unit_mul_mem_iff_mem _ h_step_3933).1 h_step_12668
  have hxz := congrFun hz ()
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply] at hxz
  rw [← hxz]
  exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_right _ _ (hgen j)

end aux_sym_5167.AuxNs2876
