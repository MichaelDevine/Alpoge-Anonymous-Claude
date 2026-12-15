module
public import Proofs.PolynomialRings.ArtinGaloisNs1422MvpolyPolyIdeal

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeightsStateNs.ArtinGaloisNs1422

open MvPolynomial

namespace CombinatoricsGraphNs1066

variable {K : Type} [Field K]

theorem det_sum_prop_of_mvpoly_poly_lem {σ : Type} {n : ℕ} (M : Matrix (Fin n) (Fin n) (MvPolynomial σ K))
    (a b : Fin n → ℕ) (hM : ∀ r c, M r c ≠ 0 → a r ≤ b c ∧ (M r c).IsHomogeneous (b c - a r))
    (D : ℕ) (hD : D + ∑ r, a r = ∑ c, b c) : M.det.IsHomogeneous D := by
  rw [Matrix.det_apply']
  refine IsHomogeneous.sum _ _ _ fun τ _ => ?_
  have hε : IsHomogeneous ((Equiv.Perm.sign τ : ℤ) : MvPolynomial σ K) 0 := by
    rw [← map_intCast (C : K →+* MvPolynomial σ K)]
    exact isHomogeneous_C _ _
  rw [← zero_add D]
  refine hε.mul ?_
  by_cases hz : ∃ c, M (τ c) c = 0
  · obtain ⟨c, hc⟩ := hz
    rw [Finset.prod_eq_zero (f := fun i => M (τ i) i) (Finset.mem_univ c) hc]
    exact isHomogeneous_zero _ _ _
  · push Not at hz
    have mvpoly_poly_tot_deg_le_lem_206 := IsHomogeneous.prod Finset.univ (fun c => M (τ c) c) (fun c => b c - a (τ c))
      fun c _ => (hM (τ c) c (hz c)).2
    convert mvpoly_poly_tot_deg_le_lem_206 using 1
    have h_step_hyp_4030 : ∑ c, a (τ c) = ∑ r, a r := Equiv.sum_comp τ a
    have hsum : ∑ c, (b c - a (τ c)) + ∑ c, a (τ c) = ∑ c, b c := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun c _ => Nat.sub_add_cancel (hM (τ c) c (hz c)).1
    omega

theorem coeff_prop_of_card_lem {q m k : ℕ} {f : MvPolynomial (Fin (q + 1)) K} (hf : f.IsHomogeneous m)
    (hk : k ≤ m) : ((finSuccEquiv K q f).coeff k).IsHomogeneous (m - k) :=
  hf.finSuccEquiv_coeff_isHomogeneous k (m - k) (by omega)

def matrixLinearDef_422 (m : ℕ) (c : Fin (m + m)) : ℕ :=
  Fin.addCases (fun j : Fin m => m + (j : ℕ)) (fun j : Fin m => m + (j : ℕ)) c

theorem mvpoly_poly_eq_of_sum_lem_2 (m : ℕ) : m * m + ∑ r : Fin (m + m), (r : ℕ) = ∑ c, matrixLinearDef_422 m c := by
  simp only [Fin.sum_univ_add, matrixLinearDef_422, Fin.addCases_left, Fin.addCases_right, Fin.val_castAdd,
    Fin.val_natAdd, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  ring

theorem combinatorics_graph_le_of_mvpoly_poly_lem_44 {q m : ℕ} {f g : MvPolynomial (Fin (q + 1)) K} (hf : f.IsHomogeneous m)
    (hg : g.IsHomogeneous m) (r c : Fin (m + m))
    (hrc : (finSuccEquiv K q f).sylvester (finSuccEquiv K q g) m m r c ≠ 0) :
    (r : ℕ) ≤ matrixLinearDef_422 m c ∧
      ((finSuccEquiv K q f).sylvester (finSuccEquiv K q g) m m r c).IsHomogeneous (matrixLinearDef_422 m c - r) := by
  induction c using Fin.addCases with
  | left j =>
    simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left, matrixLinearDef_422] at hrc ⊢
    split_ifs at hrc ⊢ with h
    · obtain ⟨h1, h2⟩ := h
      refine ⟨by omega, ?_⟩
      have := coeff_prop_of_card_lem hg (k := (r : ℕ) - j) (by omega)
      convert this using 1
      omega
    · exact absurd rfl hrc
  | right j =>
    simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right, matrixLinearDef_422] at hrc ⊢
    split_ifs at hrc ⊢ with h
    · obtain ⟨h1, h2⟩ := h
      refine ⟨by omega, ?_⟩
      have := coeff_prop_of_card_lem hf (k := (r : ℕ) - j) (by omega)
      convert this using 1
      omega
    · exact absurd rfl hrc

end CombinatoricsGraphNs1066

open CombinatoricsGraphNs1066 in
theorem combinatorics_graph_eq_lem_750 : CombinatoricsGraphNs1066 := by
  intro K _ q m f g hf hg
  exact det_sum_prop_of_mvpoly_poly_lem _ (fun r => (r : ℕ)) (matrixLinearDef_422 m) (combinatorics_graph_le_of_mvpoly_poly_lem_44 hf hg) (m * m) (mvpoly_poly_eq_of_sum_lem_2 m)

end Arithmetic2.AbelianHeightsStateNs.ArtinGaloisNs1422
