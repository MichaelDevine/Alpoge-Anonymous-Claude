module
public import Proofs.PolynomialRings.PolynomialRingsNs198WittSubspaceMvpoly
public import Proofs.MatrixLinear.PolynomialRingsNs198MvpolyPolyEq
public import Proofs.PolynomialRings.PolynomialRingsNs198PolynomialRingsMvpoly
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe

@[expose] public section

noncomputable section
namespace Arithmetic2.ArtinGaloisNs1256
open MvPolynomial Arithmetic2.V.EffectiveForm Fintype Matrix
open scoped Nat

namespace PolynomialRingsNs198

def matrixMvpolyPolyDef_10 {R κ σ μ ν : Type} [CommRing R] [DecidableEq μ] (F : μ → MvPolynomial σ R)
    (H : ν → MvPolynomial σ R) (D : κ → μ → MvPolynomial σ R) :
    Matrix μ ((κ × μ) ⊕ (μ × μ × μ) ⊕ (μ × ν)) (MvPolynomial σ R) :=
  Matrix.of fun j x => match x with
    | .inl (t, k) => D t j * F k
    | .inr (.inl (j', l, k)) => if j' = j then F l * F k else 0
    | .inr (.inr (j', i)) => if j' = j then H i else 0

variable {R S κ σ μ ν : Type} [CommRing R] [CommRing S] [Fintype κ] [Fintype μ] [Fintype ν] [DecidableEq μ]

theorem sum_eq_of_mvpoly_poly_lem_62 (F : μ → MvPolynomial σ R) (H : ν → MvPolynomial σ R) (D : κ → μ → MvPolynomial σ R)
    (x : (κ × μ) ⊕ (μ × μ × μ) ⊕ (μ × ν) → MvPolynomial σ R) (j : μ) :
    (matrixMvpolyPolyDef_10 F H D *ᵥ x) j = ∑ t, D t j * ∑ k, x (.inl (t, k)) * F k +
      ∑ l, ∑ k, x (.inr (.inl (j, l, k))) * (F l * F k) + ∑ i, x (.inr (.inr (j, i))) * H i := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, matrixMvpolyPolyDef_10,
    Matrix.of_apply]
  rw [add_assoc]
  congr 1
  · simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun k _ => by ring
  · congr 1
    · rw [Finset.sum_eq_single j (fun b _ hb => by simp [hb]) (by simp)]
      exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => by simp only [↓reduceIte]; ring
    · rw [Finset.sum_eq_single j (fun b _ hb => by simp [hb]) (by simp)]
      exact Finset.sum_congr rfl fun i _ => by simp only [↓reduceIte]; ring

omit [Fintype κ] [Fintype μ] [Fintype ν] in
theorem polynomial_rings_eq_of_mvpoly_poly_lem_608 (f : MvPolynomial σ R →+* MvPolynomial σ S) (F : μ → MvPolynomial σ R)
    (H : ν → MvPolynomial σ R) (D : κ → μ → MvPolynomial σ R) :
    (matrixMvpolyPolyDef_10 F H D).map f = matrixMvpolyPolyDef_10 (fun j => f (F j)) (fun i => f (H i)) fun t j => f (D t j) := by
  ext j x
  rcases x with ⟨t, k⟩ | ⟨j', l, k⟩ | ⟨j', i⟩ <;> simp [matrixMvpolyPolyDef_10, apply_ite f]

end PolynomialRingsNs198

open PolynomialRingsNs198 in
theorem polynomial_rings_eq_lem_2464 : IsMatrixLinearEqPred24 := by
  intro G G' hGG' matrixLinearDef_1242 hrel E g ι κ _ _ w z hw hz hs N hN hdvd
  classical
  have h_step_hyp_55074 : CoreArithmeticNs3170 G := hGG'.1
  have h_step_hyp_26574 : IsMvpolyPolyMatrixExistsPred G := matrixLinearDef_1242.2.2.1
  obtain ⟨h, hh, h_exists_hyp_74⟩ := hrel E g ι w hw
  have core_arithmetic_eq_lem_15176 : E.ConvexMeasureNs1988 (2 * g) (Sum.elim z w) := by
    refine ⟨by have := hw.1; omega, by rw [Fintype.card_sum]; have := hw.2.1; have := hz.2.1; omega, ?_⟩
    rintro (t | i)
    · obtain ⟨P, hP0, hPb, hPz⟩ := hz.2.2 t
      exact ⟨P, hP0, witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega) hPb, hPz⟩
    · obtain ⟨P, hP0, hPb, hPz⟩ := hw.2.2 i
      exact ⟨P, hP0, witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega) hPb, hPz⟩
  obtain ⟨F, hF, h_mem_hyp_3276⟩ := hrel E (2 * g) (κ ⊕ ι) (Sum.elim z w) core_arithmetic_eq_lem_15176
  obtain ⟨e, c, d, hq⟩ := mvpoly_poly_exists_lem_250 w z F h (G (2 * g))! (G g)! (Nat.factorial_ne_zero _)
    (Nat.factorial_ne_zero _) (fun j => (hF j).1) h_mem_hyp_3276 h_exists_hyp_74 hs
  have h2g : 2 * g ≤ G^[1] g := by
    have := h_step_hyp_55074.log_le_lem_14 (i := 0) (b := g) (x := g) (y := g) le_rfl le_rfl
    simpa [two_mul] using this
  have matrix_linear_eq_zero_lem_508 : G (2 * g) ≤ G^[2] g := h_step_hyp_55074.abelian_heights_le_lem_2 h2g
  have hgm : 2 * g < G (2 * g) := h_step_hyp_55074.core_arithmetic_le_lem_36 _
  have h_le_hyp_13552 : G g ≤ G (2 * g) := h_step_hyp_55074.1 (by omega)
  have h_le_hyp_5046 : 3 ≤ G^[2] g := le_trans (by norm_num) (h_step_hyp_55074.core_arithmetic_le_lem_2840 g)
  have h_le_hyp_4856 : 5 ≤ G^[3] g := h_step_hyp_55074.up (le_trans (by norm_num) (h_step_hyp_55074.core_arithmetic_le_lem_2840 g)) (by norm_num)
  have prop_fld_212 : G (2 * g) ^ 3 ≤ G^[3] g := h_step_hyp_55074.artin_galois_le_of_nat_deg_lem matrix_linear_eq_zero_lem_508 h_le_hyp_5046
  have hsize : 5 * G (2 * g) ^ 3 ≤ G^[4] g := h_step_hyp_55074.tensor_liouville_le_lem_8 h_le_hyp_4856 prop_fld_212
  have val_fld_3692 : G (5 * G (2 * g) ^ 3) ≤ G^[5] g := h_step_hyp_55074.abelian_heights_le_lem_2 hsize
  have h_lt_hyp_344 : 1 ≤ G (2 * g) := by omega
  have hmM : G (2 * g) ≤ G (2 * g) ^ 3 := Nat.le_self_pow (by norm_num) (G (2 * g))
  have hmm : G (2 * g) * G (2 * g) ≤ G (2 * g) ^ 3 := by rw [pow_three]; exact Nat.le_mul_of_pos_left _ h_lt_hyp_344
  have h_step_hyp_54488 : G (2 * g) ≤ 5 * G (2 * g) ^ 3 := by omega
  have hκ : card κ ≤ g := hz.2.1
  have hι : card ι ≤ g := hw.2.1
  let H : Fin (G g) → MvPolynomial (κ ⊕ ι) ℤ := fun i => rename Sum.inr (h i)
  let A := matrixMvpolyPolyDef_10 F H fun t j => pderiv (Sum.inl t) (F j)
  have h_step_hyp_47216 : ConvexMeasurePermNs (5 * G (2 * g) ^ 3) A := by
    refine ⟨?_, ?_⟩
    · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
      have h1 : card κ * G (2 * g) ≤ G (2 * g) * G (2 * g) := Nat.mul_le_mul_right _ (by omega)
      have h2 : G (2 * g) * G g ≤ G (2 * g) * G (2 * g) := Nat.mul_le_mul_left _ h_le_hyp_13552
      have h3 : G (2 * g) * G (2 * g) * G (2 * g) = G (2 * g) ^ 3 := by ring
      linarith
    · rintro j (⟨t, k⟩ | ⟨j', l, k⟩ | ⟨j', i⟩)
      · have hA : A j (.inl (t, k)) = pderiv (Sum.inl t) (F j) * F k := rfl
        rw [hA]
        exact witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega) (polynomial_rings_prop_of_mvpoly_poly_lem_300 (deriv_prop_of_mvpoly_poly_lem_30 (hF j).2 (Sum.inl t)) (hF k).2)
      · have hA : A j (.inr (.inl (j', l, k))) = if j' = j then F l * F k else 0 := rfl
        rw [hA]
        split_ifs
        · exact witt_subspace_prop_of_mvpoly_poly_lem_190 (g := G (2 * g) + G (2 * g)) (by omega) (polynomial_rings_prop_of_mvpoly_poly_lem_300 (hF l).2 (hF k).2)
        · exact mvpoly_poly_le_lem_90 _
      · have hA : A j (.inr (.inr (j', i))) = if j' = j then H i else 0 := rfl
        rw [hA]
        split_ifs
        · exact witt_subspace_prop_of_mvpoly_poly_lem_190 (g := G g) (by omega) (polynomial_rings_prop_of_mvpoly_poly_lem_1020 _ (hh i).2)
        · exact mvpoly_poly_le_lem_90 _
  have hb : ∀ j, Bounded2 (5 * G (2 * g) ^ 3) (F j) := fun j => witt_subspace_prop_of_mvpoly_poly_lem_190 h_step_hyp_54488 (hF j).2
  have hex : ∃ x, A.map (mvpolyPolyIdealDef_42 ℚ) *ᵥ x = mvpolyPolyIdealDef_42 ℚ ∘ F := by
    refine ⟨fun x => match x with
      | .inl (t, k) => e t k
      | .inr (.inl (j, l, k)) => c j l k
      | .inr (.inr (j, i)) => d j i, ?_⟩
    funext j
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_608, sum_eq_of_mvpoly_poly_lem_62, Function.comp_apply, hq j]
    simp only [H, pderiv_map]
  obtain ⟨N₀, x, h_lt_hyp_1582, h_le_hyp_7460, -, hx⟩ := h_step_hyp_26574 (5 * G (2 * g) ^ 3) (κ ⊕ ι) (Fin (G (2 * g))) _ A F h_step_hyp_47216 hb hex
  have hN₀ : N₀ ∣ N :=
    (Nat.dvd_factorial h_lt_hyp_1582 ((h_le_hyp_7460.trans val_fld_3692).trans (hGG'.le le_rfl (by norm_num)))).trans hdvd
  have hn₁ : (G (2 * g))! ∣ N :=
    (Nat.factorial_dvd_factorial (hGG'.le matrix_linear_eq_zero_lem_508 (by norm_num))).trans hdvd
  refine polynomial_rings_prop_of_mvpoly_poly_lem_164 w z F h N (G (2 * g))! N₀ hN hn₁ hN₀ (fun j => (hF j).1) h_mem_hyp_3276 (fun i => (hh i).1)
    (fun t k => x (.inl (t, k))) (fun j l k => x (.inr (.inl (j, l, k)))) (fun j i => x (.inr (.inr (j, i)))) ?_
  intro j
  have := congrFun hx j
  rw [sum_eq_of_mvpoly_poly_lem_62, Pi.smul_apply] at this
  exact this.symm

end Arithmetic2.ArtinGaloisNs1256
