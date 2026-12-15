module
public import Proofs.ArtinGalois.ArtinGaloisNs2296MvpolyPolyAbs

@[expose] public section

noncomputable section

namespace Corollaries.ArtinGaloisNs2296

open Finset

private theorem polynomial_rings_exists_of_mvpoly_poly_lem_116 {n s : ℕ}
    {G : Fin s → MvPolynomial (Fin n) ℤ} (hG : IsMvpolyPolyMvpolyDvdPred2 G) : ∃ i, G i ≠ 0 := by
  by_contra h
  simp only [not_exists, not_not] at h
  exact not_isUnit_zero (hG 0 fun i => by simp [h i])

private theorem mvpoly_poly_coeff_eq_lem_102 (P : MvPolynomial (Fin 0) ℤ) (x : Fin 0 → ℤ) :
    MvPolynomial.eval x P = P.coeff 0 := by
  conv_lhs => rw [P.as_sum]
  rw [MvPolynomial.eval_sum]
  have hsub : P.support ⊆ {0} := fun m _ => by
    simp [Subsingleton.elim m 0]
  rw [Finset.sum_subset hsub (fun m _ hm => by simp_all)]
  simp

private theorem polynomial_rings_eq_zero_of_mvpoly_poly_lem_242 (P : MvPolynomial (Fin 0) ℤ)
    (h : P.coeff 0 = 0) : P = 0 := by
  ext m
  simp [Subsingleton.elim m 0, h]

private theorem mvpoly_poly_card_ne_zero_lem_2 (lo hi : Fin 0 → ℤ) : #(Icc lo hi) = 1 := by
  simp [Pi.card_Icc]

private theorem polynomial_rings_lt_of_mvpoly_poly_lem_8 {s : ℕ}
    {G : Fin s → MvPolynomial (Fin 0) ℤ} {e H : ℕ} (hG : IsMvpolyPolyMvpolyDvdPred2 G)
    (hsize : ∀ i, CoreArithmeticNs3446 e H (G i)) {z : ℕ} {lo hi : Fin 0 → ℤ}
    (hc : mvpolyPolyDef_798 G z lo hi ≠ 0) : z < H := by
  classical
  obtain ⟨i, matrix_linear_eq_zero_lem_1390⟩ := polynomial_rings_exists_of_mvpoly_poly_lem_116 hG
  unfold mvpolyPolyDef_798 at hc
  obtain ⟨x, hx⟩ := Finset.card_ne_zero.mp hc
  obtain ⟨-, p, hp, h_norm_lt_hyp_2, hdvd⟩ := Finset.mem_filter.mp hx
  have hc0 : (G i).coeff 0 ≠ 0 := fun h => matrix_linear_eq_zero_lem_1390 (polynomial_rings_eq_zero_of_mvpoly_poly_lem_242 _ h)
  have hpc : (p : ℤ) ∣ (G i).coeff 0 := by simpa [mvpoly_poly_coeff_eq_lem_102] using hdvd i
  have hle : p ≤ ((G i).coeff 0).natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr hc0) (Int.natCast_dvd.mp hpc)
  have hH : ((G i).coeff 0).natAbs ≤ H := by
    have := (hsize i).2 0
    rw [Int.abs_eq_natAbs] at this
    omega
  omega

theorem polynomial_rings_eq_lem_352 : IsArtinGaloisEqPred766 := by
  intro s G e H hG hsize a z hz X _ lo hi _
  have hB : #(Icc lo hi) = 1 := mvpoly_poly_card_ne_zero_lem_2 lo hi
  have hzpos : (0 : ℝ) < z := by exact_mod_cast hz
  have hconst : absDef_416 0 s e H a = H := rfl
  rw [hB, hconst]
  have hle : mvpolyPolyDef_798 G z lo hi ≤ 1 := by
    classical
    calc mvpolyPolyDef_798 G z lo hi ≤ #(Icc lo hi) := by
          unfold mvpolyPolyDef_798
          convert Finset.card_filter_le _ _
      _ = 1 := hB
  rcases Nat.eq_zero_or_pos (mvpolyPolyDef_798 G z lo hi) with h0 | hpos
  · rw [h0]
    simp only [Nat.cast_zero, Nat.cast_one, mul_one]
    positivity
  · have h_mem_hyp_3410 : z < H := polynomial_rings_lt_of_mvpoly_poly_lem_8 hG hsize hpos.ne'
    have h1 : (mvpolyPolyDef_798 G z lo hi : ℝ) ≤ 1 := by exact_mod_cast hle
    have h2 : (1 : ℝ) ≤ (H : ℝ) / z := by
      rw [le_div_iff₀ hzpos, one_mul]
      exact_mod_cast h_mem_hyp_3410.le
    simpa using h1.trans h2

end Corollaries.ArtinGaloisNs2296
