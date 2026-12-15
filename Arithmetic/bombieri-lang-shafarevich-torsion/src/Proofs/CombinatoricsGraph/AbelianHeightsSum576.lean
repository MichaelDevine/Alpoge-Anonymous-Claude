module
public import Proofs.WittSubspace.AbelianHeightsConvexMeasureNs624

noncomputable section

namespace Arithmetic2.AbelianHeights

open Finset

variable {g : ℕ}

private def sumDef_576 (T : matrixDef_580 g → ℤ) (x : Fin g → ℝ) : ℝ :=
  ∑ p : matrixDef_580 g, (T p : ℝ) * x p.1.1 * x p.1.2

private def artinGaloisDef_1484 (j : Fin g) : matrixDef_580 g := ⟨(j, j), le_rfl⟩

private lemma combinatorics_graph_le_lem_34 {T : matrixDef_580 g → ℤ} (hT : ConvexMeasureNs624 T) (j : Fin g) :
    0 ≤ T (artinGaloisDef_1484 j) := by
  have h : 0 ≤ sumDef_576 T (Pi.single j 1) := hT _
  unfold sumDef_576 at h
  rw [Finset.sum_eq_single (artinGaloisDef_1484 j)] at h
  · simpa [artinGaloisDef_1484] using h
  · intro p _ hp
    by_cases h1 : p.1.1 = j
    · by_cases h2 : p.1.2 = j
      · exact absurd (Subtype.ext (Prod.ext h1 h2)) hp
      · simp [Pi.single_apply, h2]
    · simp [Pi.single_apply, h1]
  · simp

private lemma combinatorics_graph_eq_lem_3032 (T : matrixDef_580 g → ℤ) (p : matrixDef_580 g) (hp : p.1.1 < p.1.2)
    (s : ℝ) : sumDef_576 T (Pi.single p.1.1 1 + Pi.single p.1.2 s) =
      T (artinGaloisDef_1484 p.1.1) + T (artinGaloisDef_1484 p.1.2) * s ^ 2 + T p * s := by
  classical
  have coeff_ne_zero_of_val_lem : p.1.1 ≠ p.1.2 := hp.ne
  have h12 : artinGaloisDef_1484 p.1.1 ≠ artinGaloisDef_1484 p.1.2 := by
    intro h; exact coeff_ne_zero_of_val_lem (congrArg (fun q : matrixDef_580 g => q.1.1) h)
  have h_ne_hyp_374 : artinGaloisDef_1484 p.1.1 ≠ p := by
    intro h; exact coeff_ne_zero_of_val_lem (congrArg (fun q : matrixDef_580 g => q.1.2) h)
  have h2p : artinGaloisDef_1484 p.1.2 ≠ p := by
    intro h; exact coeff_ne_zero_of_val_lem (congrArg (fun q : matrixDef_580 g => q.1.1) h).symm
  unfold sumDef_576
  rw [← Finset.sum_subset (Finset.subset_univ {artinGaloisDef_1484 p.1.1, artinGaloisDef_1484 p.1.2, p})]
  · rw [Finset.sum_insert (by simp [h12, h_ne_hyp_374]), Finset.sum_insert (by simp [h2p]),
      Finset.sum_singleton]
    simp [artinGaloisDef_1484, coeff_ne_zero_of_val_lem, coeff_ne_zero_of_val_lem.symm]
    ring
  · intro q _ hq
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq
    obtain ⟨polynomial_rings_eq_lem_774, norm_le_lem_540, hq3⟩ := hq
    have key : (Pi.single p.1.1 1 + Pi.single p.1.2 s : Fin g → ℝ) q.1.1 = 0 ∨
        (Pi.single p.1.1 1 + Pi.single p.1.2 s : Fin g → ℝ) q.1.2 = 0 := by
      by_cases a1 : q.1.1 = p.1.1
      · by_cases mvpoly_poly_eq_lem_1986 : q.1.2 = p.1.1
        · exact absurd (Subtype.ext (Prod.ext a1 mvpoly_poly_eq_lem_1986 : q.1 = (artinGaloisDef_1484 p.1.1).1)) polynomial_rings_eq_lem_774
        · by_cases polynomial_rings_eq_lem_4406 : q.1.2 = p.1.2
          · exact absurd (Subtype.ext (Prod.ext a1 polynomial_rings_eq_lem_4406 : q.1 = p.1)) hq3
          · right; simp [mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406]
      · by_cases a2 : q.1.1 = p.1.2
        · by_cases polynomial_rings_eq_lem_4406 : q.1.2 = p.1.2
          · exact absurd (Subtype.ext (Prod.ext a2 polynomial_rings_eq_lem_4406 : q.1 = (artinGaloisDef_1484 p.1.2).1)) norm_le_lem_540
          · by_cases mvpoly_poly_eq_lem_1986 : q.1.2 = p.1.1
            · exfalso
              have := q.2
              rw [a2, mvpoly_poly_eq_lem_1986] at this
              exact absurd this (not_le.mpr hp)
            · right; simp [mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406]
        · left; simp [a1, a2]
    rcases key with h | h <;> simp [h]

private lemma abs_le_lem_234 {T : matrixDef_580 g → ℤ}
    (hT : ConvexMeasureNs624 T) (p : matrixDef_580 g) (hp : p.1.1 < p.1.2) :
    |T p| ≤ T (artinGaloisDef_1484 p.1.1) + T (artinGaloisDef_1484 p.1.2) := by
  have h1 : 0 ≤ sumDef_576 T (Pi.single p.1.1 1 + Pi.single p.1.2 1) := hT _
  have h2 : 0 ≤ sumDef_576 T (Pi.single p.1.1 1 + Pi.single p.1.2 (-1)) := hT _
  rw [combinatorics_graph_eq_lem_3032 T p hp] at h1 h2
  have h_eq_hyp_8490 : (0 : ℝ) ≤ T (artinGaloisDef_1484 p.1.1) + T (artinGaloisDef_1484 p.1.2) + T p := by nlinarith
  have h2' : (0 : ℝ) ≤ T (artinGaloisDef_1484 p.1.1) + T (artinGaloisDef_1484 p.1.2) - T p := by nlinarith
  have core_arithmetic_le_lem_4728 : 0 ≤ T (artinGaloisDef_1484 p.1.1) + T (artinGaloisDef_1484 p.1.2) + T p := by exact_mod_cast h_eq_hyp_8490
  have core_arithmetic_le_lem_2850 : 0 ≤ T (artinGaloisDef_1484 p.1.1) + T (artinGaloisDef_1484 p.1.2) - T p := by exact_mod_cast h2'
  rw [abs_le]
  constructor <;> linarith

private lemma abs_le_lem_1852 {T : matrixDef_580 g → ℤ} (hT : ConvexMeasureNs624 T) (p : matrixDef_580 g) :
    |T p| ≤ sumDef_70 T := by
  classical
  have hnn := combinatorics_graph_le_lem_34 hT
  have matrix_linear_mem_lem_1702 : sumDef_70 T = ∑ j, T (artinGaloisDef_1484 j) := rfl
  rw [matrix_linear_mem_lem_1702]
  rcases lt_or_eq_of_le p.2 with hp | hp
  · have coeff_ne_zero_of_val_lem : p.1.1 ≠ p.1.2 := hp.ne
    calc |T p| ≤ T (artinGaloisDef_1484 p.1.1) + T (artinGaloisDef_1484 p.1.2) := abs_le_lem_234 hT p hp
      _ = ∑ j ∈ {p.1.1, p.1.2}, T (artinGaloisDef_1484 j) := by rw [Finset.sum_pair coeff_ne_zero_of_val_lem]
      _ ≤ ∑ j, T (artinGaloisDef_1484 j) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => hnn j)
  · have hpd : p = artinGaloisDef_1484 p.1.1 := Subtype.ext (Prod.ext rfl hp.symm)
    rw [hpd, abs_of_nonneg (hnn _)]
    exact Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ _)

private lemma witt_subspace_mem_of_sum_lem {T : matrixDef_580 g → ℤ} (hT : ConvexMeasureNs624 T) {X : ℤ}
    (hX : sumDef_70 T ≤ X) :
    T ∈ Fintype.piFinset fun _ : matrixDef_580 g => Finset.Icc (-X) X := by
  rw [Fintype.mem_piFinset]
  intro p
  rw [Finset.mem_Icc]
  exact abs_le.mp ((abs_le_lem_1852 hT p).trans hX)

private lemma card_eq_lem_556 (g : ℕ) : Fintype.card (matrixDef_580 g) = g * (g + 1) / 2 := by
  have hsum : ∀ n : ℕ, 2 * ∑ i ∈ Finset.range n, (n - i) = n * (n + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have h1 : ∑ i ∈ Finset.range n, (n + 1 - i) = ∑ i ∈ Finset.range n, ((n - i) + 1) :=
        Finset.sum_congr rfl fun i hi => by have := Finset.mem_range.mp hi; omega
      rw [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one,
        show n + 1 - n = 1 by omega]
      nlinarith [ih]
  rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type]
  simp_rw [← Finset.card_filter]
  simp only [Finset.filter_le_eq_Ici, Fin.card_Ici]
  rw [Fin.sum_univ_eq_sum_range (fun i => g - i)]
  have := hsum g
  omega

public theorem card_le_lem_64 : IsCardExistsPred24 := by
  intro g
  refine ⟨2, fun X hX => ⟨Fintype.piFinset fun _ : matrixDef_580 g => Finset.Icc (-⌊X⌋) ⌊X⌋,
    fun T hT h_le_hyp_286 => witt_subspace_mem_of_sum_lem hT (Int.le_floor.mpr h_le_hyp_286), ?_⟩⟩
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, card_eq_lem_556, Int.card_Icc]
  have h0 : (0 : ℤ) ≤ ⌊X⌋ := Int.floor_nonneg.mpr hX
  have h1 : ((⌊X⌋ + 1 - -⌊X⌋).toNat : ℝ) ≤ 2 * X + 1 := by
    rw [show ⌊X⌋ + 1 - -⌊X⌋ = 2 * ⌊X⌋ + 1 by ring]
    have : ((2 * ⌊X⌋ + 1).toNat : ℤ) = 2 * ⌊X⌋ + 1 := Int.toNat_of_nonneg (by omega)
    have h2 : ((2 * ⌊X⌋ + 1).toNat : ℝ) = ((2 * ⌊X⌋ + 1 : ℤ) : ℝ) := by exact_mod_cast this
    rw [h2]
    push_cast
    linarith [Int.floor_le X]
  push_cast
  exact pow_le_pow_left₀ (by positivity) h1 _

end Arithmetic2.AbelianHeights
