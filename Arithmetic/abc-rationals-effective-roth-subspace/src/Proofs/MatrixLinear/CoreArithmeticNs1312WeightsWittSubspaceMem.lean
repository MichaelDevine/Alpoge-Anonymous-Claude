import Proofs.MatrixLinear.CoreArithmeticNs1312MatrixLinear1212
import Proofs.MatrixLinear.WittSubspaceNs1048SuppSumMem
import Proofs.WittSubspace.WittSubspaceNs882WittSubspace22
import Proofs.CombinatoricsGraph.ExplicitBoundsMono

section

noncomputable section

namespace ExplicitBounds.CoreArithmeticNs1312

open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial ExplicitBounds.WittSubspaceNs1048
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6)

section Weights

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {d r m : ℕ} (ω : Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs r × Fin d → ℝ)

private theorem witt_subspace_mem_lem_518 (x : Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs r × Fin d) :
    IsPolynomialRingsExistsPred102 p (primeDef_132 d r m) K (X x) ∈ IsSubmoduleAbsLePred p (primeDef_132 d r m) K ω (ω x) := by
  rw [IsPolynomialRingsExistsPred102, aeval_X, WittSubspaceNs882.witt_coeff_eq_lem_34 (dep := primeDef_132 d r m) (l := x)
    (Nat.succ_pos m), X_pow_eq_monomial, IsSubmoduleAbsLePred, monomial_mem_restrictSupport]
  left
  have hp : (p : ℝ) ≠ 0 := mod_cast (Fact.out : p.Prime).ne_zero
  change deg_ne_lem p ω (Finsupp.single _ _) ≤ ω x
  rw [deg_ne_lem, Finsupp.weight_single, nsmul_eq_mul]
  simp only [val_iff_lem_160, WittSubspaceNs882.wittSubspaceDef_22, primeDef_132, Nat.add_sub_cancel, zero_add, pow_one,
    Nat.cast_pow]
  field_simp
  exact le_of_eq (by ring)

private theorem matrix_linear_mem_of_mvpoly_poly_lem_180 {M : ℝ} {h : MvPolynomial (Fin 2) K} {δ : ℕ}
    (hh : h.IsHomogeneous δ) (i : Fin d) (ha : ω (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.a, i) ≤ M) (hc : ω
        (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.c, i) ≤ M) :
    IsPolynomialRingsExistsPred102 p (primeDef_132 d r m) K (mvpolyPolyMvpolyDef_128 K d r h i) ∈
      IsSubmoduleAbsLePred p (primeDef_132 d r m) K ω (δ * M) := by
  have hX (x) (hx : ω x ≤ M) := witt_subspace_mem_lem_182 (witt_subspace_mem_lem_518 (p := p) (K := K) (m := m) ω x) hx
  rw [mvpolyPolyMvpolyDef_128, ← AlgHom.comp_apply]
  refine matrix_linear_mem_of_mvpoly_poly_lem_60 _ (fun k => ?_) hh
  fin_cases k
  · simpa using hX _ ha
  · simpa using Submodule.sub_mem _ (hX _ hc) (hX _ ha)

private theorem sum_mem_lem_78 (κ δ : ℕ) (i : Fin d) :
    IsPolynomialRingsExistsPred102 p (primeDef_132 d r m) K (matrixLinearDef_94 K d r κ δ i) ∈
      IsSubmoduleAbsLePred p (primeDef_132 d r m) K ω (δ * ω (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.c, i) + mvpolyPolyDef_1026 d κ i *
        (ω (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.m, i) + ∑ i' ∈ Finset.univ.erase i, ω (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.c, i'))) :=
            by
  have hX (x) := witt_subspace_mem_lem_518 (p := p) (K := K) (m := m) ω x
  simp only [matrixLinearDef_94, map_mul, map_pow, map_prod]
  convert witt_subspace_mem_lem_190 (witt_subspace_mem_lem_190 (abs_mem_lem_232 (hX _) δ) (abs_mem_lem_232 (hX _) _))
    (abs_mem_lem_232 (sum_prod_mem_lem_224 _ _ _
        fun i' _ => hX (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.c, i')) (mvpolyPolyDef_1026 d κ i)) using 2
  ring

private theorem sum_mem_of_mvpoly_poly_lem_48 {M E : ℝ} {h : MvPolynomial (Fin 2) K} {δ : ℕ}
    (hh : h.IsHomogeneous δ) (κ j : ℕ) (h_lt_hyp_170 : j ≤ d) (ha : ∀ i, ω (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.a, i) ≤ M)
    (hc : ∀ i, ω (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.c, i) ≤ M)
    (hE : ∀ i, ω (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.m, i) + ∑ i' ∈ Finset.univ.erase i, ω (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.c,
        i') ≤ E) :
    IsPolynomialRingsExistsPred102 p (primeDef_132 d r m) K (IsMvpolyPolyProdLePred K d r h κ δ j) ∈
      IsSubmoduleAbsLePred p (primeDef_132 d r m) K ω
        (d * δ * M + E * ∑ k ∈ Finset.range j, (Arithmetic2.WittSubspaceNs70.SchemesCurvesNs400 d κ (k + 1) : ℝ)) := by
  rw [IsMvpolyPolyProdLePred, map_mul, map_prod, map_prod]
  refine witt_subspace_mem_lem_182 (witt_subspace_mem_lem_190
    (sum_prod_mem_lem_224 _ _ (fun _ => δ * M) fun i _ => matrix_linear_mem_of_mvpoly_poly_lem_180 ω hh i (ha i) (hc i))
    (sum_prod_mem_lem_224 _ _ (fun i => δ * M + mvpolyPolyDef_1026 d κ i * E) fun i _ =>
      witt_subspace_mem_lem_182 (sum_mem_lem_78 ω κ δ i) (by gcongr; exacts [hc i, hE i]))) ?_
  have hsum : ∑ i ∈ Finset.univ.filter (fun i : Fin d => (i : ℕ) < j),
      (mvpolyPolyDef_1026 d κ i : ℝ) * E = E * ∑ k ∈ Finset.range j, (Arithmetic2.WittSubspaceNs70.SchemesCurvesNs400 d κ (k + 1) : ℝ) := by
    rw [← Finset.sum_mul, mul_comm, Finset.sum_filter]
    congr 1
    refine (Fin.sum_univ_eq_sum_range
      (fun k => if k < j then (Arithmetic2.WittSubspaceNs70.SchemesCurvesNs400 d κ (k + 1) : ℝ) else 0) d).trans ?_
    rw [← Finset.sum_filter]
    congr 1
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  have hcard := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun i : Fin d => j ≤ (i : ℕ))
  simp only [not_le, Finset.card_univ, Fintype.card_fin] at hcard
  rw [Finset.sum_add_distrib, hsum, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have h_card_le_hyp_198 : ((Finset.univ.filter fun i : Fin d => j ≤ (i : ℕ)).card : ℝ) +
      (Finset.univ.filter fun i : Fin d => (i : ℕ) < j).card = d := by exact_mod_cast hcard
  apply le_of_eq
  linear_combination (δ * M) * h_card_le_hyp_198

end Weights

private theorem sum_prod_mem_lem_158 {ι M : Type*} [Fintype ι] [DecidableEq ι] [CommMonoid M]
    (f : ι → M) (g : ι → ℕ) :
    ∏ i, (∏ j ∈ Finset.univ.erase i, f j) ^ g i = ∏ j, f j ^ ∑ i ∈ Finset.univ.erase j, g i := by
  simp_rw [← Finset.prod_pow, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_comm' fun i j => by simp [ne_comm]

theorem matrix_linear_mem_of_mvpoly_poly_lem_94 (s l m κ d r : ℕ) (hd : 1 ≤ d) (hr : 2 ≤ r) (p : ℕ) [Fact p.Prime]
    (h : MvPolynomial (Fin 2) (AlgClosureLoc6 p)) (δ : ℕ) (hh : h.IsHomogeneous δ) (hδ : δ ≤ κ)
    (τ : Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs r → ℝ) (hτ : ∀ x, 0 ≤ τ x) (j : ℕ) (hj1 : 1 ≤ j) (h_lt_hyp_170 : j ≤ d) :
    IsPolynomialRingsExistsPred102 p (primeDef_132 d r m) _ (IsMvpolyPolyProdLePred (AlgClosureLoc6 p) d r h κ δ j) ∈
            IsSubmoduleAbsLePred p (primeDef_132 d r m) _ 1 (Arithmetic2.WittSubspaceNs70.polynomial_rings_eq_lem_3802 d r s l m κ : ℝ) ∧
      IsPolynomialRingsExistsPred102 p (primeDef_132 d r m) _ (IsMvpolyPolyProdLePred (AlgClosureLoc6 p) d r h κ δ j) ∈
        IsSubmoduleAbsLePred p (primeDef_132 d r m) _ (fun x => τ x.1) (Arithmetic2.WittSubspaceNs70.artinGaloisDef_1432 d r s l m κ τ j) := by
  obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  have h_step_hyp_35432 (c : ℝ) (i : Fin d) : ∑ _i' ∈ Finset.univ.erase i, c = ((d : ℝ) - 1) * c := by
    simp [Finset.card_erase_of_mem, Nat.cast_sub hd]
  constructor
  · refine witt_subspace_mem_lem_182 (sum_mem_of_mvpoly_poly_lem_48 (M := 1) (E := d) 1 hh κ (j + 1) h_lt_hyp_170
      (fun _ => le_rfl) (fun _ => le_rfl) fun i => by simp [h_step_hyp_35432]) ?_
    have h1 := sum_le_lem_1018 hd κ (j + 1)
    have h2 := combinatorics_graph_le_lem_3000 hd κ (show j + 1 + 1 ≤ d + 1 by omega)
    have h3 := combinatorics_graph_le_lem_484 hd κ d
    have h4 : 2 * Arithmetic2.WittSubspaceNs70.SchemesCurvesNs400 d κ (d + 1) ≤ Arithmetic2.WittSubspaceNs70.polynomial_rings_eq_lem_3802 d r s l m κ := by
      have : 2 ≤ 100 * d * r ^ 4 := by nlinarith [Nat.one_le_pow 4 r (by omega)]
      calc 2 * Arithmetic2.WittSubspaceNs70.SchemesCurvesNs400 d κ (d + 1) ≤ 100 * d * r ^ 4 * Arithmetic2.WittSubspaceNs70.SchemesCurvesNs400 d κ (d + 1) :=
          Nat.mul_le_mul_right _ this
        _ ≤ Arithmetic2.WittSubspaceNs70.polynomial_rings_eq_lem_3802 d r s l m κ := Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
    have : d * δ + d * ∑ k ∈ Finset.range (j + 1), Arithmetic2.WittSubspaceNs70.SchemesCurvesNs400 d κ (k + 1) ≤ Arithmetic2.WittSubspaceNs70.polynomial_rings_eq_lem_3802 d r s l
        m κ := by
      nlinarith [Nat.mul_le_mul_left d hδ]
    rw [mul_one]
    exact_mod_cast this
  · have hM : 0 ≤ max (τ Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.a) (max (τ Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.b) (τ Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.c)) := (hτ
      _).trans (le_max_left _ _)
    refine witt_subspace_mem_lem_182 (sum_mem_of_mvpoly_poly_lem_48 (M := max (τ Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.a) (max (τ
        Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.b) (τ Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.c)))
      (E := (d - 1) * τ Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.c + τ Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.m) (fun x => τ x.1) hh
      κ (j + 1) h_lt_hyp_170 (fun _ => le_max_left _ _)
      (fun _ => (le_max_right _ _).trans (le_max_right _ _))
      fun i => by simp [h_step_hyp_35432]; linarith) ?_
    rw [Arithmetic2.WittSubspaceNs70.artinGaloisDef_1432]
    gcongr

theorem prod_eq_of_mvpoly_poly_lem_52 (K : Type) [Field K] (d r κ δ : ℕ) (h : MvPolynomial (Fin 2) K) :
    IsMvpolyPolyProdLePred K d r h κ δ d =
      ∏ i, X (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.c, i) ^ sumDef_178 d κ δ i * X (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.m, i) ^
          mvpolyPolyDef_662 d κ i := by
  have h0 : Finset.univ.filter (fun i : Fin d => d ≤ (i : ℕ)) = ∅ :=
    Finset.filter_false_of_mem fun i _ => not_le.2 i.isLt
  have h1 : Finset.univ.filter (fun i : Fin d => (i : ℕ) < d) = Finset.univ :=
    Finset.filter_true_of_mem fun i _ => i.isLt
  simp only [IsMvpolyPolyProdLePred, h0, h1, Finset.prod_empty, one_mul, matrixLinearDef_94, sumDef_178,
    mvpolyPolyDef_662, Finset.prod_mul_distrib, pow_add, sum_prod_mem_lem_158]
  ring

end ExplicitBounds.CoreArithmeticNs1312
