import Proofs.WittSubspace.AllDegreesFormHelpersPolynomialRingsLe
import Proofs.PolynomialRings.PlaneModelPolynomialRings1226

namespace Arithmetic2.AllDegreesForm
open NumberField Polynomial PlacedTensorLiouville Arithmetic2.D WittSubspaceNs70

private theorem log_height_le_lem_50 {K : Type} [Field K] [NumberField K] (x : K) : 0 ≤ AbcStatement.ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem finrank_le_lem_206 (K : Type) [Field K] [NumberField K] : 1 ≤ finrankLogDef_14 K := by
  have hd : (1 : ℝ) ≤ Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  have hD : (1 : ℝ) ≤ |(discr K : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  have h1 : 0 ≤ Real.log (Module.finrank ℚ K) := Real.log_nonneg hd
  have h2 : 0 ≤ discrFinrankLogDef_4 K := div_nonneg (Real.log_nonneg hD) (by linarith)
  unfold finrankLogDef_14
  nlinarith

private theorem card_supp_le_of_mvpoly_poly_lem_30 {K : Type} [CommRing K] (G : MvPolynomial (Fin 2) K) {δ : ℕ}
    (hδ : G.totalDegree ≤ δ) : G.support.card ≤ (δ + 1) ^ 2 := by
  have hle : ∀ mvpolyPolyDef_182 ∈ G.support, ∀ k, mvpolyPolyDef_182 k ≤ δ := fun mvpolyPolyDef_182 hmo k =>
    ((Finsupp.le_degree k mvpolyPolyDef_182).trans (MvPolynomial.le_totalDegree hmo)).trans hδ
  calc G.support.card ≤ (Finset.range (δ + 1) ×ˢ Finset.range (δ + 1)).card := by
        refine Finset.card_le_card_of_injOn (fun mvpolyPolyDef_182 => (mvpolyPolyDef_182 0, mvpolyPolyDef_182 1)) (fun mvpolyPolyDef_182 hmo => ?_) (fun a _ b _ hab => ?_)
        · simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio]
          exact ⟨Nat.lt_succ_of_le (hle mvpolyPolyDef_182 hmo 0), Nat.lt_succ_of_le (hle mvpolyPolyDef_182 hmo 1)⟩
        · simp only [Prod.mk.injEq] at hab
          ext k
          fin_cases k
          · exact hab.1
          · exact hab.2
    _ = (δ + 1) ^ 2 := by simp [sq]

private def convex_measure_le_lem_586 {K : Type} [Field K] [NumberField K] {δ : ℕ} {Λ Λ' : ℝ} (h : Λ ≤ Λ')
    (M : PlaneModel.ArtinGaloisNs80 K δ Λ) : PlaneModel.ArtinGaloisNs80 K δ Λ' :=
  { M with
    sized := by
      have w : ∀ P n, PlaneModel.Sized2 (K := K) P n Λ → PlaneModel.Sized2 P n Λ' := fun P n hP =>
        ⟨hP.1, fun i => ⟨(hP.2 i).1, fun j => ((hP.2 i).2 j).trans h⟩⟩
      exact ⟨w _ _ M.sized.1, w _ _ M.sized.2.1, w _ _ M.sized.2.2.1, w _ _ M.sized.2.2.2⟩ }

theorem abelian_heights_eq_lem_688 : IsMvpolyPolyCoeffExistsPred30 := by
  intro δ K _ _ i G H hδ hG hH
  obtain ⟨m, y, hm0, -, hy⟩ := witt_subspace_eq_lem_2962 K _ G.support fun mvpolyPolyDef_182 => G.coeff mvpolyPolyDef_182
  set L := ∑ mvpolyPolyDef_182 ∈ G.support, AbcStatement.ht (G.coeff mvpolyPolyDef_182) + 2 * finrankLogDef_14 K with h_log_abs_hyp_20
  have h_ne_zero_hyp_280 : 0 ≤ H := (log_height_le_lem_50 _).trans (hH 0)
  have hfE := finrank_le_lem_206 K
  have hS : ∑ mvpolyPolyDef_182 ∈ G.support, AbcStatement.ht (G.coeff mvpolyPolyDef_182) ≤ (δ + 1) ^ 2 * H := by
    calc ∑ mvpolyPolyDef_182 ∈ G.support, AbcStatement.ht (G.coeff mvpolyPolyDef_182) ≤ ∑ h_step_hyp_63020 ∈ G.support, H := Finset.sum_le_sum fun mvpolyPolyDef_182 _ => hH mvpolyPolyDef_182
      _ = G.support.card * H := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (δ + 1) ^ 2 * H := by
        gcongr
        exact_mod_cast card_supp_le_of_mvpoly_poly_lem_30 G hδ
  have hS0 : 0 ≤ ∑ mvpolyPolyDef_182 ∈ G.support, AbcStatement.ht (G.coeff mvpolyPolyDef_182) := Finset.sum_nonneg fun mvpolyPolyDef_182 _ => log_height_le_lem_50 _
  have hL : 0 ≤ L := by rw [h_log_abs_hyp_20]; linarith
  let G₀ : MvPolynomial (Fin 2) (𝓞 K) := ∑ mvpolyPolyDef_182 ∈ G.support, MvPolynomial.monomial mvpolyPolyDef_182 (y mvpolyPolyDef_182)
  have hcoeff : ∀ mvpolyPolyDef_182, G₀.coeff mvpolyPolyDef_182 = if mvpolyPolyDef_182 ∈ G.support then y mvpolyPolyDef_182 else 0 := fun mvpolyPolyDef_182 => by
    simp only [G₀, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    rw [Finset.sum_ite_eq']
  have mvpoly_poly_coeff_eq_lem_106 : G₀.map (algebraMap (𝓞 K) K) = (m : K) • G := by
    ext mvpolyPolyDef_182
    rw [MvPolynomial.coeff_map, hcoeff, MvPolynomial.coeff_smul, smul_eq_mul]
    split_ifs with hmo
    · exact (hy mvpolyPolyDef_182 hmo).1
    · rw [MvPolynomial.notMem_support_iff.mp hmo, map_zero, mul_zero]
  have h_log_hyp_14 : ∀ mvpolyPolyDef_182, Real.log (max 1 (house ((G₀.coeff mvpolyPolyDef_182 : 𝓞 K) : K))) ≤ L := fun mvpolyPolyDef_182 => by
    rw [hcoeff]
    split_ifs with hmo
    · exact (hy mvpolyPolyDef_182 hmo).2
    · simpa [NumberField.house] using hL
  have hm : (m : K) ≠ 0 := by exact_mod_cast hm0
  obtain ⟨M, Ω, _, _, C, y', g, hgen, h_norm_mem_hyp_2, hg, h_step_hyp_43076, h_mem_hyp_2430⟩ :=
    PlaneModel.polynomial_rings_exists_of_mvpoly_poly_lem_90 δ K i G H hδ hG hH G₀ m hm mvpoly_poly_coeff_eq_lem_106 L hL h_log_hyp_14
  have hsize : 5 * ((δ + 2 : ℕ) : ℝ) ^ 9 * (L + 1) ≤ ((δ + 2 : ℕ) : ℝ) ^ 16 * (H + finrankLogDef_14 K) := by
    have prop_fld_1244 : (0 : ℝ) ≤ δ := Nat.cast_nonneg δ
    have hq : (1 : ℝ) ≤ ((δ : ℝ) + 1) ^ 2 := by nlinarith
    have hX : 0 ≤ H + finrankLogDef_14 K := by linarith
    have val_fld_5668 : L + 1 ≤ 3 * ((δ : ℝ) + 1) ^ 2 * (H + finrankLogDef_14 K) := by
      have h1 : ((δ : ℝ) + 1) ^ 2 * H ≤ 3 * ((δ : ℝ) + 1) ^ 2 * H := by nlinarith
      have h2 : 3 * finrankLogDef_14 K ≤ 3 * ((δ : ℝ) + 1) ^ 2 * finrankLogDef_14 K := by nlinarith
      rw [h_log_abs_hyp_20]
      linarith
    have h2 : (2 : ℝ) ≤ (δ : ℝ) + 2 := by linarith
    have h_norm_lt_hyp_22 : (16 : ℝ) ≤ ((δ : ℝ) + 2) ^ 4 := by
      calc (16 : ℝ) = 2 ^ 4 := by norm_num
        _ ≤ ((δ : ℝ) + 2) ^ 4 := by gcongr
    have h1 : (1 : ℝ) ≤ (δ : ℝ) + 2 := by linarith
    have hc : 15 * ((δ : ℝ) + 1) ^ 2 ≤ ((δ : ℝ) + 2) ^ 7 := by
      have hs : ((δ : ℝ) + 1) ^ 2 ≤ ((δ : ℝ) + 2) ^ 2 := by gcongr; linarith
      have hp : ((δ : ℝ) + 2) ^ 6 ≤ ((δ : ℝ) + 2) ^ 7 := pow_le_pow_right₀ h1 (by norm_num)
      calc 15 * ((δ : ℝ) + 1) ^ 2 ≤ ((δ : ℝ) + 2) ^ 4 * ((δ : ℝ) + 2) ^ 2 := by
            gcongr
            linarith
        _ = ((δ : ℝ) + 2) ^ 6 := by ring
        _ ≤ ((δ : ℝ) + 2) ^ 7 := hp
    have hp : (0 : ℝ) ≤ ((δ : ℝ) + 2) ^ 9 := by positivity
    push_cast
    calc 5 * ((δ : ℝ) + 2) ^ 9 * (L + 1) ≤ 5 * ((δ : ℝ) + 2) ^ 9 * (3 * ((δ : ℝ) + 1) ^ 2 * (H + finrankLogDef_14 K)) := by
          gcongr
      _ = ((δ : ℝ) + 2) ^ 9 * (15 * ((δ : ℝ) + 1) ^ 2) * (H + finrankLogDef_14 K) := by ring
      _ ≤ ((δ : ℝ) + 2) ^ 9 * ((δ : ℝ) + 2) ^ 7 * (H + finrankLogDef_14 K) := by gcongr
      _ = ((δ : ℝ) + 2) ^ 16 * (H + finrankLogDef_14 K) := by ring
  push_cast at hsize
  have h_step_hyp_46490 : (convex_measure_le_lem_586 hsize M).ArtinGaloisNs1996 i C y' := hgen
  exact ⟨convex_measure_le_lem_586 hsize M, Ω, ‹_›, ‹_›, C, y', g, h_step_hyp_46490, h_norm_mem_hyp_2, hg, h_step_hyp_43076, h_mem_hyp_2430⟩

end Arithmetic2.AllDegreesForm
