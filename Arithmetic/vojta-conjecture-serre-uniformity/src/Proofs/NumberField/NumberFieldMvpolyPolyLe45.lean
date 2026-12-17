import Proofs.NumberField.NumberFieldPlacePolyLe23
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly61

namespace aux_sym_5167.aux_sym_10058
open NumberField Polynomial aux_sym_4249 aux_sym_5167.D aux_sym_349

private theorem aux_le_lem_3525 {K : Type} [Field K] [NumberField K] (x : K) : 0 ≤ aux_sym_4157.ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem aux_le_lem_6563 (K : Type) [Field K] [NumberField K] : 1 ≤ aux_sym_7889 K := by
  have hd : (1 : ℝ) ≤ Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  have hD : (1 : ℝ) ≤ |(discr K : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  have h1 : 0 ≤ Real.log (Module.finrank ℚ K) := Real.log_nonneg hd
  have h2 : 0 ≤ numberFieldFinrankLogDef_102 K := div_nonneg (Real.log_nonneg hD) (by linarith)
  unfold aux_sym_7889
  nlinarith

private theorem aux_le_lem_8643 {K : Type} [CommRing K] (G : MvPolynomial (Fin 2) K) {δ : ℕ}
    (hδ : G.totalDegree ≤ δ) : G.support.card ≤ (δ + 1) ^ 2 := by
  have hle : ∀ aux_sym_1403 ∈ G.support, ∀ k, aux_sym_1403 k ≤ δ := fun aux_sym_1403 hmo k =>
    ((Finsupp.le_degree k aux_sym_1403).trans (MvPolynomial.le_totalDegree hmo)).trans hδ
  calc G.support.card ≤ (Finset.range (δ + 1) ×ˢ Finset.range (δ + 1)).card := by
        refine Finset.card_le_card_of_injOn (fun aux_sym_1403 => (aux_sym_1403 0, aux_sym_1403 1)) (fun aux_sym_1403 hmo => ?_) (fun a _ b _ hab => ?_)
        · simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio]
          exact ⟨Nat.lt_succ_of_le (hle aux_sym_1403 hmo 0), Nat.lt_succ_of_le (hle aux_sym_1403 hmo 1)⟩
        · simp only [Prod.mk.injEq] at hab
          ext k
          fin_cases k
          · exact hab.1
          · exact hab.2
    _ = (δ + 1) ^ 2 := by simp [sq]

private def aux_sym_1710 {K : Type} [Field K] [NumberField K] {δ : ℕ} {Λ Λ' : ℝ} (h : Λ ≤ Λ')
    (M : AuxNs5932.AuxNs400 K δ Λ) : AuxNs5932.AuxNs400 K δ Λ' :=
  { M with
    sized := by
      have w : ∀ P n, AuxNs5932.AuxNs302 (K := K) P n Λ → AuxNs5932.AuxNs302 P n Λ' := fun P n hP =>
        ⟨hP.1, fun i => ⟨(hP.2 i).1, fun j => ((hP.2 i).2 j).trans h⟩⟩
      exact ⟨w _ _ M.sized.1, w _ _ M.sized.2.1, w _ _ M.sized.2.2.1, w _ _ M.sized.2.2.2⟩ }

theorem aux_lem_7116 : numberFieldMvpolyRingHomDef_17 := by
  intro δ K _ _ i G H hδ hG hH
  obtain ⟨m, y, hm0, -, hy⟩ := aux_lem_27738 K _ G.support fun aux_sym_1403 => G.coeff aux_sym_1403
  set L := ∑ aux_sym_1403 ∈ G.support, aux_sym_4157.ht (G.coeff aux_sym_1403) + 2 * aux_sym_7889 K with h_step_47527
  have h_step_8519 : 0 ≤ H := (aux_le_lem_3525 _).trans (hH 0)
  have hfE := aux_le_lem_6563 K
  have hS : ∑ aux_sym_1403 ∈ G.support, aux_sym_4157.ht (G.coeff aux_sym_1403) ≤ (δ + 1) ^ 2 * H := by
    calc ∑ aux_sym_1403 ∈ G.support, aux_sym_4157.ht (G.coeff aux_sym_1403) ≤ ∑ h_step_55797 ∈ G.support, H := Finset.sum_le_sum fun aux_sym_1403 _ => hH aux_sym_1403
      _ = G.support.card * H := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (δ + 1) ^ 2 * H := by
        gcongr
        exact_mod_cast aux_le_lem_8643 G hδ
  have hS0 : 0 ≤ ∑ aux_sym_1403 ∈ G.support, aux_sym_4157.ht (G.coeff aux_sym_1403) := Finset.sum_nonneg fun aux_sym_1403 _ => aux_le_lem_3525 _
  have hL : 0 ≤ L := by rw [h_step_47527]; linarith
  let G₀ : MvPolynomial (Fin 2) (𝓞 K) := ∑ aux_sym_1403 ∈ G.support, MvPolynomial.monomial aux_sym_1403 (y aux_sym_1403)
  have hcoeff : ∀ aux_sym_1403, G₀.coeff aux_sym_1403 = if aux_sym_1403 ∈ G.support then y aux_sym_1403 else 0 := fun aux_sym_1403 => by
    simp only [G₀, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    rw [Finset.sum_ite_eq']
  have aux_sym_5060 : G₀.map (algebraMap (𝓞 K) K) = (m : K) • G := by
    ext aux_sym_1403
    rw [MvPolynomial.coeff_map, hcoeff, MvPolynomial.coeff_smul, smul_eq_mul]
    split_ifs with hmo
    · exact (hy aux_sym_1403 hmo).1
    · rw [MvPolynomial.notMem_support_iff.mp hmo, map_zero, mul_zero]
  have h_step_1715 : ∀ aux_sym_1403, Real.log (max 1 (house ((G₀.coeff aux_sym_1403 : 𝓞 K) : K))) ≤ L := fun aux_sym_1403 => by
    rw [hcoeff]
    split_ifs with hmo
    · exact (hy aux_sym_1403 hmo).2
    · simpa [NumberField.house] using hL
  have hm : (m : K) ≠ 0 := by exact_mod_cast hm0
  obtain ⟨M, Ω, _, _, C, y', g, hgen, h_step_12109, hg, h_step_38034, h_step_31441⟩ :=
    AuxNs5932.mvpoly_ring_hom_eq_zero_of_number_field_lem δ K i G H hδ hG hH G₀ m hm aux_sym_5060 L hL h_step_1715
  have hsize : 5 * ((δ + 2 : ℕ) : ℝ) ^ 9 * (L + 1) ≤ ((δ + 2 : ℕ) : ℝ) ^ 16 * (H + aux_sym_7889 K) := by
    have aux_sym_6035 : (0 : ℝ) ≤ δ := Nat.cast_nonneg δ
    have hq : (1 : ℝ) ≤ ((δ : ℝ) + 1) ^ 2 := by nlinarith
    have hX : 0 ≤ H + aux_sym_7889 K := by linarith
    have aux_sym_9303 : L + 1 ≤ 3 * ((δ : ℝ) + 1) ^ 2 * (H + aux_sym_7889 K) := by
      have h1 : ((δ : ℝ) + 1) ^ 2 * H ≤ 3 * ((δ : ℝ) + 1) ^ 2 * H := by nlinarith
      have h2 : 3 * aux_sym_7889 K ≤ 3 * ((δ : ℝ) + 1) ^ 2 * aux_sym_7889 K := by nlinarith
      rw [h_step_47527]
      linarith
    have h2 : (2 : ℝ) ≤ (δ : ℝ) + 2 := by linarith
    have h_step_17156 : (16 : ℝ) ≤ ((δ : ℝ) + 2) ^ 4 := by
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
    calc 5 * ((δ : ℝ) + 2) ^ 9 * (L + 1) ≤ 5 * ((δ : ℝ) + 2) ^ 9 * (3 * ((δ : ℝ) + 1) ^ 2 * (H + aux_sym_7889 K)) := by
          gcongr
      _ = ((δ : ℝ) + 2) ^ 9 * (15 * ((δ : ℝ) + 1) ^ 2) * (H + aux_sym_7889 K) := by ring
      _ ≤ ((δ : ℝ) + 2) ^ 9 * ((δ : ℝ) + 2) ^ 7 * (H + aux_sym_7889 K) := by gcongr
      _ = ((δ : ℝ) + 2) ^ 16 * (H + aux_sym_7889 K) := by ring
  push_cast at hsize
  have h_step_41060 : (aux_sym_1710 hsize M).AuxNs4317 i C y' := hgen
  exact ⟨aux_sym_1710 hsize M, Ω, ‹_›, ‹_›, C, y', g, h_step_41060, h_step_12109, hg, h_step_38034, h_step_31441⟩

end aux_sym_5167.aux_sym_10058
