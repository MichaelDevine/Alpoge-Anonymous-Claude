import Proofs.PolynomialRings.PolynomialRingsNs400SuppCoeffEq
import Proofs.PolynomialRings.PolynomialRingsNs400MvpolyPoly674
import Proofs.WittSubspace.PlaneModelLogHeightLog
import Proofs.ArtinGalois.PlaneModelArtinGaloisEqPart2
import Proofs.CombinatoricsGraph.PlaneModelNormLeCoeff

noncomputable section
namespace Arithmetic2.IntegralPoints.PolynomialRingsNs400
open NumberField Polynomial IntermediateField Module PlaneModel D

theorem tot_deg_exists_of_mvpoly_poly_lem_4 {R : Type} [CommRing R] [IsDomain R] [CharZero R] (G : MvPolynomial (Fin 2) R)
    (h_ne_zero_hyp_1506 : G ≠ 0) : ∃ κ ≤ G.totalDegree, (suppCoeffSumDef_4 G G.totalDegree).eval (κ : R) ≠ 0 := by
  classical
  set N := G.totalDegree with hN
  have coeff_ne_zero_of_val_lem : G.support.Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr fun h ↦ h_ne_zero_hyp_1506 (MvPolynomial.support_eq_empty.mp h)
  obtain ⟨d, hd, h_le_hyp_7720⟩ := Finset.exists_mem_eq_sup G.support coeff_ne_zero_of_val_lem (fun s ↦ s.sum fun _ e ↦ e)
  have h_le_hyp_13176 : d 0 + d 1 = N := by
    have h : N = d.sum fun _ e ↦ e := h_le_hyp_7720
    rw [h, Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
  have hcoeff : (suppCoeffSumDef_4 G N).coeff (d 0) = G.coeff d := by
    rw [suppCoeffSumDef_4, finset_sum_coeff, Finset.sum_eq_single d]
    · rw [if_pos h_le_hyp_13176, coeff_monomial, if_pos rfl]
    · intro b _ supp_coeff_le_of_mvpoly_poly_lem_80
      split_ifs with h
      · rw [coeff_monomial, if_neg]
        intro h0
        apply supp_coeff_le_of_mvpoly_poly_lem_80
        ext k
        fin_cases k
        · exact h0
        · show b 1 = d 1
          omega
      · rfl
    · intro h
      exact absurd hd h
  have hp0 : suppCoeffSumDef_4 G N ≠ 0 := fun h ↦ by
    have h' := hcoeff
    rw [h, coeff_zero] at h'
    exact (MvPolynomial.mem_support_iff.mp hd) h'.symm
  have IsPolyCoeffNatDegLePred6 : (suppCoeffSumDef_4 G N).natDegree ≤ N := natDegree_sum_le_of_forall_le _ _ fun b hb ↦ by
    have := witt_subspace_le_of_mvpoly_poly_lem_20 le_rfl hb
    split_ifs
    · exact (natDegree_monomial_le _).trans (by omega)
    · simp
  by_contra core_arithmetic_eq_lem_7230
  push_neg at core_arithmetic_eq_lem_7230
  have hsub : ((Finset.range (N + 1)).image (fun k : ℕ ↦ (k : R))).val ⊆ (suppCoeffSumDef_4 G N).roots := by
    intro r hr
    rw [Finset.mem_val, Finset.mem_image] at hr
    obtain ⟨k, hk, rfl⟩ := hr
    rw [mem_roots hp0]
    exact core_arithmetic_eq_lem_7230 k (by rw [Finset.mem_range] at hk; omega)
  have hcard := card_le_degree_of_subset_roots hsub
  rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range] at hcard
  omega

theorem polynomial_rings_le_lem_1888 (δ d : ℕ) (hδ : 1 ≤ δ) (hd : 1 ≤ d) (H : ℝ) (hH : 0 ≤ H) :
    (2 * (δ : ℝ) + 2) * (2 * d * ((δ : ℝ) + 1) ^ 2 * (H + 1) + δ * (δ + 2) + 1) ≤
      6 * d * ((δ : ℝ) + 2) ^ 3 * (H + 1) := by
  have hδr : (1 : ℝ) ≤ δ := by exact_mod_cast hδ
  have hdr : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hh : 1 ≤ H + 1 := by linarith
  have h_step_hyp_60666 : 1 ≤ (d : ℝ) * (H + 1) := by nlinarith
  have h1 : 2 * (δ : ℝ) + 2 ≤ 2 * ((δ : ℝ) + 2) := by linarith
  have h2 : 2 * d * ((δ : ℝ) + 1) ^ 2 * (H + 1) ≤ 2 * d * ((δ : ℝ) + 2) ^ 2 * (H + 1) := by
    have : ((δ : ℝ) + 1) ^ 2 ≤ ((δ : ℝ) + 2) ^ 2 := by gcongr; linarith
    have h0 : 0 ≤ 2 * (d : ℝ) * (H + 1) := by positivity
    nlinarith
  have h3 : (δ : ℝ) * (δ + 2) + 1 ≤ d * ((δ : ℝ) + 2) ^ 2 * (H + 1) := by
    have h4 : (δ : ℝ) * (δ + 2) + 1 ≤ ((δ : ℝ) + 2) ^ 2 := by nlinarith
    have h5 : ((δ : ℝ) + 2) ^ 2 ≤ ((δ : ℝ) + 2) ^ 2 * (d * (H + 1)) := le_mul_of_one_le_right (by positivity) h_step_hyp_60666
    nlinarith
  calc (2 * (δ : ℝ) + 2) * (2 * d * ((δ : ℝ) + 1) ^ 2 * (H + 1) + δ * (δ + 2) + 1)
      ≤ (2 * ((δ : ℝ) + 2)) * (3 * (d * ((δ : ℝ) + 2) ^ 2 * (H + 1))) :=
        mul_le_mul h1 (by linarith) (by positivity) (by positivity)
    _ = 6 * d * ((δ : ℝ) + 2) ^ 3 * (H + 1) := by ring

theorem log_le_lem_514 (δ d : ℕ) (hδ : 1 ≤ δ) (hd : 1 ≤ d) (H : ℝ) (hH : 0 ≤ H) :
    ((2 * δ ^ 3 : ℕ) : ℝ) * (((δ : ℝ) + 2) ^ 3 * (6 * d * ((δ : ℝ) + 2) ^ 3 * (H + 1) + 1) +
      Real.log (4 * ((2 * δ ^ 3 : ℕ) : ℝ) + 4)) ≤ ((δ : ℝ) * d + 2) ^ 20 * (H + 1) := by
  have hδr : (1 : ℝ) ≤ δ := by exact_mod_cast hδ
  have hdr : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hh : 1 ≤ H + 1 := by linarith
  set u : ℝ := (δ : ℝ) + 2 with hu
  set D : ℝ := (d : ℝ) with hD
  have hu3 : 3 ≤ u := by linarith
  have hu1 : 1 ≤ u := by linarith
  have h_step_hyp_60666 : 1 ≤ D * (H + 1) := by nlinarith
  have hn : ((2 * δ ^ 3 : ℕ) : ℝ) = 2 * (δ : ℝ) ^ 3 := by push_cast; ring
  have h_eq_hyp_2426 : 2 * (δ : ℝ) ^ 3 ≤ 2 * u ^ 3 := by gcongr; linarith
  have h_le_hyp_10444 : 1 ≤ u ^ 3 := one_le_pow₀ hu1
  have h_ne_zero_hyp_1914 : u ^ 3 ≤ u ^ 6 := pow_le_pow_right₀ hu1 (by norm_num)
  have hP : 1 ≤ D * u ^ 6 * (H + 1) := by
    have : 1 ≤ u ^ 6 := one_le_pow₀ hu1
    nlinarith
  have diff_on_diff_exists_lem_8 : Real.log (4 * (2 * (δ : ℝ) ^ 3) + 4) ≤ 9 * (D * u ^ 6 * (H + 1)) := by
    have h := Real.log_le_sub_one_of_pos (x := 4 * (2 * (δ : ℝ) ^ 3) + 4) (by positivity)
    have : u ^ 3 ≤ D * u ^ 6 * (H + 1) := by nlinarith
    nlinarith
  have h_le_hyp_7142 : u ^ 3 * (6 * D * u ^ 3 * (H + 1) + 1) ≤ 7 * (D * u ^ 6 * (H + 1)) := by
    have : u ^ 3 ≤ D * u ^ 6 * (H + 1) := by nlinarith
    nlinarith
  rw [hn]
  have hsum : u ^ 3 * (6 * D * u ^ 3 * (H + 1) + 1) + Real.log (4 * (2 * (δ : ℝ) ^ 3) + 4) ≤
      16 * (D * u ^ 6 * (H + 1)) := by linarith
  have hnn : 0 ≤ u ^ 3 * (6 * D * u ^ 3 * (H + 1) + 1) + Real.log (4 * (2 * (δ : ℝ) ^ 3) + 4) := by
    have h1 := Real.log_nonneg (show (1 : ℝ) ≤ 4 * (2 * (δ : ℝ) ^ 3) + 4 by
      nlinarith [pow_nonneg (Nat.cast_nonneg δ : (0 : ℝ) ≤ δ) 3])
    have h2 : 0 ≤ 6 * D * u ^ 3 * (H + 1) + 1 := by nlinarith
    nlinarith
  have core_arithmetic_eq_lem_15176 : u ≤ (δ : ℝ) * D + 2 := by rw [hu]; nlinarith
  have h_ideal_eq_hyp_44 : D ≤ (δ : ℝ) * D + 2 := by nlinarith
  have hv1 : 1 ≤ (δ : ℝ) * D + 2 := by linarith
  calc 2 * (δ : ℝ) ^ 3 * (u ^ 3 * (6 * D * u ^ 3 * (H + 1) + 1) + Real.log (4 * (2 * (δ : ℝ) ^ 3) + 4))
      ≤ 2 * u ^ 3 * (16 * (D * u ^ 6 * (H + 1))) := mul_le_mul h_eq_hyp_2426 hsum hnn (by nlinarith)
    _ = 32 * D * u ^ 9 * (H + 1) := by ring
    _ ≤ u ^ 4 * D * u ^ 9 * (H + 1) := by
        have : (32 : ℝ) ≤ u ^ 4 := by nlinarith [pow_le_pow_left₀ (by norm_num) hu3 4]
        gcongr
    _ = D * u ^ 13 * (H + 1) := by ring
    _ ≤ ((δ : ℝ) * D + 2) * ((δ : ℝ) * D + 2) ^ 13 * (H + 1) := by gcongr
    _ = ((δ : ℝ) * D + 2) ^ 14 * (H + 1) := by ring
    _ ≤ ((δ : ℝ) * D + 2) ^ 20 * (H + 1) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hv1 (by norm_num)) (by linarith)

theorem polynomial_rings_prop_lem_1284 {K : Type} [Field K] [NumberField K] {P : (𝓞 K)[X][X]} {n : ℕ} {Λ Λ' : ℝ}
    (h : PlaneModel.Sized2 P n Λ) (hΛ : Λ ≤ Λ') : PlaneModel.Sized2 P n Λ' :=
  ⟨h.1, fun k ↦ ⟨(h.2 k).1, fun j ↦ ((h.2 k).2 j).trans hΛ⟩⟩

set_option maxHeartbeats 800000 in
theorem matrix_linear_prop_of_matrix_lem (δ : ℕ) (K : Type) [Field K] [NumberField K] (i : K →+* AlgebraicNumbers) (G : MvPolynomial (Fin 2) K)
    (Ω : Type) [Field Ω] [Algebra AlgebraicNumbers Ω] (x y : Ω) (d : ℕ) (hd : 1 ≤ d) (H : ℝ) (hH : 0 ≤ H) (Λ : ℝ)
    (hΛ : ((δ : ℝ) * d + 2) ^ 20 * (H + 1) ≤ Λ) (c : 𝓞 K) (hc : c ≠ 0) (G₀ : MvPolynomial (Fin 2) (𝓞 K))
    (hG₀ : G₀.map (algebraMap (𝓞 K) K) = MvPolynomial.C (c : K) * G)
    (h_step_hyp_7268 : ∀ mvpolyPolyDef_182, Real.log (max 1 (house ((G₀.coeff mvpolyPolyDef_182 : 𝓞 K) : K))) ≤ 2 * d * ((δ : ℝ) + 1) ^ 2 * (H + 1))
    (hδ : G.totalDegree ≤ δ) (hgen : ArtinGaloisNs2880 (MvPolynomial.map i G) x y) :
    ∃ (M : ArtinGaloisNs80 K δ Λ) (C : CoreArithmeticNs2430 Ω) (κ : ℕ) (a₀ : 𝓞 K), κ ≤ δ ∧ a₀ ≠ 0 ∧
      Real.log (max 1 (house (a₀ : K))) ≤ Λ ∧ C.t = x - κ * y ∧
      M.ArtinGaloisNs1996 i C (algebraMap AlgebraicNumbers Ω (i a₀) * y) ∧ WittSubspaceNs134 M.g M.g.natDegree ∧
      ∀ P : Fin 2 → K, MvPolynomial.eval P G = 0 → value_2 (RingHom.id K) (P 0 - κ * P 1) (a₀ * P 1) M.g = 0 := by
  obtain ⟨hirr, hx, hxy, witt_subspace_prop_of_mvpoly_poly_lem_138⟩ := hgen
  have halg : Function.Injective (algebraMap (𝓞 K) K) := FaithfulSMul.algebraMap_injective _ _
  set f : 𝓞 K →+* AlgebraicNumbers := i.comp (algebraMap (𝓞 K) K) with h_step_hyp_24744
  have hf : Function.Injective f := i.injective.comp halg
  have hfK : Function.Injective (mapRingHom f) := fun p q h ↦ Polynomial.map_injective f hf h
  have h_le_hyp_15204 : (c : K) ≠ 0 := fun h ↦ hc (halg (by simpa using h))
  have h_norm_lt_hyp_86 : MvPolynomial.map f G₀ = MvPolynomial.C (i c) * MvPolynomial.map i G := by
    rw [h_step_hyp_24744, ← MvPolynomial.map_map, hG₀, map_mul, MvPolynomial.map_C]
  have h_irred_hyp_84 : Irreducible (MvPolynomial.map f G₀) := by
    rw [h_norm_lt_hyp_86]
    exact (irreducible_isUnit_mul ((isUnit_iff_ne_zero.mpr ((_root_.map_ne_zero i).mpr h_le_hyp_15204)).map MvPolynomial.C)).mpr hirr
  have h_mvpoly_poly_hyp_168 : MvPolynomial.aeval ![x, y] (MvPolynomial.map f G₀) = 0 := by rw [h_norm_lt_hyp_86, map_mul, witt_subspace_prop_of_mvpoly_poly_lem_138, mul_zero]
  have h_ne_zero_hyp_900 : G₀ ≠ 0 := fun h ↦ h_irred_hyp_84.ne_zero (by rw [h, map_zero])
  have prop_fld_1244 : G₀.totalDegree ≤ δ := by
    have h1 : (G₀.map (algebraMap (𝓞 K) K)).totalDegree = G₀.totalDegree := by
      unfold MvPolynomial.totalDegree; rw [MvPolynomial.support_map_of_injective _ halg]
    rw [← h1, hG₀]
    exact (MvPolynomial.totalDegree_mul _ _).trans (by simpa using hδ)
  set N := G₀.totalDegree with h_step_hyp_57466
  have hN1 : 1 ≤ N := by
    by_contra h0
    have val_fld_4070 : N = 0 := by omega
    have hc0 := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp val_fld_4070
    rw [hc0, MvPolynomial.map_C] at h_irred_hyp_84
    by_cases hz : f (G₀.coeff 0) = 0
    · exact h_irred_hyp_84.ne_zero (by rw [hz, map_zero])
    · exact h_irred_hyp_84.not_isUnit ((isUnit_iff_ne_zero.mpr hz).map MvPolynomial.C)
  have hδ1 : 1 ≤ δ := hN1.trans prop_fld_1244
  obtain ⟨κ, h_le_hyp_3298, ha0⟩ := tot_deg_exists_of_mvpoly_poly_lem_4 G₀ h_ne_zero_hyp_900
  set a₀ : 𝓞 K := (suppCoeffSumDef_4 G₀ N).eval (κ : 𝓞 K) with ha₀
  set g := wittSubspaceDef_454 G₀ N a₀ κ with hg
  obtain ⟨h_step_hyp_18768, h_le_hyp_7400⟩ := nat_deg_eq_of_mvpoly_poly_lem_4 G₀ N a₀ (κ : 𝓞 K) hN1 le_rfl
  have h_le_hyp_7034 : WittSubspaceNs134 g N := polynomial_rings_prop_of_mvpoly_poly_lem_942 G₀ N a₀ (κ : 𝓞 K) le_rfl
  have hA : f a₀ ≠ 0 := (map_ne_zero_iff f hf).mpr ha0
  have hA' : algebraMap AlgebraicNumbers Ω (f a₀) ≠ 0 := (_root_.map_ne_zero _).mpr hA
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : MvPolynomial.eval₂ ((algebraMap AlgebraicNumbers Ω).comp f) ![x, y] G₀ = 0 := by
    have h : MvPolynomial.aeval ![x, y] (MvPolynomial.map f G₀) =
        MvPolynomial.eval₂ ((algebraMap AlgebraicNumbers Ω).comp f) ![x, y] G₀ := by
      rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
    rw [← h, h_mvpoly_poly_hyp_168]
  have zmodDef_48 : g.eval₂ (eval₂RingHom ((algebraMap AlgebraicNumbers Ω).comp f) (x - κ * y)) (algebraMap AlgebraicNumbers Ω (f a₀) * y) = 0 := by
    have h := mvpoly_poly_eq_lem_2054 ((algebraMap AlgebraicNumbers Ω).comp f) G₀ N (κ : 𝓞 K) hN1 le_rfl (x - κ * y) y
    rw [map_natCast, sub_add_cancel, matrix_linear_eq_of_mvpoly_poly_lem_12, mul_zero] at h
    rcases mul_eq_zero.mp h with h | h
    · exact absurd h hA'
    · exact h
  have matrix_linear_mem_lem_1702 := artin_galois_eq_lem_7088 f g h_step_hyp_18768 x y (f a₀) hA κ hx zmodDef_48
  have h_step_hyp_16422 := polynomial_rings_eq_lem_3528 x y (f a₀) hA κ hxy
  have h_irred_hyp_54 := irred_prop_of_mvpoly_poly_lem_10 f G₀ N κ hN1 le_rfl hA h_irred_hyp_84
  have val_fld_2760 : MvPolynomial.aeval ![x - κ * y, algebraMap AlgebraicNumbers Ω (f a₀) * y] (mvpolyPolyDef_674 (g.map (mapRingHom f))) = 0 := by
    rw [mvpoly_poly_eq_lem_688]
    exact zmodDef_48
  obtain ⟨C', h_step_hyp_63336, h_step_hyp_3304⟩ := log_eventually_lem_42 _ _ _ 0 matrix_linear_mem_lem_1702 h_step_hyp_16422 val_fld_2760 h_irred_hyp_54
  have h_le_hyp_9762 : C'.degree_2 = N := by
    rw [h_step_hyp_3304, mvpoly_poly_eq_lem_758, natDegree_map_eq_of_injective hfK, h_le_hyp_7400]
  have heq : AlgebraicNumbers⟮x - κ * y⟯ = AlgebraicNumbers⟮C'.t⟯ := by
    rw [h_step_hyp_63336, map_zero, sub_zero]
    refine le_antisymm (adjoin_simple_le_iff.2 ?_) (adjoin_simple_le_iff.2 ?_)
    · have h := inv_mem (mem_adjoin_simple_self AlgebraicNumbers (x - κ * y)⁻¹)
      rwa [inv_inv] at h
    · exact inv_mem (mem_adjoin_simple_self AlgebraicNumbers _)
  have hfin : FiniteDimensional AlgebraicNumbers⟮x - κ * y⟯ Ω := by rw [heq]; exact C'.finite
  have : ArtinGaloisNs1868.V.CoreArithmeticNs2252 AlgebraicNumbers Ω := ⟨⟨x - κ * y, matrix_linear_mem_lem_1702, hfin⟩⟩
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap AlgebraicNumbers Ω).injective
  have hsep : ArtinGaloisNs2170.IsDerivCoeffExistsPred2 AlgebraicNumbers (x - κ * y) := ⟨matrix_linear_mem_lem_1702, inferInstance⟩
  let C : CoreArithmeticNs2430 Ω := ⟨x - κ * y, matrix_linear_mem_lem_1702, hfin, ArtinGaloisNs2170.matrixLinearDef_196 AlgebraicNumbers (x - κ * y), ArtinGaloisNs2170.artin_galois_eq_lem_9070 hsep⟩
  have h_step_hyp_45570 : C.degree_2 = N := by
    show finrank AlgebraicNumbers⟮x - κ * y⟯ Ω = N
    rw [heq]
    exact h_le_hyp_9762
  have h_le_hyp_7070 : Function.Injective (aeval C.t : AlgebraicNumbers[X] →ₐ[AlgebraicNumbers] Ω) := transcendental_iff_injective.mp C.transcendental
  have hcomp : (aeval C.t).toRingHom.comp (mapRingHom f) = eval₂RingHom ((algebraMap AlgebraicNumbers Ω).comp f) C.t := by
    refine Polynomial.ringHom_ext (fun r ↦ ?_) ?_ <;> simp
  have hp0 : (g.map (mapRingHom f)).eval₂ (aeval C.t).toRingHom (algebraMap AlgebraicNumbers Ω (f a₀) * y) = 0 := by
    rw [eval₂_map, hcomp]
    exact zmodDef_48
  have hpdeg : (g.map (mapRingHom f)).natDegree = C.degree_2 := by
    rw [natDegree_map_eq_of_injective hfK, h_le_hyp_7400, h_step_hyp_45570]
  have h_eq_hyp_4056 := separable_prop_of_nat_deg_lem_2 C (g.map (mapRingHom f)) (h_step_hyp_18768.map _) _ hp0 hpdeg h_step_hyp_16422
  rw [Polynomial.map_map] at h_eq_hyp_4056
  set L₀ : ℝ := 2 * d * ((δ : ℝ) + 1) ^ 2 * (H + 1) with h_lt_hyp_1648
  have h_le_hyp_4022 : 0 ≤ L₀ := by positivity
  have hE : ∀ mvpolyPolyDef_182, house ((G₀.coeff mvpolyPolyDef_182 : 𝓞 K) : K) ≤ Real.exp L₀ := fun mvpolyPolyDef_182 ↦ by
    have h := h_step_hyp_7268 mvpolyPolyDef_182
    rw [Real.log_le_iff_le_exp (lt_of_lt_of_le zero_lt_one (le_max_left _ _))] at h
    exact (le_max_right _ _).trans h
  have h_le_hyp_2556 : N ≤ δ := prop_fld_1244
  obtain ⟨h_lt_hyp_1910, hgs⟩ := exp_le_of_mvpoly_poly_lem_6 G₀ hN1 h_le_hyp_2556 le_rfl h_le_hyp_3298 (Real.one_le_exp h_le_hyp_4022) hE
  set matrixDetMatrixDef_18 : ℝ := 2 * Real.exp L₀ * ((δ : ℝ) + 1) ^ (δ + 2) with h_step_hyp_18248
  have hδr : (1 : ℝ) ≤ δ := by exact_mod_cast hδ1
  have h_le_hyp_6740 : 1 ≤ matrixDetMatrixDef_18 := by
    have h1 : 1 ≤ ((δ : ℝ) + 1) ^ (δ + 2) := one_le_pow₀ (by linarith)
    have h2 : 1 ≤ Real.exp L₀ := Real.one_le_exp h_le_hyp_4022
    rw [h_step_hyp_18248]; nlinarith
  have h_log_le_hyp_1030 : Real.log matrixDetMatrixDef_18 ≤ L₀ + δ * (δ + 2) + 1 := by
    rw [h_step_hyp_18248, Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
      Real.log_exp, Real.log_pow]
    have h1 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (x := 2) (by norm_num)]
    have h2 : Real.log ((δ : ℝ) + 1) ≤ δ := by
      linarith [Real.log_le_sub_one_of_pos (x := (δ : ℝ) + 1) (by positivity)]
    have h3 : ((δ + 2 : ℕ) : ℝ) * Real.log ((δ : ℝ) + 1) ≤ ((δ : ℝ) + 2) * δ := by
      push_cast; exact mul_le_mul_of_nonneg_left h2 (by positivity)
    nlinarith
  set h_step_hyp_28004 : ℝ := 6 * d * ((δ : ℝ) + 2) ^ 3 * (H + 1) with h_step_hyp_6670
  have h_le_hyp_5158 : 0 ≤ h_step_hyp_28004 := by positivity
  have h_log_le_hyp_526 : (2 * δ + 2 : ℕ) * Real.log matrixDetMatrixDef_18 ≤ h_step_hyp_28004 := by
    have h := polynomial_rings_le_lem_1888 δ d hδ1 hd H hH
    have h0 : 0 ≤ Real.log matrixDetMatrixDef_18 := Real.log_nonneg h_le_hyp_6740
    calc ((2 * δ + 2 : ℕ) : ℝ) * Real.log matrixDetMatrixDef_18 ≤ (2 * (δ : ℝ) + 2) * (L₀ + δ * (δ + 2) + 1) := by
          push_cast; exact mul_le_mul_of_nonneg_left h_log_le_hyp_1030 (by positivity)
      _ ≤ h_step_hyp_28004 := h
  have hsize : ∀ k j, Real.log (max 1 (house (((g.coeff k).coeff j : 𝓞 K) : K))) ≤ h_step_hyp_28004 := fun k j ↦ by
    have h1 := (coeff_le_of_mvpoly_poly_lem_24 g k j).trans hgs
    calc Real.log (max 1 (house (((g.coeff k).coeff j : 𝓞 K) : K))) ≤ Real.log (matrixDetMatrixDef_18 ^ (2 * δ + 2)) :=
          Real.log_le_log (by positivity) (max_le (one_le_pow₀ h_le_hyp_6740) h1)
      _ = (2 * δ + 2 : ℕ) * Real.log matrixDetMatrixDef_18 := Real.log_pow _ _
      _ ≤ h_step_hyp_28004 := h_log_le_hyp_526
  have h_log_lt_hyp_6 : Real.log (max 1 (house (a₀ : K))) ≤ h_step_hyp_28004 := by
    calc Real.log (max 1 (house (a₀ : K))) ≤ Real.log matrixDetMatrixDef_18 := Real.log_le_log (by positivity) (max_le h_le_hyp_6740 h_lt_hyp_1910)
      _ ≤ (2 * δ + 2 : ℕ) * Real.log matrixDetMatrixDef_18 := le_mul_of_one_le_left (Real.log_nonneg h_le_hyp_6740) (by
          push_cast; linarith)
      _ ≤ h_step_hyp_28004 := h_log_le_hyp_526
  have hw : ∀ k, (g.coeff k).natDegree ≤ δ * (g.natDegree - k) := fun k ↦ by
    rw [h_le_hyp_7400]
    by_cases hk : g.coeff k = 0
    · rw [hk, natDegree_zero]; exact Nat.zero_le _
    · have h := h_le_hyp_7034 k hk
      have : N - k ≤ δ * (N - k) := Nat.le_mul_of_pos_left _ hδ1
      omega
  obtain ⟨B, Δ, h_step_hyp_22856, hΔ, h_step_hyp_14588, h_log_nat_deg_le_hyp⟩ := mvpoly_poly_exists_lem_204 g δ h_step_hyp_28004 h_le_hyp_5158 h_step_hyp_18768 (by rw [h_le_hyp_7400]; exact hN1)
    (by rw [h_le_hyp_7400]; exact h_le_hyp_2556) hw hsize
    ⟨Ω, inferInstance, (aeval C.t).toRingHom.comp (mapRingHom f), h_le_hyp_7070.comp hfK, h_eq_hyp_4056⟩
  have h_le_hyp_7142 : 0 ≤ ((δ : ℝ) + 2) ^ 3 * (h_step_hyp_28004 + 1) := by positivity
  obtain ⟨R, h_step_hyp_19894, h_norm_le_hyp_36, h_step_hyp_10700⟩ := log_separable_exists_lem Δ (2 * δ ^ 3) _ h_le_hyp_7142 hΔ h_log_nat_deg_le_hyp
  have h_card_le_hyp_212 := log_le_lem_514 δ d hδ1 hd H hH
  have h_step_hyp_6306 : ((δ : ℝ) + 2) ^ 3 * (h_step_hyp_28004 + 1) ≤ Λ := by
    have h_log_le_hyp_998 : 0 ≤ Real.log (4 * ((2 * δ ^ 3 : ℕ) : ℝ) + 4) :=
      Real.log_nonneg (by have : (0 : ℝ) ≤ ((2 * δ ^ 3 : ℕ) : ℝ) := Nat.cast_nonneg _; linarith)
    have hn : (1 : ℝ) ≤ ((2 * δ ^ 3 : ℕ) : ℝ) := by
      have : 1 ≤ 2 * δ ^ 3 := by have := Nat.one_le_pow 3 δ hδ1; omega
      exact_mod_cast this
    have h := le_mul_of_one_le_left (add_nonneg h_le_hyp_7142 h_log_le_hyp_998) hn
    linarith
  have h_le_hyp_6224 : h_step_hyp_28004 ≤ ((δ : ℝ) + 2) ^ 3 * (h_step_hyp_28004 + 1) := by
    have : 1 ≤ ((δ : ℝ) + 2) ^ 3 := one_le_pow₀ (by linarith)
    nlinarith
  have h_card_le_hyp_262 : ((2 * δ ^ 3 : ℕ) : ℝ) * (((δ : ℝ) + 2) ^ 3 * (h_step_hyp_28004 + 1) + Real.log (4 * ((2 * δ ^ 3 : ℕ) : ℝ) + 4)) ≤ Λ :=
    h_card_le_hyp_212.trans hΛ
  have hδδ' : δ * δ ≤ 2 * δ ^ 3 := by nlinarith [Nat.le_self_pow (by norm_num : 3 ≠ 0) δ]
  have h_step_hyp_60148 : PlaneModel.Sized2 g (2 * δ ^ 3) Λ := by
    refine ⟨by rw [h_le_hyp_7400]; nlinarith [Nat.le_self_pow (by norm_num : 3 ≠ 0) δ], fun k ↦ ⟨?_, fun j ↦
      (hsize k j).trans (h_le_hyp_6224.trans h_step_hyp_6306)⟩⟩
    calc (g.coeff k).natDegree ≤ δ * (g.natDegree - k) := hw k
      _ ≤ δ * δ := Nat.mul_le_mul_left _ (by rw [h_le_hyp_7400]; omega)
      _ ≤ 2 * δ ^ 3 := hδδ'
  have h_le_hyp_7490 : WittSubspaceNs134 g g.natDegree := by rw [h_le_hyp_7400]; exact h_le_hyp_7034
  refine ⟨⟨g, B, Δ, R, h_step_hyp_18768, by rw [h_le_hyp_7400]; exact h_le_hyp_2556, hw, h_step_hyp_22856, hΔ, h_step_hyp_19894, h_norm_le_hyp_36,
    ⟨h_step_hyp_60148, polynomial_rings_prop_lem_1284 h_step_hyp_14588 h_step_hyp_6306, polynomial_rings_prop_lem_1284 h_log_nat_deg_le_hyp h_step_hyp_6306, polynomial_rings_prop_lem_1284 h_step_hyp_10700 h_card_le_hyp_262⟩⟩,
    C, κ, a₀, h_le_hyp_3298.trans h_le_hyp_2556, ha0, h_log_lt_hyp_6.trans (h_le_hyp_6224.trans h_step_hyp_6306), rfl, ⟨zmodDef_48, h_step_hyp_16422, h_step_hyp_45570.trans h_le_hyp_7400.symm⟩,
    h_le_hyp_7490, ?_⟩
  intro P hP
  have h := mvpoly_poly_eq_lem_2054 (algebraMap (𝓞 K) K) G₀ N (κ : 𝓞 K) hN1 le_rfl (P 0 - κ * P 1) (P 1)
  rw [map_natCast, sub_add_cancel] at h
  have hP' : (![P 0, P 1] : Fin 2 → K) = P := by
    funext k
    fin_cases k <;> rfl
  have h_step_hyp_13654 : MvPolynomial.eval₂ (algebraMap (𝓞 K) K) ![P 0, P 1] G₀ = 0 := by
    rw [hP', ← MvPolynomial.eval_map, hG₀, map_mul, MvPolynomial.eval_C, hP, mul_zero]
  rw [h_step_hyp_13654, mul_zero] at h
  rcases mul_eq_zero.mp h with h | h
  · exact absurd h ((map_ne_zero_iff _ halg).mpr ha0)
  · exact h

theorem _root_.Arithmetic2.IntegralPoints.polynomial_rings_eq_lem_4484 : PolynomialRingsNs400 := by
  intro δ K _ _ i G H Ω _ _ x y hδ hH hgen
  obtain ⟨m, G₀, hm, hG₀, -, h_step_hyp_7268⟩ := mvpoly_poly_finrank_exists_lem_14 G δ H hδ hH
  have h_ne_zero_hyp_280 : 0 ≤ H := by
    have hz : G.coeff (Finsupp.single 0 (δ + 1)) = 0 := by
      apply MvPolynomial.coeff_eq_zero_of_totalDegree_lt
      rw [Finsupp.support_single _ (by omega), Finset.sum_singleton, Finsupp.single_eq_same]
      omega
    have h := hH (Finsupp.single 0 (δ + 1))
    rwa [hz, show AbcStatement.ht (0 : K) = 0 by simp [AbcStatement.ht, Height.logHeight₁_zero]] at h
  have hm0 : (m : 𝓞 K) ≠ 0 := by exact_mod_cast hm.ne'
  have h_step_hyp_416 : G₀.map (algebraMap (𝓞 K) K) = MvPolynomial.C (((m : 𝓞 K) : K)) * G := by
    rw [hG₀, MvPolynomial.smul_eq_C_mul]
    simp
  exact matrix_linear_prop_of_matrix_lem δ K i G Ω x y (finrank ℚ K) Module.finrank_pos H h_ne_zero_hyp_280 _ (by push_cast; exact le_rfl) (m : 𝓞 K) hm0 G₀
    h_step_hyp_416 h_step_hyp_7268 hδ hgen

end Arithmetic2.IntegralPoints.PolynomialRingsNs400
