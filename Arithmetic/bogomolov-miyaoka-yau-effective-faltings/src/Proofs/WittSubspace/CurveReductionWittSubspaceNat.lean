module
public import Proofs.WittSubspace.CurveReductionWittSubspace332
public import Proofs.ArtinGalois.CurveReductionArtinGaloisCoeff
public import Proofs.MatrixLinear.CurveReductionLocalNatDegLe

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement Polynomial IntermediateField ArtinGaloisNs1868.V ArtinGaloisNs2170
open scoped Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

private theorem Frame.witt_subspace_prop_of_nat_deg_lem_8 {F K : Type} [Field F] [Field K] [Algebra F K] {η : Frame F K} {y : K}
    (hy : η.MatrixLinearNs102 1 y) {D : ℕ} {Q : F[X]} (hQ : Q.natDegree ≤ D) : η.MatrixLinearNs102 D (aeval y Q) := by
  rw [aeval_eq_sum_range' (Nat.lt_succ_of_le hQ)]
  refine Frame.sum_mem_lem_1258 _ fun i hi => ((hy.pow i).mono ?_).smul _
  rw [mul_one]
  exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)

private theorem witt_subspace_prop_of_coeff_lem_14 {K R : Type} [Field K] [CommRing R] [Algebra R K] {p : K[X]}
    (hp : p.Monic) (hc : ∀ i, IsIntegral R (p.coeff i)) {u : K} (hu : p.eval₂ (RingHom.id K) u = 0) :
    IsIntegral R u := by
  obtain ⟨q, hq, -, injDef_100⟩ := lifts_and_natDegree_eq_and_monic (f := algebraMap (integralClosure R K) K)
    ((lifts_iff_coeff_lifts p).2 fun n => ⟨⟨_, hc n⟩, rfl⟩) hp
  rw [← hq, eval₂_map, RingHom.id_comp] at hu
  exact isIntegral_trans u ⟨q, injDef_100, hu⟩

private theorem Frame.witt_subspace_prop_of_coeff_nat_deg_lem {F K : Type} [Field F] [Field K] [Algebra F K] {η : Frame F K}
    {D : ℕ} {u : K} {p : K[X]} (hp : p.Monic) (hu : p.eval u = 0)
    (hc : ∀ j, η.MatrixLinearNs102 ((p.natDegree - j) * D) (p.coeff j)) : η.MatrixLinearNs102 D u := by
  refine ⟨witt_subspace_prop_of_coeff_lem_14 hp (fun i => (hc i).1) hu, ?_⟩
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : (p.scaleRoots (η.T⁻¹ ^ D)).eval₂ (RingHom.id K) (η.T⁻¹ ^ D * u) = 0 :=
    scaleRoots_eval₂_eq_zero (RingHom.id K) hu
  rw [div_eq_inv_mul, ← inv_pow]
  refine witt_subspace_prop_of_coeff_lem_14 ((monic_scaleRoots_iff _).2 hp) (fun i => ?_) witt_subspace_prop_of_mvpoly_poly_lem_138
  rw [coeff_scaleRoots, ← pow_mul, inv_pow, ← div_eq_mul_inv, Nat.mul_comm D]
  exact (hc i).2

private theorem witt_subspace_eq_lem_996 {F K : Type} [CommRing F] [CommRing K] [Algebra F K] (x y : K) (P : F[X][Y]) :
    aevalAeval x y P = (P.map (aeval x).toRingHom).eval y := by
  rw [eval_map]
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, hp, hq, eval₂_add]
  | monomial n a => simp [← C_mul_X_pow_eq_monomial]

private theorem val_le_of_prime_spectrum_fin_place_lem_2 {F : Type} [Field F] [NumberField F] {l : HeightOneSpectrum (𝓞 F)}
    {c : F} (h : (FinitePlace.mk l).1 c ≤ 1) : l.valuation F c ≤ 1 := by
  have h' : (FinitePlace.mk l) c ≤ 1 := h
  rw [FinitePlace.mk_apply, FinitePlace.norm_embedding] at h'
  exact (WithZeroMulInt.toNNReal_le_one_iff (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal l)).1
    (by rw [NumberField.HeightOneSpectrum.adicAbv_def] at h'; exact_mod_cast h')

private theorem card_nat_deg_le_lem_16 {ι R : Type} [Fintype ι] [DecidableEq ι] [CommRing R] (r : CoreArithmeticNs2110 ι → R)
    (v : CoreArithmeticStruct4 ι) : (coreArithmeticDef_1456 r v).natDegree ≤ Fintype.card ι := by
  refine (natDegree_prod_le _ _).trans ?_
  rw [Finset.card_univ.symm, Finset.card_eq_sum_ones]
  refine Finset.sum_le_sum fun m _ => ?_
  unfold WittSubspaceNs32.wittSubspaceDef_452
  split_ifs
  · exact natDegree_X_sub_C_le _
  · compute_degree

private theorem Frame.witt_subspace_prop_lem_690 {F K : Type} [Field F] [Field K] [Algebra F K] {η : Frame F K} (D : ℕ)
    (c : F) : η.MatrixLinearNs102 D (algebraMap F K c) := by
  simpa using Frame.sum_prod_mem_of_nat_deg_lem_4 (η := η) (Q := Polynomial.C c) ((natDegree_C c).le.trans (Nat.zero_le D))

namespace ArtinGaloisNs1470

variable {s : ArtinGaloisNs502} {d : ℕ} {la : s.σ.Γ → CoreArithmeticNs2422 s.σ.g d} {X : SchemesCurvesNs262 s.σ.g d}
  {e : Fin (abelianHeightsDef_646 s.σ.g d) → X.K} (C : ArtinGaloisNs1470 la X e)

theorem witt_subspace_le_lem_918 (η : s.CoreArithmeticStruct60) : (C.matrixDef_10 η).degree_2 = s.σ.coreArithmeticDef_362 * s.coreArithmeticDef_238 η :=
  C.finrank_nat_deg_abs_eq_lem η

theorem nat_deg_abs_le_lem_26 (η : s.CoreArithmeticStruct60) : (C.matrixDef_10 η).degree_2 ≤ s.σ.coreArithmeticDef_362 * s.β.d := by
  rw [C.witt_subspace_le_lem_918]
  refine Nat.mul_le_mul_left _ ?_
  rcases η with c | v
  · exact s.β.d_pos
  · exact le_rfl

private theorem nat_deg_eq_lem_22 : C.π.Monic ∧ C.π.natDegree = s.β.d := by
  have hn : C.π.natDegree = s.β.d :=
    natDegree_eq_of_le_of_coeff_ne_zero C.monic.2 (by rw [C.monic.1]; exact one_ne_zero)
  exact ⟨by rw [Monic, leadingCoeff, hn, C.monic.1], hn⟩

private theorem abs_eq_lem_730 (η : s.CoreArithmeticStruct60) : (C.matrixDef_10 η).MatrixLinearNs102 1 (C.artinGaloisDef_1550 (s.coreArithmeticDef_2152 η)) := by
  rcases η with c | w
  · have h := Frame.sum_prod_mem_of_nat_deg_lem_4 (η := C.matrixDef_10 (.inl c)) (Q := Polynomial.X) natDegree_X_le
    rw [aeval_X] at h
    exact h
  set T := (C.matrixDef_10 (.inr w)).T
  set x := C.artinGaloisDef_1550 s.σ.polynomial_rings_eq_lem_6236
  set a := C.a w.1.2.1
  set c := C.a w.1.2.2 - C.a w.1.2.1
  have hc : algebraMap X.F X.K c ≠ 0 :=
    (_root_.map_ne_zero _).2 (sub_ne_zero.2 (C.injective.ne (Ne.symm w.2.1)))
  have hT : T = (aeval x C.π - algebraMap X.F X.K a) / algebraMap X.F X.K c := rfl
  obtain ⟨hm, hn⟩ := C.nat_deg_eq_lem_22
  have hlt : (Polynomial.C (algebraMap X.F X.K c * T + algebraMap X.F X.K a)).natDegree < (C.π.map (algebraMap X.F X.K)).natDegree := by
    rw [natDegree_C, hm.natDegree_map, hn]
    exact s.β.d_pos
  have IsPolyCoeffNatDegLePred6 := natDegree_sub_eq_left_of_natDegree_lt hlt
  refine Frame.witt_subspace_prop_of_coeff_nat_deg_lem (u := x) ((hm.map _).sub_of_left (degree_lt_degree hlt)) ?_ fun j => ?_
  · rw [eval_sub, eval_map, eval_C, ← aeval_def, hT, mul_div_cancel₀ _ hc]
    ring
  · rw [IsPolyCoeffNatDegLePred6, hm.natDegree_map, hn, mul_one, coeff_sub, coeff_map, coeff_C]
    split_ifs with hj
    · subst hj
      have h1 : (C.matrixDef_10 (.inr w)).MatrixLinearNs102 1 (aeval T (Polynomial.C (C.π.coeff 0 - a) - Polynomial.C c * Polynomial.X)) :=
        Frame.sum_prod_mem_of_nat_deg_lem_4 (by compute_degree!)
      have he : aeval T (Polynomial.C (C.π.coeff 0 - a) - Polynomial.C c * Polynomial.X) =
          algebraMap X.F X.K (C.π.coeff 0) - (algebraMap X.F X.K c * T + algebraMap X.F X.K a) := by
        simp only [map_sub, map_mul, aeval_C, aeval_X]
        ring
      rw [← he]
      exact h1.mono (by have := s.β.d_pos; omega)
    · rw [sub_zero]
      exact Frame.witt_subspace_prop_lem_690 _ _

theorem witt_subspace_eq_lem_1958 (η : s.CoreArithmeticStruct60) : (C.matrixDef_10 η).MatrixLinearNs102 1 (C.artinGaloisDef_428 (s.coreArithmeticDef_2152 η)) := by
  have hx := C.abs_eq_lem_730 η
  have matrix_linear_eq_lem_8968 := (C.schemes_curves_mem_lem_198 (s.coreArithmeticDef_2152 η)).artin_galois_eq_lem_3658
  have hd := (C.schemes_curves_mem_lem_198 (s.coreArithmeticDef_2152 η)).coeff_nat_deg_le_lem_88 s.σ.two_le
  have hn := (C.schemes_curves_mem_lem_198 (s.coreArithmeticDef_2152 η)).coeff_nat_deg_eq_lem s.σ.two_le
  refine Frame.witt_subspace_prop_of_coeff_nat_deg_lem
    (p := (C.G (s.coreArithmeticDef_2152 η)).map (aeval (C.artinGaloisDef_1550 (s.coreArithmeticDef_2152 η))).toRingHom) (matrix_linear_eq_lem_8968.monic.map _) ?_ fun j => ?_
  · rw [← witt_subspace_eq_lem_996]
    exact matrix_linear_eq_lem_8968.aeval_eq_zero
  · rw [matrix_linear_eq_lem_8968.monic.natDegree_map, coeff_map, hn, mul_one]
    exact Frame.witt_subspace_prop_of_nat_deg_lem_8 hx (hd.coeff_nat_deg_abs_eq_zero_lem j)

theorem abs_eq_lem_1234 (η : s.CoreArithmeticStruct60) : (C.matrixDef_10 η).MatrixLinearNs102 s.wittSubspaceDef_754 (C.IsAbsLtPred36 η) := by
  rcases η with c | w
  · have hd := ((C.schemes_curves_mem_lem_198 c).coeff_nat_deg_le_lem_88 s.σ.two_le).mvpoly_poly_deriv_mem_lem
    have hp : (C.matrixDef_10 (.inl c)).MatrixLinearNs102 (8 * s.σ.g - 8 - 1) (C.matrixDef_20 c) :=
      Frame.artin_galois_prop_of_coeff_lem_2 (C.witt_subspace_eq_lem_1958 (.inl c)) hd
    refine (hp.pow s.σ.coreArithmeticDef_362).mono ?_
    unfold ArtinGaloisNs502.wittSubspaceDef_754 WittSubspaceNs8.coreArithmeticDef_362
    rw [sq]
    exact (Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans (Nat.le_add_right _ _)
  · refine Frame.sum_prod_mem_of_nat_deg_lem_4 ((card_nat_deg_le_lem_16 _ w).trans ?_)
    rw [Fintype.card_fin]
    exact Nat.le_add_left _ _

theorem witt_subspace_mem_of_prime_spectrum_lem {l : HeightOneSpectrum (𝓞 X.F)} {η : s.CoreArithmeticStruct60}
    (hη : η ∈ primeSpectrumAbsDef (C.infPlaceFinPlacePrimeSpectrumDef l)) : C.IsAbsLtPred36 η ∈ (C.matrixDef_10 η).valPrimeDef l := by
  obtain ⟨w, hw, rfl⟩ := hη
  have hC (c : X.F) (hc : l.valuation X.F c ≤ 1) : Polynomial.C c ∈ lifts (l.valuation X.F).integer.subtype :=
    (mem_lifts _).2 ⟨Polynomial.C ⟨c, hc⟩, by simp⟩
  have hL : coreArithmeticDef_1456 (WittSubspaceNs32.wittSubspaceDef_328 C.a) w ∈ lifts (l.valuation X.F).integer.subtype := by
    refine Subsemiring.prod_mem _ fun m _ => ?_
    unfold WittSubspaceNs32.wittSubspaceDef_452
    split_ifs with hm
    · rw [sub_eq_add_neg, ← C_neg]
      refine add_mem (X_mem_lifts _) (hC _ ?_)
      rw [Valuation.map_neg]
      exact val_le_of_prime_spectrum_fin_place_lem_2 (hw.2.2.2.1 m hm).2
    · rw [sub_eq_add_neg, ← neg_mul, ← C_neg]
      refine add_mem (one_mem _) (mul_mem (hC _ ?_) (X_mem_lifts _))
      rw [Valuation.map_neg]
      exact val_le_of_prime_spectrum_fin_place_lem_2 (hw.2.2.2.2 m hm).2
  refine Frame.val_le_lem_218 (η := C.matrixDef_10 (.inr w)) fun i => ?_
  obtain ⟨q, hq⟩ := (mem_lifts _).1 hL
  rw [← hq, coeff_map]
  exact (q.coeff i).2

theorem witt_subspace_le_of_inf_place_lem_34 {v : InfinitePlace X.F} {η : s.CoreArithmeticStruct60} (hη : η ∈ primeSpectrumAbsDef (C.cardInfPlaceDef v))
    (B : ℕ) : (C.matrixDef_10 η).matrixMatrixDef_2 v B (C.IsAbsLtPred36 η) ≤ (s.β.r + 2) ^ s.β.r := by
  obtain ⟨w, hw, rfl⟩ := hη
  obtain ⟨φ, hφ, he⟩ := (C.matrixDef_10 (.inr w)).norm_exists_lem_154 (v := v) (B := B) (C.IsAbsLtPred36 (.inr w))
  obtain ⟨j, -, hφ1, h_step_hyp_44198⟩ := Set.mem_iUnion₂.mp hφ
  have hc (c : X.F) : φ (algebraMap X.F X.K c) = v.embedding c := RingHom.congr_fun hφ1 c
  have hb (q : CoreArithmeticNs2110 (Fin s.β.r)) (hq : q ∈ C.cardInfPlaceDef v) : v (WittSubspaceNs32.wittSubspaceDef_328 C.a q) ≤ s.β.r + 1 := by
    have h := hq.2
    rw [Fintype.card_fin] at h
    exact h
  rw [he]
  change ‖φ (aeval (C.matrixDef_10 (.inr w)).T (coreArithmeticDef_1456 (WittSubspaceNs32.wittSubspaceDef_328 C.a) w))‖ ≤ _
  rw [coreArithmeticDef_1456, WittSubspaceNs32.mvpolyPolyCoeffDef_46, map_prod, map_prod, norm_prod]
  calc _ ≤ ∏ _m : Fin s.β.r, ((s.β.r : ℝ) + 2) := Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun m _ => ?_
    _ = _ := by simp
  have hn := norm_le_lem_874 j
  unfold WittSubspaceNs32.wittSubspaceDef_452
  split_ifs with hm
  · rw [map_sub, aeval_X, aeval_C, map_sub, h_step_hyp_44198, hc]
    refine (norm_sub_le _ _).trans ?_
    rw [InfinitePlace.norm_embedding_eq]
    linarith [hb _ (hw.2.2.2.1 m hm)]
  · rw [map_sub, map_one, map_mul, aeval_X, aeval_C, map_sub, map_one, map_mul, h_step_hyp_44198, hc]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, norm_mul, InfinitePlace.norm_embedding_eq]
    have := mul_le_mul (hb _ (hw.2.2.2.2 m hm)) hn (norm_nonneg _) (by positivity)
    linarith

private theorem witt_subspace_eq_zero_lem_254 (w : CoreArithmeticStruct4 (Fin s.β.r)) (P : CoreArithmeticNs226 X.convex_measure_eq_lem_122 X.L)
    (hP : P.1 (algebraMap X.K X.L (C.matrixDef_10 (.inr w)).T) ≤ 1) :
    P.nat_deg_exists_lem (algebraMap X.K X.L (C.matrixDef_10 (.inr w)).T -
        algebraMap X.convex_measure_eq_lem_122 X.L (P.ev (algebraMap X.K X.L (C.matrixDef_10 (.inr w)).T))) = 1 ∨
      aeval (P.ev (algebraMap X.K X.L (C.matrixDef_10 (.inr w)).T)) (coreArithmeticDef_1456 (WittSubspaceNs32.wittSubspaceDef_328 C.a) w) = 0 := by
  set x := C.artinGaloisDef_1550 s.σ.polynomial_rings_eq_lem_6236
  set core_arithmetic_le_lem_1384 := algebraMap X.K X.L (C.matrixDef_10 (.inr w)).T
  set t := algebraMap X.K X.L (aeval x C.π)
  set ι := algebraMap X.convex_measure_eq_lem_122 X.L
  set κ := algebraMap X.F X.convex_measure_eq_lem_122
  set i₀ := w.1.2.1
  set j₀ := w.1.2.2
  have mvpoly_poly_supp_mem_lem_114 (z : X.F) : algebraMap X.K X.L (algebraMap X.F X.K z) = ι (κ z) := by
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  have coeff_ne_zero_of_val_lem (i j : Fin s.β.r) (h : i ≠ j) : κ (C.a i - C.a j) ≠ 0 :=
    (_root_.map_ne_zero _).2 (sub_ne_zero.2 (C.injective.ne h))
  have hc : ι (κ (C.a j₀ - C.a i₀)) ≠ 0 := (_root_.map_ne_zero _).2 (coeff_ne_zero_of_val_lem _ _ (Ne.symm w.2.1))
  have hT : core_arithmetic_le_lem_1384 = (t - ι (κ (C.a i₀))) / ι (κ (C.a j₀ - C.a i₀)) := by
    change algebraMap X.K X.L ((aeval x C.π - algebraMap X.F X.K (C.a i₀)) /
      algebraMap X.F X.K (C.a j₀ - C.a i₀)) = _
    rw [map_div₀, map_sub, mvpoly_poly_supp_mem_lem_114, mvpoly_poly_supp_mem_lem_114]
  have hconst (z : X.convex_measure_eq_lem_122) : P.1 (ι z) ≤ 1 := (P.val_eq_zero_lem_16 _).1 (by rw [P.artin_galois_ne_zero_lem_566])
  have ht : t = ι (κ (C.a j₀ - C.a i₀)) * core_arithmetic_le_lem_1384 + ι (κ (C.a i₀)) := by
    rw [hT, mul_div_cancel₀ _ hc]
    ring
  have htP : P.1 t ≤ 1 := by
    rw [ht]
    exact P.1.map_add_le ((map_mul P.1 _ _).trans_le (mul_le_one' (hconst _) hP)) (hconst _)
  have hx : P.1 (algebraMap X.K X.L x) ≤ 1 := by
    obtain ⟨hm, hn⟩ := C.nat_deg_eq_lem_22
    have hlt : (Polynomial.C (Polynomial.X : X.convex_measure_eq_lem_122[X])).natDegree < ((C.π.map κ).map Polynomial.C).natDegree := by
      rw [natDegree_C, (hm.map κ).natDegree_map, hm.natDegree_map, hn]
      exact s.β.d_pos
    refine artin_galois_le_lem_34 P (x := t) (((hm.map κ).map _).sub_of_left (degree_lt_degree hlt)) ?_ htP
    have hr : ((aeval t).toRingHom.comp Polynomial.C).comp κ = algebraMap X.F X.L := by
      ext z
      simp [κ, ← IsScalarTower.algebraMap_apply]
    rw [witt_subspace_eq_lem_996, Polynomial.map_sub, Polynomial.map_map, Polynomial.map_map, hr, Polynomial.map_C,
      eval_sub, eval_map, eval_C, ← aeval_def, aeval_algebraMap_apply]
    simp [t]
  have h_eq_hyp_322 : core_arithmetic_le_lem_1384 - ι ((P.ev t - κ (C.a i₀)) / κ (C.a j₀ - C.a i₀)) = ι (κ (C.a j₀ - C.a i₀))⁻¹ * (t - ι (P.ev t)) := by
    simp only [hT, map_div₀, map_sub, map_inv₀]
    field_simp
    ring
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : P.ev core_arithmetic_le_lem_1384 = (P.ev t - κ (C.a i₀)) / κ (C.a j₀ - C.a i₀) := by
    refine P.mvpoly_poly_eq_lem_994 ?_
    rw [h_eq_hyp_322, map_mul]
    exact (mul_le_of_le_one_left' (hconst _)).trans_lt (P.schemes_curves_le_lem_178 htP)
  by_cases hb : ∃ i, P.ev t = κ (C.a i)
  · right
    obtain ⟨i, hi⟩ := hb
    rw [matrix_linear_eq_of_mvpoly_poly_lem_12, hi, coreArithmeticDef_1456, WittSubspaceNs32.mvpolyPolyCoeffDef_46, map_prod]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    unfold WittSubspaceNs32.wittSubspaceDef_452 WittSubspaceNs32.wittSubspaceDef_328
    split_ifs with hm
    · simp only [map_sub, aeval_X, aeval_C, map_div₀]
      rw [sub_self]
    · have hii := coeff_ne_zero_of_val_lem i i₀ (fun h => hm (by rw [h]; exact w.2.2.1))
      have h_step_hyp_38906 := coeff_ne_zero_of_val_lem _ _ (Ne.symm w.2.1)
      simp only [map_sub, map_one, map_mul, aeval_X, aeval_C, map_div₀, κ, i₀, j₀] at hii h_step_hyp_38906 ⊢
      field_simp
      ring
  · left
    push Not at hb
    have h1 := C.branch t rfl P hx hb
    change P.nat_deg_exists_lem (t - ι (P.ev t)) = 1 at h1
    have matrix_linear_exists_lem_1318 : t - ι (P.ev t) ≠ 0 := fun h0 => by
      rw [h0] at h1
      simp [CoreArithmeticNs226.nat_deg_exists_lem] at h1
    rw [matrix_linear_eq_of_mvpoly_poly_lem_12, h_eq_hyp_322, P.artin_galois_ne_zero_lem_4 (inv_ne_zero hc |> fun h => by rwa [map_inv₀]) matrix_linear_exists_lem_1318, P.artin_galois_ne_zero_lem_566, zero_add, h1]

private theorem witt_subspace_prop_lem_250 (η : s.CoreArithmeticStruct60) {k : ℕ} {f : X.K} (hf : f ∈ X.SchemesCurvesStruct118 k) :
    (C.matrixDef_10 η).MatrixLinearNs102 (k * s.wittSubspaceDef_754) ((C.matrixDef_10 η).triv k f) := by
  rcases η with c | w
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [zero_mul]
      refine Frame.artin_galois_prop_lem_1390 X.convex_measure_eq_lem_122 X.L fun P => ?_
      simp only [Nat.cast_zero, zero_mul, Frame.artin_galois_eq_lem_9534, pow_zero, mul_one]
      rcases eq_or_ne f 0 with rfl | core_arithmetic_eq_zero_lem_46
      · simp [CoreArithmeticNs226.nat_deg_exists_lem]
      have h := (artin_galois_iff_lem_658 ((_root_.map_ne_zero _).2 core_arithmetic_eq_zero_lem_46)).1 (artin_galois_iff_lem_2.1 hf)
      simpa [supp_eq_lem_4] using h P
    obtain ⟨N, hN⟩ := (C.schemes_curves_mem_lem_198 c).matrix_linear_exists_lem_832 s.σ.two_le hk hf
    have hd : matrixLinearDef_196 X.F X.x (C.artinGaloisDef_1550 c) * matrixLinearDef_196 X.F (C.artinGaloisDef_1550 c) X.x = 1 := by
      rw [mul_comm]
      exact (C.witt_subspace_ne_zero_lem_286 (.inl c)).2
    have matrixLinearDef_1304 : (C.matrixDef_10 (.inl c)).triv k f = aevalAeval (C.artinGaloisDef_1550 c) (C.artinGaloisDef_428 c) N := by
      change f * (C.matrixDef_20 c ^ s.σ.coreArithmeticDef_362 * matrixLinearDef_196 X.F (C.artinGaloisDef_1550 c) X.x) ^ k = _
      have he := hN.eq
      rw [mul_pow, ← pow_mul, mul_comm s.σ.coreArithmeticDef_362 k, ← mul_assoc]
      change f * C.matrixDef_20 c ^ (k * (8 * s.σ.g - 8)) * _ = _
      rw [← he, mul_assoc, ← mul_pow]
      exact (congrArg (_ * · ^ k) hd).trans (by rw [one_pow, mul_one])
    rw [matrixLinearDef_1304]
    refine (Frame.artin_galois_prop_of_coeff_lem_2 (C.witt_subspace_eq_lem_1958 (.inl c)) hN.coeff_nat_deg_le_lem_88).mono ?_
    unfold ArtinGaloisNs502.wittSubspaceDef_754 WittSubspaceNs8.coreArithmeticDef_362
    exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
  · refine Frame.artin_galois_prop_of_nat_deg_lem X.convex_measure_eq_lem_122 X.L X.transcendental (Λ := coreArithmeticDef_1456 (WittSubspaceNs32.wittSubspaceDef_328 C.a) w)
      rfl ?_ (C.witt_subspace_eq_zero_lem_254 w) hf
    refine (card_nat_deg_le_lem_16 _ w).trans ?_
    rw [Fintype.card_fin]
    unfold ArtinGaloisNs502.wittSubspaceDef_754
    omega

theorem witt_subspace_prop_lem_730 (hT : CoreArithmeticStruct80) (k : ℕ) :
    (C.mvpolyPolyDef_368 hT).PrimeSpectrumInfPlaceStruct (X.SchemesCurvesStruct118 k) k (s.σ.coreArithmeticDef_362 * s.β.d) (k * s.wittSubspaceDef_754) :=
  ⟨C.nat_deg_abs_le_lem_26, fun η _ hf => C.witt_subspace_prop_lem_250 η hf⟩

theorem witt_subspace_prop_lem_222 {f : CoreArithmeticStruct508 s.σ.g → X.K} (hf : ∀ i, f i ∈ X.SchemesCurvesStruct118 i.1.1) (η : s.CoreArithmeticStruct60)
    (c : CoreArithmeticStruct444 s.σ.g) :
    (C.matrixDef_10 η).MatrixLinearNs102 ((8 * s.σ.coreArithmeticDef_362 + 2) * s.wittSubspaceDef_754) (C.artin_galois_prop_lem_426 f η c) := by
  have hp : 1 ≤ s.wittSubspaceDef_754 := by
    unfold ArtinGaloisNs502.wittSubspaceDef_754
    have := C.two_le
    omega
  have hw : 1 ≤ 8 * s.σ.coreArithmeticDef_362 + 2 := by omega
  rcases c with i | b
  · refine (C.witt_subspace_prop_lem_250 η (hf i)).mono (Nat.mul_le_mul_right _ ?_)
    exact (Finset.mem_Icc.1 i.1.2).2
  · cases b
    · exact (C.witt_subspace_eq_lem_1958 η).mono (Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega)))
    · exact (C.abs_eq_lem_1234 η).mono (Nat.le_mul_of_pos_left _ (by omega))

end ArtinGaloisNs1470

end Arithmetic2.CurveReduction
