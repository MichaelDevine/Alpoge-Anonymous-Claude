module

public import Proofs.PolynomialRings.ArtinGaloisNs54ArtinGaloisGauss
public import Proofs.ArtinGalois.ArtinGaloisNs1256PolynomialRingsMvpoly
public import Proofs.PolynomialRings.ArtinGaloisNs1256BoundedMvpolyPolyLe

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.MatrixLinearNs2836.PolynomialRingsBezoutNs2.ArtinGaloisNs54

open MvPolynomial Arithmetic2.V.EffectiveForm Fintype Arithmetic2.ArtinGaloisNs1256 Arithmetic2.AbelianHeights.MatrixLinearNs2836.PolynomialRingsNs1946

private theorem artin_galois_prop_of_mvpoly_poly_lem_168 {K : Type} [Field K] [CharZero K] {ι : Type} (v : ι → K) {g : ℕ}
    (f : Fin g → MvPolynomial ι ℤ) (hf : ∀ j, f j ∈ primePrimeDef v)
    (hgen : ∀ F ∈ primePrimeDef v, ∃ a : ℕ, g.factorial ^ a • F ∈ Ideal.span (Set.range f)) :
    RingHom.ker (aeval (R := ℚ) v) = Ideal.span (Set.range fun j => map (Int.castRingHom ℚ) (f j)) := by
  apply le_antisymm
  · intro P hP
    obtain ⟨N, hN, Q, hQ⟩ := MatrixLinearNs158.mvpoly_poly_eq_lem_442 P
    have h_step_hyp_27498 : Q ∈ primePrimeDef v := by
      rw [primePrimeDef, RingHom.mem_ker]
      have h1 : aeval (R := ℚ) v (map (algebraMap ℤ ℚ) Q) = aeval v Q := aeval_map_algebraMap ℚ v Q
      rw [← h1, hQ, map_mul, RingHom.mem_ker.mp hP, mul_zero]
    obtain ⟨a, ha⟩ := hgen Q h_step_hyp_27498
    have mvpoly_poly_coeff_eq_lem_106 : map (Int.castRingHom ℚ) (g.factorial ^ a • Q) ∈
        Ideal.span (Set.range fun j => map (Int.castRingHom ℚ) (f j)) := by
      have h2 := Ideal.mem_map_of_mem (map (Int.castRingHom ℚ)) ha
      rw [Ideal.map_span, ← Set.range_comp] at h2
      exact h2
    have heq : map (Int.castRingHom ℚ) (g.factorial ^ a • Q) =
        C ((g.factorial ^ a * N : ℕ) : ℚ) * P := by
      rw [map_nsmul, ← algebraMap_int_eq, hQ, nsmul_eq_mul, ← map_natCast (C : ℚ →+* MvPolynomial ι ℚ),
        ← map_natCast (C : ℚ →+* MvPolynomial ι ℚ) N, ← mul_assoc, ← map_mul]
      push_cast; ring_nf
    have hc : ((g.factorial ^ a * N : ℕ) : ℚ) ≠ 0 := by
      have := Nat.factorial_pos g
      positivity
    have h3 := Ideal.mul_mem_left _ (C ((g.factorial ^ a * N : ℕ) : ℚ)⁻¹) mvpoly_poly_coeff_eq_lem_106
    rwa [heq, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul] at h3
  · rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, ← algebraMap_int_eq, aeval_map_algebraMap]
    exact hf j

private theorem polynomial_rings_ne_zero_of_mvpoly_poly_lem_110 {K σ : Type} [Field K] [CharZero K] {t : σ → K}
    (ht : AlgebraicIndependent ℚ t) {D : MvPolynomial σ ℤ} (hD : D ≠ 0) : aeval t D ≠ 0 := by
  intro h
  apply hD
  have h1 : aeval (R := ℚ) t (map (algebraMap ℤ ℚ) D) = 0 := by rw [aeval_map_algebraMap]; exact h
  have h2 : map (algebraMap ℤ ℚ) D = 0 := (injective_iff_map_eq_zero _).mp ht _ h1
  exact map_injective _ (algebraMap ℤ ℚ).injective_int (h2.trans (map_zero _).symm)

private theorem mvpoly_poly_coeff_le_lem_94 {σ : Type} {g : ℕ} {a : MvPolynomial σ ℤ} (ha : Bounded2 g a) :
    PolynomialRingsNs1488 g (Polynomial.C a) := by
  refine ⟨by simp, fun k => ?_⟩
  rw [Polynomial.coeff_C]
  split_ifs
  · exact ha
  · exact MatrixLinearNs158.mvpoly_poly_le_lem_90 g

private theorem poly_prop_of_mvpoly_lem_4 {σ : Type} {g : ℕ} {a : MvPolynomial σ ℤ} (ha : Bounded2 g a) (hg : 1 ≤ g) :
    PolynomialRingsNs1488 g (Polynomial.C a * Polynomial.X) := by
  refine ⟨((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le).trans hg, fun k => ?_⟩
  rw [Polynomial.coeff_C_mul_X]
  split_ifs
  · exact ha
  · exact MatrixLinearNs158.mvpoly_poly_le_lem_90 g

private theorem poly_prop_of_mvpoly_lem_14 {σ : Type} {g g' : ℕ} {c : MvPolynomial σ ℤ}
    {P : Polynomial (MvPolynomial σ ℤ)} (hc : Bounded2 g c) (hP : PolynomialRingsNs1488 g' P) :
    PolynomialRingsNs1488 (g + g') (Polynomial.C c * P) := by
  refine ⟨(Polynomial.natDegree_C_mul_le _ _).trans (hP.1.trans (Nat.le_add_left _ _)), fun k => ?_⟩
  rw [Polynomial.coeff_C_mul]
  exact matrix_linear_prop_of_mvpoly_poly_lem_318 hc (hP.2 k)

private theorem mvpoly_poly_prop_lem_82 {σ : Type} (j : σ) :
    PolynomialRingsNs1488 1 (Polynomial.X - Polynomial.C (X j : MvPolynomial σ ℤ)) := by
  refine ⟨(Polynomial.natDegree_X_sub_C_le _), fun k => ?_⟩
  rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
  have hX := MatrixLinearNs158.mvpoly_poly_inj_le_lem_8 (σ := σ) j
  have h1 : Bounded2 1 (1 : MvPolynomial σ ℤ) := by
    simpa using MatrixLinearNs158.mvpoly_poly_tot_deg_le_lem_60 (σ := σ) (g := 1) 1 (by norm_num)
  have hneg : Bounded2 1 (-(X j : MvPolynomial σ ℤ)) := (combinatorics_graph_eq_lem_6106 σ σ 1 1 (X j) 0).2.2.2.2.1 hX
  split_ifs with h₁ h₀ h₀ <;> first | omega | simpa using h1 | simpa using hneg | simpa using MatrixLinearNs158.mvpoly_poly_le_lem_90 1

theorem artin_galois_prop_lem_2480 (h_step_hyp_52294 : ArtinGaloisGaussNs2) (h_step_hyp_9172 : PolynomialRingsStruct148)
    (h_step_hyp_53560 : MvpolyPolyDerivStruct54) : PolynomialRingsBezoutNs2.ArtinGaloisNs54 := by
  intro _ G hG hT E s ρ n ι α β L _ _ _ _ _ _ w θ u T _ hcard _ C
  classical
  have hT' := hT
  obtain ⟨⟨⟨h_mem_hyp_2498, -⟩, -⟩, -, ⟨core_arithmetic_eq_lem_21646, -, -, -, -, h_step_hyp_31704⟩, -, -, -⟩ := hT
  obtain ⟨log_height_finrank_log_le_lem_8, h_step_hyp_11026, -, -, -⟩ := C.size
  obtain ⟨hwt, hlead, -⟩ := C.ne_zero
  have hn : n + 2 ≤ s := by omega
  have hs1 : 2 * s + 1 ≤ G s := by
    have h1 := hG.2 s
    have h2 : (s + 2) ^ 2 ≤ (s + 2) ^ (s + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    nlinarith
  have it : ∀ {i j : ℕ}, i ≤ j → G^[i] s ≤ G^[j] s := fun h => hG.core_arithmetic_le_lem_2330 h le_rfl
  let E' : ArtinGaloisNs758 := ArtinGaloisNs758.mk L (Fin (n + 2)) (mvpolyPolyDef_1122 C) C.indep
  let polynomial_rings_lt_lem_158 : Option (Fin (n + 2)) → L := fun o => o.elim C.y (mvpolyPolyDef_1122 C)
  have h_lt_hyp_644 : C.F.eval₂ (aeval (mvpolyPolyDef_1122 C)).toRingHom C.y = 0 := (C.minimal C.F).mpr dvd_rfl
  have polynomial_rings_eq_lem_5492 : AlgOfSize (2 * s + 1) (mvpolyPolyDef_1122 C) C.y :=
    MatrixLinearNs158.polynomial_rings_prop_of_mvpoly_poly_lem_732 _ C.F C.monic h_step_hyp_11026 h_lt_hyp_644
  have hw0 : E'.ConvexMeasureNs1988 (G s) polynomial_rings_lt_lem_158 := by
    refine ⟨?_, ?_, ?_⟩
    · show Fintype.card (Fin (n + 2)) ≤ G s
      simp only [Fintype.card_fin]; omega
    · simp only [Fintype.card_option, Fintype.card_fin]; omega
    · rintro (_ | j)
      · exact artin_galois_prop_lem_3028 hs1 polynomial_rings_eq_lem_5492
      · exact artin_galois_prop_lem_3028 (by omega) (mvpoly_poly_ne_lem_8 (mvpolyPolyDef_1122 C) j)
  obtain ⟨z, h_step_hyp_12176, hz, h_mem_hyp_2074⟩ := h_step_hyp_31704 E' (G s) (Option (Fin (n + 2))) polynomial_rings_lt_lem_158 hw0
  let tot_deg_exists_of_mvpoly_poly_lem_8 : β × α × α → L := fun q => (C.lead : L) * schemesCurvesDef_318 ρ θ u (IsCardAbsSumLePred2 T w) q
  choose coreArithmeticDef_1170 h_step_hyp_51590 h_step_hyp_9348 h_step_hyp_176 using C.integral
  have h_mem_hyp_902 : ∀ x ∈ IntermediateField.adjoin (gen (mvpolyPolyDef_1122 C)) {C.y}, x ∈ gen polynomial_rings_lt_lem_158 := by
    intro x hx
    have hx' : x ∈ IntermediateField.adjoin ℚ (Set.range (mvpolyPolyDef_1122 C) ∪ {C.y}) := by
      rw [← IntermediateField.adjoin_adjoin_left ℚ (Set.range (mvpolyPolyDef_1122 C)) {C.y},
        IntermediateField.mem_restrictScalars]
      exact hx
    refine IntermediateField.adjoin_le_iff.mpr ?_ hx'
    rintro _ (⟨j, rfl⟩ | h1)
    · exact IntermediateField.subset_adjoin _ _ ⟨some j, rfl⟩
    · rw [Set.mem_singleton_iff.mp h1]
      exact IntermediateField.subset_adjoin _ _ ⟨none, rfl⟩
  have h_mem_hyp_4106 : ∀ q, tot_deg_exists_of_mvpoly_poly_lem_8 q ∈ gen polynomial_rings_lt_lem_158 := by
    intro q
    apply h_mem_hyp_902
    have hl := C.contDef_14.2
    exact mul_mem (natCast_mem _ _) (mul_mem (mul_mem (mul_mem (hl _) (hl _)) (pow_mem (hl _) _)) (hl _))
  have h_mem_hyp_590 : ∀ j, mvpolyPolyDef_1122 C j ∈ matrixLinearDef_1596 polynomial_rings_lt_lem_158 := fun j => Algebra.subset_adjoin ⟨some j, rfl⟩
  have hyR : C.y ∈ matrixLinearDef_1596 polynomial_rings_lt_lem_158 := Algebra.subset_adjoin ⟨none, rfl⟩
  have h_step_hyp_5522 : ∀ (W : Polynomial (MvPolynomial (Fin (n + 2)) ℤ)) (x : L), W.Monic →
      W.eval₂ (aeval (mvpolyPolyDef_1122 C)).toRingHom x = 0 → IsIntegral (matrixLinearDef_1596 polynomial_rings_lt_lem_158) x := by
    intro W x h_step_hyp_59764 hWx
    let φ : MvPolynomial (Fin (n + 2)) ℤ →+* matrixLinearDef_1596 polynomial_rings_lt_lem_158 :=
      (aeval fun j => (⟨mvpolyPolyDef_1122 C j, h_mem_hyp_590 j⟩ : matrixLinearDef_1596 polynomial_rings_lt_lem_158)).toRingHom
    have hφ : (algebraMap (matrixLinearDef_1596 polynomial_rings_lt_lem_158) L).comp φ = (aeval (mvpolyPolyDef_1122 C)).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro r; simp [φ]
      · intro i; simp [φ]
    refine ⟨W.map φ, h_step_hyp_59764.map φ, ?_⟩
    rw [Polynomial.eval₂_map, hφ]
    exact hWx
  let κ := (β × α × α) ⊕ Fin (G (G s))
  let x : κ → L := Sum.elim tot_deg_exists_of_mvpoly_poly_lem_8 z
  have hκ : Fintype.card κ ≤ G^[3] s := by
    simp only [κ, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    have ha : card α ≤ G^[0] s := by simp only [Function.iterate_zero, id]; omega
    have hb : card β ≤ G^[0] s := by simp only [Function.iterate_zero, id]; omega
    have h1 : card β * card α ≤ G^[1] s := hG.tensor_liouville_le_lem_8 hb ha
    have h2 : card β * card α * card α ≤ G^[2] s := hG.tensor_liouville_le_lem_8 h1 (hG.up ha (by norm_num))
    exact hG.log_le_lem_14 (by rw [← mul_assoc]; exact h2) le_rfl
  have h13 : G s ≤ G^[3] s := it (i := 1) (by norm_num)
  have h23 : G (G s) ≤ G^[3] s := it (i := 2) (by norm_num)
  have hx : ∀ l, x l ∈ gen (fun o : Option E'.τ => o.elim C.y E'.y) ∧
      IsIntegral (matrixLinearDef_1596 fun o : Option E'.τ => o.elim C.y E'.y) (x l) ∧ AlgOfSize (G^[3] s) E'.y (x l) := by
    rintro (q | i)
    · exact ⟨h_mem_hyp_4106 q, h_step_hyp_5522 _ _ (h_step_hyp_51590 q) (h_step_hyp_176 q), artin_galois_prop_lem_3028 ((by omega : 2 * s + 1 ≤ G s).trans h13)
        (MatrixLinearNs158.polynomial_rings_prop_of_mvpoly_poly_lem_732 _ _ (h_step_hyp_51590 q) (h_step_hyp_9348 q) (h_step_hyp_176 q))⟩
    · exact ⟨(hz i).1, (hz i).2, artin_galois_prop_lem_3028 h23 (h_step_hyp_12176.2.2 i)⟩
  obtain ⟨N, P, W, val_fld_4070, h_abs_le_hyp_192, h_discr_abs_lt_hyp, h_step_hyp_48220⟩ := h_step_hyp_52294 G hG hT' E' (G^[3] s) C.F C.y κ x
    (by show Fintype.card (Fin (n + 2)) ≤ _; rw [Fintype.card_fin]; exact hn.trans (hG.core_arithmetic_le_lem_262 3 s)) hκ
    C.monic (artin_galois_prop_of_mvpoly_poly_lem_438 (hG.core_arithmetic_le_lem_262 3 s) h_step_hyp_11026) C.minimal hx
  have h_step_hyp_8688 : G^[40] (G^[3] s) = G^[43] s := (Function.iterate_add_apply G 40 3 s).symm
  rw [h_step_hyp_8688] at h_abs_le_hyp_192 h_step_hyp_48220
  have hP1 : ∀ l, (P l).eval₂ (aeval (mvpolyPolyDef_1122 C)).toRingHom C.y = (N : L) *
      aeval (mvpolyPolyDef_1122 C) (C.F.resultant (Polynomial.derivative C.F) C.F.natDegree (C.F.natDegree - 1)) * x l :=
    fun l => (h_step_hyp_48220 l).2.2.2.1
  have val_fld_3716 : ∀ l, (W l).eval₂ (aeval (mvpolyPolyDef_1122 C)).toRingHom ((N : L) * x l) = 0 := fun l => (h_step_hyp_48220 l).2.2.2.2
  obtain ⟨h_step_hyp_60666, hdb⟩ := h_step_hyp_53560 (Fin (n + 2)) s C.wt C.F C.monic h_step_hyp_11026 C.homogeneous
  set matrix_linear_eq_lem_10600 := C.F.resultant (Polynomial.derivative C.F) C.F.natDegree (C.F.natDegree - 1) with h_step_hyp_10090
  let D : MvPolynomial (Fin (n + 2)) ℤ := MvPolynomial.C (N : ℤ) * matrix_linear_eq_lem_10600
  have hD0 : D ≠ 0 := mul_ne_zero (by rw [Ne, MvPolynomial.C_eq_zero]; exact_mod_cast val_fld_4070.ne') h_discr_abs_lt_hyp
  have h_tot_deg_hyp_4 : D.IsHomogeneous D.totalDegree := by
    have hh : D.IsHomogeneous (0 + C.F.natDegree * (C.F.natDegree - 1) * C.wt) :=
      (isHomogeneous_C _ _).mul h_step_hyp_60666
    rw [zero_add] at hh
    rw [hh.totalDegree hD0]
    exact hh
  have core_arithmetic_exists_lem_828 : C.F.natDegree ≠ 0 := by
    intro h0
    rw [Polynomial.eq_one_of_monic_natDegree_zero C.monic h0] at h_lt_hyp_644
    simp at h_lt_hyp_644
  have h_step_hyp_63082 : Polynomial.C D ∈ Ideal.span {C.F, Polynomial.derivative C.F} := by
    obtain ⟨p, q, -, -, hpq⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant C.F (Polynomial.derivative C.F)
      le_rfl (Polynomial.natDegree_derivative_le C.F) (Or.inl core_arithmetic_exists_lem_828)
    have hmem : Polynomial.C matrix_linear_eq_lem_10600 ∈ Ideal.span {C.F, Polynomial.derivative C.F} := by
      rw [h_step_hyp_10090, ← hpq]
      exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
        (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
    show Polynomial.C (MvPolynomial.C (N : ℤ) * matrix_linear_eq_lem_10600) ∈ _
    rw [Polynomial.C_mul]
    exact Ideal.mul_mem_left _ _ hmem
  have h_le_hyp_3044 : aeval (mvpolyPolyDef_1122 C) D = (N : L) * aeval (mvpolyPolyDef_1122 C) matrix_linear_eq_lem_10600 := by simp [D]
  have h_finrank_ne_zero_hyp_2 : aeval (mvpolyPolyDef_1122 C) D ≠ 0 := polynomial_rings_ne_zero_of_mvpoly_poly_lem_110 C.indep hD0
  let convexMeasureDef_768 : Fin (n + 2) ⊕ Option κ → Polynomial (MvPolynomial (Fin (n + 2)) ℤ) :=
    Sum.elim (fun j => Polynomial.C (D * X j))
      (fun o => o.elim (Polynomial.C D * Polynomial.X)
        (Sum.elim (fun q => P (Sum.inl q)) (fun i => Polynomial.C (MvPolynomial.C (N : ℤ)) * P (Sum.inr i))))
  let h_step_hyp_30360 : Fin (n + 2) ⊕ Option κ → Polynomial (MvPolynomial (Fin (n + 2)) ℤ) :=
    Sum.elim (fun j => Polynomial.X - Polynomial.C (X j)) (fun o => o.elim C.F (Sum.elim coreArithmeticDef_1170 (fun i => W (Sum.inr i))))
  let h_step_hyp_34596 : Fin (n + 2) ⊕ Option κ → L :=
    Sum.elim (mvpolyPolyDef_1122 C) (fun o => o.elim C.y (Sum.elim tot_deg_exists_of_mvpoly_poly_lem_8 (fun i => (N : L) * z i)))
  have h_step_hyp_15664 : ∀ k, abelianHeightsDef_36 C (convexMeasureDef_768 k) = aeval (mvpolyPolyDef_1122 C) D * h_step_hyp_34596 k := by
    rintro (j | _ | q | i)
    · simp [abelianHeightsDef_36, convexMeasureDef_768, h_step_hyp_34596]
    · simp [abelianHeightsDef_36, convexMeasureDef_768, h_step_hyp_34596]
    · change (P (Sum.inl q)).eval₂ (aeval (mvpolyPolyDef_1122 C)).toRingHom C.y = aeval (mvpolyPolyDef_1122 C) D * tot_deg_exists_of_mvpoly_poly_lem_8 q
      rw [hP1, h_le_hyp_3044]
      rfl
    · change (Polynomial.C (MvPolynomial.C (N : ℤ)) * P (Sum.inr i)).eval₂ (aeval (mvpolyPolyDef_1122 C)).toRingHom C.y =
        aeval (mvpolyPolyDef_1122 C) D * ((N : L) * z i)
      rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, hP1, h_le_hyp_3044]
      have hc : (aeval (mvpolyPolyDef_1122 C)).toRingHom (MvPolynomial.C (N : ℤ)) = (N : L) := by simp
      rw [hc]
      change (N : L) * ((N : L) * aeval (mvpolyPolyDef_1122 C) matrix_linear_eq_lem_10600 * z i) = (N : L) * aeval (mvpolyPolyDef_1122 C) matrix_linear_eq_lem_10600 * ((N : L) * z i)
      ring
  have hquot : ∀ k, abelianHeightsDef_36 C (convexMeasureDef_768 k) / aeval (mvpolyPolyDef_1122 C) D = h_step_hyp_34596 k := fun k => by
    rw [h_step_hyp_15664, mul_div_cancel_left₀ _ h_finrank_ne_zero_hyp_2]
  have mvpoly_poly_ideal_exists_lem_42 : ∀ {g : ℕ}, g ≤ G^[45] s → g ≤ G^[2000] s := fun h => h.trans (it (by norm_num))
  have h_le_hyp_4398 : Bounded2 (G^[43] s) (MvPolynomial.C (N : ℤ) : MvPolynomial (Fin (n + 2)) ℤ) :=
    mvpoly_poly_eq_lem_2534 _ (by rw [Int.natAbs_natCast]; exact h_abs_le_hyp_192.trans Nat.lt_two_pow_self.le)
  have h_dvd_hyp_98 : 8 * s ^ 2 ≤ G^[43] s := by
    have h1 : 8 ≤ G^[2] s := le_trans (by norm_num) (hG.core_arithmetic_le_lem_2840 s)
    have h2 : s ^ 2 ≤ G^[2] s := by
      rw [sq]; exact hG.up (hG.tensor_liouville_le_lem_8 (i := 0) le_rfl le_rfl) (by norm_num)
    exact hG.up (hG.tensor_liouville_le_lem_8 h1 h2) (by norm_num)
  have h_step_hyp_52604 : Bounded2 (G^[44] s) D :=
    polynomial_rings_prop_of_mvpoly_poly_lem_220 (hG.log_le_lem_14 le_rfl h_dvd_hyp_98) (matrix_linear_prop_of_mvpoly_poly_lem_318 h_le_hyp_4398 (polynomial_rings_prop_of_mvpoly_poly_lem_220 le_rfl hdb))
  have h_le_hyp_3664 : 1 ≤ G^[44] s := le_trans (by norm_num) (hG.up (hG.core_arithmetic_le_lem_2840 s) (by norm_num))
  have hgb : ∀ k, PolynomialRingsNs1488 (G^[45] s) (convexMeasureDef_768 k) ∧ PolynomialRingsNs1488 (G^[45] s) (h_step_hyp_30360 k) := by
    have h_le_hyp_5664 : G^[44] s ≤ G^[45] s := it (by norm_num)
    have h_eq_hyp_9418 : G^[43] s ≤ G^[45] s := it (by norm_num)
    rintro (j | _ | q | i)
    · refine ⟨mvpoly_poly_coeff_le_lem_94 (polynomial_rings_prop_of_mvpoly_poly_lem_220 (hG.log_le_lem_14 le_rfl h_le_hyp_3664) (matrix_linear_prop_of_mvpoly_poly_lem_318 h_step_hyp_52604 (MatrixLinearNs158.mvpoly_poly_inj_le_lem_8 j))),
        artin_galois_prop_of_mvpoly_poly_lem_438 (h_le_hyp_3664.trans h_le_hyp_5664) (mvpoly_poly_prop_lem_82 j)⟩
    · exact ⟨artin_galois_prop_of_mvpoly_poly_lem_438 h_le_hyp_5664 (poly_prop_of_mvpoly_lem_4 h_step_hyp_52604 h_le_hyp_3664),
        artin_galois_prop_of_mvpoly_poly_lem_438 ((hG.core_arithmetic_le_lem_262 45 s)) h_step_hyp_11026⟩
    · exact ⟨artin_galois_prop_of_mvpoly_poly_lem_438 h_eq_hyp_9418 (h_step_hyp_48220 _).1, artin_galois_prop_of_mvpoly_poly_lem_438 (hG.core_arithmetic_le_lem_262 45 s) (h_step_hyp_9348 q)⟩
    · exact ⟨artin_galois_prop_of_mvpoly_poly_lem_438 ((hG.log_le_lem_14 (i := 43) (b := s) le_rfl le_rfl).trans h_le_hyp_5664) (poly_prop_of_mvpoly_lem_14 h_le_hyp_4398 (h_step_hyp_48220 _).1),
        artin_galois_prop_of_mvpoly_poly_lem_438 h_eq_hyp_9418 (h_step_hyp_48220 _).2.1⟩
  let e := Fintype.equivFin (Fin (n + 2) ⊕ Option κ)
  let v' : Fin (Fintype.card (Fin (n + 2) ⊕ Option κ)) → L := fun k => h_step_hyp_34596 (e.symm k)
  have h_card_hyp_56 : Fintype.card (Fin (n + 2) ⊕ Option κ) ≤ G^[5] s := by
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_option]
    have h1 : n + 2 ≤ G^[4] s := hn.trans (hG.core_arithmetic_le_lem_262 4 s)
    have h2 : Fintype.card κ + 1 ≤ G^[4] s := hG.log_le_lem_14 hκ (le_trans (by omega) (hG.core_arithmetic_le_lem_262 3 s))
    exact hG.log_le_lem_14 h1 h2
  have h_step_hyp_17798 : ∀ i, AlgOfSize (G^[45] s) E'.y ((N : L) * z i) := by
    intro i
    have h_step_hyp_28878 : AlgOfSize (G^[43] s) E'.y (z i) := artin_galois_prop_lem_3028 (h23.trans (it (by norm_num))) (h_step_hyp_12176.2.2 i)
    have hc := (h_mem_hyp_2498 E' (G^[43] s) _ _ h_step_hyp_28878 h_step_hyp_28878).2.2.2.2.2 (N : ℤ)
      (by rw [Int.natAbs_natCast]; exact h_abs_le_hyp_192.trans Nat.lt_two_pow_self.le)
    have h_eq_hyp_3602 := artin_galois_prop_lem_3028 (hG.core_arithmetic_le_lem_36 _).le h_step_hyp_28878
    have hm := (h_mem_hyp_2498 E' (G (G^[43] s)) _ _ hc h_eq_hyp_3602).2.1
    rw [Int.cast_natCast] at hm
    refine artin_galois_prop_lem_3028 ?_ hm
    rw [← Function.iterate_succ_apply' G 43 s, ← Function.iterate_succ_apply' G 44 s]
  have matrix_linear_le_lem_2438 : E'.ConvexMeasureNs1988 (G^[45] s) v' := by
    refine ⟨?_, ?_, ?_⟩
    · show Fintype.card (Fin (n + 2)) ≤ _
      rw [Fintype.card_fin]; exact hn.trans (hG.core_arithmetic_le_lem_262 45 s)
    · rw [Fintype.card_fin]; exact h_card_hyp_56.trans (it (by norm_num))
    · intro k
      show AlgOfSize _ (mvpolyPolyDef_1122 C) (h_step_hyp_34596 (e.symm k))
      generalize e.symm k = m
      have h2s : 2 * s + 1 ≤ G^[45] s := hs1.trans (it (i := 1) (by norm_num))
      rcases m with j | _ | q | i
      · exact artin_galois_prop_lem_3028 (by omega) (mvpoly_poly_ne_lem_8 (mvpolyPolyDef_1122 C) j)
      · exact artin_galois_prop_lem_3028 h2s polynomial_rings_eq_lem_5492
      · exact artin_galois_prop_lem_3028 h2s (MatrixLinearNs158.polynomial_rings_prop_of_mvpoly_poly_lem_732 _ _ (h_step_hyp_51590 q) (h_step_hyp_9348 q) (h_step_hyp_176 q))
      · exact h_step_hyp_17798 i
  obtain ⟨f, hf, hgen⟩ := core_arithmetic_eq_lem_21646 E' (G^[45] s) _ v' matrix_linear_le_lem_2438
  let rel : ℕ → MvPolynomial (Fin (Fintype.card (Fin (n + 2) ⊕ Option κ))) ℤ := fun i =>
    if h : i < G (G^[45] s) then f ⟨i, h⟩ else 0
  have h_step_hyp_39006 : G (G^[45] s) ≤ G^[2000] s := (hG.abelian_heights_le_lem_2 le_rfl).trans (it (by norm_num))
  have h_eq_hyp_9734 : (fun k => abelianHeightsDef_36 C (convexMeasureDef_768 (e.symm k)) / aeval (mvpolyPolyDef_1122 C) D) = v' := funext fun k => hquot _
  have h_mem_hyp_1746 : ∀ l, polynomial_rings_lt_lem_158 l ∈ matrixLinearDef_1596 v' := by
    rintro (_ | j)
    · exact Algebra.subset_adjoin ⟨e (Sum.inr none), by simp [v', h_step_hyp_34596, polynomial_rings_lt_lem_158]⟩
    · exact Algebra.subset_adjoin ⟨e (Sum.inl j), by simp [v', h_step_hyp_34596, polynomial_rings_lt_lem_158]⟩
  have h_mem_hyp_2982 : ∀ k, v' k ∈ gen polynomial_rings_lt_lem_158 ∧ IsIntegral (matrixLinearDef_1596 polynomial_rings_lt_lem_158) (v' k) := by
    intro k
    show h_step_hyp_34596 (e.symm k) ∈ gen polynomial_rings_lt_lem_158 ∧ IsIntegral (matrixLinearDef_1596 polynomial_rings_lt_lem_158) (h_step_hyp_34596 (e.symm k))
    generalize e.symm k = m
    rcases m with j | _ | q | i
    · exact ⟨IntermediateField.subset_adjoin _ _ ⟨some j, rfl⟩,
        isIntegral_algebraMap (x := (⟨mvpolyPolyDef_1122 C j, h_mem_hyp_590 j⟩ : matrixLinearDef_1596 polynomial_rings_lt_lem_158))⟩
    · exact ⟨IntermediateField.subset_adjoin _ _ ⟨none, rfl⟩, isIntegral_algebraMap (x := (⟨C.y, hyR⟩ : matrixLinearDef_1596 polynomial_rings_lt_lem_158))⟩
    · exact ⟨h_mem_hyp_4106 q, h_step_hyp_5522 _ _ (h_step_hyp_51590 q) (h_step_hyp_176 q)⟩
    · refine ⟨mul_mem (natCast_mem _ N) (hz i).1, ?_⟩
      have h := (isIntegral_algebraMap (R := matrixLinearDef_1596 polynomial_rings_lt_lem_158) (A := L) (x := (N : matrixLinearDef_1596 polynomial_rings_lt_lem_158))).mul (hz i).2
      simpa [h_step_hyp_34596] using h
  have hclosed : ∀ y ∈ gen polynomial_rings_lt_lem_158, IsIntegral (matrixLinearDef_1596 polynomial_rings_lt_lem_158) y → y ∈ matrixLinearDef_1596 v' := by
    intro y hy hi
    have hle : matrixLinearDef_1596 polynomial_rings_lt_lem_158 ≤ matrixLinearDef_1596 v' := Algebra.adjoin_le (Set.range_subset_iff.mpr h_mem_hyp_1746)
    have hN' : (N : L) ≠ 0 := by exact_mod_cast val_fld_4070.ne'
    have witt_subspace_prop_lem_538 : ∀ i, z i ∈ matrixLinearDef_1596 v' := by
      intro i
      have h1 : (N : L) * z i ∈ matrixLinearDef_1596 v' :=
        Algebra.subset_adjoin ⟨e (Sum.inr (some (Sum.inr i))), by simp [v', h_step_hyp_34596]⟩
      have h2 : z i = ((N : ℚ)⁻¹ : ℚ) • ((N : L) * z i) := by
        rw [Rat.smul_def]; push_cast; field_simp
      rw [h2]
      exact Subalgebra.smul_mem _ h1 _
    have hmem := h_mem_hyp_2074 y hy hi
    clear hy hi
    induction hmem using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨i, rfl⟩ := ha
      exact witt_subspace_prop_lem_538 i
    | zero => exact zero_mem _
    | add a b _ _ ha hb => exact add_mem ha hb
    | smul r a _ ha =>
      rw [Algebra.smul_def]
      exact mul_mem (hle r.2) ha
  refine ⟨D, Fintype.card (Fin (n + 2) ⊕ Option κ), fun k => convexMeasureDef_768 (e.symm k), fun k => h_step_hyp_30360 (e.symm k),
    fun j => e (Sum.inl j), fun q => e (Sum.inr (some (Sum.inl q))), rel,
    ⟨polynomial_rings_prop_of_mvpoly_poly_lem_220 (hG.up le_rfl (by norm_num : 44 ≤ 2000)) h_step_hyp_52604, mvpoly_poly_ideal_exists_lem_42 (h_card_hyp_56.trans (it (by norm_num))),
      fun k => ⟨artin_galois_prop_of_mvpoly_poly_lem_438 (mvpoly_poly_ideal_exists_lem_42 le_rfl) (hgb _).1, artin_galois_prop_of_mvpoly_poly_lem_438 (mvpoly_poly_ideal_exists_lem_42 le_rfl) (hgb _).2⟩,
      fun i => ?_, fun i hi => ?_⟩, hD0, h_tot_deg_hyp_4, h_step_hyp_63082, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    by_cases h : i < G (G^[45] s)
    · simp only [rel, dif_pos h]
      exact polynomial_rings_prop_of_mvpoly_poly_lem_220 h_step_hyp_39006 (hf _).2
    · simp only [rel, dif_neg h]
      exact MatrixLinearNs158.mvpoly_poly_le_lem_90 _
  · simp only [rel, dif_neg (by omega : ¬ i < G (G^[45] s))]
  ·
    intro k
    show (h_step_hyp_30360 (e.symm k)).Monic
    generalize e.symm k = m
    rcases m with j | _ | q | i
    · exact Polynomial.monic_X_sub_C _
    · exact C.monic
    · exact h_step_hyp_51590 q
    · exact (h_step_hyp_48220 _).2.2.1
  · intro j
    simp only [Equiv.symm_apply_apply]
    exact h_step_hyp_15664 (Sum.inl j)
  · intro q
    simp only [Equiv.symm_apply_apply]
    exact h_step_hyp_15664 (Sum.inr (some (Sum.inl q)))
  ·
    intro k
    show (h_step_hyp_30360 (e.symm k)).eval₂ (aeval (mvpolyPolyDef_1122 C)).toRingHom (abelianHeightsDef_36 C (convexMeasureDef_768 (e.symm k)) / aeval (mvpolyPolyDef_1122 C) D) = 0
    rw [hquot]
    generalize e.symm k = m
    rcases m with j | _ | q | i
    · change (Polynomial.X - Polynomial.C (MvPolynomial.X j) : Polynomial (MvPolynomial (Fin (n + 2)) ℤ)).eval₂ (aeval (mvpolyPolyDef_1122 C)).toRingHom (mvpolyPolyDef_1122 C j) = 0
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C]
      simp
    · exact h_lt_hyp_644
    · exact h_step_hyp_176 q
    · exact val_fld_3716 (Sum.inr i)
  · rw [h_eq_hyp_9734, artin_galois_prop_of_mvpoly_poly_lem_168 v' f (fun j => (hf j).1) hgen]
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      exact Ideal.subset_span ⟨j.1, by simp only [rel, dif_pos j.2]⟩
    · rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      by_cases h : i < G (G^[45] s)
      · simp only [rel, dif_pos h]
        exact Ideal.subset_span ⟨_, rfl⟩
      · simp only [rel, dif_neg h, map_zero]
        exact zero_mem _
  · rw [h_eq_hyp_9734]
    exact h_step_hyp_9172 L (Option (Fin (n + 2))) _ polynomial_rings_lt_lem_158 v' h_mem_hyp_1746 h_mem_hyp_2982 hclosed

end Arithmetic2.AbelianHeights.MatrixLinearNs2836.PolynomialRingsBezoutNs2.ArtinGaloisNs54
