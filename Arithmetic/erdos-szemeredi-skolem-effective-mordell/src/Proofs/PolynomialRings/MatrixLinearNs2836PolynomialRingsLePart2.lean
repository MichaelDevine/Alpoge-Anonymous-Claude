module
public import Proofs.PolynomialRings.PolynomialRingsNs1904PolynomialRingsLe
public import Proofs.PolynomialRings.PolynomialRingsNs424PolynomialRingsMem

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.MatrixLinearNs2836

open MvPolynomial Arithmetic2.V.EffectiveForm Arithmetic2.ArtinGaloisNs1256 Arithmetic2.MatrixLinearNs88 Arithmetic2.PolynomialRingsNs260 Arithmetic2.AbelianHeights Arithmetic2.AbelianHeights.PolynomialRingsNs1904 Fintype
open scoped Nat

namespace PolynomialRingsNs424

variable {g M : ℕ}

private theorem polynomial_rings_le_lem_1586 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (b : ℕ) : b + 2 ≤ G b :=
  (Nat.le_self_pow (by omega) _).trans (hG.2 b)

private theorem abs_le_lem_1902 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (k b : ℕ) : b ≤ G^[k] b := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans ((Nat.le_add_right _ 2).trans (polynomial_rings_le_lem_1586 hG _))

private theorem polynomial_rings_le_lem_1630 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {i j : ℕ} (h : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [add_comm, Function.iterate_add_apply]
  exact abs_le_lem_1902 hG k _

private theorem abs_le_lem_204 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {r a : ℕ} (h : r ≤ a) : r * a ≤ G a :=
  calc r * a ≤ (a + 2) ^ 2 := by nlinarith
    _ ≤ (a + 2) ^ (a + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G a := hG.2 a

private theorem polynomial_rings_le_lem_1486 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {s n : ℕ} (h : s ≤ n) : s ^ n ≤ G n :=
  calc s ^ n ≤ (n + 2) ^ n := Nat.pow_le_pow_left (by omega) n
    _ ≤ (n + 2) ^ (n + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G n := hG.2 n

private theorem abs_le_lem_2372 (a r : ℕ) : a ! ^ r ∣ (r * a)! := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, Nat.succ_mul]
    exact (mul_dvd_mul_right ih _).trans (Nat.factorial_mul_factorial_dvd_factorial_add _ _)

private theorem mvpoly_poly_ideal_le_lem_36 : card (CoreArithmeticNs3768 g M) ≤ card (Frame g M) := by
  classical
  simp only [Frame, Fintype.card_fun, Fintype.card_option]
  exact Nat.le_self_pow (by omega) _

private theorem ideal_eq_of_mvpoly_poly_lem_90 {σ : Type} (I : Ideal (MvPolynomial σ ℤ)) (F : MvPolynomial σ ℤ) :
    aeval (fun l => Ideal.Quotient.mk I (X l)) F = Ideal.Quotient.mk I F := by
  have h : (aeval (fun l => Ideal.Quotient.mk I (X l)) : MvPolynomial σ ℤ →ₐ[ℤ] _) = Ideal.Quotient.mkₐ ℤ I :=
    MvPolynomial.algHom_ext fun l => by rw [aeval_X]; rfl
  exact DFunLike.congr_fun h F


end PolynomialRingsNs424

open PolynomialRingsNs424

public theorem polynomial_rings_eq_lem_5816 : PolynomialRingsNs424 := by
  classical
  intro G G' hGG' hA hV g M s T R U hL hs hR hU
  have hG : CoreArithmeticNs3170 G := hGG'.1
  obtain ⟨-, hM, h4, -, ht, -⟩ := id hL
  have h2 : 2 ∣ M := dvd_trans (by norm_num) h4
  have hsucc : ∀ i, G^[i + 1] s = G (G^[i] s) := fun i => Function.iterate_succ_apply' G i s
  have hle' : ∀ i ≤ 99, G^[i] s ≤ G' s := fun i hi => (polynomial_rings_le_lem_1630 hG hi s).trans (hGG'.2 s)
  have h_step_hyp_24042 := hs.level
  set N := (G^[25] s)!
  have val_fld_4070 : 0 < N := Nat.factorial_pos _
  have hsG : s + 2 ≤ G^[25] s :=
    (polynomial_rings_le_lem_1586 hG s).trans (by simpa using polynomial_rings_le_lem_1630 hG (show 1 ≤ 25 by norm_num) s)
  have hN2 : 2 * T.N₀ ∣ N := by
    have h1 : 2 * T.N₀ ∣ s ! * 2 ! := by
      rw [mul_comm]
      exact mul_dvd_mul hs.matrix_linear_le_lem_2140.2.2.2.2 (by simp [Nat.factorial])
    exact h1.trans ((Nat.factorial_mul_factorial_dvd_factorial_add s 2).trans (Nat.factorial_dvd_factorial hsG))
  have hN₀ : T.N₀ ∣ N := dvd_trans (dvd_mul_left _ _) hN2
  have h_tot_deg_le_hyp_6 : (G^[10] s)! ∣ N := Nat.factorial_dvd_factorial (polynomial_rings_le_lem_1630 hG (by norm_num) s)
  have h_dvd_hyp_80 : (G^[25] s)! ∣ N := dvd_rfl
  have h_le_hyp_2026 : T.c ∣ N := Nat.dvd_factorial T.artin_galois_lt_lem_414 (hs.matrix_linear_le_lem_2140.1.trans (by omega))
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : ∀ k, IsWittSubspaceEqPred300 (T.WittSubspaceStruct212 N k) (coreArithmeticDef_2682 (g := g) M) :=
    fun k => polynomial_rings_prop_lem_1140 hG hA hL hs val_fld_4070 h_tot_deg_le_hyp_6 k
  obtain ⟨σ, h_step_hyp_11542, h_step_hyp_17474, h_step_hyp_59584⟩ := core_arithmetic_lt_of_matrix_lem g
  choose B h_step_hyp_11584 h_step_hyp_9136 using fun k => T.witt_subspace_eq_lem_3552 val_fld_4070 hN2 k
  have B' := fun k => (T.witt_subspace_nonempty_lem_6 val_fld_4070 hN2 k).some
  choose P h_eq_hyp_4996 hPc h_step_hyp_25710 h_step_hyp_1450 using fun k => (B k).deriv_eq_lem_824 hM h2
  choose P' h_coeff_hyp_86 h_coeff_hyp_16 h_step_hyp_4490 h_step_hyp_54500 using fun k => (B' k).deriv_eq_lem_824 hM h2
  have h_step_hyp_30618 := fun k => T.matrix_linear_prop_of_deriv_lem_6 hM h2 ht val_fld_4070 hN2 k (P' k) (h_coeff_hyp_86 k)
  let c₀ : CoreArithmeticNs3768 g M := (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)
  let _ : LinearOrder (CoreArithmeticNs3768 g M) :=
    LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  have hsum : ∀ r : T.cone.MvpolyPolyStruct298, ∃ (D : ℕ) (c : ℕ → T.cone.MvpolyPolyStruct298),
      (∀ d, σ (algebraMap _ (CoreArithmeticStruct348 g) (c d)) = 2 ^ d * algebraMap _ (CoreArithmeticStruct348 g) (c d)) ∧
        r = ∑ d ∈ Finset.range D, c d := by
    intro r
    obtain ⟨G, rfl⟩ := Ideal.Quotient.mk_surjective r
    obtain ⟨D, hD⟩ := sum_mem_of_mvpoly_poly_lem_44 T.cone.mvpolyPolyIdealDef G
    refine ⟨D, fun d => T.cone.zmodDef_152 (weightedHomogeneousComponent T.cone.mvpolyPolyIdealDef d G),
      fun d => T.witt_subspace_eq_of_mvpoly_poly_lem_126 h_step_hyp_59584 (weightedHomogeneousComponent_isWeightedHomogeneous _ _), ?_⟩
    conv_lhs => rw [hD]
    exact map_sum _ _ _
  have h_mem_hyp_2074 : ∀ k, Ideal.span (Set.range fun a : T.cone.θ =>
      algebraMap T.cone.MvpolyPolyStruct298 (T.WittSubspaceStruct212 N k) (T.cone.zmodDef_152 (X (.inl a)))) = ⊤ := by
    intro k
    refine eq_top_iff.2 ((B k).ideal_abs_eq_fld c₀ ▸ Ideal.span_mono ?_)
    rintro _ ⟨a, -, rfl⟩
    exact ⟨T.val_fld_4770.symm a, (h_step_hyp_9136 k a).symm⟩
  let w : T.cone.θ ⊕ T.cone.η → T.cone.MvpolyPolyStruct298 := fun l => T.cone.zmodDef_152 (X l)
  have h_step_hyp_40286 : ∀ F, aeval w F = T.cone.zmodDef_152 F := ideal_eq_of_mvpoly_poly_lem_90 T.cone.I
  have hw : Function.Surjective (aeval w : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ →ₐ[ℤ] T.cone.MvpolyPolyStruct298) :=
    fun r => by
      obtain ⟨F, rfl⟩ := Ideal.Quotient.mk_surjective r
      exact ⟨F, h_step_hyp_40286 F⟩
  have log_height_finrank_log_le_lem_8 : WittSubspaceStruct272 s (Sum.elim (fun l => algebraMap T.cone.MvpolyPolyStruct298 (CoreArithmeticStruct348 g) (w l))
      (coreArithmeticDef_2682 (g := g) M)) := hs.sized
  have hκ : card (Fin T.r) ≤ s := by
    rw [Fintype.card_fin]
    exact hs.matrix_linear_le_lem_2140.2.1
  have hH : ∀ k, Bounded2 s (T.ch k) := hs.forms.2.2.1
  have h_ne_zero_hyp_280 : ∀ k, aeval w (T.ch k) ≠ 0 := fun k h =>
    T.prop_fld_1976 k (Ideal.Quotient.eq_zero_iff_mem.1 ((h_step_hyp_40286 _).symm.trans h))
  have h_eq_hyp_8532 : ∀ m k, T.mvpolyPolyDerivDef_4 m k = (m : T.cone.MvpolyPolyStruct298) * aeval w (T.ch k) := fun m k => by
    rw [h_step_hyp_40286]
    show Ideal.Quotient.mk T.cone.I (C (m : ℤ) * T.ch k) = _
    rw [map_mul, map_natCast C, map_natCast]
  have hD : ∀ k, T.mvpolyPolyDerivDef_4 N k = (N : T.cone.MvpolyPolyStruct298) * aeval w (T.ch k) := h_eq_hyp_8532 N
  have h_mem_hyp_1406 := fun k => polynomial_rings_prop_of_mvpoly_poly_lem_114 T.mvpoly_poly_inj_eq_lem w hw (coreArithmeticDef_2682 (g := g) M)
    (core_arithmetic_ne_zero_lem_476 M) hG hA log_height_finrank_log_le_lem_8 hκ T.ch hH h_ne_zero_hyp_280 val_fld_4070 h_tot_deg_le_hyp_6 (T.mvpolyPolyDerivDef_4 N) hD hV
    (fun k => (B k).polynomial_rings_prop_lem_336) polynomial_rings_eq_of_mvpoly_poly_lem_560 k
  have h_step_hyp_30736 : ∀ k, IsNoetherianRing (T.WittSubspaceStruct212 N k) := fun k => by
    have := T.witt_subspace_prop_lem_98 val_fld_4070 k
    exact IsLocalization.isNoetherianRing (Submonoid.powers (T.mvpolyPolyDerivDef_4 N k)) _ inferInstance
  have h_step_hyp_27034 := fun k m (hm : G^[20] s ≤ m) =>
    haveI := h_step_hyp_30736 k
    matrix_linear_prop_lem_362 (core_arithmetic_ne_zero_lem_476 M) (B k).polynomial_rings_prop_lem_336 (polynomial_rings_eq_of_mvpoly_poly_lem_560 k)
      fun B' _ _ => h_mem_hyp_1406 k B' 0 m hm
  have : IsDomain T.cone.MvpolyPolyStruct298 := Function.Injective.isDomain _ T.mvpoly_poly_inj_eq_lem
  have hpos := finrank_lt_of_inj_lem T.mvpoly_poly_inj_eq_lem c₀ (core_arithmetic_ne_zero_lem_476 M c₀) (G^[20] s)
  have hr := fun k => (finrank_eq_of_inj_lem (y := coreArithmeticDef_2682 (g := g) M) (m := G^[20] s)
    T.mvpoly_poly_inj_eq_lem (T.witt_subspace_ne_zero_lem_2 val_fld_4070 k)).trans (Nat.sub_add_cancel (Nat.succ_le_of_lt hpos)).symm
  have hcard : card (CoreArithmeticNs3768 g M) ≤ s := mvpoly_poly_ideal_le_lem_36.trans (by omega)
  have hrank : Module.finrank T.cone.MvpolyPolyStruct298 (abs_exists_lem_108 T.cone.MvpolyPolyStruct298 (coreArithmeticDef_2682 (g := g) M) (G^[20] s)) - 1
      ≤ G' s := by
    have h1 := finrank_card_le_lem_56 (B := T.cone.MvpolyPolyStruct298) (coreArithmeticDef_2682 (g := g) M) (G^[20] s)
    have h2 : card (CoreArithmeticNs3768 g M) ^ G^[20] s ≤ G^[21] s := by
      rw [hsucc 20]
      exact (Nat.pow_le_pow_left hcard _).trans (polynomial_rings_le_lem_1486 hG (abs_le_lem_1902 hG 20 s))
    have h3 := hle' 21 (by norm_num)
    omega
  have hwt : ∀ l, T.cone.mvpolyPolyIdealDef l ≤ s := fun l => by
    cases l with
    | inl a =>
      show 1 ≤ s
      omega
    | inr y => exact hs.weight y
  have hgr : ∀ F : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ, aeval w F = 0 →
      ∀ d, aeval w (weightedHomogeneousComponent T.cone.mvpolyPolyIdealDef d F) = 0 := fun F hF d => by
    rw [h_step_hyp_40286] at hF ⊢
    exact Ideal.Quotient.eq_zero_iff_mem.2 (T.cone.IsMatrixLinearIffPred80 F (Ideal.Quotient.eq_zero_iff_mem.1 hF) d)
  have h_le_hyp_11598 : G^[20] s + 2 ≤ G^[21] s := by
    rw [hsucc 20]
    exact polynomial_rings_le_lem_1586 hG _
  obtain ⟨L, d, V, l, h_le_hyp_1048, hds, h_step_hyp_15584, h_le_hyp_14946, hls⟩ := witt_subspace_prop_of_mvpoly_poly_lem_152 T.mvpoly_poly_inj_eq_lem w hw
    (coreArithmeticDef_2682 (g := g) M) (core_arithmetic_ne_zero_lem_476 M) hG hA log_height_finrank_log_le_lem_8 hκ T.ch hH h_ne_zero_hyp_280 val_fld_4070 h_dvd_hyp_80 (T.mvpolyPolyDerivDef_4 N) hD
    T.cone.mvpolyPolyIdealDef hwt hgr σ (fun l => T.witt_subspace_eq_of_mvpoly_poly_lem_126 h_step_hyp_59584 (isWeightedHomogeneous_X ℤ T.cone.mvpolyPolyIdealDef l)) (h_step_hyp_11542 M)
    (t := Sum.inl) (fun _ => rfl) h_mem_hyp_2074 (G^[20] s + 2) h_le_hyp_11598 (fun k => h_step_hyp_27034 k (G^[20] s + 2) (by omega))
  have h21 : G^[20] s ≤ G^[21] s := polynomial_rings_le_lem_1630 hG (by norm_num) s
  choose schemes_curves_prop_lem_1272 h_step_hyp_34124 h_step_hyp_52214 h_step_hyp_23802 using fun k => matrix_linear_prop_of_mvpoly_poly_lem_34 T.mvpoly_poly_inj_eq_lem w hw
    (coreArithmeticDef_2682 (g := g) M) (core_arithmetic_ne_zero_lem_476 M) hG hA log_height_finrank_log_le_lem_8 hκ T.ch hH h_ne_zero_hyp_280 val_fld_4070 h_tot_deg_le_hyp_6 (T.mvpolyPolyDerivDef_4 N) hD dvd_rfl k
    (by omega) hcard (P k) (P' k) (fun j f => by rw [h_coeff_hyp_86, h_eq_hyp_4996]) (by rw [h_coeff_hyp_16, hPc]) (by rw [h_step_hyp_4490, h_step_hyp_25710]) c₀ ((h_step_hyp_30618 k).2 c₀)
    (h_step_hyp_30618 k).1 (B' k).polynomial_rings_prop_lem_336 (fun _ h_step_hyp_60104 => (B' k).polynomial_rings_prop_of_ideal_lem_24 hM c₀ h_step_hyp_60104.ne_top) (h_mem_hyp_1406 k)
    (h_step_hyp_27034 k _ le_rfl) (hr k) (l k) V h_le_hyp_1048 (fun j γ => (h_step_hyp_15584 j γ).1) (h_le_hyp_14946 k) (hls k) fun E j β => by
      obtain ⟨C, e, m', hC, he, hm0, h_finrank_le_hyp_74, h_zmod_eq_hyp_14⟩ := polynomial_rings_prop_lem_1344 hG hA hL hs val_fld_4070 h_tot_deg_le_hyp_6 k (P k)
        (h_eq_hyp_4996 k) (hPc k) (h_step_hyp_25710 k) c₀ (G^[20] s) h21 E j β
      refine ⟨C, e, m', hC, he, hm0, h_finrank_le_hyp_74, ?_⟩
      refine (congrArg (fun x : T.cone.MvpolyPolyStruct298 => algebraMap T.cone.MvpolyPolyStruct298 (CoreArithmeticStruct348 g) x ^ e *
        (coreArithmeticDef_2682 M c₀ ^ (G^[20] s + 2) * (P k).field E j (prodDef_62 (coreArithmeticDef_2682 (g := g) M) β /
          coreArithmeticDef_2682 M c₀ ^ G^[20] s))) (h_eq_hyp_8532 m' k).symm).trans (h_zmod_eq_hyp_14.trans (Finset.sum_congr rfl fun γ _ => ?_))
      exact congrArg (fun x : T.cone.MvpolyPolyStruct298 => algebraMap T.cone.MvpolyPolyStruct298 (CoreArithmeticStruct348 g) x *
        prodDef_62 (coreArithmeticDef_2682 (g := g) M) γ) (h_step_hyp_40286 (C γ)).symm
  have h_prod_dvd_hyp : ∏ k, schemes_curves_prop_lem_1272 k ∣ (G' s)! := by
    refine (Finset.prod_dvd_prod_of_dvd _ _ fun k _ => h_step_hyp_52214 k).trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    refine (abs_le_lem_2372 _ _).trans (Nat.factorial_dvd_factorial ?_)
    have h1 : T.r ≤ G^[60] s := hs.matrix_linear_le_lem_2140.2.1.trans (abs_le_lem_1902 hG 60 s)
    have h2 := hle' 61 (by norm_num)
    rw [hsucc 60] at h2
    exact (abs_le_lem_204 hG h1).trans h2
  let F : MatrixLinearNs1642 T.cone.MvpolyPolyStruct298 (CoreArithmeticStruct348 g) g :=
    { val_fld_466 := CoreArithmeticNs3768 g M
      val_fld_2828 := CoreArithmeticNs3768 g M
      Open := Fin T.r
      PolynomialRingsNs232 := Fin L
      Frame := {f : T.cone.Φ // T.cone.W f ∉ T.cone.I}
      Member := matrixDef_596 g
      injective := T.mvpoly_poly_inj_eq_lem
      scale := σ
      exists_sum := hsum
      coord := coreArithmeticDef_2682 M
      witt_subspace_ne_zero_lem_272 := core_arithmetic_ne_zero_lem_476 M
      prop_fld_604 := h_step_hyp_11542 M
      origin := c₀
      den := T.mvpolyPolyDerivDef_4 N
      den_ne_zero := T.witt_subspace_ne_zero_lem_2 val_fld_4070
      prop_fld_80 := fun k => ⟨4 ^ g, T.witt_subspace_eq_of_mvpoly_poly_lem_126 h_step_hyp_59584 (by
        simpa using (isWeightedHomogeneous_C T.cone.mvpolyPolyIdealDef (N : ℤ)).mul (T.weighted_homog_fld k))⟩
      deriv := fun j => Derivation.polynomialRingsDef_712 (coreArithmeticDef_2636 j) (T.polynomial_rings_eq_zero_lem_66 j)
      val_fld_3646 := coreArithmeticDef_194 M
      volume := coreArithmeticDef_1162 g T.c
      minor := fun E => T.cone.zmodDef_152 (T.D E)
      val_fld_4926 := 1
      val_fld_3212 := 2
      deriv_eq_fld_2 := h_step_hyp_17474
      prop_fld_432 := fun e j => h_step_hyp_59584 1 _ (polynomial_rings_prop_lem_512 M e j)
      prop_fld_422 := by
        rw [coreArithmeticDef_1162, map_mul, map_natCast, h_step_hyp_59584 2 _ ideal_exists_lem_62]
        ring
      prop_fld_930 := P
      deriv_eq_fld_4 := h_eq_hyp_4996
      prop_fld_1650 := hPc
      prop_fld_1182 := h_step_hyp_25710
      prop_fld_1278 := fun k E => by rw [h_step_hyp_1450]; exact h_step_hyp_11584 k E
      smooth := polynomial_rings_eq_of_mvpoly_poly_lem_560
      faithful := fun k a => SchemesCurvesNs168.polynomial_rings_prop_of_deriv_inj_lem Subtype.val_injective (P k) (P' k)
        (fun j f => by rw [h_coeff_hyp_86, h_eq_hyp_4996]) a (polynomial_rings_eq_of_mvpoly_poly_lem_560 k a) ((h_step_hyp_30618 k).2 a)
      IsMatrixLinearIffPred80 := fun k => (B k).polynomial_rings_prop_lem_336
      order := G^[20] s
      polynomial_rings_le_lem_78 := h_mem_hyp_1406
      rank := Module.finrank T.cone.MvpolyPolyStruct298 (abs_exists_lem_108 T.cone.MvpolyPolyStruct298 (coreArithmeticDef_2682 (g := g) M) (G^[20] s)) - 1
      projective := fun k => h_step_hyp_27034 k _ le_rfl
      finrank_eq := hr
      mvpolyPolyDef_66 := fun j γ => T.cone.zmodDef_152 (V j γ)
      coreArithmeticDef_1082 := d
      prop_fld_286 := fun j γ => T.witt_subspace_eq_of_mvpoly_poly_lem_126 h_step_hyp_59584 (h_step_hyp_15584 j γ).2
      form := l
      prop_fld_1378 := fun k j γ => (h_le_hyp_14946 k j γ).trans (congrArg _ (h_step_hyp_40286 _))
      sum_exists_fld := hls
      schemes_curves_prop_lem_1272 := ∏ k, schemes_curves_prop_lem_1272 k
      independent := fun k A _ x hx => h_step_hyp_23802 k A x fun h0 => hx (by
        rw [Nat.cast_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ k) h0)
      exists_point := fun k _ _ x => (B k).matrix_linear_eq_lem_11130 hM c₀ x
      frame := fun f i => T.cone.zmodDef_152 (X (.inl (T.val_fld_4770.symm (T.val_fld_2292 f.1 i))))
      jacobian := fun f => T.cone.zmodDef_152 (T.cone.W f.1)
      val_fld_3806 := abelianHeightsDef_282 g
      prop_fld_1590 := fun f i => by
        have h := T.witt_subspace_eq_of_mvpoly_poly_lem_126 h_step_hyp_59584 (isWeightedHomogeneous_X ℤ T.cone.mvpolyPolyIdealDef (Sum.inl (T.val_fld_4770.symm (T.val_fld_2292 f.1 i))))
        rwa [show T.cone.mvpolyPolyIdealDef (Sum.inl (T.val_fld_4770.symm (T.val_fld_2292 f.1 i))) = 1 from rfl, pow_one] at h
      prop_fld_1430 := fun f => by
        have h := T.witt_subspace_eq_of_mvpoly_poly_lem_126 h_step_hyp_59584 (T.cone.weighted_homog_eq_fld f.1)
        rwa [T.k₁_eq] at h
      val_fld_5350 := fun k => T.witt_subspace_prop_lem_692 val_fld_4070 hN₀ k
      schemesCurvesDef_726 := fun k f => Classical.choice (T.witt_subspace_eq_lem_2898 val_fld_4070 hN₀ k f.2) }
  refine ⟨N, F, Subtype.val, hN₀, Nat.factorial_dvd_factorial (hle' 25 (by norm_num)), h_prod_dvd_hyp, hrank,
    hds.trans (hle' 40 (by norm_num)), hcard, fun a => ⟨a, rfl⟩, ⟨{
      val_fld_904 := Equiv.refl _
      den_eq := fun _ => rfl
      val_fld_3204 := Equiv.refl _
      polynomial_rings_eq_lem_3164 := fun _ => rfl
      artinGaloisDef_1556 := Equiv.refl _
      deriv_eq_lem_320 := fun _ => rfl
      convexMeasureDef_638 := fun f i => T.val_fld_4770.symm (T.val_fld_2292 f.1 i)
      frame_eq := fun _ _ => rfl
      prop_fld_1128 := h_step_hyp_59584
      val_fld_5708 := (Finset.prod_pos fun k _ => h_step_hyp_34124 k : 0 < ∏ k, schemes_curves_prop_lem_1272 k)
      prop_fld_1260 := rfl
      prop_fld_1310 := rfl
      prop_fld_374 := rfl }⟩, rfl, fun _ => rfl, fun f i => ?_⟩
  obtain ⟨v, d, hfr, hch, hdiff, hcov, hri⟩ := PolynomialRingsNs424.matrix_exists_of_mvpoly_poly_lem T hM h2 val_fld_4070 hN2 h_le_hyp_2026 hR U c₀ f.1 i
  exact ⟨v, d, hfr, hch, hdiff, hcov, hri⟩


end Arithmetic2.AbelianHeights.MatrixLinearNs2836
