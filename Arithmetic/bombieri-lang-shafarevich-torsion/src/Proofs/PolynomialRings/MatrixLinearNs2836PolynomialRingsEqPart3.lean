module
public import Proofs.WittSubspace.MatrixLinearNs2836MatrixStruct28
public import Proofs.WittSubspace.PolynomialRingsNs1904Sum624
public import Proofs.PolynomialRings.PolynomialRingsNs1904PolynomialRingsLePart2

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.MatrixLinearNs2836
open MvPolynomial Arithmetic2.V.EffectiveForm Arithmetic2.AbelianHeights Fintype PolynomialRingsNs1904
open scoped Nat

public theorem polynomial_rings_eq_lem_5290 : IsWittSubspaceEqPred888 := by
  classical
  intro h_step_hyp_9298 h_step_hyp_30828 h_step_hyp_9902 G G' h_step_hyp_40434 hT matrix_linear_le_lem_2438 g M s T R U h_step_hyp_58940 hs hR hU
  obtain ⟨N, F, ι, hN₀, h_supp_mem_hyp_60, h_step_hyp_23802, hrank, sumDef_264, hcard, h_step_hyp_46074, ⟨hF⟩, h_step_hyp_50852⟩ :=
    matrix_linear_le_lem_2438 g M s T R U h_step_hyp_58940 hs hR hU
  obtain ⟨hg2, -⟩ := h_step_hyp_58940
  have hg : 0 < g := by omega
  have hN : 0 < N := Nat.pos_of_dvd_of_pos h_supp_mem_hyp_60 (Nat.factorial_pos _)
  have hgs : g ≤ s := by have := hs.level; omega
  have hb := PolynomialRingsNs1904.polynomial_rings_le_lem_504 h_step_hyp_40434 hgs h_supp_mem_hyp_60 h_step_hyp_23802 hrank sumDef_264 hN₀
  obtain ⟨b, h_step_hyp_54758⟩ : ∃ b, b = (F.rank + 1) * (F.coreArithmeticDef_1082 + 2 + (g - 1)) := ⟨_, rfl⟩
  have h_ne_zero_hyp_1932 : b ≤ (g + F.rank) * (F.coreArithmeticDef_1082 + 2 + (g - 1)) := by
    rw [h_step_hyp_54758]; exact Nat.mul_le_mul_right _ (by omega)
  have hsG : s ≤ G' s := (Nat.le_mul_self s).trans ((Nat.le_add_left _ _).trans ((le_max_right _ _).trans hb.2))
  have hp₁ : max (PolynomialRingsNs1904.sumDef_624 G s N F.schemes_curves_prop_lem_1272) (max T.N₀ N) ≤ G' s := (le_max_left _ _).trans hb.2
  refine ⟨b, h_ne_zero_hyp_1932.trans hb.1, h_step_hyp_9902 _ g _ b (G' s) ?_⟩
  refine ⟨T.root, T.Φ, T.weighted_homog_fld_4, T.val_fld_3440, T.poly_mem_fld, ?_⟩
  intro p _ hp
  have hpp : p.Prime := Fact.out
  have hps : s < p := lt_of_le_of_lt hsG hp
  have hp₀ : PolynomialRingsNs1904.sumDef_624 G s N F.schemes_curves_prop_lem_1272 < p := lt_of_le_of_lt ((le_max_left _ _).trans hp₁) hp
  have h_dvd_hyp_192 : ¬p ∣ T.N₀ := fun h => by
    have := Nat.le_of_dvd T.val_fld_3970 h
    have := (le_max_left T.N₀ N).trans ((le_max_right (PolynomialRingsNs1904.sumDef_624 G s N F.schemes_curves_prop_lem_1272) _).trans hp₁)
    omega
  have h_dvd_hyp_62 : ¬p ∣ N := fun h => by
    have := Nat.le_of_dvd hN h
    have := (le_max_right T.N₀ N).trans ((le_max_right (PolynomialRingsNs1904.sumDef_624 G s N F.schemes_curves_prop_lem_1272) _).trans hp₁)
    omega
  refine ⟨fun α => ?_, ?_, fun ω hω => ?_⟩
  · obtain ⟨-, n, a, hn, hΔ⟩ := hU α
    refine ⟨n, fun hpn => ?_, hΔ⟩
    have := (Nat.Prime.dvd_factorial hpp).1 (hpp.dvd_of_dvd_pow (hpn.trans hn))
    omega
  · have := (T.prime_separable_dvd_fld p hpp h_dvd_hyp_192).map (f := algebraMap (ZMod p) (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p))
    rwa [Polynomial.map_map, RingHom.ext_int ((algebraMap (ZMod p) (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p)).comp
      (Int.castRingHom (ZMod p))) (Int.castRingHom _)] at this
  obtain ⟨ρ, π, h_surj_hyp_72, h_step_hyp_24270, h_step_hyp_58322, h_step_hyp_32382⟩ := PolynomialRingsNs1904.mvpoly_poly_prime_exists_lem_4 h_step_hyp_40434.1 hT T hs hN hN₀ h_supp_mem_hyp_60 hF h_step_hyp_46074
    hcard p hpp hp₀ (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) ω hω
  obtain ⟨𝒜, ⟨h_exp_le_hyp_16⟩, hcov, hreg⟩ := h_step_hyp_9298 T.cone.MvpolyPolyStruct298 (CoreArithmeticStruct348 g) (mvpolyPolyDef_358 T R U).E T.cone.θ g hg F ι
    ((mvpolyPolyDef_358 T R U).IsCardAbsSumLePred2 rfl (Ideal.Quotient.mk T.cone.I)) (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) ρ
    ⟨hF.val_fld_904.symm T.k₁⟩ h_step_hyp_50852
  have h_step_hyp_26934 := T.fibre p hpp h_dvd_hyp_192 (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) ω hω
  have h_le_hyp_9864 : ((N : ℕ) : PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff _ p]
    exact h_dvd_hyp_62
  let h_step_hyp_11246 : T.cone.MvpolyPolyStruct84 (T.cone.mvpolyPolyIdealDef_192 T.root ω) 𝒜 :=
    { toBase := Ideal.Quotient.mk T.cone.I
      mvpoly_poly_fld := π
      surj_eq_lem_6 := Ideal.Quotient.mk_surjective
      surj_fld_4 := h_surj_hyp_72
      prop_fld_2384 := Ideal.mk_ker
      prop_fld_774 := h_step_hyp_24270
      prop_fld_1686 := h_step_hyp_58322
      sum_exists_lem_64 := h_step_hyp_32382
      index := hF.artinGaloisDef_1556.toEmbedding.trans (Function.Embedding.subtype _)
      convexMeasureDef_638 := hF.convexMeasureDef_638
      frame_eq := hF.frame_eq
      deriv_eq_lem_320 := hF.deriv_eq_lem_320
      prop_fld_908 := by
        intro ψ hψ
        have hW : T.cone.W ψ ∈ T.cone.I := by
          by_contra h
          exact hψ ⟨_, congrArg Subtype.val (hF.artinGaloisDef_1556.apply_symm_apply ⟨ψ, h⟩)⟩
        have : map (Int.castRingHom (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p)) (T.cone.W ψ) ∈ RingHom.ker π := by
          rw [h_step_hyp_24270]
          exact Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hW)
        exact (RingHom.mem_ker).1 this
      covers := by
        intro A _ x α hα
        change IsUnit (x (ρ.red (T.cone.zmodDef_152 (T.cone.Δ α)))) at hα
        obtain ⟨k', f, E, -, hE, hdvd⟩ := T.prop_fld_2070 α
        let ψ : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ →+* A :=
          x.comp (ρ.red.comp (Ideal.Quotient.mk T.cone.I))
        have h_step_hyp_43500 : F.minor (hF.val_fld_3204.symm ∘ E) = T.cone.zmodDef_152 (T.D E) := by
          rw [hF.polynomial_rings_eq_lem_3164]
          congr 2
          funext i
          simp
        refine hcov A x (hF.val_fld_904.symm k') (hF.val_fld_3204.symm ∘ E) ?_ ?_
        · rw [h_step_hyp_43500, hF.den_eq, Equiv.apply_symm_apply]
          change IsUnit (ψ (C (N : ℤ) * T.ch k' * T.D E))
          rw [mul_assoc, map_mul]
          refine IsUnit.mul ?_ (isUnit_of_dvd_unit (map_dvd ψ (dvd_trans (dvd_mul_right _ _) hdvd)) hα)
          have hC : ψ (C (N : ℤ)) = (x.comp (algebraMap (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) ρ.Red)) (N : PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) := by
            rw [map_natCast C N]
            simp only [map_natCast]
          rw [hC]
          exact (Ne.isUnit h_le_hyp_9864).map _
        · rw [h_step_hyp_43500, h_step_hyp_58322]
          intro h
          exact h_step_hyp_26934.2.2.2.1 E hE (by rw [← h_step_hyp_24270]; exact h)
      regular := by
        intro x α hα
        obtain ⟨k', f, E, hf, -, hdvd⟩ := T.prop_fld_2070 α
        let ψ : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ →+* PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p :=
          (x : (F.matrixLinearDef_604 ρ).Red →+* PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p).comp (ρ.red.comp (Ideal.Quotient.mk T.cone.I))
        have hΔ : ψ (T.cone.Δ α) ≠ 0 := hα
        refine ⟨hreg _ _ (hF.val_fld_904.symm k') ?_, hF.artinGaloisDef_1556.symm ⟨f, hf⟩, ?_⟩
        · rw [hF.den_eq, Equiv.apply_symm_apply]
          change ψ (C (N : ℤ) * T.ch k') ≠ 0
          rw [map_mul]
          refine mul_ne_zero ?_ (ne_zero_of_dvd_ne_zero hΔ
            (map_dvd ψ (dvd_trans (dvd_trans (dvd_mul_right _ _) (dvd_mul_right _ _)) hdvd)))
          rw [map_natCast C N, map_natCast]
          exact h_le_hyp_9864
        · rw [show (F.matrixLinearDef_604 ρ).jacobian = F.jacobian from rfl, hF.deriv_eq_lem_320, Equiv.apply_symm_apply]
          exact ne_zero_of_dvd_ne_zero hΔ (map_dvd ψ (dvd_trans (dvd_mul_left _ _) hdvd)) }
  have hp2 : p ≠ 2 := by omega
  have h_step_hyp_9888 : (F.matrixLinearDef_604 ρ).rank * (F.matrixLinearDef_604 ρ).val_fld_294 + ((F.matrixLinearDef_604 ρ).rank + 1) * (F.matrixLinearDef_604 ρ).coreArithmeticDef_1082 =
      (b : ℤ) := by
    simp only [MatrixLinearNs1642.matrixLinearDef_604, hF.prop_fld_1260, hF.prop_fld_1310, h_step_hyp_54758]
    push_cast [Nat.cast_sub (Nat.one_le_iff_ne_zero.2 hg.ne')]
    ring
  obtain ⟨ℒ, P₀, P, hcol⟩ := h_step_hyp_30828 p (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) _ _ (F.matrixLinearDef_604 ρ) 𝒜 _ b hp2 h_exp_le_hyp_16 h_step_hyp_9888
  refine ⟨F.matrixLinearDef_604 ρ, 𝒜, h_step_hyp_11246, rfl, ℒ, P₀, P, ?_, hcol⟩
  change F.val_fld_3806 = T.cone.k₁
  rw [hF.prop_fld_374, T.k₁_eq]

end Arithmetic2.AbelianHeights.MatrixLinearNs2836
