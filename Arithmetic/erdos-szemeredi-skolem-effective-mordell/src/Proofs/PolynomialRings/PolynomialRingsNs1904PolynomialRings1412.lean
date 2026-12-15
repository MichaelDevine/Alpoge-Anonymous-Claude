module
public import Proofs.WittSubspace.PolynomialRingsNs1904Sum624
public import Proofs.WittSubspace.AbelianHeightsMvpolyPolyNat
public import Proofs.PolynomialRings.AbelianHeightsPolynomialRings690
public import Proofs.CoreArithmetic.CoreArithmeticNs758CoreArithmeticEqPart3

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.PolynomialRingsNs1904

open MvPolynomial Arithmetic2.V.EffectiveForm Arithmetic2.ArtinGaloisNs1256 Arithmetic2.AbelianHeights Fintype
open scoped Nat TensorProduct

variable {g M : ℕ}

theorem polynomial_rings_prop_lem_1412 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (hT : IsWittSubspaceEqPred448 G) {s : ℕ} (T : PolynomialRingsNs1592 g M)
    (hs : PolynomialRingsBoundsNs2 T s) (hg : 0 < g) {N : ℕ}
    (hN : 0 < N) (hN₀ : T.N₀ ∣ N) (h_supp_mem_hyp_60 : N ∣ (G s)!) {F : MatrixLinearNs1642 T.cone.MvpolyPolyStruct298 (CoreArithmeticStruct348 g) g}
    (hF : T.ComplexAnalyticStruct8 N F) (h_step_hyp_46074 : ∀ a, ∃ c, F.coord a = coreArithmeticDef_2682 M c) (hcard : card F.val_fld_466 ≤ s) :
    T.cone.IsMvpolyPolyWeightedHomogExistsPred44 g (g * abelianHeightsDef_282 g - 2) ((g + F.rank) * (F.coreArithmeticDef_1082 + 2 + (g - 1)))
      (max (sumDef_624 G s N F.schemes_curves_prop_lem_1272) (max T.N₀ N)) := by
  classical
  have h_step_hyp_26672 := mvpoly_poly_prime_exists_lem_4 hG hT T hs hN hN₀ h_supp_mem_hyp_60 hF h_step_hyp_46074 hcard
  refine ⟨T.root, T.Φ, T.weighted_homog_fld_4, T.val_fld_3440, T.poly_mem_fld, ?_⟩
  intro p _ hp
  have hpp : p.Prime := Fact.out
  have hp₀ : sumDef_624 G s N F.schemes_curves_prop_lem_1272 < p := lt_of_le_of_lt (le_max_left _ _) hp
  have h_dvd_hyp_192 : ¬p ∣ T.N₀ := fun h => by
    have := Nat.le_of_dvd T.val_fld_3970 h
    have := le_max_left T.N₀ N
    have := le_max_right (sumDef_624 G s N F.schemes_curves_prop_lem_1272) (max T.N₀ N)
    omega
  have h_dvd_hyp_62 : ¬p ∣ N := fun h => by
    have := Nat.le_of_dvd hN h
    have := le_max_right T.N₀ N
    have := le_max_right (sumDef_624 G s N F.schemes_curves_prop_lem_1272) (max T.N₀ N)
    omega
  refine ⟨?_, fun ω hω => ?_⟩
  · have := (T.prime_separable_dvd_fld p hpp h_dvd_hyp_192).map (f := algebraMap (ZMod p) (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p))
    rwa [Polynomial.map_map, RingHom.ext_int ((algebraMap (ZMod p) (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p)).comp
      (Int.castRingHom (ZMod p))) (Int.castRingHom _)] at this
  obtain ⟨ρ, π, h_surj_hyp_72, h_step_hyp_24270, h_step_hyp_58322, h_step_hyp_32382⟩ := h_step_hyp_26672 p hpp hp₀ (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) ω hω
  obtain ⟨𝒜, hcov, hreg⟩ :=
    CoreArithmeticNs758.core_arithmetic_eq_lem_14642 T.cone.MvpolyPolyStruct298 (CoreArithmeticStruct348 g) g hg F _ ρ ⟨hF.val_fld_904.symm T.k₁⟩
  have h_step_hyp_26934 := T.fibre p hpp h_dvd_hyp_192 (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) ω hω
  have h_le_hyp_9864 : ((N : ℕ) : PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff _ p]
    exact h_dvd_hyp_62
  refine ⟨F.matrixLinearDef_604 ρ, 𝒜, ⟨?_⟩, rfl, ?_⟩
  · exact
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
  · have hd : 2 ≤ abelianHeightsDef_282 g := by unfold abelianHeightsDef_282; omega
    have hgd : 2 ≤ g * abelianHeightsDef_282 g := le_trans hd (Nat.le_mul_of_pos_left _ hg)
    simp only [MatrixLinearNs24.MatrixLinearNs708.mvpolyPolyIdealDef, MatrixLinearNs1642.matrixLinearDef_604, hF.prop_fld_1260, hF.prop_fld_1310,
      hF.prop_fld_374]
    push_cast [Nat.cast_sub hgd, Nat.cast_sub (Nat.one_le_iff_ne_zero.2 hg.ne')]
    ring

end Arithmetic2.AbelianHeights.PolynomialRingsNs1904
