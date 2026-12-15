module
public import Proofs.PolynomialRings.LogCotangentPolynomialRingsNs54
public import Proofs.PolynomialRings.MatrixLinearNs708PolynomialRingsLe
public import Proofs.MatrixLinear.MatrixLinearNs708ConvexMeasureEq
public import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySuppPart2
public import Proofs.PolynomialRings.PolynomialRingsNs1982MatrixLinearEq
public import Proofs.PolynomialRings.PolynomialRingsNs1982PolynomialRingsEq
public import Proofs.WittSubspace.PolynomialRingsNs1982IdealIffFin
public import Proofs.ArtinGalois.PolynomialRingsNs1982FinrankProdExists
public import Proofs.PolynomialRings.PolynomialRingsNs1982PolynomialRings1594
public import Proofs.PolynomialRings.PolynomialRingsNs1982PolynomialRingsNe
public import Proofs.ArtinGalois.PolynomialRingsNs1982SumMem2000
public import Proofs.AbelianHeights.PolynomialRingsNs1982WittSubspaceEq
public import Proofs.CoreArithmetic.PolynomialRingsNs1982ConvexMeasureLe
public import Proofs.PolynomialRings.PolynomialRingsNs1982PolynomialRingsEqPart2

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open NumberField Height Module MvPolynomial Arithmetic2.V.EffectiveForm

namespace PolynomialRingsNs1982

private theorem artin_galois_prop_lem_2314 {S : MatrixLinearNs708} {g g' : ℕ} {θ : S.k} (h : g ≤ g') (hS : S.PolynomialRingsNs1340 g θ) :
    S.PolynomialRingsNs1340 g' θ := by
  obtain ⟨inst, ⟨h1, ⟨μ, hμ, h_step_hyp_38966, h_step_hyp_47262⟩, hι, hr, hM, hg, hρ, hc⟩, hL⟩ := hS
  refine ⟨inst, ⟨h1, ⟨μ, hμ, h_step_hyp_38966.mono h, h_step_hyp_47262⟩, hι.trans h, hr.trans h, hM.trans h, hg.trans h,
    fun i => ?_, fun a b l => ?_⟩, fun j l => ?_⟩
  · obtain ⟨p, hp, hp'⟩ := hρ i
    exact ⟨p, hp.mono h, hp'⟩
  · obtain ⟨p, hp, hp'⟩ := hc a b l
    exact ⟨p, hp.mono h, hp'⟩
  · obtain ⟨p, hp, hp'⟩ := hL j l
    exact ⟨p, hp.mono h, hp'⟩

private theorem abelian_heights_prop_lem_178 {σ F : Type} [CommRing F] {e e' : ℕ} {t : σ → F} (he : e ≤ e')
    (ht : Exceptional e t) : Exceptional e' t := by
  obtain ⟨H, h0, hb, hH⟩ := ht
  exact ⟨H, h0, hb.mono he, hH⟩

private theorem artin_galois_prop_lem_1126 {τ K : Type} [CommRing K] {e e' : ℕ} {w : τ → K} {t : K} (he : e ≤ e')
    (ht : QuotOfSize e w t) : QuotOfSize e' w t := by
  obtain ⟨a, b, ha, hb, h0, hab⟩ := ht
  exact ⟨a, b, ha.mono he, hb.mono he, h0, hab⟩

private theorem artin_galois_eq_zero_of_mvpoly_poly_lem_4 {K L κ : Type} [CommRing K] [CommRing L] {t : κ → K} {c : K} {t' : κ → L}
    {c' : L} (h : Specialises (fun i : Option κ => i.elim c t) fun i => i.elim c' t')
    (R : Polynomial (MvPolynomial κ ℤ)) (hR : R.eval₂ (aeval t).toRingHom c = 0) :
    R.eval₂ (aeval t').toRingHom c' = 0 := by
  let core_arithmetic_eq_lem_22754 : MvPolynomial κ ℤ →+* MvPolynomial (Option κ) ℤ := (rename some).toRingHom
  have key : ∀ {M : Type} [CommRing M] (s : κ → M) (d : M),
      aeval (fun i : Option κ => i.elim d s) (R.eval₂ core_arithmetic_eq_lem_22754 (X none)) =
        R.eval₂ (aeval s).toRingHom d := by
    intro M _ s d
    have e1 : (aeval (fun i : Option κ => i.elim d s)).toRingHom.comp core_arithmetic_eq_lem_22754 =
        (aeval s).toRingHom := RingHom.ext fun p => by
      show aeval _ (rename some p) = aeval s p
      rw [aeval_rename]
      rfl
    calc aeval (fun i : Option κ => i.elim d s) (R.eval₂ core_arithmetic_eq_lem_22754 (X none))
        = (aeval (fun i : Option κ => i.elim d s)).toRingHom (R.eval₂ core_arithmetic_eq_lem_22754 (X none)) := rfl
      _ = R.eval₂ ((aeval (fun i : Option κ => i.elim d s)).toRingHom.comp core_arithmetic_eq_lem_22754)
            ((aeval (fun i : Option κ => i.elim d s)).toRingHom (X none)) := Polynomial.hom_eval₂ _ _ _ _
      _ = R.eval₂ (aeval s).toRingHom d := by
        rw [e1]
        simp
  have h' := h _ (by rw [key]; exact hR)
  rwa [key] at h'

private theorem artin_galois_eq_zero_of_mvpoly_poly_lem_70 {E Ω n : Type} [Field E] [Field Ω] [Algebra E Ω] (A : Subalgebra E Ω)
    (φ : A →ₐ[E] E) (t : n → Ω) (ht : ∀ i, t i ∈ A) (q : MvPolynomial n E) (hq : aeval t q = 0) :
    aeval (fun i => φ ⟨t i, ht i⟩) q = 0 := by
  have h2 : A.val (aeval (fun i => (⟨t i, ht i⟩ : A)) q) = aeval t q :=
    DFunLike.congr_fun (MvPolynomial.comp_aeval (fun i => (⟨t i, ht i⟩ : A)) A.val) q
  have h1 : aeval (fun i => (⟨t i, ht i⟩ : A)) q = 0 := Subtype.val_injective (by
    change A.val (aeval (fun i => (⟨t i, ht i⟩ : A)) q) = A.val 0
    rw [h2, hq, map_zero])
  have h3 : φ (aeval (fun i => (⟨t i, ht i⟩ : A)) q) = aeval (fun i => φ ⟨t i, ht i⟩) q :=
    DFunLike.congr_fun (MvPolynomial.comp_aeval (fun i => (⟨t i, ht i⟩ : A)) φ) q
  rw [← h3, h1, map_zero]

set_option maxHeartbeats 1000000 in
theorem artin_galois_prop_of_mvpoly_poly_lem_334 {G G' G'' : ℕ → ℕ} (matrix_eq_zero_lem_168 : CoreArithmeticNs78 1 G G') (hJ' : CoreArithmeticNs78 1 G' G'') (hT : PolynomialRingsNs54 G)
    (h_eq_hyp_9156 : PolynomialRingsNs788 G G') (h_step_hyp_45194 : PolynomialRingsNs1036 G) (h_le_hyp_5934 : IsPolynomialRingsExistsPred202 G) (h_step_hyp_12104 : IsPolynomialRingsExistsPred158 G)
    (h_eq_hyp_5894 : IsPolynomialRingsEqPred1072 G) (h_mem_hyp_1024 : ArtinGaloisBoundsNs4 G) (h_step_hyp_36386 : IsPolynomialRingsLePred200 G) (S : MatrixLinearNs708) {g : ℕ} {θ : S.k}
    (hS : S.PolynomialRingsNs1340 g θ) (K : Type) [Field K] [Algebra S.k K] (o₁ : Fin (S.r + 1)) (ζ : Fin (S.r + 1) → K)
    (hgen : S.ω.IsMvpolyPolyEqZeroPred o₁ ζ) {ι' : Type} {σ : ι' → MvPolynomial (Fin (S.r + 1)) S.k} (hσ : Homogeneous2 σ)
    (h_ne_zero_hyp_1246 : ∀ i, Sized2 g θ (σ i)) (F : Type) [Field F] [NumberField F] [Algebra S.k F] [Algebra F S.E]
    [IsScalarTower S.k F S.E] [IsAlgClosure F S.E] (z : Fin (S.r + 1) → F) (P : S.G.CoreArithmeticNs62 S.E)
    (hP : P.ConvexMeasureNs74 fun l => algebraMap F S.E (z l)) (h_step_hyp_23300 : P.ArtinGaloisNs2186 σ) :
    ∃ (H : AddSubgroup (S.G.CoreArithmeticNs62 S.E)) (Q : S.G.CoreArithmeticNs62 S.E) (F' : IntermediateField F S.E) (_ : NumberField F')
      (y : Fin (S.r + 1) → F'), S.G.IsMvpolyPolyPropPred158 (G'' g) H ∧ Q.ConvexMeasureNs74 (fun l => (y l : S.E)) ∧ P - Q ∈ H ∧
        (∀ b ∈ H, (Q + b).ArtinGaloisNs2186 σ) ∧ finrank F F' ≤ G'' g ∧
        logHeight y ≤ G'' g * S.ω.IsPrimeSpectrumIdealNormIdealExistsPred14 z + wittSubspaceDef_390 G'' g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) := by
  classical
  have hG : CoreArithmeticNs3170 G := matrix_eq_zero_lem_168.1
  obtain ⟨hlt, -, -, h_step_hyp_28920, hsum, -⟩ := core_arithmetic_eq_lem_4820 G hG
  obtain ⟨o, hΛ, ho⟩ := hP.polynomial_rings_eq_lem_40
  have h_coeff_ne_hyp : z o ≠ 0 := fun h => ho (by simp [h])
  set x : Fin (S.r + 1) → S.E := fun l => algebraMap F S.E (z l / z o) with h_step_hyp_6264
  have hPx : P.ConvexMeasureNs74 x := by
    convert hP.smul (inv_ne_zero ho) using 1
    funext l
    simp [x, div_eq_inv_mul]
  have hx : S.ω.IsAbelianHeightsEqZeroPred8 o x := ⟨hΛ, by simp [x, h_coeff_ne_hyp], fun i => hPx.mvpoly_poly_iff_lem_6 S.homogeneous i⟩
  have h_step_hyp_43982 : ∀ i, aeval x (σ i) = 0 := (hPx.ideal_iff_lem_104 hσ).1 h_step_hyp_23300
  obtain ⟨m, Ω, _, _, _, _, _, ξ, T, hgm, h_le_hyp_12364, hξ, h_eq_hyp_7686, hbasis, h_step_hyp_21436, hspec, h_eq_hyp_1274⟩ :=
    IdealPrimeStruct24 hG h_eq_hyp_9156 S hS h_ne_zero_hyp_1246 hx h_step_hyp_43982 le_rfl
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap S.E Ω).injective
  obtain ⟨ArtinGaloisNs444, h_step_hyp_48220⟩ : ∃ ArtinGaloisNs444 : S.G.CoreArithmeticNs62 Ω, ArtinGaloisNs444.ConvexMeasureNs74 ξ :=
    PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_prop_lem_754 (ω := S.ω) S.homogeneous hξ.2.2 ⟨o, hξ.1, by rw [hξ.2.1]; exact one_ne_zero⟩
  have hSP : S.PolynomialRingsNs1212 m ArtinGaloisNs444 o ξ T := ⟨hξ, h_step_hyp_48220, hbasis.1, h_step_hyp_21436⟩
  have h_step_hyp_57186 : S.PolynomialRingsNs1340 m θ := artin_galois_prop_lem_2314 hgm hS
  have h_step_hyp_39356 : S.PolynomialRingsNs1340 (G m) θ := artin_galois_prop_lem_2314 (hlt m).le h_step_hyp_57186
  obtain ⟨C, ⟨Γ⟩⟩ := h_le_hyp_5934 S m θ h_step_hyp_57186 Ω ArtinGaloisNs444 o ξ T hSP hbasis
  haveI : IsScalarTower S.k C Ω := IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply S.k S.E Ω, IsScalarTower.algebraMap_apply S.k S.E C,
      ← IsScalarTower.algebraMap_apply S.E C Ω]
  obtain ⟨IsPolynomialRingsExistsPred166, η, H, δ, o', b, T', hη, h_ne_zero_hyp_1238, h_step_hyp_31302, h_step_hyp_34904, hδ, h_eq_hyp_8360, hstab, h_step_hyp_25712⟩ :=
    h_step_hyp_12104 S (G m) θ h_step_hyp_39356 Ω C ArtinGaloisNs444 o ξ Γ
  obtain ⟨K₀, _, _, _, _, Z, h_eq_hyp_7248, h_step_hyp_11688, T₀, IsConvexMeasureExistsPred82, h_step_hyp_21332⟩ := h_step_hyp_45194 S m θ h_step_hyp_57186 K o₁ ζ hgen
  obtain ⟨N, n, h_step_hyp_44458, y, h_abs_le_hyp_192, hy, hint⟩ := h_eq_hyp_5894 S (G m) θ h_step_hyp_39356 K₀ Z h_eq_hyp_7248 h_step_hyp_11688 T₀ IsConvexMeasureExistsPred82 h_step_hyp_21332 Ω C ArtinGaloisNs444 o ξ Γ
  have hN : 0 < N := by
    obtain ⟨j, -⟩ := hint ⊤ (fun _ => ValuationSubring.mem_top _)
      ⟨o, hξ.1, by rw [hξ.2.1]; exact one_ne_zero, fun _ => ValuationSubring.mem_top _⟩
    exact j.pos
  obtain ⟨h_exists_hyp_116, h_step_hyp_37152, h_step_hyp_18390⟩ := artin_galois_prop_lem_2076 S C Γ hN n h_step_hyp_44458 y (fun j => (hy j).1) (fun j => (hy j).2.2.2.2)
  have h13 : G m ≤ G^[3] m := h_step_hyp_28920 1 3 m m (by norm_num) le_rfl
  have h23 : G (G m) ≤ G^[3] m := h_step_hyp_28920 2 3 m m (by norm_num) le_rfl
  have h_step_hyp_42050 : Γ.a + N + Γ.p ≤ G^[3] m := by
    have h1 : Γ.a + Γ.p ≤ G^[2] m := (by have := Γ.card; omega : Γ.a + Γ.p ≤ G m).trans
      (h_step_hyp_28920 1 2 m m (by norm_num) le_rfl)
    have h3 : Γ.a + Γ.p + N ≤ G^[3] m := (hsum 2 m (Γ.a + Γ.p) N h1 h_abs_le_hyp_192).1
    omega
  have hu : AlgebraicIndependent ℚ Γ.u :=
    AlgebraicIndependent.of_comp (algebraMap C Ω).toRatAlgHom
      (Γ.basis.1.comp Sum.inl Sum.inl_injective)
  obtain ⟨hh, h_step_hyp_32836, h_log_height_hyp_20, h_step_hyp_9692⟩ := h_step_hyp_36386 S (G^[3] m) θ (artin_galois_prop_lem_2314 (hgm.trans ((hlt m).le.trans h13)) hS) C Γ.a N Γ.p Γ.u n h_step_hyp_44458
    (fun i => y i.1 i.2) (fun i => Γ.lam i.1 i.2) _ hN h_step_hyp_42050 hu
    (fun i => ((hy i.1).2.2.2.1 i.2).1.mono h23) (fun i => abelian_heights_prop_lem_178 h13 (Γ.prop_fld_114 i.1 i.2).1)
    (fun j => ⟨(hy j).1, ((hy j).2.1).trans h23, (hy j).2.2.1, fun D i => h_exists_hyp_116 j D i⟩) h_step_hyp_37152
  have hr1 : S.r + 1 ≤ m := by
    obtain ⟨_, h_step_hyp_17138, -⟩ := hS
    exact h_step_hyp_17138.2.2.2.1.trans hgm
  have h_step_hyp_27294 : G m ≤ G^[4] m := h_step_hyp_28920 1 4 m m (by norm_num) le_rfl
  have h_le_hyp_12202 : G (G m) ≤ G^[4] m := h_step_hyp_28920 2 4 m m (by norm_num) le_rfl
  have h_eq_hyp_3992 : 1 ≤ G^[2] m := (Nat.zero_lt_of_lt (hlt m)).trans_le (h_step_hyp_28920 1 2 m m (by norm_num) le_rfl)
  let v : Fin Γ.a ⊕ Γ.T → Ω := Sum.elim (fun i => algebraMap C Ω (Γ.u i)) fun t : Γ.T => ξ t
  let EB : ArtinGaloisNs758 := { K := Ω, τ := Fin Γ.a ⊕ Γ.T, y := v, indep := Γ.basis.1 }
  let h_step_hyp_21938 : Option (Fin N) × Fin (S.r + 1) → Ω := fun q => q.1.elim (ξ q.2) fun j => algebraMap C Ω (y j q.2)
  have h_card_le_hyp_136 : Fintype.card (Fin Γ.a ⊕ Γ.T) ≤ G^[4] m := by
    have hT : Γ.T.card ≤ S.r + 1 := by simpa using Γ.T.card_le_univ
    have := Γ.card
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe]
    omega
  have h_card_hyp_72 : Fintype.card (Option (Fin N) × Fin (S.r + 1)) ≤ G^[4] m := by
    have hN1 : N + 1 ≤ G^[3] m := (hsum 2 m N 1 h_abs_le_hyp_192 h_eq_hyp_3992).1
    have h_le_hyp_5428 : S.r + 1 ≤ G^[3] m := hr1.trans ((hlt m).le.trans h13)
    have := (hsum 3 m (N + 1) (S.r + 1) hN1 h_le_hyp_5428).2.1
    simpa [Fintype.card_prod, Fintype.card_option] using this
  have matrix_linear_le_lem_2438 : EB.ConvexMeasureNs1988 (G^[4] m) h_step_hyp_21938 := by
    refine ⟨h_card_le_hyp_136, h_card_hyp_72, fun q => ?_⟩
    rcases q with ⟨_ | j, l⟩
    · exact (Γ.size l).mono h_step_hyp_27294
    · exact (artin_galois_eq_lem_8608 _ ((hy j).2.2.2.1 l).1).mono h_le_hyp_12202
  haveI : Algebra.IsAlgebraic ℚ S.E := Algebra.IsAlgebraic.trans ℚ S.k S.E
  obtain ⟨hpS, PolynomialRingsNs1156, h_poly_hyp_94, h_nonempty_hyp_44, h_step_hyp_14068, h_step_hyp_35234, h_eq_hyp_6454⟩ := h_mem_hyp_1024 EB (G^[4] m) S.r N S.ω.Λ h_step_hyp_21938 matrix_linear_le_lem_2438 fun O hO h_eq_hyp_4800 => by
    obtain ⟨j, hj⟩ := hint O (fun c => polynomial_rings_mem_lem_610 O hO c) h_eq_hyp_4800
    exact ⟨j, hj⟩
  set W : Option (Fin (S.r + 1)) → Ω := fun i => i.elim (algebraMap S.k Ω θ) ξ with h_eq_hyp_5796
  set h_step_hyp_17430 : Option (Fin (S.r + 1)) → S.E := fun i => i.elim (algebraMap S.k S.E θ) x with h_step_hyp_53046
  set polynomial_rings_eq_lem_7034 : Option (Fin (S.r + 1)) → F := fun i => i.elim (algebraMap S.k F θ) fun l => z l / z o with h_step_hyp_15864
  have hxF : h_step_hyp_17430 = fun i => algebraMap F S.E (polynomial_rings_eq_lem_7034 i) := by
    funext i
    rcases i with _ | l
    · exact IsScalarTower.algebraMap_apply S.k F S.E θ
    · rfl
  have hWx : PolynomialRingsNs808 S.E W h_step_hyp_17430 := by
    have h := polynomial_rings_eq_lem_1634 (algebraMap S.k S.E θ) hspec
    have e : W = fun i : Option (Fin (S.r + 1)) => i.elim (algebraMap S.E Ω (algebraMap S.k S.E θ)) ξ := by
      funext i
      rcases i with _ | l
      · exact IsScalarTower.algebraMap_apply S.k S.E Ω θ
      · rfl
    rw [e]
    exact h
  let W' : Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) → C :=
    fun i => i.elim (algebraMap S.k C θ) (Sum.elim (fun i => algebraMap S.E C (Γ.lam i.1 i.2)) fun i => y i.1 i.2)
  let matrixLinearDef_1020 : Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) ⊕ (Fin Γ.a ⊕ Fin (S.r + 1)) → Ω :=
    Sum.elim (fun i => algebraMap C Ω (W' i)) (Sum.elim (fun i => algebraMap C Ω (Γ.u i)) ξ)
  have h_norm_lt_hyp_10 : G m ≤ G^[5] m := h_step_hyp_28920 1 5 m m (by norm_num) le_rfl
  have h_le_hyp_3688 : G (G^[4] m) ≤ G^[5] m := (Function.iterate_succ_apply' G 4 m).symm.le
  have h_step_hyp_45840 : EB.ConvexMeasureNs1988 (G^[4] m) W := by
    refine ⟨h_card_le_hyp_136, ?_, fun i => ?_⟩
    · rw [Fintype.card_option, Fintype.card_fin]
      have := hlt m
      omega
    · rcases i with _ | l
      · exact (S.polynomial_rings_prop_lem_1626 h_step_hyp_57186 v).mono (((hlt m).le.trans h_step_hyp_27294))
      · exact (Γ.size l).mono h_step_hyp_27294
  have hquot : ∀ q, QuotOfSize (G^[5] m) W (matrixLinearDef_1020 q) := by
    rintro ((_ | (⟨i, b⟩ | ⟨j, l⟩)) | (i | l))
    · refine ⟨X none, 1, ((combinatorics_graph_eq_lem_6106 (Option (Fin (S.r + 1))) (Option (Fin (S.r + 1))) 0 0 0 0).2.2.1 none).mono
        (h_eq_hyp_3992.trans (h_step_hyp_28920 2 5 m m (by norm_num) le_rfl)), ?_, by simp, ?_⟩
      · simpa using (combinatorics_graph_eq_lem_6106 (Option (Fin (S.r + 1))) (Option (Fin (S.r + 1))) (G^[5] m) 0 0 0).2.2.2.1 1
          (by simp [Nat.one_le_two_pow])
      · simp only [map_one, one_mul, aeval_X]
        exact (IsScalarTower.algebraMap_apply S.k C Ω θ).symm
    · have e : matrixLinearDef_1020 (Sum.inl (some (Sum.inl (i, b)))) = algebraMap S.E Ω (Γ.lam i b) :=
        (IsScalarTower.algebraMap_apply S.E C Ω _).symm
      rw [e]
      exact artin_galois_prop_lem_1126 h_norm_lt_hyp_10 (Γ.prop_fld_114 i b).2
    · exact artin_galois_prop_lem_1126 h_le_hyp_3688 (hT.1.2.2.2.2.1 EB (G^[4] m) _ W _ h_step_hyp_45840
        ((artin_galois_eq_lem_8608 _ ((hy j).2.2.2.1 l).1).mono h_le_hyp_12202) ((hy j).2.2.2.1 l).2)
    · exact artin_galois_prop_lem_1126 h_norm_lt_hyp_10 (Γ.quot i)
    · refine ⟨X (some l), 1, ((combinatorics_graph_eq_lem_6106 (Option (Fin (S.r + 1))) (Option (Fin (S.r + 1))) 0 0 0 0).2.2.1 _).mono
        (h_eq_hyp_3992.trans (h_step_hyp_28920 2 5 m m (by norm_num) le_rfl)), ?_, by simp, ?_⟩
      · simpa using (combinatorics_graph_eq_lem_6106 (Option (Fin (S.r + 1))) (Option (Fin (S.r + 1))) (G^[5] m) 0 0 0).2.2.2.1 1
          (by simp [Nat.one_le_two_pow])
      · simp only [map_one, one_mul, aeval_X]
        rfl
  choose matrix_linear_prop_lem_860 artin_galois_exists_lem_488 hqa hqb h_ne_zero_hyp_142 h_step_hyp_33384 using hquot
  choose h_step_hyp_54666 h_step_hyp_454 h_step_hyp_51988 h_le_hyp_5690 using fun l => mvpoly_poly_ne_zero_lem_278 hu (h_step_hyp_31302 l)
  let core_arithmetic_eq_lem_22754 : MvPolynomial (Fin Γ.a) ℤ →+*
      MvPolynomial (Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) ⊕ (Fin Γ.a ⊕ Fin (S.r + 1))) ℤ :=
    (rename (Sum.inr ∘ Sum.inl)).toRingHom
  let h_eq_hyp_9304 := fun l => (h_step_hyp_54666 l).map core_arithmetic_eq_lem_22754
  have hg1 : S.ω.g ≤ m := by
    obtain ⟨_, h_step_hyp_17138, -⟩ := hS
    exact h_step_hyp_17138.2.2.2.2.2.1.trans hgm
  have h_card_hyp_152 : Fintype.card (Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) ⊕ (Fin Γ.a ⊕ Fin (S.r + 1))) ≤ G^[6] m := by
    have hp : Γ.p ≤ G m := by have := Γ.card; omega
    have h_step_hyp_16280 : S.ω.g ≤ G m := hg1.trans (hlt m).le
    have h1 : Γ.p * S.ω.g ≤ G^[2] m := (hsum 1 m Γ.p S.ω.g hp h_step_hyp_16280).2.1
    have norm_le_lem_480 : S.r + 1 ≤ G^[2] m := hr1.trans ((hlt m).le.trans (h_step_hyp_28920 1 2 m m (by norm_num) le_rfl))
    have h2 : N * (S.r + 1) ≤ G^[3] m := (hsum 2 m N (S.r + 1) h_abs_le_hyp_192 norm_le_lem_480).2.1
    have h3 : Γ.p * S.ω.g + N * (S.r + 1) ≤ G^[4] m :=
      (hsum 3 m _ _ (h1.trans (h_step_hyp_28920 2 3 m m (by norm_num) le_rfl)) h2).1
    have ha : Γ.a + (S.r + 1) + 1 ≤ G^[4] m := by
      have hca := Γ.card
      have := (hsum 1 m (Γ.a + (S.r + 1)) 1 (show Γ.a + (S.r + 1) ≤ G m by omega) ((Nat.zero_lt_of_lt (hlt m)))).1
      exact this.trans (h_step_hyp_28920 2 4 m m (by norm_num) le_rfl)
    have h5 : Γ.p * S.ω.g + N * (S.r + 1) + (Γ.a + (S.r + 1) + 1) ≤ G^[5] m := (hsum 4 m _ _ h3 ha).1
    simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
    have h_le_hyp_344 : G^[5] m ≤ G^[6] m := h_step_hyp_28920 5 6 m m (by norm_num) le_rfl
    linarith
  have h_step_hyp_3960 : G^[5] m ≤ G^[50] m := h_step_hyp_28920 5 50 m m (by norm_num) le_rfl
  have hM : ∀ g'', g'' ≤ G^[6] m → G (G^[5] m + g'' + Fintype.card
      (Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) ⊕ (Fin Γ.a ⊕ Fin (S.r + 1)))) ≤ G^[50] m := by
    intro g'' h_step_hyp_31432
    have core_arithmetic_eq_lem_23628 := (hsum 6 m _ _ (h_step_hyp_28920 5 6 m m (by norm_num) le_rfl) h_step_hyp_31432).1
    have h7 := (hsum 7 m _ _ core_arithmetic_eq_lem_23628 (h_card_hyp_152.trans (h_step_hyp_28920 6 7 m m (by norm_num) le_rfl))).1
    calc _ ≤ G (G^[8] m) := hG.1 h7
      _ = G^[9] m := (Function.iterate_succ_apply' G 8 m).symm
      _ ≤ G^[50] m := h_step_hyp_28920 9 50 m m (by norm_num) le_rfl
  have hbx : ∀ q, aeval h_step_hyp_17430 (artin_galois_exists_lem_488 q) ≠ 0 := fun q => h_eq_hyp_1274 _ ((hqb q).mono h_step_hyp_3960) (h_ne_zero_hyp_142 q)
  have hR : ∀ l, (h_eq_hyp_9304 l).eval₂ (aeval matrixLinearDef_1020).toRingHom (algebraMap C Ω (η l)) = 0 := by
    intro l
    rw [Polynomial.eval₂_map]
    have e : (aeval matrixLinearDef_1020).toRingHom.comp core_arithmetic_eq_lem_22754 =
        (aeval fun i => algebraMap C Ω (Γ.u i)).toRingHom := by
      refine RingHom.ext fun p => ?_
      show aeval matrixLinearDef_1020 (rename (Sum.inr ∘ Sum.inl) p) = aeval (fun i => algebraMap C Ω (Γ.u i)) p
      rw [aeval_rename]
      rfl
    rw [e]
    exact eval₂_map (algebraMap C Ω) Γ.u (h_step_hyp_54666 l) (η l) (h_le_hyp_5690 l)
  have hlead : ∀ l, aeval (fun q => aeval h_step_hyp_17430 (matrix_linear_prop_lem_860 q) / aeval h_step_hyp_17430 (artin_galois_exists_lem_488 q)) (h_eq_hyp_9304 l).leadingCoeff ≠ 0 := by
    intro l
    rw [Polynomial.leadingCoeff_map_of_injective (rename_injective _ (Sum.inr_injective.comp Sum.inl_injective))]
    refine polynomial_rings_prop_of_mvpoly_poly_lem_796 hG (hM _ (h_step_hyp_28920 2 6 m m (by norm_num) le_rfl)) W h_step_hyp_17430 h_eq_hyp_1274 matrix_linear_prop_lem_860 artin_galois_exists_lem_488 (fun q => ⟨hqa q, hqb q⟩) matrixLinearDef_1020 h_ne_zero_hyp_142 h_step_hyp_33384 _
      (((h_step_hyp_454 l).2 _).rename _) ?_
    change aeval matrixLinearDef_1020 (rename (Sum.inr ∘ Sum.inl) (h_step_hyp_54666 l).leadingCoeff) ≠ 0
    rw [aeval_rename]
    have e : aeval (matrixLinearDef_1020 ∘ (Sum.inr ∘ Sum.inl)) (h_step_hyp_54666 l).leadingCoeff = algebraMap C Ω (aeval Γ.u (h_step_hyp_54666 l).leadingCoeff) := by
      rw [← aeval_algebraMap_apply]
      rfl
    rw [e]
    exact fun h => h_step_hyp_51988 l ((map_eq_zero_iff _ (algebraMap C Ω).injective).1 h)
  obtain ⟨A, φ, h_step_hyp_45492, h_step_hyp_3576, h_step_hyp_22602, h_mem_hyp_2224, hφw, h_step_hyp_15106⟩ :=
    coeff_eq_of_witt_lem_94 W h_step_hyp_17430 hWx matrix_linear_prop_lem_860 artin_galois_exists_lem_488 matrixLinearDef_1020 hbx h_step_hyp_33384 (fun l => algebraMap C Ω (η l)) h_eq_hyp_9304 hR hlead
  have IsArtinGaloisLtPred82 : ∀ p : MvPolynomial (Option (Fin (S.r + 1))) ℤ, aeval h_step_hyp_17430 p = algebraMap F S.E (aeval polynomial_rings_eq_lem_7034 p) := by
    intro p
    rw [hxF, ← aeval_algebraMap_apply]
    rfl
  let IsPolynomialRingsLtPred96 : Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) ⊕ (Fin Γ.a ⊕ Fin (S.r + 1)) → F := fun q => aeval polynomial_rings_eq_lem_7034 (matrix_linear_prop_lem_860 q) / aeval polynomial_rings_eq_lem_7034 (artin_galois_exists_lem_488 q)
  have h_step_hyp_12420 : ∀ q, φ ⟨matrixLinearDef_1020 q, h_step_hyp_3576 q⟩ = algebraMap F S.E (IsPolynomialRingsLtPred96 q) := fun q => by rw [hφw q, IsArtinGaloisLtPred82, IsArtinGaloisLtPred82, map_div₀]
  have h_step_hyp_41148 : Specialises matrixLinearDef_1020 IsPolynomialRingsLtPred96 := artin_galois_prop_of_inj_lem_4 A φ matrixLinearDef_1020 h_step_hyp_3576 IsPolynomialRingsLtPred96 h_step_hyp_12420
  have coeff_ne_zero_of_val_lem : ∀ (f : MvPolynomial (Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) ⊕ (Fin Γ.a ⊕ Fin (S.r + 1))) ℤ) (g'' : ℕ), g'' ≤ G^[6] m → Bounded2 g'' f → aeval matrixLinearDef_1020 f ≠ 0 →
      aeval IsPolynomialRingsLtPred96 f ≠ 0 := by
    intro f g'' hg hf hfw h0
    refine polynomial_rings_prop_of_mvpoly_poly_lem_796 hG (hM g'' hg) W h_step_hyp_17430 h_eq_hyp_1274 matrix_linear_prop_lem_860 artin_galois_exists_lem_488 (fun q => ⟨hqa q, hqb q⟩) matrixLinearDef_1020 h_ne_zero_hyp_142 h_step_hyp_33384 f hf hfw ?_
    have e : (fun q => aeval h_step_hyp_17430 (matrix_linear_prop_lem_860 q) / aeval h_step_hyp_17430 (artin_galois_exists_lem_488 q)) = algebraMap F S.E ∘ IsPolynomialRingsLtPred96 :=
      funext fun q => by rw [Function.comp_apply, IsArtinGaloisLtPred82, IsArtinGaloisLtPred82, map_div₀]
    rw [e, aeval_algebraMap_apply, h0, map_zero]
  have h_step_hyp_23208 : ∀ l, IsPolynomialRingsLtPred96 (Sum.inr (Sum.inr l)) = z l / z o := fun l =>
    (algebraMap F S.E).injective (by rw [← h_step_hyp_12420]; exact h_mem_hyp_2224 (some l))
  let x' : Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) → F := fun i => IsPolynomialRingsLtPred96 (Sum.inl i)
  have h_step_hyp_51864 : Specialises W' x' := by
    intro f hf
    have h := h_step_hyp_41148 (rename Sum.inl f) (by
      rw [aeval_rename]
      change aeval (algebraMap C Ω ∘ W') f = 0
      rw [aeval_algebraMap_apply, hf, map_zero])
    rwa [aeval_rename] at h
  have h_step_hyp_20874 : G (G^[3] m) ≤ G^[5] m := by
    rw [← Function.iterate_succ_apply' G 3 m]
    exact h_step_hyp_28920 4 5 m m (by norm_num) le_rfl
  have h_not_hyp_74 : aeval x' hh ≠ 0 := by
    have h := coeff_ne_zero_of_val_lem (rename Sum.inl hh) (G (G^[3] m)) (h_step_hyp_20874.trans (h_step_hyp_28920 5 6 m m (by norm_num) le_rfl)) (h_step_hyp_32836.rename _) (by
      rw [aeval_rename]
      change aeval (algebraMap C Ω ∘ W') hh ≠ 0
      rw [aeval_algebraMap_apply]
      exact fun h => h_log_height_hyp_20 ((map_eq_zero_iff _ (algebraMap C Ω).injective).1 h))
    rwa [aeval_rename] at h
  let coreArithmeticDef_1410 : Option (Fin N) × Fin (S.r + 1) → Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) ⊕ (Fin Γ.a ⊕ Fin (S.r + 1)) :=
    fun q => q.1.elim (Sum.inr (Sum.inr q.2)) fun j => Sum.inl (some (Sum.inr (j, q.2)))
  have h_step_hyp_19852 : h_step_hyp_21938 = matrixLinearDef_1020 ∘ coreArithmeticDef_1410 := by
    funext q
    rcases q with ⟨_ | j, l⟩ <;> rfl
  have h_step_hyp_20756 : Specialises h_step_hyp_21938 (IsPolynomialRingsLtPred96 ∘ coreArithmeticDef_1410) := by
    intro f hf
    have h := h_step_hyp_41148 (rename coreArithmeticDef_1410 f) (by rw [aeval_rename, ← h_step_hyp_19852]; exact hf)
    rwa [aeval_rename] at h
  have h_step_hyp_23914 : aeval (IsPolynomialRingsLtPred96 ∘ coreArithmeticDef_1410) hpS ≠ 0 := by
    have h := coeff_ne_zero_of_val_lem (rename coreArithmeticDef_1410 hpS) (G (G^[4] m)) (h_le_hyp_3688.trans (h_step_hyp_28920 5 6 m m (by norm_num) le_rfl)) (h_poly_hyp_94.rename _) (by rw [aeval_rename, ← h_step_hyp_19852]; exact h_nonempty_hyp_44)
    rwa [aeval_rename] at h
  obtain ⟨MatrixLinearNs1262, h_prime_mem_hyp_6, h_eq_hyp_5438⟩ := coprime_exists_of_sum_lem S.ω z hΛ h_coeff_ne_hyp PolynomialRingsNs1156 h_step_hyp_14068
  have h_step_hyp_862 : ∀ v ∉ MatrixLinearNs1262, ∃ j, IsFinPlacePropPred2 S.ω.Λ v fun l => x' (some (.inr (j, l))) := by
    intro v core_arithmetic_eq_lem_15176
    obtain ⟨h_mem_hyp_3984, h_supp_mem_hyp_32⟩ := h_prime_mem_hyp_6 v core_arithmetic_eq_lem_15176
    have e : (fun l => (IsPolynomialRingsLtPred96 ∘ coreArithmeticDef_1410) (none, l)) = fun l => z l / z o := funext fun l => h_step_hyp_23208 l
    obtain ⟨j, hj⟩ := h_eq_hyp_6454 F (IsPolynomialRingsLtPred96 ∘ coreArithmeticDef_1410) h_step_hyp_20756 h_step_hyp_23914 v h_mem_hyp_3984 (by rw [e]; exact h_supp_mem_hyp_32)
    exact ⟨j, hj⟩
  have hbound := h_step_hyp_9692 F x' h_step_hyp_51864 h_not_hyp_74 MatrixLinearNs1262 h_step_hyp_862
  have hsub : ∀ {ι₀ : Type} (e : ι₀ → Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) ⊕ (Fin Γ.a ⊕ Fin (S.r + 1))), Specialises (matrixLinearDef_1020 ∘ e) (IsPolynomialRingsLtPred96 ∘ e) := by
    intro ι₀ e f hf
    have h := h_step_hyp_41148 (rename e f) (by rw [aeval_rename]; exact hf)
    rwa [aeval_rename] at h
  let zmodDef_270 : Fin N × Fin (S.r + 1) → Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) ⊕ (Fin Γ.a ⊕ Fin (S.r + 1)) := fun q => Sum.inl (some (Sum.inr q))
  have h_card_hyp_50 : Γ.a + Fintype.card (Fin N × Fin (S.r + 1)) + 1 ≤ G^[4] m := by
    have norm_le_lem_480 : S.r + 1 ≤ G^[2] m := hr1.trans ((hlt m).le.trans (h_step_hyp_28920 1 2 m m (by norm_num) le_rfl))
    have h2 : N * (S.r + 1) ≤ G^[3] m := (hsum 2 m N (S.r + 1) h_abs_le_hyp_192 norm_le_lem_480).2.1
    have hca := Γ.card
    have ha : Γ.a + 1 ≤ G^[3] m :=
      ((hsum 1 m Γ.a 1 (show Γ.a ≤ G m by omega) (Nat.zero_lt_of_lt (hlt m))).1).trans
        (h_step_hyp_28920 2 3 m m (by norm_num) le_rfl)
    have h4 : N * (S.r + 1) + (Γ.a + 1) ≤ G^[4] m := (hsum 3 m _ _ h2 ha).1
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    linarith
  choose h_step_hyp_17918 h_step_hyp_20906 h_step_hyp_58362 h_step_hyp_18228 using fun i => mvpoly_poly_exists_of_card_lem_4 hT.1 hG (E := S.E) Γ.u hu
    (fun q : Fin N × Fin (S.r + 1) => y q.1 q.2) h_card_hyp_50
    (fun q => ((hy q.1).2.2.2.1 q.2).1.mono h_le_hyp_12202) (fun D hD => h_step_hyp_18390 D fun j l => hD (j, l)) i
  have h_exp_le_hyp_22 : G (G (G^[4] m)) ≤ G^[6] m := by
    rw [← Function.iterate_succ_apply' G 4 m, ← Function.iterate_succ_apply' G 5 m]
  have root := hT.2.2.2.2.2.2.1
  have h_step_hyp_24350 : ∀ i, AbcStatement.ht (IsPolynomialRingsLtPred96 (Sum.inr (Sum.inl i))) ≤
      G (G (G (G^[4] m))) * (1 + ∑ q, AbcStatement.ht (IsPolynomialRingsLtPred96 (zmodDef_270 q))) := by
    intro i
    refine root _ F _ (fun q => IsPolynomialRingsLtPred96 (zmodDef_270 q)) _ (h_step_hyp_17918 i) (h_step_hyp_20906 i) ?_ ?_
    · obtain ⟨k, hk⟩ := h_step_hyp_58362 i
      refine ⟨k, ?_⟩
      have h := coeff_ne_zero_of_val_lem (rename zmodDef_270 ((h_step_hyp_17918 i).coeff k)) _ h_exp_le_hyp_22 (((h_step_hyp_20906 i).2 k).rename _) (by
        rw [aeval_rename]
        change aeval (algebraMap C Ω ∘ fun q : Fin N × Fin (S.r + 1) => y q.1 q.2) _ ≠ 0
        rw [aeval_algebraMap_apply]
        exact fun h => hk ((map_eq_zero_iff _ (algebraMap C Ω).injective).1 h))
      rwa [aeval_rename] at h
    · have h_step_hyp_61992 := eval₂_map (algebraMap C Ω) (fun q : Fin N × Fin (S.r + 1) => y q.1 q.2) (h_step_hyp_17918 i) (Γ.u i) (h_step_hyp_18228 i)
      have hs := hsub (fun o : Option (Fin N × Fin (S.r + 1)) => o.elim (Sum.inr (Sum.inl i)) zmodDef_270)
      rw [show matrixLinearDef_1020 ∘ (fun o : Option (Fin N × Fin (S.r + 1)) => o.elim (Sum.inr (Sum.inl i)) zmodDef_270) =
          fun o => o.elim (matrixLinearDef_1020 (Sum.inr (Sum.inl i))) (matrixLinearDef_1020 ∘ zmodDef_270) from funext fun o => by cases o <;> rfl,
        show IsPolynomialRingsLtPred96 ∘ (fun o : Option (Fin N × Fin (S.r + 1)) => o.elim (Sum.inr (Sum.inl i)) zmodDef_270) =
          fun o => o.elim (IsPolynomialRingsLtPred96 (Sum.inr (Sum.inl i))) (IsPolynomialRingsLtPred96 ∘ zmodDef_270) from funext fun o => by cases o <;> rfl] at hs
      exact artin_galois_eq_zero_of_mvpoly_poly_lem_4 hs (h_step_hyp_17918 i) h_step_hyp_61992
  let e : Fin (S.r + 1) → S.E := fun l => φ ⟨algebraMap C Ω (η l), h_step_hyp_22602 l⟩
  have h_eq_hyp_5472 : (fun q => φ ⟨matrixLinearDef_1020 q, h_step_hyp_3576 q⟩) = algebraMap F S.E ∘ IsPolynomialRingsLtPred96 := funext h_step_hyp_12420
  have h_eq_hyp_524 : (fun q => aeval h_step_hyp_17430 (matrix_linear_prop_lem_860 q) / aeval h_step_hyp_17430 (artin_galois_exists_lem_488 q)) = algebraMap F S.E ∘ IsPolynomialRingsLtPred96 :=
    funext fun q => by rw [Function.comp_apply, IsArtinGaloisLtPred82, IsArtinGaloisLtPred82, map_div₀]
  have h_eq_hyp_8118 : ∀ l, aeval IsPolynomialRingsLtPred96 (h_eq_hyp_9304 l).leadingCoeff ≠ 0 := by
    intro l h0
    apply hlead l
    rw [h_eq_hyp_524, aeval_algebraMap_apply, h0, map_zero]
  have h_ideal_hyp_144 : ∀ l, Polynomial.aeval (e l) ((h_eq_hyp_9304 l).map (aeval IsPolynomialRingsLtPred96).toRingHom) = 0 := by
    intro l
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have e1 : (algebraMap F S.E).comp (aeval (R := ℤ) IsPolynomialRingsLtPred96).toRingHom =
        (aeval (R := ℤ) fun q => φ ⟨matrixLinearDef_1020 q, h_step_hyp_3576 q⟩).toRingHom := by
      rw [h_eq_hyp_5472]
      refine RingHom.ext fun p => ?_
      show algebraMap F S.E (aeval IsPolynomialRingsLtPred96 p) = aeval (algebraMap F S.E ∘ IsPolynomialRingsLtPred96) p
      rw [aeval_algebraMap_apply]
    rw [e1]
    exact h_step_hyp_15106 l
  obtain ⟨F', hF', h_step_hyp_18378, IsPolyCoeffNatDegLePred6⟩ := finrank_prod_exists_of_poly_nat_deg_lem_2 e (fun _ => G (G m)) fun l =>
    ⟨_, fun h0 => h_eq_hyp_8118 l (by
        have h := Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero (aeval (R := ℤ) IsPolynomialRingsLtPred96).toRingHom (h_eq_hyp_8118 l)
        rw [h0, Polynomial.leadingCoeff_zero] at h
        exact h.symm),
      Polynomial.natDegree_map_le.trans (Polynomial.natDegree_map_le.trans (h_step_hyp_454 l).1), h_ideal_hyp_144 l⟩
  let yQ : Fin (S.r + 1) → F' := fun l => ⟨e l, h_step_hyp_18378 l⟩
  have h_step_hyp_6444 : ∀ q : MvPolynomial (Fin (S.r + 1)) S.k, aeval η q = 0 → aeval e q = 0 := by
    intro q hq
    have h_step_hyp_31284 : aeval (fun l => algebraMap C Ω (η l)) (map (algebraMap S.k S.E) q) = 0 := by
      rw [aeval_map_algebraMap, show (fun l => algebraMap C Ω (η l)) = algebraMap C Ω ∘ η from rfl,
        aeval_algebraMap_apply, hq, map_zero]
    have h := artin_galois_eq_zero_of_mvpoly_poly_lem_70 A φ (fun l => algebraMap C Ω (η l)) h_step_hyp_22602 _ h_step_hyp_31284
    rwa [aeval_map_algebraMap] at h
  have h_ne_hyp_284 : e o = 1 := by
    have h := h_step_hyp_6444 (X o - 1) (by simp [hη.2.1])
    simpa [sub_eq_zero] using h
  obtain ⟨Q, hQ⟩ : ∃ Q : S.G.CoreArithmeticNs62 S.E, Q.ConvexMeasureNs74 e :=
    PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_prop_lem_754 (ω := S.ω) S.homogeneous (fun i => h_step_hyp_6444 _ (hη.2.2 i))
      ⟨o, hη.1, by rw [h_ne_hyp_284]; exact one_ne_zero⟩
  have h_eq_zero_hyp_102 : P.ConvexMeasureNs74 fun l => φ ⟨ξ l, h_step_hyp_45492 (some l)⟩ := by
    have e2 : (fun l => φ ⟨ξ l, h_step_hyp_45492 (some l)⟩) = x := funext fun l => h_mem_hyp_2224 (some l)
    rw [e2]
    exact hPx
  obtain ⟨hPQ, h_step_hyp_342⟩ := polynomial_rings_prop_lem_1594 S h_step_hyp_48220 h_ne_zero_hyp_1238 h_step_hyp_34904 (by rw [← hδ]; exact h_eq_hyp_8360) hstab hσ
    ((h_step_hyp_48220.ideal_iff_lem_104 hσ).2 h_eq_hyp_7686) A φ (fun l => h_step_hyp_45492 (some l)) h_step_hyp_22602 h_eq_zero_hyp_102 hQ
  obtain ⟨hlt', -, -, h_step_hyp_26292, -⟩ := core_arithmetic_eq_lem_4820 G' hJ'.1
  have h_le_hyp_8024 : ∀ b, G' b ≤ G'' b := fun b =>
    (h_step_hyp_26292 1 (G'^[99] b) b b ((Nat.zero_lt_of_lt (hlt' b)).trans_le (h_step_hyp_26292 1 99 b b (by norm_num) le_rfl))
      le_rfl).trans (hJ'.2 b)
  have hto : ∀ i, i ≤ 50 → G^[i] m ≤ G'' g := fun i hi =>
    ((h_step_hyp_28920 i 50 m m hi le_rfl).trans h_le_hyp_12364).trans (h_le_hyp_8024 g)
  have h_step_hyp_48100 : ∀ i, i ≤ 10 → G^[i] m ≤ G^[10] m := fun i hi => h_step_hyp_28920 i 10 m m hi le_rfl
  haveI := hF'
  let IsMvpolyPolyMatrixExistsPred80 : Fin Γ.a → F := fun i => IsPolynomialRingsLtPred96 (Sum.inr (Sum.inl i))
  have h_step_hyp_18762 : ∀ l, AbcStatement.ht (yQ l) ≤ G (G (G m)) * (1 + ∑ i, AbcStatement.ht (IsMvpolyPolyMatrixExistsPred80 i)) := by
    intro l
    have h := root (G (G m)) F' (Fin Γ.a) (fun i => algebraMap F F' (IsMvpolyPolyMatrixExistsPred80 i)) (yQ l) (h_step_hyp_54666 l) (h_step_hyp_454 l) ?_ ?_
    · simpa only [witt_subspace_eq_lem_1570] using h
    · refine ⟨(h_step_hyp_54666 l).natDegree, ?_⟩
      change aeval (algebraMap F F' ∘ IsMvpolyPolyMatrixExistsPred80) (h_step_hyp_54666 l).leadingCoeff ≠ 0
      rw [aeval_algebraMap_apply]
      refine (map_ne_zero _).2 ?_
      have h1 := h_eq_hyp_8118 l
      rw [Polynomial.leadingCoeff_map_of_injective
        (rename_injective _ (Sum.inr_injective.comp Sum.inl_injective))] at h1
      change aeval IsPolynomialRingsLtPred96 (rename (Sum.inr ∘ Sum.inl) (h_step_hyp_54666 l).leadingCoeff) ≠ 0 at h1
      rwa [aeval_rename] at h1
    · apply (algebraMap F' S.E).injective
      rw [map_zero, Polynomial.hom_eval₂]
      have matrix_linear_eq_lem_9940 : (algebraMap F' S.E).comp (aeval (R := ℤ) fun i => algebraMap F F' (IsMvpolyPolyMatrixExistsPred80 i)).toRingHom =
          (aeval (R := ℤ) fun q => φ ⟨matrixLinearDef_1020 q, h_step_hyp_3576 q⟩).toRingHom.comp core_arithmetic_eq_lem_22754 := by
        refine RingHom.ext fun p => ?_
        show algebraMap F' S.E (aeval (algebraMap F F' ∘ IsMvpolyPolyMatrixExistsPred80) p) =
          aeval (fun q => φ ⟨matrixLinearDef_1020 q, h_step_hyp_3576 q⟩) (rename (Sum.inr ∘ Sum.inl) p)
        rw [aeval_rename, aeval_algebraMap_apply, ← IsScalarTower.algebraMap_apply F F' S.E, h_eq_hyp_5472,
          ← aeval_algebraMap_apply]
        rfl
      rw [matrix_linear_eq_lem_9940, ← Polynomial.eval₂_map]
      exact h_step_hyp_15106 l
  have h_finrank_le_hyp_92 : finrank F F' ≤ G^[3] m := by
    have norm_le_lem_480 : S.r + 1 ≤ G^[2] m := hr1.trans ((hlt m).le.trans (h_step_hyp_28920 1 2 m m (by norm_num) le_rfl))
    have deriv_coeff_nat_deg_le_lem_6 : (G (G m)) ^ (S.r + 1) ≤ G^[3] m := (hsum 2 m (G^[2] m) (S.r + 1) le_rfl norm_le_lem_480).2.2.1
    calc finrank F F' ≤ ∏ _l : Fin (S.r + 1), G (G m) := IsPolyCoeffNatDegLePred6
      _ = (G (G m)) ^ (S.r + 1) := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ G^[3] m := deriv_coeff_nat_deg_le_lem_6
  refine ⟨H, Q, F', hF', yQ, ⟨Ω, inferInstance, inferInstance, inferInstance, inferInstance, δ, o', b, T',
    h_step_hyp_25712.2.1, h_step_hyp_25712.1.2.1, h_step_hyp_25712.2.2.1, fun l => (h_step_hyp_25712.2.2.2 l).mono (hto 2 (by norm_num)),
    fun p => by rw [← SetLike.mem_coe, ← h_eq_hyp_8360]; rfl⟩, hQ, hPQ, h_step_hyp_342, ?_, ?_⟩
  · exact h_finrank_le_hyp_92.trans (hto 3 (by norm_num))
  set d := finrank ℚ F with h_step_hyp_16406
  have hD : (1 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)| := by
    have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
    linarith [Real.log_nonneg h1]
  have hc : 0 ≤ S.ω.IsPrimeSpectrumIdealNormIdealExistsPred14 z := by
    unfold PolynomialRingsNs1216.IsPrimeSpectrumIdealNormIdealExistsPred14
    refine finsum_nonneg fun v => finsum_nonneg fun _ => Real.log_nonneg ?_
    have h0 : Ideal.absNorm v.asIdeal ≠ 0 := by
      rw [Ne, Ideal.absNorm_eq_zero_iff]
      exact v.ne_bot
    exact_mod_cast Nat.one_le_iff_ne_zero.2 h0
  have h_eq_hyp_7622 : ∀ {L : Type} [Field L] [NumberField L] (t : L), 0 ≤ AbcStatement.ht t := fun t =>
    div_nonneg (Height.zero_le_logHeight₁ t) (Nat.cast_nonneg _)
  have h_mem_hyp_2608 : 0 ≤ ∑ q, AbcStatement.ht (IsPolynomialRingsLtPred96 (zmodDef_270 q)) := Finset.sum_nonneg fun _ _ => h_eq_hyp_7622 _
  have h_le_hyp_6554 : 0 ≤ ∑ i, AbcStatement.ht (IsMvpolyPolyMatrixExistsPred80 i) := Finset.sum_nonneg fun _ _ => h_eq_hyp_7622 _
  have hY : (d : ℝ) * ∑ q, AbcStatement.ht (IsPolynomialRingsLtPred96 (zmodDef_270 q)) ≤ (G^[10] m : ℝ) * (S.ω.IsPrimeSpectrumIdealNormIdealExistsPred14 z + d * Real.log PolynomialRingsNs1156) +
      (G (G^[10] m + d) : ℝ) * (1 + Real.log |(discr F : ℝ)|) := by
    have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
    have matrix_linear_eq_lem_662 : (d : ℝ) * ∑ q, AbcStatement.ht (IsPolynomialRingsLtPred96 (zmodDef_270 q)) = ∑ q, Height.logHeight₁ (x' (some (Sum.inr q))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      show (d : ℝ) * (Height.logHeight₁ (IsPolynomialRingsLtPred96 (zmodDef_270 q)) / d) = _
      field_simp
      rfl
    have h_log_height_sum_hyp_6 : ∑ q, Height.logHeight₁ (x' (some (Sum.inr q))) ≤ ∑ i, Height.logHeight₁ (x' i) := by
      rw [Fintype.sum_option, Fintype.sum_sum_type]
      have h1 := Height.zero_le_logHeight₁ (x' none)
      have h2 : 0 ≤ ∑ a, Height.logHeight₁ (x' (some (Sum.inl a))) :=
        Finset.sum_nonneg fun _ _ => Height.zero_le_logHeight₁ _
      linarith
    have hR1 : 0 ≤ Real.log PolynomialRingsNs1156 := Real.log_nonneg (by exact_mod_cast h_step_hyp_14068)
    have val_fld_4290 : (G (G^[3] m) : ℝ) ≤ G^[10] m := by
      exact_mod_cast (show G (G^[3] m) ≤ G^[10] m from
        (Function.iterate_succ_apply' G 3 m).symm.le.trans (h_step_hyp_48100 4 (by norm_num)))
    have h_le_hyp_12818 : (G (G^[3] m + d) : ℝ) ≤ G (G^[10] m + d) := by
      exact_mod_cast hG.1 (Nat.add_le_add_right (h_step_hyp_48100 3 (by norm_num)) d)
    have hcs : 0 ≤ S.ω.IsPrimeSpectrumIdealNormIdealExistsPred14 z + d * Real.log PolynomialRingsNs1156 := by positivity
    have val_fld_2864 := mul_le_mul_of_nonneg_left h_eq_hyp_5438 (Nat.cast_nonneg (G (G^[3] m)) : (0 : ℝ) ≤ G (G^[3] m))
    have val_fld_5822 := mul_le_mul_of_nonneg_right val_fld_4290 hcs
    have val_fld_6406 := mul_le_mul_of_nonneg_right h_le_hyp_12818 (show (0 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)| by linarith)
    rw [matrix_linear_eq_lem_662]
    linarith [h_log_height_sum_hyp_6, hbound]
  have hU : ∑ i, AbcStatement.ht (IsMvpolyPolyMatrixExistsPred80 i) ≤ (Γ.a : ℝ) * (G^[10] m : ℝ) * (1 + ∑ q, AbcStatement.ht (IsPolynomialRingsLtPred96 (zmodDef_270 q))) := by
    have h7 : (G (G (G (G^[4] m))) : ℝ) ≤ G^[10] m := by exact_mod_cast (h_step_hyp_48100 7 (by norm_num))
    calc ∑ i, AbcStatement.ht (IsMvpolyPolyMatrixExistsPred80 i) ≤ ∑ _i : Fin Γ.a, (G^[10] m : ℝ) * (1 + ∑ q, AbcStatement.ht (IsPolynomialRingsLtPred96 (zmodDef_270 q))) :=
          Finset.sum_le_sum fun i _ => (h_step_hyp_24350 i).trans (mul_le_mul_of_nonneg_right h7 (by linarith))
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hV : ∑ l, AbcStatement.ht (yQ l) ≤ ((S.r + 1 : ℕ) : ℝ) * (G^[10] m : ℝ) * (1 + ∑ i, AbcStatement.ht (IsMvpolyPolyMatrixExistsPred80 i)) := by
    have h3 : (G (G (G m)) : ℝ) ≤ G^[10] m := by exact_mod_cast (h_step_hyp_48100 3 (by norm_num))
    calc ∑ l, AbcStatement.ht (yQ l) ≤ ∑ _l : Fin (S.r + 1), (G^[10] m : ℝ) * (1 + ∑ i, AbcStatement.ht (IsMvpolyPolyMatrixExistsPred80 i)) :=
          Finset.sum_le_sum fun l _ => (h_step_hyp_18762 l).trans (mul_le_mul_of_nonneg_right h3 (by linarith))
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hL : logHeight yQ ≤ (finrank F F' : ℝ) * d * ∑ l, AbcStatement.ht (yQ l) := by
    calc logHeight yQ ≤ (finrank ℚ F' : ℝ) * ∑ l, AbcStatement.ht (yQ l) := log_height_finrank_sum_le_lem_10 yQ
      _ = _ := by rw [← Module.finrank_mul_finrank ℚ F F']; push_cast; ring
  have ha : Γ.a ≤ G^[10] m := (by have := Γ.card; omega : Γ.a ≤ G m).trans (h_step_hyp_48100 1 (by norm_num))
  have hn : S.r + 1 ≤ G^[10] m := hr1.trans ((hlt m).le.trans (h_step_hyp_48100 1 (by norm_num)))
  have hR' : PolynomialRingsNs1156 ≤ G^[10] m := h_step_hyp_35234.trans (h_le_hyp_3688.trans (h_step_hyp_48100 5 (by norm_num)))
  exact core_arithmetic_le_of_log_lem_6 matrix_eq_zero_lem_168 hJ' h_le_hyp_12364 hc hD (h_finrank_le_hyp_92.trans (h_step_hyp_48100 3 (by norm_num))) ha hn h_step_hyp_14068 hR' hY hU hV hL

end PolynomialRingsNs1982

open PolynomialRingsNs1982 in
theorem artin_galois_eq_lem_5096 : PolynomialRingsNs1982 := by
  intro G G' G'' matrix_eq_zero_lem_168 hJ' hT h_eq_hyp_9156 h_step_hyp_45194 h_le_hyp_5934 h_step_hyp_12104 h_eq_hyp_5894 h_mem_hyp_1024 h_step_hyp_36386 g k _ _ θ r ι ι' _ ρ hρ ω G₀ mvpoly_poly_submodule_exists_lem_6 polynomial_rings_eq_lem_148 hsize h_step_hyp_28838 K _ _ o ζ
    hgen σ hσ h_ne_zero_hyp_1246 F E _ _ _ _ _ _ _ _ z P hP h_step_hyp_23300
  haveI : Module.Finite k F := Module.Finite.of_restrictScalars_finite ℚ k F
  haveI : IsAlgClosure k E := IsAlgClosure.ofAlgebraic k F E
  exact artin_galois_prop_of_mvpoly_poly_lem_334 matrix_eq_zero_lem_168 hJ' hT h_eq_hyp_9156 h_step_hyp_45194 h_le_hyp_5934 h_step_hyp_12104 h_eq_hyp_5894 h_mem_hyp_1024 h_step_hyp_36386 ⟨k, r, ι, ρ, hρ, ω, G₀, mvpoly_poly_submodule_exists_lem_6, polynomial_rings_eq_lem_148, E⟩
    ⟨inferInstance, hsize, h_step_hyp_28838⟩ K o ζ hgen hσ h_ne_zero_hyp_1246 F z P hP h_step_hyp_23300

end Corollaries.LogCotangent
