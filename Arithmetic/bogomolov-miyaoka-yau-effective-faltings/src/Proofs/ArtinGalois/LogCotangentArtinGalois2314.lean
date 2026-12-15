module
public import Proofs.ArtinGalois.LogCotangentMvpolyPolyMvpoly
public import Proofs.ArtinGalois.LogCotangentArtinGalois2314Part2

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open NumberField Height Module MvPolynomial Arithmetic2.V.EffectiveForm

namespace ArtinGaloisNs1134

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

private def polynomialRingsDef_962 {κ : Type} [Fintype κ] (d : ℕ) (m : κ →₀ ℕ) : κ ⊕ κ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Sum.elim (fun j => m j) fun j => d - m j)

private theorem polynomial_rings_eq_lem_2340 {κ : Type} [Fintype κ] (d : ℕ) (m : κ →₀ ℕ) (j : κ) : polynomialRingsDef_962 d m (Sum.inl j) = m j :=
  rfl

private theorem artin_galois_eq_lem_248 {κ : Type} [Fintype κ] (d : ℕ) (m : κ →₀ ℕ) (j : κ) :
    polynomialRingsDef_962 d m (Sum.inr j) = d - m j :=
  rfl

private def IsMvpolyPolySuppLePred16 {κ : Type} [Fintype κ] (d : ℕ) (f : MvPolynomial κ ℤ) : MvPolynomial (κ ⊕ κ) ℤ :=
  ∑ m ∈ f.support, monomial (polynomialRingsDef_962 d m) (f.coeff m)

private theorem polynomial_rings_le_of_mvpoly_poly_lem_96 {κ : Type} [Fintype κ] {d : ℕ} {f : MvPolynomial κ ℤ} (hf : f.totalDegree ≤ d)
    {m : κ →₀ ℕ} (hm : m ∈ f.support) : ∑ j, m j ≤ d := by
  have h := (le_totalDegree hm).trans hf
  rwa [Finsupp.sum_fintype _ _ fun _ => rfl] at h

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_304 {κ F : Type} [Fintype κ] [CommRing F] {d : ℕ} {f : MvPolynomial κ ℤ}
    (hf : f.totalDegree ≤ d) (A B u : κ → F) (hAB : ∀ j, A j = B j * u j) :
    aeval (Sum.elim A B) (IsMvpolyPolySuppLePred16 d f) = (∏ j, B j ^ d) * aeval u f := by
  conv_rhs => rw [f.as_sum]
  rw [IsMvpolyPolySuppLePred16, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have h_le_hyp_3750 : ∀ j, m j ≤ d := fun j =>
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans (polynomial_rings_le_of_mvpoly_poly_lem_96 hf hm)
  rw [aeval_monomial, aeval_monomial, Finsupp.prod_fintype _ _ fun _ => pow_zero _,
    Finsupp.prod_fintype _ _ fun _ => pow_zero _, Fintype.prod_sum_type]
  simp only [polynomial_rings_eq_lem_2340, artin_galois_eq_lem_248, Sum.elim_inl, Sum.elim_inr, hAB]
  have : (∏ j, (B j * u j) ^ m j) * ∏ j, B j ^ (d - m j) = (∏ j, B j ^ d) * ∏ j, u j ^ m j := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [mul_pow, mul_right_comm, ← pow_add, Nat.add_sub_cancel' (h_le_hyp_3750 j)]
  rw [this]
  ring

private theorem artin_galois_eq_of_mvpoly_poly_lem_172 {ι κ K L : Type} [Field K] [Field L] [Fintype κ] {W : ι → K} {x : ι → L}
    (hWx : Specialises W x) (a b : κ → MvPolynomial ι ℤ) (w : κ → K) (hb : ∀ j, aeval x (b j) ≠ 0)
    (hw : ∀ j, aeval W (b j) * w j = aeval W (a j)) :
    Specialises w fun j => aeval x (a j) / aeval x (b j) := by
  intro f hf
  have hcomp : ∀ {M : Type} [CommRing M] (v : ι → M), aeval v (aeval (Sum.elim a b) (IsMvpolyPolySuppLePred16 f.totalDegree f)) =
      aeval (Sum.elim (fun j => aeval v (a j)) fun j => aeval v (b j)) (IsMvpolyPolySuppLePred16 f.totalDegree f) := by
    intro M _ v
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    exact congrArg (fun g => aeval g (IsMvpolyPolySuppLePred16 f.totalDegree f)) (funext fun n => by cases n <;> rfl)
  have hW : aeval W (aeval (Sum.elim a b) (IsMvpolyPolySuppLePred16 f.totalDegree f)) = 0 := by
    rw [hcomp, polynomial_rings_eq_of_mvpoly_poly_lem_304 le_rfl _ _ w fun j => (hw j).symm, hf, mul_zero]
  have hx := hWx _ hW
  rw [hcomp, polynomial_rings_eq_of_mvpoly_poly_lem_304 le_rfl _ _ (fun j => aeval x (a j) / aeval x (b j)) fun j => by
    have := hb j
    field_simp] at hx
  exact (mul_eq_zero.1 hx).resolve_left (Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (hb j))

private theorem artin_galois_eq_lem_6506 {τ K L : Type} [CommRing K] [CommRing L] {w : τ → K} {w' : τ → L}
    (h : Specialises w w') {i j : τ} (hij : w i = w j) : w' i = w' j := by
  have h' := h (X i - X j) (by simp [hij])
  simpa [sub_eq_zero] using h'

end ArtinGaloisNs1134

open ArtinGaloisNs1134 PolynomialRingsNs1982 in
theorem artin_galois_prop_lem_2292 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (hT : PolynomialRingsNs54 G) (h_step_hyp_45194 : PolynomialRingsNs1036 G) (h_eq_hyp_5894 : IsPolynomialRingsEqPred1072 G)
    (h_step_hyp_36386 : IsPolynomialRingsLePred200 G) (S : MatrixLinearNs708) (hΛ : ∀ b, S.ω.Λ b = ∅) {m : ℕ} {θ : S.k} (hS : S.PolynomialRingsNs1340 m θ)
    (K : Type) [Field K] [Algebra S.k K] (o₁ : Fin (S.r + 1)) (ζ : Fin (S.r + 1) → K)
    (hgen : S.ω.IsMvpolyPolyEqZeroPred o₁ ζ) {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra S.k Ω]
    [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] {P : S.G.CoreArithmeticNs62 Ω} {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → Ω}
    {C : IntermediateField S.E Ω} (Γ : S.PolynomialRingsNs1844 (G m) θ P o ξ C) (F : Type) [Field F] [NumberField F]
    [Algebra S.k F] (x : Fin (S.r + 1) → F)
    (hspec : Specialises (fun i : Option (Fin (S.r + 1)) => i.elim (algebraMap S.k Ω θ) ξ)
      fun i => i.elim (algebraMap S.k F θ) x)
    (h_eq_hyp_1274 : ∀ h : MvPolynomial (Option (Fin (S.r + 1))) ℤ, Bounded2 (G^[50] m) h →
      aeval (fun i : Option (Fin (S.r + 1)) => i.elim (algebraMap S.k Ω θ) ξ) h ≠ 0 →
        aeval (fun i : Option (Fin (S.r + 1)) => i.elim (algebraMap S.k F θ) x) h ≠ 0)
    (t : Ω) (ht : t = algebraMap S.k Ω θ ∨ (∃ i, t = algebraMap C Ω (Γ.u i)) ∨ ∃ i b, t = algebraMap S.E Ω (Γ.lam i b))
    (a b : MvPolynomial (Option (Fin (S.r + 1))) ℤ) (ha : Bounded2 (G^[5] m) a) (hb : Bounded2 (G^[5] m) b)
    (h_step_hyp_63144 : aeval (fun i : Option (Fin (S.r + 1)) => i.elim (algebraMap S.k Ω θ) ξ) b ≠ 0)
    (h_step_hyp_50362 : aeval (fun i : Option (Fin (S.r + 1)) => i.elim (algebraMap S.k Ω θ) ξ) b * t =
      aeval (fun i : Option (Fin (S.r + 1)) => i.elim (algebraMap S.k Ω θ) ξ) a) :
    logHeight₁ (aeval (fun i : Option (Fin (S.r + 1)) => i.elim (algebraMap S.k F θ) x) a /
        aeval (fun i : Option (Fin (S.r + 1)) => i.elim (algebraMap S.k F θ) x) b) ≤
      (G^[30] (m + finrank ℚ F) : ℝ) * (1 + Real.log |(discr F : ℝ)|) := by
  classical
  obtain ⟨hlt, -, -, h_step_hyp_28920, hsum, -⟩ := core_arithmetic_eq_lem_4820 G hG
  haveI : IsScalarTower S.k C Ω := IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply S.k S.E Ω, IsScalarTower.algebraMap_apply S.k S.E C,
      ← IsScalarTower.algebraMap_apply S.E C Ω]
  haveI : Algebra.IsAlgebraic ℚ S.E := Algebra.IsAlgebraic.trans ℚ S.k S.E
  letI : Algebra F Ω := (IsAlgClosed.lift (M := Ω) (R := ℚ) (S := F)).toRingHom.toAlgebra
  have h_step_hyp_39356 : S.PolynomialRingsNs1340 (G m) θ := artin_galois_prop_lem_2314 (hlt m).le hS
  obtain ⟨K₀, _, _, _, _, Z, h_eq_hyp_7248, h_step_hyp_11688, T₀, IsConvexMeasureExistsPred82, h_step_hyp_21332⟩ := h_step_hyp_45194 S m θ hS K o₁ ζ hgen
  obtain ⟨N, n, h_step_hyp_44458, y, h_abs_le_hyp_192, hy, hint⟩ := h_eq_hyp_5894 S (G m) θ h_step_hyp_39356 K₀ Z h_eq_hyp_7248 h_step_hyp_11688 T₀ IsConvexMeasureExistsPred82 h_step_hyp_21332 Ω C P o ξ Γ
  have hN : 0 < N := by
    obtain ⟨j, -⟩ := hint ⊤ (fun _ => ValuationSubring.mem_top _)
      ⟨o, Γ.mvpolyPolyCardDef_18.1, by rw [Γ.mvpolyPolyCardDef_18.2.1]; exact one_ne_zero, fun _ => ValuationSubring.mem_top _⟩
    exact j.pos
  obtain ⟨h_exists_hyp_116, h_step_hyp_37152, h_step_hyp_18390⟩ := artin_galois_prop_lem_2076 S C Γ hN n h_step_hyp_44458 y (fun j => (hy j).1) (fun j => (hy j).2.2.2.2)
  have h13 : G m ≤ G^[3] m := h_step_hyp_28920 1 3 m m (by norm_num) le_rfl
  have h23 : G (G m) ≤ G^[3] m := h_step_hyp_28920 2 3 m m (by norm_num) le_rfl
  have h_step_hyp_27294 : G m ≤ G^[4] m := h_step_hyp_28920 1 4 m m (by norm_num) le_rfl
  have h_le_hyp_12202 : G (G m) ≤ G^[4] m := h_step_hyp_28920 2 4 m m (by norm_num) le_rfl
  have h_norm_lt_hyp_10 : G m ≤ G^[5] m := h_step_hyp_28920 1 5 m m (by norm_num) le_rfl
  have h_le_hyp_3688 : G (G^[4] m) ≤ G^[5] m := (Function.iterate_succ_apply' G 4 m).symm.le
  have h_eq_hyp_3992 : 1 ≤ G^[2] m := (Nat.zero_lt_of_lt (hlt m)).trans_le (h_step_hyp_28920 1 2 m m (by norm_num) le_rfl)
  have h_step_hyp_3960 : G^[5] m ≤ G^[50] m := h_step_hyp_28920 5 50 m m (by norm_num) le_rfl
  have hr1 : S.r + 1 ≤ m := by
    obtain ⟨_, h_step_hyp_17138, -⟩ := hS
    exact h_step_hyp_17138.2.2.2.1
  have hg1 : S.ω.g ≤ m := by
    obtain ⟨_, h_step_hyp_17138, -⟩ := hS
    exact h_step_hyp_17138.2.2.2.2.2.1
  have h_step_hyp_42050 : Γ.a + N + Γ.p ≤ G^[3] m := by
    have h1 : Γ.a + Γ.p ≤ G^[2] m := (by have := Γ.card; omega : Γ.a + Γ.p ≤ G m).trans
      (h_step_hyp_28920 1 2 m m (by norm_num) le_rfl)
    have h3 : Γ.a + Γ.p + N ≤ G^[3] m := (hsum 2 m (Γ.a + Γ.p) N h1 h_abs_le_hyp_192).1
    omega
  have hu : AlgebraicIndependent ℚ Γ.u :=
    AlgebraicIndependent.of_comp (algebraMap C Ω).toRatAlgHom
      (Γ.basis.1.comp Sum.inl Sum.inl_injective)
  obtain ⟨hh, h_step_hyp_32836, h_log_height_hyp_20, h_step_hyp_9692⟩ := h_step_hyp_36386 S (G^[3] m) θ (artin_galois_prop_lem_2314 ((hlt m).le.trans h13) hS) C Γ.a N Γ.p Γ.u n h_step_hyp_44458
    (fun i => y i.1 i.2) (fun i => Γ.lam i.1 i.2) _ hN h_step_hyp_42050 hu
    (fun i => ((hy i.1).2.2.2.1 i.2).1.mono h23) (fun i => abelian_heights_prop_lem_178 h13 (Γ.prop_fld_114 i.1 i.2).1)
    (fun j => ⟨(hy j).1, ((hy j).2.1).trans h23, (hy j).2.2.1, fun D i => h_exists_hyp_116 j D i⟩) h_step_hyp_37152
  let v : Fin Γ.a ⊕ Γ.T → Ω := Sum.elim (fun i => algebraMap C Ω (Γ.u i)) fun t : Γ.T => ξ t
  let EB : ArtinGaloisNs758 := { K := Ω, τ := Fin Γ.a ⊕ Γ.T, y := v, indep := Γ.basis.1 }
  have h_card_le_hyp_136 : Fintype.card (Fin Γ.a ⊕ Γ.T) ≤ G^[4] m := by
    have hT : Γ.T.card ≤ S.r + 1 := by simpa using Γ.T.card_le_univ
    have := Γ.card
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe]
    omega
  set W : Option (Fin (S.r + 1)) → Ω := fun i => i.elim (algebraMap S.k Ω θ) ξ
  set polynomial_rings_eq_lem_7034 : Option (Fin (S.r + 1)) → F := fun i => i.elim (algebraMap S.k F θ) x
  have h_step_hyp_45840 : EB.ConvexMeasureNs1988 (G^[4] m) W := by
    refine ⟨h_card_le_hyp_136, ?_, fun i => ?_⟩
    · rw [Fintype.card_option, Fintype.card_fin]
      have := hlt m
      omega
    · rcases i with _ | l
      · exact (S.polynomial_rings_prop_lem_1626 hS v).mono (((hlt m).le.trans h_step_hyp_27294))
      · exact (Γ.size l).mono h_step_hyp_27294
  let W' : Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) → C :=
    fun i => i.elim (algebraMap S.k C θ) (Sum.elim (fun i => algebraMap S.E C (Γ.lam i.1 i.2)) fun i => y i.1 i.2)
  let matrixLinearDef_1020 : Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) ⊕ Fin Γ.a → Ω :=
    Sum.elim (fun i => algebraMap C Ω (W' i)) fun i => algebraMap C Ω (Γ.u i)
  have hquot : ∀ q, QuotOfSize (G^[5] m) W (matrixLinearDef_1020 q) := by
    rintro ((_ | (⟨i, c⟩ | ⟨j, l⟩)) | i)
    · refine ⟨X none, 1, ((combinatorics_graph_eq_lem_6106 (Option (Fin (S.r + 1))) (Option (Fin (S.r + 1))) 0 0 0 0).2.2.1 none).mono
        (h_eq_hyp_3992.trans (h_step_hyp_28920 2 5 m m (by norm_num) le_rfl)), ?_, by simp, ?_⟩
      · simpa using (combinatorics_graph_eq_lem_6106 (Option (Fin (S.r + 1))) (Option (Fin (S.r + 1))) (G^[5] m) 0 0 0).2.2.2.1 1
          (by simp [Nat.one_le_two_pow])
      · simp only [map_one, one_mul, aeval_X]
        exact (IsScalarTower.algebraMap_apply S.k C Ω θ).symm
    · have e : matrixLinearDef_1020 (Sum.inl (some (Sum.inl (i, c)))) = algebraMap S.E Ω (Γ.lam i c) :=
        (IsScalarTower.algebraMap_apply S.E C Ω _).symm
      rw [e]
      exact artin_galois_prop_lem_1126 h_norm_lt_hyp_10 (Γ.prop_fld_114 i c).2
    · exact artin_galois_prop_lem_1126 h_le_hyp_3688 (hT.1.2.2.2.2.1 EB (G^[4] m) _ W _ h_step_hyp_45840
        ((artin_galois_eq_lem_8608 _ ((hy j).2.2.2.1 l).1).mono h_le_hyp_12202) ((hy j).2.2.2.1 l).2)
    · exact artin_galois_prop_lem_1126 h_norm_lt_hyp_10 (Γ.quot i)
  choose matrix_linear_prop_lem_860 artin_galois_exists_lem_488 hqa hqb h_ne_zero_hyp_142 h_step_hyp_33384 using hquot
  let wt : Option (Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) ⊕ Fin Γ.a) → Ω :=
    fun q => q.elim t matrixLinearDef_1020
  let core_arithmetic_le_lem_6802 : Option (Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) ⊕ Fin Γ.a) →
    MvPolynomial (Option (Fin (S.r + 1))) ℤ := fun q => q.elim a matrix_linear_prop_lem_860
  let dens : Option (Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) ⊕ Fin Γ.a) →
    MvPolynomial (Option (Fin (S.r + 1))) ℤ := fun q => q.elim b artin_galois_exists_lem_488
  have h_step_hyp_14220 : ∀ q, Bounded2 (G^[5] m) (core_arithmetic_le_lem_6802 q) ∧ Bounded2 (G^[5] m) (dens q) := by
    rintro (_ | q)
    · exact ⟨ha, hb⟩
    · exact ⟨hqa q, hqb q⟩
  have h_mem_hyp_1898 : ∀ q, aeval W (dens q) ≠ 0 := by
    rintro (_ | q)
    · exact h_step_hyp_63144
    · exact h_ne_zero_hyp_142 q
  have hwt : ∀ q, aeval W (dens q) * wt q = aeval W (core_arithmetic_le_lem_6802 q) := by
    rintro (_ | q)
    · exact h_step_hyp_50362
    · exact h_step_hyp_33384 q
  have hbx : ∀ q, aeval polynomial_rings_eq_lem_7034 (dens q) ≠ 0 := fun q => h_eq_hyp_1274 _ ((h_step_hyp_14220 q).2.mono h_step_hyp_3960) (h_mem_hyp_1898 q)
  let IsPolynomialRingsLtPred96 : Option (Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) ⊕ Fin Γ.a) → F :=
    fun q => aeval polynomial_rings_eq_lem_7034 (core_arithmetic_le_lem_6802 q) / aeval polynomial_rings_eq_lem_7034 (dens q)
  have h_step_hyp_41148 : Specialises wt IsPolynomialRingsLtPred96 := artin_galois_eq_of_mvpoly_poly_lem_172 hspec core_arithmetic_le_lem_6802 dens wt hbx hwt
  have hsub : ∀ {ι₀ : Type} (e : ι₀ → Option (Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) ⊕ Fin Γ.a)),
      Specialises (wt ∘ e) (IsPolynomialRingsLtPred96 ∘ e) := by
    intro ι₀ e f hf
    have h := h_step_hyp_41148 (rename e f) (by rw [aeval_rename]; exact hf)
    rwa [aeval_rename] at h
  have h_card_hyp_152 : Fintype.card (Option (Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) ⊕ Fin Γ.a)) ≤
      G^[6] m := by
    have hp : Γ.p ≤ G m := by have := Γ.card; omega
    have h_step_hyp_16280 : S.ω.g ≤ G m := hg1.trans (hlt m).le
    have h1 : Γ.p * S.ω.g ≤ G^[2] m := (hsum 1 m Γ.p S.ω.g hp h_step_hyp_16280).2.1
    have norm_le_lem_480 : S.r + 1 ≤ G^[2] m := hr1.trans ((hlt m).le.trans (h_step_hyp_28920 1 2 m m (by norm_num) le_rfl))
    have h2 : N * (S.r + 1) ≤ G^[3] m := (hsum 2 m N (S.r + 1) h_abs_le_hyp_192 norm_le_lem_480).2.1
    have h3 : Γ.p * S.ω.g + N * (S.r + 1) ≤ G^[4] m :=
      (hsum 3 m _ _ (h1.trans (h_step_hyp_28920 2 3 m m (by norm_num) le_rfl)) h2).1
    have ha' : Γ.a + (S.r + 1) + 1 ≤ G^[4] m := by
      have hca := Γ.card
      have := (hsum 1 m (Γ.a + (S.r + 1)) 1 (show Γ.a + (S.r + 1) ≤ G m by omega) ((Nat.zero_lt_of_lt (hlt m)))).1
      exact this.trans (h_step_hyp_28920 2 4 m m (by norm_num) le_rfl)
    have h5 : Γ.p * S.ω.g + N * (S.r + 1) + (Γ.a + (S.r + 1) + 1) ≤ G^[5] m := (hsum 4 m _ _ h3 ha').1
    simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
    have h_le_hyp_344 : G^[5] m ≤ G^[6] m := h_step_hyp_28920 5 6 m m (by norm_num) le_rfl
    linarith
  have hM : ∀ g'', g'' ≤ G^[6] m → G (G^[5] m + g'' + Fintype.card
      (Option (Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) ⊕ Fin Γ.a))) ≤ G^[50] m := by
    intro g'' h_step_hyp_31432
    have core_arithmetic_eq_lem_23628 := (hsum 6 m _ _ (h_step_hyp_28920 5 6 m m (by norm_num) le_rfl) h_step_hyp_31432).1
    have h7 := (hsum 7 m _ _ core_arithmetic_eq_lem_23628 (h_card_hyp_152.trans (h_step_hyp_28920 6 7 m m (by norm_num) le_rfl))).1
    calc _ ≤ G (G^[8] m) := hG.1 h7
      _ = G^[9] m := (Function.iterate_succ_apply' G 8 m).symm
      _ ≤ G^[50] m := h_step_hyp_28920 9 50 m m (by norm_num) le_rfl
  have coeff_ne_zero_of_val_lem : ∀ (f : MvPolynomial (Option (Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) ⊕ Fin Γ.a)) ℤ)
      (g'' : ℕ), g'' ≤ G^[6] m → Bounded2 g'' f → aeval wt f ≠ 0 → aeval IsPolynomialRingsLtPred96 f ≠ 0 :=
    fun f g'' hg hf hfw => polynomial_rings_prop_of_mvpoly_poly_lem_796 hG (hM g'' hg) W polynomial_rings_eq_lem_7034 h_eq_hyp_1274 core_arithmetic_le_lem_6802 dens h_step_hyp_14220 wt h_mem_hyp_1898 hwt f hf hfw
  let x' : Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) → F := fun i => IsPolynomialRingsLtPred96 (some (Sum.inl i))
  have h_step_hyp_51864 : Specialises W' x' := by
    intro f hf
    have h := h_step_hyp_41148 (rename (some ∘ Sum.inl) f) (by
      rw [aeval_rename]
      change aeval (algebraMap C Ω ∘ W') f = 0
      rw [aeval_algebraMap_apply, hf, map_zero])
    rwa [aeval_rename] at h
  have h_step_hyp_20874 : G (G^[3] m) ≤ G^[5] m := by
    rw [← Function.iterate_succ_apply' G 3 m]
    exact h_step_hyp_28920 4 5 m m (by norm_num) le_rfl
  have h_not_hyp_74 : aeval x' hh ≠ 0 := by
    have h := coeff_ne_zero_of_val_lem (rename (some ∘ Sum.inl) hh) (G (G^[3] m)) (h_step_hyp_20874.trans (h_step_hyp_28920 5 6 m m (by norm_num) le_rfl))
      (h_step_hyp_32836.rename _) (by
        rw [aeval_rename]
        change aeval (algebraMap C Ω ∘ W') hh ≠ 0
        rw [aeval_algebraMap_apply]
        exact fun h => h_log_height_hyp_20 ((map_eq_zero_iff _ (algebraMap C Ω).injective).1 h))
    rwa [aeval_rename] at h
  have h_step_hyp_862 : ∀ w ∉ (∅ : Finset (FinitePlace F)),
      ∃ j, IsFinPlacePropPred2 S.ω.Λ w fun l => x' (some (.inr (j, l))) := by
    intro w _
    refine ⟨⟨0, hN⟩, ?_⟩
    have h1 : x' (some (.inr (⟨0, hN⟩, h_step_hyp_44458 ⟨0, hN⟩))) = 1 := by
      have h := h_step_hyp_51864 (X (some (.inr (⟨0, hN⟩, h_step_hyp_44458 ⟨0, hN⟩))) - 1) (by
        simp only [map_sub, aeval_X, map_one]
        exact sub_eq_zero.2 (hy ⟨0, hN⟩).2.2.1.2.1)
      simpa [sub_eq_zero] using h
    obtain ⟨l, -, hl⟩ := Finset.exists_max_image Finset.univ
      (fun l => w (x' (some (.inr (⟨0, hN⟩, l))))) Finset.univ_nonempty
    refine ⟨l, hΛ l, fun h0 => ?_, fun l' => hl l' (Finset.mem_univ _)⟩
    have h_deriv_hyp_28 : x' (some (.inr (⟨0, hN⟩, l))) = 0 := h0
    have h2 := hl (h_step_hyp_44458 ⟨0, hN⟩) (Finset.mem_univ _)
    rw [h1, h_deriv_hyp_28, map_one, map_zero] at h2
    norm_num at h2
  have hbound := h_step_hyp_9692 F x' h_step_hyp_51864 h_not_hyp_74 ∅ h_step_hyp_862
  rw [Finset.sum_empty, mul_zero, zero_add] at hbound
  set d := finrank ℚ F
  have hD : (1 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)| := by
    have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
    linarith [Real.log_nonneg h1]
  have h_le_hyp_10114 : d ≤ G^[5] (m + d) := (by omega : d ≤ m + d).trans (h_step_hyp_28920 0 5 (m + d) (m + d) (by norm_num) le_rfl)
  have h_eq_hyp_7670 : G (G^[3] m + d) ≤ G^[5] (m + d) := by
    have h3 : G^[3] m ≤ G^[3] (m + d) := h_step_hyp_28920 3 3 m (m + d) le_rfl (by omega)
    have h_poly_hyp_102 : d ≤ G^[3] (m + d) := (by omega : d ≤ m + d).trans (h_step_hyp_28920 0 3 (m + d) (m + d) (by norm_num) le_rfl)
    have h4 := (hsum 3 (m + d) _ _ h3 h_poly_hyp_102).1
    exact (hsum 4 (m + d) _ _ h4 h4).2.2.2.2.2
  have hB : ∀ i, logHeight₁ (x' i) ≤ (G (G^[3] m + d) : ℝ) * (1 + Real.log |(discr F : ℝ)|) := fun i =>
    (Finset.single_le_sum (fun j _ => Height.zero_le_logHeight₁ (x' j)) (Finset.mem_univ i)).trans hbound
  have h_discr_log_le_hyp_4 : (G (G^[3] m + d) : ℝ) * (1 + Real.log |(discr F : ℝ)|) ≤
      (G^[30] (m + d) : ℝ) * (1 + Real.log |(discr F : ℝ)|) := by
    refine mul_le_mul_of_nonneg_right ?_ (by linarith)
    exact_mod_cast h_eq_hyp_7670.trans (h_step_hyp_28920 5 30 (m + d) (m + d) (by norm_num) le_rfl)
  have heq : ∀ q q', wt q = wt q' → IsPolynomialRingsLtPred96 q = IsPolynomialRingsLtPred96 q' := fun q q' h => artin_galois_eq_lem_6506 h_step_hyp_41148 h
  show logHeight₁ (IsPolynomialRingsLtPred96 none) ≤ _
  rcases ht with rfl | ⟨i, rfl⟩ | ⟨i, c, rfl⟩
  · rw [heq none (some (Sum.inl none)) (IsScalarTower.algebraMap_apply S.k C Ω θ)]
    exact (hB none).trans h_discr_log_le_hyp_4
  swap
  · rw [heq none (some (Sum.inl (some (Sum.inl (i, c))))) (IsScalarTower.algebraMap_apply S.E C Ω (Γ.lam i c))]
    exact (hB _).trans h_discr_log_le_hyp_4
  ·
    rw [heq none (some (Sum.inr i)) rfl]
    let zmodDef_270 : Fin N × Fin (S.r + 1) → Option (Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) ⊕ Fin Γ.a) :=
      fun q => some (Sum.inl (some (Sum.inr q)))
    have h_card_hyp_50 : Γ.a + Fintype.card (Fin N × Fin (S.r + 1)) + 1 ≤ G^[4] m := by
      have norm_le_lem_480 : S.r + 1 ≤ G^[2] m := hr1.trans ((hlt m).le.trans (h_step_hyp_28920 1 2 m m (by norm_num) le_rfl))
      have h2 : N * (S.r + 1) ≤ G^[3] m := (hsum 2 m N (S.r + 1) h_abs_le_hyp_192 norm_le_lem_480).2.1
      have hca := Γ.card
      have ha' : Γ.a + 1 ≤ G^[3] m :=
        ((hsum 1 m Γ.a 1 (show Γ.a ≤ G m by omega) (Nat.zero_lt_of_lt (hlt m))).1).trans
          (h_step_hyp_28920 2 3 m m (by norm_num) le_rfl)
      have h4 : N * (S.r + 1) + (Γ.a + 1) ≤ G^[4] m := (hsum 3 m _ _ h2 ha').1
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      linarith
    obtain ⟨h_step_hyp_17918, h_step_hyp_20906, h_step_hyp_58362, h_step_hyp_18228⟩ := mvpoly_poly_exists_of_card_lem_4 hT.1 hG (E := S.E) Γ.u hu
      (fun q : Fin N × Fin (S.r + 1) => y q.1 q.2) h_card_hyp_50
      (fun q => ((hy q.1).2.2.2.1 q.2).1.mono h_le_hyp_12202) (fun D hD => h_step_hyp_18390 D fun j l => hD (j, l)) i
    have h_exp_le_hyp_22 : G (G (G^[4] m)) ≤ G^[6] m := by
      rw [← Function.iterate_succ_apply' G 4 m, ← Function.iterate_succ_apply' G 5 m]
    have h_step_hyp_24350 : AbcStatement.ht (IsPolynomialRingsLtPred96 (some (Sum.inr i))) ≤
        G (G (G (G^[4] m))) * (1 + ∑ q, AbcStatement.ht (IsPolynomialRingsLtPred96 (zmodDef_270 q))) := by
      refine hT.2.2.2.2.2.2.1 _ F _ (fun q => IsPolynomialRingsLtPred96 (zmodDef_270 q)) _ h_step_hyp_17918 h_step_hyp_20906 ?_ ?_
      · obtain ⟨k, hk⟩ := h_step_hyp_58362
        refine ⟨k, ?_⟩
        have h := coeff_ne_zero_of_val_lem (rename zmodDef_270 (h_step_hyp_17918.coeff k)) _ h_exp_le_hyp_22 ((h_step_hyp_20906.2 k).rename _) (by
          rw [aeval_rename]
          change aeval (algebraMap C Ω ∘ fun q : Fin N × Fin (S.r + 1) => y q.1 q.2) _ ≠ 0
          rw [aeval_algebraMap_apply]
          exact fun h => hk ((map_eq_zero_iff _ (algebraMap C Ω).injective).1 h))
        rwa [aeval_rename] at h
      · have h_step_hyp_61992 := eval₂_map (algebraMap C Ω) (fun q : Fin N × Fin (S.r + 1) => y q.1 q.2) h_step_hyp_17918 (Γ.u i) h_step_hyp_18228
        have hs := hsub (fun o : Option (Fin N × Fin (S.r + 1)) => o.elim (some (Sum.inr i)) zmodDef_270)
        rw [show wt ∘ (fun o : Option (Fin N × Fin (S.r + 1)) => o.elim (some (Sum.inr i)) zmodDef_270) =
            fun o => o.elim (wt (some (Sum.inr i))) (wt ∘ zmodDef_270) from funext fun o => by cases o <;> rfl,
          show IsPolynomialRingsLtPred96 ∘ (fun o : Option (Fin N × Fin (S.r + 1)) => o.elim (some (Sum.inr i)) zmodDef_270) =
            fun o => o.elim (IsPolynomialRingsLtPred96 (some (Sum.inr i))) (IsPolynomialRingsLtPred96 ∘ zmodDef_270) from funext fun o => by cases o <;> rfl] at hs
        exact artin_galois_eq_zero_of_mvpoly_poly_lem_4 hs h_step_hyp_17918 h_step_hyp_61992
    have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
    have hdl : ∀ z : F, logHeight₁ z = (d : ℝ) * AbcStatement.ht z := fun z => by
      show _ = (d : ℝ) * (logHeight₁ z / d)
      field_simp
    have hY : (d : ℝ) * ∑ q, AbcStatement.ht (IsPolynomialRingsLtPred96 (zmodDef_270 q)) ≤ (G (G^[3] m + d) : ℝ) * (1 + Real.log |(discr F : ℝ)|) := by
      have matrix_linear_eq_lem_662 : (d : ℝ) * ∑ q, AbcStatement.ht (IsPolynomialRingsLtPred96 (zmodDef_270 q)) = ∑ q, logHeight₁ (x' (some (Sum.inr q))) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun q _ => (hdl _).symm
      have h_log_height_sum_hyp_6 : ∑ q, logHeight₁ (x' (some (Sum.inr q))) ≤ ∑ j, logHeight₁ (x' j) := by
        rw [Fintype.sum_option, Fintype.sum_sum_type]
        have h1 := Height.zero_le_logHeight₁ (x' none)
        have h2 : 0 ≤ ∑ c, logHeight₁ (x' (some (Sum.inl c))) :=
          Finset.sum_nonneg fun _ _ => Height.zero_le_logHeight₁ _
        linarith
      rw [matrix_linear_eq_lem_662]
      exact h_log_height_sum_hyp_6.trans hbound
    have h7 : G (G (G (G^[4] m))) ≤ G^[7] (m + d) := by
      rw [← Function.iterate_succ_apply' G 4 m, ← Function.iterate_succ_apply' G 5 m,
        ← Function.iterate_succ_apply' G 6 m]
      exact h_step_hyp_28920 7 7 m (m + d) le_rfl (by omega)
    have h_step_hyp_60994 : d + G (G^[3] m + d) ≤ G^[7] (m + d) :=
      ((hsum 5 (m + d) _ _ h_le_hyp_10114 h_eq_hyp_7670).1).trans (h_step_hyp_28920 6 7 (m + d) (m + d) (by norm_num) le_rfl)
    have mvpoly_poly_tot_deg_le_lem_206 : G (G (G (G^[4] m))) * (d + G (G^[3] m + d)) ≤ G^[30] (m + d) :=
      ((hsum 7 (m + d) _ _ h7 h_step_hyp_60994).2.1).trans (h_step_hyp_28920 8 30 (m + d) (m + d) (by norm_num) le_rfl)
    have h_ideal_norm_ideal_eq_hyp_10 : ((G (G (G (G^[4] m))) : ℕ) : ℝ) * ((d : ℝ) + G (G^[3] m + d)) ≤ G^[30] (m + d) := by
      exact_mod_cast mvpoly_poly_tot_deg_le_lem_206
    set L := 1 + Real.log |(discr F : ℝ)|
    set matrix_linear_eq_lem_266 : ℝ := ((G (G (G (G^[4] m))) : ℕ) : ℝ)
    have h_le_hyp_12866 : 0 ≤ matrix_linear_eq_lem_266 := Nat.cast_nonneg _
    have core_arithmetic_exists_lem_828 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
    calc logHeight₁ (IsPolynomialRingsLtPred96 (some (Sum.inr i))) = (d : ℝ) * AbcStatement.ht (IsPolynomialRingsLtPred96 (some (Sum.inr i))) := hdl _
      _ ≤ (d : ℝ) * (matrix_linear_eq_lem_266 * (1 + ∑ q, AbcStatement.ht (IsPolynomialRingsLtPred96 (zmodDef_270 q)))) := mul_le_mul_of_nonneg_left h_step_hyp_24350 core_arithmetic_exists_lem_828
      _ = matrix_linear_eq_lem_266 * ((d : ℝ) + (d : ℝ) * ∑ q, AbcStatement.ht (IsPolynomialRingsLtPred96 (zmodDef_270 q))) := by ring
      _ ≤ matrix_linear_eq_lem_266 * ((d : ℝ) * L + (G (G^[3] m + d) : ℝ) * L) := by
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ hY) h_le_hyp_12866
        nlinarith
      _ = (matrix_linear_eq_lem_266 * ((d : ℝ) + G (G^[3] m + d))) * L := by ring
      _ ≤ (G^[30] (m + d) : ℝ) * L := mul_le_mul_of_nonneg_right h_ideal_norm_ideal_eq_hyp_10 (by linarith)

end Corollaries.LogCotangent
