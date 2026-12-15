import Proofs.WittSubspace.WittSubspaceNs138DefsPrime202
import Proofs.WittSubspace.WittSubspaceNs1134WittSubspace818Part2

section

noncomputable section
namespace ExplicitBounds.PolynomialRingsNs1930.WittSubspaceNs138
open Arithmetic2 Arithmetic2.V MvPolynomial WittJetPolynomials PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 Arithmetic2.V.EffectiveForm
open PolynomialRingsNs1930.WittSubspaceNs138.WittSubspaceNs1134

variable {p : ℕ} [Fact p.Prime] {m : ℕ}

omit [Fact p.Prime] in
private theorem witt_subspace_iff_lem_42 {κ S : Type} [CommRing S] {t : ℕ} {P : CoreArithmeticNs16 S fun _ : κ => m + 1} :
    P ∈ idealDef_272 p m κ S t ↔ WittSubspaceWeightNs2 p m t P :=
  Iff.rfl

omit [Fact p.Prime] in
private theorem witt_subspace_prop_lem_458 {μ ν Ω : Type} [Field Ω] (q : CoreArithmeticNs16 Ω fun _ : μ => m + 1) :
    polyDef_120 p m μ ν Ω (rename (polyDef_122 (m := m) (ν := ν)) q) =
      Polynomial.C (rename (polyDef_122 (m := m) (ν := ν)) q) := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [polyDef_120]
  | add q r hq hr => simp only [map_add, hq, hr]
  | mul_X q v hq =>
    rw [map_mul, map_mul, hq, rename_X, map_mul]
    congr 1
    rw [polyDef_120, aeval_X]
    simp [polyDef_122]

private theorem witt_teichmuller_poly_eq_lem_6 {μ ν Ω : Type} [Field Ω] (k : ν) :
    WittVector.map (polyDef_120 p m μ ν Ω).toRingHom
        (PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.threeSiteGhzOrWittVar p (fun _ : μ ⊕ ν => m + 1) Ω (.inr k)) =
      WittVector.teichmuller p Polynomial.X *
        WittVector.map Polynomial.C
          (PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.threeSiteGhzOrWittVar p (fun _ : μ ⊕ ν => m + 1) Ω (.inr k)) := by
  ext n
  rw [WittJetPolynomials.witt_teichmuller_coeff_eq_lem_30, WittVector.map_coeff, WittVector.map_coeff]
  simp only [PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.threeSiteGhzOrWittVar, WittVector.coeff_mk]
  split_ifs with h
  · simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, polyDef_120]
    erw [aeval_X]
    rfl
  · simp

private theorem witt_prop_lem_46 {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (f : A →+* B)
    (g : B →+* C) :
    (WittVector.map (p := p) g).comp (WittVector.map f) = WittVector.map (g.comp f) := by
  ext w n
  simp [WittVector.map_coeff]

private theorem witt_eq_of_mvpoly_lem_50 {K ι A B : Type} [Field K] [CommRing A] [CommRing B] [Algebra K A]
    [Algebra K B] (φ : A →+* B) (hφ : φ.comp (algebraMap K A) = algebraMap K B) (z : ArtinGaloisNs1088 p ι A)
    (f : MvPolynomial ι (WittVector p K)) :
    WittVector.map φ (WittSubspaceNs940.wittMvpolyPolyDef_6 p K z f) = WittSubspaceNs940.wittMvpolyPolyDef_6 p K
        (fun l => WittVector.map φ (z l)) f := by
  simp only [WittSubspaceNs940.wittMvpolyPolyDef_6, coe_eval₂Hom]
  rw [eval₂_comp_left, witt_prop_lem_46, hφ]
  rfl

omit [Fact p.Prime] in
private theorem poly_eq_lem_322 {μ ν Ω : Type} [Field Ω] (b : CombinatoricsGraphNs4 fun _ : μ ⊕ ν => m + 1)
    (c : Ω) :
    polyDef_120 p m μ ν Ω (monomial b c) = Polynomial.monomial (polynomialRingsDef_872 p m b) (monomial b c) := by
  classical
  rw [polyDef_120, aeval_monomial, monomial_eq, polynomialRingsDef_872, Finsupp.weight_apply]
  simp only [Finsupp.prod, Finsupp.sum, mul_pow, Finset.prod_mul_distrib, ← pow_mul,
    Finset.prod_pow_eq_pow_sum, smul_eq_mul]
  rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_prod]
  simp only [map_pow, Polynomial.algebraMap_apply, algebraMap_eq]
  rw [Finset.sum_congr rfl fun i _ => mul_comm _ _]
  ring

omit [Fact p.Prime] in
private theorem coeff_eq_lem_578 {μ ν Ω : Type} [Field Ω] (P : CoreArithmeticNs16 Ω fun _ : μ ⊕ ν => m + 1)
    (k : ℕ)
    (a : CombinatoricsGraphNs4 fun _ : μ ⊕ ν => m + 1) :
    ((polyDef_120 p m μ ν Ω P).coeff k).coeff a = if polynomialRingsDef_872 p m a = k then P.coeff a else 0 := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial b c =>
    rw [poly_eq_lem_322, Polynomial.coeff_monomial, coeff_monomial]
    by_cases hab : b = a
    · subst hab
      by_cases hk : polynomialRingsDef_872 p m b = k <;> simp [hk]
    · split_ifs <;> simp_all
  | add P P' hP hP' =>
    simp only [map_add, Polynomial.coeff_add] at hP hP' ⊢
    split_ifs with hk <;> simp_all

private theorem witt_eq_of_mvpoly_lem_30 {K μ ν ι Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [Fintype ν]
    (f : MvPolynomial ι (WittVector p K)) (x₀ : ArtinGaloisNs1088 p ι (CoreArithmeticNs16 Ω fun _ : μ => m + 1)) (c' : ι → ν → Ω)
    (t j : ℕ) (hj : j ≤ m) (hx₀ : ∀ r ≤ m, WittSubspaceWeightNs2 p m t ((WittSubspaceNs940.wittMvpolyPolyDef_6 p K x₀ f).coeff r)) :
    (WittSubspaceNs940.wittMvpolyPolyDef_6 p K
        (fun l => WittVector.map (rename (polyDef_122 (m := m) (ν := ν))).toRingHom (x₀ l) +
      ∑ k : ν, WittVector.teichmuller p (C (c' l k)) *
        threeSiteGhzOrWittVar p (fun _ : μ ⊕ ν => m + 1) Ω (.inr k)) f).coeff j ∈
      idealDef_182 p m μ ν Ω t (p ^ j) := by
  classical
  set R := CoreArithmeticNs16 Ω fun _ : μ ⊕ ν => m + 1
  set core_arithmetic_eq_lem_22754 : (CoreArithmeticNs16 Ω fun _ : μ => m + 1) →ₐ[Ω] R := rename (polyDef_122 (m := m) (ν := ν))
  set x₁ : ArtinGaloisNs1088 p ι R := fun l => WittVector.map core_arithmetic_eq_lem_22754.toRingHom (x₀ l) with hx₁
  set y : ArtinGaloisNs1088 p ι R := fun l => ∑ k : ν, WittVector.teichmuller p (C (c' l k)) *
    threeSiteGhzOrWittVar p (fun _ : μ ⊕ ν => m + 1) Ω (.inr k) with hy
  have h_eq_hyp_8304 : (polyDef_120 p m μ ν Ω).toRingHom.comp (algebraMap K R) =
      algebraMap K (Polynomial R) := by
    refine RingHom.ext fun a => ?_
    change polyDef_120 p m μ ν Ω (algebraMap K R a) = _
    rw [IsScalarTower.algebraMap_apply K Ω R, AlgHom.commutes, ← IsScalarTower.algebraMap_apply]
  have hCK : (Polynomial.C : R →+* Polynomial R).comp (algebraMap K R) =
      algebraMap K (Polynomial R) := by
    ext a
    simp [Polynomial.algebraMap_apply]
  have hRK : core_arithmetic_eq_lem_22754.toRingHom.comp (algebraMap K (CoreArithmeticNs16 Ω fun _ : μ => m + 1)) = algebraMap K R := by
    ext a
    simp [core_arithmetic_eq_lem_22754, IsScalarTower.algebraMap_apply K Ω R]
  have matrix_linear_exists_lem_288 : (fun l => WittVector.map (polyDef_120 p m μ ν Ω).toRingHom (x₁ l + y l)) =
      (fun l => WittVector.map Polynomial.C (x₁ l)) +
        fun l => WittVector.teichmuller p Polynomial.X * WittVector.map Polynomial.C (y l) := by
    funext l
    rw [map_add, Pi.add_apply]
    congr 1
    · refine WittVector.ext fun n => ?_
      simp only [x₁, WittVector.map_coeff, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      exact witt_subspace_prop_lem_458 _
    · simp only [y, map_sum, map_mul, WittVector.map_teichmuller, witt_teichmuller_poly_eq_lem_6,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hc : (polyDef_120 p m μ ν Ω).toRingHom (C (c' l k)) = Polynomial.C (C (c' l k)) := by
        simp [polyDef_120, Polynomial.algebraMap_apply]
      rw [hc, mul_left_comm]
  set A : WittVector p (Polynomial R) :=
    eval₂ (WittVector.map (algebraMap K (Polynomial R)))
      (fun l => WittVector.map Polynomial.C (x₁ l)) f
  set B : WittVector p (Polynomial R) :=
    WittVector.map (polyDef_120 p m μ ν Ω).toRingHom (WittSubspaceNs940.wittMvpolyPolyDef_6 p K (x₁ + y) f)
  have hB : B = eval₂ (WittVector.map (algebraMap K (Polynomial R)))
      ((fun l => WittVector.map Polynomial.C (x₁ l)) +
        fun l => WittVector.teichmuller p Polynomial.X * WittVector.map Polynomial.C (y l)) f := by
    simp only [B]
    rw [witt_eq_of_mvpoly_lem_50 _ h_eq_hyp_8304, ← matrix_linear_exists_lem_288]
    rfl
  have hdiff : B - A ∈ Ideal.span {WittVector.teichmuller p (Polynomial.X : Polynomial R)} := by
    rw [hB]
    exact witt_subspace_mem_of_mvpoly_poly_lem_136 _ _ _ _
      (fun l => Ideal.mem_span_singleton'.2 ⟨_, mul_comm _ _⟩) f
  obtain ⟨g, hg⟩ := Ideal.mem_span_singleton'.1 hdiff
  have hA : A = WittVector.map Polynomial.C
      (WittVector.map core_arithmetic_eq_lem_22754.toRingHom (WittSubspaceNs940.wittMvpolyPolyDef_6 p K x₀ f)) := by
    rw [witt_eq_of_mvpoly_lem_50 _ hRK, witt_eq_of_mvpoly_lem_50 _ hCK]
    rfl
  set I := Ideal.map (Polynomial.C : R →+* Polynomial R) (idealDef_272 p m (μ ⊕ ν) Ω t)
  have h_le_hyp_10526 : ∀ r ≤ j, (WittVector.map (Ideal.Quotient.mk I) A).coeff r = 0 := by
    intro r hr
    rw [hA, WittVector.map_coeff, WittVector.map_coeff, WittVector.map_coeff,
      Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_map_of_mem _ (witt_subspace_iff_lem_42.2 (witt_subspace_prop_lem_956 (hx₀ r (hr.trans hj))))
  have h_step_hyp_25968 : Ideal.Quotient.mk I (B.coeff j) =
      Ideal.Quotient.mk I (Polynomial.X ^ p ^ j * g.coeff j) := by
    have hBA : B = A + WittVector.teichmuller p Polynomial.X * g := by
      rw [mul_comm, hg]; ring
    rw [← WittVector.map_coeff, hBA, map_add, coeff_eq_of_witt_lem _ _ _ h_le_hyp_10526,
      WittVector.map_coeff, WittJetPolynomials.witt_teichmuller_coeff_eq_lem_30]
  have hmem : B.coeff j - Polynomial.X ^ p ^ j * g.coeff j ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, h_step_hyp_25968, sub_self]
  have h_step_hyp_40716 : B.coeff j = polyDef_120 p m μ ν Ω ((WittSubspaceNs940.wittMvpolyPolyDef_6 p K (x₁ + y) f).coeff j) := by
    simp only [B, WittVector.map_coeff]
    rfl
  rw [supp_iff_lem_34]
  intro a ha
  rcases le_or_gt (p ^ j) (polynomialRingsDef_872 p m a) with hle | hlt
  · exact Or.inl hle
  right
  have hc := coeff_eq_lem_578 (p := p) ((WittSubspaceNs940.wittMvpolyPolyDef_6 p K (x₁ + y) f).coeff j) (polynomialRingsDef_872
      p m a) a
  simp only [ite_true] at hc
  have hk : (polyDef_120 p m μ ν Ω ((WittSubspaceNs940.wittMvpolyPolyDef_6 p K (x₁ + y) f).coeff j)).coeff (polynomialRingsDef_872 p m
      a) =
      (B.coeff j - Polynomial.X ^ p ^ j * g.coeff j).coeff (polynomialRingsDef_872 p m a) := by
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow_mul', h_step_hyp_40716]
    simp [not_le.2 hlt]
  have hab : WittSubspaceWeightNs2 p m t ((B.coeff j - Polynomial.X ^ p ^ j * g.coeff j).coeff (polynomialRingsDef_872 p m a)) :=
    witt_subspace_iff_lem_42.1 (Ideal.mem_map_C_iff.1 hmem _)
  refine hab a ?_
  rw [mem_support_iff, ← hk, hc]
  exact mem_support_iff.1 ha

private theorem witt_coeff_eq_of_mvpoly_lem_14 {K Ω ι : Type} [Field K] [Field Ω] [Algebra K Ω]
    (x : ArtinGaloisNs1088 p ι Ω) (P : MvPolynomial ι (WittVector p K)) :
    aeval (fun l => (x l).coeff 0)
        ((P.map (WittVector.map (algebraMap K Ω))).map WittVector.constantCoeff) =
      (WittSubspaceNs940.wittMvpolyPolyDef_6 p K x P).coeff 0 := by
  rw [aeval_def, eval₂_map, eval₂_map, ← WittVector.constantCoeff_apply, WittSubspaceNs940.wittMvpolyPolyDef_6,
      coe_eval₂Hom,
    eval₂_comp_left, Algebra.algebraMap_self, RingHom.id_comp]
  rfl

private theorem witt_subspace_eq_of_witt_mvpoly_lem_32 {K Ω σ ν : Type} [Field K] [Field Ω] [Algebra K Ω] [Fintype σ]
    [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
    (x : ArtinGaloisNs1088 p (σ ⊕ ν) Ω) (h0 : ∀ i, (WittSubspaceNs940.wittMvpolyPolyDef_6 p K x (ρ i)).coeff 0 = 0)
    (matrix_eq_zero_lem_168 : (WittSubspaceNs940.wittMvpolyPolyDef_6 p K x (matrixDetDerivDef ρ)).coeff 0 ≠ 0) :
    IsMvpolyPolyPropPred238 (Finset.univ.map Function.Embedding.inl)
      (fun i => (wittMvpolyPolyDef_22 (Ω := Ω) ρ i).map WittVector.constantCoeff) fun l => (x l).coeff 0 := by
  refine ⟨fun i hi => ?_, fun v core_arithmetic_eq_lem_15176 hsum => ?_⟩
  · cases i with
    | inl s => exact absurd (by simp) hi
    | inr i => simpa [wittMvpolyPolyDef_22, witt_coeff_eq_of_mvpoly_lem_14] using h0 i
  · let φ : MvPolynomial (σ ⊕ ν) (WittVector p K) →+* Ω :=
      WittVector.constantCoeff.comp (WittSubspaceNs940.wittMvpolyPolyDef_6 p K x)
    let N : Matrix ν ν Ω := Matrix.of fun i j => φ (pderiv (.inr j) (ρ i))
    have diff_det_eq_of_matrix_lem_6 : N.det ≠ 0 := by
      have h1 : φ (matrixDetDerivDef ρ) = N.det := by
        rw [matrixDetDerivDef, RingHom.map_det]
        rfl
      rw [← h1]
      simpa [φ, WittVector.constantCoeff_apply] using matrix_eq_zero_lem_168
    have hN : N.mulVec (fun j => v (.inr j)) = 0 := by
      funext i
      have h := hsum (.inr i) (by simp)
      simp only [wittMvpolyPolyDef_22, Sum.elim_inr, pderiv_map, Fintype.sum_sum_type,
        witt_coeff_eq_of_mvpoly_lem_14] at h
      have hl : ∀ s, v (.inl s) = 0 := fun s => core_arithmetic_eq_lem_15176 _ (by simp)
      simp only [hl, zero_mul, Finset.sum_const_zero, zero_add] at h
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, N, φ, RingHom.coe_comp,
        Function.comp_apply, WittVector.constantCoeff_apply, Pi.zero_apply]
      rw [← h]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    have hz := Matrix.eq_zero_of_mulVec_eq_zero diff_det_eq_of_matrix_lem_6 hN
    funext l
    cases l with
    | inl s => exact core_arithmetic_eq_lem_15176 _ (by simp)
    | inr j => exact congrFun hz j

private theorem witt_subspace_le_lem_684 {μ ν : Type} (v : ConvexMeasureNs106 fun _ : μ ⊕ ν => m + 1) :
    1 ≤ primeDef_202 p m v.1.2 := by
  have h2 : v.1.2 < m + 1 := v.2
  have hp := (Fact.out : p.Prime).pos
  unfold primeDef_202
  exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (pow_pos hp _).ne' (by omega))

private theorem witt_subspace_le_lem_1056 {μ ν : Type} {b : CombinatoricsGraphNs4 fun _ : μ ⊕ ν => m + 1}
    (hb : b ≠ 0) :
    1 ≤ Finsupp.weight (fun v : ConvexMeasureNs106 fun _ : μ ⊕ ν => m + 1 => primeDef_202 p m v.1.2) b := by
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := Finsupp.ne_iff.mp hb
  have abs_sum_le_lem_246 : b v ≠ 0 := by simpa using core_arithmetic_eq_lem_15176
  have hv' : v ∈ b.support := Finsupp.mem_support_iff.mpr abs_sum_le_lem_246
  rw [Finsupp.weight_apply, Finsupp.sum]
  calc 1 ≤ b v • primeDef_202 p m v.1.2 := by
        simp only [smul_eq_mul]
        exact Nat.one_le_iff_ne_zero.mpr
          (Nat.mul_ne_zero abs_sum_le_lem_246 (Nat.pos_iff_ne_zero.mp (witt_subspace_le_lem_684 v)))
    _ ≤ ∑ x ∈ b.support, b x • primeDef_202 p m x.1.2 :=
        Finset.single_le_sum (f := fun x => b x • primeDef_202 p m x.1.2)
          (fun _ _ => Nat.zero_le _) hv'

private theorem supp_le_lem_22 {μ ν Ω : Type} [Field Ω] {w d E : ℕ}
    (F u : CoreArithmeticNs16 Ω fun _ : μ ⊕ ν => m + 1) (hF : WittSubspaceWeightNs2 p m w F) (hu : constantCoeff u ≠ 0)
    (h : u ^ E * F ∈ idealDef_182 p m μ ν Ω (w + 1) d) :
    ∀ a ∈ (poly_tot_deg_mem_of_mvpoly_lem p m w F).support, d ≤ polynomialRingsDef_872 p m a := by
  classical
  intro a ha
  set wt : CombinatoricsGraphNs4 (fun _ : μ ⊕ ν => m + 1) →+ ℕ :=
    Finsupp.weight (fun v : ConvexMeasureNs106 fun _ : μ ⊕ ν => m + 1 => primeDef_202 p m v.1.2) with hwt
  have hmem : ∀ b ∈ (u ^ E * F).support, d ≤ polynomialRingsDef_872 p m b ∨ w + 1 ≤ wittSubspaceDef_818 p m b := h
  have hpa := mem_support_iff.mp ha
  rw [poly_tot_deg_mem_of_mvpoly_lem, coeff_weightedHomogeneousComponent] at hpa
  have hwa :
      (Finsupp.weight fun v : ConvexMeasureNs106 fun _ : μ ⊕ ν => m + 1 => primeDef_202 p m v.1.2) a = w := by
    by_contra hc
    exact hpa (ite_eq_right hc)
  rw [ite_eq_left hwa] at hpa
  have hcoeff : (u ^ E * F).coeff a = constantCoeff u ^ E * F.coeff a := by
    rw [coeff_mul, Finset.sum_eq_single (0, a)]
    · change (u ^ E).coeff 0 * F.coeff a = _
      rw [← map_pow]
      rfl
    · rintro ⟨b, c⟩ hbc coeff_ne_zero_of_val_lem
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hbc
      simp only at hbc
      by_cases hc : F.coeff c = 0
      · simp [hc]
      · exfalso
        have hb : b ≠ 0 := by
          rintro rfl
          rw [zero_add] at hbc
          exact coeff_ne_zero_of_val_lem (by rw [hbc])
        have h1 : 1 ≤ wt b := witt_subspace_le_lem_1056 (p := p) hb
        have h2 : w ≤ wt c := hF c (mem_support_iff.mpr hc)
        have h3 : wt a = wt b + wt c := by rw [← hbc, map_add]
        have h4 : wt a = w := hwa
        omega
    · intro h0
      exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add a)) h0
  have coeff_ne_zero_of_val_lem : (u ^ E * F).coeff a ≠ 0 := by
    rw [hcoeff]
    exact mul_ne_zero (pow_ne_zero _ hu) hpa
  rcases hmem a (mem_support_iff.mpr coeff_ne_zero_of_val_lem) with h1 | h1
  · exact h1
  · exfalso
    have h4 : wittSubspaceDef_818 p m a = w := hwa
    omega

private theorem witt_eq_of_mvpoly_lem_4 {K Ω ι : Type} [Field K] [Field Ω] [Algebra K Ω] (x : ArtinGaloisNs1088 p ι Ω)
    (P : MvPolynomial ι (WittVector p K)) :
    eval x (P.map (WittVector.map (algebraMap K Ω))) = WittSubspaceNs940.wittMvpolyPolyDef_6 p K x P := by
  rw [MvPolynomial.eval_map]
  rfl

private theorem witt_eq_of_mvpoly_lem_46 {K Ω ι κ : Type} [Field K] [Field Ω] [Algebra K Ω]
    (y : ArtinGaloisNs1088 p ι (CoreArithmeticNs16 Ω fun _ : κ => m + 1)) (P : MvPolynomial ι (WittVector p K)) :
    eval₂ (WittVector.map C) y (P.map (WittVector.map (algebraMap K Ω))) = WittSubspaceNs940.wittMvpolyPolyDef_6 p K y
        P := by
  rw [MvPolynomial.eval₂_map, witt_prop_lem_46]
  change _ = eval₂ (WittVector.map (algebraMap K _)) y P
  rw [IsScalarTower.algebraMap_eq K Ω (CoreArithmeticNs16 Ω fun _ : κ => m + 1), MvPolynomial.algebraMap_eq]

theorem witt_subspace_eq_lem_1914 : IsWittSubspaceEqPred882 := by
  intro h_finrank_le_hyp_46 h_finite_hyp_74 h_le_hyp_2940 p _ m θ K Ω σ ν μ _ _ _ _ _ _ _ _ _ _ ρ Q x v c w hV h_zmod_eq_hyp_14 h_exists_hyp_344 h_step_hyp_43010 h_log_hyp_526 I hI
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  have h0 : ∀ i, (WittSubspaceNs940.wittMvpolyPolyDef_6 p K x (ρ i)).coeff 0 = 0 := fun i =>
    (h_zmod_eq_hyp_14 i 0 (Nat.succ_pos m)).trans (WittVector.zero_coeff _ _ _)
  obtain ⟨x₀, h_step_hyp_16786, h_step_hyp_47216⟩ := h_le_hyp_2940 p m (w + 1) Ω (σ ⊕ ν) μ (Finset.univ.map Function.Embedding.inl)
    (wittMvpolyPolyDef_22 (Ω := Ω) ρ) x v (by
      rintro (s | i) hi
      · exact absurd (by simp) hi
      · simp only [wittMvpolyPolyDef_22, Sum.elim_inr, witt_eq_of_mvpoly_lem_4]
        exact h_zmod_eq_hyp_14 i)
    (witt_subspace_eq_of_witt_mvpoly_lem_32 ρ x h0 h_exists_hyp_344) (by
      rintro (s | i) hi k
      · exact absurd (by simp) hi
      · simp only [wittMvpolyPolyDef_22, Sum.elim_inr, MvPolynomial.pderiv_map, witt_eq_of_mvpoly_lem_4]
        exact h_step_hyp_43010 i k)
  have h_le_hyp_6196 : ∀ i, ∀ r ≤ m, WittSubspaceWeightNs2 p m (w + 1) ((WittSubspaceNs940.wittMvpolyPolyDef_6 p K x₀ (ρ i)).coeff r) := by
    intro i r hr
    have := h_step_hyp_47216 (.inr i) (by simp) r hr
    simp only [wittMvpolyPolyDef_22, Sum.elim_inr, witt_eq_of_mvpoly_lem_46] at this
    exact this
  let J₁ : σ ⊕ ν → μ ⊕ ν → Ω := fun l => Sum.elim 0 fun k => if l = .inr k then c k else 0
  have h_eq_hyp_6244 := (h_finrank_le_hyp_46 p m Ω (σ ⊕ ν) (μ ⊕ ν) 0 J₁).1
  have matrixLinearDef_1242 := witt_subspace_prop_lem_464 h_finrank_le_hyp_46 x (fun l => Sum.elim (v l) (0 : ν → Ω)) J₁ _ _
    (witt_eq_lem_222 (ν := ν) x v x₀ h_step_hyp_16786) h_eq_hyp_6244
  let x'' : ArtinGaloisNs1088 p (σ ⊕ ν) (CoreArithmeticNs16 Ω fun _ : μ ⊕ ν => m + 1) := fun l =>
    WittVector.map (rename (polyDef_122 (m := m) (ν := ν))).toRingHom (x₀ l) +
      ∑ k : ν, WittVector.teichmuller p (C (if l = .inr k then c k else 0)) *
        threeSiteGhzOrWittVar p (fun _ : μ ⊕ ν => m + 1) Ω (.inr k)
  have hx'' : ((fun l => WittVector.map (rename (polyDef_122 (m := m) (ν := ν))).toRingHom (x₀ l)) +
      fun l => WittVector.map C ((0 : ArtinGaloisNs1088 p (σ ⊕ ν) Ω) l) +
        ∑ k, WittVector.teichmuller p (C (J₁ l k)) *
        threeSiteGhzOrWittVar p (fun _ : μ ⊕ ν => m + 1) Ω k) = x'' := by
    funext l
    simp [x'', J₁, Fintype.sum_sum_type]
  have matrix_eq_zero_lem_168 : ((fun l => Sum.elim (v l) (0 : ν → Ω)) + J₁) =
      fun l => Sum.elim (v l) fun k => if l = .inr k then c k else 0 := by
    funext l k
    rcases k with a | k <;> simp [J₁]
  rw [hx'', matrix_eq_zero_lem_168] at matrixLinearDef_1242
  obtain ⟨h_step_hyp_53714, core_arithmetic_le_lem_6836⟩ := h_finite_hyp_74 p m K Ω (σ ⊕ ν) (μ ⊕ ν) Q x _ x'' w h_log_hyp_526 matrixLinearDef_1242
  rw [← core_arithmetic_le_lem_6836] at hI
  obtain ⟨E, hE⟩ := hV
  have h_exp_le_hyp_114 := Ideal.mem_map_of_mem (ev K (fun _ : σ ⊕ ν => m + 1) x'') hE
  rw [Ideal.map_span] at h_exp_le_hyp_114
  have hsub : Ideal.span (⇑(ev K (fun _ : σ ⊕ ν => m + 1) x'') ''
      (⇑(ev K (fun _ : ν => m + 1)
          fun i => WittSubspaceNs940.wittMvpolyPolyDef_6 p K (threeSiteGhzOrWittVar p (fun _ : σ ⊕ ν => m + 1) K) (ρ i)) ''
        {P | P ∈ IsSubmoduleAbsLePred4 p (fun _ : ν => m + 1) K 1 θ})) ≤ idealDef_182 p m μ ν Ω (w + 1) (θ * p ^ m) := by
    rw [Ideal.span_le]
    rintro _ ⟨_, ⟨P, hP, rfl⟩, rfl⟩
    have hcomp : ev K (fun _ : σ ⊕ ν => m + 1) x''
        (ev K (fun _ : ν => m + 1)
          (fun i => WittSubspaceNs940.wittMvpolyPolyDef_6 p K (threeSiteGhzOrWittVar p (fun _ : σ ⊕ ν => m + 1) K) (ρ i)) P) =
        aeval (fun u : ConvexMeasureNs106 fun _ : ν => m + 1 =>
            (WittSubspaceNs940.wittMvpolyPolyDef_6 p K x'' (ρ u.1.1)).coeff u.1.2) P := by
      have matrix_linear_eq_of_mvpoly_poly_lem_12 : ev K (fun _ : ν => m + 1)
          (fun i => WittSubspaceNs940.wittMvpolyPolyDef_6 p K (threeSiteGhzOrWittVar p (fun _ : σ ⊕ ν => m + 1) K) (ρ i)) P =
              aeval (fun u :
            ConvexMeasureNs106 fun _ : ν => m + 1 =>
              (WittSubspaceNs940.wittMvpolyPolyDef_6 p K (threeSiteGhzOrWittVar p
                  (fun _ : σ ⊕ ν => m + 1) K) (ρ u.1.1)).coeff u.1.2) P := rfl
      rw [matrix_linear_eq_of_mvpoly_poly_lem_12, MvPolynomial.comp_aeval_apply]
      refine congrArg (fun g => aeval g P) (funext fun u => ?_)
      exact coeff_eq_of_witt_mvpoly_lem_4 x'' (ρ u.1.1) (Nat.lt_succ_iff.mp u.2)
    rw [hcomp]
    exact witt_subspace_mem_lem_528 _ (fun u => witt_eq_of_mvpoly_lem_30 (ρ u.1.1) x₀ _ (w + 1) u.1.2
      (Nat.lt_succ_iff.mp u.2) (h_le_hyp_6196 u.1.1)) hP
  have hmem := hsub h_exp_le_hyp_114
  rw [map_mul, map_pow, coeff_eq_of_witt_mvpoly_lem_4 x'' (matrixDetDerivDef ρ) (Nat.zero_le m)] at hmem
  have hu : constantCoeff ((WittSubspaceNs940.wittMvpolyPolyDef_6 p K x'' (matrixDetDerivDef ρ)).coeff 0) ≠ 0 := by
    rw [coeff_eq_of_witt_mvpoly_lem_26 x _ x'' matrixLinearDef_1242]
    exact h_exists_hyp_344
  have := supp_le_lem_22 _ _ h_step_hyp_53714 hu hmem I hI
  rwa [sum_eq_lem_2140] at this

end ExplicitBounds.PolynomialRingsNs1930.WittSubspaceNs138
