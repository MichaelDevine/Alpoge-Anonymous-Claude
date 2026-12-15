module
public import Proofs.PolynomialRings.PolynomialRingsNs1904PolynomialRings1114
public import Proofs.CoreArithmetic.PolynomialRingsNs28CoreArithmeticEq

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.PolynomialRingsNs1904
open MvPolynomial Arithmetic2.V.EffectiveForm Arithmetic2.ArtinGaloisNs1256 Arithmetic2.MatrixLinearNs88 Fintype
open scoped Nat

variable {g M : ℕ}

private theorem witt_subspace_eq_lem_450 (d : ℕ) : WittSubspaceNs854 d (0 : WittSubspaceStruct322 g) := by
  simpa using witt_subspace_prop_lem_36 (g := g) (matrix_linear_eq_lem_8462 d)

private theorem witt_subspace_eq_lem_638 : WittSubspaceNs854 0 (1 : WittSubspaceStruct322 g) := by
  simpa using witt_subspace_prop_lem_36 (g := g) (matrix_linear_eq_lem_11614 (g := g) 1)

private theorem WittSubspaceNs854.witt_subspace_prop_lem_824 {d : ℕ} (q : ℚ) {x : WittSubspaceStruct322 g}
    (hx : WittSubspaceNs854 d x) : WittSubspaceNs854 d (algebraMap ℚ (WittSubspaceStruct322 g) q * x) := by
  have hq : algebraMap ℚ (WittSubspaceStruct322 g) q = algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g)
      (algebraMap ℂ (combinatoricsGraphDef_64 g) (algebraMap ℚ ℂ q)) :=
    congrArg (fun f : ℚ →+* WittSubspaceStruct322 g => f q) (RingHom.ext_rat _
      ((algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g)).comp ((algebraMap ℂ (combinatoricsGraphDef_64 g)).comp (algebraMap ℚ ℂ))))
  have h := (witt_subspace_prop_lem_36 (matrix_linear_eq_lem_11614 (g := g) (algebraMap ℚ ℂ q))).mul hx
  rwa [zero_add, ← hq] at h

private theorem WittSubspaceNs854.witt_subspace_prop_lem_772 {w : ℕ} {x : WittSubspaceStruct322 g} (hx : WittSubspaceNs854 w x)
    (n : ℕ) : WittSubspaceNs854 (n * w) (x ^ n) := by
  induction n with
  | zero =>
    rw [zero_mul, pow_zero]
    exact witt_subspace_eq_lem_638
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact ih.mul hx

private theorem WittSubspaceNs854.sum_prod_mem_lem_10 {ι : Type*} (t : Finset ι) (deg : ι → ℕ)
    (x : ι → WittSubspaceStruct322 g) (hx : ∀ i ∈ t, WittSubspaceNs854 (deg i) (x i)) :
    WittSubspaceNs854 (∑ i ∈ t, deg i) (∏ i ∈ t, x i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.prod_empty]
    exact witt_subspace_eq_lem_638
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    exact (hx a (Finset.mem_insert_self a t)).mul (ih fun i hi => hx i (Finset.mem_insert_of_mem hi))

private theorem WittSubspaceNs854.sum_mem_lem_1136 {ι : Type*} (t : Finset ι) {d : ℕ} (x : ι → WittSubspaceStruct322 g)
    (hx : ∀ i ∈ t, WittSubspaceNs854 d (x i)) : WittSubspaceNs854 d (∑ i ∈ t, x i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact witt_subspace_eq_lem_450 d
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact (hx a (Finset.mem_insert_self a t)).add (ih fun i hi => hx i (Finset.mem_insert_of_mem hi))

private theorem witt_subspace_prop_of_mvpoly_poly_lem_310 {σ : Type*} {w : σ → ℕ} {x : σ → WittSubspaceStruct322 g}
    (hx : ∀ s, WittSubspaceNs854 (w s) (x s)) {G : MvPolynomial σ ℚ} {d : ℕ}
    (hG : G.IsWeightedHomogeneous w d) : WittSubspaceNs854 d (aeval x G) := by
  classical
  rw [aeval_def, eval₂_eq]
  refine WittSubspaceNs854.sum_mem_lem_1136 _ _ fun m hm => ?_
  refine WittSubspaceNs854.witt_subspace_prop_lem_824 _ ?_
  rw [← hG (mem_support_iff.mp hm), Finsupp.weight_apply, Finsupp.sum]
  exact WittSubspaceNs854.sum_prod_mem_lem_10 _ (fun i => m i • w i) (fun i => x i ^ m i) fun i _ => by
    rw [smul_eq_mul]
    exact WittSubspaceNs854.witt_subspace_prop_lem_772 (hx i) (m i)

private theorem WittSubspaceNs854.witt_subspace_prop_lem_178 {m d : ℕ} {a b : WittSubspaceStruct322 g}
    (ha : WittSubspaceNs854 m a) (hb : WittSubspaceNs854 d b) (polynomial_rings_eq_lem_496 : b ≠ 0) (hdm : d ≤ m) :
    WittSubspaceNs854 (m - d) (a / b) := by
  obtain ⟨e₁, P, Q, hQ, hP, hQf, hae⟩ := ha
  obtain ⟨e₂, P', Q', hQ', hP', h_step_hyp_33260, hbe⟩ := hb
  have hinj := IsFractionRing.injective (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g)
  have h_poly_hyp_96 : P' ≠ 0 := by
    rintro rfl
    rw [map_zero, mul_eq_zero] at hbe
    exact hbe.elim polynomial_rings_eq_lem_496 ((map_ne_zero_iff _ hinj).mpr hQ')
  refine ⟨e₁ + (d + e₂), P * Q', Q * P', mul_ne_zero hQ h_poly_hyp_96, ?_, hQf.mul hP', ?_⟩
  · convert hP.mul h_step_hyp_33260 using 1
    omega
  · rw [map_mul, map_mul, ← hae, ← hbe]
    field_simp

private theorem combinatorics_graph_prop_lem_250
    (o : Option (CoreArithmeticNs3768 g M ⊕ Frame g M ⊕ (Fin g → CoreArithmeticNs3768 g M))) :
    WittSubspaceNs854 (polynomialRingsDef_1018 g M o) (polynomialRingsDef_1114 g M o) := by
  rcases o with _ | a | f | E
  · exact witt_subspace_prop_lem_36 (matrix_linear_eq_lem_11614 _)
  · exact witt_subspace_prop_lem_36 (matrix_linear_eq_lem_3666 M a)
  · exact witt_subspace_prop_lem_36 (witt_subspace_eq_lem_2404 M f)
  · exact witt_subspace_prop_lem_36 (matrix_linear_prop_lem_2076 M E)

private theorem supp_sum_mem_of_mvpoly_poly_lem_4 {σ : Type*} (w : σ → ℕ)
    (P : MvPolynomial σ ℚ) :
    ∑ m ∈ P.support.image (Finsupp.weight w), weightedHomogeneousComponent w m P = P := by
  classical
  conv_rhs => rw [← sum_weightedHomogeneousComponent w P]
  refine (finsum_eq_sum_of_support_subset _ fun m hm => ?_).symm
  by_contra h
  refine hm (weightedHomogeneousComponent_eq_zero' m P fun d hd hdm => h ?_)
  exact Finset.mem_image.2 ⟨d, hd, hdm⟩

private theorem witt_subspace_prop_of_mvpoly_poly_lem_134 {P : MvPolynomial
    (Option (CoreArithmeticNs3768 g M ⊕ Frame g M ⊕ (Fin g → CoreArithmeticNs3768 g M))) ℚ}
    (hP : P ∈ RingHom.ker (aeval (R := ℚ) (polynomialRingsDef_1114 g M))) (m : ℕ) :
    weightedHomogeneousComponent (polynomialRingsDef_1018 g M) m P ∈ RingHom.ker (aeval (R := ℚ) (polynomialRingsDef_1114 g M)) := by
  classical
  rw [RingHom.mem_ker] at hP ⊢
  have hsum : ∑ k ∈ P.support.image (Finsupp.weight (polynomialRingsDef_1018 g M)),
      aeval (polynomialRingsDef_1114 g M) (weightedHomogeneousComponent (polynomialRingsDef_1018 g M) k P) = 0 := by
    rw [← map_sum, supp_sum_mem_of_mvpoly_poly_lem_4, hP]
  by_cases hm : m ∈ P.support.image (Finsupp.weight (polynomialRingsDef_1018 g M))
  · exact WittSubspaceNs854.witt_subspace_eq_zero_of_sum_lem (fun k _ => witt_subspace_prop_of_mvpoly_poly_lem_310
      combinatorics_graph_prop_lem_250 (weightedHomogeneousComponent_isWeightedHomogeneous k P)) hsum m hm
  · rw [weightedHomogeneousComponent_eq_zero' m P fun d hd hdm => hm (Finset.mem_image.2 ⟨d, hd, hdm⟩),
      map_zero]

private theorem witt_subspace_eq_zero_of_mvpoly_poly_lem_38 {σ : Type*} {w : σ → ℕ}
    (P : MvPolynomial σ ℚ) {H : MvPolynomial σ ℚ} {D k : ℕ} (hH : H.IsWeightedHomogeneous w D)
    (hk : k < D) : weightedHomogeneousComponent w k (P * H) = 0 := by
  classical
  ext μ
  rw [coeff_weightedHomogeneousComponent, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
  split_ifs with hμ
  · rw [coeff_mul]
    refine Finset.sum_eq_zero fun matrixLinearDef_184 hab => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
    by_cases hb : H.coeff matrixLinearDef_184.2 = 0
    · rw [hb, mul_zero]
    · have h1 := hH hb
      have h2 : Finsupp.weight w μ = Finsupp.weight w matrixLinearDef_184.1 + Finsupp.weight w matrixLinearDef_184.2 := by
        rw [← hab, map_add]
      omega
  · rfl

private theorem witt_subspace_prop_of_mvpoly_poly_lem_228 {σ : Type} {w : σ → ℕ} {𝔭 : Ideal (MvPolynomial σ ℚ)}
    [𝔭.IsPrime] (h_step_hyp_14842 : ∀ P ∈ 𝔭, ∀ m, weightedHomogeneousComponent w m P ∈ 𝔭)
    {s H : MvPolynomial σ ℚ} {m d : ℕ} (hs : s.IsWeightedHomogeneous w m)
    (hH : H.IsWeightedHomogeneous w d) (h_ne_zero_hyp_280 : H ∉ 𝔭) (h_finrank_le_hyp_74 : m < d)
    (hint : IsIntegral (MvPolynomial σ ℚ ⧸ 𝔭)
      (algebraMap _ (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) (Ideal.Quotient.mk 𝔭 s) /
        algebraMap _ (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) (Ideal.Quotient.mk 𝔭 H))) :
    s ∈ 𝔭 := by
  classical
  obtain ⟨p, hp, hpe⟩ := hint
  have hinj := IsFractionRing.injective (MvPolynomial σ ℚ ⧸ 𝔭) (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭))
  have h_lt_hyp_1960 : algebraMap _ (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) (Ideal.Quotient.mk 𝔭 H) ≠ 0 := by
    rw [map_ne_zero_iff _ hinj, Ne, Ideal.Quotient.eq_zero_iff_mem]
    exact h_ne_zero_hyp_280
  have h2 := Polynomial.scaleRoots_eval₂_mul (p := p)
    (algebraMap _ (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭))) (algebraMap _ _ (Ideal.Quotient.mk 𝔭 s) /
      algebraMap _ (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) (Ideal.Quotient.mk 𝔭 H)) (Ideal.Quotient.mk 𝔭 H)
  rw [mul_div_cancel₀ _ h_lt_hyp_1960, hpe, mul_zero, Polynomial.eval₂_at_apply, map_eq_zero_iff _ hinj,
    Polynomial.eval_eq_sum_range, Polynomial.natDegree_scaleRoots, Finset.sum_range_succ,
    Polynomial.coeff_scaleRoots, Nat.sub_self, pow_zero, mul_one, hp.coeff_natDegree, one_mul] at h2
  choose Q hQ using fun i => Ideal.Quotient.mk_surjective (I := 𝔭) (p.coeff i)
  have hmem : ∑ i ∈ Finset.range p.natDegree, Q i * (H ^ (p.natDegree - i) * s ^ i) +
      s ^ p.natDegree ∈ 𝔭 := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_add, map_sum, map_pow, ← h2]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.coeff_scaleRoots, map_mul, map_mul, map_pow, map_pow, hQ, mul_assoc]
  have hsn : (s ^ p.natDegree).IsWeightedHomogeneous w (p.natDegree * m) := by
    simpa using hs.pow p.natDegree
  have hc := h_step_hyp_14842 _ hmem (p.natDegree * m)
  rw [map_add, map_sum, Finset.sum_eq_zero fun i hi => ?_, zero_add,
    hsn.weightedHomogeneousComponent_same] at hc
  · exact ‹𝔭.IsPrime›.mem_of_pow_mem _ hc
  · rw [Finset.mem_range] at hi
    refine witt_subspace_eq_zero_of_mvpoly_poly_lem_38 _ ((hH.pow _).mul (hs.pow _)) ?_
    have h3 : (p.natDegree - i) * m < (p.natDegree - i) * d :=
      Nat.mul_lt_mul_of_pos_left h_finrank_le_hyp_74 (Nat.sub_pos_of_lt hi)
    have h4 : p.natDegree * m = (p.natDegree - i) * m + i * m := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hi.le]
    rw [smul_eq_mul, smul_eq_mul]
    omega

private theorem witt_subspace_mem_of_mvpoly_poly_lem_130 (P : MvPolynomial
    (Option (CoreArithmeticNs3768 g M ⊕ Frame g M ⊕ (Fin g → CoreArithmeticNs3768 g M))) ℚ) :
    aeval (polynomialRingsDef_1114 g M) P ∈ polynomialRingsDef_1098 g M := by
  induction P using MvPolynomial.induction_on with
  | C q =>
    rw [aeval_C, eq_ratCast]
    exact SubfieldClass.ratCast_mem _ q
  | add P Q hP hQ =>
    rw [map_add]
    exact add_mem hP hQ
  | mul_X P o hP =>
    rw [map_mul, aeval_X]
    exact mul_mem hP (Subfield.subset_closure ⟨o, rfl⟩)

theorem sum_exists_lem_48 {x : WittSubspaceStruct322 g} (hx : x ∈ polynomialRingsDef_1098 g M)
    (hint : IsIntegral (polynomialRingsDef_278 g M) x) : ∃ (D : ℕ) (xs : ℕ → WittSubspaceStruct322 g),
    (∀ d, WittSubspaceNs854 d (xs d) ∧ xs d ∈ polynomialRingsDef_1098 g M ∧ IsIntegral (polynomialRingsDef_278 g M) (xs d)) ∧
      x = ∑ d ∈ Finset.range D, xs d := by
  classical
  set ev : MvPolynomial (Option (CoreArithmeticNs3768 g M ⊕ Frame g M ⊕ (Fin g → CoreArithmeticNs3768 g M))) ℚ →ₐ[ℚ]
    WittSubspaceStruct322 g := aeval (polynomialRingsDef_1114 g M) with matrix_linear_eq_of_mvpoly_poly_lem_12
  have : (RingHom.ker ev).IsPrime := RingHom.ker_isPrime ev
  have hκ : Function.Injective (Ideal.kerLiftAlg ev) := Ideal.kerLiftAlg_injective ev
  let ψ : FractionRing (MvPolynomial (Option (CoreArithmeticNs3768 g M ⊕ Frame g M ⊕ (Fin g → CoreArithmeticNs3768 g M))) ℚ ⧸
      RingHom.ker ev) →+* WittSubspaceStruct322 g := IsFractionRing.lift hκ
  have hψ : ∀ a, ψ (algebraMap _ _ a) = (Ideal.kerLiftAlg ev) a := IsFractionRing.lift_algebraMap hκ
  have h_step_hyp_32600 : ∀ P, ψ (algebraMap _ _ (Ideal.Quotient.mk (RingHom.ker ev) P)) = ev P := fun P =>
    (hψ _).trans (Ideal.kerLiftAlg_mk ev P)
  have hA : ∀ P, ev P ∈ polynomialRingsDef_278 g M := fun P => by
    rw [polynomialRingsDef_278, Algebra.adjoin_range_eq_range_aeval, matrix_linear_eq_of_mvpoly_poly_lem_12]
    exact ⟨P, rfl⟩
  have h_step_hyp_21106 : ∀ a, (Ideal.kerLiftAlg ev) a ∈ polynomialRingsDef_278 g M := fun a => by
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [Ideal.kerLiftAlg_mk ev]
    exact hA P
  let e₀ := (Ideal.kerLiftAlg ev).codRestrict (polynomialRingsDef_278 g M) h_step_hyp_21106
  have he₀ : Function.Bijective e₀ := by
    refine ⟨fun a b hab => hκ (congrArg Subtype.val hab), fun a => ?_⟩
    have ha : (a : WittSubspaceStruct322 g) ∈ ev.range := by
      rw [matrix_linear_eq_of_mvpoly_poly_lem_12, ← Algebra.adjoin_range_eq_range_aeval]
      exact a.2
    obtain ⟨P, hP⟩ := ha
    exact ⟨Ideal.Quotient.mk _ P, Subtype.ext hP⟩
  let e := RingEquiv.ofBijective e₀ he₀
  have he : ∀ a, ((e a : polynomialRingsDef_278 g M) : WittSubspaceStruct322 g) = (Ideal.kerLiftAlg ev) a := fun _ => rfl
  have hrange : polynomialRingsDef_1098 g M ≤ ψ.fieldRange := by
    refine Subfield.closure_le.mpr ?_
    rintro _ ⟨o, rfl⟩
    exact ⟨_, (h_step_hyp_32600 (X o)).trans (aeval_X _ o)⟩
  obtain ⟨y, rfl⟩ := RingHom.mem_fieldRange.mp (hrange hx)
  have hcomp : (algebraMap (polynomialRingsDef_278 g M) (WittSubspaceStruct322 g)).comp e.toRingHom =
      ψ.comp (algebraMap _ _) := RingHom.ext fun a => (he a).trans (hψ a).symm
  have hy : IsIntegral (MvPolynomial (Option (CoreArithmeticNs3768 g M ⊕ Frame g M ⊕ (Fin g → CoreArithmeticNs3768 g M))) ℚ ⧸
      RingHom.ker ev) y := by
    obtain ⟨p, hp, hpe⟩ := hint
    refine ⟨p.map (e.symm : polynomialRingsDef_278 g M →+* _), hp.map _, ψ.injective ?_⟩
    rw [map_zero, Polynomial.hom_eval₂, Polynomial.eval₂_map]
    convert hpe using 2
    ext a
    simp only [RingHom.comp_apply, RingEquiv.coe_toRingHom, hψ]
    rw [← he, e.apply_symm_apply]
    rfl
  obtain ⟨H, d, hH, h_ne_zero_hyp_280, T, s, hs, h_step_hyp_48096, h_val_eq_hyp⟩ :=
    Arithmetic2.AbelianHeights.PolynomialRingsNs28.mvpoly_poly_eq_lem_248 Arithmetic2.AbelianHeights.PolynomialRingsNs28.core_arithmetic_eq_lem_20644
      Arithmetic2.AbelianHeights.PolynomialRingsNs28.submodule_eq_lem_224 _ (polynomialRingsDef_1018 g M) (RingHom.ker ev)
      (fun P hP m => witt_subspace_prop_of_mvpoly_poly_lem_134 hP m) y hy
  have h_ne_zero_hyp_1658 : ev H ≠ 0 := fun h0 => h_ne_zero_hyp_280 (RingHom.mem_ker.mpr h0)
  have h_step_hyp_27158 : ∀ m, ψ (algebraMap _ _ (Ideal.Quotient.mk (RingHom.ker ev) (s m)) /
      algebraMap _ _ (Ideal.Quotient.mk (RingHom.ker ev) H)) = ev (s m) / ev H := fun m => by
    rw [map_div₀, h_step_hyp_32600, h_step_hyp_32600]
  have h_mem_hyp_2390 : ∀ m ∈ T, IsIntegral (polynomialRingsDef_278 g M) (ev (s m) / ev H) := fun m hm => by
    rw [← h_step_hyp_27158]
    exact (h_val_eq_hyp m hm).map_of_comp_eq _ ψ hcomp
  have h_lt_hyp_1178 : ∀ m ∈ T, m < d → ev (s m) / ev H = 0 := fun m hm h_finrank_le_hyp_74 => by
    rw [RingHom.mem_ker.mp (witt_subspace_prop_of_mvpoly_poly_lem_228
      (fun P hP k => witt_subspace_prop_of_mvpoly_poly_lem_134 hP k) (hs m) hH h_ne_zero_hyp_280 h_finrank_le_hyp_74 (h_val_eq_hyp m hm)),
      zero_div]
  have h_le_hyp_9360 : ∀ m, d ≤ m → WittSubspaceNs854 (m - d) (ev (s m) / ev H) := fun m hdm =>
    WittSubspaceNs854.witt_subspace_prop_lem_178 (witt_subspace_prop_of_mvpoly_poly_lem_310 combinatorics_graph_prop_lem_250 (hs m))
      (witt_subspace_prop_of_mvpoly_poly_lem_310 combinatorics_graph_prop_lem_250 hH) h_ne_zero_hyp_1658 hdm
  have h_step_hyp_40660 : ∀ m, ev (s m) / ev H ∈ polynomialRingsDef_1098 g M := fun m =>
    div_mem (witt_subspace_mem_of_mvpoly_poly_lem_130 _) (witt_subspace_mem_of_mvpoly_poly_lem_130 _)
  refine ⟨T.sup id + 1, fun k => if k + d ∈ T then ev (s (k + d)) / ev H else 0, fun k => ?_, ?_⟩
  · dsimp only
    split_ifs with hk
    · refine ⟨?_, h_step_hyp_40660 _, h_mem_hyp_2390 _ hk⟩
      simpa using h_le_hyp_9360 (k + d) (Nat.le_add_left d k)
    · exact ⟨witt_subspace_eq_lem_450 k, zero_mem _, isIntegral_zero⟩
  · rw [h_step_hyp_48096, map_sum, Finset.sum_congr rfl fun m _ => h_step_hyp_27158 m]
    symm
    refine Finset.sum_bij_ne_zero (fun k _ _ => k + d) (fun k _ hk => ?_) (fun a _ _ b _ _ hab => by omega)
      (fun m hm hm0 => ?_) (fun k _ hk => ?_)
    · by_contra h_mem_hyp_2636
      exact hk (ite_eq_right h_mem_hyp_2636)
    · have hdm : d ≤ m := by
        by_contra hlt
        exact hm0 (h_lt_hyp_1178 m hm (by omega))
      refine ⟨m - d, Finset.mem_range.mpr (Nat.lt_succ_of_le ((Nat.sub_le m d).trans
        (Finset.le_sup (f := id) hm))), ?_, by omega⟩
      rwa [Nat.sub_add_cancel hdm, ite_eq_left hm]
    · have h_mem_hyp_2636 : k + d ∈ T := by
        by_contra h_mem_hyp_2636
        exact hk (ite_eq_right h_mem_hyp_2636)
      exact ite_eq_left h_mem_hyp_2636

end Arithmetic2.AbelianHeights.PolynomialRingsNs1904
