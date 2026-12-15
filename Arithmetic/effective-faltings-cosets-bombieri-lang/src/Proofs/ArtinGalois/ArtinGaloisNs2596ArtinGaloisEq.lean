module
public import Proofs.ArtinGalois.LogCotangentMatrixLinearNs902
public import Proofs.MatrixLinear.MatrixLinearNs708ConvexMeasureEq

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.ArtinGaloisNs2596
open MvPolynomial Pointwise

variable (S : MatrixLinearNs708) {K : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]

private theorem artin_galois_eq_zero_of_mvpoly_poly_lem_24 {P : S.G.CoreArithmeticNs62 K} {q : MvPolynomial (Fin (S.r + 1)) S.E} {e : ℕ}
    (hq : q.IsHomogeneous e) (h : ∀ p ∈ S.abelianHeightsDef_224 P, aeval p.1.rep q = 0) : aeval P.1.rep q = 0 :=
  (S.matrix_linear_iff_lem_322 P P).2 (fun _ _ _ h0 => h0) q e hq h

private theorem artin_galois_exists_of_mvpoly_poly_lem_10 {P : S.G.CoreArithmeticNs62 K} {ι : Type} (s : Finset ι)
    (f : ι → MvPolynomial (Fin (S.r + 1)) S.E) (e : ι → ℕ) (hf : ∀ i ∈ s, (f i).IsHomogeneous (e i))
    (h : ∀ p ∈ S.abelianHeightsDef_224 P, aeval p.1.rep (∏ i ∈ s, f i) = 0) :
    ∃ i ∈ s, ∀ p ∈ S.abelianHeightsDef_224 P, aeval p.1.rep (f i) = 0 := by
  have h0 := artin_galois_eq_zero_of_mvpoly_poly_lem_24 S (IsHomogeneous.prod s f e hf) h
  rw [map_prod, Finset.prod_eq_zero_iff] at h0
  obtain ⟨i, hi, h0⟩ := h0
  exact ⟨i, hi, fun p hp => hp (f i) (e i) (hf i hi) h0⟩

private theorem mvpoly_poly_exists_lem_286 {P : S.G.CoreArithmeticNs62 K} {p : S.G.CoreArithmeticNs62 S.E} (hp : p ∉ S.abelianHeightsDef_224 P) :
    ∃ (q : MvPolynomial (Fin (S.r + 1)) S.E) (e : ℕ), q.IsHomogeneous e ∧
      (∀ p' ∈ S.abelianHeightsDef_224 P, aeval p'.1.rep q = 0) ∧ aeval p.1.rep q ≠ 0 := by
  have h : ¬ S.IsMvpolyPolyEqZeroPred46 (S.abelianHeightsDef_224 P) p := fun h => hp ((S.matrix_linear_iff_lem_322 P p).1 h)
  unfold MatrixLinearNs708.IsMvpolyPolyEqZeroPred46 at h
  push_neg at h
  exact h

private theorem artin_galois_eq_of_mvpoly_poly_lem_60 (τ : S.E ≃ₐ[S.k] S.E) (x : Fin (S.r + 1) → S.E)
    (q : MvPolynomial (Fin (S.r + 1)) S.E) :
    aeval (fun l => (τ : S.E →ₐ[S.k] S.E) (x l)) (map (τ : S.E →+* S.E) q) = τ (aeval x q) := by
  have h := eval₂_comp_left (τ : S.E →+* S.E) (algebraMap S.E S.E) x q
  rw [aeval_def, aeval_def, eval₂_map]
  refine Eq.trans ?_ h.symm
  congr 1

private theorem artin_galois_iff_of_mvpoly_poly_lem_38 (τ : S.E ≃ₐ[S.k] S.E) (p : S.G.CoreArithmeticNs62 S.E)
    {q : MvPolynomial (Fin (S.r + 1)) S.E} {e : ℕ} (hq : q.IsHomogeneous e) :
    aeval (S.arithmeticAction τ p).1.rep (map (τ : S.E →+* S.E) q) = 0 ↔ aeval p.1.rep q = 0 := by
  have hx : (S.arithmeticAction τ p).ConvexMeasureNs74 fun l => (τ : S.E →ₐ[S.k] S.E) (p.1.rep l) :=
    S.G.polynomial_rings_eq_lem_3870 S.homogeneous _ (PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 p)
  obtain ⟨u, hu, hrep⟩ := PolynomialRingsNs1216.CoreArithmeticNs62.ConvexMeasureNs74.artin_galois_ne_zero_lem_280 hx (PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 (S.arithmeticAction τ p))
  rw [hrep, MatrixLinearNs2620.polynomial_rings_eq_of_mvpoly_poly_lem_662 (hq.map _), mul_eq_zero,
    or_iff_right (pow_ne_zero _ hu)]
  rw [artin_galois_eq_of_mvpoly_poly_lem_60, map_eq_zero_iff _ τ.injective]

private theorem polynomial_rings_eq_zero_of_mvpoly_poly_lem_220 {q : MvPolynomial (Fin (S.r + 1)) S.E} {e : ℕ} (hq : q.IsHomogeneous e) :
    ∃ (O : Finset (MvPolynomial (Fin (S.r + 1)) S.E)) (N : MvPolynomial (Fin (S.r + 1)) S.k) (d : ℕ),
      q ∈ O ∧ (∀ q' ∈ O, ∃ τ : S.E ≃ₐ[S.k] S.E, q' = map (τ : S.E →+* S.E) q) ∧ N.IsHomogeneous d ∧
      map (algebraMap S.k S.E) N = ∏ q' ∈ O, q' := by
  classical
  have hfin : (Set.range fun τ : S.E ≃ₐ[S.k] S.E => map (τ : S.E →+* S.E) q).Finite := by
    refine Set.Finite.of_injOn (f := fun q' (m : q.support) => q'.coeff m.1)
      (t := Set.pi Set.univ fun m : q.support => (minpoly S.k (q.coeff m.1)).rootSet S.E) ?_ ?_
      (Set.Finite.pi fun _ => Polynomial.rootSet_finite _ _)
    · rintro _ ⟨τ, rfl⟩ m _
      have hint : IsIntegral S.k (q.coeff m.1) := Algebra.IsIntegral.isIntegral _
      rw [Polynomial.mem_rootSet]
      refine ⟨minpoly.ne_zero hint, ?_⟩
      have h := Polynomial.aeval_algHom_apply (τ : S.E →ₐ[S.k] S.E) (q.coeff m.1) (minpoly S.k (q.coeff m.1))
      rw [minpoly.aeval, map_zero] at h
      simpa [coeff_map] using h
    · rintro _ ⟨σ, rfl⟩ _ ⟨τ, rfl⟩ h
      ext m
      by_cases hm : m ∈ q.support
      · exact congrFun h ⟨m, hm⟩
      · rw [notMem_support_iff] at hm
        simp [coeff_map, hm]
  set O := hfin.toFinset with hO
  have hmem : ∀ q', q' ∈ O ↔ ∃ τ : S.E ≃ₐ[S.k] S.E, map (τ : S.E →+* S.E) q = q' := fun q' => by
    rw [hO, Set.Finite.mem_toFinset, Set.mem_range]
  have h_poly_hyp_98 : q ∈ O := (hmem q).2 ⟨1, by ext m; simp [coeff_map]⟩
  have mvpoly_poly_coeff_eq_lem_106 : ∀ σ : S.E ≃ₐ[S.k] S.E, ∀ q' ∈ O, map (σ : S.E →+* S.E) q' ∈ O := by
    intro σ q' hq'
    obtain ⟨τ, rfl⟩ := (hmem q').1 hq'
    exact (hmem _).2 ⟨σ * τ, by ext m; simp [coeff_map]⟩
  have hfix : ∀ σ : S.E ≃ₐ[S.k] S.E, map (σ : S.E →+* S.E) (∏ q' ∈ O, q') = ∏ q' ∈ O, q' := by
    intro σ
    rw [map_prod]
    exact Finset.prod_nbij' (fun q' => map (σ : S.E →+* S.E) q') (fun q' => map ((σ⁻¹ : S.E ≃ₐ[S.k] S.E) : S.E →+* S.E) q')
      (mvpoly_poly_coeff_eq_lem_106 σ) (mvpoly_poly_coeff_eq_lem_106 σ⁻¹) (fun q' _ => by ext m; simp [coeff_map]) (fun q' _ => by ext m; simp [coeff_map])
      (fun _ _ => rfl)
  haveI : IsGalois S.k S.E := IsAlgClosure.isGalois S.k S.E
  obtain ⟨N, hN⟩ : (∏ q' ∈ O, q') ∈ Set.range (map (algebraMap S.k S.E)) := by
    rw [mem_range_map_iff_coeffs_subset]
    intro c hc
    obtain ⟨m, -, rfl⟩ := mem_coeffs_iff.1 hc
    have h1 : (∏ q' ∈ O, q').coeff m ∈ (⊥ : IntermediateField S.k S.E) := by
      rw [← InfiniteGalois.fixedField_fixingSubgroup ⊥, IntermediateField.mem_fixedField_iff]
      intro σ _
      have h := congrArg (fun P => P.coeff m) (hfix σ)
      simp only [coeff_map] at h
      exact h
    exact IntermediateField.mem_bot.1 h1
  have hhom : (∏ q' ∈ O, q').IsHomogeneous (∑ _q' ∈ O, e) :=
    IsHomogeneous.prod O (fun q' => q') (fun _ => e) fun q' hq' => by
      obtain ⟨τ, rfl⟩ := (hmem q').1 hq'
      exact hq.map _
  refine ⟨O, N, ∑ _q' ∈ O, e, h_poly_hyp_98, fun q' hq' => ?_, ?_, hN⟩
  · obtain ⟨τ, rfl⟩ := (hmem q').1 hq'
    exact ⟨τ, rfl⟩
  · intro m hm
    refine hhom ?_
    rw [← hN, coeff_map]
    exact (map_ne_zero_iff _ (algebraMap S.k S.E).injective).2 hm

theorem artin_galois_mem_of_mvpoly_poly_lem_40 (hC : ArtinGaloisNs1264) {P : S.G.CoreArithmeticNs62 K}
    (hk : ∀ (q : MvPolynomial (Fin (S.r + 1)) S.k) (m : ℕ), q.IsHomogeneous m → aeval P.1.rep q = 0 →
      ∀ p : S.G.CoreArithmeticNs62 S.E, aeval p.1.rep q = 0) :
    ∃ H : AddSubgroup (S.G.CoreArithmeticNs62 S.E), S.abelianHeightsDef_224 P = (H : Set (S.G.CoreArithmeticNs62 S.E)) ∧
      ∀ τ : S.E ≃ₐ[S.k] S.E, ∀ p ∈ H, S.arithmeticAction τ p ∈ H := by
  classical
  obtain ⟨G₀, hG₀⟩ := hC S ⊤ fun p _ => AddSubgroup.mem_top p
  obtain ⟨n, hn, h_ne_zero_hyp_784⟩ := MatrixLinearNs708.PolynomialRingsNs1150.abs_ne_zero_of_finrank_lem S hG₀
  obtain ⟨-, hfi, log_height_le_lem_26, K₀, _, _, _, _, Z, -, IsConvexMeasureExistsPred82⟩ := hG₀
  have hstab : ∀ τ : S.E ≃ₐ[S.k] S.E, ∀ p ∈ G₀, S.arithmeticAction τ p ∈ G₀ := by
    intro τ p hp
    obtain ⟨p', -, rfl⟩ := log_height_le_lem_26 n hn p hp
    rw [map_nsmul]
    exact h_ne_zero_hyp_784 _ (AddSubgroup.mem_top _)
  have h_mem_hyp_1406 : ∀ (q : MvPolynomial (Fin (S.r + 1)) S.E) (e : ℕ), q.IsHomogeneous e → aeval P.1.rep q = 0 →
      ∀ g ∈ G₀, aeval g.1.rep q = 0 := by
    intro q e hq hP0 g hg
    obtain ⟨O, N, d, h_poly_hyp_98, hO, hN, hNO⟩ := polynomial_rings_eq_zero_of_mvpoly_poly_lem_220 S hq
    have h_eq_zero_hyp_4 : aeval P.1.rep N = 0 := by
      have h := aeval_map_algebraMap (R := S.k) (A := S.E) P.1.rep N
      rw [← h, hNO, map_prod]
      exact Finset.prod_eq_zero h_poly_hyp_98 hP0
    have mvpoly_poly_tot_deg_le_lem_206 : ∀ p ∈ S.abelianHeightsDef_224 Z, aeval p.1.rep (∏ q' ∈ O, q') = 0 := fun p _ => by
      rw [← hNO, aeval_map_algebraMap]
      exact hk N d hN h_eq_zero_hyp_4 p
    obtain ⟨q', h_step_hyp_30302, hq'⟩ := artin_galois_exists_of_mvpoly_poly_lem_10 S O (fun q' => q') (fun _ => e)
      (fun q' h => by obtain ⟨τ, rfl⟩ := hO q' h; exact hq.map _) mvpoly_poly_tot_deg_le_lem_206
    obtain ⟨τ, rfl⟩ := hO q' h_step_hyp_30302
    rw [← artin_galois_iff_of_mvpoly_poly_lem_38 S τ g hq]
    refine hq' _ ?_
    rw [IsConvexMeasureExistsPred82]
    exact hstab τ g hg
  have hsub : ∀ g ∈ G₀, g ∈ S.abelianHeightsDef_224 P := by
    intro g hg
    by_contra h_step_hyp_13988
    obtain ⟨q, e, hq, h_le_hyp_11268, h_step_hyp_23992⟩ := mvpoly_poly_exists_lem_286 S h_step_hyp_13988
    exact h_step_hyp_23992 (h_mem_hyp_1406 q e hq (artin_galois_eq_zero_of_mvpoly_poly_lem_24 S hq h_le_hyp_11268) g hg)
  have hrel : G₀.relIndex ⊤ ≠ 0 := hfi.index_ne_zero
  rw [AddSubgroup.relIndex_top_right] at hrel
  haveI : G₀.FiniteIndex := ⟨hrel⟩
  haveI : Fintype (S.G.CoreArithmeticNs62 S.E ⧸ G₀) := Fintype.ofFinite _
  have h_step_hyp_26852 : ∀ c p : S.G.CoreArithmeticNs62 S.E, p ∈ S.abelianHeightsDef_224 (Z + S.const K₀ c) ↔ -c + p ∈ G₀ := by
    intro c p
    rw [MatrixLinearNs708.ArtinGaloisNs2250.artin_galois_eq_lem_1690, IsConvexMeasureExistsPred82]
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa using hx
    · intro h
      exact ⟨-c + p, h, by simp⟩
  have matrix_linear_le_lem_796 : ∃ c : S.G.CoreArithmeticNs62 S.E, ∀ y ∈ S.abelianHeightsDef_224 P, -c + y ∈ G₀ := by
    by_contra hno
    push_neg at hno
    choose y h_step_hyp_56252 hyc using hno
    choose q e hq hqc h_step_hyp_36240 using fun c => mvpoly_poly_exists_lem_286 S ((h_step_hyp_26852 c (y c)).not.2 (hyc c))
    let T := (Finset.univ : Finset (S.G.CoreArithmeticNs62 S.E ⧸ G₀)).image Quotient.out
    have mvpoly_poly_tot_deg_le_lem_206 : ∀ p ∈ S.abelianHeightsDef_224 P, aeval p.1.rep (∏ c ∈ T, q c) = 0 := by
      intro p _
      rw [map_prod]
      refine Finset.prod_eq_zero (Finset.mem_image_of_mem _ (Finset.mem_univ (p : S.G.CoreArithmeticNs62 S.E ⧸ G₀)))
        (hqc _ p ((h_step_hyp_26852 _ p).2 ?_))
      exact QuotientAddGroup.eq.1 (QuotientAddGroup.out_eq' _)
    obtain ⟨c, -, hc⟩ := artin_galois_exists_of_mvpoly_poly_lem_10 S T q e (fun c _ => hq c) mvpoly_poly_tot_deg_le_lem_206
    exact h_step_hyp_36240 c (hc _ (h_step_hyp_56252 c))
  obtain ⟨c, hc⟩ := matrix_linear_le_lem_796
  have hc0 : -c ∈ G₀ := by simpa using hc 0 (hsub 0 G₀.zero_mem)
  refine ⟨G₀, Set.Subset.antisymm (fun y hy => ?_) hsub, hstab⟩
  simpa using G₀.add_mem (G₀.neg_mem hc0) (hc y hy)

end Corollaries.LogCotangent.ArtinGaloisNs2596
