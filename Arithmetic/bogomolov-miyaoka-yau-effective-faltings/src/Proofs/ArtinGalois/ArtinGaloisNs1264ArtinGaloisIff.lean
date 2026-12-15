module
public import Proofs.ArtinGalois.ArtinGaloisNs1264ArtinGaloisStruct554
public import Proofs.MatrixLinear.LogCotangentConvexMeasureNs22
public import Proofs.CoreArithmetic.LogCotangentInjInjStruct

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.ArtinGaloisNs1264
open MvPolynomial PolynomialRingsNs1216
variable (S : MatrixLinearNs708)

section
variable {K L : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
  [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]

private theorem artin_galois_iff_of_mvpoly_poly_lem_12 {M : Type} [Field M] [Algebra S.k M] [Algebra S.E M] {P : S.G.CoreArithmeticNs62 M}
    {x y : Fin (S.r + 1) → M} (hx : P.ConvexMeasureNs74 x) (hy : P.ConvexMeasureNs74 y) {q : MvPolynomial (Fin (S.r + 1)) S.E} {e : ℕ}
    (hq : q.IsHomogeneous e) : aeval x q = 0 ↔ aeval y q = 0 := by
  obtain ⟨u, hu, rfl⟩ := hx.artin_galois_ne_zero_lem_280 hy
  rw [MatrixLinearNs2620.polynomial_rings_eq_of_mvpoly_poly_lem_662 hq, mul_eq_zero, or_iff_right (pow_ne_zero _ hu)]

private theorem artin_galois_eq_of_inj_lem_42 {A : Type} [CommRing A] [Algebra S.E A] (i : A →ₐ[S.E] K)
    (hi : Function.Injective i) (φ : A →ₐ[S.E] L) {J : AddSubgroup (S.G.CoreArithmeticNs62 K × S.G.CoreArithmeticNs62 L)}
    (matrix_eq_zero_lem_168 : ∀ P p, (P, p) ∈ J ↔ ∃ z : Fin (S.r + 1) → A, P.ConvexMeasureNs74 (fun l => i (z l)) ∧ p.ConvexMeasureNs74 fun l => φ (z l))
    {P : S.G.CoreArithmeticNs62 K} {p : S.G.CoreArithmeticNs62 L} (h : (P, p) ∈ J) {x : Fin (S.r + 1) → A} {o : Fin (S.r + 1)} (hxo : x o = 1)
    (hP : P.ConvexMeasureNs74 fun l => i (x l)) : p.ConvexMeasureNs74 fun l => φ (x l) := by
  obtain ⟨z, hPz, hpz⟩ := (matrix_eq_zero_lem_168 P p).1 h
  obtain ⟨u, -, hz⟩ := hP.artin_galois_ne_zero_lem_280 hPz
  have h_coeff_ne_hyp : ∀ l, z l = z o * x l := by
    intro l
    apply hi
    have h1 := congrFun hz l
    have h2 := congrFun hz o
    simp only [Pi.smul_apply, smul_eq_mul, hxo, map_one, mul_one] at h1 h2
    rw [map_mul, h1, h2]
  have h_step_hyp_644 : p.ConvexMeasureNs74 (φ (z o) • fun l => φ (x l)) := by
    convert hpz using 1
    funext l
    rw [h_coeff_ne_hyp l, map_mul]
    rfl
  have hc : φ (z o) ≠ 0 := by
    intro h0
    obtain ⟨coeff_ne_zero_of_val_lem, -⟩ := h_step_hyp_644
    exact coeff_ne_zero_of_val_lem (by rw [h0, zero_smul])
  have := h_step_hyp_644.smul (inv_ne_zero hc)
  rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this

private theorem artin_galois_eq_of_inj_lem_28 {A : Type} [CommRing A] [Algebra S.E A] (i : A →ₐ[S.E] K)
    (hi : Function.Injective i) (φ : A →ₐ[S.E] L) {x : Fin (S.r + 1) → A} {o : Fin (S.r + 1)}
    (ho : S.ω.IsAbelianHeightsEqZeroPred8 o fun l => i (x l)) : ∃ p : S.G.CoreArithmeticNs62 L, p.ConvexMeasureNs74 fun l => φ (x l) := by
  refine CoreArithmeticNs62.polynomial_rings_prop_lem_754 S.homogeneous (fun j => ?_) ⟨o, ho.1, ?_⟩
  · have h1 : aeval (fun l => i (x l)) (map (algebraMap S.k S.E) (S.ρ j)) = 0 := by
      rw [aeval_map_algebraMap]
      exact ho.2.2 j
    rw [MatrixLinearNs2620.artin_galois_eq_of_mvpoly_poly_lem_32] at h1
    have h2 : aeval x (map (algebraMap S.k S.E) (S.ρ j)) = 0 := hi (h1.trans (map_zero i).symm)
    have h3 := MatrixLinearNs2620.artin_galois_eq_of_mvpoly_poly_lem_32 φ x (map (algebraMap S.k S.E) (S.ρ j))
    rwa [h2, map_zero, aeval_map_algebraMap] at h3
  · have hxo : x o = 1 := hi (by rw [map_one]; exact ho.2.1)
    show φ (x o) ≠ 0
    rw [hxo, map_one]
    exact one_ne_zero

private theorem artin_galois_eq_lem_108 {s : Set K} (hs : s.Finite) : (Algebra.adjoin S.E s).FG :=
  ⟨hs.toFinset, by rw [Set.Finite.coe_toFinset]⟩

private theorem artin_galois_eq_lem_5248 (T : Subalgebra S.E K) (hT : T.FG) : Nonempty (T →ₐ[S.E] S.E) := by
  haveI : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  haveI : Algebra.FiniteType S.E T := (Subalgebra.fg_iff_finiteType T).1 hT
  obtain ⟨f, core_arithmetic_eq_zero_lem_46, schemes_curves_eq_lem_3492⟩ := core_arithmetic_eq_lem_19234 S.E T (algebraMap S.E T).injective
  obtain ⟨ψ, hψ, -⟩ := schemes_curves_eq_lem_3492 S.E (RingHom.id S.E) core_arithmetic_eq_zero_lem_46
  exact ⟨{ ψ with commutes' := fun e => RingHom.congr_fun hψ e }⟩

private theorem artin_galois_prop_lem_3080 {Z : S.G.CoreArithmeticNs62 K} {H₀ : AddSubgroup (S.G.CoreArithmeticNs62 S.E)} (IsConvexMeasureExistsPred82 : S.abelianHeightsDef_224 Z = H₀)
    (m : ℕ) : Z.Specialises S.E (m • Z) := by
  have h1 : S.IsMvpolyPolyEqZeroPred46 (S.abelianHeightsDef_224 Z) Z := (MatrixLinearNs708.ArtinGaloisNs1294.matrix_linear_iff_lem_322 S Z Z).2 fun _ _ _ h => h
  have h2 := MatrixLinearNs286.matrix_linear_prop_lem_2424 S h1 (m : ℤ)
  rw [natCast_zsmul] at h2
  refine (MatrixLinearNs708.ArtinGaloisNs1294.matrix_linear_iff_lem_322 S Z (m • Z)).1 fun q e hq h_mem_hyp_1406 => h2 q e hq ?_
  rintro _ ⟨p, hp, rfl⟩
  apply h_mem_hyp_1406
  rw [IsConvexMeasureExistsPred82] at hp ⊢
  exact H₀.zsmul_mem hp m

private theorem artin_galois_prop_lem_1312 {Z : S.G.CoreArithmeticNs62 K} (IsConvexMeasureExistsPred82 : S.CoreArithmeticNs18 Z) {m : ℕ} (hm : m ≠ 0)
    (h : Z.Specialises S.E (m • Z)) : (m • Z).Specialises S.E Z := by
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap S.E K).injective
  obtain ⟨o, x, ho, hx⟩ := CoreArithmeticNs62.polynomial_rings_exists_lem_808 S.homogeneous (m • Z)
  obtain ⟨b, y, -, hy⟩ := CoreArithmeticNs62.polynomial_rings_exists_lem_808 S.homogeneous Z
  have hyo : y o ≠ 0 := h.matrix_linear_ne_zero_lem_18 hy hx (by rw [ho.2.1]; exact one_ne_zero)
  have hξ : Z.ConvexMeasureNs74 ((y o)⁻¹ • y) := hy.smul (inv_ne_zero hyo)
  have h_step_hyp_59752 : ((y o)⁻¹ • y) o = 1 := by simp [hyo]
  have h_step_hyp_35494 : S.ω.IsAbelianHeightsEqZeroPred8 o ((y o)⁻¹ • y) := ⟨ho.1, h_step_hyp_59752, fun i => hξ.mvpoly_poly_iff_lem_6 S.homogeneous i⟩
  have htop := MatrixLinearNs708.ArtinGaloisNs1294.CoreArithmeticNs18.artin_galois_eq_lem_5068 S IsConvexMeasureExistsPred82 hξ
  set K' := IntermediateField.adjoin S.E (Set.range x)
  haveI : CharZero K' := charZero_of_injective_algebraMap (algebraMap S.E K').injective
  have hD : ∀ (D : Derivation K' K K) t, D t = 0 := by
    intro D t
    set D₁ : Derivation S.E K K := D.restrictScalars S.E
    have h_step_hyp_54974 : ∀ a, S.G.sum_eq_lem_32 S.homogeneous a (D₁.restrictScalars S.k) Z = 0 := by
      intro a
      have h1 : S.G.sum_eq_lem_32 S.homogeneous a (D₁.restrictScalars S.k) (m • Z) = 0 := by
        rw [PolynomialRingsNs1216.PolynomialRingsNs1508.zmod_eq_lem_400 S.G S.homogeneous a _ hx ho]
        refine Finset.sum_eq_zero fun l _ => ?_
        have hxl : D (x l) = 0 :=
          D.map_algebraMap (⟨x l, IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩⟩ : K')
        simp [D₁, hxl]
      rw [map_nsmul, nsmul_eq_mul] at h1
      exact (mul_eq_zero.1 h1).resolve_left (Nat.cast_ne_zero.2 hm)
    have mvpoly_poly_submodule_exists_lem_6 := S.spanning K o _ h_step_hyp_35494 (D₁.restrictScalars S.k) fun a => by
      rw [← PolynomialRingsNs1216.PolynomialRingsNs1508.zmod_eq_lem_400 S.G S.homogeneous a _ hξ h_step_hyp_35494]
      exact h_step_hyp_54974 a
    have ht : t ∈ IntermediateField.adjoin S.E (Set.range ((y o)⁻¹ • y)) := htop ▸ IntermediateField.mem_top
    exact MatrixLinearNs1930.matrix_linear_eq_zero_lem_1238 D₁ (S := Set.range ((y o)⁻¹ • y))
      (by rintro _ ⟨l, rfl⟩; exact mvpoly_poly_submodule_exists_lem_6 l)
      (isAlgebraic_algebraMap (⟨t, ht⟩ : IntermediateField.adjoin S.E (Set.range ((y o)⁻¹ • y))))
  haveI : Algebra.IsAlgebraic K' K :=
    ⟨fun t => MatrixLinearNs1930.matrix_linear_prop_lem_2136 (E := K') fun D => hD D t⟩
  have matrix_linear_mem_lem_1702 : Algebra.trdeg S.E K = Algebra.trdeg S.E K' := by
    rw [← trdeg_add_eq (R := S.E) (S := K') (A := K), trdeg_eq_zero (R := K') (A := K), add_zero]
  refine h.artin_galois_prop_lem_134 hξ hx h_step_hyp_59752 ho.2.1 (le_of_eq ?_)
  rw [htop, IntermediateField.topEquiv.trdeg_eq, matrix_linear_mem_lem_1702]

private theorem sum_exists_lem_64 {Z : S.G.CoreArithmeticNs62 K} {m : ℕ} (h : (m • Z).Specialises S.E Z) :
    ∃ (G : MvPolynomial (Fin (S.r + 1)) S.E) (e : ℕ), G.IsHomogeneous e ∧ aeval (m • Z).1.rep G ≠ 0 ∧
      ∀ p ∈ S.abelianHeightsDef_224 (m • Z), aeval p.1.rep G ≠ 0 → ∃ a ∈ S.abelianHeightsDef_224 Z, m • a = p := by
  classical
  haveI : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  obtain ⟨o, y, ho, hy⟩ := CoreArithmeticNs62.polynomial_rings_exists_lem_808 S.homogeneous Z
  have hwo : (m • Z).1.rep o ≠ 0 := h.matrix_linear_ne_zero_lem_18 (CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 _) hy (by rw [ho.2.1]; exact one_ne_zero)
  set y' : Fin (S.r + 1) → K := ((m • Z).1.rep o)⁻¹ • (m • Z).1.rep
  have hy' : (m • Z).ConvexMeasureNs74 y' := (CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 _).smul (inv_ne_zero hwo)
  have h_step_hyp_42732 : y' o = 1 := by simp [y', hwo]
  set R := (aeval y' : MvPolynomial (Fin (S.r + 1)) S.E →ₐ[S.E] K).range
  set T := Algebra.adjoin S.E (Set.range y ∪ Set.range y')
  have hRT : R ≤ T := by
    have hR : R = Algebra.adjoin S.E (Set.range y') := (Algebra.adjoin_range_eq_range_aeval S.E y').symm
    rw [hR]
    exact Algebra.adjoin_mono Set.subset_union_right
  letI : Algebra R T := (Subalgebra.inclusion hRT).toRingHom.toAlgebra
  haveI : IsScalarTower S.E R T := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : Algebra.FiniteType S.E T := (Subalgebra.fg_iff_finiteType T).1
    (artin_galois_eq_lem_108 S ((Set.finite_range y).union (Set.finite_range y')))
  haveI : Algebra.FiniteType R T := Algebra.FiniteType.of_restrictScalars_finiteType S.E R T
  obtain ⟨f, core_arithmetic_eq_zero_lem_46, schemes_curves_eq_lem_3492⟩ := core_arithmetic_eq_lem_19234 R T (Subalgebra.inclusion_injective hRT)
  obtain ⟨F, hF⟩ := (AlgHom.mem_range _).1 f.2
  obtain ⟨h_mvpoly_poly_hyp_96, h_eq_hyp_198, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := mvpoly_poly_eq_lem_2184 F o F.totalDegree le_rfl
  have hG := (isHomogeneous_X S.E o).mul h_eq_hyp_198
  refine ⟨X o * h_mvpoly_poly_hyp_96, 1 + F.totalDegree, hG, ?_, ?_⟩
  · have hf : (f : K) ≠ 0 := fun h0 => core_arithmetic_eq_zero_lem_46 (Subtype.ext h0)
    rw [Ne, artin_galois_iff_of_mvpoly_poly_lem_12 S (CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 _) hy' hG, map_mul, aeval_X, h_step_hyp_42732, one_mul, matrix_linear_eq_of_mvpoly_poly_lem_12 K y' h_step_hyp_42732, hF]
    exact hf
  intro p hp h_eq_hyp_2620
  have hpo : p.1.rep o ≠ 0 := fun h0 => h_eq_hyp_2620 (by simp [h0])
  set x := (p.1.rep o)⁻¹ • p.1.rep
  have hx : p.ConvexMeasureNs74 x := (CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 p).smul (inv_ne_zero hpo)
  have hxo : x o = 1 := by simp [x, hpo]
  obtain ⟨φ, hφ⟩ := MatrixLinearNs2620.mvpoly_poly_eq_lem_324 (E := S.E) y' x
    ((CoreArithmeticNs62.mvpoly_poly_eq_zero_lem_170 hy' hx h_step_hyp_42732 hxo).1 hp)
  have h_step_hyp_12420 : φ.comp (aeval y').rangeRestrict = aeval x := MvPolynomial.algHom_ext fun l => by
    rw [AlgHom.comp_apply, aeval_X, ← hφ l]
    congr 1
    exact Subtype.ext (aeval_X y' l)
  have h_ne_zero_hyp_570 : φ f ≠ 0 := by
    have hfq : f = (aeval y').rangeRestrict F := Subtype.ext hF.symm
    rw [hfq, ← AlgHom.comp_apply, h_step_hyp_12420, ← matrix_linear_eq_of_mvpoly_poly_lem_12 S.E x hxo]
    intro h0
    apply h_eq_hyp_2620
    rw [artin_galois_iff_of_mvpoly_poly_lem_12 S (CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 p) hx hG, map_mul, h0, mul_zero]
  obtain ⟨ψ, hψ, -⟩ := schemes_curves_eq_lem_3492 S.E φ.toRingHom h_ne_zero_hyp_570
  have h_step_hyp_33678 : ∀ r : R, ψ (algebraMap R T r) = φ r := fun r => RingHom.congr_fun hψ r
  have hcomm : ∀ e : S.E, ψ (algebraMap S.E T e) = e := fun e => by
    have := h_step_hyp_33678 (algebraMap S.E R e)
    rw [← IsScalarTower.algebraMap_apply, AlgHom.commutes] at this
    exact this
  let χ : T →ₐ[S.E] S.E := { ψ with commutes' := hcomm }
  let sqrtDef_16 : Fin (S.r + 1) → T := fun l => ⟨y l, Algebra.subset_adjoin (Or.inl ⟨l, rfl⟩)⟩
  let h_step_hyp_47850 : Fin (S.r + 1) → R := fun l => ⟨y' l, X l, aeval_X y' l⟩
  obtain ⟨J, matrix_eq_zero_lem_168, -⟩ := MatrixLinearNs708.ArtinGaloisNs1294.convex_measure_eq_of_measurable_lem_46 S T.val Subtype.val_injective χ
  obtain ⟨v', hv'⟩ := artin_galois_eq_of_inj_lem_28 S T.val Subtype.val_injective χ (x := sqrtDef_16) ho
  have h_step_hyp_49800 : (Z, v') ∈ J := (matrix_eq_zero_lem_168 Z v').2 ⟨sqrtDef_16, hy, hv'⟩
  have h_card_le_hyp_190 : (m • Z, m • v') ∈ J := J.nsmul_mem h_step_hyp_49800 m
  have h_cont_hyp_126 := artin_galois_eq_of_inj_lem_42 S T.val Subtype.val_injective χ matrix_eq_zero_lem_168 h_card_le_hyp_190 (x := fun l => algebraMap R T (h_step_hyp_47850 l))
    (o := o) (Subtype.ext h_step_hyp_42732) hy'
  have h_step_hyp_46074 : (fun l => χ (algebraMap R T (h_step_hyp_47850 l))) = x := funext fun l => (h_step_hyp_33678 _).trans (hφ l)
  rw [h_step_hyp_46074] at h_cont_hyp_126
  exact ⟨v', CoreArithmeticNs62.artin_galois_prop_of_inj_lem_4 T.val Subtype.val_injective χ sqrtDef_16 hy hv', CoreArithmeticNs62.ConvexMeasureNs74.ext h_cont_hyp_126 hx⟩

private theorem artin_galois_exists_of_mvpoly_poly_lem_6 {W : S.G.CoreArithmeticNs62 K} {H₀ : AddSubgroup (S.G.CoreArithmeticNs62 S.E)} (hW : S.abelianHeightsDef_224 W = H₀)
    {G : MvPolynomial (Fin (S.r + 1)) S.E} {e : ℕ} (hG : G.IsHomogeneous e) (h_eq_hyp_3202 : aeval W.1.rep G ≠ 0)
    {v : S.G.CoreArithmeticNs62 S.E} (core_arithmetic_eq_lem_15176 : v ∈ H₀) : ∃ u ∈ H₀, aeval u.1.rep G ≠ 0 ∧ aeval (u + v).1.rep G ≠ 0 := by
  classical
  have mvpoly_poly_coeff_eq_lem_106 : ∀ t : S.G.CoreArithmeticNs62 S.E, S.const S.E t = t := fun t => S.G.matrix_linear_eq_lem_228 S.homogeneous t
  have hsub : S.abelianHeightsDef_224 W ⊆ S.abelianHeightsDef_224 (W + S.const K v) := by
    intro p hp
    have h_step_hyp_45388 : p - v ∈ S.abelianHeightsDef_224 W := by
      rw [hW] at hp ⊢
      exact H₀.sub_mem hp core_arithmetic_eq_lem_15176
    have := MatrixLinearNs708.ArtinGaloisNs1294.matrix_linear_prop_lem_350 S h_step_hyp_45388 v
    rwa [mvpoly_poly_coeff_eq_lem_106, sub_add_cancel] at this
  have h_eq_hyp_5908 : (W + S.const K v).Specialises S.E W :=
    (MatrixLinearNs708.ArtinGaloisNs1294.matrix_linear_iff_lem_322 S _ W).1 fun q e hq h0 =>
      (MatrixLinearNs708.ArtinGaloisNs1294.matrix_linear_iff_lem_322 S W W).2 (fun _ _ _ h => h) q e hq fun p hp => h0 p (hsub hp)
  have h_step_hyp_3278 : aeval (W + S.const K v).1.rep G ≠ 0 := fun h0 => h_eq_hyp_3202 (h_eq_hyp_5908 G e hG h0)
  obtain ⟨o, w, ho, hw⟩ := CoreArithmeticNs62.polynomial_rings_exists_lem_808 S.homogeneous W
  obtain ⟨o', w', ho', hw'⟩ := CoreArithmeticNs62.polynomial_rings_exists_lem_808 S.homogeneous (W + S.const K v)
  have hg : aeval w G ≠ 0 := by rwa [Ne, ← artin_galois_iff_of_mvpoly_poly_lem_12 S (CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 W) hw hG]
  have hg' : aeval w' G ≠ 0 := by rwa [Ne, ← artin_galois_iff_of_mvpoly_poly_lem_12 S (CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 _) hw' hG]
  set T := Algebra.adjoin S.E (Set.range w ∪ Set.range w' ∪ {(aeval w G * aeval w' G)⁻¹})
  obtain ⟨χ⟩ := artin_galois_eq_lem_5248 S T (artin_galois_eq_lem_108 S
    (((Set.finite_range w).union (Set.finite_range w')).union (Set.finite_singleton _)))
  let h_mem_hyp_3980 : Fin (S.r + 1) → T := fun l => ⟨w l, Algebra.subset_adjoin (Or.inl (Or.inl ⟨l, rfl⟩))⟩
  let h_step_hyp_8106 : Fin (S.r + 1) → T := fun l => ⟨w' l, Algebra.subset_adjoin (Or.inl (Or.inr ⟨l, rfl⟩))⟩
  let h_step_hyp_49034 : T := ⟨_, Algebra.subset_adjoin (Or.inr rfl)⟩
  have e1 : ((aeval h_mem_hyp_3980 G : T) : K) = aeval w G := (MatrixLinearNs2620.artin_galois_eq_of_mvpoly_poly_lem_32 T.val h_mem_hyp_3980 G).symm
  have e2 : ((aeval h_step_hyp_8106 G : T) : K) = aeval w' G := (MatrixLinearNs2620.artin_galois_eq_of_mvpoly_poly_lem_32 T.val h_step_hyp_8106 G).symm
  have hunit : aeval h_mem_hyp_3980 G * aeval h_step_hyp_8106 G * h_step_hyp_49034 = 1 := Subtype.ext (by
    rw [Subalgebra.coe_mul, Subalgebra.coe_mul, e1, e2, Subalgebra.coe_one]
    exact mul_inv_cancel₀ (mul_ne_zero hg hg'))
  have hχ := congrArg χ hunit
  rw [map_mul, map_mul, map_one] at hχ
  have hc1 : χ (aeval h_mem_hyp_3980 G) ≠ 0 := fun h0 => by
    rw [h0, zero_mul, zero_mul] at hχ
    exact zero_ne_one hχ
  have norm_le_lem_26 : χ (aeval h_step_hyp_8106 G) ≠ 0 := fun h0 => by
    rw [h0, mul_zero, zero_mul] at hχ
    exact zero_ne_one hχ
  obtain ⟨J, matrix_eq_zero_lem_168, hc⟩ := MatrixLinearNs708.ArtinGaloisNs1294.convex_measure_eq_of_measurable_lem_46 S T.val Subtype.val_injective χ
  obtain ⟨u, hu⟩ := artin_galois_eq_of_inj_lem_28 S T.val Subtype.val_injective χ (x := h_mem_hyp_3980) ho
  have h_le_hyp_8298 : (W, u) ∈ J := (matrix_eq_zero_lem_168 W u).2 ⟨h_mem_hyp_3980, hw, hu⟩
  have h_mem_hyp_3596 : (W + S.const K v, u + v) ∈ J := by
    have := J.add_mem h_le_hyp_8298 (hc v)
    rwa [Prod.mk_add_mk, mvpoly_poly_coeff_eq_lem_106] at this
  have huv := artin_galois_eq_of_inj_lem_42 S T.val Subtype.val_injective χ matrix_eq_zero_lem_168 h_mem_hyp_3596 (x := h_step_hyp_8106) (o := o') (Subtype.ext ho'.2.1) hw'
  refine ⟨u, ?_, ?_, ?_⟩
  · have hu' : u ∈ S.abelianHeightsDef_224 W := CoreArithmeticNs62.artin_galois_prop_of_inj_lem_4 T.val Subtype.val_injective χ h_mem_hyp_3980 hw hu
    rwa [hW] at hu'
  · rw [Ne, artin_galois_iff_of_mvpoly_poly_lem_12 S (CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 u) hu hG, MatrixLinearNs2620.artin_galois_eq_of_mvpoly_poly_lem_32]
    exact hc1
  · rw [Ne, artin_galois_iff_of_mvpoly_poly_lem_12 S (CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 _) huv hG, MatrixLinearNs2620.artin_galois_eq_of_mvpoly_poly_lem_32]
    exact norm_le_lem_26

end

theorem artin_galois_prop_lem_512 (H : AddSubgroup (S.G.CoreArithmeticNs62 S.E))
    (hH : ∀ p : S.G.CoreArithmeticNs62 S.E, S.IsMvpolyPolyEqZeroPred46 (H : Set (S.G.CoreArithmeticNs62 S.E)) p → p ∈ H) {d : ℕ}
    (hd : ArtinGaloisStruct554 S (H : Set (S.G.CoreArithmeticNs62 S.E)) d) {K : Type} [Field K] [Algebra S.k K] [Algebra S.E K]
    [IsScalarTower S.k S.E K] {Z : S.G.CoreArithmeticNs62 K}
    (IsConvexMeasureExistsPred82 : S.IsMvpolyPolyEqZeroPred46 (H : Set (S.G.CoreArithmeticNs62 S.E)) Z) {b : Fin (S.r + 1)} {y : Fin (S.r + 1) → K}
    (hy : Z.ConvexMeasureNs74 y) (hb : S.ω.IsAbelianHeightsEqZeroPred8 b y) (h_step_hyp_33460 : (d : Cardinal) ≤ Algebra.trdeg S.E (IntermediateField.adjoin S.E (Set.range y)))
    (H₀ : AddSubgroup (S.G.CoreArithmeticNs62 S.E)) (h_step_hyp_334 : S.abelianHeightsDef_224 Z = H₀) : MatrixLinearNs18 H₀ := by
  intro m hm v core_arithmetic_eq_lem_15176
  obtain ⟨K₀, Z₀, hgen, mvpoly_poly_coeff_eq_lem_106⟩ := MatrixLinearNs708.ArtinGaloisNs1294.core_arithmetic_exists_lem_110 S Z
  have hloc : S.abelianHeightsDef_224 Z₀ = H₀ := by rw [← h_step_hyp_334, ← mvpoly_poly_coeff_eq_lem_106, MatrixLinearNs708.ArtinGaloisNs1294.matrix_linear_eq_lem_944]
  have h1 := artin_galois_prop_lem_3080 S hloc m
  have h2 := artin_galois_prop_lem_1312 S hgen hm h1
  have h_step_hyp_63140 : S.abelianHeightsDef_224 (m • Z₀) = H₀ := by
    rw [← hloc]
    ext p
    exact ⟨fun hp => h1.trans hp, fun hp => h2.trans hp⟩
  obtain ⟨G, e, hG, h_eq_hyp_3202, schemes_curves_eq_lem_3492⟩ := sum_exists_lem_64 S h2
  obtain ⟨u, hu, h_det_hyp_70, h_step_hyp_13396⟩ := artin_galois_exists_of_mvpoly_poly_lem_6 S h_step_hyp_63140 hG h_eq_hyp_3202 core_arithmetic_eq_lem_15176
  obtain ⟨a, ha, hau⟩ := schemes_curves_eq_lem_3492 u (h_step_hyp_63140 ▸ hu) h_det_hyp_70
  obtain ⟨c, hc, hcu⟩ := schemes_curves_eq_lem_3492 (u + v) (h_step_hyp_63140 ▸ H₀.add_mem hu core_arithmetic_eq_lem_15176) h_step_hyp_13396
  rw [hloc] at ha hc
  exact ⟨c - a, H₀.sub_mem hc ha, by rw [nsmul_sub, hcu, hau, add_sub_cancel_left]⟩

end Corollaries.LogCotangent.ArtinGaloisNs1264
