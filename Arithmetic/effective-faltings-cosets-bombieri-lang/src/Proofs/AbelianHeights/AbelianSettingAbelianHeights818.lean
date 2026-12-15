import Proofs.CoreArithmetic.CoreArithmeticNs1526CoreArithmeticExistsPart3
import Proofs.CoreArithmetic.CoreArithmeticNs1526MatrixSumExistsPart2
import Proofs.MatrixLinear.CoreArithmeticNs2522PrimeExistsPred52Part2
import Proofs.CoreArithmetic.CoreArithmeticNs2522CoreArithmetic584Part2
import Proofs.ArtinGalois.CoreArithmeticNs2522NormEqPrimePart2
import Proofs.CoreArithmetic.CoreArithmeticNs2522SumLe468Part2
import Proofs.SchemesCurves.CoreArithmeticNs2522SchemesCurvesExistsPart6
import Proofs.SchemesCurves.AbelianSettingArtinGalois944

open ExplicitBounds ExplicitBounds.AbelianVariety ExplicitBounds.SchemesCurvesGaloisNs ExplicitBounds.LinearRecurrenceNatNs ExplicitBounds.ArtinGaloisNs2366 ExplicitBounds.TorusFourierNs22
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField
    Height Module
  Matrix IsDedekindDomain CoreArithmeticNs2522 CoreArithmeticNs120 CoreArithmeticNs1526

namespace AbelianSetting

open CoreArithmeticNs1384 (artinGaloisDef_944)

variable {K : Ground} {A B : AbelianVariety K} {b n m g : ℕ}

abbrev AbelianVariety.abelianHeightsDef_818 {F : Type} [Field F] (A : AbelianVariety F) : SchemesCurvesStruct128 F :=
  ⟨A.X, A.grp, A.proper, A.integral⟩

abbrev IsAbelianHeightsIffPred16 (A : SchemesCurvesStruct128 K) : AbelianVariety K := ⟨.mk A.X, A.proper, A.integral⟩

private theorem abelian_heights_iff_lem_190 {w} : A.IsIdealPrimeNormIffPred w ↔ IsSchemesCurvesPropPred20 A.abelianHeightsDef_818 w :=
  ⟨fun h s ⟨E, hs⟩ n P hn hP => SchemesCurvesGaloisNs2.ext (h E.p E.e (.ofRingEquiv (f := s.1) fun z =>
    s.2 z z.2) n P.schemesCurvesDef_356 E.above
      (fun z hz => (pow_one z ▸ hs z hz :)) (by simpa [IsIdealMemPred10] using hn) hP),
    fun h p _ e s n P he hs hn hP => congrArg SchemesCurvesGaloisNs2.schemesCurvesDef (h ⟨s.toRingEquiv,
      fun z hz => s.commutes ⟨z, hz⟩⟩
      ⟨⟨p, e, he⟩, by simpa [IsPrimePropPred28] using hs⟩ n (.ofMul P) (by
        simpa [IsIdealMemPred10] using hn) hP)⟩

private theorem core_arithmetic_iff_lem_70 [NumberField K] {w} : A.ArtinGaloisNs3078 w ↔ IsSchemesCurvesPropPred20 A.abelianHeightsDef_818 w :=
  (prime_eq_lem_264 K A.abelianHeightsDef_818 w).symm

private theorem core_arithmetic_iff_lem_972 [NumberField K] {δ : 𝓞 K} :
    A.AbsStruct18 b δ ↔ CoreArithmeticNs2522.AbsStruct18 b (δ : K) A.abelianHeightsDef_818 :=
  and_congr_right' (forall_congr' fun _ =>
    ⟨fun h E u => core_arithmetic_iff_lem_70.1 (h ((ideal_norm_iff_lem E δ).1 u)),
    fun h u => core_arithmetic_iff_lem_70.2 fun s ⟨E, hs⟩ => h E ((ideal_norm_iff_lem E δ).2 u) s ⟨E, hs⟩⟩)

private theorem core_arithmetic_iff_lem_938 {o Z} : A.ConvexMeasureConeNs22 o Z ↔ ∃ c : CoreArithmeticNs2522.WittSubspaceNs1084 A.X (Fin m),
    c.SchemesCurvesNs414 (0 : SchemesCurvesStruct194 A.abelianHeightsDef_818).schemesCurvesDef o ∧
      ∀ y, (∃ P : SchemesCurvesStruct194 A.abelianHeightsDef_818, c.SchemesCurvesNs414 P.schemesCurvesDef y) ↔ y ≠ 0 ∧ y ∈ Z :=
  ⟨fun ⟨c, h⟩ => ⟨⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩, h⟩,
    fun ⟨c, h⟩ => ⟨⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩, h⟩⟩

private theorem abelian_heights_iff_lem_32 {σ Λ} : A.IsDiffOnDiffContExistsPred σ Λ ↔
    ∃ (U : _) (t : Fin (schemesCurvesDef_674 A.abelianHeightsDef_818) → _) (u : _ →+ SchemesCurvesGaloisNs2 A.abelianHeightsDef_818 σ),
      SchemesCurvesStruct172 (U := U) t u ∧ u.ker = Λ :=
  ⟨fun ⟨u, U, t, k, h⟩ => ⟨U, t, u, ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩, k⟩,
    fun ⟨U, t, u, h, k⟩ => ⟨u, U, t, k, h.1, h.2, h.3, h.4⟩⟩

theorem abelian_heights_eq_lem_2760 (h : Isomorphic A.abelianHeightsDef_818 B.abelianHeightsDef_818) : Nonempty (A.toGrp ≅ B.toGrp) := by
  obtain ⟨f, φ, h⟩ := h
  have := A.proper
  have := A.integral
  have := B.proper
  have : IsIntegral A.X.left := GeometricallyIntegral.isIntegral_of_subsingleton A.X.hom
  have : IsLocallyNoetherian A.X.left := LocallyOfFiniteType.isLocallyNoetherian A.X.hom
  have : IsIntegral (A.X ⊗ A.X).left :=
    inferInstanceAs (IsIntegral (Limits.pullback A.X.hom A.X.hom))
  have : LocallyOfFiniteType (A.X ⊗ A.X).hom :=
    inferInstanceAs (LocallyOfFiniteType (Limits.pullback.fst A.X.hom A.X.hom ≫ A.X.hom))
  have mul : μ[A.X] ≫ f.hom = (f.hom ⊗ₘ f.hom) ≫ μ[B.X] :=
    schemes_curves_eq_lem_1340 (S := Set.univ) (Set.image_univ ▸ schemes_curves_eq_lem_2776
      (algebraMap K ArtinGaloisStruct462) (A.X ⊗ A.X)) fun P _ => by
      have e := (h _).symm.trans
        ((congrArg SchemesCurvesGaloisNs2.schemesCurvesDef_356 (φ.map_add (.ofMul (P ≫ fst _ _))
        (.ofMul (P ≫ snd _ _)))).trans
        (congrArg₂ (· * ·) (h _) (h _)))
      rw [← lift_comp_fst_snd P, lift_map_assoc, ← Category.assoc]
      exact e
  refine ⟨Grp.mkIso f (mul_eq_left.1 (?_ : (η[A.X] ≫ f.hom) * _ = _) |>.trans (one_eq_one _).symm)
    mul⟩
  rw [Hom.mul_def, ← lift_map_assoc, ← mul, ← Category.assoc, ← Hom.mul_def, one_eq_one,
    _root_.mul_one]

theorem abelian_heights_eq_of_matrix_lem_6 {A : SchemesCurvesStruct128 K} {σ U} {t : Fin g → _} {u : _ →+ SchemesCurvesGaloisNs2 A σ}
    (h : SchemesCurvesStruct172 (U := U) t u)
    {N : Matrix (Fin m) (Fin g) ℂ} {Q : Matrix (Fin g) (Fin m) ℂ} (k : ∀ v, u (Q *ᵥ N *ᵥ v) = u v) :
      Q * N = 1 := by
  refine ext_iff_mulVec.2 fun v => sub_eq_zero.1 ?_
  have z : ∀ c : ℂ, u (c • ((Q * N) *ᵥ v - 1 *ᵥ v)) = 0 := fun c => by
    rw [smul_sub, map_sub, ← mulVec_smul, ← mulVec_mulVec, k, one_mulVec, sub_self]
  have d := h.deriv.comp_hasDerivAt_of_eq 0 ((hasDerivAt_id (0 : ℂ)).smul_const
    ((Q * N) *ᵥ v - 1 *ᵥ v)) (by simp)
  simp only [Function.comp_def, id, z] at d
  simpa using d.unique (hasDerivAt_const _ _)

private theorem abelian_heights_prop_of_log_height_finrank_lem {M D D' E : ℕ} {L : schemesCurvesDef_174} [NumberField L]
    (z : WittSubspaceNs800 g M L)
    (M₀ : M ≠ 0) (h_dvd_hyp_98 : 8 ∣ M) {x : ℝ}
    (x₀ : 0 ≤ x) (hL : finrank ℚ L ≤ D) (h : logHeight z.y ≤ E * x) (le : D + E ≤ D') :
    IsLogHeightFinrankExistsPred6 ⟨z.Ω, z.absDef_314⟩ D' (D' * x) :=
  have ⟨y, κ, e, hy⟩ := z.log_height_exists_lem M₀ h_dvd_hyp_98
  ⟨L, ‹_›, z.i, y, κ, e, hL.trans (le_self_add.trans le), hy.trans (h.trans (by gcongr; omega))⟩

theorem abelian_heights_eq_lem_2838 {D E D' E' : ℕ × ℕ × ℕ → ℕ}
    (h : ∀ g, ∃ M ≠ 0, 8 ∣ M ∧ ∀ d k, CoreArithmeticNs1806 g M d (D (g, d, k)) (E (g, d, k)))
    (h' : ∀ g, ∃ M ≠ 0, 8 ∣ M ∧ ∀ d k, k ≠ 0 → IsFinrankMatrixLePred2 g M d k (D' (g, d, k)) (E' (g, d, k))) :
    PolynomialRingsNs100 fun x => D x + E x + (D' x + E' x) := by
  intro K _ A S σ Λ k good hΛ k₀
  obtain ⟨U, t, u, hu, rfl⟩ := abelian_heights_iff_lem_32.1 hΛ
  have : 0 ≤ Real.log |(discr K : ℝ)| := (Real.log_intCast_nonneg _).trans_eq (Real.log_abs _).symm
  refine ⟨?_, fun Ω ⟨N, N₀, h₁, h₂⟩ => ?_⟩
  · obtain ⟨M, M₀, h_dvd_hyp_98, h⟩ := h A.primeSpectrumDef_2
    obtain ⟨L, _, z, N, Q, hL, h₁, h₂, h₃, h₄⟩ :=
      h _ k K A.abelianHeightsDef_818 S σ U t u le_rfl rfl (fun w hw => core_arithmetic_iff_lem_70.1 (good w hw)) hu
    exact ⟨⟨z.Ω, z.absDef_314⟩, ⟨N, Q, abelian_heights_eq_of_matrix_lem_6 hu h₁,
      fun z hz => ((h₃ z).1 hz).imp fun _ => Eq.symm, by rintro _ ⟨n, rfl⟩; exact h₂ n⟩,
      abelian_heights_prop_of_log_height_finrank_lem z M₀ h_dvd_hyp_98 (by positivity) hL h₄ le_self_add⟩
  · obtain ⟨M, M₀, h_dvd_hyp_98, h⟩ := h' A.primeSpectrumDef_2
    obtain ⟨L, _, z, e, hL, h₄⟩ := h _ k k₀ K A.abelianHeightsDef_818 S σ U t u Ω.1 N le_rfl rfl
      (fun w hw => core_arithmetic_iff_lem_70.1 (good w hw)) hu Ω.2 N₀ (fun v core_arithmetic_eq_lem_15176 => (h₁ v core_arithmetic_eq_lem_15176).imp fun _ => Eq.symm)
      fun n => (map_nsmul u _ _).symm.trans (h₂ _ ⟨n, rfl⟩)
    obtain rfl : ⟨z.Ω, z.absDef_314⟩ = Ω := Subtype.ext e
    exact abelian_heights_prop_of_log_height_finrank_lem z M₀ h_dvd_hyp_98 (by positivity) hL h₄ le_add_self

theorem abelian_heights_exists_lem_192 {X : Type*} {r : X → X → Prop} (symm : ∀ x y, r x y → r y x) (N : ℕ)
    {p : X → Prop} (h : ∀ f : Fin (N + 1) → X, (∀ i, p (f i)) → ∃ a b, a ≠ b ∧ r (f a) (f b)) :
    ∃ l : List X, l.length ≤ N ∧ ∀ x, p x → ∃ y ∈ l, r x y := by
  induction N generalizing p with
  | zero =>
    exact ⟨[], le_rfl, fun x hx => (h (fun _ => x) fun _ => hx).elim fun a ⟨b, k, _⟩ => by omega⟩
  | succ N ih =>
    by_cases! k : ∀ x, ¬ p x
    · exact ⟨[], by simp, fun x hx => (k x hx).elim⟩
    obtain ⟨y, hy⟩ := k
    obtain ⟨l, hl, hl'⟩ := ih (p := fun x => p x ∧ ¬ r x y) fun f hf => by
      obtain ⟨a, b, ne, e⟩ := h (Fin.cons y f) (Fin.cases hy fun i => (hf i).1)
      cases a using Fin.cases <;> cases b using Fin.cases
      exacts [(ne rfl).elim, ((hf _).2 (symm _ _ e)).elim, ((hf _).2 e).elim,
        ⟨_, _, mt (congrArg _) ne, e⟩]
    refine ⟨y :: l, by simpa, fun x hx => ?_⟩
    by_cases c : r x y
    · exact ⟨y, by simp, c⟩
    · exact (hl' x ⟨hx, c⟩).imp fun _ k => ⟨by simp [k.1], k.2⟩

theorem ideal_iff_of_prime_spectrum_lem_30 {R : Type} [CommRing R] [IsDedekindDomain R] [Fintype (ClassGroup R)]
    (S : Finset (HeightOneSpectrum R)) : ∃ δ ≠ 0, ∀ w, w ∈ S ↔ δ ∈ w.asIdeal := by
  have : ∀ w : HeightOneSpectrum R, ∃ x ≠ 0, ∀ v : HeightOneSpectrum R, x ∈ v.asIdeal ↔ w = v :=
    fun w => by
    have m : w.asIdeal ∈ nonZeroDivisors (Ideal R) := mem_nonZeroDivisors_of_ne_zero w.ne_bot
    have e := pow_card_eq_one (x := ClassGroup.mk0 ⟨_, m⟩)
    rw [← map_pow, SubmonoidClass.mk_pow, ClassGroup.mk0_eq_one_iff] at e
    obtain ⟨x, hx⟩ := e
    have := fun v : HeightOneSpectrum R => v.isPrime
    refine ⟨x, fun e => pow_ne_zero _ (nonZeroDivisors.ne_zero m) (hx.trans (by simp [e])), fun v =>
      ?_⟩
    rw [← Ideal.span_singleton_le_iff_mem, ← Ideal.submodule_span_eq, ← hx,
      Ideal.IsPrime.pow_le_iff Fintype.card_ne_zero]
    exact ⟨fun le => HeightOneSpectrum.ext (w.isMaximal.eq_of_le v.isPrime.ne_top le), fun e =>
      e ▸ le_rfl⟩
  choose x x₀ hx using this
  refine ⟨∏ w ∈ S, x w, Finset.prod_ne_zero_iff.2 fun w _ => x₀ w, fun v => ?_⟩
  have := v.isPrime
  simp [Ideal.IsPrime.prod_mem_iff, hx]

open ExplicitBounds.AbelianVariety.Complex in
theorem schemes_curves_eq_lem_2098 {F : Type} [Field F] (A : AbelianVariety F) :
    ∃ n : ℕ, topologicalKrullDim A.X.left = n := by
  obtain ⟨n, ⟨C⟩⟩ := schemes_curves_exists_of_scheme_lem_12 ⟨A.X, A.grp, A.proper, A.integral⟩
  refine ⟨n, le_antisymm ?_ ((schemes_curves_le_lem_110 C.o).trans
    ((PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim C.S).symm.trans_le
      (AbelianVariety.Complex.IsSchemesCurvesExistsPred136 C.θ).isOpenEmbedding.isInducing.topologicalKrullDim_le))⟩
  rw [topologicalKrullDim, Order.krullDim_eq_iSup_coheight]
  refine iSup_le fun Z => ?_
  obtain ⟨x, hx⟩ := Z.2.nonempty
  obtain ⟨R, θ, _, ⟨y, rfl⟩, -⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (U := ⊤) (x := x) trivial
  obtain ⟨Z', IsConvexMeasureExistsPred82⟩ := (TopologicalSpace.IrreducibleCloseds.orderIsoOfIsOpenEmbedding θ
    θ.isOpenEmbedding).surjective ⟨Z, y, hx⟩
  rw [← show TopologicalSpace.IrreducibleCloseds.map θ θ.continuous Z' = Z from
    congrArg Subtype.val IsConvexMeasureExistsPred82, θ.isOpenEmbedding.coheight_map]
  exact (Order.coheight_le_krullDim Z').trans
    ((PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim R).trans_le (C.schemes_curves_le_lem θ y))

theorem schemes_curves_prop_lem_848 (i : A.toGrp ≅ B.toGrp) {o : Fin m → _} {Z} (h : B.ConvexMeasureConeNs22 o Z) :
    A.ConvexMeasureConeNs22 o Z := by
  let f : A.X ≅ B.X := (Grp.forget _).mapIso i
  obtain ⟨c, origin, points⟩ := core_arithmetic_iff_lem_938.1 h
  refine core_arithmetic_iff_lem_938.2 ⟨WittSubspaceNs1084.tensorLiouvilleDef_10 c f, ?_, fun y => Iff.trans ⟨?_, ?_⟩ (points y)⟩
  · rw [WittSubspaceNs1084.schemes_curves_iff_lem_212 c]
    have : (0 : SchemesCurvesStruct194 A.abelianHeightsDef_818).schemesCurvesDef ≫ f.hom.left =
      (0 : SchemesCurvesStruct194 B.abelianHeightsDef_818).schemesCurvesDef :=
      congrArg CommaMorphism.left (MonObj.one_comp (f := i.hom.hom.hom) :)
    rw [this]
    exact origin
  · rintro ⟨P, hP⟩
    exact ⟨Additive.ofMul (P.schemesCurvesDef_356 ≫ f.hom), (WittSubspaceNs1084.schemes_curves_iff_lem_212 c f _ y).1 hP⟩
  · rintro ⟨P, hP⟩
    refine ⟨Additive.ofMul (P.schemesCurvesDef_356 ≫ f.inv), (WittSubspaceNs1084.schemes_curves_iff_lem_212 c f _ y).2 ?_⟩
    have : P.schemesCurvesDef = ((P.schemesCurvesDef_356 ≫ f.inv) ≫ f.hom).left := by
      rw [Category.assoc, f.inv_hom_id, Category.comp_id]
      rfl
    rwa [this] at hP

private theorem abelian_heights_eq_lem_304 [NumberField K] : IsAbsExistsPred284 A := by
  refine ⟨?_, fun _ => core_arithmetic_iff_lem_70.trans abelian_heights_iff_lem_190.symm, ?_, fun σ => ?_, fun B =>
    ⟨fun m o Z h =>
    ⟨fun h' => ?_, fun ⟨f⟩ => schemes_curves_prop_lem_848 f.symm h⟩, fun b δ f k => ⟨.trans (Eq.le ?_) k.1,
      fun w hw =>
      (k.2 w hw).imp fun _ ⟨p, q, r, ⟨i⟩⟩ => ⟨p, q, r, ⟨f.symm ≪≫ i⟩⟩⟩⟩⟩
  · obtain ⟨n, h⟩ := schemes_curves_eq_lem_2098 A
    rw [AbelianVariety.primeSpectrumDef_2, h]
    rfl
  · obtain ⟨S, hS⟩ := (core_arithmetic_eq_lem_4054 K A.abelianHeightsDef_818).2
    exact S.finite_toSet.subset fun w hw => by_contra fun k => hw (core_arithmetic_iff_lem_70.2 (hS w k))
  · obtain ⟨U, t, u, h⟩ := core_arithmetic_exists_lem_1310 A.abelianHeightsDef_818 σ
    exact ⟨_, abelian_heights_iff_lem_32.2 ⟨U, t, u, h, rfl⟩⟩
  · obtain ⟨c, o₁, h⟩ := core_arithmetic_iff_lem_938.1 h
    obtain ⟨c', o₂, h'⟩ := core_arithmetic_iff_lem_938.1 h'
    exact abelian_heights_eq_lem_2760 (schemes_curves_prop_lem_506 c c' (fun y => (h y).trans (h' y).symm) o₁ o₂)
  · unfold AbelianVariety.primeSpectrumDef_2
    exact IsHomeomorph.topologicalKrullDim_eq _
      ((Over.forget _).mapIso ((Grp.forget _).mapIso f)).hom.homeomorph.isHomeomorph ▸ rfl

private theorem abelian_heights_ne_zero_lem_270 (Ω : Siegel g) : matrixSumMatrixDef_10 Ω ≠ 0 := fun e => by
  have h : ComplexAnalyticNs12 Ω.1 := Ω.2
  refine abs_ne_zero_lem_314 h (by decide : Even 8) (by decide) 0 (funext fun c => ?_)
  have a : Arithmetic2.AbelianHeights.matrixDef_668 8 Ω.1 c = matrixSumMatrixDef_10 Ω c := by
    unfold matrixSumMatrixDef_10 Arithmetic2.AbelianHeights.matrixDef_668 Arithmetic2.AbelianHeights.matrixDef_362
    refine tsum_congr fun n => congrArg Complex.exp ?_
    rw [dotProduct_add, mul_add]
    congr 1
    simp only [dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.zero_apply]
    push_cast
    ring
  rw [sum_eq_of_matrix_lem_112 h.1, e, Pi.zero_apply] at a
  replace a := (mul_eq_zero.1 a).resolve_left (pow_ne_zero _ (Complex.exp_ne_zero _))
  rw [CoreArithmeticNs2522.witt_subspace_eq_lem_3402 h, complex_analytic_prop_lem_48, zero_add, ← matrixMatrixDef_44, a, mul_zero,
    Pi.zero_apply]

theorem IsCombinatoricsGraphIffPred16 : CMFieldProperties := by
  refine ⟨fun K _ => ⟨⟨?_, ideal_iff_of_prime_spectrum_lem_30⟩, fun _ => abelian_heights_eq_lem_304⟩, fun _ _ => schemes_curves_eq_lem_2098,
    fun g =>
    ⟨abelian_heights_ne_zero_lem_270, ?_, ?_, fun n h =>
      have ⟨K, i, A, k⟩ := schemes_curves_eq_lem_1040 g n h; ⟨K, i, IsAbelianHeightsIffPred16 A, k⟩⟩⟩
  · let β := (RingOfIntegers.basis K).reindex (Fintype.equivFin _)
    refine ⟨_, (integralBasis K).reindex (Fintype.equivFin _), fun i k j => β.repr (β i * β j) k,
      fun i j => ?_⟩
    simpa only [β, map_sum, map_zsmul, map_mul, Basis.reindex_apply, integralBasis_apply] using
      (congrArg (algebraMap _ K) (β.sum_repr (β i * β j))).symm
  · obtain ⟨K, _, A, σ, U, t, u, Ω, N, d, hu, h_step_hyp_61992, N₀, h⟩ := matrix_linear_eq_lem_10984 g
    exact ⟨K, ‹_›, IsAbelianHeightsIffPred16 A, d, σ, _, ⟨Ω, h_step_hyp_61992⟩, abelian_heights_iff_lem_32.2 ⟨U, t, u, hu, rfl⟩, N, N₀,
      fun z hz => ((h z).1 hz).imp fun _ => Eq.symm, fun z ⟨n, e⟩ =>
        nsmul_mem ((h z).2 ⟨n, e.symm⟩) 1⟩
  · obtain ⟨K, _, A, w, d, h⟩ := matrix_linear_eq_lem_11506 _ g.succ_ne_zero
    exact ⟨K, ‹_›, IsAbelianHeightsIffPred16 A, d, w, mt core_arithmetic_iff_lem_70.1 h⟩

private theorem abelian_heights_eq_of_computable_lem_6 {H : ℕ → ℕ → ℕ} (h : ∀ b n, ∀ g ≤ b, CoreArithmeticNs2442 g (min b n) n (H b n)) :
    Count2 fun b n => (b + 1) * H b n := fun b n K _ d D => by
  choose l hl hl' using fun g : Fin (b + 1) => abelian_heights_exists_lem_192
    (r := fun A B : AbelianVariety K => Nonempty (A.toGrp ≅ B.toGrp)) (fun _ _ ⟨f⟩ => ⟨f.symm⟩)
    (H b n) (p := fun A => A.primeSpectrumDef_2 = g ∧ A.AbsStruct18 b n.factorial) fun f hf =>
      (h b n g g.is_le K (fun i => (f i).abelianHeightsDef_818) d D (fun i => (hf i).1) fun i w E lt =>
        core_arithmetic_iff_lem_70.1
        ((hf i).2.2 w (by
          rwa [← not_le, ← E.prime.1.dvd_factorial, ← val_iff_lem_74 E, IsIdealMemPred10,
            Int.cast_natCast] at lt))).imp
          fun _ => Exists.imp fun _ k => ⟨k.1, abelian_heights_eq_lem_2760 k.2⟩
  refine ⟨(List.ofFn l).flatten, ?_, fun A good => (hl' ⟨_, Nat.lt_succ_of_le good.1⟩ A ⟨rfl,
    good⟩).imp fun B k =>
    ⟨List.mem_flatten.2 ⟨_, List.mem_ofFn.2 ⟨_, rfl⟩, k.1⟩, k.2⟩⟩
  rw [List.length_flatten, List.map_ofFn, List.sum_ofFn]
  exact (Finset.sum_le_card_nsmul _ _ _ fun g _ => hl g).trans_eq (by simp)

private theorem abelian_heights_iff_lem_52 {β : Basis (Fin n) ℚ K} {x : ExplicitConstantsForm n} :
    CoreArithmeticNs3336 (coreArithmeticDef_110 β) x A ↔ CoreArithmeticNs2522.CoreArithmeticNs3336 (x.core_arithmetic_eq_lem_110 β) A.abelianHeightsDef_818 := by
  refine core_arithmetic_iff_lem_938.trans (Iff.trans ?_ ((and_iff_right fun a ha =>
    ?_).trans (and_iff_right fun Q hQ t ht => ?_)).symm)
  · exact exists_congr fun _ => and_congr_right' (forall_congr' fun _ => iff_congr .rfl
      (and_congr_right' (List.forall_mem_map.trans (by simp only [List.map_map]; rfl)).symm))
  · obtain ⟨v, -, rfl⟩ := List.mem_map.1 ha
    exact Subtype.prop _
  · obtain ⟨Q, -, rfl⟩ := List.mem_map.1 hQ
    obtain ⟨t, -, rfl⟩ := List.mem_map.1 ht
    exact Subtype.prop _

private theorem artin_galois_prop_lem_546 {Φ : matrixDef_560} {Q : ∀ {X : Type}, (X → Prop) →
    Prop} (h : ∀ (K : schemesCurvesDef_174) [NumberField K] n
    (β : Basis (Fin n) ℚ K) T, CombinatoricsGraphNs914 β T → ∀ δ b, δ ≠ 0 → IsIntegral ℤ (coreArithmeticDef_110 β δ) →
      (∀ x ∈ Φ T δ b, ∃ A : SchemesCurvesStruct128 K, CoreArithmeticNs2522.AbsStruct18 b (coreArithmeticDef_110 β δ) A ∧
        CoreArithmeticNs2522.CoreArithmeticNs3336 (ExplicitConstantsForm.core_arithmetic_eq_lem_110 β x) A) ∧
        ∀ A : SchemesCurvesStruct128 K, CoreArithmeticNs2522.AbsStruct18 b (coreArithmeticDef_110 β δ) A →
          Q fun x => x ∈ Φ T δ b ∧ CoreArithmeticNs2522.CoreArithmeticNs3336 (ExplicitConstantsForm.core_arithmetic_eq_lem_110 β x) A) :
    IsMatrixIffPred Φ Q := fun K _ n β T δ b table δ₀ => by
  have e₁ : (fun v => (β.equivFun.symm v : Algebraic2)) = coreArithmeticDef_110 β := funext fun v => by
    rw [coreArithmeticDef_110, Basis.equivFun_symm_apply]
  have e₂ : coreArithmeticDef_110 β (β.equivFun δ) = (δ : K) := by
    rw [← e₁]; simp only [LinearEquiv.symm_apply_apply]
  obtain ⟨p, q⟩ :=
    h K n β T table _ b (β.equivFun.map_ne_zero_iff.2 (RingOfIntegers.coe_ne_zero_iff.2 δ₀))
    (e₂ ▸ δ.isIntegral_coe.map K.val.toRingHom.toIntAlgHom)
  simp only [e₁, abelian_heights_iff_lem_52, core_arithmetic_iff_lem_972, ← e₂]
  exact ⟨fun x hx => (p x hx).elim fun A k => ⟨IsAbelianHeightsIffPred16 A, k⟩, fun A => q A.abelianHeightsDef_818⟩

attribute [local irreducible] Computable CoreArithmeticNs120.abelianHeightsDef_6 abelianHeightsDef_378 in
theorem core_arithmetic_eq_lem_14858 : IsComputableEqPred := by
  refine ⟨IsCombinatoricsGraphIffPred16, fun e C => ⟨fun h => ⟨?_,
    fun g d F _ _ A hg hd => (core_arithmetic_eq_lem_21144 e C h g d).ncard_abs_le_of_finrank_lem F A.abelianHeightsDef_818 hd hg,
    abelian_heights_eq_of_computable_lem_6 fun b n => (core_arithmetic_eq_lem_3582 e C h b n _ le_rfl).classes,
      artin_galois_prop_lem_546 (core_arithmetic_eq_lem_5704 e C h),
    artin_galois_prop_lem_546 fun K _ n β T t δ b o i => (core_arithmetic_eq_lem_5812 e C h K n β T t δ b o i).imp_right fun ⟨p,
      q⟩ A good =>
      (p A good).imp fun x k => ⟨k, fun y l => q y l.1 x k.1 A A l.2 k.2 ⟨.refl _, .id _,
        fun _ => by simp⟩⟩⟩,
    artin_galois_prop_lem_546 fun K _ n β T t δ b o i => ⟨core_arithmetic_eq_lem_10732 e C K n β T t δ b o i, fun _ _ => trivial⟩,
    fun he hC => ⟨computable_prop_lem_130 he hC, computable_eq_lem_1312 he hC, ?_⟩⟩⟩
  · have h := computable_eq_lem_168 h
    exact abelian_heights_eq_lem_2838
      (fun g => ⟨_, (h _).1, (h _).2.1, fun _ _ =>
        (h (8 * g)).2.2.core_arithmetic_prop_lem_584 (h _).1 (h _).2.1 fun _ => sum_le_lem_488 _⟩)
      fun g => ⟨_, (h g).1, (h g).2.1, fun _ _ hk =>
        (h g).2.2.core_arithmetic_prop_lem_2596 (h g).1 (h g).2.1 hk fun _ => sum_le_lem_488 _⟩
  · have E := (computable_prop_lem_94 (computable_eq_lem_888 he)
      (computable_eq_lem_620 he hC (computable_eq_lem_888 he))).comp (.fst (α := ℕ) (β := ℕ))
    exact LinearRecurrenceNatNs4.computable_eq_lem_1212 (LinearRecurrenceNatNs4.computable_eq_lem_1048 .fst (.const 1))
      (computable_eq_lem_106 .fst (computable_eq_lem_64 .fst E .snd) .snd)

end AbelianSetting
