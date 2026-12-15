module
public import Proofs.CoreArithmetic.CoreArithmeticNs2408ConvexMeasureNs1966
public import Proofs.SchemesCurves.SchemesCurvesNs750SchemesCurvesLe
public import Proofs.PolynomialRings.ArtinGaloisNs2892IndependenceDerivEqMvpoly

noncomputable section
namespace Arithmetic2.AbelianHeights.CoreArithmeticNs2408
open CategoryTheory AlgebraicGeometry MonObj NumberField IsDedekindDomain Neron Topology

namespace SchemesCurvesNs750

theorem schemes_curves_eq_of_scheme_lem_254 {X Y : Scheme.{0}} (f : X ⟶ Y) [LocallyQuasiFinite f] {x y : X} (h : x ⤳ y)
    (e : f x = f y) : x = y := by
  haveI : DiscreteTopology (f ⁻¹' {f y}) := (f.isDiscrete_preimage_singleton (f y)).to_subtype
  have hs : (⟨x, e⟩ : f ⁻¹' {f y}) ⤳ ⟨y, rfl⟩ := IsInducing.subtypeVal.specializes_iff.mp h
  exact congrArg Subtype.val hs.eq

theorem schemes_curves_lt_of_scheme_lem_10 (hD : IsSchemeLtPred) {X : Scheme.{0}} {R : Type} [CommRing R] [IsNoetherianRing R]
    [Ring.DimensionLEOne R] (h : X ⟶ Spec (.of R)) [LocallyOfFiniteType h] [QuasiCompact h] :
    TopologicalSpace.NoetherianSpace X ∧ topologicalKrullDim X < ⊤ := by
  haveI : CompactSpace X :=
    ⟨by simpa using QuasiCompact.isCompact_preimage (f := h) Set.univ isOpen_univ isCompact_univ⟩
  haveI : IsNoetherian X := { __ := LocallyOfFiniteType.isLocallyNoetherian h }
  exact ⟨inferInstance, hD X R h inferInstance inferInstance⟩

theorem schemes_curves_eq_of_scheme_lem_264 (hPG : ContStruct4) {X : Scheme.{0}} [IsIntegral X]
    [TopologicalSpace.NoetherianSpace X] (hX : topologicalKrullDim X < ⊤) (g : X ⟶ X)
    (hg : ∀ x y, x ⤳ y → g x = g y → x = y) : g (genericPoint X) = genericPoint X := by
  obtain ⟨x, m, hm, hx, hmax⟩ := hPG X g g.continuous hX hg
  obtain rfl : genericPoint X = x := hmax _ (genericPoint_specializes x)
  have key : ∀ k, g^[k + 1] (genericPoint X) = genericPoint X → g (genericPoint X) = genericPoint X := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro hk
      apply ih
      rw [Function.iterate_succ_apply] at hk
      have := (genericPoint_specializes (g (genericPoint X))).map (g.continuous.iterate (k + 1))
      rw [hk] at this
      exact (this.antisymm (genericPoint_specializes _)).eq
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  exact key k hx

variable {X : Scheme.{0}} [IsIntegral X]

def schemesCurvesDef_62 (g : X ⟶ X) (hg : g (genericPoint X) = genericPoint X) : X.functionField ⟶ X.functionField :=
  X.presheaf.stalkSpecializes (by rw [hg] : g (genericPoint X) ⤳ genericPoint X) ≫ g.stalkMap (genericPoint X)

theorem schemes_curves_eq_lem_1478 (g : X ⟶ X) (hg : g (genericPoint X) = genericPoint X) (V : X.Opens) [Nonempty V]
    [Nonempty (g ⁻¹ᵁ V)] (t : Γ(X, V)) :
    schemesCurvesDef_62 g hg (X.germToFunctionField V t) = X.germToFunctionField (g ⁻¹ᵁ V) (g.app V t) := by
  have e : X.germToFunctionField V ≫ schemesCurvesDef_62 g hg = g.app V ≫ X.germToFunctionField (g ⁻¹ᵁ V) := by
    simp only [Scheme.germToFunctionField, schemesCurvesDef_62]
    rw [← Category.assoc, TopCat.Presheaf.germ_stalkSpecializes, Scheme.Hom.germ_stalkMap]
  have := congrArg (fun q => q t) e
  simpa only [CommRingCat.comp_apply] using this

theorem schemes_curves_prop_lem_402 {K : Type} [Field K] {A : AbelianVariety K} {P : A.points_2 (algebraMap K A.SchemesCurvesStruct8)}
    (hP : IsArtinGaloisPropPred76 P (RingHom.id _)) (N : ℕ)
    (hg : (𝟙 A.toOver ^ N).left (genericPoint A.toOver.left) = genericPoint A.toOver.left) :
    IsArtinGaloisPropPred76 (N • P) (schemesCurvesDef_62 (𝟙 A.toOver ^ N).left hg).hom := by
  unfold IsArtinGaloisPropPred76 at hP ⊢
  have e1 : Additive.toMul (N • P) = Additive.toMul P ≫ 𝟙 A.toOver ^ N := by
    rw [MonObj.comp_pow, Category.comp_id]; rfl
  rw [e1, Over.comp_left, hP]
  simp [schemesCurvesDef_62, Spec.map_comp, Category.assoc]

theorem schemes_curves_prop_lem_52 (hPL : CoreArithmeticStruct500) {K : Type} [Field K] {A : AbelianVariety K} {a b : ℕ}
    {φ ψ : A.SchemesCurvesStruct8 →ₐ[K] A.SchemesCurvesStruct8} (ha : IsArtinGaloisExistsPred590 A a φ) (hb : IsArtinGaloisExistsPred590 A b ψ) :
    IsArtinGaloisExistsPred590 A (a * b) (φ * ψ) := by
  obtain ⟨P, hP, h_supp_mem_hyp_66⟩ := ha
  obtain ⟨Q, hQ, h_eq_hyp_9456⟩ := hb
  have L := hPL K A.SchemesCurvesStruct8 A (algebraMap K _)
  obtain rfl : Q = P := (L.1 _ (RingHom.id_comp _)).unique hQ hP
  have hφ : (φ : A.SchemesCurvesStruct8 →+* A.SchemesCurvesStruct8).comp (algebraMap K _) = algebraMap K _ := φ.comp_algebraMap
  have h1 := (L.2.2.2 A.SchemesCurvesStruct8 φ (algebraMap K _) hφ).2 _ _ hQ
  have h2 := (L.2.2.2 A.SchemesCurvesStruct8 φ (algebraMap K _) hφ).2 _ _ h_eq_hyp_9456
  rw [RingHom.comp_id] at h1
  have e : A.schemesCurvesDef_530 (φ : A.SchemesCurvesStruct8 →+* A.SchemesCurvesStruct8) hφ Q = a • Q := (L.1 _ hφ).unique h1 h_supp_mem_hyp_66
  rw [map_nsmul, e, smul_smul, mul_comm b a] at h2
  exact ⟨Q, hQ, h2⟩

theorem schemes_curves_prop_lem_336 (hPL : CoreArithmeticStruct500) {K : Type} [Field K] {A : AbelianVariety K} {n : ℕ}
    {φ : A.SchemesCurvesStruct8 →ₐ[K] A.SchemesCurvesStruct8} (h : IsArtinGaloisExistsPred590 A n φ) (k : ℕ) : IsArtinGaloisExistsPred590 A (n ^ k) (φ ^ k) := by
  induction k with
  | zero =>
    obtain ⟨P, hP, -⟩ := h
    exact ⟨P, hP, by rw [pow_zero, one_smul]; exact hP⟩
  | succ k ih => rw [pow_succ', pow_succ']; exact schemes_curves_prop_lem_52 hPL h ih

theorem schemes_curves_mem_lem_224 {L R : Type} [Field L] [CommRing R] [Algebra R L] {A : AbelianVariety L}
    (𝒩 : SchemesCurvesNs618 A R) (f : 𝒩.left ⟶ 𝒩.left) (g : A.toOver.left ⟶ A.toOver.left)
    (hg : g (genericPoint _) = genericPoint _) (e : 𝒩.generic ≫ f = g ≫ 𝒩.generic) {y : 𝒩.left}
    {x : A.SchemesCurvesStruct8} (hx : x ∈ 𝒩.localRing (f y)) : schemesCurvesDef_62 g hg x ∈ 𝒩.localRing y := by
  obtain ⟨U, hU, coeff_ne_zero_of_val_lem, s, rfl⟩ := hx
  have gen : ∀ V : 𝒩.left.Opens, Nonempty (𝒩.generic ⁻¹ᵁ V) → 𝒩.generic (genericPoint _) ∈ V := fun V h =>
    ((genericPoint_spec _).mem_open_set_iff (𝒩.generic ⁻¹ᵁ V).isOpen).mpr (by simpa using h)
  have pt : f (𝒩.generic (genericPoint A.toOver.left)) = 𝒩.generic (genericPoint _) := by
    rw [← Scheme.Hom.comp_apply, e, Scheme.Hom.comp_apply, hg]
  have hne' : Nonempty (𝒩.generic ⁻¹ᵁ (f ⁻¹ᵁ U)) := ⟨⟨genericPoint _, by simpa [pt] using gen U coeff_ne_zero_of_val_lem⟩⟩
  haveI := coeff_ne_zero_of_val_lem
  haveI : Nonempty (g ⁻¹ᵁ (𝒩.generic ⁻¹ᵁ U)) := ⟨⟨genericPoint _, by simpa [hg] using gen U coeff_ne_zero_of_val_lem⟩⟩
  refine ⟨f ⁻¹ᵁ U, hU, hne', f.app U s, ?_⟩
  rw [schemes_curves_eq_lem_1478]
  have key : ∀ (a b : A.toOver.left ⟶ 𝒩.left) (_ : a = b) (ha : genericPoint _ ∈ a ⁻¹ᵁ U)
      (hb : genericPoint _ ∈ b ⁻¹ᵁ U), A.toOver.left.presheaf.germ (a ⁻¹ᵁ U) _ ha (a.app U s) =
        A.toOver.left.presheaf.germ (b ⁻¹ᵁ U) _ hb (b.app U s) := by
    rintro a _ rfl _ _; rfl
  exact key (g ≫ 𝒩.generic) (𝒩.generic ≫ f) e.symm _ _

theorem schemes_curves_mem_lem_270 {L R : Type} [Field L] [CommRing R] [Algebra R L] {A : AbelianVariety L}
    (𝒩 : SchemesCurvesNs618 A R) (f : 𝒩.left ⟶ 𝒩.left) (g : A.toOver.left ⟶ A.toOver.left)
    (hg : g (genericPoint _) = genericPoint _) (e : 𝒩.generic ≫ f = g ≫ 𝒩.generic)
    (φ : A.SchemesCurvesStruct8 →ₐ[L] A.SchemesCurvesStruct8) (hφ : ∀ x, φ x = schemesCurvesDef_62 g hg x) (k : ℕ) :
    ∀ {y : 𝒩.left} {x : A.SchemesCurvesStruct8}, x ∈ 𝒩.localRing (f^[k] y) → (φ ^ k) x ∈ 𝒩.localRing y := by
  induction k with
  | zero => intro y x hx; simpa using hx
  | succ k ih =>
    intro y x hx
    rw [Function.iterate_succ_apply] at hx
    rw [pow_succ', AlgHom.mul_apply, hφ]
    exact schemes_curves_mem_lem_224 𝒩 f g hg e (ih hx)

theorem schemes_curves_iff_of_prime_spectrum_val_lem {K F : Type} [Field K] [NumberField K] [Field F] [Algebra K F]
    (w : HeightOneSpectrum (𝓞 K)) (O : Subalgebra (𝓞 K) F) (hO : IsSmoothPlace K O)
    (hw : ∀ c : K, algebraMap K F c ∈ O ↔ w.valuation K c ≤ 1) (φ : F →ₐ[K] F) (h : ∀ x ∈ O, φ x ∈ O) (x : F) :
    φ x ∈ O ↔ x ∈ O := by
  refine ⟨fun hx => ?_, h x⟩
  by_cases x0 : x = 0
  · rw [x0]; exact O.zero_mem
  obtain ⟨c, c0, h1, h2⟩ := ArtinGaloisNs2892.polynomial_rings_eq_lem_4674 K F w O hO hw x x0
  have h_ne_zero_hyp_170 : algebraMap K F c ≠ 0 := (map_ne_zero _).mpr c0
  have hc : algebraMap K F c ∈ O := by
    have := O.mul_mem hx (h _ h2)
    rwa [← map_mul, mul_div_cancel₀ _ x0, AlgHom.commutes] at this
  have : x = algebraMap K F c * (x / algebraMap K F c) := by field_simp
  rw [this]
  exact O.mul_mem hc h1

theorem schemes_curves_exists_of_closed_scheme_lem (hPG : ContStruct4) {X S : Scheme.{0}} (p : X ⟶ S) (f : X ⟶ X)
    [LocallyQuasiFinite f] (hf : f ≫ p = p) [TopologicalSpace.NoetherianSpace X] (hX : topologicalKrullDim X < ⊤)
    (s : S) (hs : IsClosed ({s} : Set S)) (coeff_ne_zero_of_val_lem : ∃ x, p x = s) :
    ∃ (z : X) (m : ℕ), p z = s ∧ 0 < m ∧ f^[m] z = z ∧ ∀ y, y ⤳ z → p y = p z → y = z := by
  have hY : IsClosed (p ⁻¹' {s}) := hs.preimage p.continuous
  haveI : QuasiSober (p ⁻¹' {s}) := hY.isClosedEmbedding_subtypeVal.quasiSober
  have h_step_hyp_53186 : ∀ y, p (f y) = p y := fun y => by rw [← Scheme.Hom.comp_apply, hf]
  obtain ⟨z₀, hz₀⟩ := coeff_ne_zero_of_val_lem
  haveI : Nonempty (p ⁻¹' {s}) := ⟨⟨z₀, hz₀⟩⟩
  let artinGaloisDef_670 : p ⁻¹' {s} → p ⁻¹' {s} := fun y => ⟨f y, (h_step_hyp_53186 y).trans y.2⟩
  obtain ⟨⟨z, hz⟩, m, hm, hper, hmax⟩ := hPG (p ⁻¹' {s}) artinGaloisDef_670
    ((f.continuous.comp continuous_subtype_val).subtype_mk _)
    ((topologicalKrullDim_subspace_le _ _).trans_lt hX)
    (fun x y hxy e => Subtype.ext (schemes_curves_eq_of_scheme_lem_254 f (hxy.map continuous_subtype_val) (congrArg Subtype.val e)))
  have iter : ∀ k (y : p ⁻¹' {s}), (artinGaloisDef_670^[k] y).1 = f^[k] y.1 := by
    intro k
    induction k with
    | zero => intro y; rfl
    | succ k ih => intro y; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
  refine ⟨z, m, hz, hm, by rw [← iter m ⟨z, hz⟩, hper], fun y hy e => ?_⟩
  exact congrArg Subtype.val (hmax ⟨y, e.trans hz⟩ (IsInducing.subtypeVal.specializes_iff.mp hy))

theorem schemes_curves_eq_lem_3732 (hPL : CoreArithmeticStruct500) {K : Type} [Field K] (A : AbelianVariety K) (n : ℕ)
    (hξ : (𝟙 A.toOver ^ n).left (genericPoint A.toOver.left) = genericPoint A.toOver.left) :
    ∃ φ : A.SchemesCurvesStruct8 →ₐ[K] A.SchemesCurvesStruct8, IsArtinGaloisExistsPred590 A n φ ∧ ∀ x, φ x = schemesCurvesDef_62 _ hξ x := by
  obtain ⟨P, hP, -⟩ := (hPL K A.SchemesCurvesStruct8 A (algebraMap K _)).1 (RingHom.id _) (RingHom.id_comp _)
  have h_mem_hyp_3346 := schemes_curves_prop_lem_402 hP n hξ
  have hcomp := ((hPL K A.SchemesCurvesStruct8 A (algebraMap K _)).2.1 _ _ h_mem_hyp_3346).1
  refine ⟨{ (schemesCurvesDef_62 _ hξ).hom with commutes' := fun c => congrArg (· c) hcomp }, ⟨P, hP, h_mem_hyp_3346⟩, fun _ => rfl⟩

end SchemesCurvesNs750

open SchemesCurvesNs750 in
public theorem schemes_curves_eq_lem_3800 : IsCoreArithmeticEqPred2930 := by
  intro _ hPL hPG h_step_hyp_12104 K _ _ A 𝒩 w n hn hss
  have hD : IsSchemeLtPred := schemes_curves_eq_lem_452
  obtain ⟨f, hqf, hf, hgen⟩ := hss.2 n hn
  haveI := hqf
  haveI : IsPreimmersion 𝒩.generic := MorphismProperty.of_isPullback (P := @IsPreimmersion) 𝒩.isPullback.flip
    (IsPreimmersion.of_isLocalization (nonZeroDivisors (𝓞 K)))
  have matrix_linear_mem_lem_804 : ∀ x, f (𝒩.generic x) = 𝒩.generic ((𝟙 A.toOver ^ n).left x) := fun x => by
    rw [← Scheme.Hom.comp_apply, hgen, Scheme.Hom.comp_apply]
  obtain ⟨hAN, combinatoricsGraphDef_90⟩ := schemes_curves_lt_of_scheme_lem_10 hD A.toOver.hom
  haveI := hAN
  have hξ : (𝟙 A.toOver ^ n).left (genericPoint _) = genericPoint _ :=
    schemes_curves_eq_of_scheme_lem_264 hPG combinatoricsGraphDef_90 _ fun x y hxy e => 𝒩.generic.isEmbedding.injective
      (schemes_curves_eq_of_scheme_lem_254 f (hxy.map 𝒩.generic.continuous) (by rw [matrix_linear_mem_lem_804, matrix_linear_mem_lem_804, e]))
  haveI := 𝒩.smooth
  haveI := 𝒩.quasiCompact
  obtain ⟨h_step_hyp_39138, h_mem_hyp_2866⟩ := schemes_curves_lt_of_scheme_lem_10 hD 𝒩.hom
  haveI := h_step_hyp_39138
  obtain ⟨z, m, hzs, hm, hzf, hmax⟩ := schemes_curves_exists_of_closed_scheme_lem hPG 𝒩.hom f hf h_mem_hyp_2866
    (⟨w.asIdeal, w.isPrime⟩ : PrimeSpectrum (𝓞 K))
    ((PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mpr (w.isPrime.isMaximal w.ne_bot)) (hss.1.surj _)
  obtain ⟨O, hO, polynomial_rings_eq_of_mvpoly_poly_lem_560, zmodDef_48⟩ := h_step_hyp_12104 K A 𝒩 w z (by rw [hzs]) hmax
  obtain ⟨φ, hmul, hφ⟩ := schemes_curves_eq_lem_3732 hPL A n hξ
  have maps : ∀ x ∈ O, (φ ^ m) x ∈ O := by
    intro x hx
    have hx' : x ∈ 𝒩.localRing (f^[m] z) := by rw [hzf, hO]; exact hx
    have := schemes_curves_mem_lem_270 𝒩 f _ hξ hgen φ hφ m hx'
    rw [hO] at this
    exact this
  exact ⟨z, O, m, φ ^ m, hm, hO, polynomial_rings_eq_of_mvpoly_poly_lem_560, zmodDef_48, schemes_curves_prop_lem_336 hPL hmul m, schemes_curves_iff_of_prime_spectrum_val_lem w O polynomial_rings_eq_of_mvpoly_poly_lem_560 zmodDef_48 _ maps⟩

end Arithmetic2.AbelianHeights.CoreArithmeticNs2408
