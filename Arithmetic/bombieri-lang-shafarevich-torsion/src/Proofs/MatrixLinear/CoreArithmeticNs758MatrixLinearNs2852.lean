module
public import Proofs.MatrixLinear.CoreArithmeticNs758MatrixLinearStruct308
public import Proofs.PolynomialRings.CoreArithmeticNs758PolynomialRings

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.CoreArithmeticNs758

open MvPolynomial Arithmetic2.MatrixLinearNs88 TensorProduct MatrixLinearNs24

variable {R K : Type} [CommRing R] [Field K] [Algebra R K] {g : ℕ} {F : MatrixLinearNs1642 R K g}
  {k : Type} [Field k] (ρ : F.MatrixLinearNs112 k)

structure MatrixLinearNs2852 (h : R) (T : Type) [CommRing T] [Algebra ρ.Red T] where
  [algebra : Algebra (matrixLinearDef_4 K h) T]
  algebraMap_eq : ∀ r, algebraMap (matrixLinearDef_4 K h) T (algebraMap R _ r) = algebraMap ρ.Red T (ρ.red r)
  patch : ConvexMeasureNs1584 F (matrixLinearDef_4 K h)
  schemesCurvesDef_320 : MatrixLinearStruct340 F (matrixLinearDef_4 K h) T
  schemesCurvesDef_750 : MatrixLinearStruct138 schemesCurvesDef_320
  good : IsMatrixLinearEqPred966 F (matrixLinearDef_4 K h) T
  standard : patch.CombinatoricsGraphNs192 schemesCurvesDef_320
  val_fld_5662 : patch.IsSumProdEqPred schemesCurvesDef_750
  matrix_linear_prop_lem_2332 : schemesCurvesDef_750.TensorLiouvilleNs20 F.rank

variable {ρ}

abbrev MatrixLinearNs2852.convexMeasureDef_26 {h : R} {T : Type} [CommRing T] [Algebra ρ.Red T] [Algebra k T]
    [IsScalarTower k ρ.Red T] (P : MatrixLinearNs2852 ρ h T) : ArtinGaloisNs80 (F.matrixLinearDef_604 ρ) T :=
  letI := P.algebra
  { val_fld_1912 := matrixLinearDef_4 K h
    Lift := convexMeasureDef_208 (matrixLinearDef_4 K h) F.coord
    Total := T ⊗[matrixLinearDef_4 K h] convexMeasureDef_208 (matrixLinearDef_4 K h) F.coord
    matrixLinearDef_716 := inferInstanceAs (Algebra R (matrixLinearDef_4 K h))
    schemesCurvesDef_320 := P.schemesCurvesDef_320
    coord := IsScalarTower.toAlgHom k ρ.Red T
    prop_fld_1670 := fun r => (congrArg (fun f : matrixLinearDef_4 K h →+* T => f (algebraMap R _ r))
      P.standard.1).trans (P.algebraMap_eq r)
    smooth := P.patch.val_fld_2734
    val_fld_5350 := P.patch.val_fld_5350
    schemesCurvesDef_726 := P.patch.schemesCurvesDef_726
    schemesCurvesDef_750 := P.schemesCurvesDef_750
    matrix_linear_prop_lem_2332 := P.matrix_linear_prop_lem_2332 }

def InjStruct22 : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (g : ℕ) (F : MatrixLinearNs1642 R K g)
    (k : Type) [Field k] (ρ : F.MatrixLinearNs112 k) (i : F.Open) (E : Fin g → F.val_fld_2828) (h : R)
    (T : Type) [CommRing T] [Algebra ρ.Red T] (j : T →ₐ[ρ.Red] FractionRing ρ.Red),
    Function.Injective j → F.den i * F.minor E ∣ h → IsUnit (algebraMap ρ.Red T (ρ.red h)) →
      Nonempty (MatrixLinearNs2852 ρ h T)

theorem matrix_linear_prop_lem_742 (h₁ : InjStruct24) (h₂ : MatrixLinearStruct308) (h₃ : MatrixLinearStruct182)
    (h₄ : IsInjNeZeroPred10) (h₅ : MatrixLinearStruct362) (h₆ : MatrixLinearStruct200) (h₇ : MatrixLinearStruct140) :
    InjStruct22 := by
  intro R K _ _ _ g F k _ ρ i E h T _ _ j hj hd hu
  have h0 : h ≠ 0 := by
    rintro rfl
    simpa using hu.map j
  have := (h₁ R K F.injective h h0).1
  let φ : matrixLinearDef_4 K h →+* T := IsLocalization.Away.lift (g := (algebraMap ρ.Red T).comp ρ.red) h hu
  have hφ : ∀ r, φ (algebraMap R _ r) = algebraMap ρ.Red T (ρ.red r) :=
    fun r => IsLocalization.Away.lift_eq h hu r
  let := φ.toAlgebra
  let := ((j : T →+* FractionRing ρ.Red).comp φ).toAlgebra
  obtain ⟨π, -⟩ := h₂ R K g F i E h h0 hd
  obtain ⟨e, he⟩ := π.exists_point (FractionRing ρ.Red) (algebraMap _ _)
  have hr := h₃ R K g F k ρ i h (FractionRing ρ.Red) h0 ((dvd_mul_right _ _).trans hd) fun r =>
    (congrArg j (hφ r)).trans (j.commutes _)
  have hg : IsMatrixLinearEqPred966 F (matrixLinearDef_4 K h) T := h₄ _ K _ T (FractionRing ρ.Red) F.coord F.witt_subspace_ne_zero_lem_272
    F.origin F.order ⟨j, fun _ => rfl⟩ e hj he π.IsMatrixLinearIffPred80
    (fun c => have := π.smooth c; inferInstance) hr (π.polynomial_rings_le_lem_78 T)
  obtain ⟨𝒟, h_step_hyp_27998⟩ := h₅ R K g F _ T π hg
  obtain ⟨μ, hμ⟩ := h₆ R K g F _ T π 𝒟 hg h_step_hyp_27998
  exact ⟨⟨hφ, π, 𝒟, μ, hg, h_step_hyp_27998, hμ, h₇ R K g F _ T π 𝒟 μ hg h_step_hyp_27998 hμ⟩⟩

theorem matrix_linear_eq_of_inj_lem_22 (h₁ : InjStruct24) (h₂ : PolynomialRingsStruct88)
    (h₃ : PolynomialRingsStruct230) (h₄ : PolynomialRingsStruct98) (hg : 0 < g) {h h' : R} {T T' : Type}
    [CommRing T] [Algebra ρ.Red T] [Algebra k T] [IsScalarTower k ρ.Red T] [CommRing T']
    [Algebra ρ.Red T'] [Algebra k T'] [IsScalarTower k ρ.Red T'] (P : MatrixLinearNs2852 ρ h T)
    (P' : MatrixLinearNs2852 ρ h' T') (j : T →ₐ[ρ.Red] T') (hj : Function.Injective j) (h0 : h' ≠ 0)
    (hd : h ∣ h') : ∃ φ : P.convexMeasureDef_26.MatrixLinearStruct12 P'.convexMeasureDef_26, ∀ w, φ.mvpolyPolySuppDef_80 w = j w := by
  let := P.algebra
  let := P'.algebra
  have := (h₁ R K F.injective h (ne_zero_of_dvd_ne_zero h0 hd)).1
  let β := Subalgebra.inclusion ((h₁ R K F.injective h' h0).2 h hd)
  have hβ : (j : T →+* T').comp (algebraMap (matrixLinearDef_4 K h) T) =
      (algebraMap (matrixLinearDef_4 K h') T').comp (β : matrixLinearDef_4 K h →+* matrixLinearDef_4 K h') :=
    IsLocalization.ringHom_ext (Submonoid.powers h) (RingHom.ext fun r => by
      simp [P.algebraMap_eq, P'.algebraMap_eq])
  obtain ⟨φ, e₁, e₂, hφ⟩ := h₂ R K g F _ T P.patch _ T' P'.patch P.schemesCurvesDef_320 P'.schemesCurvesDef_320 β j
    (fun _ => rfl) (RingHom.congr_fun hβ) P.standard P'.standard
  have e₃ : ∀ r, φ.onBase (algebraMap R _ r) = algebraMap R _ r := fun r => by
    rw [e₁]
    exact β.commutes r
  have e₄ : ∀ w, φ.mvpolyPolySuppDef_80 w = j w := RingHom.congr_fun e₂
  exact ⟨⟨φ, e₃, fun a => (e₄ _).trans (j.commutes a), fun a b hab =>
    hj ((e₄ a).symm.trans (hab.trans (e₄ b))),
    h₃ R K g F _ T P.patch _ T' P'.patch P.schemesCurvesDef_320 P'.schemesCurvesDef_320 P.schemesCurvesDef_750 P'.schemesCurvesDef_750 φ P.good
      P.standard P'.standard P.val_fld_5662 P'.val_fld_5662 e₃ hφ,
    h₄ R K g F _ T P.patch _ T' P'.patch P.schemesCurvesDef_320 P'.schemesCurvesDef_320 φ hg e₃ hφ⟩, e₄⟩

theorem matrix_linear_prop_lem_140 [CharZero K] (h₁ : InjStruct24) (h₂ : IsSubmoduleExistsPred74)
    (h₃ : PolynomialRingsStruct238) (h₄ : PolynomialRingsStruct106) (hg : 0 < g) {h : R}
    (P : MatrixLinearNs2852 ρ h (FractionRing ρ.Red)) (h0 : h ≠ 0) (Γ : P.convexMeasureDef_26.schemesCurvesDef_320.DegDegStruct)
    (hΓ : letI := P.algebra; IsDegIffPred4 (𝒟 := P.schemesCurvesDef_320) Γ) (t : kˣ) :
    Nonempty (P.convexMeasureDef_26.MatrixLinearNs2736 Γ t) := by
  let := P.algebra
  have := (h₁ R K F.injective h h0).1
  obtain ⟨s, σ, hs, hσ⟩ := h₂ k ρ.Red (FractionRing ρ.Red) ρ.grade t
  let u := Units.map (algebraMap k (FractionRing ρ.Red)).toMonoidHom t
  have hu : ∀ d : ℤ, ((u ^ d : (FractionRing ρ.Red)ˣ) : FractionRing ρ.Red) =
      algebraMap k _ ((t : k) ^ d) := fun d => by simp [u]
  have hr : ∀ (d : ℕ) (r : R), F.scale (algebraMap R K r) = 2 ^ d * algebraMap R K r →
      σ (algebraMap (matrixLinearDef_4 K h) _ (algebraMap R _ r)) =
        (u : FractionRing ρ.Red) ^ d * algebraMap (matrixLinearDef_4 K h) _ (algebraMap R _ r) := by
    intro d r hd
    rw [P.algebraMap_eq, hσ, hs d _ (ρ.prop_fld_2044 d r hd), Algebra.smul_def, map_mul,
      ← IsScalarTower.algebraMap_apply, map_pow]
    rfl
  obtain ⟨φ, e, hφ⟩ := h₃ R K g F _ _ P.patch P.schemesCurvesDef_320 h Γ u σ P.standard hΓ hr
  obtain ⟨c₁, c₂⟩ := h₄ R K g F _ _ P.patch P.schemesCurvesDef_320 P.schemesCurvesDef_750 u φ hg P.good P.standard
    P.val_fld_5662 (e ▸ hr) hφ
  rw [hu] at c₁ c₂
  refine ⟨⟨φ, s, hs, fun a => (RingHom.congr_fun e _).trans (hσ a), fun d v core_arithmetic_eq_lem_15176 => ?_, ?_, c₂⟩⟩
  · change φ.onFun (P.schemesCurvesDef_320.red v) = algebraMap k (FractionRing ρ.Red) _ • P.schemesCurvesDef_320.red v
    rw [P.standard.2.1, hφ.1 d 1 v ((hΓ.2 d v).1 core_arithmetic_eq_lem_15176), map_one, hu, smul_tmul', smul_eq_mul]
  · have : algebraMap k (FractionRing ρ.Red) ((t : k) ^ (F.matrixLinearDef_604 ρ).val_fld_294) = 1 := by
      simp [MatrixLinearNs1642.matrixLinearDef_604]
    rw [this]
    exact c₁

variable (ρ) in
abbrev MatrixLinearNs738 : Type := {p : F.Open × (Fin g → F.val_fld_2828) // ρ.red (F.minor p.2) ≠ 0}

def MatrixLinearNs738.matrixLinearDef_1130 (a : MatrixLinearNs738 ρ) : R := F.den a.1.1 * F.minor a.1.2

theorem MatrixLinearNs738.matrix_linear_exists_lem_250 (a : MatrixLinearNs738 ρ) : ρ.red a.matrixLinearDef_1130 ≠ 0 := by
  rw [MatrixLinearNs738.matrixLinearDef_1130, map_mul]
  exact mul_ne_zero (ρ.prop_fld_1772 _) a.2

theorem matrix_det_ne_zero_of_lin_indep_lem_8 (h : IdealStruct22) {A : Type} [CommRing A] [IsDomain A] (x : R →+* A)
    (i : F.Open) (hx : x (F.den i) ≠ 0) : ∃ E, x (F.minor E) ≠ 0 := by
  obtain ⟨m, hm⟩ := h R K g F i
  by_contra! hE
  have : Ideal.span (Set.range F.minor) ≤ RingHom.ker x :=
    Ideal.span_le.2 (by rintro _ ⟨E, rfl⟩; exact hE E)
  exact pow_ne_zero m hx (by simpa using this hm)

theorem matrix_linear_eq_lem_12788 {S A : Type} (T : Type) [CommRing S] [CommRing A] [CommRing T]
    [Algebra S T] (x : S →+* A) (s : S) [IsLocalization.Away s T] (hs : IsUnit (x s)) :
    ∃ y : T →+* A, ∀ w, y (algebraMap S T w) = x w :=
  ⟨IsLocalization.Away.lift s hs, IsLocalization.Away.lift_eq s hs⟩

theorem MatrixLinearNs2852.split (h₁ : MatrixLinearStruct134) {h : R} {T : Type} [CommRing T] [Algebra ρ.Red T]
    [Algebra k T] [IsScalarTower k ρ.Red T] (P : MatrixLinearNs2852 ρ h T) : P.convexMeasureDef_26.schemesCurvesDef_750.MatrixLinearNs30 :=
  letI := P.algebra
  h₁ R K g F _ _ P.patch P.schemesCurvesDef_320 P.schemesCurvesDef_750 P.good P.standard P.val_fld_5662

theorem MatrixLinearNs2852.lin_indep_eq_lem (h₁ : MatrixLinearStruct272) {h : R} {T : Type} [CommRing T]
    [Algebra ρ.Red T] [Algebra k T] [IsScalarTower k ρ.Red T] (P : MatrixLinearNs2852 ρ h T) {A : Type}
    [Field A] (y : T →+* A) :
    (∃ e : P.convexMeasureDef_26.schemesCurvesDef_320.artin_galois_eq_lem_7100 P.convexMeasureDef_26.schemesCurvesDef_320.origin →+* A, ∀ w, e (algebraMap _ _ w) = y w) ∧
      ∃ β : Fin (F.matrixLinearDef_604 ρ).rank → (F.matrixLinearDef_604 ρ).Func, LinearIndependent A fun b =>
        P.convexMeasureDef_26.schemesCurvesDef_750.mvpolyPolyCoeffDef y (P.convexMeasureDef_26.schemesCurvesDef_320.schemesCurvesDef_20 (P.convexMeasureDef_26.schemesCurvesDef_750.func (β b))) :=
  letI := P.algebra
  h₁ R K g F _ _ P.patch P.schemesCurvesDef_320 P.schemesCurvesDef_750 P.good P.standard P.val_fld_5662 A y
    (by simpa using (map_ne_zero (y.comp (algebraMap k T))).2 ρ.val_fld_2800)

theorem MatrixLinearNs2852.core_arithmetic_eq_lem_19906 [CharZero K] [Fintype (MatrixLinearNs738 ρ)] (h₁ : InjStruct24)
    (h₂ : IsSubmoduleExistsPred74) (h₃ : PolynomialRingsStruct238) (h₄ : PolynomialRingsStruct106) (h₅ : PolynomialRingsStruct52)
    (h₆ : PolynomialRingsStruct76) (hg : 0 < g)
    (G : MatrixLinearNs2852 ρ (∏ a : MatrixLinearNs738 ρ, a.matrixLinearDef_1130) (FractionRing ρ.Red))
    (h0 : ∏ a : MatrixLinearNs738 ρ, a.matrixLinearDef_1130 ≠ 0) : ∃ Γ : G.convexMeasureDef_26.schemesCurvesDef_320.DegDegStruct,
      (∀ f i, algebraMap R (matrixLinearDef_4 K _) (F.frame f i) ∈ Γ.val_fld_1308 1) ∧
        ∀ t, Nonempty (G.convexMeasureDef_26.MatrixLinearNs2736 Γ t) := by
  obtain ⟨e, he⟩ : ∃ e : ℕ, F.scale (algebraMap R K (∏ a : MatrixLinearNs738 ρ, a.matrixLinearDef_1130)) =
      2 ^ e * algebraMap R K (∏ a : MatrixLinearNs738 ρ, a.matrixLinearDef_1130) := by
    refine Finset.prod_induction _ (fun r => ∃ e : ℕ,
      F.scale (algebraMap R K r) = 2 ^ e * algebraMap R K r) ?_ ⟨0, by simp⟩ fun a _ => ?_
    · rintro a b ⟨d, hd⟩ ⟨e, he⟩
      exact ⟨d + e, by rw [map_mul, map_mul, hd, he]; ring⟩
    · obtain ⟨d, hd⟩ := F.prop_fld_80 a.1.1
      refine ⟨d + (F.val_fld_3212 + g * F.val_fld_4926), ?_⟩
      rw [MatrixLinearNs738.matrixLinearDef_1130, map_mul, map_mul, hd, (h₆ R K g F _ G.patch).1]
      ring
  let := G.algebra
  have := (h₁ R K F.injective _ h0).1
  obtain ⟨Γ, hΓ⟩ := h₅ R K g F _ _ G.patch G.schemesCurvesDef_320 _ e he G.standard
  exact ⟨Γ, fun f i => (hΓ.1 1 _).2 (by rw [zpow_one]; exact F.prop_fld_1590 f i),
    matrix_linear_prop_lem_140 h₁ h₂ h₃ h₄ hg G h0 Γ hΓ⟩

set_option maxHeartbeats 800000 in
theorem matrix_linear_prop_lem_1994 (h₁ : InjStruct24) (h₂ : InjStruct22) (h₃ : PolynomialRingsStruct88)
    (h₄ : PolynomialRingsStruct230) (h₅ : PolynomialRingsStruct98) (h₆ : IsSubmoduleExistsPred74)
    (h₇ : PolynomialRingsStruct238) (h₈ : PolynomialRingsStruct106) (h₉ : IdealStruct22) (h₁₀ : MatrixLinearStruct248)
    (h₁₁ : MatrixLinearStruct134) (h₁₂ : MatrixLinearStruct272) (h₁₃ : PolynomialRingsStruct52) (h_step_hyp_2970 : PolynomialRingsStruct76) :
    MatrixLinearStruct20 := by
  intro R K _ _ _ _ _ g hg F k _ ρ ⟨i₀⟩
  classical
  obtain ⟨E₀, h_step_hyp_40588⟩ := matrix_det_ne_zero_of_lin_indep_lem_8 h₉ ρ.red i₀ (ρ.prop_fld_1772 i₀)
  let H : R := ∏ a : MatrixLinearNs738 ρ, a.matrixLinearDef_1130
  have hH : ρ.red H ≠ 0 := by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun a _ => a.matrix_linear_exists_lem_250
  have h_ne_zero_hyp_280 : H ≠ 0 := fun h => hH (by rw [h, map_zero])
  have hunit : ∀ w : ρ.Red, w ≠ 0 → IsUnit (algebraMap ρ.Red (FractionRing ρ.Red) w) :=
    fun w hw => IsUnit.mk0 _ (by simpa using hw)
  have hdvd : ∀ a : MatrixLinearNs738 ρ, a.matrixLinearDef_1130 ∣ H :=
    fun a => Finset.dvd_prod_of_mem _ (Finset.mem_univ a)
  obtain ⟨G⟩ := h₂ R K g F k ρ i₀ E₀ H (FractionRing ρ.Red) (AlgHom.id _ _) Function.injective_id
    (hdvd ⟨(i₀, E₀), h_step_hyp_40588⟩) (hunit _ hH)
  obtain ⟨Loc, _, _, _, _, _⟩ : ∃ (Loc : MatrixLinearNs738 ρ → Type) (_ : ∀ a, CommRing (Loc a))
      (_ : ∀ a, Algebra ρ.Red (Loc a)) (_ : ∀ a, Algebra k (Loc a))
      (_ : ∀ a, IsScalarTower k ρ.Red (Loc a)),
      ∀ a, IsLocalization.Away (ρ.red a.matrixLinearDef_1130) (Loc a) :=
    ⟨fun a => Localization.Away (ρ.red a.matrixLinearDef_1130), inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance⟩
  let j : ∀ a : MatrixLinearNs738 ρ, Loc a →ₐ[ρ.Red] FractionRing ρ.Red :=
    fun a => ⟨IsLocalization.Away.lift (ρ.red a.matrixLinearDef_1130) (hunit _ a.matrix_linear_exists_lem_250),
      IsLocalization.Away.lift_eq _ _⟩
  have hj : ∀ a, Function.Injective (j a) := fun a =>
    (IsLocalization.lift_injective_iff _).2 fun x y => by
      rw [(IsFractionRing.injective ρ.Red (FractionRing ρ.Red)).eq_iff,
        (IsLocalization.injective (Loc a)
          (powers_le_nonZeroDivisors_of_noZeroDivisors a.matrix_linear_exists_lem_250)).eq_iff]
  have hP := fun a : MatrixLinearNs738 ρ => h₂ R K g F k ρ a.1.1 a.1.2 a.matrixLinearDef_1130 _ (j a) (hj a) dvd_rfl
    (IsLocalization.Away.algebraMap_isUnit (ρ.red a.matrixLinearDef_1130))
  have P := fun a => (hP a).some
  choose res hres using fun a => matrix_linear_eq_of_inj_lem_22 h₁ h₃ h₄ h₅ hg (P a) G (j a) (hj a) h_ne_zero_hyp_280
    (hdvd a)
  obtain ⟨Γ, hΓ, hs⟩ := G.core_arithmetic_eq_lem_19906 h₁ h₆ h₇ h₈ h₁₃ h_step_hyp_2970 hg h_ne_zero_hyp_280
  refine ⟨{
    Gen := FractionRing ρ.Red
    Index := MatrixLinearNs738 ρ
    Loc := Loc
    gen := G.convexMeasureDef_26
    loc := fun a => (P a).convexMeasureDef_26
    res := res
    inj_prop_lem_228 := IsFractionRing.injective ρ.Red _
    convex_measure_eq_lem_4896 := fun z hz => h₁₀ R K g F k ρ _ z fun i E hE => ?_
    prop_fld_2212 := fun f => hunit _ (ρ.prop_fld_944 f)
    split := fun a => (P a).split h₁₁
    schemesCurvesDef_280 := Γ
    prop_fld_64 := hΓ
    matrixLinearDef_136 := fun t => (hs t).some }, ?_, ?_⟩
  · obtain ⟨w, rfl⟩ := hz ⟨(i, E), hE⟩
    obtain ⟨n, v, core_arithmetic_eq_lem_15176⟩ := IsLocalization.Away.surj (ρ.red (MatrixLinearNs738.matrixLinearDef_1130 ⟨(i, E), hE⟩)) w
    refine ⟨n, v, ?_⟩
    have := congrArg (j ⟨(i, E), hE⟩) core_arithmetic_eq_lem_15176
    rw [map_mul, map_pow, AlgHom.commutes, AlgHom.commutes, mul_comm] at this
    rw [hres]
    exact this
  · intro A _ x i E hx hE
    refine ⟨Set.univ, Ideal.span_univ, fun c _ => ?_⟩
    let a : MatrixLinearNs738 ρ := ⟨(i, E), hE⟩
    have ha : IsUnit (x (ρ.red a.matrixLinearDef_1130)) := hx
    obtain ⟨y, hy⟩ := matrix_linear_eq_lem_12788 (Loc a) ((algebraMap A (Localization.Away c)).comp x)
      (ρ.red a.matrixLinearDef_1130) (by rw [RingHom.comp_apply]; exact ha.map _)
    exact ⟨a, y, hy⟩
  · intro A _ x i hx
    obtain ⟨E, hE⟩ := matrix_det_ne_zero_of_lin_indep_lem_8 h₉ (x.comp ρ.red) i hx
    let a : MatrixLinearNs738 ρ := ⟨(i, E), fun h => hE (by rw [RingHom.comp_apply, h, map_zero])⟩
    have ha : IsUnit (x (ρ.red a.matrixLinearDef_1130)) := IsUnit.mk0 _ (by
      rw [MatrixLinearNs738.matrixLinearDef_1130, map_mul, map_mul]
      exact mul_ne_zero hx hE)
    obtain ⟨y, hy⟩ := matrix_linear_eq_lem_12788 (Loc a) x _ ha
    exact ⟨a, y, hy, (P a).lin_indep_eq_lem h₁₂ y⟩

end Arithmetic2.AbelianHeights.CoreArithmeticNs758
