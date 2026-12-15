import Statements.BogomolovMiyaokaYau
import Proofs.PolynomialRings.SchemeSettingComputableBounds
import Proofs.SchemesCurves.SchemeSettingGlobalModel

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 1000000

noncomputable section

namespace SchemesCurvesNs224

open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain

theorem schemes_curves_eq_lem_1092 : @BogomolovMiyaokaYau.Arithmetic.SmoothCurve.formsOn = @Arithmetic2.SmoothCurve.formsOn := rfl
theorem schemes_curves_eq_lem_730 : @BogomolovMiyaokaYau.Arithmetic.SmoothCurve.constants = @Arithmetic2.SmoothCurve.constants_2 := rfl
theorem schemes_curves_eq_lem_3822 : @BogomolovMiyaokaYau.Arithmetic.SmoothCurve.localRing = @Arithmetic2.SmoothCurve.localRing := rfl
theorem schemes_curves_eq_lem_548 : @BogomolovMiyaokaYau.Arithmetic.SmoothCurve.power = @Arithmetic2.SmoothCurve.power_2 := rfl
theorem schemes_curves_eq_lem_1464 : @BogomolovMiyaokaYau.Arithmetic.SmoothCurve.pluriformsOn = @Arithmetic2.SmoothCurve.pluriformsOn := rfl
theorem schemes_curves_eq_lem_3098 : @BogomolovMiyaokaYau.Arithmetic.SmoothCurve.HasValue = @Arithmetic2.SmoothCurve.HasValue := rfl
theorem schemes_curves_eq_lem_2104 : @BogomolovMiyaokaYau.Arithmetic.SmoothCurve.jacobianWith = @Arithmetic2.SmoothCurve.jacobianWith := rfl
theorem schemes_curves_eq_lem_552 : @BogomolovMiyaokaYau.Arithmetic.SmoothCurve.IsDualising = @Arithmetic2.SmoothCurve.IsDualising := rfl
theorem schemes_curves_eq_lem_506 : @BogomolovMiyaokaYau.Arithmetic.SmoothCurve.IsNodal = @Arithmetic2.SmoothCurve.IsNodal := rfl
theorem scheme_eq_lem_120 : @BogomolovMiyaokaYau.Arithmetic.SmoothCurve.PlaneRing = @Arithmetic2.SmoothCurve.PlaneRing := rfl
theorem scheme_eq_lem_244 : @BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.IsChart = @Arithmetic2.Parshin.SchemeSetting.IsChart := rfl
theorem scheme_eq_lem_42 : @BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.wedgeIndex = @Arithmetic2.Parshin.SchemeSetting.wedgeIndex := rfl
theorem scheme_eq_lem_194 : @BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.NodeRing = @Arithmetic2.Parshin.SchemeSetting.NodeRing := rfl
theorem scheme_eq_lem_278 : @BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.IsNode = @Arithmetic2.Parshin.SchemeSetting.IsNode := rfl
theorem scheme_eq_lem_122 : @BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.IsThick = @Arithmetic2.Parshin.SchemeSetting.IsThick := rfl
theorem scheme_eq_lem_204 : @BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.Node = @Arithmetic2.Parshin.SchemeSetting.Node2 := rfl
theorem scheme_eq_lem_306 : @BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.Local = @Arithmetic2.Parshin.SchemeSetting.Local2 := rfl
theorem scheme_eq_lem_174 : @BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.rho = @Arithmetic2.Parshin.SchemeSetting.rho := rfl
theorem scheme_eq_lem_234 : @BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.nodeSum = @Arithmetic2.Parshin.SchemeSetting.nodeSum := rfl

variable {F : Type} [Field F]

def up (C : BogomolovMiyaokaYau.Arithmetic.SmoothCurve F) : Arithmetic2.SmoothCurve F :=
  @Arithmetic2.SmoothCurve.mk F _ C.X C.hom C.smooth C.proper C.integral

def down (C : Arithmetic2.SmoothCurve F) : BogomolovMiyaokaYau.Arithmetic.SmoothCurve F :=
  @BogomolovMiyaokaYau.Arithmetic.SmoothCurve.mk F _ C.X C.hom C.smooth C.proper C.integral

theorem up_down (C : Arithmetic2.SmoothCurve F) : up (down C) = C := rfl
theorem down_up (C : BogomolovMiyaokaYau.Arithmetic.SmoothCurve F) : down (up C) = C := rfl

theorem core_arithmetic_eq_lem_7248 {p : BogomolovMiyaokaYau.Arithmetic.SmoothCurve F → Prop} {q : Arithmetic2.SmoothCurve F → Prop} (h : ∀ C, p C ↔ q (up C)) :
    (∀ C, p C) ↔ ∀ C, q C :=
  ⟨fun H C => (h (down C)).mp (H (down C)), fun H C => (h C).mpr (H (up C))⟩

theorem schemes_curves_iff_lem_146 {p : BogomolovMiyaokaYau.Arithmetic.SmoothCurve F → Prop} {q : Arithmetic2.SmoothCurve F → Prop} (h : ∀ C, p C ↔ q (up C)) :
    (∃ C, p C) ↔ ∃ C, q C :=
  ⟨fun ⟨C, H⟩ => ⟨_, (h C).mp H⟩, fun ⟨C, H⟩ => ⟨down C, (h _).mpr H⟩⟩

section
variable (C : BogomolovMiyaokaYau.Arithmetic.SmoothCurve F)

theorem schemes_curves_eq_lem_3678 : C.forms = (up C).forms := rfl
theorem schemes_curves_eq_lem_3616 : C.genus = (up C).genus := rfl
theorem schemes_curves_eq_lem_1902 : C.pluriforms = (up C).pluriforms := rfl
theorem scheme_eq_lem_196 : C.mass = (up C).mass_2 := rfl
theorem eq_restrict : @BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.restrict F _ C = @Arithmetic2.Parshin.SchemeSetting.core_arithmetic_prop_of_inj_lem F _ (up C) := rfl
theorem scheme_eq_lem_8 : @BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.IsGenerator F _ C = @Arithmetic2.Parshin.SchemeSetting.IsDerivMvpolyPolyNeZeroPred F _ (up C) := rfl
theorem integrable_exp_integral_eq_lem_6 : @BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.integral F _ C = @Arithmetic2.Parshin.SchemeSetting.witt_subspace_eq_lem_48 F _ (up C) := rfl
theorem scheme_eq_lem_304 : @BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.wedgeNorm F _ C = @Arithmetic2.Parshin.SchemeSetting.submoduleMatrixDetDef_2 F _ (up C) := rfl
theorem scheme_eq_lem_164 : @BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.GlobalSections F _ C = @Arithmetic2.Parshin.SchemeSetting.CardStruct F _ (up C) := rfl
theorem schemes_curves_eq_lem_692 {E : Type} [Field E] [Algebra F E] (C' : BogomolovMiyaokaYau.Arithmetic.SmoothCurve E) :
    @BogomolovMiyaokaYau.Arithmetic.SmoothCurve.IsBaseChange F _ C E _ _ C' = @Arithmetic2.SmoothCurve.IsSchemesCurvesEqPred F _ (up C) E _ _ (up C') := rfl

theorem scheme_eq_lem_110 : @BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.IsModel F _ C = @Arithmetic2.Parshin.SchemeSetting.IsModel F _ (up C) := by
  funext
  exact propext ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5⟩, fun h => ⟨h.1, h.2, h.3, h.4, h.5⟩⟩

theorem scheme_eq_lem_18 : @BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.IsFrame F _ C = @Arithmetic2.Parshin.SchemeSetting.IsFrame F _ (up C) := by
  funext
  exact propext ⟨fun h => ⟨h.1, h.2, h.3, h.4⟩, fun h => ⟨h.1, h.2, h.3, h.4⟩⟩

theorem det_scheme_eq_lem_2 : @BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.IsStable F _ C = @Arithmetic2.Parshin.SchemeSetting.IsStable F _ (up C) := by
  funext
  unfold BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.IsStable Arithmetic2.Parshin.SchemeSetting.IsStable
  rewrite [scheme_eq_lem_110 C]
  rfl

variable [NumberField F]

theorem det_scheme_eq_lem : @BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.detDegree F _ _ C = @Arithmetic2.Parshin.SchemeSetting.schemeDef_254 F _ _ (up C) := rfl

theorem scheme_eq_lem_56 : BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.nu C = Arithmetic2.Parshin.SchemeSetting.nu_2 (up C) := by
  funext l
  unfold BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.nu Arithmetic2.Parshin.SchemeSetting.nu_2
  rewrite [scheme_eq_lem_110 C]
  rfl

theorem scheme_iff_lem_2 : BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.tau C = Arithmetic2.Parshin.SchemeSetting.tau_2 (up C) := by
  funext l
  unfold BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.tau Arithmetic2.Parshin.SchemeSetting.tau_2
  rewrite [scheme_eq_lem_110 C]
  rfl

end

theorem scheme_iff_lem_14 (g d : ℕ) (ε A : ℝ) : BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.BoundsWith g d ε A ↔ Arithmetic2.Parshin.SchemeSetting.BoundsWith g d ε A := by
  unfold BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.BoundsWith Arithmetic2.Parshin.SchemeSetting.BoundsWith BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.ForCurves Arithmetic2.Parshin.SchemeSetting.IsSchemePropPred24
  refine forall₂_congr fun F E => forall₅_congr fun _ _ _ _ _ => core_arithmetic_eq_lem_7248 fun C => core_arithmetic_eq_lem_7248 fun C' => ?_
  try beta_reduce
  rewrite [det_scheme_eq_lem_2 C', scheme_eq_lem_18 C', det_scheme_eq_lem C', scheme_eq_lem_56 C, scheme_iff_lem_2 C, schemes_curves_eq_lem_3616 C, scheme_eq_lem_234]
  exact Iff.rfl

theorem computable_scheme_iff_lem : BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.ComputableBounds ↔ Arithmetic2.Parshin.SchemeSetting.ComputableBounds := by
  unfold BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.ComputableBounds Arithmetic2.Parshin.SchemeSetting.ComputableBounds
  refine exists_congr fun A => and_congr Iff.rfl ?_
  exact forall₄_congr fun g d n ε => imp_congr Iff.rfl (imp_congr Iff.rfl (scheme_iff_lem_14 g d ε _))

theorem scheme_iff_lem_10 : BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.SectionIdentities ↔ Arithmetic2.Parshin.SchemeSetting.SectionIdentities := by
  unfold BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.SectionIdentities Arithmetic2.Parshin.SchemeSetting.SectionIdentities BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.ForModels Arithmetic2.Parshin.SchemeSetting.IsPolynomialRingsPropPred62
  refine forall₃_congr fun E _ _ => core_arithmetic_eq_lem_7248 fun C => ?_
  try beta_reduce
  rewrite [scheme_eq_lem_110 C]
  exact Iff.rfl

theorem scheme_iff_lem_34 : BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.DegreeIdentities ↔ Arithmetic2.Parshin.SchemeSetting.DegreeIdentities := by
  unfold BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.DegreeIdentities Arithmetic2.Parshin.SchemeSetting.DegreeIdentities BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.ForModels Arithmetic2.Parshin.SchemeSetting.IsPolynomialRingsPropPred62
  refine forall₃_congr fun E _ _ => core_arithmetic_eq_lem_7248 fun C => ?_
  try beta_reduce
  rewrite [scheme_eq_lem_110 C, scheme_eq_lem_18 C, det_scheme_eq_lem C, scheme_eq_lem_304 C, integrable_exp_integral_eq_lem_6 C, scheme_eq_lem_196 C]
  exact Iff.rfl

theorem scheme_iff_lem_32 : BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.NodeIdentities ↔ Arithmetic2.Parshin.SchemeSetting.NodeIdentities := by
  unfold BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.NodeIdentities Arithmetic2.Parshin.SchemeSetting.NodeIdentities
  refine forall₂_congr fun E A => forall₃_congr fun _ _ _ => forall₃_congr fun _ _ _ => core_arithmetic_eq_lem_7248 fun C => ?_
  try beta_reduce
  rewrite [scheme_eq_lem_110 C]
  exact Iff.rfl

theorem scheme_iff_lem_4 : BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.RankEq ↔ Arithmetic2.Parshin.SchemeSetting.RankEq := by
  unfold BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.RankEq Arithmetic2.Parshin.SchemeSetting.RankEq BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.ForCurves Arithmetic2.Parshin.SchemeSetting.IsSchemePropPred24
  refine forall₂_congr fun F E => forall₅_congr fun _ _ _ _ _ => core_arithmetic_eq_lem_7248 fun C => core_arithmetic_eq_lem_7248 fun C' => ?_
  try beta_reduce
  rewrite [scheme_eq_lem_110 C', schemes_curves_eq_lem_3616 C]
  exact Iff.rfl

theorem scheme_iff_lem_16 : BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.FibreIdentities ↔ Arithmetic2.Parshin.SchemeSetting.FibreIdentities := by
  unfold BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.FibreIdentities Arithmetic2.Parshin.SchemeSetting.FibreIdentities
  refine forall₂_congr fun E A => forall₃_congr fun _ _ _ => forall₃_congr fun _ _ _ => core_arithmetic_eq_lem_7248 fun C => ?_
  try beta_reduce
  rewrite [scheme_eq_lem_110 C]
  exact Iff.rfl

theorem scheme_iff_lem_20 : BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.GlobalModel ↔ Arithmetic2.Parshin.SchemeSetting.GlobalModel := by
  unfold BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.GlobalModel Arithmetic2.Parshin.SchemeSetting.GlobalModel
  refine schemes_curves_iff_lem_146 fun C => ?_
  try beta_reduce
  rewrite [det_scheme_eq_lem_2 C, schemes_curves_eq_lem_3616 C]
  exact Iff.rfl

theorem iff : BogomolovMiyaokaYau.Statement ↔
    Arithmetic2.Parshin.SchemeSetting.ComputableBounds ∧
    Arithmetic2.Parshin.SchemeSetting.SectionIdentities ∧
    Arithmetic2.Parshin.SchemeSetting.DegreeIdentities ∧
    Arithmetic2.Parshin.SchemeSetting.NodeIdentities ∧
    Arithmetic2.Parshin.SchemeSetting.RankEq ∧
    Arithmetic2.Parshin.SchemeSetting.FibreIdentities ∧
    Arithmetic2.Parshin.SchemeSetting.GlobalModel :=
  and_congr computable_scheme_iff_lem <|
  and_congr scheme_iff_lem_10 <|
  and_congr scheme_iff_lem_34 <|
  and_congr scheme_iff_lem_32 <|
  and_congr scheme_iff_lem_4 <|
  and_congr scheme_iff_lem_16 <|
  scheme_iff_lem_20

end SchemesCurvesNs224

end
