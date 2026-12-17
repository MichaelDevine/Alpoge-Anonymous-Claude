import Statements.BogomolovMiyaokaYau
import Proofs.NumberField.NumberFieldMvpolyFinrank85
import Proofs.Scheme.SchemeNumberField2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 1000000

noncomputable section

namespace NumberFieldNs

open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain

theorem aux_eq_lem_4566 : @BogomolovMiyaokaYau.Arithmetic.SmoothCurve.formsOn = @aux_sym_5167.AuxNs2369.submoduleDef_49 := rfl
theorem aux_eq_lem_3200 : @BogomolovMiyaokaYau.Arithmetic.SmoothCurve.constants = @aux_sym_5167.AuxNs2369.aux_sym_391 := rfl
theorem aux_eq_lem_15535 : @BogomolovMiyaokaYau.Arithmetic.SmoothCurve.localRing = @aux_sym_5167.AuxNs2369.aux_sym_5398 := rfl
theorem aux_eq_lem_2469 : @BogomolovMiyaokaYau.Arithmetic.SmoothCurve.power = @aux_sym_5167.AuxNs2369.aux_decl_196 := rfl
theorem aux_eq_lem_5942 : @BogomolovMiyaokaYau.Arithmetic.SmoothCurve.pluriformsOn = @aux_sym_5167.AuxNs2369.pluriformsOn_2 := rfl
theorem aux_eq_lem_12624 : @BogomolovMiyaokaYau.Arithmetic.SmoothCurve.HasValue = @aux_sym_5167.AuxNs2369.AuxNs2277 := rfl
theorem aux_eq_lem_8493 : @BogomolovMiyaokaYau.Arithmetic.SmoothCurve.jacobianWith = @aux_sym_5167.AuxNs2369.jacobianWith_2 := rfl
theorem aux_eq_lem_2480 : @BogomolovMiyaokaYau.Arithmetic.SmoothCurve.IsDualising = @aux_sym_5167.AuxNs2369.IsDualising2 := rfl
theorem aux_eq_lem_2281 : @BogomolovMiyaokaYau.Arithmetic.SmoothCurve.IsNodal = @aux_sym_5167.AuxNs2369.auxDef_4549 := rfl
theorem aux_eq_lem_5769 : @BogomolovMiyaokaYau.Arithmetic.SmoothCurve.PlaneRing = @aux_sym_5167.AuxNs2369.mvpolyIdealDef_22 := rfl
theorem aux_eq_lem_11094 : @BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.IsChart = @aux_sym_5167.AuxNs6225.aux_sym_956.AuxStruct170 := rfl
theorem aux_eq_lem_1924 : @BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.wedgeIndex = @aux_sym_5167.AuxNs6225.aux_sym_956.submoduleCardDef_3 := rfl
theorem aux_eq_lem_9259 : @BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.NodeRing = @aux_sym_5167.AuxNs6225.aux_sym_956.auxDef_13011 := rfl
theorem aux_eq_lem_12664 : @BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.IsNode = @aux_sym_5167.AuxNs6225.aux_sym_956.schemeMvpolyIdealDef := rfl
theorem aux_eq_lem_5793 : @BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.IsThick = @aux_sym_5167.AuxNs6225.aux_sym_956.auxDef_6610 := rfl
theorem aux_eq_lem_9870 : @BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.Node = @aux_sym_5167.AuxNs6225.aux_sym_956.AuxNs269 := rfl
theorem aux_eq_lem_13863 : @BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.Local = @aux_sym_5167.AuxNs6225.aux_sym_956.aux_sym_141 := rfl
theorem aux_eq_lem_8180 : @BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.rho = @aux_sym_5167.AuxNs6225.aux_sym_956.aux_sym_7793 := rfl
theorem aux_eq_lem_10772 : @BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.nodeSum = @aux_sym_5167.AuxNs6225.aux_sym_956.schemeIdealLogDef := rfl

variable {F : Type} [Field F]

def up (C : BogomolovMiyaokaYau.Arithmetic.SmoothCurve F) : aux_sym_5167.AuxNs2369 F :=
  @aux_sym_5167.AuxNs2369.mk F _ C.X C.hom C.smooth C.proper C.integral

def down (C : aux_sym_5167.AuxNs2369 F) : BogomolovMiyaokaYau.Arithmetic.SmoothCurve F :=
  @BogomolovMiyaokaYau.Arithmetic.SmoothCurve.mk F _ C.X C.hom C.smooth C.proper C.integral

theorem up_down (C : aux_sym_5167.AuxNs2369 F) : up (down C) = C := rfl
theorem down_up (C : BogomolovMiyaokaYau.Arithmetic.SmoothCurve F) : down (up C) = C := rfl

theorem aux_sym_3265 {p : BogomolovMiyaokaYau.Arithmetic.SmoothCurve F → Prop} {q : aux_sym_5167.AuxNs2369 F → Prop} (h : ∀ C, p C ↔ q (up C)) :
    (∀ C, p C) ↔ ∀ C, q C :=
  ⟨fun H C => (h (down C)).mp (H (down C)), fun H C => (h C).mpr (H (up C))⟩

theorem aux_iff_lem_1280 {p : BogomolovMiyaokaYau.Arithmetic.SmoothCurve F → Prop} {q : aux_sym_5167.AuxNs2369 F → Prop} (h : ∀ C, p C ↔ q (up C)) :
    (∃ C, p C) ↔ ∃ C, q C :=
  ⟨fun ⟨C, H⟩ => ⟨_, (h C).mp H⟩, fun ⟨C, H⟩ => ⟨down C, (h _).mpr H⟩⟩

section
variable (C : BogomolovMiyaokaYau.Arithmetic.SmoothCurve F)

theorem aux_eq_lem_14936 : C.forms = (up C).aux_sym_4531 := rfl
theorem aux_eq_lem_14742 : C.genus = (up C).aux_sym_2928 := rfl
theorem aux_eq_lem_7635 : C.pluriforms = (up C).submoduleIInfDef_2 := rfl
theorem aux_eq_lem_9389 : C.mass = (up C).aux_sym_127 := rfl
theorem eq_restrict : @BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.restrict F _ C = @aux_sym_5167.AuxNs6225.aux_sym_956.aux_decl_105 F _ (up C) := rfl
theorem aux_eq_lem_529 : @BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.IsGenerator F _ C = @aux_sym_5167.AuxNs6225.aux_sym_956.auxDef_2470 F _ (up C) := rfl
theorem aux_eq_lem_14209 : @BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.integral F _ C = @aux_sym_5167.AuxNs6225.aux_sym_956.aux_decl_440 F _ (up C) := rfl
theorem aux_eq_lem_13856 : @BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.wedgeNorm F _ C = @aux_sym_5167.AuxNs6225.aux_sym_956.matrixDetRingHomDef_11 F _ (up C) := rfl
theorem aux_eq_lem_7714 : @BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.GlobalSections F _ C = @aux_sym_5167.AuxNs6225.aux_sym_956.auxDef_6 F _ (up C) := rfl
theorem aux_eq_lem_3088 {E : Type} [Field E] [Algebra F E] (C' : BogomolovMiyaokaYau.Arithmetic.SmoothCurve E) :
    @BogomolovMiyaokaYau.Arithmetic.SmoothCurve.IsBaseChange F _ C E _ _ C' = @aux_sym_5167.AuxNs2369.schemeAlgHomDef F _ (up C) E _ _ (up C') := rfl

theorem aux_eq_lem_5004 : @BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.IsModel F _ C = @aux_sym_5167.AuxNs6225.aux_sym_956.AuxNs6188 F _ (up C) := by
  funext
  exact propext ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5⟩, fun h => ⟨h.1, h.2, h.3, h.4, h.5⟩⟩

theorem aux_eq_lem_907 : @BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.IsFrame F _ C = @aux_sym_5167.AuxNs6225.aux_sym_956.AuxNs564 F _ (up C) := by
  funext
  exact propext ⟨fun h => ⟨h.1, h.2, h.3, h.4⟩, fun h => ⟨h.1, h.2, h.3, h.4⟩⟩

theorem aux_eq_lem_8530 : @BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.IsStable F _ C = @aux_sym_5167.AuxNs6225.aux_sym_956.aux_decl_355 F _ (up C) := by
  funext
  unfold BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.IsStable aux_sym_5167.AuxNs6225.aux_sym_956.aux_decl_355
  rewrite [aux_eq_lem_5004 C]
  rfl

variable [NumberField F]

theorem aux_eq_lem_2733 : @BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.detDegree F _ _ C = @aux_sym_5167.AuxNs6225.aux_sym_956.schemeNumberFieldRingHomDef_2 F _ _ (up C) := rfl

theorem aux_eq_lem_2868 : BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.nu C = aux_sym_5167.AuxNs6225.aux_sym_956.aux_sym_344 (up C) := by
  funext l
  unfold BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.nu aux_sym_5167.AuxNs6225.aux_sym_956.aux_sym_344
  rewrite [aux_eq_lem_5004 C]
  rfl

theorem aux_eq_lem_1181 : BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.tau C = aux_sym_5167.AuxNs6225.aux_sym_956.aux_sym_358 (up C) := by
  funext l
  unfold BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.tau aux_sym_5167.AuxNs6225.aux_sym_956.aux_sym_358
  rewrite [aux_eq_lem_5004 C]
  rfl

end

theorem aux_iff_lem_799 (g d : ℕ) (ε A : ℝ) : BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.BoundsWith g d ε A ↔ aux_sym_5167.AuxNs6225.aux_sym_956.finrankIdealLogDef_2 g d ε A := by
  unfold BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.BoundsWith aux_sym_5167.AuxNs6225.aux_sym_956.finrankIdealLogDef_2 BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.ForCurves aux_sym_5167.AuxNs6225.aux_sym_956.auxDef_12975
  refine forall₂_congr fun F E => forall₅_congr fun _ _ _ _ _ => aux_sym_3265 fun C => aux_sym_3265 fun C' => ?_
  try beta_reduce
  rewrite [aux_eq_lem_8530 C', aux_eq_lem_907 C', aux_eq_lem_2733 C', aux_eq_lem_2868 C, aux_eq_lem_1181 C, aux_eq_lem_14742 C, aux_eq_lem_10772]
  exact Iff.rfl

theorem aux_iff_lem_1446 : BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.ComputableBounds ↔ aux_sym_5167.AuxNs6225.aux_sym_956.AuxNs5328 := by
  unfold BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.ComputableBounds aux_sym_5167.AuxNs6225.aux_sym_956.AuxNs5328
  refine exists_congr fun A => and_congr Iff.rfl ?_
  exact forall₄_congr fun g d n ε => imp_congr Iff.rfl (imp_congr Iff.rfl (aux_iff_lem_799 g d ε _))

theorem aux_iff_lem_546 : BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.SectionIdentities ↔ aux_sym_5167.AuxNs6225.aux_sym_956.submoduleDef_79 := by
  unfold BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.SectionIdentities aux_sym_5167.AuxNs6225.aux_sym_956.submoduleDef_79 BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.ForModels aux_sym_5167.AuxNs6225.aux_sym_956.auxDef_13539
  refine forall₃_congr fun E _ _ => aux_sym_3265 fun C => ?_
  try beta_reduce
  rewrite [aux_eq_lem_5004 C]
  exact Iff.rfl

theorem aux_iff_lem_1947 : BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.DegreeIdentities ↔ aux_sym_5167.AuxNs6225.aux_sym_956.finrankSubmoduleLogDef := by
  unfold BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.DegreeIdentities aux_sym_5167.AuxNs6225.aux_sym_956.finrankSubmoduleLogDef BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.ForModels aux_sym_5167.AuxNs6225.aux_sym_956.auxDef_13539
  refine forall₃_congr fun E _ _ => aux_sym_3265 fun C => ?_
  try beta_reduce
  rewrite [aux_eq_lem_5004 C, aux_eq_lem_907 C, aux_eq_lem_2733 C, aux_eq_lem_13856 C, aux_eq_lem_14209 C, aux_eq_lem_9389 C]
  exact Iff.rfl

theorem aux_iff_lem_1898 : BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.NodeIdentities ↔ aux_sym_5167.AuxNs6225.aux_sym_956.auxDef_11711 := by
  unfold BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.NodeIdentities aux_sym_5167.AuxNs6225.aux_sym_956.auxDef_11711
  refine forall₂_congr fun E A => forall₃_congr fun _ _ _ => forall₃_congr fun _ _ _ => aux_sym_3265 fun C => ?_
  try beta_reduce
  rewrite [aux_eq_lem_5004 C]
  exact Iff.rfl

theorem aux_iff_lem_390 : BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.RankEq ↔ aux_sym_5167.AuxNs6225.aux_sym_956.finrankDef_70 := by
  unfold BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.RankEq aux_sym_5167.AuxNs6225.aux_sym_956.finrankDef_70 BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.ForCurves aux_sym_5167.AuxNs6225.aux_sym_956.auxDef_12975
  refine forall₂_congr fun F E => forall₅_congr fun _ _ _ _ _ => aux_sym_3265 fun C => aux_sym_3265 fun C' => ?_
  try beta_reduce
  rewrite [aux_eq_lem_5004 C', aux_eq_lem_14742 C]
  exact Iff.rfl

theorem aux_iff_lem_937 : BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.FibreIdentities ↔ aux_sym_5167.AuxNs6225.aux_sym_956.schemeNumberFieldAlgHomDef := by
  unfold BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.FibreIdentities aux_sym_5167.AuxNs6225.aux_sym_956.schemeNumberFieldAlgHomDef
  refine forall₂_congr fun E A => forall₃_congr fun _ _ _ => forall₃_congr fun _ _ _ => aux_sym_3265 fun C => ?_
  try beta_reduce
  rewrite [aux_eq_lem_5004 C]
  exact Iff.rfl

theorem aux_iff_lem_1158 : BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.GlobalModel ↔ aux_sym_5167.AuxNs6225.aux_sym_956.schemeDef_111 := by
  unfold BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.GlobalModel aux_sym_5167.AuxNs6225.aux_sym_956.schemeDef_111
  refine aux_iff_lem_1280 fun C => ?_
  try beta_reduce
  rewrite [aux_eq_lem_8530 C, aux_eq_lem_14742 C]
  exact Iff.rfl

theorem iff : BogomolovMiyaokaYau.Statement ↔
    aux_sym_5167.AuxNs6225.aux_sym_956.AuxNs5328 ∧
    aux_sym_5167.AuxNs6225.aux_sym_956.submoduleDef_79 ∧
    aux_sym_5167.AuxNs6225.aux_sym_956.finrankSubmoduleLogDef ∧
    aux_sym_5167.AuxNs6225.aux_sym_956.auxDef_11711 ∧
    aux_sym_5167.AuxNs6225.aux_sym_956.finrankDef_70 ∧
    aux_sym_5167.AuxNs6225.aux_sym_956.schemeNumberFieldAlgHomDef ∧
    aux_sym_5167.AuxNs6225.aux_sym_956.schemeDef_111 :=
  and_congr aux_iff_lem_1446 <|
  and_congr aux_iff_lem_546 <|
  and_congr aux_iff_lem_1947 <|
  and_congr aux_iff_lem_1898 <|
  and_congr aux_iff_lem_390 <|
  and_congr aux_iff_lem_937 <|
  aux_iff_lem_1158

end NumberFieldNs

end
