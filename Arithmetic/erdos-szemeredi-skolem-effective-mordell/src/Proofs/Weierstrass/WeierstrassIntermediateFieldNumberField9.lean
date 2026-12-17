import Proofs.Scheme.SchemeWeierstrassNumberField
import Proofs.Scheme.SchemeWeierstrassIntermediateField
import Proofs.IntermediateField.IntermediateFieldNumberField8
import Proofs.Scheme.SchemeLocalRingAlgHom
import Proofs.Scheme.SchemeMvpolyIdeal3

noncomputable section
namespace aux_sym_5167.aux_sym_6953.aux_sym_8254
open CategoryTheory AlgebraicGeometry Limits CartesianMonoidalCategory NumberField AuxNs4886 aux_sym_5167.aux_sym_6953.Dual AuxNs4104 AuxNs289

theorem aux_lem_11050 : schemeWeierstrassIntermediateFieldDef := by
  intro K _ W _
  obtain ⟨A, c, θ, dim, hc, hθ⟩ := aux_lem_12501 K W
  refine ⟨⟨A.X, A.grp, A.proper, A.integral⟩, fun P x => c.aux_sym_6738 P x, θ, dim, hθ, fun F _ P => ⟨c.aux_sym_4273 P, fun x h =>
    ⟨h.imp fun _ h => h.2.1, fun _ => h.smul c, fun σ => h.map c σ, fun E _ e i w => ⟨?_, fun v aux_sym_6589 => ?_⟩⟩⟩⟩
  · exact (hc F _ x (h.imp fun _ h => h.2.1)).1 ⟨Additive.ofMul (Over.homMk P w), h⟩
  · subst aux_sym_6589
    obtain ⟨Q, -, hQ⟩ := aux_sym_1701.AuxStruct9.aux_sym_6738.aux_sym_188 c e i (P := Over.homMk P w) h
    exact ⟨_, hQ⟩

theorem aux_sym_10970 : auxDef_166 := fun K => ⟨⟨schemeDef_19 K, AuxNs3683.aux_eq_zero_lem_779, inferInstanceAs (IsIso (𝟙 _))⟩,
  fun A B => ⟨AuxNs3683.aux_decl_100 A B, fst _ _, snd _ _, AuxNs3683.aux_eq_lem_1388 A B,
    by rw [lift_fst_snd]; infer_instance, inferInstance, inferInstance⟩⟩

theorem aux_lem_17035 : intermediateFieldDef_60 := fun _ A _ _ _ _ ⟨φ⟩ =>
  AuxNs4304.aux_lem_4587 (A := ⟨A.toOver, A.grp, A.proper, A.integral⟩) φ

theorem intermediate_field_number_field_eq_lem_2 (g : ℕ) : ∃ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) (_ : NumberField K)
    (A : AuxNs6036 K) (𝒩 : AuxNs4412 A (𝓞 K)), A.dim = g ∧ 𝒩.schemeAlgHomDef_3 ∧ IsProper 𝒩.hom := by
  open AuxNs3745 in
  have hΔ : IsUnit weierstrassDef_62.Δ := by rw [aux_eq_lem_7044]; exact isUnit_one
  open AuxNs3745 in
  obtain ⟨E, c, -, dim, hc, -⟩ := aux_lem_12501 intermediateFieldDef_51 weierstrassAlgHomDef_2
  obtain ⟨M, j, aux_sym_10448, -, pb, -⟩ := aux_lem_31942 _ _ E c hΔ
    (by rw [← WeierstrassCurve.Projective.map_polynomial]; exact hc)
  have := M.proper
  obtain ⟨A, 𝒩, d, h, p⟩ : ∃ (A : AuxNs6036 AuxNs3745.intermediateFieldDef_51)
      (𝒩 : AuxNs4412 A (𝓞 AuxNs3745.intermediateFieldDef_51)), A.dim = g ∧ AuxNs652 𝒩.hom ∧ IsProper 𝒩.hom := by
    induction g with
    | zero => exact ⟨_, schemeAlgHomDef_7 _ _, AuxNs3683.aux_eq_zero_lem_779, aux_lem_32464, inferInstanceAs (IsProper (𝟙 _))⟩
    | succ n ih =>
      obtain ⟨A, 𝒩, d, h, p⟩ := ih
      have := 𝒩.smooth
      have s := (IsPullback.of_hasPullback A.toOver.hom E.X.hom).flip.paste_horiz pb
      rw [← 𝒩.isPullback.w] at s
      have top : IsPullback (pullback.lift _ _ ((Category.assoc _ _ _).trans s.w.symm)) (pullback.fst _ _)
          (pullback.fst 𝒩.hom M.space.hom) 𝒩.aux_sym_7162 := IsPullback.of_right (by rwa [pullback.lift_snd])
        (pullback.lift_fst _ _ _) (IsPullback.of_hasPullback 𝒩.hom M.space.hom).flip
      have p' : IsProper (pullback.fst 𝒩.hom M.space.hom ≫ 𝒩.hom) := inferInstance
      exact ⟨AuxNs3683.aux_decl_100 A ⟨E.X, E.grp, E.proper, E.integral⟩, ⟨_, pullback.fst 𝒩.hom M.space.hom ≫ 𝒩.hom,
        inferInstance, inferInstance, inferInstance, _, top.paste_vert 𝒩.isPullback⟩,
        (AuxNs3683.aux_eq_lem_1388 _ _).trans (congrArg₂ (· + ·) d dim),
        h.aux_decl_100 (of_ideal_lem_77 (a := AuxNs3745.auxDef_12515) hΔ M), p'⟩
  exact ⟨_, inferInstance, A, 𝒩, d, h.aux_sym_1827 (.id_horiz _) 𝒩.isPullback.w, p⟩

theorem aux_lem_5493 (law : AuxNs2576) (red : AuxNs5097) : AuxNs5070 := fun g =>
  let ⟨K, _, A, 𝒩, d, n, p⟩ := intermediate_field_number_field_eq_lem_2 g
  let ⟨l, h, _⟩ := law K _ A 𝒩 n
  ⟨K, inferInstance, A, 𝒩, d, n, (red K A 𝒩 l p h).2⟩

end aux_sym_5167.aux_sym_6953.aux_sym_8254
