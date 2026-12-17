module
public import Proofs.Measure.MeasureSubgroupTendstoDefs2
public import Proofs.Measure.MeasureTendstoNhdsLe6
public import Proofs.Metric.DistFinsetCardEq

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs207
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355

section AuxNs5180

variable {X : Type} [MetricSpace X] [MulAction auxDef_4947 X] [IsIsometricSMul auxDef_4947 X]
  {Γ G : Type} [Fintype Γ] [AddCommGroup G] [Fintype G]

theorem dist_le_of_finset_lem_14 {I J : Finset aux_sym_247} (hIJ : Disjoint I J) {T : aux_sym_1797 → Γ}
    (hT : (aux_sym_788.aux_decl_51 I).Is T) {A : aux_sym_1797 → G} (hA : AuxNs2909 A) (h_step_37372 : DependsOn A (J : Set aux_sym_247))
    {ι : Γ → G} (hι : Function.Injective ι) {ς : auxDef_4947} (h_step_43546 : Renaming ς.1 (I ∪ J)) (h_step_30858 : aux_decl_574 ς T = T)
    (h_step_42955 : aux_decl_574 ς A = fun ω => A ω + ι (T ω)) {u : X} (hu : AuxNs6681 I u) {δ : ℝ} (hδ : dist (ς • u) u ≤ δ)
    {g : auxDef_4947} (hg : aux_decl_574 g T = T) : dist (g • u) u ≤ 4 * δ := by
  obtain ⟨I₁, h_step_14564, hg₁⟩ := AuxNs1194.finset_exists_lem_8 hT hg
  obtain ⟨e, I₂, hd, he⟩ := finset_exists_lem_3 I₁ (I ∪ J)
  have hI₂ : Disjoint I₂ (I ∪ I₁) := Finset.disjoint_left.2 fun x hx h =>
    Finset.disjoint_left.1 hd hx (by simp only [Finset.mem_union] at h ⊢; tauto)
  have h_step_447 : Disjoint I I₂ := Finset.disjoint_left.2 fun x hx h =>
    Finset.disjoint_left.1 hd h (by simp [hx])
  have h_step_50980 : Disjoint J I₂ := Finset.disjoint_left.2 fun x hx h =>
    Finset.disjoint_left.1 hd h (by simp [hx])
  have heR := he.renaming
  have h_step_8547 : e • u = u := hu e (I₁ ∪ I₂) heR.1 (Finset.disjoint_union_right.2 ⟨h_step_14564, h_step_447⟩)
  have key := AuxNs1194.dist_le_of_finset_lem_8 hIJ h_step_447 h_step_50980 hT h_step_37372 hι h_step_43546 h_step_42955 hu hδ (hg₁.conj h_step_14564 he hI₂)
  have e1 : dist ((e * g * e) • u) u = dist (g • u) u := by
    rw [mul_smul, mul_smul, h_step_8547]
    have h := dist_smul e (g • u) u
    rwa [h_step_8547] at h
  rw [← e1]
  exact key

theorem of_finset_lem_71 {I J : Finset aux_sym_247} (hIJ : Disjoint I J) {T : aux_sym_1797 → Γ}
    (hT : (aux_sym_788.aux_decl_51 I).Is T) {A : aux_sym_1797 → G} (hA : AuxNs2909 A) (h_step_37372 : DependsOn A (J : Set aux_sym_247))
    {ι : Γ → G} (hι : Function.Injective ι) {ς : auxDef_4947} (h_step_43546 : Renaming ς.1 (I ∪ J)) (h_step_30858 : aux_decl_574 ς T = T)
    (h_step_42955 : aux_decl_574 ς A = fun ω => A ω + ι (T ω)) {u : X} (hu : AuxNs6681 I u) (h : ς • u = u) : aux_sym_34 T u := by
  intro g hg
  have h0 := dist_le_of_finset_lem_14 hIJ hT hA h_step_37372 hι h_step_43546 h_step_30858 h_step_42955 hu (δ := 0) (by simp [h]) hg
  exact dist_le_zero.mp (by simpa using h0)

end AuxNs5180

section aux_sym_7087

variable {X : Type} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] [MulAction auxDef_4947 X] [IsIsometricSMul auxDef_4947 X]
  [SMulCommClass auxDef_4947 ℝ≥0 X] {Γ G : Type} [Fintype Γ] [AddCommGroup G] [Fintype G]

theorem dist_le_of_finset_lem_6 {I J : Finset aux_sym_247} (hIJ : Disjoint I J) {T : aux_sym_1797 → Γ}
    (hT : (aux_sym_788.aux_decl_51 I).Is T) {A : aux_sym_1797 → G} (hA : AuxNs2909 A) (h_step_37372 : DependsOn A (J : Set aux_sym_247))
    {ι : Γ → G} (hι : Function.Injective ι) {ς : auxDef_4947} (h_step_43546 : Renaming ς.1 (I ∪ J)) (h_step_30858 : aux_decl_574 ς T = T)
    (h_step_42955 : aux_decl_574 ς A = fun ω => A ω + ι (T ω)) {u : X} (hu : AuxNs6681 I u) {δ : ℝ} (hδ : dist (ς • u) u ≤ δ) :
    dist u (aux_decl_921 T u) ≤ 4 * δ := by
  let S : Subgroup auxDef_4947 :=
    { carrier := {g | aux_decl_574 g T = T}
      mul_mem' := fun {a b} ha hb => by
        simp only [Set.mem_setOf_eq] at ha hb ⊢
        funext ω
        exact (congrFun hb (a.1.symm ω)).trans (congrFun ha ω)
      one_mem' := by
        simp only [Set.mem_setOf_eq]
        funext ω
        rfl
      inv_mem' := fun {a} ha => by
        simp only [Set.mem_setOf_eq] at ha ⊢
        funext ω
        have h := congrFun ha (a.1 ω)
        simp only [aux_decl_574, Function.comp_apply, Equiv.symm_apply_apply] at h
        exact h.symm }
  haveI : IsIsometricSMul S X := ⟨fun g => isometry_smul X (g : auxDef_4947)⟩
  obtain ⟨p, hp, hpu⟩ := AuxNs355.aux_lem_31132 (G := S) u (4 * δ) fun g =>
    dist_le_of_finset_lem_14 hIJ hT hA h_step_37372 hι h_step_43546 h_step_30858 h_step_42955 hu hδ g.2
  have h_step_48447 : p ∈ {y : X | aux_sym_34 T y} := fun g hg => hp ⟨g, hg⟩
  have hc := aux_lem_5172 (X := X) T
  calc dist u (aux_decl_921 T u) ≤ dist u p := AuxNs355.dist_le_lem_261 (hc.1.aux_sym_571 hc.2) u h_step_48447
    _ = dist p u := dist_comm _ _
    _ ≤ 4 * δ := hpu

end aux_sym_7087

end aux_sym_10207.AuxNs207
