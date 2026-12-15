module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureStruct130Part2

@[expose] public section

open MeasureTheory

namespace PlacedTensorLiouville.MatrixLinearNs370

variable {Γ Δ Θ : Type}

theorem discr_measurable_eq_lem (I : Finset CombinatoricsGraphNs16) : MatrixLinearNs1134 (IsPrimeLePred116 I) := ⟨CombinatoricsGraphNs104.convex_measure_eq_lem_7544 I, fun c => by
  rw [← CombinatoricsGraphNs104.card_eq_lem_464 I c, MeasureTheory.map_measureReal_apply
    (CombinatoricsGraphNs104.measurable_card_eq_lem I) (measurableSet_singleton c)]; rfl⟩

theorem MatrixLinearNs1134.convex_measure_eq_lem_1760 [Fintype Γ] {E : towerBound → Γ} (h : MatrixLinearNs1134 E) (g : convexMeasureDef_312) : MatrixLinearNs1134 (convex_measure_eq_lem_1760 g E) :=
  ⟨Loc.convex_measure_eq_lem_1760 h.1 g, fun c => h.2 c ▸ convex_measure_eq_lem_3330 g (Loc.comp h.1 (· = c))⟩

theorem MatrixLinearNs1134.comp [Fintype Γ] [Fintype Δ] {E : towerBound → Γ} (h : MatrixLinearNs1134 E) {f : Γ → Δ} (hf : CoreArithmeticNs118 f) :
    MatrixLinearNs1134 (f ∘ E) := by
  classical
  refine ⟨Loc.comp h.1 f, fun c => ?_⟩
  have hc : (Nat.card {a // f a = c} : ℝ) * Fintype.card Δ = Fintype.card Γ := mod_cast hf c
  have : Nonempty Γ := ⟨E (Classical.arbitrary towerBound)⟩; have : Nonempty Δ := ⟨c⟩
  rw [Function.comp_def, CombinatoricsGraphNs104.combinatorics_graph_eq_lem_4750 h.1 (f · = c) (s := .univ) (by simp)]
  simp [h.2, Nat.card_eq_fintype_card, Fintype.card_subtype] at hc ⊢
  field_simp; linarith

theorem convex_measure_eq_lem_4216 [Fintype Γ] [Fintype Δ] (e : Γ ≃ Δ) : CoreArithmeticNs118 e := fun c => by
  simp [Nat.card_eq_fintype_card, Fintype.card_congr e, ← e.eq_symm_apply]

theorem convex_measure_prop_of_surj_lem_8 [Fintype Γ] [Fintype Δ] [AddCommGroup Γ] [AddCommGroup Δ] (f : Γ →+ Δ)
    (hf : Function.Surjective f) : CoreArithmeticNs118 f := fun c => by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← Finset.card_univ (α := Γ),
    Finset.card_eq_sum_card_fiberwise (f := f) (s := .univ) (t := .univ) (by simp),
    Finset.sum_congr rfl fun d _ => AddMonoidHom.card_fiber_eq_of_mem_range f (hf d) (hf c)]
  simp [mul_comm]

namespace CombinatoricsGraphNs104

theorem convex_measure_eq_lem_4042 [Fintype Γ] [Fintype Δ] {E : towerBound → Γ} (h : MatrixLinearNs1134 E) (e : Γ ≃ Δ) :
    MatrixLinearNs1134 fun ω => e (E ω) := MatrixLinearNs1134.comp h (convex_measure_eq_lem_4216 e)

theorem convex_measure_eq_lem_6808 {Z : towerBound → Γ} {Z' : towerBound → Δ} (h : Indep Z Z') (P : Γ → Prop) (Q : Δ → Prop) :
    card_abs_prod_le_lem (fun ω => P (Z ω) ∧ Q (Z' ω)) = card_abs_prod_le_lem (fun ω => P (Z ω)) * card_abs_prod_le_lem fun ω => Q (Z' ω) := by
  classical
  obtain ⟨⟨s, hs⟩, ⟨t, ht⟩⟩ := And.intro (sum_mem_lem_1314 h.1) (sum_mem_lem_1314 h.2.1)
  change (card_abs_prod_le_lem fun ω => P (mvpoly_poly_eq_lem_28 Z Z' ω).1 ∧ Q (mvpoly_poly_eq_lem_28 Z Z' ω).2) = _
  rw [combinatorics_graph_eq_lem_4750 (Loc.mvpoly_poly_eq_lem_28 h.1 h.2.1) (fun x => P x.1 ∧ Q x.2) (s := s ×ˢ t)
    (fun ω => Finset.mem_product.2 ⟨hs ω, ht ω⟩), combinatorics_graph_eq_lem_4750 h.1 P hs, combinatorics_graph_eq_lem_4750 h.2.1 Q ht,
    Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_congr (by ext; simp [and_and_and_comm]) fun x _ => ?_
  rw [← h.2.2]; exact convex_measure_eq_zero_lem_322 fun ω => Prod.ext_iff

theorem core_arithmetic_eq_lem_17244 (Z : towerBound → Γ) : IsConvexMeasureEqPred184 Z Z := fun _ _ h => h

theorem convex_measure_eq_lem_7102 (Z : towerBound → Γ) (Z' : towerBound → Δ) : IsConvexMeasureEqPred184 Z (mvpoly_poly_eq_lem_28 Z Z') :=
  fun _ _ h => congrArg Prod.fst h

theorem inj_eq_lem_156 (Z : towerBound → Γ) (Z' : towerBound → Δ) : IsConvexMeasureEqPred184 Z' (mvpoly_poly_eq_lem_28 Z Z') :=
  fun _ _ h => congrArg Prod.snd h

theorem convex_measure_eq_lem_6298 [Fintype Γ] [Fintype Δ] {E : towerBound → Γ} {E' : towerBound → Δ} (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E E')) :
    MatrixLinearNs1134 E := MatrixLinearNs1134.comp h (f := Prod.fst) fun c => by
  rw [Nat.card_congr (⟨fun a => a.1.2, fun d => ⟨(c, d), rfl⟩, by rintro ⟨⟨_, _⟩, rfl⟩; rfl,
    fun _ => rfl⟩ : {a : Γ × Δ // a.1 = c} ≃ Δ), Nat.card_eq_fintype_card, Fintype.card_prod,
    mul_comm]

theorem convex_measure_eq_lem_7358 [Fintype Γ] [Fintype Δ] {E : towerBound → Γ} {E' : towerBound → Δ} (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E E')) :
    MatrixLinearNs1134 E' := convex_measure_eq_lem_6298 (E' := E) (convex_measure_eq_lem_4042 h (Equiv.prodComm Γ Δ))

end CombinatoricsGraphNs104

theorem convex_measure_iff_lem_102 [Fintype Γ] [Fintype Δ] {E : towerBound → Γ} {E' : towerBound → Δ} :
    MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E E') ↔ MatrixLinearNs1134 E ∧ MatrixLinearNs1134 E' ∧ Indep E E' := by
  have hcard : (1 : ℝ) / Fintype.card (Γ × Δ) = 1 / Fintype.card Γ * (1 / Fintype.card Δ) := by
    rw [Fintype.card_prod, Nat.cast_mul, one_div_mul_one_div]
  have h_eventually_hyp_2 (c : Γ) (z : Δ) : (card_abs_prod_le_lem fun ω => mvpoly_poly_eq_lem_28 E E' ω = (c, z)) =
      card_abs_prod_le_lem fun ω => E ω = c ∧ E' ω = z := CombinatoricsGraphNs104.convex_measure_eq_zero_lem_322 fun _ => Prod.ext_iff
  refine ⟨fun h => ?_, fun ⟨h₁, h₂, _, _, hind⟩ => ⟨Loc.mvpoly_poly_eq_lem_28 h₁.1 h₂.1, fun a => ?_⟩⟩
  · obtain ⟨h₁, h₂⟩ := And.intro (CombinatoricsGraphNs104.convex_measure_eq_lem_6298 h) (CombinatoricsGraphNs104.convex_measure_eq_lem_7358 h)
    exact ⟨h₁, h₂, h₁.1, h₂.1, fun c z => by rw [← h_eventually_hyp_2, h.2 (c, z), h₁.2 c, h₂.2 z, hcard]⟩
  · rw [h_eventually_hyp_2, hind a.1 a.2, h₁.2, h₂.2, hcard]

theorem convex_measure_iff_lem_316 {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type} [∀ α, Fintype (Γ α)]
    {E : ∀ α, towerBound → Γ α} : MatrixLinearNs1134 (fun ω α => E α ω) ↔ (∀ α, MatrixLinearNs1134 (E α)) ∧ CombinatoricsGraphNs454 E := by
  have h_eventually_hyp_2 (c : (α : σ) → Γ α) : (card_abs_prod_le_lem fun ω => (fun α => E α ω) = c) =
      card_abs_prod_le_lem fun ω => ∀ α, E α ω = c α := CombinatoricsGraphNs104.convex_measure_eq_zero_lem_322 fun _ => funext_iff
  have hcard : (1 : ℝ) / Fintype.card ((α : σ) → Γ α) = ∏ α, (1 : ℝ) / Fintype.card (Γ α) := by
    rw [Fintype.card_pi, Nat.cast_prod, Finset.prod_div_distrib, Finset.prod_const_one]
  refine ⟨fun h => ?_, fun ⟨hE, _, hind⟩ => ⟨Loc.coreArithmeticDef_34 fun α => (hE α).1, fun c => ?_⟩⟩
  · have hE : ∀ α, MatrixLinearNs1134 (E α) := fun α =>
      CombinatoricsGraphNs104.convex_measure_eq_lem_6298 (E' := fun ω (j : {j // j ≠ α}) => E j ω)
        (CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h (Equiv.piSplitAt α Γ))
    refine ⟨hE, fun α => (hE α).1, fun c => ?_⟩
    rw [← h_eventually_hyp_2, h.2 c, hcard]
    exact Finset.prod_congr rfl fun α _ => ((hE α).2 (c α)).symm
  · rw [h_eventually_hyp_2, hind c, hcard]
    exact Finset.prod_congr rfl fun α _ => (hE α).2 (c α)

theorem Indep.symm {Z : towerBound → Γ} {Z' : towerBound → Δ} (h : Indep Z Z') : Indep Z' Z :=
  ⟨h.2.1, h.1, fun z c => by rw [CombinatoricsGraphNs104.convex_measure_eq_zero_lem_322 fun _ => and_comm, h.2.2 c z, mul_comm]⟩

theorem Indep.convex_measure_eq_lem_1760 {Z : towerBound → Γ} {Z' : towerBound → Δ} (h : Indep Z Z') (g : convexMeasureDef_312) :
    Indep (convex_measure_eq_lem_1760 g Z) (convex_measure_eq_lem_1760 g Z') :=
  ⟨Loc.convex_measure_eq_lem_1760 h.1 g, Loc.convex_measure_eq_lem_1760 h.2.1 g, fun c z => (convex_measure_eq_lem_3330 g (Loc.comp (Loc.mvpoly_poly_eq_lem_28 h.1 h.2.1) fun a =>
    a.1 = c ∧ a.2 = z)).trans ((h.2.2 c z).trans (congrArg₂ (· * ·)
      (convex_measure_eq_lem_3330 g (Loc.comp h.1 (· = c))).symm (convex_measure_eq_lem_3330 g (Loc.comp h.2.1 (· = z))).symm))⟩

theorem Indep.mono {Γ' Δ' : Type} {Z : towerBound → Γ} {Z' : towerBound → Δ} {Y : towerBound → Γ'} {Y' : towerBound → Δ'}
    (h : Indep Z Z') (hY : IsConvexMeasureEqPred184 Y Z) (hY' : IsConvexMeasureEqPred184 Y' Z') : Indep Y Y' := by
  refine ⟨Loc.convex_measure_eq_lem_7476 h.1 hY, Loc.convex_measure_eq_lem_7476 h.2.1 hY', fun c z => ?_⟩
  obtain ⟨P, hP⟩ := CombinatoricsGraphNs104.convex_measure_iff_lem_20 (A := (Y · = c)) fun ω ω' hω =>
    congrArg (· = c) (hY ω ω' hω)
  obtain ⟨Q, hQ⟩ := CombinatoricsGraphNs104.convex_measure_iff_lem_20 (A := (Y' · = z)) fun ω ω' hω =>
    congrArg (· = z) (hY' ω ω' hω)
  rw [hP, hQ, ← CombinatoricsGraphNs104.convex_measure_eq_lem_6808 h P Q]
  exact CombinatoricsGraphNs104.convex_measure_eq_zero_lem_322 fun ω => by rw [congrFun hP ω, congrFun hQ ω]

theorem convex_measure_prop_of_disjoint_lem_2 {Z : towerBound → Γ} {Z' : towerBound → Δ} {I I' : Finset CombinatoricsGraphNs16}
    (h : DependsOn Z (I : Set CombinatoricsGraphNs16)) (h' : DependsOn Z' (I' : Set CombinatoricsGraphNs16)) (hd : Disjoint I I') :
    Indep Z Z' := ⟨⟨I, h⟩, ⟨I', h'⟩, fun c z => CombinatoricsGraphNs104.convex_measure_eq_of_disjoint_lem_32
    (CombinatoricsGraphNs104.convex_measure_prop_lem_664 h (CombinatoricsGraphNs104.convex_measure_exists_lem_434 Z (· = c)))
    (CombinatoricsGraphNs104.convex_measure_prop_lem_664 h' (CombinatoricsGraphNs104.convex_measure_exists_lem_434 Z' (· = z))) hd⟩

theorem Indep.convex_measure_eq_lem_18 {Z₁ : towerBound → Γ} {Z₂ : towerBound → Δ} {Z₃ : towerBound → Θ} (h : Indep Z₁ (mvpoly_poly_eq_lem_28 Z₂ Z₃))
    (h' : Indep Z₂ Z₃) : Indep (mvpoly_poly_eq_lem_28 Z₁ Z₂) Z₃ ∧ Indep Z₂ (mvpoly_poly_eq_lem_28 Z₁ Z₃) := by
  have e₁ := fun a b c => h.2.2 a (b, c)
  have e₂ := (Indep.mono h (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 Z₁) (CombinatoricsGraphNs104.convex_measure_eq_lem_7102 Z₂ Z₃)).2.2
  have e₃ := (Indep.mono h (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 Z₁) (CombinatoricsGraphNs104.inj_eq_lem_156 Z₂ Z₃)).2.2
  simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at e₁ e₂ e₃
  refine ⟨⟨Loc.mvpoly_poly_eq_lem_28 h.1 h'.1, h'.2.1, fun ⟨a, b⟩ c => ?_⟩,
    ⟨h'.1, Loc.mvpoly_poly_eq_lem_28 h.1 h'.2.1, fun b ⟨a, c⟩ => ?_⟩⟩ <;>
    simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq]
  · rw [e₂, mul_assoc, ← h'.2.2 b c, ← e₁]; exact CombinatoricsGraphNs104.convex_measure_eq_zero_lem_322 fun _ => and_assoc
  · rw [e₃, mul_left_comm, ← h'.2.2 b c, ← e₁]
    exact CombinatoricsGraphNs104.convex_measure_eq_zero_lem_322 fun _ => and_left_comm

theorem Indep.wittSubspaceDef_454 [Fintype Γ] {E : towerBound → Γ} {Z : towerBound → Δ} (hE : MatrixLinearNs1134 E) (h : Indep E Z)
    (e : Δ → Γ ≃ Γ) : MatrixLinearNs1134 (fun ω => e (Z ω) (E ω)) ∧ Indep (fun ω => e (Z ω) (E ω)) Z := by
  have hF : Loc fun ω => e (Z ω) (E ω) := Loc.comp (Loc.mvpoly_poly_eq_lem_28 hE.1 h.2.1) fun p => e p.2 p.1
  have meet : ∀ c z, (card_abs_prod_le_lem fun ω => e (Z ω) (E ω) = c ∧ Z ω = z) =
      1 / Fintype.card Γ * card_abs_prod_le_lem fun ω => Z ω = z := fun c z => by
    rw [← hE.2 ((e z).symm c), ← h.2.2]
    exact CombinatoricsGraphNs104.convex_measure_eq_zero_lem_322 fun ω => and_congr_left fun hz => by
      rw [hz, Equiv.eq_symm_apply]
  obtain ⟨s, hs⟩ := CombinatoricsGraphNs104.sum_mem_lem_1314 h.2.1
  have deriv_norm_eventually_lem : ∀ c, (card_abs_prod_le_lem fun ω => e (Z ω) (E ω) = c) = 1 / Fintype.card Γ := fun c => by
    rw [← CombinatoricsGraphNs104.sum_mem_lem_576 (A := fun ω => e (Z ω) (E ω) = c) h.2.1 (Loc.comp hF (· = c))
      fun ω _ => hs ω, Finset.sum_congr rfl fun z _ => (CombinatoricsGraphNs104.convex_measure_eq_zero_lem_322 fun _ =>
        and_comm).trans (meet c z), ← Finset.mul_sum, CombinatoricsGraphNs104.sum_mem_lem_1544 h.2.1 hs, mul_one]
  exact ⟨⟨hF, deriv_norm_eventually_lem⟩, hF, h.2.1, fun c z => by rw [meet c z, deriv_norm_eventually_lem]⟩

namespace CombinatoricsGraphNs104

private theorem prod_mem_of_disjoint_lem {σ : Type} {A : σ → towerBound → Prop} {I : σ → Finset CombinatoricsGraphNs16}
    (h : ∀ α, DependsOn (A α) (I α : Set CombinatoricsGraphNs16)) (hd : Pairwise fun α β => Disjoint (I α) (I β))
    (s : Finset σ) : card_abs_prod_le_lem (fun ω => ∀ α ∈ s, A α ω) = ∏ α ∈ s, card_abs_prod_le_lem (A α) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using convex_measure_eq_lem_1278 (A := fun _ => True) fun _ => trivial
  | insert a s ha ih =>
    have hs : DependsOn (fun ω => ∀ α ∈ s, A α ω) ((s.biUnion I : Finset CombinatoricsGraphNs16) : Set CombinatoricsGraphNs16) :=
      fun x y hxy => propext (forall₂_congr fun α hα => Iff.of_eq ((h α) fun i hi =>
        hxy i (Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨α, hα, hi⟩))))
    rw [Finset.prod_insert ha, ← ih, ← convex_measure_eq_of_disjoint_lem_32 (h a) hs
      ((Finset.disjoint_biUnion_right _ _ _).2 fun b hb => hd fun e => ha (e ▸ hb))]
    exact convex_measure_eq_zero_lem_322 fun ω => by simp

theorem convex_measure_prop_of_disjoint_lem_26 {σ : Type} [Fintype σ] {Γ : σ → Type} {Z : ∀ α, towerBound → Γ α}
    {I : σ → Finset CombinatoricsGraphNs16} (h : ∀ α, DependsOn (Z α) (I α : Set CombinatoricsGraphNs16))
    (hd : Pairwise fun α β => Disjoint (I α) (I β)) : CombinatoricsGraphNs454 Z :=
  ⟨fun α => ⟨I α, h α⟩, fun c => (convex_measure_eq_zero_lem_322 fun _ => by simp).trans (prod_mem_of_disjoint_lem
    (A := fun α ω => Z α ω = c α) (fun α => convex_measure_prop_lem_664 (h α) (convex_measure_exists_lem_434 (Z α) (· = c α)))
    hd _)⟩

theorem convex_measure_eq_lem_6550 {Z : towerBound → Γ} (h : Loc Z) (g : convexMeasureDef_312) : ConvexMeasureNs752 (convex_measure_eq_lem_1760 g Z) Z :=
  fun c => convex_measure_eq_lem_3330 g (Loc.comp h (· = c))

theorem core_arithmetic_eq_lem_17486 [Fintype Γ] {E E' : towerBound → Γ} (h : MatrixLinearNs1134 E) (h' : MatrixLinearNs1134 E') :
    ConvexMeasureNs752 E E' := fun c => (h.2 c).trans (h'.2 c).symm

theorem convex_measure_prop_lem_172 {Z Y : towerBound → Γ} {Z' Y' : towerBound → Δ} (h : Indep Z Z') (h' : Indep Y Y')
    (l : ConvexMeasureNs752 Z Y) (l' : ConvexMeasureNs752 Z' Y') : ConvexMeasureNs752 (mvpoly_poly_eq_lem_28 Z Z') (mvpoly_poly_eq_lem_28 Y Y') := fun ⟨a, b⟩ => by
  simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq]; rw [h.2.2 a b, h'.2.2 a b, l a, l' b]

end CombinatoricsGraphNs104

end PlacedTensorLiouville.MatrixLinearNs370
