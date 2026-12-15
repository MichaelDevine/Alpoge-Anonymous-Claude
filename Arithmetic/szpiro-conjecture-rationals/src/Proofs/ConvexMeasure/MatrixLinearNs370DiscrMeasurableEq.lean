module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureStruct130

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
variable {Γ Δ Θ : Type}

theorem discr_measurable_eq_lem (I : Finset CombinatoricsGraphNs16) : MatrixLinearNs1134 (IsPrimeLePred116 I) := by
  refine ⟨CombinatoricsGraphNs104.convex_measure_eq_lem_7544 I, fun c => ?_⟩
  rw [← CombinatoricsGraphNs104.card_eq_lem_464 I c, map_measureReal_apply (CombinatoricsGraphNs104.measurable_card_eq_lem I) MeasurableSet.of_discrete]
  rfl

theorem MatrixLinearNs1134.convex_measure_eq_lem_1760 [Fintype Γ] {E : towerBound → Γ} (h : MatrixLinearNs1134 E) (g : convexMeasureDef_312) : MatrixLinearNs1134 (convex_measure_eq_lem_1760 g E) :=
  ⟨h.1.convex_measure_eq_lem_1760 g, fun c => (convex_measure_eq_lem_3330 g (h.1.comp (· = c))).trans (h.2 c)⟩

theorem MatrixLinearNs1134.comp [Fintype Γ] [Fintype Δ] {E : towerBound → Γ} (h : MatrixLinearNs1134 E) {f : Γ → Δ} (hf : CoreArithmeticNs118 f) :
    MatrixLinearNs1134 (f ∘ E) := by
  classical
  refine ⟨h.1.comp f, fun c => (CombinatoricsGraphNs104.convex_measure_eq_lem_1192 h (f · = c)).trans ?_⟩
  have hΓ : (Fintype.card Γ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 ⟨E 0⟩).ne'
  have hΔ : (Fintype.card Δ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 ⟨c⟩).ne'
  rw [ComplexAnalyticNs196.card_abs_prod_le_lem, div_eq_div_iff hΓ hΔ, one_mul, ← hf c, Nat.cast_mul, Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem convex_measure_eq_lem_4216 [Fintype Γ] [Fintype Δ] (e : Γ ≃ Δ) : CoreArithmeticNs118 e := fun c => by
  have : Unique {a // e a = c} :=
    ⟨⟨⟨e.symm c, e.apply_symm_apply c⟩⟩, fun a => Subtype.ext (e.eq_symm_apply.2 a.2)⟩
  rw [Nat.card_unique, one_mul, Fintype.card_congr e]

theorem convex_measure_prop_of_surj_lem_8 [Fintype Γ] [Fintype Δ] [AddCommGroup Γ] [AddCommGroup Δ] (f : Γ →+ Δ)
    (hf : Function.Surjective f) : CoreArithmeticNs118 f := fun c => by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← Finset.card_univ (α := Γ),
    Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.univ) (t := Finset.univ) fun _ _ => Finset.mem_univ _,
    Finset.sum_congr rfl fun c' _ => AddMonoidHom.card_fiber_eq_of_mem_range f (hf c') (hf c),
    Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]

namespace CombinatoricsGraphNs104
theorem convex_measure_eq_lem_4042 [Fintype Γ] [Fintype Δ] {E : towerBound → Γ} (h : MatrixLinearNs1134 E) (e : Γ ≃ Δ) : MatrixLinearNs1134 fun ω => e (E ω) :=
  h.comp (convex_measure_eq_lem_4216 e)

theorem convex_measure_eq_lem_6808 {Z : towerBound → Γ} {Z' : towerBound → Δ} (h : Indep Z Z') (P : Γ → Prop) (Q : Δ → Prop) :
    card_abs_prod_le_lem (fun ω => P (Z ω) ∧ Q (Z' ω)) = card_abs_prod_le_lem (fun ω => P (Z ω)) * card_abs_prod_le_lem fun ω => Q (Z' ω) := by
  classical
  obtain ⟨s, hs⟩ := sum_mem_lem_1314 h.1
  obtain ⟨t, ht⟩ := sum_mem_lem_1314 h.2.1
  rw [combinatorics_graph_eq_lem_4750 (h.1.mvpoly_poly_eq_lem_28 h.2.1) (fun x => P x.1 ∧ Q x.2) (s := s ×ˢ t) fun ω => Finset.mem_product.2 ⟨hs ω, ht ω⟩,
    combinatorics_graph_eq_lem_4750 h.1 P hs, combinatorics_graph_eq_lem_4750 h.2.1 Q ht, Finset.sum_mul_sum, ← Finset.sum_product', ← Finset.filter_product]
  refine Finset.sum_congr (by congr) fun x _ => ?_
  rw [← h.2.2]
  exact convex_measure_eq_zero_lem_322 fun ω => Prod.ext_iff

theorem core_arithmetic_eq_lem_17244 (Z : towerBound → Γ) : IsConvexMeasureEqPred184 Z Z := fun _ _ e => e
theorem convex_measure_eq_lem_7102 (Z : towerBound → Γ) (Z' : towerBound → Δ) : IsConvexMeasureEqPred184 Z (mvpoly_poly_eq_lem_28 Z Z') := fun _ _ e => congrArg Prod.fst e
theorem inj_eq_lem_156 (Z : towerBound → Γ) (Z' : towerBound → Δ) : IsConvexMeasureEqPred184 Z' (mvpoly_poly_eq_lem_28 Z Z') := fun _ _ e => congrArg Prod.snd e

theorem convex_measure_eq_lem_6298 [Fintype Γ] [Fintype Δ] {E : towerBound → Γ} {E' : towerBound → Δ} (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E E')) : MatrixLinearNs1134 E := by
  refine ⟨h.1.convex_measure_eq_lem_7476 (convex_measure_eq_lem_7102 E E'), fun c => ?_⟩
  have hΔ : (Fintype.card Δ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 ⟨E' 0⟩).ne'
  rw [← sum_mem_lem_576 (h.1.convex_measure_eq_lem_7476 (inj_eq_lem_156 E E')) (A := fun ω => E ω = c) (h.1.comp (·.1 = c)) (s := Finset.univ)
    fun _ _ => Finset.mem_univ _,
    Finset.sum_congr rfl fun z _ => (convex_measure_eq_zero_lem_322 fun ω => and_comm.trans Prod.ext_iff.symm).trans (h.2 (c, z)),
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod, Nat.cast_mul, mul_one_div,
    div_mul_cancel_right₀ hΔ, one_div]

theorem convex_measure_eq_lem_7358 [Fintype Γ] [Fintype Δ] {E : towerBound → Γ} {E' : towerBound → Δ} (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E E')) : MatrixLinearNs1134 E' :=
  convex_measure_eq_lem_6298 (convex_measure_eq_lem_4042 h (Equiv.prodComm Γ Δ))
end CombinatoricsGraphNs104

theorem convex_measure_iff_lem_102 [Fintype Γ] [Fintype Δ] {E : towerBound → Γ} {E' : towerBound → Δ} :
    MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E E') ↔ MatrixLinearNs1134 E ∧ MatrixLinearNs1134 E' ∧ Indep E E' := by
  have card : (1 : ℝ) / Fintype.card (Γ × Δ) = 1 / Fintype.card Γ * (1 / Fintype.card Δ) := by
    rw [Fintype.card_prod, Nat.cast_mul, one_div_mul_one_div]
  constructor
  · intro h
    have h₁ := CombinatoricsGraphNs104.convex_measure_eq_lem_6298 h
    have h₂ := CombinatoricsGraphNs104.convex_measure_eq_lem_7358 h
    refine ⟨h₁, h₂, h₁.1, h₂.1, fun c z => ?_⟩
    rw [h₁.2, h₂.2, ← card, ← h.2 (c, z)]
    exact CombinatoricsGraphNs104.convex_measure_eq_zero_lem_322 fun ω => (Prod.mk_inj).symm
  · rintro ⟨h₁, h₂, h⟩
    refine ⟨h₁.1.mvpoly_poly_eq_lem_28 h₂.1, fun c => ?_⟩
    rw [card, ← h₁.2 c.1, ← h₂.2 c.2, ← h.2.2]
    exact CombinatoricsGraphNs104.convex_measure_eq_zero_lem_322 fun ω => Prod.ext_iff

theorem convex_measure_iff_lem_316 {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type} [∀ α, Fintype (Γ α)]
    {E : ∀ α, towerBound → Γ α} : MatrixLinearNs1134 (fun ω α => E α ω) ↔ (∀ α, MatrixLinearNs1134 (E α)) ∧ CombinatoricsGraphNs454 E := by
  have card : (1 : ℝ) / Fintype.card (∀ α, Γ α) = ∏ α, (1 : ℝ) / Fintype.card (Γ α) := by simp
  constructor
  · intro h
    have h₁ : ∀ α, MatrixLinearNs1134 (E α) := fun α => CombinatoricsGraphNs104.convex_measure_eq_lem_6298 (CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h (Equiv.piSplitAt α Γ))
    refine ⟨h₁, fun α => (h₁ α).1, fun c => ?_⟩
    rw [Finset.prod_congr rfl fun α _ => (h₁ α).2 (c α), ← card, ← h.2 c]
    exact CombinatoricsGraphNs104.convex_measure_eq_zero_lem_322 fun ω => funext_iff.symm
  · rintro ⟨h₁, h⟩
    refine ⟨Loc.coreArithmeticDef_34 h.1, fun c => ?_⟩
    rw [card, ← Finset.prod_congr rfl fun α _ => (h₁ α).2 (c α), ← h.2]
    exact CombinatoricsGraphNs104.convex_measure_eq_zero_lem_322 fun ω => funext_iff

theorem Indep.symm {Z : towerBound → Γ} {Z' : towerBound → Δ} (h : Indep Z Z') : Indep Z' Z :=
  ⟨h.2.1, h.1, fun z c => by rw [mul_comm, ← h.2.2]; exact CombinatoricsGraphNs104.convex_measure_eq_zero_lem_322 fun ω => and_comm⟩

theorem Indep.convex_measure_eq_lem_1760 {Z : towerBound → Γ} {Z' : towerBound → Δ} (h : Indep Z Z') (g : convexMeasureDef_312) : Indep (convex_measure_eq_lem_1760 g Z) (convex_measure_eq_lem_1760 g Z') := by
  refine ⟨h.1.convex_measure_eq_lem_1760 g, h.2.1.convex_measure_eq_lem_1760 g, fun c z => ?_⟩
  have e := convex_measure_eq_lem_3330 g ((h.1.mvpoly_poly_eq_lem_28 h.2.1).comp fun x => x.1 = c ∧ x.2 = z)
  have e₁ := convex_measure_eq_lem_3330 g (h.1.comp (· = c))
  have e₂ := convex_measure_eq_lem_3330 g (h.2.1.comp (· = z))
  exact e.trans ((h.2.2 c z).trans (congrArg₂ (· * ·) e₁ e₂).symm)

theorem Indep.mono {Γ' Δ' : Type} {Z : towerBound → Γ} {Z' : towerBound → Δ} {Y : towerBound → Γ'} {Y' : towerBound → Δ'} (h : Indep Z Z')
    (hY : IsConvexMeasureEqPred184 Y Z) (hY' : IsConvexMeasureEqPred184 Y' Z') : Indep Y Y' := by
  refine ⟨h.1.convex_measure_eq_lem_7476 hY, h.2.1.convex_measure_eq_lem_7476 hY', fun c z => ?_⟩
  obtain ⟨P, hP⟩ := CombinatoricsGraphNs104.convex_measure_iff_lem_20 (Z := Z) (A := fun ω => Y ω = c) fun ω ω' e => congrArg (· = c) (hY ω ω' e)
  obtain ⟨Q, hQ⟩ := CombinatoricsGraphNs104.convex_measure_iff_lem_20 (Z := Z') (A := fun ω => Y' ω = z) fun ω ω' e => congrArg (· = z) (hY' ω ω' e)
  rw [hP, hQ, ← CombinatoricsGraphNs104.convex_measure_eq_lem_6808 h]
  exact CombinatoricsGraphNs104.convex_measure_eq_zero_lem_322 fun ω => by rw [congrFun hP ω, congrFun hQ ω]

theorem convex_measure_prop_of_disjoint_lem_2 {Z : towerBound → Γ} {Z' : towerBound → Δ} {I I' : Finset CombinatoricsGraphNs16} (h : DependsOn Z (I : Set CombinatoricsGraphNs16))
    (h' : DependsOn Z' (I' : Set CombinatoricsGraphNs16)) (hd : Disjoint I I') : Indep Z Z' :=
  ⟨⟨I, h⟩, ⟨I', h'⟩, fun c z => CombinatoricsGraphNs104.convex_measure_eq_of_disjoint_lem_32 (CombinatoricsGraphNs104.convex_measure_prop_lem_664 h (CombinatoricsGraphNs104.convex_measure_exists_lem_434 Z (· = c)))
    (CombinatoricsGraphNs104.convex_measure_prop_lem_664 h' (CombinatoricsGraphNs104.convex_measure_exists_lem_434 Z' (· = z))) hd⟩

theorem Indep.convex_measure_eq_lem_18 {Z₁ : towerBound → Γ} {Z₂ : towerBound → Δ} {Z₃ : towerBound → Θ} (h : Indep Z₁ (mvpoly_poly_eq_lem_28 Z₂ Z₃)) (h' : Indep Z₂ Z₃) :
    Indep (mvpoly_poly_eq_lem_28 Z₁ Z₂) Z₃ ∧ Indep Z₂ (mvpoly_poly_eq_lem_28 Z₁ Z₃) := by
  have all : ∀ a b c, card_abs_prod_le_lem (fun ω => Z₁ ω = a ∧ mvpoly_poly_eq_lem_28 Z₂ Z₃ ω = (b, c)) =
      card_abs_prod_le_lem (fun ω => Z₁ ω = a) * (card_abs_prod_le_lem (fun ω => Z₂ ω = b) * card_abs_prod_le_lem fun ω => Z₃ ω = c) := fun a b c => by
    rw [h.2.2, ← h'.2.2]
    exact congrArg _ (CombinatoricsGraphNs104.convex_measure_eq_zero_lem_322 fun ω => Prod.ext_iff)
  have h₂ := h.mono (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 Z₁) (CombinatoricsGraphNs104.convex_measure_eq_lem_7102 Z₂ Z₃)
  have h₃ := h.mono (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 Z₁) (CombinatoricsGraphNs104.inj_eq_lem_156 Z₂ Z₃)
  refine ⟨⟨h.1.mvpoly_poly_eq_lem_28 h'.1, h'.2.1, fun ⟨a, b⟩ c => ?_⟩, h'.1, h.1.mvpoly_poly_eq_lem_28 h'.2.1, fun b ⟨a, c⟩ => ?_⟩
  · simp only [Prod.mk.injEq] at all ⊢
    rw [h₂.2.2, mul_assoc, ← all]
    exact CombinatoricsGraphNs104.convex_measure_eq_zero_lem_322 fun ω => and_assoc
  · simp only [Prod.mk.injEq] at all ⊢
    rw [h₃.2.2, mul_left_comm, ← all]
    exact CombinatoricsGraphNs104.convex_measure_eq_zero_lem_322 fun ω => and_left_comm

theorem Indep.wittSubspaceDef_454 [Fintype Γ] {E : towerBound → Γ} {Z : towerBound → Δ} (hE : MatrixLinearNs1134 E) (h : Indep E Z) (e : Δ → Γ ≃ Γ) :
    MatrixLinearNs1134 (fun ω => e (Z ω) (E ω)) ∧ Indep (fun ω => e (Z ω) (E ω)) Z := by
  have loc : Loc fun ω => e (Z ω) (E ω) := (h.1.mvpoly_poly_eq_lem_28 h.2.1).comp fun x => e x.2 x.1
  have coreArithmeticDef_2378 : ∀ c z, card_abs_prod_le_lem (fun ω => e (Z ω) (E ω) = c ∧ Z ω = z) = 1 / Fintype.card Γ * card_abs_prod_le_lem fun ω => Z ω = z := by
    intro c z
    rw [← hE.2 ((e z).symm c), ← h.2.2]
    exact CombinatoricsGraphNs104.convex_measure_eq_zero_lem_322 fun ω => and_congr_left fun hz => by rw [hz, Equiv.eq_symm_apply]
  have deriv_norm_eventually_lem : MatrixLinearNs1134 fun ω => e (Z ω) (E ω) := by
    refine ⟨loc, fun c => ?_⟩
    obtain ⟨s, hs⟩ := CombinatoricsGraphNs104.sum_mem_lem_1314 h.2.1
    rw [← CombinatoricsGraphNs104.sum_mem_lem_576 h.2.1 (A := fun ω => e (Z ω) (E ω) = c) (loc.comp (· = c)) fun ω _ => hs ω,
      Finset.sum_congr rfl fun z _ => (CombinatoricsGraphNs104.convex_measure_eq_zero_lem_322 fun ω => and_comm).trans (coreArithmeticDef_2378 c z),
      ← Finset.mul_sum, CombinatoricsGraphNs104.sum_mem_lem_1544 h.2.1 hs, mul_one]
  exact ⟨deriv_norm_eventually_lem, loc, h.2.1, fun c z => by rw [coreArithmeticDef_2378, deriv_norm_eventually_lem.2]⟩

namespace CombinatoricsGraphNs104
theorem convex_measure_prop_of_disjoint_lem_26 {σ : Type} [Fintype σ] {Γ : σ → Type} {Z : ∀ α, towerBound → Γ α} {I : σ → Finset CombinatoricsGraphNs16}
    (h : ∀ α, DependsOn (Z α) (I α : Set CombinatoricsGraphNs16)) (hd : Pairwise fun α β => Disjoint (I α) (I β)) : CombinatoricsGraphNs454 Z := by
  classical
  refine ⟨fun α => ⟨I α, h α⟩, fun c => ?_⟩
  have key : ∀ s : Finset σ, card_abs_prod_le_lem (fun ω => ∀ α ∈ s, Z α ω = c α) = ∏ α ∈ s, card_abs_prod_le_lem fun ω => Z α ω = c α := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using convex_measure_eq_lem_1278 fun _ => trivial
    | insert α s hα ih =>
      have dep : DependsOn (fun ω => ∀ β ∈ s, Z β ω = c β) ((s.biUnion I : Finset CombinatoricsGraphNs16) : Set CombinatoricsGraphNs16) :=
        fun ω ω' e => propext (forall₂_congr fun β hβ => by
          rw [h β fun n hn => e n (Finset.mem_biUnion.2 ⟨β, hβ, hn⟩)])
      rw [Finset.prod_insert hα, ← ih, ← convex_measure_eq_of_disjoint_lem_32 (convex_measure_prop_lem_664 (h α) (convex_measure_exists_lem_434 _ (· = c α))) dep
        ((Finset.disjoint_biUnion_right ..).2 fun β hβ => hd fun e => hα (e ▸ hβ))]
      exact convex_measure_eq_zero_lem_322 fun ω => Finset.forall_mem_insert ..
  simpa using key Finset.univ

theorem convex_measure_eq_lem_6550 {Z : towerBound → Γ} (h : Loc Z) (g : convexMeasureDef_312) : ConvexMeasureNs752 (convex_measure_eq_lem_1760 g Z) Z := fun c => convex_measure_eq_lem_3330 g (h.comp (· = c))

theorem core_arithmetic_eq_lem_17486 [Fintype Γ] {E E' : towerBound → Γ} (h : MatrixLinearNs1134 E) (h' : MatrixLinearNs1134 E') : ConvexMeasureNs752 E E' :=
  fun c => (h.2 c).trans (h'.2 c).symm

theorem convex_measure_prop_lem_172 {Z Y : towerBound → Γ} {Z' Y' : towerBound → Δ} (h : Indep Z Z') (h' : Indep Y Y') (l : ConvexMeasureNs752 Z Y)
    (l' : ConvexMeasureNs752 Z' Y') : ConvexMeasureNs752 (mvpoly_poly_eq_lem_28 Z Z') (mvpoly_poly_eq_lem_28 Y Y') := fun ⟨c, z⟩ => by
  simp only [Prod.mk.injEq]
  rw [h.2.2, h'.2.2, l, l']
end CombinatoricsGraphNs104

end PlacedTensorLiouville.MatrixLinearNs370
