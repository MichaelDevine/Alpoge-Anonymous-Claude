module

public import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEq
import Proofs.CombinatoricsGraph.PlacedTensorLiouvilleCombinatoricsGraphIff

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
variable {Γ Δ Θ : Type}

theorem conj {Z Z' : towerBound → Γ} {I : Finset CombinatoricsGraphNs16} (h : DependsOn Z (I : Set CombinatoricsGraphNs16)) (h' : DependsOn Z' (I : Set CombinatoricsGraphNs16))
    (hl : ConvexMeasureNs752 Z Z') : ∃ g : convexMeasureDef_312, Renaming g.1 I ∧ convex_measure_eq_lem_1760 g Z = Z' := by
  obtain ⟨g, hg, e⟩ := convex_measure_eq_lem_6604 I Z Z' (convex_measure_iff_lem_274.1 h) (convex_measure_iff_lem_274.1 h') fun a => by
    have l := hl a
    rw [abs_eq_lem_698 (CombinatoricsGraphNs104.convex_measure_prop_lem_664 h (CombinatoricsGraphNs104.convex_measure_exists_lem_434 Z (· = a))),
      abs_eq_lem_698 (CombinatoricsGraphNs104.convex_measure_prop_lem_664 h' (CombinatoricsGraphNs104.convex_measure_exists_lem_434 Z' (· = a))), convexMeasureDef_588, convexMeasureDef_588, ComplexAnalyticNs196.card_abs_prod_le_lem, ComplexAnalyticNs196.card_abs_prod_le_lem,
      div_left_inj' (Nat.cast_ne_zero.2 Fintype.card_ne_zero), Nat.cast_inj] at l
    unfold IsCardExistsPred84
    convert l
  exact ⟨⟨g, I, hg⟩, hg, funext fun ω => by simpa using (e (g.symm ω)).symm⟩

theorem conj' {Z Z' : towerBound → Γ} (h : Loc Z) (h' : Loc Z') (hl : ConvexMeasureNs752 Z Z') : ∃ g : convexMeasureDef_312, convex_measure_eq_lem_1760 g Z = Z' :=
  let ⟨_, hI, hI'⟩ := CombinatoricsGraphNs104.convex_measure_prop_lem_604 h h'
  (conj hI hI' hl).imp fun _ => And.right

namespace CombinatoricsGraphNs104
theorem combinatorics_graph_eq_lem_380 {Z Y : towerBound → Γ} {Z' Y' : towerBound → Δ} (h : Loc (mvpoly_poly_eq_lem_28 Z Z')) (h' : Loc (mvpoly_poly_eq_lem_28 Y Y'))
    (hl : ConvexMeasureNs752 (mvpoly_poly_eq_lem_28 Z Z') (mvpoly_poly_eq_lem_28 Y Y')) : ∃ g : convexMeasureDef_312, convex_measure_eq_lem_1760 g Z = Y ∧ convex_measure_eq_lem_1760 g Z' = Y' :=
  (conj' h h' hl).imp fun _ e =>
    ⟨funext fun ω => congrArg Prod.fst (congrFun e ω), funext fun ω => congrArg Prod.snd (congrFun e ω)⟩

open Classical in
theorem combinatorics_graph_exists_lem_482 {X : Type} [Fintype X] (f f' : X → Γ) : ∃ (e : Equiv.Perm X) (A : Set Γ),
    ComplexAnalyticNs196.card_abs_prod_le_lem (fun x => f x ≠ f' (e x)) = ComplexAnalyticNs196.card_abs_prod_le_lem (fun x => f x ∈ A) - ComplexAnalyticNs196.card_abs_prod_le_lem fun x => f' x ∈ A := by
  let D : Equiv.Perm X → Finset X := fun e => Finset.univ.filter fun x => f x ≠ f' (e x)
  have mem : ∀ e x, x ∈ D e ↔ f x ≠ f' (e x) := fun e x => by simp [D]
  obtain ⟨e, he⟩ := Finite.exists_min fun e => (D e).card
  have key : ∀ x ∈ D e, ∀ y ∈ D e, f' (e x) ≠ f y := fun x hx y hy eq => by
    refine (he (e * Equiv.swap x y)).not_gt (Finset.card_lt_card ⟨fun z hz => ?_, fun sub => ?_⟩)
    · by_cases hzx : z = x
      · exact hzx ▸ hx
      by_cases hzy : z = y
      · exact hzy ▸ hy
      rwa [mem, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hzx hzy, ← mem] at hz
    · have := sub hy
      rw [mem, Equiv.Perm.mul_apply, Equiv.swap_apply_right] at this
      exact this eq.symm
  refine ⟨e, f '' D e, ?_⟩
  have split : (Finset.univ.filter fun x => f x ∈ f '' D e) =
      D e ∪ Finset.univ.filter fun x => f' (e x) ∈ f '' D e := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter_univ]
    by_cases hx : x ∈ D e
    · exact iff_of_true ⟨x, hx, rfl⟩ (Or.inl hx)
    · rw [or_iff_right hx, not_not.1 ((mem e x).not.1 hx)]
  have lin_indep_submodule_disjoint_exists_lem : Disjoint (D e) (Finset.univ.filter fun x => f' (e x) ∈ f '' D e) :=
    Finset.disjoint_left.2 fun x hx hx' =>
      let ⟨y, hy, eq⟩ := (Finset.mem_filter.1 hx').2
      key x hx y hy eq.symm
  rw [← convex_measure_eq_lem_6474 e fun x => f' x ∈ f '' D e, eq_sub_iff_add_eq]
  unfold ComplexAnalyticNs196.card_abs_prod_le_lem
  rw [← add_div, ← Nat.cast_add]
  congr 2
  convert (Finset.card_union_of_disjoint lin_indep_submodule_disjoint_exists_lem).symm.trans (congrArg Finset.card split.symm)
end CombinatoricsGraphNs104

theorem combinatorics_graph_ne_lem_72 {Z Z' : towerBound → Γ} {I : Finset CombinatoricsGraphNs16} (h : DependsOn Z (I : Set CombinatoricsGraphNs16))
    (h' : DependsOn Z' (I : Set CombinatoricsGraphNs16)) {ε : ℝ}
    (hl : ∀ A : Set Γ, card_abs_prod_le_lem (fun ω => Z ω ∈ A) - card_abs_prod_le_lem (fun ω => Z' ω ∈ A) ≤ ε) :
    ∃ g : convexMeasureDef_312, Renaming g.1 I ∧ card_abs_prod_le_lem (fun ω => convex_measure_eq_lem_1760 g Z ω ≠ Z' ω) ≤ ε := by
  obtain ⟨e, A, he⟩ := CombinatoricsGraphNs104.combinatorics_graph_exists_lem_482 (fun x => Z (extend_2 I x)) fun x => Z' (extend_2 I x)
  obtain ⟨g, hg, act⟩ := combinatorics_graph_eq_of_disjoint_lem_38 I e
  let g' : convexMeasureDef_312 := ⟨g, I, hg⟩
  have dep : DependsOn (fun ω => Z ω ≠ Z' (g ω)) (I : Set CombinatoricsGraphNs16) := fun ω ω' eq =>
    congrArg₂ (· ≠ ·) (h eq) (h' (CombinatoricsGraphNs422.combinatorics_graph_iff_lem_488.1 (hg.2 _ _ (CombinatoricsGraphNs422.combinatorics_graph_iff_lem_488.2 eq))))
  have move : (fun ω => convex_measure_eq_lem_1760 g' Z ω ≠ Z' ω) = convex_measure_eq_lem_1760 g' fun ω => Z ω ≠ Z' (g ω) := funext fun ω => by simp [g']
  refine ⟨g', hg, le_trans (le_of_eq ?_) (hl A)⟩
  rw [move, convex_measure_eq_lem_3330 g' ⟨I, dep⟩, abs_eq_lem_698 dep, abs_eq_lem_698 (CombinatoricsGraphNs104.convex_measure_prop_lem_664 h (CombinatoricsGraphNs104.convex_measure_exists_lem_434 Z (· ∈ A))),
    abs_eq_lem_698 (CombinatoricsGraphNs104.convex_measure_prop_lem_664 h' (CombinatoricsGraphNs104.convex_measure_exists_lem_434 Z' (· ∈ A))), convexMeasureDef_588, convexMeasureDef_588, convexMeasureDef_588, ← he]
  refine congrArg ComplexAnalyticNs196.card_abs_prod_le_lem (funext fun x => ?_)
  have : IsPrimeLePred116 I (g (extend_2 I x)) = e x := (funext (act _)).trans (congrArg e (CombinatoricsGraphNs104.convex_measure_eq_lem_3582 I x))
  rw [← CombinatoricsGraphNs104.convex_measure_eq_lem_7540 h' (g _), this]

theorem combinatorics_graph_eq_lem_4516 [Fintype Γ] {E : towerBound → Γ} {Z : towerBound → Δ} (hE : MatrixLinearNs1134 E) (h : Indep E Z) (e : Δ → Γ ≃ Γ) :
    ∃ g : convexMeasureDef_312, convex_measure_eq_lem_1760 g E = (fun ω => e (Z ω) (E ω)) ∧ convex_measure_eq_lem_1760 g Z = Z :=
  let ⟨hu, hi⟩ := h.wittSubspaceDef_454 hE e
  CombinatoricsGraphNs104.combinatorics_graph_eq_lem_380 (h.1.mvpoly_poly_eq_lem_28 h.2.1) (hi.1.mvpoly_poly_eq_lem_28 hi.2.1) (CombinatoricsGraphNs104.convex_measure_prop_lem_172 h hi (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17486 hE hu) fun _ => rfl)

theorem Renaming.combinatorics_graph_eq_of_disjoint_lem_20 {g : convexMeasureDef_312} {I J : Finset CombinatoricsGraphNs16} (h : Renaming g.1 I) (hd : Disjoint I J) {Z : towerBound → Γ}
    (IsConvexMeasureExistsPred82 : DependsOn Z (J : Set CombinatoricsGraphNs16)) : convex_measure_eq_lem_1760 g Z = Z :=
  funext fun ω => IsConvexMeasureExistsPred82 fun n hn => CombinatoricsGraphNs422.combinatorics_graph_iff_lem_384.1 (h.core_arithmetic_eq_lem_90.1 ω) n (Finset.disjoint_right.1 hd hn)

namespace CombinatoricsGraphNs104
theorem combinatorics_graph_eq_lem_5152 (τ : ℕ → Equiv.Perm ℕ) (ω : towerBound) (n : CombinatoricsGraphNs16) : (convexMeasureDef_264 τ).symm ω n = ω (convexMeasureDef_94 τ n) := rfl

theorem combinatorics_graph_eq_lem_2634 {τ : ℕ → Equiv.Perm ℕ} (inv : ∀ n, convexMeasureDef_94 τ (convexMeasureDef_94 τ n) = n) : (convexMeasureDef_264 τ).symm = convexMeasureDef_264 τ := by
  have : ∀ k m, (τ k).symm m = τ k m := fun k m =>
    (τ k).symm_apply_eq.2 (congrArg Prod.snd (inv (k, m))).symm
  exact Equiv.ext fun ω => funext fun n =>
    congrArg (fun m : ℕ => (show Fin (n.1 + 2) from ω (n.1, m))) (this n.1 n.2).symm

theorem combinatorics_graph_prop_lem_314 {τ : ℕ → Equiv.Perm ℕ} (inv : ∀ n, convexMeasureDef_94 τ (convexMeasureDef_94 τ n) = n) {S : Finset CombinatoricsGraphNs16}
    (fix : ∀ n ∉ S, convexMeasureDef_94 τ n = n) : Renaming (convexMeasureDef_264 τ) S := by
  rw [← combinatorics_graph_eq_lem_2634 inv]
  refine ⟨fun ω => CombinatoricsGraphNs422.combinatorics_graph_iff_lem_384.2 fun n hn => ?_, fun ω ω' e => CombinatoricsGraphNs422.combinatorics_graph_iff_lem_488.2 fun n hn => ?_⟩
  · exact congrArg (fun m : ℕ => (show Fin (n.1 + 2) from ω (n.1, m))) (congrArg Prod.snd (fix n hn))
  · refine CombinatoricsGraphNs422.combinatorics_graph_iff_lem_488.1 e (convexMeasureDef_94 τ n) (by_contra fun hn' => hn' ?_)
    rwa [← fix _ hn', inv]
end CombinatoricsGraphNs104

theorem CombinatoricsGraphNs702.renaming {g : convexMeasureDef_312} {I I' : Finset CombinatoricsGraphNs16} (h : CombinatoricsGraphNs702 g I I') : Renaming g.1 (I ∪ I') ∧ g * g = 1 := by
  obtain ⟨τ, hg, inv, -, fix⟩ := h
  refine ⟨hg ▸ CombinatoricsGraphNs104.combinatorics_graph_prop_lem_314 inv fun n hn => ?_, Subtype.ext (Equiv.ext fun ω => ?_)⟩
  · rw [Finset.mem_union, not_or] at hn
    exact fix n hn.1 hn.2
  · change g.1 (g.1 ω) = ω
    rw [hg]
    nth_rw 1 [← CombinatoricsGraphNs104.combinatorics_graph_eq_lem_2634 inv]
    exact (convexMeasureDef_264 τ).symm_apply_apply ω

theorem disjoint_exists_lem_6 (I J : Finset CombinatoricsGraphNs16) : ∃ (g : convexMeasureDef_312) (I' : Finset CombinatoricsGraphNs16), Disjoint I' (I ∪ J) ∧ CombinatoricsGraphNs702 g I I' := by
  obtain ⟨σ, size, sq, lin_indep_submodule_disjoint_exists_lem, fix⟩ := disjoint_eq_lem_2 I J
  have inv : ∀ n, σ (σ n) = n := fun n => congrArg (fun p : Equiv.Perm CombinatoricsGraphNs16 => p n) sq
  have pair : ∀ n : CombinatoricsGraphNs16, ((n.1, (σ n).2) : CombinatoricsGraphNs16) = σ n := fun n => Prod.ext (size n).symm rfl
  let τ : ℕ → Equiv.Perm ℕ := fun k => Function.Involutive.toPerm (fun m => (σ (k, m)).2) fun m =>
    (congrArg (fun n => (σ n).2) (pair (k, m))).trans (congrArg Prod.snd (inv (k, m)))
  have hτ : convexMeasureDef_94 τ = σ := funext pair
  have inv' : ∀ n, convexMeasureDef_94 τ (convexMeasureDef_94 τ n) = n := hτ ▸ inv
  refine ⟨⟨convexMeasureDef_264 τ, _, CombinatoricsGraphNs104.combinatorics_graph_prop_lem_314 inv' (hτ ▸ fix)⟩, I.image σ, Finset.union_comm J I ▸ lin_indep_submodule_disjoint_exists_lem,
    τ, rfl, inv', by rw [hτ], fun n hn hn' => ?_⟩
  rw [hτ]
  exact fix n fun h => (Finset.mem_union.1 h).elim hn hn'

theorem CombinatoricsGraphNs702.combinatorics_graph_prop_of_disjoint_lem {g : convexMeasureDef_312} {I I' J : Finset CombinatoricsGraphNs16} (h : CombinatoricsGraphNs702 g I I') (matrix_eq_zero_lem_168 : Disjoint J (I ∪ I')) {Z : towerBound → Γ}
    (IsConvexMeasureExistsPred82 : DependsOn Z ((J ∪ I : Finset CombinatoricsGraphNs16) : Set CombinatoricsGraphNs16)) :
    DependsOn (convex_measure_eq_lem_1760 g Z) ((J ∪ I' : Finset CombinatoricsGraphNs16) : Set CombinatoricsGraphNs16) := by
  obtain ⟨τ, hg, -, image, fix⟩ := h
  intro ω ω' e
  refine IsConvexMeasureExistsPred82 fun n hn => ?_
  rw [hg, CombinatoricsGraphNs104.combinatorics_graph_eq_lem_5152, CombinatoricsGraphNs104.combinatorics_graph_eq_lem_5152]
  refine e (convexMeasureDef_94 τ n) (Finset.mem_union.2 ((Finset.mem_union.1 hn).imp (fun hn => ?_) fun hn => ?_))
  · have := Finset.disjoint_left.1 matrix_eq_zero_lem_168 hn
    rw [Finset.mem_union, not_or] at this
    rwa [fix n this.1 this.2]
  · exact image ▸ Finset.mem_image_of_mem _ hn

namespace CombinatoricsGraphNs104
theorem disjoint_exists_lem_28 {Z : towerBound → Γ} (h : Loc Z) (J : Finset CombinatoricsGraphNs16) :
    ∃ (g : convexMeasureDef_312) (I' : Finset CombinatoricsGraphNs16), Disjoint J I' ∧ DependsOn (convex_measure_eq_lem_1760 g Z) (I' : Set CombinatoricsGraphNs16) := by
  obtain ⟨I, hI⟩ := h
  obtain ⟨g, I', hd, hg⟩ := disjoint_exists_lem_6 I J
  refine ⟨g, I', (hd.mono_right Finset.subset_union_right).symm, ?_⟩
  simpa using hg.combinatorics_graph_prop_of_disjoint_lem (J := ∅) (Finset.disjoint_empty_left _) (Z := Z) (by simpa using hI)
end CombinatoricsGraphNs104

theorem CombinatoricsGraphNs454.disjoint_exists_lem_48 {σ : Type} [Fintype σ] {Γ : σ → Type} {Z : ∀ α, towerBound → Γ α} (h : CombinatoricsGraphNs454 Z) :
    ∃ (g : convexMeasureDef_312) (I : σ → Finset CombinatoricsGraphNs16), Pairwise (fun α β => Disjoint (I α) (I β)) ∧
      ∀ α, DependsOn (convex_measure_eq_lem_1760 g (Z α)) (I α : Set CombinatoricsGraphNs16) := by
  obtain ⟨I, hI⟩ := Loc.coreArithmeticDef_34 h.1
  let c : σ → ℕ := fun α => Fintype.equivFin σ α
  have inj : Function.Injective c := Fin.val_injective.comp (Fintype.equivFin σ).injective
  choose k coreArithmeticDef_826 _ _ using fun α => convex_measure_eq_lem_6410 (c α) I
  have lin_indep_submodule_disjoint_exists_lem : Pairwise fun α β => Disjoint (I.image (CombinatoricsGraphNs16.IsCoreArithmeticEqPred10 (c α))) (I.image (CombinatoricsGraphNs16.IsCoreArithmeticEqPred10 (c β))) := fun α β ne =>
    Finset.disjoint_left.2 fun n hn hn' => by
      obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hn
      obtain ⟨m', -, e⟩ := Finset.mem_image.1 hn'
      exact ne (inj (CombinatoricsGraphNs16.matrix_linear_iff_lem_848 e).1).symm
  have dep : ∀ α, DependsOn (convex_measure_eq_lem_1760 (k α) (Z α)) (I.image (CombinatoricsGraphNs16.IsCoreArithmeticEqPred10 (c α)) : Finset CombinatoricsGraphNs16) := fun α => by
    rw [convex_measure_iff_lem_274, ConvexMeasureNs106.ArtinGaloisNs2186, ← coreArithmeticDef_826 α, convex_measure_eq_lem_5010, ConvexMeasureNs106.convex_measure_iff_lem_210]
    exact convex_measure_iff_lem_274.1 fun _ _ e => congrFun (hI e) α
  have ind := CombinatoricsGraphNs104.convex_measure_prop_of_disjoint_lem_26 dep lin_indep_submodule_disjoint_exists_lem
  obtain ⟨g, hg⟩ := conj' (Loc.coreArithmeticDef_34 h.1) (Loc.coreArithmeticDef_34 ind.1) fun a => by
    simp only [funext_iff]
    rw [h.2, ind.2]
    exact Finset.prod_congr rfl fun α _ => (CombinatoricsGraphNs104.convex_measure_eq_lem_6550 (h.1 α) (k α) (a α)).symm
  refine ⟨g, _, lin_indep_submodule_disjoint_exists_lem, fun α => ?_⟩
  have : convex_measure_eq_lem_1760 g (Z α) = convex_measure_eq_lem_1760 (k α) (Z α) := funext fun ω => congrFun (congrFun hg ω) α
  exact this ▸ dep α

end PlacedTensorLiouville.MatrixLinearNs370
