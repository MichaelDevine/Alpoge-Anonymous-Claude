module

public import Proofs.CoreArithmetic.CoreArithmeticUnitPart44

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs72
open CombinatoricsGraphNs104

variable {Γ Δ Θ : Type}

theorem convex_measure_le_lem_3616 (A : towerBound → Prop) : 0 ≤ card_abs_prod_le_lem A := CombinatoricsGraphNs104.convex_measure_le_lem_3616 A
theorem convex_measure_le_lem_142 (A : towerBound → Prop) : card_abs_prod_le_lem A ≤ 1 := CombinatoricsGraphNs104.convex_measure_le_lem_142 A
theorem convex_measure_iff_lem_124 {A B : towerBound → Prop} (h : ∀ ω, A ω → B ω) : card_abs_prod_le_lem A ≤ card_abs_prod_le_lem B :=
  measureReal_mono fun ω => h ω
theorem convex_measure_eq_zero_lem_322 {A B : towerBound → Prop} (h : ∀ ω, A ω ↔ B ω) : card_abs_prod_le_lem A = card_abs_prod_le_lem B := CombinatoricsGraphNs104.convex_measure_eq_zero_lem_322 h
theorem abs_eq_zero_lem_78 {A : towerBound → Prop} (h : ∀ ω, ¬A ω) : card_abs_prod_le_lem A = 0 := convex_measure_eq_zero_lem_50 h
theorem convex_measure_le_lem_2948 : card_abs_prod_le_lem (fun _ => True) = 1 := convex_measure_eq_lem_1278 fun _ => trivial
theorem convex_measure_le_lem_1426 {A B : towerBound → Prop} {τ : ℝ} (hB : card_abs_prod_le_lem (fun ω => ¬B ω) ≤ τ) (h : ∀ ω, B ω → A ω) :
    card_abs_prod_le_lem (fun ω => ¬A ω) ≤ τ :=
  (convex_measure_iff_lem_124 fun ω hA hB => hA (h ω hB)).trans hB
theorem convex_measure_le_lem_1206 {A B C : towerBound → Prop} (h : ∀ ω, ¬B ω → ¬C ω → ¬A ω) : card_abs_prod_le_lem A ≤ card_abs_prod_le_lem B + card_abs_prod_le_lem C :=
  (convex_measure_iff_lem_124 (B := fun ω => B ω ∨ C ω) fun ω hA =>
    not_not.1 fun hn => h ω (hn ∘ Or.inl) (hn ∘ Or.inr) hA).trans (measureReal_union_le _ _)
theorem convex_measure_ne_lem_24 (Z Z' : towerBound → Γ) (P : Γ → Prop) :
    card_abs_prod_le_lem (fun ω => P (Z ω)) ≤ card_abs_prod_le_lem (fun ω => P (Z' ω)) + card_abs_prod_le_lem fun ω => Z ω ≠ Z' ω :=
  convex_measure_le_lem_1206 fun ω h₁ h₂ h₃ => h₁ (by rwa [← not_not.1 h₂])
theorem abs_ne_lem_44 (Z Z' : towerBound → Γ) (P : Γ → Prop) :
    |card_abs_prod_le_lem (fun ω => P (Z ω)) - card_abs_prod_le_lem fun ω => P (Z' ω)| ≤ card_abs_prod_le_lem fun ω => Z ω ≠ Z' ω := by
  have h₁ := convex_measure_ne_lem_24 Z Z' P
  have h₂ := convex_measure_ne_lem_24 Z' Z P
  rw [convex_measure_eq_zero_lem_322 (B := fun ω => Z ω ≠ Z' ω) fun _ => ne_comm] at h₂
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩

theorem convex_measure_eq_lem_6678 {Z : towerBound → Γ} {Z' : towerBound → Δ} (h : Loc Z) (h' : Loc Z') (f : Γ → Δ → Θ) :
    Loc fun ω => f (Z ω) (Z' ω) := (h.mvpoly_poly_eq_lem_28 h').comp fun c => f c.1 c.2
theorem measurable_abs_eq_lem_2 (c : Γ) : Loc fun _ : towerBound => c := ⟨∅, fun _ _ _ => rfl⟩
theorem measurable_abs_eq_lem_6 {A : towerBound → Prop} (h : Loc A) : MeasurableSet {ω | A ω} :=
  CombinatoricsGraphNs104.measurable_abs_eq_lem_6 h
theorem convex_measure_eq_lem_2982 (A : towerBound → Prop) {B : towerBound → Prop} (hB : Loc B) :
    card_abs_prod_le_lem A = card_abs_prod_le_lem (fun ω => A ω ∧ B ω) + card_abs_prod_le_lem fun ω => A ω ∧ ¬B ω :=
  (measureReal_inter_add_sdiff (s := {ω | A ω}) (measurable_abs_eq_lem_6 hB)).symm
theorem sum_mem_lem_1402 {A : towerBound → Prop} {W : towerBound → Γ} (hA : Loc A) (hW : Loc W) {s : Finset Γ}
    (hs : ∀ ω, W ω ∈ s) : card_abs_prod_le_lem A = ∑ w ∈ s, card_abs_prod_le_lem fun ω => A ω ∧ W ω = w :=
  (sum_mem_lem_576 hW hA fun ω _ => hs ω).symm.trans
    (Finset.sum_congr rfl fun _ _ => convex_measure_eq_zero_lem_322 fun _ => and_comm)
theorem CoreArithmeticStruct82 {Z : towerBound → Γ} {Z' : towerBound → Δ} (h : Loc Z) (h' : Loc Z') :
    ∃ I : Finset CombinatoricsGraphNs16, DependsOn Z (I : Set CombinatoricsGraphNs16) ∧ DependsOn Z' (I : Set CombinatoricsGraphNs16) :=
  convex_measure_prop_lem_604 h h'

theorem convex_measure_eq_lem_6748 {Z : towerBound → Γ} (h : Loc Z) : Indep Z fun _ => () := by
  refine ⟨h, measurable_abs_eq_lem_2 (), fun c z => ?_⟩
  rw [convex_measure_eq_lem_1278 (A := fun _ => () = z) fun _ => Subsingleton.elim _ _, mul_one]
  exact convex_measure_eq_zero_lem_322 fun _ => and_iff_left (Subsingleton.elim _ _)
theorem convex_measure_eq_lem_6492 {Z : towerBound → Γ} {Z' : towerBound → Δ} {Y : towerBound → Θ} (h : Indep Z Z') (hY : IsConvexMeasureEqPred184 Y Z) :
    Indep Y Z' := h.mono hY (core_arithmetic_eq_lem_17244 Z')
theorem convex_measure_eq_lem_5114 {Z : towerBound → Γ} {Z' : towerBound → Δ} {Y : towerBound → Θ} (h : Indep Z Z') (hY : IsConvexMeasureEqPred184 Y Z') :
    Indep Z Y := h.mono (core_arithmetic_eq_lem_17244 Z) hY
theorem convex_measure_eq_lem_6438 {Z : towerBound → Γ} {Z' : towerBound → Δ} (h : Indep Z Z') (P : Γ → Prop) (z : Δ) :
    card_abs_prod_le_lem (fun ω => P (Z ω) ∧ Z' ω = z) = card_abs_prod_le_lem (fun ω => P (Z ω)) * card_abs_prod_le_lem fun ω => Z' ω = z :=
  convex_measure_eq_lem_6808 h P (· = z)
theorem convex_measure_eq_lem_6512 [Fintype Γ] {E : towerBound → Γ} {Z : towerBound → Δ} (hE : MatrixLinearNs1134 E) (h : Indep E Z)
    (P : Δ → Γ → Prop) : card_abs_prod_le_lem (fun ω => P (Z ω) (E ω)) = 𝔼 c, card_abs_prod_le_lem fun ω => P (Z ω) c := by
  rw [sum_mem_lem_1402 (convex_measure_eq_lem_6678 h.2.1 hE.1 P) hE.1 (s := Finset.univ) fun _ => Finset.mem_univ _,
    Finset.expect_eq_sum_div_card, Finset.card_univ, Finset.sum_div]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [convex_measure_eq_zero_lem_322 (A := fun ω => P (Z ω) (E ω) ∧ E ω = c) (B := fun ω => P (Z ω) c ∧ E ω = c)
    fun ω => and_congr_left fun e => by rw [e], convex_measure_eq_lem_6438 h.symm (fun z => P z c) c, hE.2 c,
    mul_one_div]
open Classical in
theorem convex_measure_eq_lem_3454 [Fintype Γ] {E : towerBound → Γ} (hE : MatrixLinearNs1134 E) (P : Γ → Prop) :
    card_abs_prod_le_lem (fun ω => P (E ω)) = 𝔼 c, if P c then (1 : ℝ) else 0 := by
  rw [convex_measure_eq_lem_6512 hE (convex_measure_eq_lem_6748 hE.1) fun _ c => P c]
  refine Finset.expect_congr rfl fun c _ => ?_
  split_ifs with hc; exacts [convex_measure_eq_lem_1278 fun _ => hc, convex_measure_eq_zero_lem_50 fun _ => hc]
open Classical in
theorem card_le_lem_1186 [Fintype Γ] {E : towerBound → Γ} {Z : towerBound → Δ} (hE : MatrixLinearNs1134 E) (h : Indep E Z)
    (P : Δ → Γ → Prop) {m : ℝ} (hm : ∀ ω, ((Finset.univ.filter (P (Z ω))).card : ℝ) ≤ m) :
    card_abs_prod_le_lem (fun ω => P (Z ω) (E ω)) ≤ m / Fintype.card Γ := by
  obtain ⟨s, hs⟩ := sum_mem_lem_1314 h.2.1
  set t := s.filter fun z => ∃ ω, Z ω = z
  have ht : ∀ ω, Z ω ∈ t := fun ω => Finset.mem_filter.2 ⟨hs ω, ω, rfl⟩
  rw [convex_measure_eq_lem_6512 hE h, Finset.expect_eq_sum_div_card, Finset.card_univ]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [Finset.sum_congr rfl fun c _ => (combinatorics_graph_eq_lem_4750 h.2.1 (fun z => P z c) ht).trans
    (Finset.sum_filter _ _), Finset.sum_comm]
  refine (Finset.sum_le_sum (g := fun z => m * card_abs_prod_le_lem fun ω => Z ω = z) fun z hz => ?_).trans_eq
    (by rw [← Finset.mul_sum, sum_mem_lem_1544 h.2.1 ht, mul_one])
  obtain ⟨ω, rfl⟩ := (Finset.mem_filter.1 hz).2
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (hm ω) (convex_measure_le_lem_3616 _)

open Classical in
private theorem convex_measure_exists_lem_376 {X : Type} [Fintype X] (k : X → Δ) (f f' : X → Γ) :
    ∃ (e : Equiv.Perm X) (A : Set (Δ × Γ)), (∀ x, k (e x) = k x) ∧
      ComplexAnalyticNs196.card_abs_prod_le_lem (fun x => f x ≠ f' (e x)) =
        ComplexAnalyticNs196.card_abs_prod_le_lem (fun x => (k x, f' x) ∈ A) - ComplexAnalyticNs196.card_abs_prod_le_lem fun x => (k x, f x) ∈ A := by
  let D (e : Equiv.Perm X) := Finset.univ.filter fun x => f x ≠ f' (e x)
  have mem : ∀ e x, x ∈ D e ↔ f x ≠ f' (e x) := fun e x => by simp [D]
  have : Nonempty {e : Equiv.Perm X // ∀ x, k (e x) = k x} := ⟨⟨1, fun _ => rfl⟩⟩
  obtain ⟨⟨e, ke⟩, he⟩ := Finite.exists_min fun e : {e : Equiv.Perm X // ∀ x, k (e x) = k x} =>
    (D e.1).card
  have key : ∀ x ∈ D e, ∀ y ∈ D e, k x = k y → f' (e x) ≠ f y := fun x hx y hy hk eq => by
    refine (he ⟨e * Equiv.swap x y, fun z => ?_⟩).not_gt
      (Finset.card_lt_card ⟨fun z hz => ?_, fun sub => (mem _ y).1 (sub hy) ?_⟩)
    · rw [Equiv.Perm.mul_apply, ke, Equiv.swap_apply_def]
      split_ifs with h₁ h₂ <;> [simp [h₁, hk]; simp [h₂, hk]; rfl]
    · rcases eq_or_ne z x with rfl | hzx
      · exact hx
      rcases eq_or_ne z y with rfl | hzy
      · exact hy
      rwa [mem, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hzx hzy, ← mem] at hz
    · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_right, eq]
  let A : Set (Δ × Γ) := (fun x => (k x, f' (e x))) '' (D e : Set X)
  have split : (Finset.univ.filter fun x => (k (e x), f' (e x)) ∈ A) =
      D e ∪ Finset.univ.filter fun x => (k x, f x) ∈ A := by
    ext x; simp only [Finset.mem_union, Finset.mem_filter_univ, ke]
    by_cases hx : x ∈ D e
    · exact iff_of_true ⟨x, hx, rfl⟩ (Or.inl hx)
    · rw [or_iff_right hx, not_not.1 ((mem e x).not.1 hx)]
  have lin_indep_submodule_disjoint_exists_lem : Disjoint (D e) (Finset.univ.filter fun x => (k x, f x) ∈ A) :=
    Finset.disjoint_left.2 fun x hx hx' =>
      let ⟨y, hy, eq⟩ := (Finset.mem_filter.1 hx').2
      key y hy x hx (congrArg Prod.fst eq) (congrArg Prod.snd eq)
  refine ⟨e, A, ke, ?_⟩
  rw [← convex_measure_eq_lem_6474 e fun x => (k x, f' x) ∈ A, eq_sub_iff_add_eq]
  unfold ComplexAnalyticNs196.card_abs_prod_le_lem
  rw [← add_div, ← Nat.cast_add]; congr 2
  convert (Finset.card_union_of_disjoint lin_indep_submodule_disjoint_exists_lem).symm.trans (congrArg Finset.card split.symm)
open Classical in
theorem convex_measure_ne_lem_110 {Z : towerBound → Δ} {V V' : towerBound → Γ} (IsConvexMeasureExistsPred82 : Loc Z) (hV : Loc V) (hV' : Loc V') {τ : ℝ}
    (h : ∀ A : Set (Δ × Γ), card_abs_prod_le_lem (fun ω => (Z ω, V ω) ∈ A) - card_abs_prod_le_lem (fun ω => (Z ω, V' ω) ∈ A) ≤ τ) :
    ∃ k : convexMeasureDef_312, convex_measure_eq_lem_1760 k Z = Z ∧ card_abs_prod_le_lem (fun ω => convex_measure_eq_lem_1760 k V' ω ≠ V ω) ≤ τ := by
  obtain ⟨I, hI⟩ := IsConvexMeasureExistsPred82.mvpoly_poly_eq_lem_28 (hV.mvpoly_poly_eq_lem_28 hV')
  have derivDef_74 : DependsOn Z (I : Set CombinatoricsGraphNs16) := fun _ _ e => congrArg Prod.fst (hI e)
  have IsMvpolyPolyDerivEqPred2 : DependsOn V (I : Set CombinatoricsGraphNs16) := fun _ _ e => congrArg (·.2.1) (hI e)
  have h_step_hyp_52136 : DependsOn V' (I : Set CombinatoricsGraphNs16) := fun _ _ e => congrArg (·.2.2) (hI e)
  obtain ⟨e, A, ke, he⟩ := convex_measure_exists_lem_376 (fun x => Z (extend_2 I x)) (fun x => V' (extend_2 I x))
    fun x => V (extend_2 I x)
  obtain ⟨g, hg, act⟩ := combinatorics_graph_eq_of_disjoint_lem_38 I e
  let k : convexMeasureDef_312 := ⟨g, I, hg⟩
  have tg : ∀ ω, IsPrimeLePred116 I (g ω) = e (IsPrimeLePred116 I ω) := fun ω => funext (act ω)
  have keep : ∀ ω, Z (g ω) = Z ω := fun ω => by rw [← convex_measure_eq_lem_7540 derivDef_74 (g ω), tg, ke, convex_measure_eq_lem_7540 derivDef_74]
  have dep : DependsOn (fun ω => V' ω ≠ V (g ω)) (I : Set CombinatoricsGraphNs16) := fun ω ω' eq => by
    have : IsPrimeLePred116 I ω = IsPrimeLePred116 I ω' := funext fun n => eq n n.2
    show (V' ω ≠ V (g ω)) = (V' ω' ≠ V (g ω'))
    rw [h_step_hyp_52136 eq, ← convex_measure_eq_lem_7540 IsMvpolyPolyDerivEqPred2 (g ω), ← convex_measure_eq_lem_7540 IsMvpolyPolyDerivEqPred2 (g ω'), tg, tg, this]
  have dA : ∀ W : towerBound → Γ, DependsOn W (I : Set CombinatoricsGraphNs16) →
      DependsOn (fun ω => (Z ω, W ω) ∈ A) (I : Set CombinatoricsGraphNs16) :=
    fun W matrixLinearDef_622 _ _ e => congrArg (· ∈ A) (Prod.ext (derivDef_74 e) (matrixLinearDef_622 e))
  refine ⟨k, funext fun ω => by simpa [k] using (keep (g.symm ω)).symm, ?_⟩
  have eq : (fun ω => convex_measure_eq_lem_1760 k V' ω ≠ V ω) = convex_measure_eq_lem_1760 k fun ω => V' ω ≠ V (g ω) :=
    funext fun ω => by simp [k]
  refine le_trans (le_of_eq ?_) (h A)
  rw [eq, convex_measure_eq_lem_3330 k ⟨I, dep⟩, abs_eq_lem_698 dep, abs_eq_lem_698 (dA V IsMvpolyPolyDerivEqPred2), abs_eq_lem_698 (dA V' h_step_hyp_52136), convexMeasureDef_588,
    convexMeasureDef_588, convexMeasureDef_588, ← he]
  exact congrArg ComplexAnalyticNs196.card_abs_prod_le_lem (funext fun x => by rw [← convex_measure_eq_lem_7540 IsMvpolyPolyDerivEqPred2 (g _), tg, convex_measure_eq_lem_3582])
theorem convex_measure_ne_lem_80 [Fintype Γ] [Nonempty Γ] {Z : towerBound → Δ} {V : towerBound → Γ} (IsConvexMeasureExistsPred82 : Loc Z) (hV : Loc V)
    {τ : ℝ} (h : ∀ A : Set (Δ × Γ),
      card_abs_prod_le_lem (fun ω => (Z ω, V ω) ∈ A) ≤ (𝔼 c : Γ, card_abs_prod_le_lem fun ω => (Z ω, c) ∈ A) + τ) :
    ∃ E : towerBound → Γ, MatrixLinearNs1134 E ∧ Indep E Z ∧ card_abs_prod_le_lem (fun ω => E ω ≠ V ω) ≤ τ := by
  obtain ⟨E₀, u₀, i₀⟩ := sum_eq_zero_of_submodule_card_lem Γ IsConvexMeasureExistsPred82
  obtain ⟨k, hk, hτ⟩ := convex_measure_ne_lem_110 IsConvexMeasureExistsPred82 hV u₀.1 (V' := E₀) (τ := τ) fun A => by
    rw [convex_measure_eq_lem_6512 u₀ i₀ fun z c => (z, c) ∈ A]; linarith [h A]
  exact ⟨convex_measure_eq_lem_1760 k E₀, u₀.convex_measure_eq_lem_1760 k, hk ▸ i₀.convex_measure_eq_lem_1760 k, hτ⟩
theorem convex_measure_ne_lem_104 [Fintype Γ] [Nonempty Γ] {L L' : towerBound → Δ} {V E : towerBound → Γ} (hL : Loc L)
    (hV : Loc V) (hE : MatrixLinearNs1134 E) (hi : Indep E L') : ∃ E' : towerBound → Γ, MatrixLinearNs1134 E' ∧ Indep E' L ∧
      card_abs_prod_le_lem (fun ω => E' ω ≠ V ω) ≤ card_abs_prod_le_lem (fun ω => E ω ≠ V ω) + 2 * card_abs_prod_le_lem fun ω => L ω ≠ L' ω := by
  refine convex_measure_ne_lem_80 hL hV fun A => ?_
  have h₁ := convex_measure_ne_lem_24 (fun ω => (L ω, V ω)) (fun ω => (L' ω, E ω)) (· ∈ A)
  have h₂ := convex_measure_le_lem_1206 (A := fun ω => (L ω, V ω) ≠ (L' ω, E ω)) (B := fun ω => L ω ≠ L' ω)
    (C := fun ω => E ω ≠ V ω) fun ω h₁ h₂ h => h (by rw [not_not.1 h₁, not_not.1 h₂])
  have h₃ : card_abs_prod_le_lem (fun ω => (L' ω, E ω) ∈ A) ≤
      (𝔼 c : Γ, card_abs_prod_le_lem fun ω => (L ω, c) ∈ A) + card_abs_prod_le_lem fun ω => L ω ≠ L' ω := by
    rw [convex_measure_eq_lem_6512 hE hi fun z c => (z, c) ∈ A, ← Fintype.expect_const (ι := Γ)
      (card_abs_prod_le_lem fun ω => L ω ≠ L' ω), ← Finset.expect_add_distrib]
    exact Finset.expect_le_expect fun c _ => (convex_measure_ne_lem_24 L' L fun z => (z, c) ∈ A).trans_eq
      (by rw [convex_measure_eq_zero_lem_322 (A := fun ω => L' ω ≠ L ω) (B := fun ω => L ω ≠ L' ω) fun _ => ne_comm])
  linarith
theorem disjoint_exists_lem_30 [Fintype Γ] {Z : towerBound → Δ} {V E₀ : towerBound → Γ} (hV : Loc V) (h₀ : MatrixLinearNs1134 E₀)
    (hi : Indep E₀ Z) (I : Finset CombinatoricsGraphNs16) :
    ∃ (E : towerBound → Γ) (U : Finset CombinatoricsGraphNs16), Disjoint I U ∧ MatrixLinearNs1134 E ∧ Indep E Z ∧
      card_abs_prod_le_lem (fun ω => E ω ≠ V ω) ≤ card_abs_prod_le_lem (fun ω => E₀ ω ≠ V ω) ∧ IsConvexMeasureEqPred184 E (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 Z V) (IsPrimeLePred116 U)) := by
  have hP : Loc (mvpoly_poly_eq_lem_28 Z V) := hi.2.1.mvpoly_poly_eq_lem_28 hV
  obtain ⟨K, hK⟩ := id hP
  have cond : ConvexMeasureNs2060 (mvpoly_poly_eq_lem_28 Z V) E₀ (mvpoly_poly_eq_lem_28 Z V) := ⟨hP, h₀.1, hP, fun c z e => by
    by_cases hce : c = e
    · subst hce; rw [mul_comm]; congr 1 <;> exact convex_measure_eq_zero_lem_322 fun _ => by tauto
    · rw [abs_eq_zero_lem_78 (A := fun ω => mvpoly_poly_eq_lem_28 Z V ω = c ∧ E₀ ω = z ∧ mvpoly_poly_eq_lem_28 Z V ω = e)
        fun ω h => hce (h.1.symm.trans h.2.2), zero_mul,
        abs_eq_zero_lem_78 (A := fun ω => mvpoly_poly_eq_lem_28 Z V ω = c ∧ mvpoly_poly_eq_lem_28 Z V ω = e)
          fun ω h => hce (h.1.symm.trans h.2), zero_mul]⟩
  obtain ⟨g, U, hd, hg, hf⟩ := cond.convex_measure_eq_lem_6604 (core_arithmetic_eq_lem_17244 _)
    (hK.mono (Finset.coe_subset.2 (Finset.subset_union_left (s₂ := I))))
  have h_lt_hyp_1028 : convex_measure_eq_lem_1760 g Z = Z := funext fun ω => congrArg Prod.fst (congrFun hg ω)
  have hgV : convex_measure_eq_lem_1760 g V = V := funext fun ω => congrArg Prod.snd (congrFun hg ω)
  refine ⟨convex_measure_eq_lem_1760 g E₀, U, Finset.disjoint_of_subset_left Finset.subset_union_right hd, h₀.convex_measure_eq_lem_1760 g,
    h_lt_hyp_1028 ▸ hi.convex_measure_eq_lem_1760 g, le_of_eq ?_, hf⟩
  conv_lhs => rw [← hgV]
  exact convex_measure_eq_lem_3330 g (convex_measure_eq_lem_6678 h₀.1 hV (· ≠ ·))

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs72
