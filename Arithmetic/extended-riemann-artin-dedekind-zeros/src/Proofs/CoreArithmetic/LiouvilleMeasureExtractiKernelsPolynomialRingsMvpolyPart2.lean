module

public import Proofs.CombinatoricsGraph.LiouvilleMeasureExtractiCombinatoricsGraphNs60Part2

@[expose] public section

open Finset
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction

open Classical in
def polynomial_rings_prop_of_mvpoly_poly_lem_412 (p : Prop) : ℚ := if p then 1 else 0

theorem core_arithmetic_eq_zero_lem_854 {p : Prop} (h : p) : polynomial_rings_prop_of_mvpoly_poly_lem_412 p = 1 := by simp [polynomial_rings_prop_of_mvpoly_poly_lem_412, h]
theorem core_arithmetic_iff_lem_722 {p : Prop} (h : ¬p) : polynomial_rings_prop_of_mvpoly_poly_lem_412 p = 0 := by simp [polynomial_rings_prop_of_mvpoly_poly_lem_412, h]
theorem core_arithmetic_iff_lem_216 {p : Prop} : polynomial_rings_prop_of_mvpoly_poly_lem_412 p ≠ 0 ↔ p := by
  by_cases h : p <;> simp [polynomial_rings_prop_of_mvpoly_poly_lem_412, h]
theorem core_arithmetic_lt_lem_154 {p : Prop} {_ : Decidable p} (c : ℚ) :
    (if p then c else 0) = polynomial_rings_prop_of_mvpoly_poly_lem_412 p * c := by
  by_cases h : p <;> simp [polynomial_rings_prop_of_mvpoly_poly_lem_412, h]
theorem prod_lt_lem_8 (p q : Prop) : polynomial_rings_prop_of_mvpoly_poly_lem_412 (p ∧ q) = polynomial_rings_prop_of_mvpoly_poly_lem_412 p * polynomial_rings_prop_of_mvpoly_poly_lem_412 q := by
  by_cases hp : p <;> by_cases hq : q <;> simp [polynomial_rings_prop_of_mvpoly_poly_lem_412, hp, hq]
theorem sum_prod_eq_lem_20 {J : Type} [Fintype J] (p : J → Prop) : polynomial_rings_prop_of_mvpoly_poly_lem_412 (∀ j, p j) = ∏ j, polynomial_rings_prop_of_mvpoly_poly_lem_412 (p j) := by
  by_cases h : ∀ j, p j
  · simp [core_arithmetic_eq_zero_lem_854 h, core_arithmetic_eq_zero_lem_854 (h _)]
  · obtain ⟨j, hj⟩ := not_forall.1 h
    rw [core_arithmetic_iff_lem_722 h, Finset.prod_eq_zero (mem_univ j) (core_arithmetic_iff_lem_722 hj)]
theorem sum_eq_lem_94 {J : Type} {_ : Fintype J} (a : J) (f : J → ℚ) :
    ∑ j, polynomial_rings_prop_of_mvpoly_poly_lem_412 (j = a) * f j = f a := by
  rw [Finset.sum_eq_single a (fun j _ hj => by rw [core_arithmetic_iff_lem_722 hj, zero_mul]) (by simp),
    core_arithmetic_eq_zero_lem_854 rfl, one_mul]
theorem sum_eq_lem_2386 {J : Type} {_ : Fintype J} (a : J) (f : J → ℚ) :
    ∑ j, polynomial_rings_prop_of_mvpoly_poly_lem_412 (a = j) * f j = f a := by
  rw [Finset.sum_eq_single a (fun j _ hj => by rw [core_arithmetic_iff_lem_722 (Ne.symm hj), zero_mul]) (by simp),
    core_arithmetic_eq_zero_lem_854 rfl, one_mul]

section kernels
variable {V V' W W' C : Type} {X : V → Type} {X' : V' → Type} {Y : W → Type} {Y' : W' → Type}
  {y : V → EuclideanPlaneR2} {y' : V' → EuclideanPlaneR2}

def CoreArithmeticClosureNs2 (y : V → EuclideanPlaneR2) (y' : V' → EuclideanPlaneR2) (z : EuclideanPlaneR2) (K : (∀ v, X v) → (∀ v, X' v) → C) : Prop :=
  ∀ x₁ x₂ x₁' x₂', (∀ v, y v = z → x₁ v = x₂ v) → (∀ v, y' v = z → x₁' v = x₂' v) →
    K x₁ x₁' = K x₂ x₂'

def IsCoreArithmeticPropPred24 (X : V → Type) (X' : V' → Type) (y : V → EuclideanPlaneR2) (y' : V' → EuclideanPlaneR2) :
    Submonoid ((∀ v, X v) → (∀ v, X' v) → ℚ) := Submonoid.closure {K | ∃ z, CoreArithmeticClosureNs2 y y' z K}

theorem CoreArithmeticClosureNs2.convex_measure_mem_lem_12 {z : EuclideanPlaneR2} {K : (∀ v, X v) → (∀ v, X' v) → ℚ} (h : CoreArithmeticClosureNs2 y y' z K) :
    K ∈ IsCoreArithmeticPropPred24 X X' y y' :=
  Submonoid.subset_closure ⟨z, h⟩

theorem core_arithmetic_mem_lem_196 {K K' : (∀ v, X v) → (∀ v, X' v) → ℚ} (h : K ∈ IsCoreArithmeticPropPred24 X X' y y')
    (h' : K' ∈ IsCoreArithmeticPropPred24 X X' y y') : (fun x x' => K x x' * K' x x') ∈ IsCoreArithmeticPropPred24 X X' y y' :=
  Submonoid.mul_mem _ h h'

theorem prod_mem_lem_132 {J : Type} (s : Finset J) {K : J → (∀ v, X v) → (∀ v, X' v) → ℚ}
    (h : ∀ j ∈ s, K j ∈ IsCoreArithmeticPropPred24 X X' y y') : (fun x x' => ∏ j ∈ s, K j x x') ∈ IsCoreArithmeticPropPred24 X X' y y' := by
  rw [show (fun x x' => ∏ j ∈ s, K j x x') = ∏ j ∈ s, K j by funext; simp [Finset.prod_apply]]
  exact Submonoid.prod_mem _ h

theorem core_arithmetic_mem_lem_828 (c : ℚ) : (fun _ _ => c) ∈ IsCoreArithmeticPropPred24 X X' y y' :=
  CoreArithmeticClosureNs2.convex_measure_mem_lem_12 (z := 0) fun _ _ _ _ _ _ => rfl

theorem core_arithmetic_mem_lem_1082 {J : Type} [Finite J] (z : J → EuclideanPlaneR2) (R : J → (∀ v, X v) → (∀ v, X' v) → Prop)
    (h : ∀ j, CoreArithmeticClosureNs2 y y' (z j) (R j)) {P : (∀ v, X v) → (∀ v, X' v) → Prop}
    (hP : ∀ x x', P x x' ↔ ∀ j, R j x x') : (fun x x' => polynomial_rings_prop_of_mvpoly_poly_lem_412 (P x x')) ∈ IsCoreArithmeticPropPred24 X X' y y' := by
  have := Fintype.ofFinite J
  rw [show (fun x x' => polynomial_rings_prop_of_mvpoly_poly_lem_412 (P x x')) = fun x x' => ∏ j ∈ univ, polynomial_rings_prop_of_mvpoly_poly_lem_412 (R j x x') by
    funext x x'; rw [← sum_prod_eq_lem_20, hP]]
  exact prod_mem_lem_132 _ fun j _ =>
    CoreArithmeticClosureNs2.convex_measure_mem_lem_12 fun x₁ x₂ x₁' x₂' h₁ h₂ => congrArg polynomial_rings_prop_of_mvpoly_poly_lem_412 (h j x₁ x₂ x₁' x₂' h₁ h₂)

theorem core_arithmetic_mem_lem_1260 {K : (∀ v, X v) → (∀ v, X' v) → ℚ} (h : K ∈ IsCoreArithmeticPropPred24 X X' y y')
    {w : W → EuclideanPlaneR2} {w' : W' → EuclideanPlaneR2}
    (σ : EuclideanPlaneR2 → EuclideanPlaneR2) (φ : (∀ v, Y v) → ∀ v, X v) (φ' : (∀ v, Y' v) → ∀ v, X' v)
    (hφ : ∀ v x₁ x₂, (∀ u, w u = σ (y v) → x₁ u = x₂ u) → φ x₁ v = φ x₂ v)
    (hφ' : ∀ v x₁ x₂, (∀ u, w' u = σ (y' v) → x₁ u = x₂ u) → φ' x₁ v = φ' x₂ v) :
    (fun x x' => K (φ x) (φ' x')) ∈ IsCoreArithmeticPropPred24 Y Y' w w' := by
  unfold IsCoreArithmeticPropPred24 at h
  induction h using Submonoid.closure_induction with
  | mem K hK =>
    obtain ⟨z, hz⟩ := hK
    exact CoreArithmeticClosureNs2.convex_measure_mem_lem_12 (z := σ z) fun x₁ x₂ x₁' x₂' h₁ h₂ => hz _ _ _ _
      (fun v core_arithmetic_eq_lem_15176 => hφ v x₁ x₂ fun u hu => h₁ u (by rw [hu, core_arithmetic_eq_lem_15176]))
      (fun v core_arithmetic_eq_lem_15176 => hφ' v x₁' x₂' fun u hu => h₂ u (by rw [hu, core_arithmetic_eq_lem_15176]))
  | one => exact core_arithmetic_mem_lem_828 1
  | mul K K' _ _ ih ih' => exact core_arithmetic_mem_lem_196 ih ih'

theorem core_arithmetic_mem_lem_886 {K : (∀ v, X v) → (∀ v, X' v) → ℚ} (h : K ∈ IsCoreArithmeticPropPred24 X X' y y') :
    (fun x' x => K x x') ∈ IsCoreArithmeticPropPred24 X' X y' y := by
  unfold IsCoreArithmeticPropPred24 at h
  induction h using Submonoid.closure_induction with
  | mem K hK =>
    obtain ⟨z, hz⟩ := hK
    exact CoreArithmeticClosureNs2.convex_measure_mem_lem_12 (z := z) fun x₁ x₂ x₁' x₂' h₁ h₂ => hz _ _ _ _ h₂ h₁
  | one => exact core_arithmetic_mem_lem_828 1
  | mul K K' _ _ ih ih' => exact core_arithmetic_mem_lem_196 ih ih'

theorem prod_mem_lem_126 {K : (∀ v, X v) → (∀ v, X' v) → ℚ} (h : K ∈ IsCoreArithmeticPropPred24 X X' y y')
    (Z : Finset EuclideanPlaneR2) {z₀ : EuclideanPlaneR2} (h₀ : z₀ ∈ Z) (hy : ∀ v, y v ∈ Z) (hy' : ∀ v, y' v ∈ Z) :
    ∃ A : EuclideanPlaneR2 → (∀ v, X v) → (∀ v, X' v) → ℚ, (∀ z, CoreArithmeticClosureNs2 y y' z (A z)) ∧
      ∀ x x', K x x' = ∏ z ∈ Z, A z x x' := by
  classical
  unfold IsCoreArithmeticPropPred24 at h
  induction h using Submonoid.closure_induction with
  | mem K hK =>
    obtain ⟨z, hz⟩ := hK
    obtain ⟨z₁, hz₁, hK⟩ : ∃ z₁ ∈ Z, CoreArithmeticClosureNs2 y y' z₁ K := by
      by_cases h_eq_hyp_194 : z ∈ Z
      · exact ⟨z, h_eq_hyp_194, hz⟩
      · exact ⟨z₀, h₀, fun _ _ _ _ _ _ => hz _ _ _ _ (fun v core_arithmetic_eq_lem_15176 => absurd (core_arithmetic_eq_lem_15176 ▸ hy v) h_eq_hyp_194)
          fun v core_arithmetic_eq_lem_15176 => absurd (core_arithmetic_eq_lem_15176 ▸ hy' v) h_eq_hyp_194⟩
    refine ⟨fun z x x' => if z = z₁ then K x x' else 1, fun z => ?_, fun x x' => ?_⟩
    · by_cases e : z = z₁
      · subst e
        exact fun x₁ x₂ x₁' x₂' h₁ h₂ => by simpa using hK _ _ _ _ h₁ h₂
      · exact fun _ _ _ _ _ _ => by simp [e]
    · simp [Finset.prod_ite_eq', hz₁]
  | one => exact ⟨fun _ _ _ => 1, fun _ _ _ _ _ _ _ => rfl, fun _ _ => by simp⟩
  | mul K K' _ _ ih ih' =>
    obtain ⟨A, hA, hK⟩ := ih
    obtain ⟨A', hA', hK'⟩ := ih'
    refine ⟨fun z x x' => A z x x' * A' z x x', fun z x₁ x₂ x₁' x₂' h₁ h₂ => ?_, fun x x' => ?_⟩
    · simp only [hA z _ _ _ _ h₁ h₂, hA' z _ _ _ _ h₁ h₂]
    · simp [hK, hK', Finset.prod_mul_distrib]

theorem prod_eq_lem_30 [Fintype V] [Fintype V'] {K : (∀ v, X v) → (∀ v, X' v) → ℚ} :
    K ∈ IsCoreArithmeticPropPred24 X X' y y' ↔ ∃ S : CoreArithmeticStruct8 ℚ X X' y y', ∀ x x', K x x' = ∏ z, S.A z x x' := by
  classical
  constructor
  · intro h
    set PolynomialRingsNs988 : Finset EuclideanPlaneR2 := insert 0 (univ.image y ∪ univ.image y')
    obtain ⟨A, hA, hK⟩ := prod_mem_lem_126 h PolynomialRingsNs988 (mem_insert_self _ _) (fun v => by simp [PolynomialRingsNs988])
      (fun v => by simp [PolynomialRingsNs988])
    refine ⟨CoreArithmeticStruct8.mk {z // z ∈ PolynomialRingsNs988} Subtype.val (fun v => ⟨y v, by simp [PolynomialRingsNs988]⟩)
      (fun v => ⟨y' v, by simp [PolynomialRingsNs988]⟩) (fun _ => rfl) (fun _ => rfl) (fun z => A z.1)
      (fun z x₁ x₂ x₁' x₂' h₁ h₂ => hA z.1 _ _ _ _ (fun v core_arithmetic_eq_lem_15176 => h₁ v (Subtype.ext core_arithmetic_eq_lem_15176))
        (fun v core_arithmetic_eq_lem_15176 => h₂ v (Subtype.ext core_arithmetic_eq_lem_15176))), fun x x' => ?_⟩
    rw [hK x x', ← Finset.prod_coe_sort]
  · rintro ⟨S, hS⟩
    rw [show K = fun x x' => ∏ z ∈ univ, S.A z x x' from funext₂ hS]
    exact prod_mem_lem_132 _ fun z _ => CoreArithmeticClosureNs2.convex_measure_mem_lem_12 (z := S.place z) fun x₁ x₂ x₁' x₂' h₁ h₂ =>
      S.loc z _ _ _ _ (fun v core_arithmetic_eq_lem_15176 => h₁ v ((S.hp v).trans (congrArg S.place core_arithmetic_eq_lem_15176)))
        (fun v core_arithmetic_eq_lem_15176 => h₂ v ((S.hp' v).trans (congrArg S.place core_arithmetic_eq_lem_15176)))

theorem sum_prod_iff_lem_8 [Fintype V] [Fintype V'] [Fintype (∀ v, X' v)] {A : Type}
    (T : A → (∀ v, X v) → ℚ) (T' : A → (∀ v, X' v) → ℚ) (P : (∀ v, X v) → (∀ v, X' v) → Prop) :
    (∃ S : CoreArithmeticStruct8 ℚ X X' y y', (∀ ω x, T ω x = ∑ x', (∏ z, S.A z x x') * T' ω x') ∧
      ∀ ω x x', T' ω x' ≠ 0 → (∀ z, S.A z x x' ≠ 0) → P x x') ↔
    ∃ K ∈ IsCoreArithmeticPropPred24 X X' y y', (∀ ω x, T ω x = ∑ x', K x x' * T' ω x') ∧
      ∀ ω x x', T' ω x' ≠ 0 → K x x' ≠ 0 → P x x' := by
  constructor
  · rintro ⟨S, hT, hw⟩
    exact ⟨fun x x' => ∏ z, S.A z x x', prod_eq_lem_30.2 ⟨S, fun _ _ => rfl⟩, hT,
      fun ω x x' h0 hK => hw ω x x' h0 fun z => Finset.prod_ne_zero_iff.1 hK z (mem_univ z)⟩
  · rintro ⟨K, hK, hT, hw⟩
    obtain ⟨S, hS⟩ := prod_eq_lem_30.1 hK
    refine ⟨S, fun ω x => by rw [hT]; simp only [hS], fun ω x x' h0 hA => hw ω x x' h0 ?_⟩
    rw [hS]
    exact Finset.prod_ne_zero_iff.2 fun z _ => hA z

end kernels

theorem CoreArithmeticNs3752.core_arithmetic_prop_of_sum_lem_8 {a b : CoreArithmeticNs3752} {K : (∀ v, a.X v) → (∀ v, b.X v) → ℚ}
    (hK : K ∈ IsCoreArithmeticPropPred24 a.X b.X a.y b.y) (hT : ∀ x, a.T x = ∑ x', K x x' * b.T x')
    (hw : ∀ x x', b.T x' ≠ 0 → K x x' ≠ 0 → a.witt_subspace_eq_lem_40 x ≤ b.witt_subspace_eq_lem_40 x') : a.CoreArithmeticNs24 b := by
  obtain ⟨S, hS, hw'⟩ := (sum_prod_iff_lem_8 (A := Unit) (fun _ => a.T) (fun _ => b.T)
    fun x x' => a.witt_subspace_eq_lem_40 x ≤ b.witt_subspace_eq_lem_40 x').2 ⟨K, hK, fun _ => hT, fun _ => hw⟩
  exact ⟨S, hS (), hw' ()⟩

theorem CoreArithmeticNs3752.TensorLiouvilleNs146.matrix_linear_ne_zero_lem_18 {a b : CoreArithmeticNs3752} (h : a.TensorLiouvilleNs146 b) (h0 : a.T ≠ 0) : b.T ≠ 0 := by
  change Relation.ReflTransGen CoreArithmeticNs3752.CoreArithmeticNs24 a b at h
  induction h with
  | refl => exact h0
  | tail _ hs ih =>
    obtain ⟨S, hS, -⟩ := hs
    intro hc
    apply ih
    funext x
    simp [hS x, hc]

theorem CoreArithmeticNs3752.core_arithmetic_eq_zero_lem_432 (F : Flat) (G : ℝ) {a b : CoreArithmeticNs3752} (h : a.TensorLiouvilleNs146 b) (h' : b.TensorLiouvilleNs146 a) :
    a.ex F G = b.ex F G := by
  by_cases h0 : a.T = 0
  · have hb : b.T = 0 := by_contra fun hb => h'.matrix_linear_ne_zero_lem_18 hb h0
    simp [CoreArithmeticNs3752.ex, h0, hb]
  · have hb := h.matrix_linear_ne_zero_lem_18 h0
    simp [CoreArithmeticNs3752.ex, h0, hb, le_antisymm (CoreArithmeticNs3752.TensorLiouvilleNs146.combinatorics_graph_le_lem_76 F h h0) (CoreArithmeticNs3752.TensorLiouvilleNs146.combinatorics_graph_le_lem_76 F h' hb)]

theorem core_arithmetic_eq_lem_9020 {P : Type} [Finite P] {α : P → Type 1} {r : ∀ p, α p → α p → Prop}
    (hr : ∀ p a, r p a a) {a b : ∀ p, α p} (h : ∀ p, Relation.ReflTransGen (r p) (a p) (b p)) :
    Relation.ReflTransGen (fun a b : ∀ p, α p => ∀ p, r p (a p) (b p)) a b := by
  classical
  have := Fintype.ofFinite P
  suffices H : ∀ s : Finset P, Relation.ReflTransGen (fun a b : ∀ p, α p => ∀ p, r p (a p) (b p))
      a (s.piecewise b a) by simpa using H univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using Relation.ReflTransGen.refl
  | @insert p s hp ih =>
    rw [Finset.piecewise_insert]
    refine ih.trans ?_
    have hc : s.piecewise b a p = a p := Finset.piecewise_eq_of_notMem _ _ _ hp
    have key : ∀ t, Relation.ReflTransGen (r p) (a p) t → Relation.ReflTransGen
        (fun a b : ∀ p, α p => ∀ p, r p (a p) (b p)) (s.piecewise b a)
        (Function.update (s.piecewise b a) p t) := by
      intro t ht
      induction ht with
      | refl => rw [← hc, Function.update_eq_self]
      | tail _ hst ih =>
        refine ih.tail fun q => ?_
        by_cases hq : q = p
        · subst hq; simpa using hst
        · simpa [Function.update_of_ne hq] using hr q _
    exact key _ (h p)

end PlacedTensorLiouville.LiouvilleMeasureExtraction
