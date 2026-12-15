module

public import Proofs.CoreArithmetic.LiouvilleMeasureExtractiCoreArithmeticNs3752Part2

@[expose] public section

open Finset
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs974
open CoreArithmeticNs3752
variable {a b : CoreArithmeticNs3752}

theorem core_arithmetic_prop_of_poly_sum_lem {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V]
    [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)] (F : Flat) (o : V) {S : (∀ v, X v) → ℚ}
    {T : (∀ v, Y v) → ℚ} (y : V → EuclideanPlaneR2) (A : ∀ v, X v → Y v → Polynomial ℚ) (e : ℕ)
    (h : CoreArithmeticNs682 A e S T) (h0 : S ≠ 0) (hT : T ≠ 0) {ws : ∀ v, X v → ℝ} {wt : ∀ v, Y v → ℝ} {c : ℝ}
    (hw : ∀ (x : ∀ v, X v) (z : ∀ v, Y v), T z ≠ 0 → (∀ v, A v (x v) (z v) ≠ 0) →
      ∑ v, ws v (x v) ≤ ∑ v, wt v (z v) + c) :
    (coreArithmeticDef_2422 F.toLogPlacedTensorCost y).IsAbsExistsPred88 S ws ≤ (coreArithmeticDef_2422 F.toLogPlacedTensorCost y).IsAbsExistsPred88 T wt + c :=
  (core_arithmetic_le_of_poly_sum_lem_2 F.toLogPlacedTensorCost y A e h h0 (wt := fun v z => wt v z + if v = o then c else 0)
    fun x z hz hA => by simpa [sum_add_distrib] using hw x z hz hA).trans
    (CoreArithmeticNs1488.core_arithmetic_le_of_sum_lem_52 _ hT fun _ _ => by simp [sum_add_distrib])

section h_eq_hyp_4738
variable {K V V' : Type} {X : V → Type} {X' : V' → Type} {y : V → EuclideanPlaneR2} {y' : V' → EuclideanPlaneR2}
  (S : CoreArithmeticStruct8 K X X' y y')

open Classical in
def mvpoly_poly_nat_deg_le_lem [Zero K] [One K] (x₀ : ∀ v, X' v) (o : Option S.Z) (α : ∀ v, X v) (β : ∀ v, X' v) : K :=
  if ∀ v, some (S.p' v) ≠ o → β v = x₀ v then o.elim 1 fun z => S.A z α β else 0

open Classical in
def MatrixLinearNs2798 (x₀ x' : ∀ v, X' v) (o : Option S.Z) (v : V') : X' v :=
  if some (S.p' v) = o then x' v else x₀ v

theorem core_arithmetic_ne_zero_lem_478 (x₀ x' : ∀ v, X' v) (v : V') : MatrixLinearNs2798 S x₀ x' (some (S.p' v)) v = x' v :=
  if_pos rfl

theorem witt_subspace_eq_of_inj_lem_8 [Zero K] [One K] {x₀ : ∀ v, X' v} {ζ : Option S.Z → ∀ v, X v}
    {η : Option S.Z → ∀ v, X' v} (h : ∀ o, mvpoly_poly_nat_deg_le_lem S x₀ o (ζ o) (η o) ≠ 0) :
    η = MatrixLinearNs2798 S x₀ fun v => η (some (S.p' v)) v := by
  classical
  funext o v
  unfold MatrixLinearNs2798
  split_ifs with core_arithmetic_eq_lem_15176
  · subst core_arithmetic_eq_lem_15176; rfl
  · exact (ite_ne_right_iff.1 (h o)).1 v core_arithmetic_eq_lem_15176

theorem core_arithmetic_eq_lem_2358 [Zero K] [One K] (x₀ x' : ∀ v, X' v) (ζ : Option S.Z → ∀ v, X v)
    (o : Option S.Z) : mvpoly_poly_nat_deg_le_lem S x₀ o (ζ o) (MatrixLinearNs2798 S x₀ x' o) =
      o.elim 1 fun z => S.A z (fun v => ζ (some (S.p v)) v) x' := by
  classical
  have hc : ∀ v, some (S.p' v) ≠ o → MatrixLinearNs2798 S x₀ x' o v = x₀ v := fun v core_arithmetic_eq_lem_15176 => if_neg core_arithmetic_eq_lem_15176
  rw [mvpoly_poly_nat_deg_le_lem, if_pos hc]
  cases o with
  | none => rfl
  | some z =>
    refine S.loc z _ _ _ _ (fun v core_arithmetic_eq_lem_15176 => by rw [core_arithmetic_eq_lem_15176]) fun v core_arithmetic_eq_lem_15176 => ?_
    exact if_pos (congrArg some core_arithmetic_eq_lem_15176)

theorem sum_prod_eq_lem_44 [CommSemiring K] [Fintype V'] [DecidableEq V'] [DecidableEq S.Z]
    [∀ v, Fintype (X' v)] (x₀ : ∀ v, X' v) (ζ : Option S.Z → ∀ v, X v) (t : (∀ v, X' v) → K) :
    ∑ η : Option S.Z → ∀ v, X' v, (∏ o, mvpoly_poly_nat_deg_le_lem S x₀ o (ζ o) (η o)) *
        t (fun v => η (some (S.p' v)) v) =
      ∑ x', (∏ z, S.A z (fun v => ζ (some (S.p v)) v) x') * t x' := by
  refine (Fintype.sum_of_injective (MatrixLinearNs2798 S x₀) (fun x₁ x₂ hx => funext fun v => ?_) _ _
    (fun η hη => ?_) fun x' => ?_).symm
  · rw [← core_arithmetic_ne_zero_lem_478 S x₀ x₁, hx, core_arithmetic_ne_zero_lem_478]
  · by_contra coeff_ne_zero_of_val_lem
    exact hη ⟨_, (witt_subspace_eq_of_inj_lem_8 S fun o h0 => coeff_ne_zero_of_val_lem (by
      rw [prod_eq_zero (mem_univ o) h0, zero_mul])).symm⟩
  · simp only [core_arithmetic_eq_lem_2358, core_arithmetic_ne_zero_lem_478, Fintype.prod_option, Option.elim, one_mul]
end h_eq_hyp_4738

theorem PolynomialRingsLemmasNs.matrix_linear_ne_zero_lem_18 (h : a.PolynomialRingsLemmasNs b) (h0 : a.T ≠ 0) : b.T ≠ 0 := fun hb => by
  obtain ⟨S, e, hc, -⟩ := h
  exact h0 (funext fun x => by simpa [hb] using (hc x e le_rfl).symm)

theorem PolynomialRingsLemmasNs.combinatorics_graph_le_lem_76 (F : Flat) (h : a.PolynomialRingsLemmasNs b) (h0 : a.T ≠ 0) : a.IsMatrixDetNeZeroPred8 F ≤ b.IsMatrixDetNeZeroPred8 F := by
  classical
  have hb := PolynomialRingsLemmasNs.matrix_linear_ne_zero_lem_18 h h0
  obtain ⟨S, e, hc, hw⟩ := h
  have inj_ne_zero_lem_14 : ∀ {W : Type} {Z : W → Type} {U : Type} (q : W → U) {R : (∀ v, Z v) → ℚ},
      R ≠ 0 → push q R ≠ 0 := by
    intro _ _ _ q R hR
    obtain ⟨x, hx⟩ := Function.ne_iff.1 hR
    exact Function.ne_iff.2 ⟨fun _ v => x v, hx⟩
  have fib : ∀ {W : Type} [Fintype W] {Z : W → Type} (q : W → S.Z) (w : ∀ v, Z v → ℝ)
      (ζ : Option S.Z → ∀ v, Z v),
      ∑ o, ∑ v with some (q v) = o, w v (ζ o v) = ∑ v, w v (ζ (some (q v)) v) := fun q w ζ => by
    rw [← sum_fiberwise univ fun v => some (q v)]
    exact sum_congr rfl fun o _ => sum_congr rfl fun v core_arithmetic_eq_lem_15176 => by rw [(mem_filter.1 core_arithmetic_eq_lem_15176).2]
  obtain ⟨x₀, -⟩ := Function.ne_iff.1 hb
  let y : Option S.Z → EuclideanPlaneR2 := fun o => o.elim 0 S.place
  have matrix_linear_eq_lem_13958 := sum_eq_lem_214 F.toLogPlacedTensorCost (some ∘ S.p) h0 y a.wt
  have artin_galois_le_lem_2990 := sum_eq_lem_214 F.toLogPlacedTensorCost (some ∘ S.p') hb y b.wt
  rw [show y ∘ (some ∘ S.p) = a.y from (funext S.hp).symm] at matrix_linear_eq_lem_13958
  rw [show y ∘ (some ∘ S.p') = b.y from (funext S.hp').symm] at artin_galois_le_lem_2990
  unfold CoreArithmeticNs3752.IsMatrixDetNeZeroPred8
  rw [← matrix_linear_eq_lem_13958, ← artin_galois_le_lem_2990]
  have key := core_arithmetic_prop_of_poly_sum_lem (c := b.polynomial_rings_lt_lem_158 - a.polynomial_rings_lt_lem_158) F none y
    (ws := fun o α => ∑ v with (some ∘ S.p) v = o, a.wt v (α v))
    (wt := fun o α => ∑ v with (some ∘ S.p') v = o, b.wt v (α v))
    (fun o α β => mvpoly_poly_nat_deg_le_lem S x₀ o α β) e ?_ (inj_ne_zero_lem_14 (some ∘ S.p) h0)
    (inj_ne_zero_lem_14 (some ∘ S.p') hb) ?_
  · linarith
  · intro ζ i hi
    simpa [push] using (congrArg (Polynomial.coeff · i)
      (sum_prod_eq_lem_44 S _ ζ fun x' => Polynomial.C (b.T x'))).trans (hc _ i hi)
  · intro ζ η hη hA
    have hs := witt_subspace_eq_of_inj_lem_8 S hA
    have := hw (fun v => ζ (some (S.p v)) v) (fun v => η (some (S.p' v)) v) hη fun z => by
      have h1 := core_arithmetic_eq_lem_2358 S x₀ (fun v => η (some (S.p' v)) v) ζ (some z)
      rw [← hs] at h1
      have h2 := hA (some z)
      rwa [h1] at h2
    simp only [Function.comp_apply, fib]
    simp only [CoreArithmeticNs3752.witt_subspace_eq_lem_40] at this
    linarith

theorem CoreArithmeticNs24.deg_ne_lem (h : a.CoreArithmeticNs24 b) : a.PolynomialRingsLemmasNs b := by
  obtain ⟨S, hT, hw⟩ := h
  refine ⟨⟨S.Z, S.place, S.p, S.p', S.hp, S.hp', fun z x x' => Polynomial.C (S.A z x x'),
    fun z x₁ x₂ x₁' x₂' h h' => by rw [S.loc z x₁ x₂ x₁' x₂' h h']⟩, 0,
    fun x i hi => ?_, fun x x' hb hA => hw x x' hb fun z => Polynomial.C_ne_zero.1 (hA z)⟩
  obtain rfl := Nat.le_zero.1 hi
  have : ∑ x', (∏ z, Polynomial.C (S.A z x x')) * Polynomial.C (b.T x') =
      Polynomial.C (a.T x) := by
    simp only [hT x, map_sum, map_mul, map_prod]
  simpa using congrArg (Polynomial.coeff · 0) this

theorem CoreArithmeticNs24.matrix_linear_ne_zero_lem_18 (h : a.CoreArithmeticNs24 b) (h0 : a.T ≠ 0) : b.T ≠ 0 := PolynomialRingsLemmasNs.matrix_linear_ne_zero_lem_18 (CoreArithmeticNs24.deg_ne_lem h) h0

theorem CoreArithmeticNs24.combinatorics_graph_le_lem_76 (F : Flat) (h : a.CoreArithmeticNs24 b) (h0 : a.T ≠ 0) : a.IsMatrixDetNeZeroPred8 F ≤ b.IsMatrixDetNeZeroPred8 F :=
  PolynomialRingsLemmasNs.combinatorics_graph_le_lem_76 F (CoreArithmeticNs24.deg_ne_lem h) h0

theorem TensorLiouvilleNs146.matrix_linear_ne_zero_lem_18 (h : a.TensorLiouvilleNs146 b) (h0 : a.T ≠ 0) : b.T ≠ 0 := by
  induction h with
  | refl => exact h0
  | tail _ hs ih => exact CoreArithmeticNs24.matrix_linear_ne_zero_lem_18 hs ih

theorem TensorLiouvilleNs146.combinatorics_graph_le_lem_76 (F : Flat) (h : a.TensorLiouvilleNs146 b) (h0 : a.T ≠ 0) : a.IsMatrixDetNeZeroPred8 F ≤ b.IsMatrixDetNeZeroPred8 F := by
  induction h with
  | refl => exact le_rfl
  | tail hab hs ih => exact ih.trans (CoreArithmeticNs24.combinatorics_graph_le_lem_76 F hs (TensorLiouvilleNs146.matrix_linear_ne_zero_lem_18 hab h0))

theorem CoreArithmeticNs24.core_arithmetic_prop_lem_1686 (S : CoreArithmeticStruct8 Prop a.X b.X a.y b.y)
    (hT : ∀ x x', b.T x' ≠ 0 → (∀ z, S.A z x x') → a.T x = b.T x' ∧ a.witt_subspace_eq_lem_40 x ≤ b.witt_subspace_eq_lem_40 x')
    (huniq : ∀ x x₁ x₂, b.T x₁ ≠ 0 → b.T x₂ ≠ 0 → (∀ z, S.A z x x₁) → (∀ z, S.A z x x₂) →
      x₁ = x₂)
    (hex : ∀ x, a.T x ≠ 0 → ∃ x', b.T x' ≠ 0 ∧ ∀ z, S.A z x x') : a.CoreArithmeticNs24 b := by
  classical
  refine ⟨⟨S.Z, S.place, S.p, S.p', S.hp, S.hp', fun z x x' => if S.A z x x' then 1 else 0,
    fun z x₁ x₂ x₁' x₂' h h' => by simp only [S.loc z x₁ x₂ x₁' x₂' h h']⟩,
    fun x => ?_, fun x x' hb hA => (hT x x' hb fun z => by simpa using hA z).2⟩
  simp only [Fintype.prod_boole, ite_mul, one_mul, zero_mul]
  by_cases hx : ∃ x', b.T x' ≠ 0 ∧ ∀ z, S.A z x x'
  · obtain ⟨x', hb, hr⟩ := hx
    rw [sum_eq_single x', if_pos hr, (hT x x' hb hr).1]
    · intro x₂ _ coeff_ne_zero_of_val_lem
      by_cases hb₂ : b.T x₂ = 0
      · simp [hb₂]
      · exact if_neg fun hr₂ => coeff_ne_zero_of_val_lem (huniq x x₂ x' hb₂ hb hr₂ hr)
    · simp
  · simp only [not_exists, not_and, not_forall] at hx
    rw [sum_eq_zero fun x' _ => ?_]
    · refine not_not.1 fun coeff_ne_zero_of_val_lem => ?_
      obtain ⟨x', hb, hr⟩ := hex x coeff_ne_zero_of_val_lem
      obtain ⟨z, hz⟩ := hx x' hb
      exact hz (hr z)
    · by_cases hb : b.T x' = 0
      · simp [hb]
      · obtain ⟨z, hz⟩ := hx x' hb
        exact if_neg fun h => hz (h z)

theorem CoreArithmeticNs24.tensor_liouville_prop_of_prod_lem (h : b.V → a.V) (hy : ∀ v, b.y v = a.y (h v)) (f : ∀ v, a.X v → ℚ)
    (r : ∀ v, a.X (h v) → b.X v) (hT : ∀ z, a.T z = (∏ v, f v (z v)) * b.T fun v => r v (z (h v)))
    (hw : ∀ z, a.T z ≠ 0 → a.witt_subspace_eq_lem_40 z ≤ b.witt_subspace_eq_lem_40 fun v => r v (z (h v))) : a.CoreArithmeticNs24 b := by
  classical
  refine ⟨⟨a.V, a.y, id, h, fun _ => rfl, hy,
    fun u x x' => f u (x u) * if ∀ v, h v = u → x' v = r v (x (h v)) then 1 else 0,
    fun u x₁ x₂ x₁' x₂' e e' => ?_⟩, fun x => ?_, fun x x' hb hA => ?_⟩
  · rw [e u rfl, if_congr (forall_congr' fun v => imp_congr_right fun core_arithmetic_eq_lem_15176 => by
      rw [e' v core_arithmetic_eq_lem_15176, e (h v) core_arithmetic_eq_lem_15176]) rfl rfl]
  · have hi : ∀ x' : ∀ v, b.X v, (∏ u, if ∀ v, h v = u → x' v = r v (x (h v)) then 1 else 0) =
        if x' = fun v => r v (x (h v)) then (1 : ℚ) else 0 := fun x' => by
      rw [Fintype.prod_boole]
      exact if_congr ⟨fun H => funext fun v => H _ v rfl, fun H u v _ => H ▸ rfl⟩ rfl rfl
    simp only [prod_mul_distrib, hi]
    simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true, hT x]
  · obtain rfl : x' = fun v => r v (x (h v)) := funext fun v =>
      (ite_ne_right_iff.1 (right_ne_zero_of_mul (hA (h v)))).1 v rfl
    exact hw x (by
      rw [hT x]
      exact mul_ne_zero (prod_ne_zero_iff.2 fun u _ => left_ne_zero_of_mul (hA u)) hb)

theorem CoreArithmeticNs24.convex_measure_prop_lem_1706 (h : b.V → a.V) (hy : ∀ v, b.y v = a.y (h v)) (p : ∀ v, a.X v → Prop)
    (r : ∀ v, a.X (h v) → b.X v) (hT : ∀ z, (∀ v, p v (z v)) → a.T z = b.T fun v => r v (z (h v)))
    (h0 : ∀ z, a.T z ≠ 0 → ∀ v, p v (z v))
    (hw : ∀ z, a.T z ≠ 0 → a.witt_subspace_eq_lem_40 z ≤ b.witt_subspace_eq_lem_40 fun v => r v (z (h v))) : a.CoreArithmeticNs24 b := by
  classical
  refine CoreArithmeticNs24.tensor_liouville_prop_of_prod_lem h hy (fun v x => if p v x then 1 else 0) r (fun z => ?_) hw
  rw [Fintype.prod_boole]
  split_ifs with hp
  · rw [one_mul, hT z hp]
  · rw [zero_mul]
    exact not_not.1 fun coeff_ne_zero_of_val_lem => hp (h0 z coeff_ne_zero_of_val_lem)

theorem core_arithmetic_eq_lem_25208 (a b : CoreArithmeticNs3752) (z : ∀ v, (a.mul b).X v) :
    (a.mul b).witt_subspace_eq_lem_40 z = a.witt_subspace_eq_lem_40 (fun v => z (.inl v)) + b.witt_subspace_eq_lem_40 fun v => z (.inr v) := by
  rw [CoreArithmeticNs3752.witt_subspace_eq_lem_40, show ∑ v, (a.mul b).wt v (z v) = _ from Fintype.sum_sum_type _]
  simp only [CoreArithmeticNs3752.witt_subspace_eq_lem_40, CoreArithmeticNs3752.mul]
  ring

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs974
