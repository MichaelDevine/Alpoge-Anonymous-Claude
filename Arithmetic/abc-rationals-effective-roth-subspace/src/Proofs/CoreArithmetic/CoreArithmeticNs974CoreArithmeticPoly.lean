module

public import Proofs.CoreArithmetic.LiouvilleMeasureExtractiCoreArithmeticNs3752

@[expose] public section

open Finset
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs974
open CoreArithmeticNs3752
variable {a b : CoreArithmeticNs3752}

theorem core_arithmetic_prop_of_poly_sum_lem {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
    [∀ v, Fintype (Y v)] (F : Flat) (o : V) {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (y : V → EuclideanPlaneR2)
    (A : ∀ v, X v → Y v → Polynomial ℚ) (e : ℕ) (h : CoreArithmeticNs682 A e S T) (h0 : S ≠ 0) (hT : T ≠ 0)
    {ws : ∀ v, X v → ℝ} {wt : ∀ v, Y v → ℝ} {c : ℝ}
    (hw : ∀ (x : ∀ v, X v) (z : ∀ v, Y v), T z ≠ 0 → (∀ v, A v (x v) (z v) ≠ 0) →
      ∑ v, ws v (x v) ≤ ∑ v, wt v (z v) + c) :
    (coreArithmeticDef_2422 F.toLogPlacedTensorCost y).IsAbsExistsPred88 S ws ≤ (coreArithmeticDef_2422 F.toLogPlacedTensorCost y).IsAbsExistsPred88 T wt + c := by
  have hsum (z : ∀ v, Y v) : ∑ v, (wt v (z v) + if v = o then c else 0) = ∑ v, wt v (z v) + c := by
    simp [sum_add_distrib]
  refine (core_arithmetic_le_of_poly_sum_lem_2 F.toLogPlacedTensorCost y A e h h0 (wt := fun v a => wt v a + if v = o then c else 0)
    fun x z hz hA => ?_).trans ((coreArithmeticDef_2422 F.toLogPlacedTensorCost y).core_arithmetic_le_of_sum_lem_52 hT fun z _ => (hsum z).le)
  rw [hsum]
  exact hw x z hz hA

section h_eq_hyp_4738
variable {K V V' : Type} {X : V → Type} {X' : V' → Type} {y : V → EuclideanPlaneR2} {y' : V' → EuclideanPlaneR2} (S : CoreArithmeticStruct8 K X X' y y')

open Classical in
def mvpoly_poly_nat_deg_le_lem [Zero K] [One K] (x₀ : ∀ v, X' v) (o : Option S.Z) (α : ∀ v, X v) (β : ∀ v, X' v) : K :=
  if ∀ v, some (S.p' v) ≠ o → β v = x₀ v then o.elim 1 fun z => S.A z α β else 0

open Classical in
def MatrixLinearNs2798 (x₀ x' : ∀ v, X' v) (o : Option S.Z) (v : V') : X' v := if some (S.p' v) = o then x' v else x₀ v

theorem core_arithmetic_ne_zero_lem_478 (x₀ x' : ∀ v, X' v) (v : V') : MatrixLinearNs2798 S x₀ x' (some (S.p' v)) v = x' v := ite_eq_left rfl

theorem witt_subspace_eq_of_inj_lem_8 [Zero K] [One K] {x₀ : ∀ v, X' v} {ζ : Option S.Z → ∀ v, X v} {η : Option S.Z → ∀ v, X' v}
    (h : ∀ o, mvpoly_poly_nat_deg_le_lem S x₀ o (ζ o) (η o) ≠ 0) : η = MatrixLinearNs2798 S x₀ fun v => η (some (S.p' v)) v := by
  classical
  funext o v
  unfold MatrixLinearNs2798
  split_ifs with core_arithmetic_eq_lem_15176
  · rw [← core_arithmetic_eq_lem_15176]
  · exact (ite_ne_right_iff.1 (h o)).1 v core_arithmetic_eq_lem_15176

theorem core_arithmetic_eq_lem_2358 [Zero K] [One K] (x₀ x' : ∀ v, X' v) (ζ : Option S.Z → ∀ v, X v) (o : Option S.Z) :
    mvpoly_poly_nat_deg_le_lem S x₀ o (ζ o) (MatrixLinearNs2798 S x₀ x' o) = o.elim 1 fun z => S.A z (fun v => ζ (some (S.p v)) v) x' := by
  have h : ∀ v, some (S.p' v) ≠ o → MatrixLinearNs2798 S x₀ x' o v = x₀ v := fun v core_arithmetic_eq_lem_15176 => ite_eq_right core_arithmetic_eq_lem_15176
  rw [mvpoly_poly_nat_deg_le_lem, ite_eq_left h]
  rcases o with _ | z
  · rfl
  · exact S.loc z _ _ _ _ (fun v core_arithmetic_eq_lem_15176 => by rw [core_arithmetic_eq_lem_15176]) fun v core_arithmetic_eq_lem_15176 => by rw [← core_arithmetic_eq_lem_15176, core_arithmetic_ne_zero_lem_478]

theorem sum_prod_eq_lem_44 [CommSemiring K] [Fintype V'] [DecidableEq V'] [DecidableEq S.Z] [∀ v, Fintype (X' v)]
    (x₀ : ∀ v, X' v) (ζ : Option S.Z → ∀ v, X v) (t : (∀ v, X' v) → K) :
    ∑ η : Option S.Z → ∀ v, X' v, (∏ o, mvpoly_poly_nat_deg_le_lem S x₀ o (ζ o) (η o)) * t (fun v => η (some (S.p' v)) v) =
      ∑ x', (∏ z, S.A z (fun v => ζ (some (S.p v)) v) x') * t x' := by
  refine (Fintype.sum_of_injective (MatrixLinearNs2798 S x₀) (fun x₁ x₂ h => funext fun v => ?_) _ _ (fun η hη => ?_)
    fun x' => ?_).symm
  · rw [← core_arithmetic_ne_zero_lem_478 S x₀ x₁, h, core_arithmetic_ne_zero_lem_478]
  · obtain ⟨o, ho⟩ := not_forall.1 fun h => hη ⟨_, (witt_subspace_eq_of_inj_lem_8 S (ζ := ζ) h).symm⟩
    rw [prod_eq_zero (mem_univ o) (not_not.1 ho), zero_mul]
  · simp only [core_arithmetic_eq_lem_2358, core_arithmetic_ne_zero_lem_478, Fintype.prod_option, Option.elim, one_mul]
end h_eq_hyp_4738

theorem PolynomialRingsLemmasNs.matrix_linear_ne_zero_lem_18 (h : a.PolynomialRingsLemmasNs b) (h0 : a.T ≠ 0) : b.T ≠ 0 := by
  obtain ⟨S, e, hT, -⟩ := h
  intro hb
  refine h0 (funext fun x => ?_)
  simpa [hb] using (hT x e le_rfl).symm

theorem PolynomialRingsLemmasNs.combinatorics_graph_le_lem_76 (F : Flat) (h : a.PolynomialRingsLemmasNs b) (h0 : a.T ≠ 0) : a.IsMatrixDetNeZeroPred8 F ≤ b.IsMatrixDetNeZeroPred8 F := by
  classical
  have hb := PolynomialRingsLemmasNs.matrix_linear_ne_zero_lem_18 h h0
  obtain ⟨S, e, hT, hw⟩ := h
  obtain ⟨x₀, -⟩ := Function.ne_iff.1 hb
  let y : Option S.Z → EuclideanPlaneR2 := fun o => o.elim 0 S.place
  have ha' := sum_eq_lem_214 F.toLogPlacedTensorCost (fun v => some (S.p v)) h0 y a.wt
  have hb' := sum_eq_lem_214 F.toLogPlacedTensorCost (fun v => some (S.p' v)) hb y b.wt
  rw [show (y ∘ fun v => some (S.p v)) = a.y from funext fun v => (S.hp v).symm] at ha'
  rw [show (y ∘ fun v => some (S.p' v)) = b.y from funext fun v => (S.hp' v).symm] at hb'
  have h_step_hyp_26934 {V : Type} [Fintype V] {X : V → Type} (p : V → Option S.Z) (w : ∀ v, X v → ℝ)
      (ζ : Option S.Z → ∀ v, X v) : ∑ o, ∑ v with p v = o, w v (ζ o v) = ∑ v, w v (ζ (p v) v) := by
    rw [← sum_fiberwise univ p]
    exact sum_congr rfl fun o _ => sum_congr rfl fun v core_arithmetic_eq_lem_15176 => by rw [(mem_filter.1 core_arithmetic_eq_lem_15176).2]
  have key := core_arithmetic_prop_of_poly_sum_lem F none y (mvpoly_poly_nat_deg_le_lem S x₀) e
    (S := push (fun v => some (S.p v)) a.T) (T := push (fun v => some (S.p' v)) b.T)
    (fun ζ i hi => by
      have := hT (fun v => ζ (some (S.p v)) v) i hi
      rw [← sum_prod_eq_lem_44 S x₀ ζ fun x' => Polynomial.C (b.T x')] at this
      exact this)
    (core_arithmetic_ne_zero_lem_100 h0 _) (core_arithmetic_ne_zero_lem_100 hb _)
    (ws := fun o α => ∑ v with some (S.p v) = o, a.wt v (α v))
    (wt := fun o β => ∑ v with some (S.p' v) = o, b.wt v (β v)) (c := b.polynomial_rings_lt_lem_158 - a.polynomial_rings_lt_lem_158) fun ζ η hη hA => by
      have := hw (fun v => ζ (some (S.p v)) v) _ hη fun z => by
        have hz := hA (some z)
        rw [witt_subspace_eq_of_inj_lem_8 S hA, core_arithmetic_eq_lem_2358] at hz
        exact hz
      rw [h_step_hyp_26934, h_step_hyp_26934]
      unfold witt_subspace_eq_lem_40 at this
      linarith
  rw [ha', hb'] at key
  unfold IsMatrixDetNeZeroPred8
  linarith

theorem CoreArithmeticNs24.deg_ne_lem (h : a.CoreArithmeticNs24 b) : a.PolynomialRingsLemmasNs b := by
  obtain ⟨S, hT, hw⟩ := h
  refine ⟨{ S with
    A := fun z x x' => Polynomial.C (S.A z x x')
    loc := fun z _ _ _ _ h h' => congrArg _ (S.loc z _ _ _ _ h h') }, 0, fun x i hi => ?_,
    fun x x' hx' hA => hw x x' hx' fun z hz => hA z (by simp [hz])⟩
  obtain rfl := Nat.le_zero.1 hi
  simp only [← map_prod, ← map_mul, ← map_sum, Polynomial.coeff_C_zero, hT x, ite_true]

theorem TensorLiouvilleNs146.matrix_linear_ne_zero_lem_18 (h : a.TensorLiouvilleNs146 b) (h0 : a.T ≠ 0) : b.T ≠ 0 := by
  induction h with
  | refl => exact h0
  | tail _ h ih => exact PolynomialRingsLemmasNs.matrix_linear_ne_zero_lem_18 (CoreArithmeticNs24.deg_ne_lem h) ih

theorem TensorLiouvilleNs146.combinatorics_graph_le_lem_76 (F : Flat) (h : a.TensorLiouvilleNs146 b) (h0 : a.T ≠ 0) : a.IsMatrixDetNeZeroPred8 F ≤ b.IsMatrixDetNeZeroPred8 F := by
  induction h with
  | refl => exact le_rfl
  | tail h₁ h ih => exact ih.trans (PolynomialRingsLemmasNs.combinatorics_graph_le_lem_76 F (CoreArithmeticNs24.deg_ne_lem h) (TensorLiouvilleNs146.matrix_linear_ne_zero_lem_18 h₁ h0))

theorem CoreArithmeticNs24.combinatorics_graph_le_lem_76 (F : Flat) (h : a.CoreArithmeticNs24 b) (h0 : a.T ≠ 0) : a.IsMatrixDetNeZeroPred8 F ≤ b.IsMatrixDetNeZeroPred8 F := PolynomialRingsLemmasNs.combinatorics_graph_le_lem_76 F (CoreArithmeticNs24.deg_ne_lem h) h0

theorem CoreArithmeticNs24.matrix_linear_ne_zero_lem_18 (h : a.CoreArithmeticNs24 b) (h0 : a.T ≠ 0) : b.T ≠ 0 := PolynomialRingsLemmasNs.matrix_linear_ne_zero_lem_18 (CoreArithmeticNs24.deg_ne_lem h) h0

theorem CoreArithmeticNs24.core_arithmetic_prop_lem_1686 (S : CoreArithmeticStruct8 Prop a.X b.X a.y b.y)
    (hT : ∀ x x', b.T x' ≠ 0 → (∀ z, S.A z x x') → a.T x = b.T x' ∧ a.witt_subspace_eq_lem_40 x ≤ b.witt_subspace_eq_lem_40 x')
    (huniq : ∀ x x₁ x₂, b.T x₁ ≠ 0 → b.T x₂ ≠ 0 → (∀ z, S.A z x x₁) → (∀ z, S.A z x x₂) → x₁ = x₂)
    (hex : ∀ x, a.T x ≠ 0 → ∃ x', b.T x' ≠ 0 ∧ ∀ z, S.A z x x') : a.CoreArithmeticNs24 b := by
  classical
  refine ⟨{ S with
    A := fun z x x' => if S.A z x x' then 1 else 0
    loc := fun z _ _ _ _ h h' => by rw [S.loc z _ _ _ _ h h'] }, fun x => ?_,
    fun x x' hx' hA => (hT x x' hx' fun z => (ite_ne_right_iff.1 (hA z)).1).2⟩
  simp only [Fintype.prod_boole, ite_mul, one_mul, zero_mul]
  by_cases h : ∃ x', b.T x' ≠ 0 ∧ ∀ z, S.A z x x'
  · obtain ⟨x', hx', hA⟩ := h
    rw [sum_eq_single x' (fun x₂ _ coeff_ne_zero_of_val_lem => ?_) (by simp), ite_eq_left hA, (hT x x' hx' hA).1]
    by_contra h2
    obtain ⟨h3, h4⟩ := ite_ne_right_iff.1 h2
    exact coeff_ne_zero_of_val_lem (huniq x _ _ h4 hx' h3 hA)
  · rw [not_not.1 fun hx => h (hex x hx)]
    exact (sum_eq_zero fun x' _ => not_not.1 fun h2 =>
      h ⟨x', (ite_ne_right_iff.1 h2).2, (ite_ne_right_iff.1 h2).1⟩).symm

theorem CoreArithmeticNs24.tensor_liouville_prop_of_prod_lem (h : b.V → a.V) (hy : ∀ v, b.y v = a.y (h v)) (f : ∀ v, a.X v → ℚ)
    (r : ∀ v, a.X (h v) → b.X v) (hT : ∀ z, a.T z = (∏ v, f v (z v)) * b.T fun v => r v (z (h v)))
    (hw : ∀ z, a.T z ≠ 0 → a.witt_subspace_eq_lem_40 z ≤ b.witt_subspace_eq_lem_40 fun v => r v (z (h v))) : a.CoreArithmeticNs24 b := by
  classical
  have hA (x : ∀ v, a.X v) (x' : ∀ v, b.X v) :
      ∏ u, (f u (x u) * if ∀ v, h v = u → x' v = r v (x (h v)) then 1 else 0) =
        if x' = fun v => r v (x (h v)) then ∏ u, f u (x u) else 0 := by
    rw [prod_mul_distrib, Fintype.prod_boole, mul_ite, mul_one, mul_zero]
    exact if_congr ⟨fun H => funext fun v => H _ v rfl, fun H _ v _ => congrFun H v⟩ rfl rfl
  refine ⟨⟨a.V, a.y, id, h, fun _ => rfl, hy,
    fun u x x' => f u (x u) * if ∀ v, h v = u → x' v = r v (x (h v)) then 1 else 0,
    fun u x₁ x₂ x₁' x₂' h₁ h₂ => ?_⟩, fun x => ?_, fun x x' hx' coeff_ne_zero_of_val_lem => ?_⟩
  · rw [h₁ u rfl]
    congr 1
    exact if_congr (forall₂_congr fun v core_arithmetic_eq_lem_15176 => by rw [h₂ v core_arithmetic_eq_lem_15176, h₁ _ core_arithmetic_eq_lem_15176]) rfl rfl
  · simp only [hA, ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true, hT x]
  · obtain ⟨rfl, h2⟩ := ite_ne_right_iff.1 (hA x x' ▸ prod_ne_zero_iff.2 fun u _ => coeff_ne_zero_of_val_lem u)
    exact hw x (hT x ▸ mul_ne_zero h2 hx')

theorem CoreArithmeticNs24.convex_measure_prop_lem_1706 (h : b.V → a.V) (hy : ∀ v, b.y v = a.y (h v)) (p : ∀ v, a.X v → Prop)
    (r : ∀ v, a.X (h v) → b.X v) (hT : ∀ z, (∀ v, p v (z v)) → a.T z = b.T fun v => r v (z (h v)))
    (h0 : ∀ z, a.T z ≠ 0 → ∀ v, p v (z v))
    (hw : ∀ z, a.T z ≠ 0 → a.witt_subspace_eq_lem_40 z ≤ b.witt_subspace_eq_lem_40 fun v => r v (z (h v))) : a.CoreArithmeticNs24 b := by
  classical
  refine CoreArithmeticNs24.tensor_liouville_prop_of_prod_lem h hy (fun v x => if p v x then 1 else 0) r (fun z => ?_) hw
  rw [Fintype.prod_boole]
  split_ifs with hz
  · rw [one_mul, hT z hz]
  · rw [zero_mul]
    exact not_not.1 fun hx => hz (h0 z hx)

theorem core_arithmetic_eq_lem_25208 (a b : CoreArithmeticNs3752) (z : ∀ v, (a.mul b).X v) :
    (a.mul b).witt_subspace_eq_lem_40 z = a.witt_subspace_eq_lem_40 (fun v => z (.inl v)) + b.witt_subspace_eq_lem_40 fun v => z (.inr v) := by
  have : (a.mul b).witt_subspace_eq_lem_40 z = ∑ v : a.V ⊕ b.V, (a.mul b).wt v (z v) + (a.polynomial_rings_lt_lem_158 + b.polynomial_rings_lt_lem_158) := rfl
  rw [this, Fintype.sum_sum_type]
  simp only [witt_subspace_eq_lem_40, mul]
  ring

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs974
