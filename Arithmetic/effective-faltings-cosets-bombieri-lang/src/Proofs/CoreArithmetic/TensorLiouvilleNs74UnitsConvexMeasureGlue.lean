module

public import Proofs.CoreArithmetic.TensorLiouvilleNs74TellCoreArithmeticTell

@[expose] public section

open Finset
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.TensorLiouvilleNs74
open Flat (PolynomialRingsNs1990)

variable (F : Flat) {q : ℕ}

abbrev ConvexMeasureGlueNs2 (n : Fin q → ℕ) : Type := ∀ r, Fin (n r)

theorem log_card_sum_eq_lem_4 {n : Fin q → ℕ} (hn : ∀ r, 0 < n r) :
    Real.log (Fintype.card (ConvexMeasureGlueNs2 n)) = ∑ r, Real.log (n r) := by
  rw [Fintype.card_pi, Nat.cast_prod, Real.log_prod fun r _ => by simpa using (hn r).ne']
  simp

open Classical in
def coreArithmeticDef_1374 (n : Fin q → ℕ) (p₀ : EuclideanPlaneR2) (p : Fin q → EuclideanPlaneR2) (c : ℝ) : TensorLiouvilleTellNs (ConvexMeasureGlueNs2 n) where
  L := Option (Fin q)
  X := Option.rec (∀ i, Fin (n i)) fun i => Fin (n i)
  prop_fld_1054 := Option.rec inferInstance fun _ => inferInstance
  T ω z := if z none = ω ∧ ∀ i, z (some i) = ω i then 1 else 0
  d o := o.elim p₀ p
  wt _ _ := 0
  polynomial_rings_lt_lem_158 := c

variable {n : Fin q → ℕ}

def IsCoreArithmeticEqPred2684 (p₀ : EuclideanPlaneR2) (p : Fin q → EuclideanPlaneR2) (c : ℝ) (ω : ConvexMeasureGlueNs2 n) : ∀ l, (coreArithmeticDef_1374 n p₀ p c).X l := Option.rec ω ω

theorem core_arithmetic_eq_lem_6112 (p₀ : EuclideanPlaneR2) (p : Fin q → EuclideanPlaneR2) (c : ℝ) : CoreArithmeticTellNs (coreArithmeticDef_1374 n p₀ p c) (IsCoreArithmeticEqPred2684 p₀ p c) := by
  refine core_arithmetic_prop_lem_3556 (fun ω => ite_eq_left ⟨rfl, fun _ => rfl⟩) fun ω z hz => ?_
  have h : z none = ω ∧ ∀ i, z (some i) = ω i := not_not.1 fun coeff_ne_zero_of_val_lem => hz (ite_eq_right coeff_ne_zero_of_val_lem)
  funext l
  rcases l with _ | r
  exacts [h.1, h.2 r]

theorem core_arithmetic_eq_lem_656 (p₀ : EuclideanPlaneR2) (p : Fin q → EuclideanPlaneR2) (c : ℝ) (x) : (coreArithmeticDef_1374 n p₀ p c).witt_subspace_eq_lem_40 x = c :=
  (congrArg (· + c) sum_const_zero).trans (zero_add c)

section units
variable {U : Type} [Fintype U] [DecidableEq U]

def matrix_linear_le_lem_16 (n : Fin q → ℕ) (y : Fin q → U → EuclideanPlaneR2) : CoreArithmeticNs3752 where
  V := Fin q × U
  X v := Fin (n v.1)
  T x := ∑ ω : ConvexMeasureGlueNs2 n, haveI := Classical.propDecidable (x = fun v : Fin q × U => ω v.1)
    if x = fun v : Fin q × U => ω v.1 then 1 else 0
  y v := y v.1 v.2
  wt _ _ := 0
  polynomial_rings_lt_lem_158 := 0

theorem core_arithmetic_eq_lem_17772 (y : Fin q → U → EuclideanPlaneR2) :
    CoreArithmeticNs882 (matrix_linear_le_lem_16 n y) (fun _ : ConvexMeasureGlueNs2 n => 1) fun ω (v : Fin q × U) => ω v.1 := fun _ => rfl

theorem log_exp_card_eq_zero_lem (y : Fin q → U → EuclideanPlaneR2) (x) : (matrix_linear_le_lem_16 n y).witt_subspace_eq_lem_40 x = 0 := (add_zero _).trans sum_const_zero

theorem log_exp_card_eq_lem_10 [Nonempty U] (M : Type) [Fintype M] [Nonempty M] (y : U → EuclideanPlaneR2) (G : ℝ) :
    (CoreArithmeticNs3752.tensor_liouville_prop_lem_2 M y).ex F G = Real.exp (PolynomialRingsNs1990 y * Real.log (Fintype.card M) / G) := by
  have hT : (CoreArithmeticNs3752.tensor_liouville_prop_lem_2 M y).T ≠ 0 := fun h =>
    one_ne_zero ((ite_eq_left fun _ _ => rfl).symm.trans (congrFun h fun _ => Classical.arbitrary M))
  rw [CoreArithmeticNs3752.ex, ite_eq_right hT, CoreArithmeticNs3752.log_card_eq_lem_20]

theorem core_arithmetic_eq_lem_18114 (n : Fin 0 → ℕ) (y : Fin 0 → U → EuclideanPlaneR2) {G : ℝ} (hG : 0 < G) : (matrix_linear_le_lem_16 n y).ex F G = 1 := by
  have h := (core_arithmetic_eq_lem_3736 Unit fun _ : Unit => (0 : EuclideanPlaneR2)).tensor_liouville_eq_of_matrix_lem (Equiv.ofUnique (ConvexMeasureGlueNs2 n) Unit)
  have h_le_hyp_7034 : ∀ x, (CoreArithmeticNs3752.tensor_liouville_prop_lem_2 Unit fun _ : Unit => (0 : EuclideanPlaneR2)).witt_subspace_eq_lem_40 x = 0 := fun _ => (add_zero _).trans sum_const_zero
  have h1 := (core_arithmetic_eq_lem_17772 y).IsAbsExistsPred156 h (fun v : Fin 0 × U => v.1.elim0) fun _ =>
    ((log_exp_card_eq_zero_lem y _).trans (h_le_hyp_7034 _).symm).le
  have h2 := h.IsAbsExistsPred156 (core_arithmetic_eq_lem_17772 y) (fun _ _ _ _ => rfl) fun _ => ((log_exp_card_eq_zero_lem y _).trans (h_le_hyp_7034 _).symm).ge
  rw [le_antisymm (h1.combinatorics_graph_le_lem_722 F hG) (h2.combinatorics_graph_le_lem_722 F hG), log_exp_card_eq_lem_10]
  simp

theorem core_arithmetic_eq_lem_18474 [Nonempty U] (n : Fin (q + 1) → ℕ) (y : Fin (q + 1) → U → EuclideanPlaneR2) {G : ℝ} (hG : 0 < G) :
    (matrix_linear_le_lem_16 n y).ex F G = (CoreArithmeticNs3752.tensor_liouville_prop_lem_2 (Fin (n 0)) (y 0)).ex F G * (matrix_linear_le_lem_16 (Fin.tail n) (Fin.tail y)).ex F G := by
  have h := ((core_arithmetic_eq_lem_3736 (Fin (n 0)) (y 0)).mul (core_arithmetic_eq_lem_17772 (n := Fin.tail n) (Fin.tail y))).tensor_liouville_eq_of_matrix_lem
    (Fin.consEquiv fun r => Fin (n r)).symm
  have hμ : ((fun _ : Fin (n 0) × ConvexMeasureGlueNs2 (Fin.tail n) => (1 : ℚ) * 1) ∘ (Fin.consEquiv fun r => Fin (n r)).symm) =
      fun _ => 1 := funext fun _ => mul_one 1
  erw [hμ] at h
  have h_le_hyp_7034 : ∀ x, ((CoreArithmeticNs3752.tensor_liouville_prop_lem_2 (Fin (n 0)) (y 0)).mul (matrix_linear_le_lem_16 (Fin.tail n) (Fin.tail y))).witt_subspace_eq_lem_40 x = 0 := fun x => by
    refine (congrArg₂ (· + ·) (sum_eq_zero ?_) (add_zero 0)).trans (add_zero 0)
    rintro (v | v) - <;> rfl
  have h1 := (core_arithmetic_eq_lem_17772 y).IsAbsExistsPred156 h ?_ fun _ => ((log_exp_card_eq_zero_lem y _).trans (h_le_hyp_7034 _).symm).le
  have h2 := h.IsAbsExistsPred156 (core_arithmetic_eq_lem_17772 y) ?_ fun _ => ((log_exp_card_eq_zero_lem y _).trans (h_le_hyp_7034 _).symm).ge
  · rw [le_antisymm (h1.combinatorics_graph_le_lem_722 F hG) (h2.combinatorics_graph_le_lem_722 F hG), CoreArithmeticNs3752.exp_eq_zero_lem_6]
  · rintro (u | ⟨r, u⟩) ω ω' hω
    exacts [hω (0, u) rfl, hω (r.succ, u) rfl]
  · rintro ⟨r, u⟩ ω ω' hω
    induction r using Fin.cases with
    | zero => exact hω (.inl u) rfl
    | succ r => exact hω (.inr (r, u)) rfl

theorem log_exp_sum_eq_lem_2 [Nonempty U] (hn : ∀ r, 0 < n r) (y : Fin q → U → EuclideanPlaneR2) {G : ℝ} (hG : 0 < G) :
    (matrix_linear_le_lem_16 n y).ex F G = Real.exp ((∑ r, PolynomialRingsNs1990 (y r) * Real.log (n r)) / G) := by
  induction q with
  | zero => simp [core_arithmetic_eq_lem_18114 F n y hG]
  | succ q ih =>
    have : Nonempty (Fin (n 0)) := ⟨⟨0, hn 0⟩⟩
    rw [core_arithmetic_eq_lem_18474 F n y hG, log_exp_card_eq_lem_10, ih (n := Fin.tail n) (fun r => hn r.succ), Fin.sum_univ_succ, add_div, Real.exp_add,
      Fintype.card_fin]
    rfl
end units

theorem log_exp_sum_eq_lem (hn : ∀ r, 0 < n r) (s : ℝ) (p₀ p₀' : EuclideanPlaneR2) (p p' : Fin q → EuclideanPlaneR2) (c c' : ℝ) {G : ℝ}
    (hG : 0 < G) :
    (mvpoly_poly_eq_lem_28 s (coreArithmeticDef_1374 n p₀' p' c') (coreArithmeticDef_1374 n p₀ p c)).ex F G = Real.exp ((c' + c +
      ∑ r, (PolynomialRingsNs1990 ![p₀, p r, p₀' + !₂[0, s], p' r + !₂[0, s]] - s) * Real.log (n r)) / G) := by
  let y : Fin q → Fin 4 → EuclideanPlaneR2 := fun r => ![p₀, p r, p₀' + !₂[0, s], p' r + !₂[0, s]]
  have hp := core_arithmetic_eq_lem_1196 s (core_arithmetic_eq_lem_6112 (n := n) p₀' p' c') (core_arithmetic_eq_lem_6112 p₀ p c)
  have hu := (core_arithmetic_eq_lem_17772 (n := n) y).up (c' + c - s * Real.log (Fintype.card (ConvexMeasureGlueNs2 n)))
  have h_le_hyp_7034 : ∀ ω x, (mvpoly_poly_eq_lem_28 s (coreArithmeticDef_1374 n p₀' p' c') (coreArithmeticDef_1374 n p₀ p c)).witt_subspace_eq_lem_40 (IsCoreArithmeticEqPred2060 s (IsCoreArithmeticEqPred2684 p₀' p' c') (IsCoreArithmeticEqPred2684 p₀ p c) ω) =
      ((matrix_linear_le_lem_16 n y).up (c' + c - s * Real.log (Fintype.card (ConvexMeasureGlueNs2 n)))).witt_subspace_eq_lem_40 x := fun ω x => by
    rw [log_card_eq_lem_30, core_arithmetic_eq_lem_656, core_arithmetic_eq_lem_656]
    exact (((core_arithmetic_eq_lem_6570 _ _ x).trans (congrArg (· + _) (log_exp_card_eq_zero_lem y x))).trans (zero_add _)).symm
  have h1 := hp.IsAbsExistsPred156 hu ?_ fun _ => (h_le_hyp_7034 _ _).le
  have h2 := hu.IsAbsExistsPred156 hp ?_ fun _ => (h_le_hyp_7034 _ _).ge
  · rw [le_antisymm (h1.combinatorics_graph_le_lem_722 F hG) (h2.combinatorics_graph_le_lem_722 F hG), CoreArithmeticNs3752.exp_eq_zero_lem, log_exp_sum_eq_lem_2 F hn y hG, ← Real.exp_add, ← add_div,
      log_card_sum_eq_lem_4 hn]
    simp only [sub_mul, sum_sub_distrib, mul_sum, y]
    congr 2
    ring
  · rintro ⟨r, u⟩ ω ω' hω
    fin_cases u
    exacts [congrFun (hω (.inr none) rfl) r, hω (.inr (some r)) rfl, congrFun (hω (.inl none) rfl) r,
      hω (.inl (some r)) rfl]
  · rintro ((_ | r) | _ | r) ω ω' hω
    exacts [funext fun r => hω (r, 2) rfl, hω (r, 3) rfl, funext fun r => hω (r, 0) rfl, hω (r, 1) rfl]

theorem core_arithmetic_le_of_matrix_lem_46 {ι κ : Type} [Fintype ι] [Fintype κ] (s : ℝ) (m : Matrix κ ι ℚ) (p₀ : EuclideanPlaneR2)
    (p p' : ι → Fin q → EuclideanPlaneR2) (c c' : ι → ℝ) (t t' : κ → Fin q → EuclideanPlaneR2) (d d' : κ → ℝ) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) {G : ℝ} (hG : 0 < G) :
    (poly_exists_lem_16 s (fun k => coreArithmeticDef_1374 n p₀ ((1 - θ) • t k + θ • t' k) ((1 - θ) * d k + θ * d' k))
        (fun i => coreArithmeticDef_1374 n p₀ ((1 - θ) • p i + θ • p' i) ((1 - θ) * c i + θ * c' i)) m).ex F G ≤
      (poly_exists_lem_16 s (fun k => coreArithmeticDef_1374 n p₀ (t k) (d k)) (fun i => coreArithmeticDef_1374 n p₀ (p i) (c i)) m).ex F G ^ (1 - θ) *
        (poly_exists_lem_16 s (fun k => coreArithmeticDef_1374 n p₀ (t' k) (d' k)) (fun i => coreArithmeticDef_1374 n p₀ (p' i) (c' i)) m).ex F G ^ θ := by
  let P := poly_exists_lem_16 s (fun k => coreArithmeticDef_1374 n p₀ (t k) (d k)) (fun i => coreArithmeticDef_1374 n p₀ (p i) (c i)) m
  let P' := poly_exists_lem_16 s (fun k => coreArithmeticDef_1374 n p₀ (t' k) (d' k)) (fun i => coreArithmeticDef_1374 n p₀ (p' i) (c' i)) m
  let h_eq_hyp_1222 := poly_exists_lem_16 s (fun k => coreArithmeticDef_1374 n p₀ ((1 - θ) • t k + θ • t' k) ((1 - θ) * d k + θ * d' k))
    (fun i => coreArithmeticDef_1374 n p₀ ((1 - θ) • p i + θ • p' i) ((1 - θ) * c i + θ * c' i)) m
  let y' : P.V → EuclideanPlaneR2 := P'.y
  let w' : ∀ v, P.X v → ℝ := P'.wt
  have h_step_hyp_16344 : ∀ x : EuclideanPlaneR2, x = (1 - θ) • x + θ • x := fun x => by module
  have hy : h_eq_hyp_1222.y = (1 - θ) • P.y + θ • y' := by
    funext v
    rcases v with (_ | ⟨k, _ | r⟩) | _ | ⟨i, _ | r⟩
    · exact h_step_hyp_16344 _
    · exact h_step_hyp_16344 _
    · change (1 - θ) • t k r + θ • t' k r + !₂[0, s] = (1 - θ) • (t k r + !₂[0, s]) + θ • (t' k r + !₂[0, s])
      module
    · exact h_step_hyp_16344 _
    · exact h_step_hyp_16344 _
    · rfl
  have witt_subspace_eq_zero_lem_174 : ∀ {X : Type} (o : Option X), o.elim (0 : ℝ) (fun _ => 0) =
      (1 - θ) * o.elim (0 : ℝ) (fun _ => 0) + θ * o.elim (0 : ℝ) fun _ => 0 := by
    rintro X (_ | x) <;> simp
  have hw : h_eq_hyp_1222.wt = (1 - θ) • P.wt + θ • w' := by
    funext v x
    rcases v with (_ | ⟨k, l⟩) | _ | ⟨i, l⟩
    exacts [rfl, witt_subspace_eq_zero_lem_174 x, rfl, witt_subspace_eq_zero_lem_174 x]
  have h0 : h_eq_hyp_1222.polynomial_rings_lt_lem_158 = (1 - θ) * P.polynomial_rings_lt_lem_158 + θ * P.polynomial_rings_lt_lem_158 := by
    change P.polynomial_rings_lt_lem_158 = _
    ring
  have h := CoreArithmeticNs3752.combinatorics_graph_le_lem_906 F P P.y y' P.wt w' P.polynomial_rings_lt_lem_158 P.polynomial_rings_lt_lem_158 hθ hG
  rw [← hy, ← hw, ← h0] at h
  exact h

end PlacedTensorLiouville.LiouvilleMeasureExtraction.TensorLiouvilleNs74
