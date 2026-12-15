module

public import Proofs.CoreArithmetic.TensorLiouvilleNs74TellCoreArithmeticTellPart2

@[expose] public section

open Finset
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.TensorLiouvilleNs74
open Flat (PolynomialRingsNs1990)

variable (F : Flat) {q : ℕ}

abbrev ConvexMeasureGlueNs2 (n : Fin q → ℕ) : Type := ∀ r, Fin (n r)

theorem log_card_sum_eq_lem_4 {n : Fin q → ℕ} (hn : ∀ r, 0 < n r) :
    Real.log (Fintype.card (ConvexMeasureGlueNs2 n)) = ∑ r, Real.log (n r) := by
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin, Nat.cast_prod]
  exact Real.log_prod fun r _ => by exact_mod_cast (hn r).ne'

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

def IsCoreArithmeticEqPred2684 (p₀ : EuclideanPlaneR2) (p : Fin q → EuclideanPlaneR2) (c : ℝ) (ω : ConvexMeasureGlueNs2 n) : ∀ l, (coreArithmeticDef_1374 n p₀ p c).X l :=
  Option.rec ω ω

theorem core_arithmetic_eq_lem_6112 (p₀ : EuclideanPlaneR2) (p : Fin q → EuclideanPlaneR2) (c : ℝ) : CoreArithmeticTellNs (coreArithmeticDef_1374 n p₀ p c) (IsCoreArithmeticEqPred2684 p₀ p c) := by
  refine core_arithmetic_prop_lem_3556 (fun ω => by simp [coreArithmeticDef_1374, IsCoreArithmeticEqPred2684]) fun ω z h => ?_
  simp only [coreArithmeticDef_1374] at h
  split_ifs at h with hz
  · funext o
    cases o with
    | none => exact hz.1
    | some i => exact hz.2 i
  · exact absurd rfl h

theorem core_arithmetic_eq_lem_656 (p₀ : EuclideanPlaneR2) (p : Fin q → EuclideanPlaneR2) (c : ℝ) (x) : (coreArithmeticDef_1374 n p₀ p c).witt_subspace_eq_lem_40 x = c := by
  simp [TensorLiouvilleTellNs.witt_subspace_eq_lem_40, coreArithmeticDef_1374]

private theorem core_arithmetic_eq_lem_14824 {S : Type} [Fintype S] {μ : S → ℚ} {a b : CoreArithmeticNs3752} {φ : S → ∀ v, a.X v}
    {ψ : S → ∀ v, b.X v} (ha : CoreArithmeticNs882 a μ φ) (hb : CoreArithmeticNs882 b μ ψ)
    (hab : ∀ v, CoreArithmeticNs3734 b ψ (a.y v) fun s => φ s v) (hba : ∀ v, CoreArithmeticNs3734 a φ (b.y v) fun s => ψ s v)
    (hw : ∀ s, a.witt_subspace_eq_lem_40 (φ s) = b.witt_subspace_eq_lem_40 (ψ s)) {G : ℝ} (hG : 0 < G) : a.ex F G = b.ex F G :=
  le_antisymm (by simpa using ha.combinatorics_graph_le_lem_722 hb hab (c := 0) (fun s => by simp [hw]) F hG)
    (by simpa using hb.combinatorics_graph_le_lem_722 ha hba (c := 0) (fun s => by simp [hw]) F hG)

private theorem supp_sum_eq_zero_lem_8 {a : CoreArithmeticNs3752} (hw : ∀ v x, a.wt v x = 0) (h0 : a.polynomial_rings_lt_lem_158 = 0) (x) : a.witt_subspace_eq_lem_40 x = 0 := by
  simp [CoreArithmeticNs3752.witt_subspace_eq_lem_40, hw, h0]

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
    CoreArithmeticNs882 (matrix_linear_le_lem_16 n y) (fun _ : ConvexMeasureGlueNs2 n => 1) fun ω (v : Fin q × U) => ω v.1 :=
  fun _ => rfl

theorem log_exp_card_eq_zero_lem (y : Fin q → U → EuclideanPlaneR2) (x) : (matrix_linear_le_lem_16 n y).witt_subspace_eq_lem_40 x = 0 := by
  simp [CoreArithmeticNs3752.witt_subspace_eq_lem_40, matrix_linear_le_lem_16]

theorem log_exp_card_eq_lem_10 [Nonempty U] (M : Type) [Fintype M] [Nonempty M] (y : U → EuclideanPlaneR2) (G : ℝ) :
    (CoreArithmeticNs3752.tensor_liouville_prop_lem_2 M y).ex F G = Real.exp (PolynomialRingsNs1990 y * Real.log (Fintype.card M) / G) := by
  obtain ⟨m⟩ := ‹Nonempty M›
  have hT : (CoreArithmeticNs3752.tensor_liouville_prop_lem_2 M y).T ≠ 0 := fun h => by
    have := congrFun h fun _ => m
    simp [CoreArithmeticNs3752.tensor_liouville_prop_lem_2] at this
    exact one_ne_zero this
  rw [CoreArithmeticNs3752.exp_eq_zero_lem_12 F G hT, CoreArithmeticNs3752.log_card_eq_lem_20]

theorem core_arithmetic_eq_lem_18114 (n : Fin 0 → ℕ) (y : Fin 0 → U → EuclideanPlaneR2) {G : ℝ} (hG : 0 < G) :
    (matrix_linear_le_lem_16 n y).ex F G = 1 := by
  have hb := (core_arithmetic_eq_lem_3736 Unit fun _ : Unit => (0 : EuclideanPlaneR2)).tensor_liouville_eq_of_matrix_lem (Equiv.ofUnique (ConvexMeasureGlueNs2 n) Unit)
  rw [core_arithmetic_eq_lem_14824 F (core_arithmetic_eq_lem_17772 y) hb (fun _ s s' _ => by rw [Subsingleton.elim s s'])
    (fun _ s s' _ => by rw [Subsingleton.elim s s'])
    (fun _ => (supp_sum_eq_zero_lem_8 (fun _ _ => rfl) rfl _).trans (supp_sum_eq_zero_lem_8 (fun _ _ => rfl) rfl _).symm) hG,
    log_exp_card_eq_lem_10]
  simp

theorem core_arithmetic_eq_lem_18474 [Nonempty U] (n : Fin (q + 1) → ℕ) (y : Fin (q + 1) → U → EuclideanPlaneR2) {G : ℝ}
    (hG : 0 < G) : (matrix_linear_le_lem_16 n y).ex F G =
      (CoreArithmeticNs3752.tensor_liouville_prop_lem_2 (Fin (n 0)) (y 0)).ex F G * (matrix_linear_le_lem_16 (Fin.tail n) (Fin.tail y)).ex F G := by
  have hb := (core_arithmetic_eq_lem_3736 (Fin (n 0)) (y 0)).mul (core_arithmetic_eq_lem_17772 (n := Fin.tail n) (Fin.tail y))
  simp only [mul_one] at hb
  have ha := (core_arithmetic_eq_lem_17772 (n := n) y).tensor_liouville_eq_of_matrix_lem (Fin.consEquiv fun r => Fin (n r))
  rw [← CoreArithmeticNs3752.exp_eq_zero_lem_6, core_arithmetic_eq_lem_14824 F ha hb ?_ ?_ (fun _ => (supp_sum_eq_zero_lem_8 (fun _ _ => rfl) rfl _).trans
    (supp_sum_eq_zero_lem_8 (by rintro (v | v) x <;> rfl) (by simp [CoreArithmeticNs3752.mul, CoreArithmeticNs3752.tensor_liouville_prop_lem_2, matrix_linear_le_lem_16]) _).symm) hG]
  · rintro ⟨r, u⟩
    cases r using Fin.cases with
    | zero => exact fun s s' hs => hs (.inl u) rfl
    | succ r => exact fun s s' hs => hs (.inr (r, u)) rfl
  · rintro (u | ⟨r, u⟩) s s' hs
    · exact hs (0, u) rfl
    · exact hs (r.succ, u) rfl

theorem log_exp_sum_eq_lem_2 [Nonempty U] (hn : ∀ r, 0 < n r) (y : Fin q → U → EuclideanPlaneR2) {G : ℝ} (hG : 0 < G) :
    (matrix_linear_le_lem_16 n y).ex F G = Real.exp ((∑ r, PolynomialRingsNs1990 (y r) * Real.log (n r)) / G) := by
  induction q with
  | zero => simp [core_arithmetic_eq_lem_18114 F n y hG]
  | succ q ih =>
    have : Nonempty (Fin (n 0)) := ⟨⟨0, hn 0⟩⟩
    rw [core_arithmetic_eq_lem_18474 F n y hG, log_exp_card_eq_lem_10, ih (n := Fin.tail n) (fun r => hn r.succ),
      Fin.sum_univ_succ, add_div, Real.exp_add, Fintype.card_fin]
    rfl
end units

theorem log_exp_sum_eq_lem (hn : ∀ r, 0 < n r) (s : ℝ) (p₀ p₀' : EuclideanPlaneR2) (p p' : Fin q → EuclideanPlaneR2) (c c' : ℝ)
    {G : ℝ} (hG : 0 < G) :
    (mvpoly_poly_eq_lem_28 s (coreArithmeticDef_1374 n p₀' p' c') (coreArithmeticDef_1374 n p₀ p c)).ex F G = Real.exp ((c' + c +
      ∑ r, (PolynomialRingsNs1990 ![p₀, p r, p₀' + !₂[0, s], p' r + !₂[0, s]] - s) * Real.log (n r)) / G) := by
  have ha := core_arithmetic_eq_lem_1196 s (core_arithmetic_eq_lem_6112 (n := n) p₀' p' c') (core_arithmetic_eq_lem_6112 p₀ p c)
  have hb := (core_arithmetic_eq_lem_17772 (n := n) fun r => ![p₀, p r, p₀' + !₂[0, s], p' r + !₂[0, s]]).up
    (c' + c - s * Real.log (Fintype.card (ConvexMeasureGlueNs2 n)))
  rw [core_arithmetic_eq_lem_14824 F ha hb ?_ ?_ ?_ hG, CoreArithmeticNs3752.exp_eq_zero_lem, log_exp_sum_eq_lem_2 F hn _ hG, log_card_sum_eq_lem_4 hn,
    ← Real.exp_add, ← add_div]
  · congr 2
    simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  · rintro ((_ | r) | (_ | r)) ω ω' hs
    · exact funext fun r => hs (r, 2) rfl
    · exact hs (r, 3) rfl
    · exact funext fun r => hs (r, 0) rfl
    · exact hs (r, 1) rfl
  · rintro ⟨r, j⟩ ω ω' hs
    fin_cases j
    · exact congrFun (hs (.inr none) rfl) r
    · exact hs (.inr (some r)) rfl
    · exact congrFun (hs (.inl none) rfl) r
    · exact hs (.inl (some r)) rfl
  · intro ω
    rw [log_card_eq_lem_30, core_arithmetic_eq_lem_656, core_arithmetic_eq_lem_656]
    simp [CoreArithmeticNs3752.witt_subspace_eq_lem_40, CoreArithmeticNs3752.up, matrix_linear_le_lem_16]

theorem core_arithmetic_le_of_matrix_lem_46 {ι κ : Type} [Fintype ι] [Fintype κ] (s : ℝ) (m : Matrix κ ι ℚ)
    (p₀ : EuclideanPlaneR2) (p p' : ι → Fin q → EuclideanPlaneR2) (c c' : ι → ℝ) (t t' : κ → Fin q → EuclideanPlaneR2) (d d' : κ → ℝ)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) {G : ℝ} (hG : 0 < G) :
    (poly_exists_lem_16 s (fun k => coreArithmeticDef_1374 n p₀ ((1 - θ) • t k + θ • t' k) ((1 - θ) * d k + θ * d' k))
        (fun i => coreArithmeticDef_1374 n p₀ ((1 - θ) • p i + θ • p' i) ((1 - θ) * c i + θ * c' i)) m).ex F G ≤
      (poly_exists_lem_16 s (fun k => coreArithmeticDef_1374 n p₀ (t k) (d k)) (fun i => coreArithmeticDef_1374 n p₀ (p i) (c i)) m).ex F G
          ^ (1 - θ) *
        (poly_exists_lem_16 s (fun k => coreArithmeticDef_1374 n p₀ (t' k) (d' k)) (fun i => coreArithmeticDef_1374 n p₀ (p' i) (c' i)) m).ex F G
          ^ θ := by
  let P := poly_exists_lem_16 s (fun k => coreArithmeticDef_1374 n p₀ (t k) (d k)) (fun i => coreArithmeticDef_1374 n p₀ (p i) (c i)) m
  let P' := poly_exists_lem_16 s (fun k => coreArithmeticDef_1374 n p₀ (t' k) (d' k)) (fun i => coreArithmeticDef_1374 n p₀ (p' i) (c' i)) m
  convert CoreArithmeticNs3752.combinatorics_graph_le_lem_906 F P P.y P'.y P.wt P'.wt P.polynomial_rings_lt_lem_158 P'.polynomial_rings_lt_lem_158 hθ hG using 3
  · simp only [P, P', poly_exists_lem_16, core_arithmetic_eq_of_matrix_zmod_lem, CoreArithmeticNs3752.up, CoreArithmeticNs3752.core_arithmetic_mem_lem_676]
    congr 1
    · funext v
      erw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply]
      rcases v with (_ | ⟨k, _ | r⟩) | (_ | ⟨i, _ | r⟩) <;>
        simp only [Sum.elim_inl, Sum.elim_inr, TensorLiouvilleTellNs.core_arithmetic_eq_lem_17920, coreArithmeticDef_1374, Option.elim_none, Option.elim_some,
          Pi.add_apply, Pi.smul_apply] <;> module
    · funext v x
      rcases v with (_ | ⟨k, _ | r⟩) | (_ | ⟨i, _ | r⟩) <;> first
        | rfl | cases x <;> exact (by ring : (0 : ℝ) = (1 - θ) * 0 + θ * 0)
    · simp [TensorLiouvilleTellNs.core_arithmetic_eq_lem_17920]
      ring
  · rfl
  · rfl

end PlacedTensorLiouville.LiouvilleMeasureExtraction.TensorLiouvilleNs74
