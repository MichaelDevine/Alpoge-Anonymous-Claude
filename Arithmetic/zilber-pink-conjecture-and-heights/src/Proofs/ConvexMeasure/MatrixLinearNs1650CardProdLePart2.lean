module

public import Proofs.ConvexMeasure.HeightsAbsPart2
public import Proofs.CoreArithmetic.MatrixLinearNs1650PrimeZmod28
import Proofs.ConvexMeasure.ConvexMeasureFramesNsFramesAbsLt332Part2

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
set_option linter.unusedSectionVars false

noncomputable section

namespace PlacedTensorLiouville.MatrixLinearNs1650
open Heights ConvexMeasureFramesNs

def card_prod_le_lem_38 (R : ConvexMeasureNs2052) (τ : Fin 7 → ℝ≥0) : MatrixLinearNs1586 R.n → ℕ → ℝ
  | (β, false) => fun i => τ β.core_arithmetic_mem_lem_6 * R.J i
  | (_, true) => R.logDef_22

variable {R : ConvexMeasureNs2052} {τ : Fin 7 → ℝ≥0} {Z : MatrixLinearNs1586 R.n → convexMeasureDef_416} {y : ArtinGaloisNs1088 convexMeasureDef_58}

private theorem convex_measure_eq_lem_3474 (hτ : ∀ l, 0 < τ l ∧ τ l < 2) (α : MatrixLinearNs1586 R.n) :
    R.ConvexMeasureNs764 (card_prod_le_lem_38 R τ α) ∧ R.matrix_linear_le_lem_4 (card_prod_le_lem_38 R τ α) = IsCoreArithmeticExistsPred22 (fun β => τ β.core_arithmetic_mem_lem_6) 0 α := by
  rcases α with ⟨β, _ | _⟩
  · obtain ⟨h1, h2⟩ :=
      convex_measure_eq_lem_4292 (R := R) (t := τ β.core_arithmetic_mem_lem_6) (mod_cast (hτ β.core_arithmetic_mem_lem_6).1) (mod_cast (hτ β.core_arithmetic_mem_lem_6).2)
    exact ⟨h1, by simpa [card_prod_le_lem_38, IsCoreArithmeticExistsPred22] using h2⟩
  · exact ⟨convex_measure_eq_zero_lem_470.1, by simpa [card_prod_le_lem_38, IsCoreArithmeticExistsPred22] using (convex_measure_eq_zero_lem_470 (R := R)).2⟩

private theorem convex_measure_prop_lem_1728 {σ : Type} [Fintype σ] {V : σ → convexMeasureDef_416} {z : σ → ℕ → ℝ} (h : R.ConvexMeasureNs52 V z)
    (α : σ) : R.ConvexMeasureNs40 (V α) (z α) :=
  h.comp ⟨fun _ : Unit => α, fun _ _ _ => Subsingleton.elim _ _⟩

theorem convex_measure_exists_lem_122 (R : ConvexMeasureNs2052) (hτ : ∀ l, 0 < τ l ∧ τ l < 2) :
    ∃ Z, R.ConvexMeasureNs52 Z (card_prod_le_lem_38 R τ) :=
  let ⟨V, hV, _⟩ :=
    ConvexMeasureNs2052.convex_measure_eq_lem_696 (Z := fun e : Empty => e.elim) (·.elim) (convex_measure_eq_lem_3474 hτ · |>.1)
  ⟨V, hV⟩

theorem convex_measure_lt_lem_306 (hτ : ∀ l, 0 < τ l) (y : ArtinGaloisNs1088 ℤ) : ConvexMeasureNs1540 R τ fun l => (y l : convexMeasureDef_58) := fun l =>
  ⟨ConvexMeasureNs2052.abs_eq_lem_138 (y l), by
    simpa [ConvexMeasureNs2052.matrix_linear_le_lem_4, ConvexMeasureNs2052.artin_galois_eventually_lem_6 (tendsto_log_abs_eq_lem_6 (y l))] using hτ l⟩

theorem convex_measure_eq_lem_3344 (hτ : ∀ l, 0 < τ l) : ConvexMeasureNs1540 R τ 0 := by
  convert convex_measure_lt_lem_306 (R := R) hτ 0 using 1

private theorem convex_measure_prop_lem_932 (hy : ConvexMeasureNs1540 R τ y) {V : MatrixLinearNs1586 R.n → convexMeasureDef_416} (h : R.ConvexMeasureNs52 V (card_prod_le_lem_38 R τ))
    (β : WittSubspaceNs122 R.n) : R.ConvexMeasureNs52 (ConvexMeasureNs1616.wittSubspaceDef_454 (β, false) (β, true) (y β.core_arithmetic_mem_lem_6) V) (card_prod_le_lem_38 R τ) :=
  ConvexMeasureNs1616.convex_measure_prop_of_exp_abs_lem_4 h (by simp) <| by
    simpa [card_prod_le_lem_38] using exp_abs_eventually_of_tendsto_log_lem (tendsto_log_abs_eq_lem (hy β.core_arithmetic_mem_lem_6).1) (hy β.core_arithmetic_mem_lem_6).2

theorem convex_measure_eq_lem_1368 (h : R.ConvexMeasureNs52 Z (card_prod_le_lem_38 R τ)) (hy : ConvexMeasureNs1540 R τ y) : R.ConvexMeasureNs52 (matrix_linear_exists_lem y Z) (card_prod_le_lem_38 R τ) :=
  convex_measure_prop_lem_1360 (P := fun V => R.ConvexMeasureNs52 V (card_prod_le_lem_38 R τ)) h fun _ β hV => convex_measure_prop_lem_932 hy hV β

private theorem convex_measure_eq_lem_4382 (h : R.ConvexMeasureNs52 Z (card_prod_le_lem_38 R τ)) (hy : ConvexMeasureNs1540 R τ y) : ConvexMeasureNs1562.ConvexMeasureNs1988 R (matrix_linear_exists_lem y Z) :=
  .convex_measure_eq_lem_6540 (convex_measure_eq_lem_1368 h hy)

theorem convex_measure_eq_lem_3522 {E} (h : R.ConvexMeasureNs1482 Z E) :
    R.ConvexMeasureNs1482 (matrix_linear_exists_lem y Z) fun p => matrix_linear_exists_lem (tensor_liouville_le_lem_2 p.1 ((p.2 : ℕ) ^ R.n) y) (E p) := by
  convert ConvexMeasureIndexNs.convex_measure_eq_of_prime_surj_lem h (fun p => convexMeasureDef_576 (tensor_liouville_le_lem_2 p.1 ((p.2 : ℕ) ^ R.n) y))
    (.of_forall fun p => surj_iff_lem_34 _) (fun p ω => ?_) using 1 <;>
    [funext p ⟨β, b⟩ ω; funext ⟨β, b⟩] <;> cases b <;> simp [matrix_linear_exists_lem, convexMeasureDef_576, tensor_liouville_le_lem_2]

variable {a b c : ℕ → ℕ} (W : ConvexMeasureNs908 R a b c)

def convexMeasureDef_606 (Z : MatrixLinearNs1586 R.n → convexMeasureDef_416) (y : ArtinGaloisNs1088 convexMeasureDef_58) (s t : WittSubspaceNs122 R.n → ℝ≥0) : W.X := W.K (matrix_linear_exists_lem y Z) (wt s t)

def IsConvexMeasureLtPred (τ : Fin 7 → ℝ≥0) (Z : MatrixLinearNs1586 R.n → convexMeasureDef_416) (y : ArtinGaloisNs1088 convexMeasureDef_58) : W.X := convexMeasureDef_606 W Z y (fun β => τ β.core_arithmetic_mem_lem_6) 0

variable {W} (hn : 0 < R.n) (hτ : ∀ l, 0 < τ l ∧ τ l < 2) (h : R.ConvexMeasureNs52 Z (card_prod_le_lem_38 R τ))
  (hy : ConvexMeasureNs1540 R τ y)
include hn hτ h

section
include hy

theorem convex_measure_eq_lem_5718 (s s' t t' : WittSubspaceNs122 R.n → ℝ≥0) :
    convexMeasureDef_606 W Z y (s + s') (t + t') = convexMeasureDef_606 W Z y s t ⊞ convexMeasureDef_606 W Z y s' t' := by
  simp only [convexMeasureDef_606, polynomial_rings_eq_lem_3104, W.toConvexMeasureNs1562.convex_measure_eq_lem_4970 (convex_measure_eq_lem_4382 h hy)]

theorem convex_measure_iff_lem_204 (ξ : ℝ≥0) (s t : WittSubspaceNs122 R.n → ℝ≥0) :
    convexMeasureDef_606 W Z y (ξ • s) (ξ • t) = ξ • convexMeasureDef_606 W Z y s t := by
  simp only [convexMeasureDef_606, convex_measure_iff_lem_16, W.toConvexMeasureNs1562.convex_measure_eq_lem_2714 (convex_measure_eq_lem_4382 h hy)]

theorem convex_measure_iff_lem_350 {s t : WittSubspaceNs122 R.n → ℝ≥0} : convexMeasureDef_606 W Z y s t = 0 ↔ s = 0 ∧ t = 0 := by
  refine ⟨fun e => (convex_measure_iff_lem_14 hn).1 (convex_measure_eq_zero_lem_552 _ (convex_measure_eq_lem_4382 h hy) e), ?_⟩
  rintro ⟨rfl, rfl⟩
  rw [convexMeasureDef_606, (convex_measure_iff_lem_14 hn).2 ⟨rfl, rfl⟩, W.toConvexMeasureNs1562.convex_measure_eq_zero_lem_518 (convex_measure_eq_lem_4382 h hy)]

theorem convex_measure_eq_lem_176 {s t : WittSubspaceNs122 R.n → ℝ≥0} (hst : ∀ β, s β ≤ t β ∨ y β.core_arithmetic_mem_lem_6 = 0) :
    convexMeasureDef_606 W Z y s t = convexMeasureDef_606 W Z 0 s t := by
  simp only [convexMeasureDef_606, abs_lt_lem_332]
  refine (convex_measure_prop_lem_1360 (P := fun V => R.ConvexMeasureNs52 V (card_prod_le_lem_38 R τ) ∧ W.K V (wt s t) = W.K Z (wt s t))
    ⟨h, rfl⟩ ?_).2
  rintro V β ⟨hV, hK⟩
  refine ⟨convex_measure_prop_lem_932 hy hV β, hK ▸ ?_⟩
  rcases hst β with hle | h0
  · have hF := ConvexMeasureNs1562.ConvexMeasureNs1988.convex_measure_eq_lem_6540 hV
    have log_height_finrank_log_le_lem_8 := convex_measure_prop_lem_1728 (convex_measure_prop_lem_932 hy hV β) (β, false)
    simp only [ConvexMeasureNs1616.wittSubspaceDef_454, Function.update_self] at log_height_finrank_log_le_lem_8
    simpa [ConvexMeasureNs1616.wittSubspaceDef_454] using W.toConvexMeasureNs1562.convex_measure_eq_lem_7280 V (β, false) (β, true) 1 (y β.core_arithmetic_mem_lem_6) (wt s t)
      (by simp) hF.1 hF.2 (ConvexMeasureNs2052.abs_eq_lem_138 1) (hy β.core_arithmetic_mem_lem_6).1 (.of_forall fun _ => one_ne_zero)
      ⟨_, by simpa using log_height_finrank_log_le_lem_8⟩ fun l => Finset.sum_le_sum fun j _ => by
        simp only [wt]
        split_ifs <;> simp_all
  · simp [ConvexMeasureNs1616.wittSubspaceDef_454, h0]

theorem convex_measure_eq_zero_lem_448 (s t : WittSubspaceNs122 R.n → ℝ≥0) : W.D (convexMeasureDef_606 W Z y s t) = tensorLiouvilleDef_126 (convexMeasureDef_606 W Z y s t) (IsConvexMeasureLtPred W τ Z y) := by
  simp only [IsConvexMeasureLtPred, convexMeasureDef_606, convex_measure_lt_lem_154 hn]
  exact W.convex_measure_eq_lem_3438 hn (convex_measure_eq_lem_1368 h hy) _ (fun α => (convex_measure_eq_lem_3474 hτ α).2.symm) fun α j hj => by
    simp [convexMeasureDef_292, artinGaloisDef_1548, hj.ne']

theorem convex_measure_eq_zero_lem_662 (s t : WittSubspaceNs122 R.n → ℝ≥0) : tensorLiouvilleDef_126 (convexMeasureDef_606 W Z y s 0) (convexMeasureDef_606 W Z y 0 t) = 0 := by
  rw [convexMeasureDef_606, convexMeasureDef_606, W.toConvexMeasureNs1562.convex_measure_prop_of_sum_lem_8 (convex_measure_eq_lem_4382 h hy)]
  refine Finset.sum_eq_zero fun ⟨β, b⟩ _ => Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero ?_
  cases b <;> simp [wt]

theorem convex_measure_eq_lem_1272 {𝔭 : CoreArithmeticNs226} (h_step_hyp_14842 : 𝔭.ConvexMeasureSitesNs2 R) (hd : 𝔭.depth R = 1) : W.toConvexMeasureNs1562.Top 𝔭 (IsConvexMeasureLtPred W τ Z y) := by
  have hF := convex_measure_eq_lem_4382 h hy
  let e : WittSubspaceNs122 R.n ↪ MatrixLinearNs1586 R.n := ⟨fun β => (β, false), fun _ _ h => (Prod.mk.inj h).1⟩
  have he : ∀ β, e β = (β, false) := fun _ => rfl
  rw [IsConvexMeasureLtPred, convexMeasureDef_606, W.toConvexMeasureNs1562.convex_measure_eq_lem_2208 (matrix_linear_exists_lem y Z) e _ hF.1 hF.2]
  · convert W.convex_measure_prop_lem_1546 hn h_step_hyp_14842 hd ((convex_measure_eq_lem_1368 h hy).comp e) (fun β => nat_deg_exists_lem hn β) fun β =>
      ⟨(hτ β.core_arithmetic_mem_lem_6).1, by simpa [he, IsCoreArithmeticExistsPred22] using ((convex_measure_eq_lem_3474 hτ (β, false)).2).symm⟩ using 2
    funext ⟨β, j⟩
    simp only [he, wt, convexMeasureDef_292, artinGaloisDef_1548, nat_deg_exists_lem, Fin.ext_iff]
    split_ifs <;> simp_all
  · rintro ⟨⟨β, _ | _⟩, j⟩ hp
    · exact absurd ⟨β, rfl⟩ hp
    · simp [wt]

omit hτ in
theorem convex_measure_prop_lem_1290 {𝔭 : CoreArithmeticNs226} (h_step_hyp_14842 : 𝔭.ConvexMeasureSitesNs2 R) (hd : 0 < 𝔭.depth R) (s s' t t' : WittSubspaceNs122 R.n → ℝ≥0) :
    W.toConvexMeasureNs1562.ConvexMeasureNs108 𝔭 (convexMeasureDef_606 W Z y s t) (convexMeasureDef_606 W Z y s' t') :=
  W.toConvexMeasureNs1562.convex_measure_prop_lem_492 h_step_hyp_14842 (convex_measure_eq_lem_4382 h hy)
    (W.convex_measure_eq_lem_6154 hn h_step_hyp_14842 hd _ _ (convex_measure_eq_lem_1368 h hy) fun _ => trivial) _ _

theorem convex_measure_eq_lem_4772 {u : ℕ → ℕ} (hu : (CoreArithmeticNs226.fin u).ConvexMeasureSitesNs2 R) (hd : 0 < (CoreArithmeticNs226.fin u).depth R)
    (h2 : 2 * (CoreArithmeticNs226.fin u).depth R < τ 6) (e : y 6 = IsAbelianHeightsLePred24 u) {s : WittSubspaceNs122 R.n → ℝ≥0}
    (hs : ∀ β, s β = if WittSubspaceNs122.core_arithmetic_mem_lem_6 β = 6 then 1 else 0) :
    W.ν (.fin u) (convexMeasureDef_606 W Z y s 0) = W.ν (.fin u) (convexMeasureDef_606 W Z 0 s 0) := by
  have e1 : matrix_linear_exists_lem y Z (none, false) = Z (none, false) + IsAbelianHeightsLePred24 u • Z (none, true) := by
    rw [← e]
    rfl
  simp only [convexMeasureDef_606, abs_lt_lem_332, convex_measure_eq_lem_544 hn hs]
  rw [W.toConvexMeasureNs1562.convex_measure_eq_lem_376 (convex_measure_eq_lem_4382 h hy), W.toConvexMeasureNs1562.convex_measure_eq_lem_376 (.convex_measure_eq_lem_6540 h), e1]
  exact W.convex_measure_eq_lem_628 hu hd (o := nat_deg_exists_lem hn none) rfl (convex_measure_prop_lem_1728 h _)
    (by rw [(convex_measure_eq_lem_3474 hτ _).2]; exact h2) (h.1 (none, true))
    (by simpa using convex_measure_eq_lem_1566 h (α := (none, false)) (γ := (none, true)) (by simp) 1)
    (by simpa using convex_measure_eq_lem_6306 (convex_measure_prop_lem_1728 h (none, true)) 1)

end

theorem convex_measure_eq_lem_7344 (hs : W.toConvexMeasureNs1562.CoreArithmeticNs3364) {u : ℕ → ℕ} (hu : (CoreArithmeticNs226.inf u).ConvexMeasureSitesNs2 R)
    (hd : (CoreArithmeticNs226.inf u).depth R = 1) (y : ArtinGaloisNs1088 ℤ) :
    W.ν (.inf u) (IsConvexMeasureLtPred W τ Z fun l => (y l : convexMeasureDef_58)) = W.ν (.inf u) (IsConvexMeasureLtPred W τ Z 0) := by
  have hA := convex_measure_lt_lem_306 (R := R) (fun l => (hτ l).1) y
  simp only [IsConvexMeasureLtPred, convexMeasureDef_606, abs_lt_lem_332]
  set w := wt (fun β : WittSubspaceNs122 R.n => τ β.core_arithmetic_mem_lem_6) 0
  refine (convex_measure_prop_lem_1360 (P := fun V => R.ConvexMeasureNs52 V (card_prod_le_lem_38 R τ) ∧
    W.ν (.inf u) (W.K V w) = W.ν (.inf u) (W.K Z w)) ⟨h, rfl⟩ ?_).2
  rintro V β ⟨hV, hν⟩
  refine ⟨convex_measure_prop_lem_932 hA hV β, hν ▸ ?_⟩
  have hloc : ∀ i, Loc ((((y β.core_arithmetic_mem_lem_6 : ℤ) : convexMeasureDef_58) • V (β, true)) i) := fun i => by
    obtain ⟨I, hI⟩ := hV.1 (β, true) i
    exact ⟨I, fun ω ω' hω => by simp only [convex_measure_eq_lem_7034, hI hω]⟩
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 := W.convex_measure_prop_lem_1784 hn hs hu hd (nat_deg_exists_lem hn β) (convex_measure_prop_lem_1728 hV _) (t := τ β.core_arithmetic_mem_lem_6) (hτ β.core_arithmetic_mem_lem_6).1
    (by rw [(convex_measure_eq_lem_3474 hτ _).2]; exact le_rfl) hloc
    (convex_measure_eq_lem_1566 hV (α := (β, false)) (γ := (β, true)) (by simp) _)
    (convex_measure_eq_lem_6306 (convex_measure_prop_lem_1728 hV (β, true)) (y β.core_arithmetic_mem_lem_6))
  have has_deriv_eq_lem_62 := W.toConvexMeasureNs1562.convex_measure_le_lem_4346 hu (W.convex_measure_eq_lem_6154 hn hu (by rw [hd]; exact one_pos))
    (fun _ => trivial) (β, false) hV (convex_measure_prop_lem_932 hA hV β) w
    (fun j => convex_measure_eq_lem_6214 hn _ _ β j) (le_of_eq (by rw [polynomial_rings_eq_of_mvpoly_poly_lem_560, dist_self]))
  simp at has_deriv_eq_lem_62
  exact has_deriv_eq_lem_62.symm

end PlacedTensorLiouville.MatrixLinearNs1650
