module
public import Proofs.ConvexMeasure.HeightsWittSubspaceNs26Part2
public import Proofs.ConvexMeasure.HeightsConvexMeasureEqPart5
import Proofs.ConvexMeasure.TensorLiouvilleNs26ConvexMeasurePrime

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace PlacedTensorLiouville.Heights

open CoreArithmeticNs3666 TensorLiouvilleNs26
namespace ConvexMeasureNs30
variable {R : ConvexMeasureNs2052} (S : ConvexMeasureNs30 R)
variable {σ τ : Type} [Fintype σ] [Fintype τ]
theorem convex_measure_eq_lem_5220 [DecidableEq σ] {Z : σ → convexMeasureDef_416} {E E'} (h : R.ConvexMeasureNs1482 Z E) (h' : R.ConvexMeasureNs1482 Z E') (a) :
    S.MatrixLinearExpansionNs (fun p => S.ζ p (E p) a) fun p => S.ζ p (E' p) a := by
  induction a using Pi.single_induction with
  | zero =>
    refine convex_measure_eq_lem_1100 ?_
    filter_upwards [S.convex_measure_prop_lem_1608, h.1, h'.1] with p hz hu hu'
    rw [TensorLiouvilleNs26.sum_eq_zero_lem_134 hz hu, TensorLiouvilleNs26.sum_eq_zero_lem_134 hz hu']
  | add a b ha hb =>
    refine ((convex_measure_eq_lem_1100 ?_).trans (TensorLiouvilleNs26.convex_measure_prop_lem_824 ha hb)).trans
      (convex_measure_eq_lem_1100 ?_)
    · filter_upwards [S.convex_measure_prop_lem_1608, h.1] with p hz hu using hz.add _ a b hu
    · filter_upwards [S.convex_measure_prop_lem_1608, h'.1] with p hz hu using (hz.add _ a b hu).symm
  | single q t =>
    have one := TensorLiouvilleNs26.convex_measure_eq_lem_1880 (S := S) (h.comp (TensorLiouvilleNs26.only q.1))
      (h'.comp (TensorLiouvilleNs26.only q.1)) (Pi.single ((), q.2) t)
    refine ((convex_measure_eq_lem_1100 ?_).trans one).trans (convex_measure_eq_lem_1100 ?_)
    · filter_upwards [S.convex_measure_prop_lem_1608, h.1] with p hz hu using TensorLiouvilleNs26.witt_subspace_eq_lem_1662 hz hu q t
    · filter_upwards [S.convex_measure_prop_lem_1608, h'.1] with p hz hu using (TensorLiouvilleNs26.witt_subspace_eq_lem_1662 hz hu q t).symm

theorem convex_measure_le_lem_1368 {Z : convexMeasureDef_416} {z} (h : R.ConvexMeasureNs40 Z z) (j : Fin R.n) : ∃ x : S.X, S.D x ≤ (j + 1) * S.κ * R.matrix_linear_le_lem_4 z ∧
    ∀ E, R.ConvexMeasureNs1482 (fun _ : Unit => Z) E → S.PolynomialRingsNs6 x fun p => S.ζ p (E p) (Pi.single ((), j) 1) := by
  obtain ⟨L, y, E₀, hL, adm, hD, h_step_hyp_40588, sum_ne_zero_of_abs_lem⟩ := S.lift z (h.2.1 ()) j
  obtain ⟨x, hx⟩ := TensorLiouvilleNs26.matrix_linear_eq_lem_11928 adm h_step_hyp_40588.1 sum_ne_zero_of_abs_lem
  obtain ⟨g, hg⟩ := ConvexMeasureNs2052.convex_measure_prop_lem_606 (Z := fun _ : Unit => L) (Z' := fun _ : Unit => Z) hL.1 h.1
    (ConvexMeasureNs2052.ConvexMeasureNs52.convex_measure_eq_lem_3530 hL h)
  refine ⟨g • x, (S.convex_measure_le_lem_400 g x).trans_le ((S.convex_measure_exists_lem_336 hx).trans hD), fun E hE => ?_⟩
  have h_le_hyp_1368 := (h_step_hyp_40588.smul hL.1 g).convex_measure_eq_lem_7200 hg
  refine ((PolynomialRingsNs6.matrix_linear_eq_lem_120 ⟨y, hx, sum_ne_zero_of_abs_lem⟩ g).congr (convex_measure_eq_lem_1100 ?_)).congr
    (TensorLiouvilleNs26.convex_measure_eq_lem_1880 h_le_hyp_1368 hE _)
  filter_upwards [S.convex_measure_prop_lem_1608, h_step_hyp_40588.1] with p hz hu using hz.zmod_eq_lem_226 _ _ _ hu

private theorem artin_galois_exists_lem_590 [DecidableEq σ] {Z : σ → convexMeasureDef_416} {z : σ → ℕ → ℝ}
    (h : ∀ α, R.ConvexMeasureNs40 (Z α) (z α)) {E} (hE : R.ConvexMeasureNs1482 Z E) (a : σ × Fin R.n → ℝ≥0) :
    ∃ x : S.X, S.D x ≤ ∑ q, a q * ((q.2 + 1) * S.κ * R.matrix_linear_le_lem_4 (z q.1)) ∧ S.PolynomialRingsNs6 x fun p => S.ζ p (E p) a := by
  induction a using Pi.single_induction with
  | zero =>
    have CoreArithmeticNs646 : S.D 0 = 0 := by simpa [ConvexMeasureNs1358.zero_smul'] using S.convex_measure_eq_lem_1554 0 0
    refine ⟨0, by simp [CoreArithmeticNs646], core_arithmetic_eq_zero_lem_196.congr (convex_measure_eq_lem_1100 ?_)⟩
    filter_upwards [S.convex_measure_prop_lem_1608, hE.1] with p hz hu using (TensorLiouvilleNs26.sum_eq_zero_lem_134 hz hu).symm
  | add a b ha hb =>
    obtain ⟨x, hx, convexMeasureDef_866⟩ := ha
    obtain ⟨y, hy, ry⟩ := hb
    refine ⟨x ⊞ y, (S.convex_measure_le_lem_1824 x y).trans ?_, (convexMeasureDef_866.box ry).congr (convex_measure_eq_lem_1100 ?_)⟩
    · simpa [add_mul, Finset.sum_add_distrib] using add_le_add hx hy
    · filter_upwards [S.convex_measure_prop_lem_1608, hE.1] with p hz hu using (hz.add _ a b hu).symm
  | single q t =>
    obtain ⟨x, hx, convexMeasureDef_866⟩ := S.convex_measure_le_lem_1368 (h q.1) q.2
    have hq := hE.comp (TensorLiouvilleNs26.only q.1)
    refine ⟨t • x, ?_, ((convexMeasureDef_866 _ hq).smul t).congr (convex_measure_eq_lem_1100 ?_)⟩
    · rw [S.convex_measure_eq_lem_1554, Finset.sum_eq_single q
        (fun r _ hr => by rw [Pi.single_eq_of_ne hr, NNReal.coe_zero, zero_mul]) (by simp),
        Pi.single_eq_same]
      exact mul_le_mul_of_nonneg_left hx t.2
    · filter_upwards [S.convex_measure_prop_lem_1608, hE.1, hq.1] with p hz hu hu'
      rw [TensorLiouvilleNs26.witt_subspace_eq_lem_1662 hz hu q t, ← hz.smul _ t _ hu']
      congr 1
      ext r
      simp [Pi.single_apply]

omit [Fintype σ] in
private theorem convex_measure_exists_lem_352 {Z : σ → convexMeasureDef_416} (h : ∀ α, ∃ z, R.ConvexMeasureNs40 (Z α) z) (α : σ) (i : ℕ) : Loc (Z α i) :=
  (h α).elim fun _ hz => hz.1 () i

private theorem convex_measure_eq_lem_3374 [DecidableEq σ] {Z : σ → convexMeasureDef_416} (l : ∀ α i, Loc (Z α i)) {E} (hE : R.ConvexMeasureNs1482 Z E) {a}
    {x : S.X} (hx : S.PolynomialRingsNs6 x fun p => S.ζ p (E p) a) : S.PolynomialRingsNs6 (S.K Z a) fun p => S.ζ p (E p) a := by
  unfold K
  split_ifs with hc
  · obtain ⟨E', h_exp_le_hyp_114, hx'⟩ := hc.2.choose_spec
    exact hx'.congr (S.convex_measure_eq_lem_5220 (TensorLiouvilleNs26.tensor_liouville_prop_lem_70 _ _ h_exp_le_hyp_114) hE a)
  · exact absurd ⟨l, x, E, TensorLiouvilleNs26.tensor_liouville_prop_lem_70 _ _ hE, hx⟩ hc

private theorem convex_measure_eq_zero_lem_552 {Z : σ → convexMeasureDef_416} (hi : ¬ R.ConvexMeasureNs588 Z) (a) : S.K Z a = 0 := by
  classical
  unfold K
  split_ifs with hc
  · obtain ⟨-, E, hE, -⟩ := hc.2
    exact absurd ((TensorLiouvilleNs26.tensor_liouville_prop_lem_70 _ (Classical.decEq σ) hE).convex_measure_eq_lem_6824 hc.1) hi
  · rfl

private theorem convex_measure_eq_zero_lem_972 (g : ProjectiveVarieties) : g • (0 : S.X) = 0 := by
  have e : g • ((0 : ℝ≥0) • (0 : S.X)) = (0 : ℝ≥0) • (g • 0) := Subtype.ext (S.convex_measure_eq_lem_7084 g 0 _)
  rwa [ConvexMeasureNs1358.zero_smul', ConvexMeasureNs1358.zero_smul'] at e

theorem convex_measure_eq_lem_6842 [DecidableEq σ] {Z : σ → convexMeasureDef_416} (h : ∀ α, ∃ z, R.ConvexMeasureNs40 (Z α) z) {E} (hE : R.ConvexMeasureNs1482 Z E) (a) :
    S.PolynomialRingsNs6 (S.K Z a) fun p => S.ζ p (E p) a := by
  choose z hz using h
  obtain ⟨x, -, hx⟩ := S.artin_galois_exists_lem_590 hz hE a
  exact S.convex_measure_eq_lem_3374 (fun α i => (hz α).1 () i) hE hx

theorem convex_measure_eq_lem_1290 [DecidableEq σ] (Z : σ → convexMeasureDef_416) (h : ∀ α, ∃ z, R.ConvexMeasureNs40 (Z α) z) (hi : R.ConvexMeasureNs588 Z) :
    ∃ c : ConvexMeasureNs994 S.X (σ × Fin R.n) (matrixMatrixDef_4 σ R.n S.κ), c.comb = S.K Z := by
  obtain ⟨E, hE⟩ := ConvexMeasureNs2052.prime_exists_lem_16 (convex_measure_exists_lem_352 h) hi
  have red := fun a => S.convex_measure_eq_lem_6842 h hE a
  refine ⟨⟨S.K Z, fun a b => ?_, fun t a => ?_, fun a b => ?_⟩, rfl⟩
  · refine (red (a + b)).convex_measure_mem_lem_14 (((red a).box (red b)).congr (convex_measure_eq_lem_1100 ?_))
    filter_upwards [S.convex_measure_prop_lem_1608, hE.1] with p hz hu using (hz.add _ a b hu).symm
  · refine (red (t • a)).convex_measure_mem_lem_14 (((red a).smul t).congr (convex_measure_eq_lem_1100 ?_))
    filter_upwards [S.convex_measure_prop_lem_1608, hE.1] with p hz hu using (hz.smul _ t a hu).symm
  · exact tendsto_nhds_unique ((red a).tendsto_eq_lem_540 (red b)) (TensorLiouvilleNs26.tendsto_sum_eq_lem_10 hE.1 a b)

theorem convex_measure_eq_lem_2208 (Z : σ → convexMeasureDef_416) (e : τ ↪ σ) (a : σ × Fin R.n → ℝ≥0) (h : ∀ α, ∃ z, R.ConvexMeasureNs40 (Z α) z)
    (hi : R.ConvexMeasureNs588 Z) (ha : ∀ p, p.1 ∉ Set.range e → a p = 0) :
    S.K Z a = S.K (Z ∘ e) fun p => a (e p.1, p.2) := by
  classical
  obtain ⟨E, hE⟩ := ConvexMeasureNs2052.prime_exists_lem_16 (convex_measure_exists_lem_352 h) hi
  refine (S.convex_measure_eq_lem_6842 h hE a).convex_measure_mem_lem_14
    ((S.convex_measure_eq_lem_6842 (fun β => h (e β)) (hE.comp e) _).congr (convex_measure_eq_lem_1100 ?_))
  filter_upwards [S.convex_measure_prop_lem_1608, hE.1] with p hz hu using (hz.sub _ e a hu ha).symm

theorem convex_measure_eq_lem_6206 (Z : σ → convexMeasureDef_416) (g : ProjectiveVarieties) (a) (h : ∀ α, ∃ z, R.ConvexMeasureNs40 (Z α) z) :
    g • S.K Z a = S.K (fun α => g • Z α) a := by
  classical
  have l := convex_measure_exists_lem_352 h
  by_cases hi : R.ConvexMeasureNs588 Z
  · obtain ⟨E, hE⟩ := ConvexMeasureNs2052.prime_exists_lem_16 l hi
    have hs : ∀ α, ∃ z, R.ConvexMeasureNs40 (g • Z α) z :=
      fun α => (h α).imp fun _ hz => ConvexMeasureNs2052.ConvexMeasureNs52.smul hz g
    refine ((S.convex_measure_eq_lem_6842 h hE a).matrix_linear_eq_lem_120 g).convex_measure_mem_lem_14
      ((S.convex_measure_eq_lem_6842 hs (hE.smul l g) a).congr (convex_measure_eq_lem_1100 ?_))
    filter_upwards [S.convex_measure_prop_lem_1608, hE.1] with p hz hu using (hz.zmod_eq_lem_226 _ a _ hu).symm
  · have hi' : ¬ R.ConvexMeasureNs588 fun α => g • Z α := fun h' =>
      hi (h'.convex_measure_prop_lem_990 (fun α i => (l α i).convex_measure_eq_lem_1760 (g i)) l (ConvexMeasureNs2052.convex_measure_eq_lem_142 l g))
    rw [S.convex_measure_eq_zero_lem_552 hi, S.convex_measure_eq_zero_lem_552 hi', S.convex_measure_eq_zero_lem_972]

theorem convex_measure_eq_lem_920 (Z Z' : σ → convexMeasureDef_416) (a) (h : ∀ α, ∃ z, R.ConvexMeasureNs40 (Z α) z) (l : ∀ α i, Loc (Z' α i))
    (e : ∀ α, R.ConvexMeasureNs834 (Z α) (Z' α)) : S.K Z a = S.K Z' a := by
  classical
  by_cases hi : R.ConvexMeasureNs588 Z
  · obtain ⟨E, hE⟩ := ConvexMeasureNs2052.prime_exists_lem_16 (convex_measure_exists_lem_352 h) hi
    exact (S.convex_measure_eq_lem_6842 h hE a).convex_measure_mem_lem_14 (S.convex_measure_eq_lem_3374 l (hE.convex_measure_eq_lem_7200 e) (S.convex_measure_eq_lem_6842 h hE a))
  · have hi' : ¬ R.ConvexMeasureNs588 Z' := fun h' => hi (h'.convex_measure_prop_lem_990 l (convex_measure_exists_lem_352 h)
      (ConvexMeasureNs2052.convex_measure_prop_lem_1696 l (convex_measure_exists_lem_352 h) fun α => (e α).symm))
    rw [S.convex_measure_eq_zero_lem_552 hi, S.convex_measure_eq_zero_lem_552 hi']

theorem convex_measure_eq_lem_7280 [DecidableEq σ] (Z : σ → convexMeasureDef_416) (α γ : σ) (β χ : convexMeasureDef_58) (a) (coeff_ne_zero_of_val_lem : α ≠ γ)
    (h : ∀ α, ∃ z, R.ConvexMeasureNs40 (Z α) z) (hi : R.ConvexMeasureNs588 Z) (hβ : R.ConvexMeasureNs88 β) (h_step_hyp_5198 : R.ConvexMeasureNs88 χ)
    (h0 : ∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0) (hs : ∃ z, R.ConvexMeasureNs40 (β • Z α + χ • Z γ) z)
    (hl : ∀ l, core_arithmetic_eq_of_matrix_lem_476 (fun j => a (α, j)) l ≤ core_arithmetic_eq_of_matrix_lem_476 (fun j => a (γ, j)) l) :
    S.K (Function.update Z α (β • Z α + χ • Z γ)) a = S.K Z a := by
  obtain ⟨E, hE⟩ := ConvexMeasureNs2052.prime_exists_lem_16 (convex_measure_exists_lem_352 h) hi
  have l' : ∀ δ i, Loc (Function.update Z α (β • Z α + χ • Z γ) δ i) := fun δ i => by
    by_cases hδ : δ = α
    · rw [hδ, Function.update_self]
      exact hs.elim fun _ hz => hz.1 () i
    · rw [Function.update_of_ne hδ]
      exact convex_measure_exists_lem_352 h δ i
  have h_exp_le_hyp_114 := hE.wittSubspaceDef_454 (χ := χ) coeff_ne_zero_of_val_lem hβ h0
  refine (S.convex_measure_eq_lem_3374 l' h_exp_le_hyp_114 ((S.convex_measure_eq_lem_6842 h hE a).congr (convex_measure_eq_lem_1100 ?_))).convex_measure_mem_lem_14
    ((S.convex_measure_eq_lem_6842 h hE a).congr (convex_measure_eq_lem_1100 ?_)) <;>
  · filter_upwards [S.convex_measure_prop_lem_1608, hE.1, ConvexMeasureIndexNs.zmod_eventually_lem_2 hβ h0] with p hz hu hb
    exact (hz.wittSubspaceDef_454 _ a α γ _ _ coeff_ne_zero_of_val_lem hb hu hl).symm

theorem convex_measure_le_lem_1230 (Z : convexMeasureDef_416) (z) (a : Fin R.n → ℝ≥0) (h : R.ConvexMeasureNs40 Z z) :
    S.D (S.K (fun _ : Unit => Z) fun p => a p.2) ≤ mass_2 R.n S.κ a * R.matrix_linear_le_lem_4 z := by
  obtain ⟨E, hE⟩ := ConvexMeasureNs2052.prime_exists_lem_16 h.1 (ConvexMeasureNs2052.ConvexMeasureNs52.convex_measure_eq_lem_3992 h)
  obtain ⟨x, hD, hx⟩ := S.artin_galois_exists_lem_590 (z := fun _ => z) (fun _ => h) hE fun p => a p.2
  rw [(S.convex_measure_eq_lem_6842 (fun _ => ⟨z, h⟩) hE _).convex_measure_mem_lem_14 hx]
  refine hD.trans_eq ?_
  rw [Fintype.sum_prod_type, Fintype.sum_unique, mass_2, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

end ConvexMeasureNs30

end PlacedTensorLiouville.Heights
