module

public import Proofs.ConvexMeasure.HeightsWittSubspaceNs26
public import Proofs.ConvexMeasure.HeightsConvexMeasureEqPart2
import Proofs.ConvexMeasure.TensorLiouvilleNs26ConvexMeasure824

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
  have both := S.convex_measure_prop_lem_1608.and (h.1.and h'.1)
  induction a using Pi.single_induction with
  | zero =>
    exact convex_measure_eq_lem_1100 (both.mono fun p hp => (sum_eq_zero_lem_134 hp.1 hp.2.1).trans (sum_eq_zero_lem_134 hp.1 hp.2.2).symm)
  | add a b ha hb =>
    exact ((convex_measure_eq_lem_1100 (both.mono fun p hp => hp.1.add _ a b hp.2.1)).trans (convex_measure_prop_lem_824 ha hb)).trans
      (convex_measure_eq_lem_1100 (both.mono fun p hp => (hp.1.add _ a b hp.2.2).symm))
  | single q t =>
    exact ((convex_measure_eq_lem_1100 (both.mono fun p hp => witt_subspace_eq_lem_1662 hp.1 hp.2.1 q t)).trans
      (convex_measure_eq_lem_1880 (h.comp (only q.1)) (h'.comp (only q.1)) _)).trans
      (convex_measure_eq_lem_1100 (both.mono fun p hp => (witt_subspace_eq_lem_1662 hp.1 hp.2.2 q t).symm))

private theorem convex_measure_eq_lem_1212 [DecidableEq σ] {Z : σ → convexMeasureDef_416} {E} (hE : R.ConvexMeasureNs1482 Z E) {x : S.X} {a}
    (h : S.PolynomialRingsNs6 x fun p => S.ζ p (E p) a) (g : ProjectiveVarieties) :
    S.PolynomialRingsNs6 (g • x) fun p => S.ζ p (fun α => convex_measure_eq_lem_1760 (g p.1) (E p α)) a :=
  (h.matrix_linear_eq_lem_120 g).congr (convex_measure_eq_lem_1100 ((S.convex_measure_prop_lem_1608.and hE.1).mono fun p hp => hp.1.zmod_eq_lem_226 _ a (g p.1) hp.2))

theorem convex_measure_le_lem_1368 {Z : convexMeasureDef_416} {z} (h : R.ConvexMeasureNs40 Z z) (j : Fin R.n) : ∃ x : S.X, S.D x ≤ (j + 1) * S.κ * R.matrix_linear_le_lem_4 z ∧
    ∀ E, R.ConvexMeasureNs1482 (fun _ : Unit => Z) E → S.PolynomialRingsNs6 x fun p => S.ζ p (E p) (Pi.single ((), j) 1) := by
  obtain ⟨L, y, E₀, hL, adm, height, hat, sum_ne_zero_of_abs_lem⟩ := S.lift z (h.2.1 ()) j
  obtain ⟨x, rep⟩ := matrix_linear_eq_lem_11928 adm hat.1 sum_ne_zero_of_abs_lem
  obtain ⟨g, hg⟩ := ConvexMeasureNs2052.convex_measure_prop_lem_606 hL.1 h.1 (ConvexMeasureNs2052.ConvexMeasureNs52.convex_measure_eq_lem_3530 hL h)
  refine ⟨g • x, (S.convex_measure_le_lem_400 g x).trans_le ((S.convex_measure_exists_lem_336 rep).trans height), fun E hE => ?_⟩
  exact (S.convex_measure_eq_lem_1212 hat ⟨y, rep, sum_ne_zero_of_abs_lem⟩ g).congr (S.convex_measure_eq_lem_5220 ((hat.smul hL.1 g).convex_measure_eq_lem_7200 hg) hE _)

private theorem artin_galois_exists_lem_590 [DecidableEq σ] {Z : σ → convexMeasureDef_416} {z : σ → ℕ → ℝ}
    (h : ∀ α, R.ConvexMeasureNs40 (Z α) (z α)) {E} (hE : R.ConvexMeasureNs1482 Z E) (a : σ × Fin R.n → ℝ≥0) :
    ∃ x : S.X, S.D x ≤ ∑ q, a q * ((q.2 + 1) * S.κ * R.matrix_linear_le_lem_4 (z q.1)) ∧ S.PolynomialRingsNs6 x fun p => S.ζ p (E p) a := by
  have both := S.convex_measure_prop_lem_1608.and hE.1
  induction a using Pi.single_induction with
  | zero =>
    refine ⟨0, ?_, core_arithmetic_eq_zero_lem_196.congr (convex_measure_eq_lem_1100 (both.mono fun p hp => (sum_eq_zero_lem_134 hp.1 hp.2).symm))⟩
    simpa using (S.convex_measure_eq_lem_1554 0 0).le
  | add a b ha hb =>
    obtain ⟨x, hx, convexMeasureDef_866⟩ := ha
    obtain ⟨y, hy, ry⟩ := hb
    refine ⟨x ⊞ y, (S.convex_measure_le_lem_1824 x y).trans ((add_le_add hx hy).trans_eq ?_),
      (convexMeasureDef_866.box ry).congr (convex_measure_eq_lem_1100 (both.mono fun p hp => (hp.1.add _ a b hp.2).symm))⟩
    simp only [Pi.add_apply, NNReal.coe_add, add_mul (a _ : ℝ), Finset.sum_add_distrib]
  | single q t =>
    obtain ⟨x, hx, convexMeasureDef_866⟩ := S.convex_measure_le_lem_1368 (h q.1) q.2
    refine ⟨t • x, ?_, ((convexMeasureDef_866 _ (hE.comp (only q.1))).smul t).congr (convex_measure_eq_lem_1100 (both.mono fun p hp => ?_))⟩
    · rw [S.convex_measure_eq_lem_1554, Finset.sum_eq_single q (fun r _ hr => by simp [hr]) (by simp), Pi.single_eq_same]
      exact mul_le_mul_of_nonneg_left hx t.coe_nonneg
    · rw [← witt_subspace_eq_lem_1662 hp.1 hp.2 q 1, ← hp.1.smul _ t _ hp.2, ← Pi.single_smul, smul_eq_mul, mul_one]

omit [Fintype σ] in
private theorem convex_measure_exists_lem_352 {Z : σ → convexMeasureDef_416} (h : ∀ α, ∃ z, R.ConvexMeasureNs40 (Z α) z) (α : σ) (i : ℕ) : Loc (Z α i) :=
  (h α).choose_spec.1 () i

theorem convex_measure_eq_lem_6842 [DecidableEq σ] {Z : σ → convexMeasureDef_416} (h : ∀ α, ∃ z, R.ConvexMeasureNs40 (Z α) z) {E} (hE : R.ConvexMeasureNs1482 Z E) (a) :
    S.PolynomialRingsNs6 (S.K Z a) fun p => S.ζ p (E p) a := by
  obtain ⟨x, -, hx⟩ := S.artin_galois_exists_lem_590 (fun α => (h α).choose_spec) hE a
  unfold K
  split_ifs with good
  · obtain ⟨E', h_exp_le_hyp_114, red⟩ := good.2.choose_spec
    exact red.congr (S.convex_measure_eq_lem_5220 (tensor_liouville_prop_lem_70 _ _ h_exp_le_hyp_114) hE a)
  · exact absurd ⟨convex_measure_exists_lem_352 h, x, E, tensor_liouville_prop_lem_70 _ _ hE, hx⟩ good

private theorem convex_measure_eq_zero_lem_552 {Z : σ → convexMeasureDef_416} (hi : ¬ R.ConvexMeasureNs588 Z) (a) : S.K Z a = 0 :=
  dite_eq_right fun ⟨l, _, _, hE, _⟩ => hi (@ConvexMeasureNs2052.ConvexMeasureNs1482.convex_measure_eq_lem_6824 _ _ _ (_) _ _ hE l)

theorem convex_measure_eq_lem_1290 [DecidableEq σ] (Z : σ → convexMeasureDef_416) (h : ∀ α, ∃ z, R.ConvexMeasureNs40 (Z α) z) (hi : R.ConvexMeasureNs588 Z) :
    ∃ c : ConvexMeasureNs994 S.X (σ × Fin R.n) (matrixMatrixDef_4 σ R.n S.κ), c.comb = S.K Z := by
  obtain ⟨E, hE⟩ := ConvexMeasureNs2052.prime_exists_lem_16 (convex_measure_exists_lem_352 h) hi
  have both := S.convex_measure_prop_lem_1608.and hE.1
  have red := S.convex_measure_eq_lem_6842 h hE
  refine ⟨⟨S.K Z, fun a b => ?_, fun t a => ?_, fun a b => ?_⟩, rfl⟩
  · exact ((red _).congr (convex_measure_eq_lem_1100 (both.mono fun p hp => hp.1.add _ a b hp.2))).convex_measure_mem_lem_14
      ((red a).box (red b))
  · exact ((red _).congr (convex_measure_eq_lem_1100 (both.mono fun p hp => hp.1.smul _ t a hp.2))).convex_measure_mem_lem_14 ((red a).smul t)
  · exact tendsto_nhds_unique ((red a).tendsto_eq_lem_540 (red b)) (tendsto_sum_eq_lem_10 hE.1 a b)
theorem convex_measure_eq_lem_2208 (Z : σ → convexMeasureDef_416) (e : τ ↪ σ) (a : σ × Fin R.n → ℝ≥0) (h : ∀ α, ∃ z, R.ConvexMeasureNs40 (Z α) z)
    (hi : R.ConvexMeasureNs588 Z) (ha : ∀ p, p.1 ∉ Set.range e → a p = 0) :
    S.K Z a = S.K (Z ∘ e) fun p => a (e p.1, p.2) := by
  classical
  obtain ⟨E, hE⟩ := ConvexMeasureNs2052.prime_exists_lem_16 (convex_measure_exists_lem_352 h) hi
  exact ((S.convex_measure_eq_lem_6842 h hE a).congr (convex_measure_eq_lem_1100 ((S.convex_measure_prop_lem_1608.and hE.1).mono fun p hp =>
    hp.1.sub _ e a hp.2 ha))).convex_measure_mem_lem_14 (S.convex_measure_eq_lem_6842 (fun β => h (e β)) (hE.comp e) _)
theorem convex_measure_eq_lem_6206 (Z : σ → convexMeasureDef_416) (g : ProjectiveVarieties) (a) (h : ∀ α, ∃ z, R.ConvexMeasureNs40 (Z α) z) :
    g • S.K Z a = S.K (fun α => g • Z α) a := by
  classical
  have h' : ∀ α, ∃ z, R.ConvexMeasureNs40 (g • Z α) z := fun α => (h α).imp fun z hz => ConvexMeasureNs2052.ConvexMeasureNs52.smul hz g
  by_cases hi : R.ConvexMeasureNs588 Z
  · obtain ⟨E, hE⟩ := ConvexMeasureNs2052.prime_exists_lem_16 (convex_measure_exists_lem_352 h) hi
    exact (S.convex_measure_eq_lem_1212 hE (S.convex_measure_eq_lem_6842 h hE a) g).convex_measure_mem_lem_14 (S.convex_measure_eq_lem_6842 h' (hE.smul (convex_measure_exists_lem_352 h) g) a)
  · rw [S.convex_measure_eq_zero_lem_552 hi, S.convex_measure_eq_zero_lem_552 fun hi' => hi
      (hi'.convex_measure_prop_lem_990 (convex_measure_exists_lem_352 h') (convex_measure_exists_lem_352 h) (ConvexMeasureNs2052.convex_measure_eq_lem_142 (convex_measure_exists_lem_352 h) g))]
    have zero : S.convexMeasureDef_390 g 0 = 0 := by simpa only [CoreArithmeticNs3666.zero_smul'] using S.convex_measure_eq_lem_7084 g 0 0
    exact Subtype.ext zero
theorem convex_measure_eq_lem_920 (Z Z' : σ → convexMeasureDef_416) (a) (h : ∀ α, ∃ z, R.ConvexMeasureNs40 (Z α) z) (l : ∀ α i, Loc (Z' α i))
    (e : ∀ α, R.ConvexMeasureNs834 (Z α) (Z' α)) : S.K Z a = S.K Z' a := by
  classical
  have h' : ∀ α, ∃ z, R.ConvexMeasureNs40 (Z' α) z := fun α => (h α).imp fun z hz =>
    ConvexMeasureNs2052.ConvexMeasureNs52.convex_measure_prop_lem_990 hz (fun _ => l α) (ConvexMeasureNs2052.convex_measure_prop_lem_1696 hz.1 (fun _ => l α) fun _ => e α)
  by_cases hi : R.ConvexMeasureNs588 Z
  · obtain ⟨E, hE⟩ := ConvexMeasureNs2052.prime_exists_lem_16 (convex_measure_exists_lem_352 h) hi
    exact (S.convex_measure_eq_lem_6842 h hE a).convex_measure_mem_lem_14 (S.convex_measure_eq_lem_6842 h' (hE.convex_measure_eq_lem_7200 e) a)
  · rw [S.convex_measure_eq_zero_lem_552 hi, S.convex_measure_eq_zero_lem_552 fun hi' => hi
      (hi'.convex_measure_prop_lem_990 l (convex_measure_exists_lem_352 h) (ConvexMeasureNs2052.convex_measure_prop_lem_1696 (convex_measure_exists_lem_352 h) l e).symm)]
theorem convex_measure_eq_lem_7280 [DecidableEq σ] (Z : σ → convexMeasureDef_416) (α γ : σ) (β χ : convexMeasureDef_58) (a) (coeff_ne_zero_of_val_lem : α ≠ γ)
    (h : ∀ α, ∃ z, R.ConvexMeasureNs40 (Z α) z) (hi : R.ConvexMeasureNs588 Z) (hβ : R.ConvexMeasureNs88 β) (h_step_hyp_5198 : R.ConvexMeasureNs88 χ)
    (h0 : ∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0) (hs : ∃ z, R.ConvexMeasureNs40 (β • Z α + χ • Z γ) z)
    (hl : ∀ l, core_arithmetic_eq_of_matrix_lem_476 (fun j => a (α, j)) l ≤ core_arithmetic_eq_of_matrix_lem_476 (fun j => a (γ, j)) l) :
    S.K (Function.update Z α (β • Z α + χ • Z γ)) a = S.K Z a := by
  obtain ⟨E, hE⟩ := ConvexMeasureNs2052.prime_exists_lem_16 (convex_measure_exists_lem_352 h) hi
  have h' : ∀ δ, ∃ z, R.ConvexMeasureNs40 (Function.update Z α (β • Z α + χ • Z γ) δ) z := fun δ => by
    by_cases hδ : δ = α
    · rwa [hδ, Function.update_self]
    · rw [Function.update_of_ne hδ]
      exact h δ
  refine ((S.convex_measure_eq_lem_6842 h' (hE.wittSubspaceDef_454 coeff_ne_zero_of_val_lem hβ h0) a).congr (convex_measure_eq_lem_1100 ?_)).convex_measure_mem_lem_14 (S.convex_measure_eq_lem_6842 h hE a)
  filter_upwards [S.convex_measure_prop_lem_1608, hE.1, ConvexMeasureIndexNs.zmod_eventually_lem_2 hβ h0] with p hζ hu unit using hζ.wittSubspaceDef_454 _ a α γ _ _ coeff_ne_zero_of_val_lem unit hu hl
theorem convex_measure_le_lem_1230 (Z : convexMeasureDef_416) (z) (a : Fin R.n → ℝ≥0) (h : R.ConvexMeasureNs40 Z z) :
    S.D (S.K (fun _ : Unit => Z) fun p => a p.2) ≤ mass_2 R.n S.κ a * R.matrix_linear_le_lem_4 z := by
  obtain ⟨E, hE⟩ := ConvexMeasureNs2052.prime_exists_lem_16 h.1 (ConvexMeasureNs2052.ConvexMeasureNs52.convex_measure_eq_lem_3992 h)
  obtain ⟨x, hx, red⟩ := S.artin_galois_exists_lem_590 (z := fun _ => z) (fun _ => h) hE fun p => a p.2
  rw [(S.convex_measure_eq_lem_6842 (fun _ => ⟨z, h⟩) hE _).convex_measure_mem_lem_14 red]
  refine hx.trans_eq ?_
  simp only [Fintype.sum_prod_type, Fintype.sum_unique, mass_2, Finset.sum_mul, mul_assoc]
end ConvexMeasureNs30

end PlacedTensorLiouville.Heights
