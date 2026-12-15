module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesDepth
public import Proofs.ArtinGalois.QuantitativeArtinGalois706
public import Proofs.ConvexMeasure.QuantitativeArtinGaloisEq

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.ArtinGaloisNs36.ArtinGaloisNs2488
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232 L} {sc : CoreArithmeticNs3364} {c : ℕ} {B : ℝ}

theorem artin_galois_exists_lem_672 {X : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] (u : Unit → X) :
    core_arithmetic_prop_lem_1546 Finset.univ u = u () := by
  simp only [core_arithmetic_prop_lem_1546, Finset.univ_unique, Finset.toList_singleton, List.map_cons, List.map_nil, List.foldr_cons,
    List.foldr_nil, convex_measure_eq_lem_2852]

theorem core_arithmetic_eq_lem_24 {m : ℕ} {a : ConvexMeasureNs884 L} (ha : ArtinGaloisNs2378 w sc c B m a) :
    w.artinGaloisDef_1328 ≤ sc.T ∧ w.ArtinGaloisNs846 sc.ω ∧ (CoreArithmeticNs3364.depth sc m).n = m := by
  obtain ⟨h1, h2, g, hR, -, -⟩ := ha
  obtain ⟨-, -, h_step_hyp_55688, prop_fld_2202⟩ := hR
  refine ⟨?_, h_step_hyp_55688.artin_galois_le_lem_506, CoreArithmeticNs3364.artin_galois_eq_lem_5298 h1 h2⟩
  rcases le_or_gt w.artinGaloisDef_1328 1 with h | h
  · linarith [sc.artin_galois_le_lem_1846]
  · exact (le_self_pow₀ h.le (by norm_num : (10 : ℕ) ≠ 0)).trans prop_fld_2202

theorem artin_galois_eq_lem_8284 (R : ArtinGaloisNs36 w sc c B) {m q : ℕ} [NeZero q] {a : ConvexMeasureNs884 L} (ha : ArtinGaloisNs2378 w sc c B m a)
    (hq : ConvexMeasureNs1540 w sc m q) {X : towerBound → convexMeasureDef_696 w.D q} (hX : MatrixLinearNs1134 X) :
    w.ArtinGaloisNs2986 (CoreArithmeticNs3364.depth sc m) (fun p : Unit × (L ≃ₐ[ℚ] L) => a p.2) (fun _ => w.artinGaloisDef_1058 1 X) (R.matrix_linear_exists_lem_470 a q X) := by
  have h := R.prop_fld_2346 (ν := Unit) m (fun _ => a) (fun _ => q) (fun _ => X) (fun _ => 1)
    (by simp only [Fintype.card_unit, Nat.cast_one]; linarith [sc.artin_galois_le_lem_1846]) (fun _ => ha) (fun _ => hq)
    (fun _ => hX) (fun _ => le_rfl)
  rw [artin_galois_exists_lem_672] at h
  simpa only [one_smul] using h

theorem prime_zmod_eventually_lem {m q : ℕ} [NeZero q] {a : ConvexMeasureNs884 L} (hc : 1 ≤ c) (ha : ArtinGaloisNs2378 w sc c B m a) (hq : ConvexMeasureNs1540 w sc m q)
    {X : towerBound → convexMeasureDef_696 w.D q} (hX : MatrixLinearNs1134 X) (P : Nat.Primes) (hP : P ∈ sc.ω.S) :
    ∃ E : Unit × (L ≃ₐ[ℚ] L) → towerBound → ZMod ((P : ℕ) ^ m), w.IsPrimeZmodPropPred2 P m (sc.τ / 4) E (fun _ => w.artinGaloisDef_1058 1 X) := by
  obtain ⟨h_card_hyp_30, hIn, -⟩ := core_arithmetic_eq_lem_24 ha
  obtain ⟨-, -, g, ⟨⟨⟨-, h_mem_hyp_2884⟩, ⟨-, -, h_step_hyp_55652, hlo, -⟩⟩, -, -, prop_fld_2202⟩, -, -⟩ := ha
  have hPs : P ∈ w.IsMultiplicativeSpectrumPoint := hIn hP
  have h_step_hyp_49020 : (P : ℝ) ≤ sc.Y := (sc.computable_exists_lem_38 P hP).2
  have hP0 : (0 : ℝ) ≤ P := Nat.cast_nonneg _
  have hT := sc.artin_galois_le_lem_1846
  have hτ := sc.core_arithmetic_lt_lem_244
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith
  have h_le_hyp_2972 : (1 : ℝ) ≤ g.β := (one_le_pow₀ val_fld_5822).trans h_step_hyp_55652
  have h_mem_hyp_3552 : (1 : ℝ) ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le h_le_hyp_2972 val_fld_5822
  have h_le_hyp_10306 : g.β * sc.T ≤ sc.lo := (le_self_pow₀ h_mem_hyp_3552 (by omega)).trans hlo
  have h_le_hyp_15048 : 0 < sc.lo := by linarith
  have h_mem_hyp_2608 : 0 ≤ sc.Y := hP0.trans h_step_hyp_49020
  have h_step_hyp_1450 : (P : ℝ) ^ m ≤ sc.Y ^ m := pow_le_pow_left₀ hP0 h_step_hyp_49020 m
  have h_eq_hyp_1520 : ((P : ℕ) ^ m : ℕ) ≤ q := by
    have h1 : (P : ℝ) ^ m ≤ q := by
      have : sc.Y ^ m ≤ sc.Y ^ m * sc.lo := by
        have h_le_hyp_3136 : 1 ≤ sc.lo := by linarith
        nlinarith [pow_nonneg h_mem_hyp_2608 m]
      linarith [hq.1]
    exact_mod_cast h1
  have hUX : MatrixLinearNs1134 fun o (_ : Unit) => X o := by
    let e : convexMeasureDef_696 w.D q ≃ (Unit → convexMeasureDef_696 w.D q) :=
      { toFun := fun x _ => x, invFun := fun f => f (), left_inv := fun _ => rfl,
        right_inv := fun f => funext fun u => by cases u; rfl }
    exact PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hX e
  obtain ⟨E, h_step_hyp_57612, h_eq_hyp_6414⟩ := w.card_zmod_eq_of_prime_lem_6 (ν := Unit) hPs m (q := fun _ => q) q h_eq_hyp_1520 (fun _ => le_rfl)
    (fun _ => X) hUX
  refine ⟨E, h_step_hyp_57612, fun α τ' => (h_eq_hyp_6414 α τ').trans ?_⟩
  have core_arithmetic_eq_lem_3242 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_le_lem_8
  have hdc : (Fintype.card w.D : ℝ) ≤ w.artinGaloisDef_1328 := w.finrank_card_le_lem_22
  have h_le_hyp_1674 : 4 * (Fintype.card w.D : ℝ) ≤ sc.T := by
    rcases le_or_gt w.artinGaloisDef_1328 25 with h | h
    · linarith
    · have h2 : w.artinGaloisDef_1328 ^ 2 ≤ w.artinGaloisDef_1328 ^ 10 := pow_le_pow_right₀ (by linarith) (by norm_num)
      nlinarith
  have polynomial_rings_eq_lem_1442 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have h_le_hyp_1534 : sc.Y ^ m * sc.lo ≤ q := hq.1
  push_cast
  rw [div_le_iff₀ polynomial_rings_eq_lem_1442]
  have h_val_hyp_2 : 1 ≤ sc.τ * g.β := by
    have := mul_le_mul_of_nonneg_right h_mem_hyp_2884 (by linarith : (0 : ℝ) ≤ g.β)
    rwa [inv_mul_cancel₀ (by linarith)] at this
  have h_eq_hyp_322 : 4 * (Fintype.card w.D : ℝ) ≤ sc.τ * sc.lo := by
    have : sc.T ≤ sc.τ * (g.β * sc.T) := by nlinarith
    nlinarith
  have h_le_hyp_13416 : 0 ≤ sc.Y ^ m := pow_nonneg h_mem_hyp_2608 m
  calc (Fintype.card w.D : ℝ) * (P : ℝ) ^ m ≤ (Fintype.card w.D : ℝ) * sc.Y ^ m :=
        mul_le_mul_of_nonneg_left h_step_hyp_1450 (by linarith)
    _ ≤ sc.τ / 4 * (sc.Y ^ m * sc.lo) := by nlinarith
    _ ≤ sc.τ / 4 * q := mul_le_mul_of_nonneg_left h_le_hyp_1534 (by linarith)

end ArtinDedekindLSeries.ArtinGaloisNs36.ArtinGaloisNs2488
