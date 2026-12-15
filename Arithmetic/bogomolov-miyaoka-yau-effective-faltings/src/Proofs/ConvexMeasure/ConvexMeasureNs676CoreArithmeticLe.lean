module

public import Proofs.ConvexMeasure.HeightsConvexMeasureExp
public import Proofs.ConvexMeasure.ConvexMeasureNs662ArtinGalois26
import Proofs.ConvexMeasure.ConvexMeasureNs676AbelianHeightsExists

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace PlacedTensorLiouville.Heights.ConvexMeasureNs676
open ConvexMeasureNs662
variable {R : ConvexMeasureNs2052} {σ : Type} [Fintype σ]

def core_arithmetic_le_lem_104 (R : ConvexMeasureNs2052) (z : σ → ℕ → ℝ) : Set (ℕ → ℝ) :=
  Set.range fun p : σ × ℕ => fun i => z p.1 i + p.2 * Real.log (2 * R.J i ^ 2 * R.P₀ i)

omit [Fintype σ] in
theorem convex_measure_eq_lem_1002 (z : σ → ℕ → ℝ) (α : σ) : ConvexMeasureNs1562.TowerConstants R (core_arithmetic_le_lem_104 R z) (z α) := fun k => ⟨(α, k), rfl⟩

def CoreArithmeticNs50 (W : ConvexMeasureNs1562 R) (Z : σ → convexMeasureDef_416) (z : σ → ℕ → ℝ) (k : σ → ℕ) (a : σ × Fin R.n → ℝ≥0) (e : ℝ) : Prop :=
  ∀ (P : ℕ → ℕ) (Z₂ : σ → convexMeasureDef_416), (∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.coreArithmeticDef_804 i) → W.CoreArithmeticNs3170 (core_arithmetic_le_lem_104 R z) P →
    R.ConvexMeasureNs52 Z₂ z → (∀ α, R.IsAbsEqPred2 (fun i => P i ^ k α) (Z α) (Z₂ α)) →
    dist (W.ν (.fin P) (W.K Z a)) (W.ν (.fin P) (W.K Z₂ a)) ≤ e

theorem convex_measure_mem_of_tendsto_log_lem {Z : σ → convexMeasureDef_416} {z} (h : R.ConvexMeasureNs52 Z z) {m : ℕ} {u : Fin m → ℕ → ℕ} (h0 : ∀ b i, 0 < u b i)
    {w : ℝ} (hw : 0 < w) (hu : ∀ b, Tendsto (fun i => Real.log (u b i) / R.J i) (R.U : Filter ℕ) (𝓝 w))
    (hcop : ∀ i, Pairwise fun b b' => Nat.Coprime (u b i) (u b' i)) {k : σ → ℕ} (hk : ∀ α, 0 < k α)
    (ht : ∀ α, m * (k α * w) < R.matrix_linear_le_lem_4 (z α)) :
    ∃ H : Fin m → Set ProjectiveVarieties, ConvexMeasureNs2052.ConvexMeasureNs1580 H ∧
      ∀ b, ∀ g ∈ H b, ∀ α, R.IsAbsEqPred2 (fun i => u b i ^ k α) (Z α) (g • Z α) := by
  have IsCoreArithmeticLePred472 := fun α => tendsto_log_sum_mem_lem_2 Finset.univ h0 hu (k α)
  simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at IsCoreArithmeticLePred472
  refine convex_measure_mem_of_coprime_prod_lem_2 h.1 (fun b α i => u b i ^ k α) ?_
    (h.subsetEqualIndicator (fun α i => ∏ b, u b i ^ k α) (fun α i => ?_) (fun α => convex_measure_prop_of_tendsto_log_lem (IsCoreArithmeticLePred472 α)) fun α => ?_)
  · filter_upwards [eventually_all.2 fun b => convex_measure_eventually_of_tendsto_log_lem hw (hu b)] with i hi
    exact ⟨fun b α => (hi b).trans (Nat.le_self_pow (hk α).ne' _),
      fun α b b' h => Nat.Coprime.pow _ _ (hcop i h)⟩
  · exact Finset.prod_pos fun b _ => pow_pos (h0 b i) _
  · exact Or.inr ((ConvexMeasureNs2052.artin_galois_eventually_lem_6 (IsCoreArithmeticLePred472 α)).trans_lt (ht α))

theorem mvpoly_poly_ne_zero_lem_8 (W : ConvexMeasureNs1562 R) {Z : σ → convexMeasureDef_416} {z} (h : R.ConvexMeasureNs52 Z z) {k : σ → ℕ} {a : σ × Fin R.n → ℝ≥0}
    {e : ℝ} (st : CoreArithmeticNs50 W Z z k a e) {Ps : ℕ → Finset ℕ} (h_le_hyp_860 : ∀ i, Ps i ⊆ R.coreArithmeticDef_804 i)
    (h_step_hyp_58940 : ∀ P : ℕ → ℕ, (∀ᶠ i in (R.U : Filter ℕ), P i ∈ Ps i) → W.CoreArithmeticNs3170 (core_arithmetic_le_lem_104 R z) P)
    (ok : (CoreArithmeticNs226.fin fun i => ∏ P ∈ Ps i, P).ConvexMeasureSitesNs2 R) (G : Subgroup ProjectiveVarieties)
    (hG : ∀ g ∈ G, ∀ α, R.IsAbsEqPred2 (fun i => (∏ P ∈ Ps i, P) ^ k α) (Z α) (g • Z α)) :
    ∃ p : W.B (.fin fun i => ∏ P ∈ Ps i, P), (∀ g ∈ G, g • p = p) ∧ dist p (W.ν _ (W.K Z a)) ≤ e := by
  have : IsIsometricSMul G (W.B (.fin fun i => ∏ P ∈ Ps i, P)) := ⟨fun g => isometry_smul _ (g : ProjectiveVarieties)⟩
  obtain ⟨p, fix, sum_ne_zero_of_abs_lem⟩ := CoreArithmeticNs176.convex_measure_exists_lem_512 (G := G) (W.ν (.fin fun i => ∏ P ∈ Ps i, P) (W.K Z a)) e
    fun g => by
      rw [Subgroup.smul_def, ← W.prop_fld_1510 _ _ _ ok, W.convex_measure_eq_lem_6206 _ _ _ fun α => ⟨_, h.core_arithmetic_prop_lem_3572 α⟩, dist_comm]
      refine W.prod_le_of_prime_lem Ps _ _ _ (fun i P hP => (Finset.mem_filter.1 (h_le_hyp_860 i hP)).2) ok fun P hP => ?_
      refine st P _ (hP.mono fun i hi => h_le_hyp_860 i hi) (h_step_hyp_58940 P hP) (h.smul g) fun α => ?_
      exact convex_measure_prop_lem_368 (hG g g.2 α) (hP.mono fun i hi => pow_dvd_pow_of_dvd (Finset.dvd_prod_of_mem _ hi) _)
  exact ⟨p, fun g hg => fix ⟨g, hg⟩, sum_ne_zero_of_abs_lem⟩

theorem coprime_exists_of_sum_lem {a' b c : ℕ → ℕ} (W : ConvexMeasureNs908 R a' b c) {Z : σ → convexMeasureDef_416} {z} (h : R.ConvexMeasureNs52 Z z) {k : σ → ℕ}
    {a : σ × Fin R.n → ℝ≥0} {e : ℝ} (st : CoreArithmeticNs50 W.toConvexMeasureNs1562 Z z k a e) (hk : ∀ α, 0 < k α) (m : ℕ) {w : ℝ}
    (hw : 0 < w) (ht : ∀ α, m * (k α * w) < R.matrix_linear_le_lem_4 (z α)) :
    ∃ (u : Fin m → ℕ → ℕ) (pt : ∀ β, W.B (.fin (u β))), (∀ β, (CoreArithmeticNs226.fin (u β)).ConvexMeasureSitesNs2 R ∧ (CoreArithmeticNs226.fin (u β)).depth R = w) ∧
      (∀ i, Pairwise fun β β' => Nat.Coprime (u β i) (u β' i)) ∧ (∀ β i, Squarefree (u β i)) ∧
      (∃ H : Fin m → Set ProjectiveVarieties, ConvexMeasureNs2052.ConvexMeasureNs1580 H ∧ ∀ β, ∀ g ∈ H β, g • pt β = pt β) ∧
      ∀ β, dist (pt β) (W.ν _ (W.K Z a)) ≤ e := by
  obtain ⟨𝒢, h_le_hyp_860, h_step_hyp_56812, h_step_hyp_58940⟩ := W.good (core_arithmetic_le_lem_104 R z) (Set.countable_range _)
  obtain ⟨Ps, hPs, hdisj, -, h_step_hyp_42784⟩ :=
    R.tendsto_log_mem_of_abs_lem 𝒢 h_le_hyp_860 h_step_hyp_56812 1 (ConvexMeasureNs2052.abs_eq_lem_138 1) (fun _ => one_pos) m hw
  have prime : ∀ β i, ∀ P ∈ Ps β i, P.Prime := fun β i P hP => (Finset.mem_filter.1 (h_le_hyp_860 i (hPs β i hP))).2
  have hcop : ∀ i, Pairwise fun β β' => Nat.Coprime (∏ P ∈ Ps β i, P) (∏ P ∈ Ps β' i, P) := fun i β β' h =>
    Nat.Coprime.prod_left fun P hP => Nat.Coprime.prod_right fun P' hP' =>
      (Nat.coprime_primes (prime β i P hP) (prime β' i P' hP')).2 ((hdisj i h).forall_ne_finset hP hP')
  obtain ⟨H, hH, h_integral_hyp_50⟩ := convex_measure_mem_of_tendsto_log_lem h (u := fun β i => ∏ P ∈ Ps β i, P)
    (fun β i => Finset.prod_pos fun P hP => (prime β i P hP).pos) hw h_step_hyp_42784 hcop hk ht
  have point := fun β => (hH.convex_measure_eq_lem_4 β).elim fun G hG => (mvpoly_poly_ne_zero_lem_8 W.toConvexMeasureNs1562 h st
    (fun i => (hPs β i).trans (h_le_hyp_860 i)) (fun P hP => h_step_hyp_58940 P (hP.mono fun i hi => hPs β i hi))
    (convex_measure_prop_of_tendsto_log_lem_2 hw (h_step_hyp_42784 β)) G fun g hg α => h_integral_hyp_50 β g (hG ▸ hg) α).imp fun p hp =>
      And.intro (fun g (hg : g ∈ H β) => hp.1 g (by rwa [← hG] at hg)) hp.2
  choose pt fix sum_ne_zero_of_abs_lem using point
  refine ⟨fun β i => ∏ P ∈ Ps β i, P, pt, fun β => ⟨convex_measure_prop_of_tendsto_log_lem_2 hw (h_step_hyp_42784 β), ConvexMeasureNs2052.artin_galois_eventually_lem_6 (h_step_hyp_42784 β)⟩, hcop,
    fun β i => ?_, ⟨H, hH, fix⟩, sum_ne_zero_of_abs_lem⟩
  refine Finset.squarefree_prod_of_pairwise_isCoprime (fun P hP P' hP' h => ?_)
    fun P hP => (prime β i P hP).squarefree
  exact Nat.coprime_iff_isRelPrime.1 ((Nat.coprime_primes (prime β i P hP) (prime β i P' hP')).2 h)

end PlacedTensorLiouville.Heights.ConvexMeasureNs676
