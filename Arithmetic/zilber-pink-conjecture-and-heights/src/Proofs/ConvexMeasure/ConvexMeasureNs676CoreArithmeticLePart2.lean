module

public import Proofs.ConvexMeasure.HeightsConvexMeasureExpPart2
public import Proofs.ConvexMeasure.ConvexMeasureNs662ArtinGalois26Part2
import Proofs.ConvexMeasure.ConvexMeasureNs676AbelianHeightsExistsPart2

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace PlacedTensorLiouville.Heights.ConvexMeasureNs676
open ConvexMeasureNs662
variable {R : ConvexMeasureNs2052} {σ : Type} [Fintype σ]

def core_arithmetic_le_lem_104 (R : ConvexMeasureNs2052) (z : σ → ℕ → ℝ) : Set (ℕ → ℝ) :=
  Set.range fun p : σ × ℕ => fun i => z p.1 i + p.2 * Real.log (2 * R.J i ^ 2 * R.P₀ i)

omit [Fintype σ] in
theorem convex_measure_eq_lem_1002 (z : σ → ℕ → ℝ) (α : σ) : ConvexMeasureNs1562.TowerConstants R (core_arithmetic_le_lem_104 R z) (z α) :=
  fun k => ⟨(α, k), rfl⟩

def CoreArithmeticNs50 (W : ConvexMeasureNs1562 R) (Z : σ → convexMeasureDef_416) (z : σ → ℕ → ℝ) (k : σ → ℕ) (a : σ × Fin R.n → ℝ≥0)
    (e : ℝ) : Prop :=
  ∀ (P : ℕ → ℕ) (Z₂ : σ → convexMeasureDef_416), (∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.coreArithmeticDef_804 i) → W.CoreArithmeticNs3170 (core_arithmetic_le_lem_104 R z) P →
    R.ConvexMeasureNs52 Z₂ z → (∀ α, R.IsAbsEqPred2 (fun i => P i ^ k α) (Z α) (Z₂ α)) →
    dist (W.ν (.fin P) (W.K Z a)) (W.ν (.fin P) (W.K Z₂ a)) ≤ e

theorem convex_measure_mem_of_tendsto_log_lem {Z : σ → convexMeasureDef_416} {z} (h : R.ConvexMeasureNs52 Z z) {m : ℕ} {u : Fin m → ℕ → ℕ}
    (h0 : ∀ b i, 0 < u b i) {w : ℝ} (hw : 0 < w)
    (hu : ∀ b, Tendsto (fun i => Real.log (u b i) / R.J i) (R.U : Filter ℕ) (𝓝 w))
    (hcop : ∀ i, Pairwise fun b b' => Nat.Coprime (u b i) (u b' i)) {k : σ → ℕ} (hk : ∀ α, 0 < k α)
    (ht : ∀ α, m * (k α * w) < R.matrix_linear_le_lem_4 (z α)) :
    ∃ H : Fin m → Set ProjectiveVarieties, ConvexMeasureNs2052.ConvexMeasureNs1580 H ∧
      ∀ b, ∀ g ∈ H b, ∀ α, R.IsAbsEqPred2 (fun i => u b i ^ k α) (Z α) (g • Z α) := by
  have two := Filter.eventually_all.2 fun b => convex_measure_eventually_of_tendsto_log_lem hw (hu b)
  refine convex_measure_mem_of_coprime_prod_lem_2 h.1 (fun b α i => u b i ^ k α) (two.mono fun i hi => ⟨fun b α =>
    (hi b).trans (Nat.le_self_pow (hk α).ne' _), fun α b b' hb => (hcop i hb).pow _ _⟩) ?_
  have IsCoreArithmeticLePred472 α := tendsto_log_sum_mem_lem_2 Finset.univ h0 hu (k α)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at IsCoreArithmeticLePred472
  exact h.subsetEqualIndicator _ (fun α i => Finset.prod_pos fun b _ => pow_pos (h0 b i) _)
    (fun α => convex_measure_prop_of_tendsto_log_lem (IsCoreArithmeticLePred472 α)) fun α => .inr ((ConvexMeasureNs2052.artin_galois_eventually_lem_6 (IsCoreArithmeticLePred472 α)).trans_lt (ht α))

theorem mvpoly_poly_ne_zero_lem_8 (W : ConvexMeasureNs1562 R) {Z : σ → convexMeasureDef_416} {z} (h : R.ConvexMeasureNs52 Z z) {k : σ → ℕ}
    {a : σ × Fin R.n → ℝ≥0} {e : ℝ} (st : CoreArithmeticNs50 W Z z k a e) {Ps : ℕ → Finset ℕ}
    (h_le_hyp_860 : ∀ i, Ps i ⊆ R.coreArithmeticDef_804 i)
    (h_step_hyp_58940 : ∀ P : ℕ → ℕ, (∀ᶠ i in (R.U : Filter ℕ), P i ∈ Ps i) → W.CoreArithmeticNs3170 (core_arithmetic_le_lem_104 R z) P)
    (ok : (CoreArithmeticNs226.fin fun i => ∏ P ∈ Ps i, P).ConvexMeasureSitesNs2 R) (G : Subgroup ProjectiveVarieties)
    (hG : ∀ g ∈ G, ∀ α, R.IsAbsEqPred2 (fun i => (∏ P ∈ Ps i, P) ^ k α) (Z α) (g • Z α)) :
    ∃ p : W.B (.fin fun i => ∏ P ∈ Ps i, P), (∀ g ∈ G, g • p = p) ∧
      dist p (W.ν _ (W.K Z a)) ≤ e := by
  have (𝔭 : CoreArithmeticNs226) : IsIsometricSMul G (W.B 𝔭) := ⟨fun g => isometry_smul (W.B 𝔭) (g : ProjectiveVarieties)⟩
  obtain ⟨p, hp, hd⟩ := CoreArithmeticNs176.convex_measure_exists_lem_512 (G := G) (W.ν _ (W.K Z a)) e fun g => by
    rw [Subgroup.smul_def, ← W.prop_fld_1510 _ _ _ ok, W.convex_measure_eq_lem_6206 _ _ _ fun α => ⟨_, h.core_arithmetic_prop_lem_3572 α⟩]
    refine W.prod_le_of_prime_lem _ _ _ e (fun i P hP => (Finset.mem_filter.1 (h_le_hyp_860 i hP)).2) ok fun P hP => ?_
    exact (dist_comm _ _).trans_le <| st P _ (hP.mono fun i hi => h_le_hyp_860 i hi) (h_step_hyp_58940 P hP)
      (h.smul g) fun α => convex_measure_prop_lem_368 (hG g g.2 α)
        (hP.mono fun i hi => pow_dvd_pow_of_dvd (Finset.dvd_prod_of_mem _ hi) _)
  exact ⟨p, fun g hg => hp ⟨g, hg⟩, hd⟩

theorem coprime_exists_of_sum_lem {a' b c : ℕ → ℕ} (W : ConvexMeasureNs908 R a' b c) {Z : σ → convexMeasureDef_416} {z}
    (h : R.ConvexMeasureNs52 Z z) {k : σ → ℕ} {a : σ × Fin R.n → ℝ≥0} {e : ℝ}
    (st : CoreArithmeticNs50 W.toConvexMeasureNs1562 Z z k a e) (hk : ∀ α, 0 < k α) (m : ℕ) {w : ℝ}
    (hw : 0 < w) (ht : ∀ α, m * (k α * w) < R.matrix_linear_le_lem_4 (z α)) :
    ∃ (u : Fin m → ℕ → ℕ) (pt : ∀ β, W.B (.fin (u β))),
      (∀ β, (CoreArithmeticNs226.fin (u β)).ConvexMeasureSitesNs2 R ∧ (CoreArithmeticNs226.fin (u β)).depth R = w) ∧
      (∀ i, Pairwise fun β β' => Nat.Coprime (u β i) (u β' i)) ∧ (∀ β i, Squarefree (u β i)) ∧
      (∃ H : Fin m → Set ProjectiveVarieties, ConvexMeasureNs2052.ConvexMeasureNs1580 H ∧ ∀ β, ∀ g ∈ H β, g • pt β = pt β) ∧
      ∀ β, dist (pt β) (W.ν _ (W.K Z a)) ≤ e := by
  obtain ⟨𝒢, h𝒢, hm, hg⟩ := W.good (core_arithmetic_le_lem_104 R z) (Set.countable_range _)
  obtain ⟨Ps, hs, hdis, -, hr⟩ := R.tendsto_log_mem_of_abs_lem 𝒢 h𝒢 hm (fun _ => 1)
    ⟨0, .of_forall fun _ => by simp⟩ (fun _ => one_pos) m hw
  have pr β i P (hP : P ∈ Ps β i) : P.Prime := (Finset.mem_filter.1 (h𝒢 i (hs β i hP))).2
  have core_arithmetic_eq_of_prime_lem_4 i β β' (coeff_ne_zero_of_val_lem : β ≠ β') : Nat.Coprime (∏ P ∈ Ps β i, P) (∏ P ∈ Ps β' i, P) :=
    Nat.Coprime.prod_left fun P hP => Nat.Coprime.prod_right fun Q hQ => (Nat.coprime_primes
      (pr β i P hP) (pr β' i Q hQ)).2 fun e => Finset.disjoint_left.1 (hdis i coeff_ne_zero_of_val_lem) hP (e ▸ hQ)
  obtain ⟨H, hH, hc⟩ := convex_measure_mem_of_tendsto_log_lem h (fun β i => Finset.prod_pos fun P hP => (pr β i P hP).pos)
    hw hr core_arithmetic_eq_of_prime_lem_4 hk ht
  choose K hK using hH.convex_measure_eq_lem_4
  choose pt matrix_linear_exists_lem_288 hd using fun β => mvpoly_poly_ne_zero_lem_8 W.toConvexMeasureNs1562 h st (fun i => (hs β i).trans (h𝒢 i))
    (fun P hP => hg P (hP.mono fun i hi => hs β i hi)) (convex_measure_prop_of_tendsto_log_lem_2 hw (hr β)) (K β)
    fun g hg => hc β g (Set.ext_iff.1 (hK β) g |>.1 hg)
  refine ⟨fun β i => ∏ P ∈ Ps β i, P, pt, fun β => ⟨convex_measure_prop_of_tendsto_log_lem_2 hw (hr β), ConvexMeasureNs2052.artin_galois_eventually_lem_6 (hr β)⟩,
    core_arithmetic_eq_of_prime_lem_4, fun β i => Finset.squarefree_prod_of_pairwise_isCoprime (fun P hP Q hQ ne =>
      Nat.coprime_iff_isRelPrime.1 ((Nat.coprime_primes (pr β i P hP) (pr β i Q hQ)).2 ne))
      fun P hP => (pr β i P hP).prime.squarefree,
    ⟨H, hH, fun β g hg => matrix_linear_exists_lem_288 β g (Set.ext_iff.1 (hK β) g |>.2 hg)⟩, hd⟩

end PlacedTensorLiouville.Heights.ConvexMeasureNs676
