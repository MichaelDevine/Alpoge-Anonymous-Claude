module
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618Abs46
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ArtinGaloisCard

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

private theorem WittSubspaceNs8.measurable_lt_lem_22 {g : CoreArithmeticNs2422} (S : WittSubspaceNs8 g) {n : ℕ} (hf : ∀ i, S.f i ≤ n) : ConvexMeasureNs1910 n S.convex_measure_eq_lem_2594 := by
  refine ⟨fun m => ?_, ⟨g.K, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · unfold WittSubspaceNs8.convex_measure_eq_lem_2594
    refine Finset.measurable_sum _ fun i _ => ?_
    split_ifs
    · exact (measurable_const.indicator measurableSet_Ioc).const_mul _
    · exact measurable_const
  · unfold WittSubspaceNs8.convex_measure_eq_lem_2594
    calc _ ≤ ∑ _i ∈ Finset.range g.K, (1 : ℝ≥0) := Finset.sum_le_sum fun i _ => by
          split_ifs
          · calc S.φ i * (g.absDef_114 i).indicator 1 μ ≤ 1 * 1 :=
                mul_le_mul' (S.prop_fld_1072 i) (Set.indicator_le_self' (fun _ _ => zero_le_one) μ)
              _ = 1 := one_mul 1
          · exact zero_le_one
      _ = g.K := by simp
  · unfold WittSubspaceNs8.convex_measure_eq_lem_2594
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases h : m + 1 < S.f i
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h]
      exact bot_le
  · funext μ
    unfold WittSubspaceNs8.convex_measure_eq_lem_2594
    refine Finset.sum_eq_zero fun i _ => ?_
    have := hf i
    rw [if_neg (by omega)]

variable {g : CoreArithmeticNs2422} {Lp : ℕ}

theorem TowerConstants.convex_measure_eq_zero_lem_378 (t : TowerConstants g Lp) {r n : ℕ} (hr : r ≤ n) : ConvexMeasureNs1910 n (t.trunc r).convex_measure_eq_lem_2594 :=
  (t.trunc r).measurable_lt_lem_22 fun i => (t.core_arithmetic_eq_zero_lem_486 r i).trans hr

theorem TowerConstants.convex_measure_eq_zero_lem_994 (t : TowerConstants g Lp) : (t.trunc 0).convex_measure_eq_lem_2594 = 0 := by
  funext m μ
  unfold WittSubspaceNs8.convex_measure_eq_lem_2594
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [t.core_arithmetic_eq_zero_lem_130 i, if_neg (by omega)]

namespace CoreArithmeticNs884
variable (L : CoreArithmeticNs884)

def val_iff_lem_8 (r : ℕ) (hr : r < L.n) (j : ℕ) : Option (Fin r ⊕ Fin (L.n - r)) :=
  if h : j < r then some (.inl ⟨j, h⟩) else if j = r then none
  else if h' : j - r - 1 < L.n - r then some (.inr ⟨j - r - 1, h'⟩) else some (.inr ⟨L.n - r - 1, by omega⟩)

theorem artin_galois_lt_lem_918 {r : ℕ} (hr : r < L.n) {j : ℕ} (hj : j ≤ L.n) : L.absDef_46 r (L.val_iff_lem_8 r hr j) = j := by
  unfold val_iff_lem_8
  split_ifs with h1 h2 h3 <;> simp [absDef_46] <;> omega

theorem artin_galois_eq_lem_4160 (t : TowerConstants g Lp) {r : ℕ} (hr : r < L.n) (j : ℕ) :
    L.coreArithmeticDef_1562 t r (L.val_iff_lem_8 r hr j) = (t.trunc (L.n - j)).convex_measure_eq_lem_2594 := by
  unfold coreArithmeticDef_1562
  by_cases hj : j ≤ L.n
  · rw [L.artin_galois_lt_lem_918 hr hj]
  · have h : L.absDef_46 r (L.val_iff_lem_8 r hr j) = L.n := by
      unfold val_iff_lem_8
      split_ifs with h1 h2 h3 <;> simp [absDef_46] <;> omega
    rw [h, Nat.sub_self, show L.n - j = 0 by omega]

theorem core_arithmetic_iff_lem_1022 {r : ℕ} (hr : r < L.n) {i j : ℕ} (hi : i ≤ L.n) (hj : j ≤ L.n) (h : L.val_iff_lem_8 r hr i = L.val_iff_lem_8 r hr j) :
    i = j := by
  rw [← L.artin_galois_lt_lem_918 hr hi, ← L.artin_galois_lt_lem_918 hr hj, h]

theorem artin_galois_eq_lem_5400 {r : ℕ} (hr : r < L.n) (α : Option (Fin r ⊕ Fin (L.n - r))) (hα : L.absDef_46 r α < L.n) :
    L.val_iff_lem_8 r hr (L.absDef_46 r α) = α := by
  rcases α with _ | a | b
  · simp [absDef_46, val_iff_lem_8]
  · have := a.2
    simp [absDef_46, val_iff_lem_8, a.2]
  · have := b.2
    simp only [absDef_46] at hα ⊢
    unfold val_iff_lem_8
    rw [dif_neg (by omega), if_neg (by omega), dif_pos (by omega)]
    exact congrArg (fun x => some (Sum.inr x)) (Fin.ext (by rw [Fin.val_mk]; omega))

theorem artin_galois_eq_lem_9324 {w : CombinatoricsGraphNs232} {ω : ConvexMeasureNs10} {q : ℕ} [NeZero q] {n : ℕ} {a a' : ℕ → ℝ → ℝ≥0}
    {R B e τ ε : ℝ} (h : a = a') (J : w.ArtinGaloisNs814 ω q n a R B e τ ε) :
    (cast (congrArg (fun b => w.ArtinGaloisNs814 ω q n b R B e τ ε) h) J).Y = J.Y := by
  subst h
  rfl

theorem artin_galois_prop_lem_2950 (w : CombinatoricsGraphNs232) {sc : CoreArithmeticNs3364} (t : TowerConstants g Lp) {r : ℕ} (hr : r < L.n) (hn : L.n ≤ sc.n)
    {G₀ e₀ ε₀ : ℝ} {ι : Type} (s : Finset ι) (cd : ι → ℕ) (hcd : ∀ i ∈ s, cd i < L.n)
    (hinj : ∀ i ∈ s, ∀ j ∈ s, cd i = cd j → i = j) (hcov : ∀ j < L.n, ∃ i ∈ s, cd i = j)
    (q : ι → ℕ) [∀ i, NeZero (q i)]
    (J : ∀ i, w.ArtinGaloisNs814 sc.ω (q i) sc.n (t.trunc (L.n - cd i)).convex_measure_eq_lem_2594 G₀ G₀ e₀ sc.τ ε₀)
    (Z : ∀ i, towerBound → ZMod (q i)) (IsConvexMeasureExistsPred82 : ∀ i ∈ s, MatrixLinearNs1134 (Z i)) (V : Option (Fin r ⊕ Fin (L.n - r)) → towerBound → ℤ)
    (hV : ∀ i ∈ s, V (L.val_iff_lem_8 r hr (cd i)) = core_arithmetic_iff_lem_206 (Z i)) (he₀ : 0 < e₀)
    (hε : ((L.n : ℝ) + 1) * ε₀ + sc.e / 2 ≤ 1 / 10) (he : 60 * ((L.n : ℝ) + 1) * e₀ ≤ sc.e) (hG₀ : 1 ≤ G₀)
    (h_log_hyp_136 : Real.log (G₀ / e₀) ≤ sc.T) (hN : (L.n : ℝ) + 1 ≤ Real.exp sc.T)
    (hG : 10 ^ 5 * ((L.n : ℝ) + 1) ^ 2 * sc.T * G₀ ≤ sc.G) :
    w.ArtinGaloisNs2986 sc (L.coreArithmeticDef_1562 t r) V (core_arithmetic_prop_lem_1546 s fun i => (J i).Y (Z i)) := by
  classical
  obtain ⟨i₀, hi₀, -⟩ := hcov 0 (by omega)
  have hε₀ : 0 ≤ ε₀ :=
    le_trans (Finset.sum_nonneg fun P _ => sc.ω.nonneg P) ((J i₀).names (Z i₀) (IsConvexMeasureExistsPred82 i₀ hi₀))
  let J' : ∀ i, w.ArtinGaloisNs814 sc.ω (q i) sc.n (L.coreArithmeticDef_1562 t r (L.val_iff_lem_8 r hr (cd i))) G₀ G₀ e₀ sc.τ ε₀ := fun i =>
    cast (congrArg (fun b => w.ArtinGaloisNs814 sc.ω (q i) sc.n b G₀ G₀ e₀ sc.τ ε₀) (L.artin_galois_eq_lem_4160 t hr (cd i)).symm) (J i)
  have hY : ∀ i, (J' i).Y = (J i).Y := fun i => artin_galois_eq_lem_9324 (L.artin_galois_eq_lem_4160 t hr (cd i)).symm (J i)
  have hcard : s.card ≤ L.n + 1 := by
    have : s.card ≤ (Finset.range L.n).card :=
      Finset.card_le_card_of_injOn cd (fun i hi => Finset.mem_coe.2 (Finset.mem_range.2 (hcd i hi)))
        fun i hi j hj h => hinj i hi j hj h
    rw [Finset.card_range] at this
    omega
  have h_inj_hyp_128 : ∀ i ∈ s, ∀ j ∈ s, L.val_iff_lem_8 r hr (cd i) = L.val_iff_lem_8 r hr (cd j) → i = j := fun i hi j hj h =>
    hinj i hi j hj (L.core_arithmetic_iff_lem_1022 hr (hcd i hi).le (hcd j hj).le h)
  have ha0 : ∀ α, (∀ i ∈ s, L.val_iff_lem_8 r hr (cd i) ≠ α) → L.coreArithmeticDef_1562 t r α = 0 := by
    intro α hα
    by_cases h : L.absDef_46 r α < L.n
    · obtain ⟨i, hi, hci⟩ := hcov _ h
      exact absurd (by rw [hci, L.artin_galois_eq_lem_5400 hr α h]) (hα i hi)
    · unfold coreArithmeticDef_1562
      rw [show L.n - L.absDef_46 r α = 0 by omega]
      exact t.convex_measure_eq_zero_lem_994
  have ha : ∀ α, ConvexMeasureNs1910 sc.n (L.coreArithmeticDef_1562 t r α) := fun α =>
    t.convex_measure_eq_zero_lem_378 ((Nat.sub_le _ _).trans hn)
  have key := w.artin_galois_prop_of_card_lem_80 (sc := sc) s hcard (by omega) (fun i => L.val_iff_lem_8 r hr (cd i)) h_inj_hyp_128
    (L.coreArithmeticDef_1562 t r) ha0 ha J' hε₀ Z IsConvexMeasureExistsPred82 V hV he₀ (by push_cast; linarith) (by push_cast; linarith) hG₀ h_log_hyp_136
    (by push_cast; linarith) (by push_cast; linarith)
  simpa only [hY] using key

theorem artin_galois_eq_lem_5580 {k : ℕ} (hk : k < L.n) : MatrixLinearNs1134 (L.X k) := by
  have h1 := CombinatoricsGraphNs104.convex_measure_eq_lem_6298 (E := fun ω (k : Fin L.n) => L.X k ω)
    (E' := fun ω => (L.Z ω, L.R ω, fun j : Fin L.N => (L.CoreArithmeticNs286 j ω, L.MatrixLinearNs332 j ω))) L.deriv_norm_eventually_lem
  exact (convex_measure_iff_lem_316.1 h1).1 ⟨k, hk⟩

end CoreArithmeticNs884
end AnalyticZeroFree
