module

public import Proofs.WittSubspace.LiouvilleMeasureExtractiWittSubspaceNs1116Part2
import Proofs.CoreArithmetic.CoreArithmeticNs1266CoreArithmetic22Part2

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction
variable {V P : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] {F : LogPlacedTensorCost P} {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {G : ℝ} {y : V → P}
  {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {r s a : ℝ} (h_ne_zero_hyp_1506 : 0 < G)
include h_ne_zero_hyp_1506

set_option linter.unusedSectionVars false

private theorem core_arithmetic_eq_lem_244 (h0 : S ≠ 0) :
    BddBelow {r | ∃ n : ℕ, 0 < n ∧ r = IsLogExpAbsExistsPred F ℓ G (tensorPower n S) y / n} := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  refine ⟨-(padicValRat ℓ (S x) : ℝ), ?_⟩
  rintro _ ⟨n, hn, rfl⟩
  rw [le_div_iff₀ (by exact_mod_cast hn)]
  refine le_of_forall_gt_imp_ge_of_dense fun r hr => ?_
  have := (witt_subspace_eq_lem_2368 h_ne_zero_hyp_1506 (core_arithmetic_ne_zero_lem_650 h0 n) hr).padic_val_le_lem_4 h_ne_zero_hyp_1506 (x := fun v _ => x v)
    (by simpa [tensorPower] using pow_ne_zero n hx)
  simp [tensorPower, padicValRat.pow] at this
  linarith

private theorem witt_subspace_eq_lem_3084 (h0 : S ≠ 0) : Subadditive fun n => IsLogExpAbsExistsPred F ℓ G (tensorPower n S) y := by
  intro m n
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have h := fun k => witt_subspace_eq_lem_2368 h_ne_zero_hyp_1506 (F := F) (ℓ := ℓ) (y := y) (core_arithmetic_ne_zero_lem_650 h0 k)
    (lt_add_of_pos_right _ (half_pos hε))
  have := (((h m).tensorKronecker h_ne_zero_hyp_1506 (h n)).witt_subspace_eq_lem_3330 h_ne_zero_hyp_1506 (core_arithmetic_eq_lem_15122 S m n).1).witt_subspace_le_lem_788 h_ne_zero_hyp_1506 (core_arithmetic_ne_zero_lem_650 h0 _)
  dsimp only
  linarith

private theorem tendsto_eq_lem_164 (h0 : S ≠ 0) :
    Tendsto (fun n : ℕ => IsLogExpAbsExistsPred F ℓ G (tensorPower n S) y / n) atTop (𝓝 (core_arithmetic_eq_lem_154 F ℓ G S y)) := by
  have hs := witt_subspace_eq_lem_3084 h_ne_zero_hyp_1506 (F := F) (ℓ := ℓ) (y := y) h0
  obtain ⟨b, hb⟩ := core_arithmetic_eq_lem_244 h_ne_zero_hyp_1506 (F := F) (ℓ := ℓ) (y := y) h0
  rw [show core_arithmetic_eq_lem_154 F ℓ G S y = hs.lim by
    rw [Subadditive.lim]; unfold core_arithmetic_eq_lem_154; congr 1; ext
    constructor <;> rintro ⟨n, hn, e⟩ <;> exact ⟨n, hn, e.symm⟩]
  refine hs.tendsto_lim ⟨min 0 b, ?_⟩
  rintro _ ⟨_ | n, rfl⟩
  · simp
  · exact (min_le_right _ _).trans (hb ⟨_, n.succ_pos, rfl⟩)

theorem witt_subspace_prop_lem_948 (h0 : S ≠ 0) (h : core_arithmetic_eq_lem_154 F ℓ G S y < a) :
    ∀ᶠ n : ℕ in atTop, WittSubspaceNs1116 F ℓ G y (tensorPower n S) (n * a) := by
  filter_upwards [(tendsto_eq_lem_164 h_ne_zero_hyp_1506 h0).eventually_lt_const h, eventually_gt_atTop 0] with n hn core_arithmetic_le_lem_1142
  rw [div_lt_iff₀ (by exact_mod_cast core_arithmetic_le_lem_1142), mul_comm] at hn
  exact witt_subspace_eq_lem_2368 h_ne_zero_hyp_1506 (core_arithmetic_ne_zero_lem_650 h0 n) hn

theorem witt_subspace_ne_zero_lem_266 (h0 : S ≠ 0) (h : core_arithmetic_eq_lem_154 F ℓ G S y < a) :
    ∃ n : ℕ, 0 < n ∧ WittSubspaceNs1116 F ℓ G y (tensorPower n S) (n * a) :=
  ((eventually_gt_atTop 0).and (witt_subspace_prop_lem_948 h_ne_zero_hyp_1506 h0 h)).exists

theorem WittSubspaceNs1116.witt_subspace_le_lem_568 {n : ℕ} (h : WittSubspaceNs1116 F ℓ G y (tensorPower n S) r) (h0 : S ≠ 0) :
    n * core_arithmetic_eq_lem_154 F ℓ G S y ≤ r := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simpa [tensorPower] using h.padic_val_le_lem_4 h_ne_zero_hyp_1506 (x := fun _ i => i.elim0) (by simp [tensorPower])
  · have h1 : core_arithmetic_eq_lem_154 F ℓ G S y ≤ IsLogExpAbsExistsPred F ℓ G (tensorPower n S) y / n := csInf_le (core_arithmetic_eq_lem_244 h_ne_zero_hyp_1506 h0) ⟨n, hn, rfl⟩
    have h2 := h.witt_subspace_le_lem_788 h_ne_zero_hyp_1506 (core_arithmetic_ne_zero_lem_650 h0 n)
    rw [le_div_iff₀ (by exact_mod_cast hn)] at h1
    linarith

theorem WittSubspaceNs1116.abs_le_lem_2022 {n : ℕ} (h : WittSubspaceNs1116 F ℓ G y (tensorPower n S) (n * a)) (h0 : S ≠ 0) (hn : 0 < n) :
    core_arithmetic_eq_lem_154 F ℓ G S y ≤ a :=
  le_of_mul_le_mul_left (h.witt_subspace_le_lem_568 h_ne_zero_hyp_1506 h0) (by exact_mod_cast hn)

private theorem witt_subspace_prop_lem_4 (h : ∀ᶠ n : ℕ in atTop, WittSubspaceNs1116 F ℓ G y (tensorPower n S) (n * a)) :
    ∃ K : ℝ, ∀ n : ℕ, WittSubspaceNs1116 F ℓ G y (tensorPower n S) (n * a + K) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  choose c hc using fun n : ℕ => WittSubspaceNs1116.witt_subspace_exists_lem_90 (F := F) (ℓ := ℓ) (G := G) (y := y) (tensorPower n S)
  obtain ⟨K, hK⟩ := Finite.exists_le fun i : Fin N => c i - i * a
  refine ⟨max K 0, fun n => ?_⟩
  rcases lt_or_ge n N with hn | hn
  · exact (hc n).mono h_ne_zero_hyp_1506 (by linarith [le_max_left K 0, (hK ⟨n, hn⟩ : c n - n * a ≤ K)])
  · exact (hN n hn).mono h_ne_zero_hyp_1506 (by linarith [le_max_right K 0])

private theorem sum_eq_lem_886 {ι : Type} [Fintype ι] [DecidableEq ι] {T : ι → (∀ v, X v) → ℚ}
    {K : ι → ℝ} (h : ∀ i (n : ℕ), WittSubspaceNs1116 F ℓ G y (tensorPower n (T i)) (n * a + K i)) {n : ℕ}
    (u : Fin n → ι) : WittSubspaceNs1116 F ℓ G y (sum_eq_lem_390 fun k => T (u k)) (n * a + ∑ i, K i) := by
  let e i := (Fintype.equivFin {k // u k = i}).symm
  have hc : ∑ i, Fintype.card {k // u k = i} = n := by
    simpa using Fintype.card_congr (Equiv.sigmaFiberEquiv u)
  have hK := WittSubspaceNs1116.sum_eq_lem_390 h_ne_zero_hyp_1506 fun i => h i (Fintype.card {k // u k = i})
  refine (hK.witt_subspace_eq_lem_3330 h_ne_zero_hyp_1506 (CoreArithmeticNs1646.sub' (fun v z i j => z (e i j).1) fun z => ?_)).mono h_ne_zero_hyp_1506 ?_
  · simp only [sum_eq_lem_390, tensorPower]
    refine (Fintype.prod_fiberwise u _).symm.trans (prod_congr rfl fun i _ => ?_)
    rw [← (e i).prod_comp]
    exact prod_congr rfl fun j _ => by rw [(e i j).2]
  · rw [sum_add_distrib, ← sum_mul, ← Nat.cast_sum, hc]

theorem log_card_sum_le_lem_68 {ι : Type} [Fintype ι] (T : ι → (∀ v, X v) → ℚ)
    (h : ∀ i, T i ≠ 0 → core_arithmetic_eq_lem_154 F ℓ G (T i) y ≤ s) (h0 : ∑ i, T i ≠ 0) :
    core_arithmetic_eq_lem_154 F ℓ G (∑ i, T i) y ≤ s + G * Real.log (Fintype.card ι) := by
  classical
  rcases isEmpty_or_nonempty ι with _ | _
  · simp at h0
  have hι : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hK : ∀ i, ∃ K : ℝ, ∀ n : ℕ, WittSubspaceNs1116 F ℓ G y (tensorPower n (T i)) (n * (s + ε) + K) := fun i => by
    refine witt_subspace_prop_lem_4 h_ne_zero_hyp_1506 ?_
    by_cases hi : T i = 0
    · filter_upwards [eventually_gt_atTop 0] with n hn
      rw [show tensorPower n (T i) = 0 from funext fun z => by simp [tensorPower, hi, hn.ne']]
      exact WittSubspaceNs1116.mvpoly_poly_eq_lem_20 _
    · exact witt_subspace_prop_lem_948 h_ne_zero_hyp_1506 hi (by linarith [h i hi])
  choose K hK using hK
  have hw : ∀ n : ℕ, WittSubspaceNs1116 F ℓ G y (tensorPower n (∑ i, T i))
      (n * (s + ε) + ∑ i, K i + n * (G * Real.log (Fintype.card ι))) := fun n => by
    rw [show tensorPower n (∑ i, T i) = ∑ u : Fin n → ι, sum_eq_lem_390 fun k => T (u k) from
      funext fun z => by simp [tensorPower, sum_eq_lem_390, Fintype.prod_sum]]
    refine WittSubspaceNs1116.core_arithmetic_prop_lem_8 (fun u => sum_eq_lem_886 h_ne_zero_hyp_1506 hK u) ?_
    rw [add_div _ (_ * _), mul_div_assoc, mul_div_cancel_left₀ _ h_ne_zero_hyp_1506.ne', Real.exp_add,
      Real.exp_nat_mul, Real.exp_log hι]
    simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    exact le_of_eq (mul_comm _ _)
  exact CoreArithmeticNs1266.core_arithmetic_le_lem_462 (c := ∑ i, K i) fun n => by linarith [(hw n).witt_subspace_le_lem_568 h_ne_zero_hyp_1506 h0]

end PlacedTensorLiouville.LiouvilleMeasureExtraction
