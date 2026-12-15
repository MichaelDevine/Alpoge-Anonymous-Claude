module

public import Proofs.WittSubspace.LiouvilleMeasureExtractiWittSubspaceNs1116
import Proofs.CoreArithmetic.CoreArithmeticNs1266CoreArithmetic22

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction
variable {V P : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  {F : LogPlacedTensorCost P} {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {G : ℝ} {y : V → P} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}
  {r s a : ℝ} (h_ne_zero_hyp_1506 : 0 < G)
include h_ne_zero_hyp_1506

set_option linter.unusedSectionVars false

private theorem padic_val_le_lem_26 {x : ∀ v, X v} (hx : S x ≠ 0) :
    -(padicValRat ℓ (S x) : ℝ) ≤ IsLogExpAbsExistsPred F ℓ G S y :=
  le_of_forall_gt_imp_ge_of_dense fun _ hr => (witt_subspace_eq_lem_2368 h_ne_zero_hyp_1506 (Function.ne_iff.2 ⟨x, hx⟩) hr).padic_val_le_lem_4 h_ne_zero_hyp_1506 hx

private theorem padic_val_le_lem_34 {x : ∀ v, X v} (hx : S x ≠ 0) {n : ℕ} (hn : 0 < n) :
    -(padicValRat ℓ (S x) : ℝ) ≤ IsLogExpAbsExistsPred F ℓ G (tensorPower n S) y / n := by
  have hp : (tensorPower n S fun v _ => x v) = S x ^ n := by simp [tensorPower]
  have := padic_val_le_lem_26 (F := F) (ℓ := ℓ) (y := y) h_ne_zero_hyp_1506 (hp ▸ pow_ne_zero n hx : (tensorPower n S fun v _ => x v) ≠ 0)
  rw [hp, padicValRat.pow] at this
  rw [le_div_iff₀ (by exact_mod_cast hn)]
  push_cast at this
  linarith

private theorem witt_subspace_eq_lem_3084 (h0 : S ≠ 0) : Subadditive fun n => IsLogExpAbsExistsPred F ℓ G (tensorPower n S) y := fun m n => by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hm := witt_subspace_eq_lem_2368 (F := F) (ℓ := ℓ) (y := y) h_ne_zero_hyp_1506 (core_arithmetic_ne_zero_lem_650 h0 m) (lt_add_of_pos_right _ (half_pos hε))
  have hn := witt_subspace_eq_lem_2368 (F := F) (ℓ := ℓ) (y := y) h_ne_zero_hyp_1506 (core_arithmetic_ne_zero_lem_650 h0 n) (lt_add_of_pos_right _ (half_pos hε))
  linarith [((hm.tensorKronecker h_ne_zero_hyp_1506 hn).witt_subspace_eq_lem_3330 h_ne_zero_hyp_1506 (core_arithmetic_eq_lem_15122 S m n).1).witt_subspace_le_lem_788 h_ne_zero_hyp_1506 (core_arithmetic_ne_zero_lem_650 h0 _)]

private theorem tendsto_eq_lem_164 (h0 : S ≠ 0) :
    Tendsto (fun n : ℕ => IsLogExpAbsExistsPred F ℓ G (tensorPower n S) y / n) atTop (𝓝 (core_arithmetic_eq_lem_154 F ℓ G S y)) := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  have hb : BddBelow (Set.range fun n : ℕ => IsLogExpAbsExistsPred F ℓ G (tensorPower n S) y / n) := by
    refine ⟨min 0 (-(padicValRat ℓ (S x) : ℝ)), ?_⟩
    rintro _ ⟨n, rfl⟩
    rcases n.eq_zero_or_pos with rfl | hn
    · simp
    · exact (min_le_right _ _).trans (padic_val_le_lem_34 h_ne_zero_hyp_1506 hx hn)
  convert (witt_subspace_eq_lem_3084 h_ne_zero_hyp_1506 h0).tendsto_lim hb
  rw [core_arithmetic_eq_lem_154, Subadditive.lim]
  congr 1
  ext r
  exact ⟨fun ⟨n, hn, hr⟩ => ⟨n, hn, hr.symm⟩, fun ⟨n, hn, hr⟩ => ⟨n, hn, hr.symm⟩⟩

theorem witt_subspace_prop_lem_948 (h0 : S ≠ 0) (h : core_arithmetic_eq_lem_154 F ℓ G S y < a) :
    ∀ᶠ n : ℕ in atTop, WittSubspaceNs1116 F ℓ G y (tensorPower n S) (n * a) := by
  filter_upwards [(tendsto_eq_lem_164 h_ne_zero_hyp_1506 h0).eventually_lt_const h, eventually_gt_atTop 0] with n hn core_arithmetic_le_lem_1142
  exact witt_subspace_eq_lem_2368 h_ne_zero_hyp_1506 (core_arithmetic_ne_zero_lem_650 h0 n) ((div_lt_iff₀' (by exact_mod_cast core_arithmetic_le_lem_1142)).1 hn)

theorem witt_subspace_ne_zero_lem_266 (h0 : S ≠ 0) (h : core_arithmetic_eq_lem_154 F ℓ G S y < a) : ∃ n : ℕ, 0 < n ∧ WittSubspaceNs1116 F ℓ G y (tensorPower n S) (n * a) :=
  ((eventually_gt_atTop 0).and (witt_subspace_prop_lem_948 h_ne_zero_hyp_1506 h0 h)).exists

theorem WittSubspaceNs1116.witt_subspace_le_lem_568 {n : ℕ} (h : WittSubspaceNs1116 F ℓ G y (tensorPower n S) r) (h0 : S ≠ 0) : n * core_arithmetic_eq_lem_154 F ℓ G S y ≤ r := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  rcases n.eq_zero_or_pos with rfl | hn
  · simpa [tensorPower] using h.padic_val_le_lem_4 h_ne_zero_hyp_1506 (x := fun _ => Fin.elim0) (by simp [tensorPower])
  rw [← le_div_iff₀' (by exact_mod_cast hn)]
  refine csInf_le_of_le ⟨-(padicValRat ℓ (S x) : ℝ), ?_⟩ ⟨n, hn, rfl⟩ ?_
  · rintro _ ⟨k, hk, rfl⟩
    exact padic_val_le_lem_34 h_ne_zero_hyp_1506 hx hk
  · exact div_le_div_of_nonneg_right (h.witt_subspace_le_lem_788 h_ne_zero_hyp_1506 (core_arithmetic_ne_zero_lem_650 h0 n)) n.cast_nonneg

theorem WittSubspaceNs1116.abs_le_lem_2022 {n : ℕ} (h : WittSubspaceNs1116 F ℓ G y (tensorPower n S) (n * a)) (h0 : S ≠ 0) (hn : 0 < n) :
    core_arithmetic_eq_lem_154 F ℓ G S y ≤ a :=
  le_of_mul_le_mul_left (h.witt_subspace_le_lem_568 h_ne_zero_hyp_1506 h0) (by exact_mod_cast hn)

private theorem witt_subspace_prop_lem_4 (h : ∀ᶠ n : ℕ in atTop, WittSubspaceNs1116 F ℓ G y (tensorPower n S) (n * a)) :
    ∃ K : ℝ, ∀ n : ℕ, WittSubspaceNs1116 F ℓ G y (tensorPower n S) (n * a + K) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  choose r hr using fun n : ℕ => WittSubspaceNs1116.witt_subspace_exists_lem_90 (F := F) (ℓ := ℓ) (G := G) (y := y) (tensorPower n S)
  obtain ⟨K, hK⟩ := Finite.exists_le fun n : Fin N => r n - n * a
  refine ⟨max K 0, fun n => ?_⟩
  rcases lt_or_ge n N with hn | hn
  · exact (hr n).mono h_ne_zero_hyp_1506 (by linarith [hK ⟨n, hn⟩, le_max_left K 0])
  · exact (hN n hn).mono h_ne_zero_hyp_1506 (by linarith [le_max_right K 0])

private theorem sum_eq_lem_886 {ι : Type} [Fintype ι] [DecidableEq ι] {T : ι → (∀ v, X v) → ℚ} {K : ι → ℝ}
    (h : ∀ i (n : ℕ), WittSubspaceNs1116 F ℓ G y (tensorPower n (T i)) (n * a + K i)) {n : ℕ} (u : Fin n → ι) :
    WittSubspaceNs1116 F ℓ G y (sum_eq_lem_390 fun k => T (u k)) (n * a + ∑ i, K i) := by
  let e (i : ι) := Fintype.equivFin {k // u k = i}
  have hcard : ∑ i, Fintype.card {k // u k = i} = n := by
    rw [← Fintype.card_sigma, Fintype.card_congr (Equiv.sigmaFiberEquiv u), Fintype.card_fin]
  have h1 := WittSubspaceNs1116.sum_eq_lem_390 h_ne_zero_hyp_1506 fun i => h i (Fintype.card {k // u k = i})
  rw [sum_add_distrib, ← sum_mul, ← Nat.cast_sum, hcard] at h1
  refine h1.witt_subspace_eq_lem_3330 h_ne_zero_hyp_1506 (CoreArithmeticNs1646.sub' (fun v x i j => x ((e i).symm j)) fun x => ?_)
  rw [sum_eq_lem_390, sum_eq_lem_390, ← Fintype.prod_fiberwise u]
  refine prod_congr rfl fun i _ => ?_
  rw [tensorPower, ← (e i).symm.prod_comp]
  exact prod_congr rfl fun j _ => by rw [((e i).symm j).2]

theorem log_card_sum_le_lem_68 {ι : Type} [Fintype ι] (T : ι → (∀ v, X v) → ℚ) (h : ∀ i, T i ≠ 0 → core_arithmetic_eq_lem_154 F ℓ G (T i) y ≤ s)
    (h0 : ∑ i, T i ≠ 0) : core_arithmetic_eq_lem_154 F ℓ G (∑ i, T i) y ≤ s + G * Real.log (Fintype.card ι) := by
  classical
  obtain ⟨i₀, -, -⟩ := exists_ne_zero_of_sum_ne_zero h0
  have hc : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos_iff.2 ⟨i₀⟩
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have matrix_linear_eq_of_mvpoly_poly_lem_12 (i : ι) : ∀ᶠ n : ℕ in atTop, WittSubspaceNs1116 F ℓ G y (tensorPower n (T i)) (n * (s + ε)) := by
    by_cases hi : T i = 0
    · filter_upwards [eventually_gt_atTop 0] with n hn
      rw [show tensorPower n (T i) = 0 from funext fun _ => by simp [tensorPower, hi, hn.ne']]
      exact WittSubspaceNs1116.mvpoly_poly_eq_lem_20 _
    · exact witt_subspace_prop_lem_948 h_ne_zero_hyp_1506 hi ((h i hi).trans_lt (lt_add_of_pos_right _ hε))
  choose K hK using fun i => witt_subspace_prop_lem_4 h_ne_zero_hyp_1506 (matrix_linear_eq_of_mvpoly_poly_lem_12 i)
  refine CoreArithmeticNs1266.core_arithmetic_le_lem_462 (c := ∑ i, K i) fun n => WittSubspaceNs1116.witt_subspace_le_lem_568 h_ne_zero_hyp_1506 ?_ h0
  rw [show tensorPower n (∑ i, T i) = ∑ u : Fin n → ι, sum_eq_lem_390 fun k => T (u k) from
    funext fun z => by simp only [tensorPower, sum_eq_lem_390, Finset.sum_apply, Fintype.prod_sum]]
  refine WittSubspaceNs1116.core_arithmetic_prop_lem_8 (fun u => sum_eq_lem_886 h_ne_zero_hyp_1506 hK u) (le_of_eq ?_)
  rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
    ← Real.exp_log (pow_pos hc n), ← Real.exp_add, Real.log_pow]
  congr 1
  field_simp
  ring

end PlacedTensorLiouville.LiouvilleMeasureExtraction
