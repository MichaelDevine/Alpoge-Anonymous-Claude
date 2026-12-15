module

public import Proofs.WittSubspace.LiouvilleMeasureExtractiWittSubspaceLtPart2

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction
variable {V P : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)]

set_option linter.unusedSectionVars false

def WittSubspaceNs1116 (F : LogPlacedTensorCost P) (ℓ : ℕ) (G : ℝ) (y : V → P) (T : (∀ v, X v) → ℚ) (r : ℝ) : Prop :=
  ∃ (J : ℕ) (t : Fin J → (∀ v, X v) → ℚ) (m : Fin J → ℤ), (∀ j, WittSubspaceNs760 ℓ (m j) (t j)) ∧
    T = ∑ j, t j ∧ ∑ j, Real.exp ((F.val (core_arithmetic_eq_lem_4396 (t j) y) - m j) / G) ≤ Real.exp (r / G)

variable {F : LogPlacedTensorCost P} {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {G : ℝ} {y : V → P} {S : (∀ v, X v) → ℚ}
  {T : (∀ v, Y v) → ℚ} {r s : ℝ}

theorem sum_eq_lem_1532 {ι : Type} [Fintype ι] (t : ι → (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) :
    tensorKronecker (∑ j, t j) T = ∑ j, tensorKronecker (t j) T := by
  funext z; simp [tensorKronecker, sum_mul]

namespace WittSubspaceNs1116

theorem sum_prop_of_exp_lem {ι : Type} [Fintype ι] (t : ι → (∀ v, X v) → ℚ) (m : ι → ℤ)
    (h : ∀ j, WittSubspaceNs760 ℓ (m j) (t j))
    (hr : ∑ j, Real.exp ((F.val (core_arithmetic_eq_lem_4396 (t j) y) - m j) / G) ≤ Real.exp (r / G)) :
    WittSubspaceNs1116 F ℓ G y (∑ j, t j) r := by
  let e := Fintype.equivFin ι
  exact ⟨_, fun k => t (e.symm k), fun k => m (e.symm k), fun k => h _,
    (Fintype.sum_equiv e.symm _ _ fun _ => rfl).symm,
    (Fintype.sum_equiv e.symm _ _ fun _ => rfl).trans_le hr⟩

theorem mvpoly_poly_eq_lem_20 (r : ℝ) : WittSubspaceNs1116 F ℓ G y (0 : (∀ v, X v) → ℚ) r :=
  ⟨0, Fin.elim0, Fin.elim0, fun j => j.elim0, by simp,
    by rw [Fin.sum_univ_zero]; exact (Real.exp_pos _).le⟩

theorem matrix_linear_eq_lem_138 {m : ℤ} (h : WittSubspaceNs760 ℓ m S) : WittSubspaceNs1116 F ℓ G y S (F.val (core_arithmetic_eq_lem_4396 S y) - m) :=
  ⟨1, fun _ => S, fun _ => m, fun _ => h, by simp, by simp⟩

theorem witt_subspace_exists_lem_90 (S : (∀ v, X v) → ℚ) : ∃ r, WittSubspaceNs1116 F ℓ G y S r := by
  obtain ⟨m, hm⟩ := witt_subspace_exists_lem_142 (ℓ := ℓ) S
  exact ⟨_, matrix_linear_eq_lem_138 hm⟩

theorem core_arithmetic_prop_lem_8 {ι : Type} [Fintype ι] {x : ι → (∀ v, X v) → ℚ} {w : ι → ℝ}
    (h : ∀ i, WittSubspaceNs1116 F ℓ G y (x i) (w i))
    (hr : ∑ i, Real.exp (w i / G) ≤ Real.exp (r / G)) : WittSubspaceNs1116 F ℓ G y (∑ i, x i) r := by
  choose J t m ht hx hw using h
  rw [sum_congr rfl fun i _ => hx i, ← Fintype.sum_sigma']
  exact sum_prop_of_exp_lem _ _ (fun p => ht p.1 p.2)
    (by rw [Fintype.sum_sigma]; exact (sum_le_sum fun i _ => hw i).trans hr)

variable (h_ne_zero_hyp_1506 : 0 < G)
include h_ne_zero_hyp_1506

theorem mono (h : WittSubspaceNs1116 F ℓ G y S r) (hr : r ≤ s) : WittSubspaceNs1116 F ℓ G y S s := by
  obtain ⟨J, t, m, ht, hS, hle⟩ := h
  exact ⟨J, t, m, ht, hS, hle.trans (Real.exp_le_exp.2 (div_le_div_of_nonneg_right hr h_ne_zero_hyp_1506.le))⟩

theorem map (L : ((∀ v, Y v) → ℚ) → (∀ v, X v) → ℚ)
    (hL : ∀ J (t : Fin J → _), L (∑ j, t j) = ∑ j, L (t j))
    {k : ℤ} {c : ℝ} (hk : ∀ m t, WittSubspaceNs760 ℓ m t → WittSubspaceNs760 ℓ (m + k) (L t))
    (hc : ∀ t, F.val (core_arithmetic_eq_lem_4396 (L t) y) ≤ F.val (core_arithmetic_eq_lem_4396 t y) + c) (h : WittSubspaceNs1116 F ℓ G y T r) :
    WittSubspaceNs1116 F ℓ G y (L T) (r + (c - k)) := by
  obtain ⟨J, t, m, ht, rfl, hr⟩ := h
  refine ⟨J, fun j => L (t j), fun j => m j + k, fun j => hk _ _ (ht j), hL J t, ?_⟩
  calc _ ≤ ∑ j, Real.exp ((F.val (core_arithmetic_eq_lem_4396 (t j) y) - m j) / G) * Real.exp ((c - k) / G) :=
        sum_le_sum fun j _ => by
          rw [← Real.exp_add, Real.exp_le_exp, ← add_div]
          exact div_le_div_of_nonneg_right (by push_cast; linarith [hc (t j)]) h_ne_zero_hyp_1506.le
    _ ≤ _ := by
        rw [← sum_mul, add_div, Real.exp_add]
        exact mul_le_mul_of_nonneg_right hr (Real.exp_pos _).le

theorem witt_subspace_eq_lem_3330 (h : CoreArithmeticNs1646 S T) (hT : WittSubspaceNs1116 F ℓ G y T r) : WittSubspaceNs1116 F ℓ G y S r := by
  obtain ⟨A, hA⟩ := h
  have := hT.map h_ne_zero_hyp_1506 (tensorLiouvilleDef_120 fun v a b => (A v a b : ℚ)) (fun J t => sum_mem_lem_1684 _ _ _) (k := 0)
    (c := 0) (fun m t h => by rw [add_zero]; exact h.tensorLiouvilleDef_120 A)
    fun t => by rw [add_zero]; exact F.tensor_liouville_le_lem_2 (CoreArithmeticNs1646.tensor_liouville_le_lem_2 ⟨A, fun _ => rfl⟩) y
  rwa [Int.cast_zero, sub_zero, add_zero, ← funext hA] at this

theorem smul (c : ℚ) (h : WittSubspaceNs1116 F ℓ G y S r) : WittSubspaceNs1116 F ℓ G y (c • S) (r - padicValRat ℓ c) := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [zero_smul]; exact mvpoly_poly_eq_lem_20 _
  have := h.map h_ne_zero_hyp_1506 (fun t => c • t) (fun _ _ => smul_sum ..) (k := padicValRat ℓ c) (c := 0)
    (fun m t h => h.smul c) fun t => (F.smul hc t y).trans_le (le_add_of_nonneg_right le_rfl)
  rwa [zero_sub, ← sub_eq_add_neg] at this

protected theorem tensorKronecker (hS : WittSubspaceNs1116 F ℓ G y S r) (hT : WittSubspaceNs1116 F ℓ G y T s) :
    WittSubspaceNs1116 F ℓ G y (tensorKronecker S T) (r + s) := by
  obtain ⟨J, t, m, ht, rfl, hr⟩ := hS
  rw [sum_eq_lem_1532]
  refine WittSubspaceNs1116.core_arithmetic_prop_lem_8 (fun j => hT.map h_ne_zero_hyp_1506 (tensorKronecker (t j))
    (fun _ u => funext fun z => by simp [tensorKronecker, Finset.sum_apply, mul_sum]) (k := m j)
    (c := F.val (core_arithmetic_eq_lem_4396 (t j) y)) (fun m' u h => by rw [add_comm]; exact (ht j).tensorKronecker h)
    fun u => (F.tensor_liouville_le_lem_8 _ _ y).trans_eq (add_comm _ _)) ?_
  simp only [add_div, Real.exp_add, ← mul_sum]
  exact (mul_le_mul_of_nonneg_left hr (Real.exp_pos _).le).trans_eq (mul_comm _ _)

theorem witt_subspace_eq_lem_2130 (h : ∀ x, S x = 1) : WittSubspaceNs1116 F ℓ G y S 0 := by
  have h1 := matrix_linear_eq_lem_138 (F := F) (ℓ := ℓ) (G := G) (y := y)
    (WittSubspaceNs760.combinatorics_graph_prop_lem_4 (fun _ => ⟨1, by simp [tensorPower]⟩ : Integral (tensorPower 0 S)))
  rw [F.pow, Nat.cast_zero, zero_mul, Int.cast_zero, sub_zero] at h1
  exact h1.witt_subspace_eq_lem_3330 h_ne_zero_hyp_1506 (CoreArithmeticNs1646.sub' (fun _ a _ => a) fun x => by simp [tensorPower, h x])

protected theorem sum_eq_lem_390 {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → V → Type}
    [∀ i v, Fintype (X i v)] {T : ∀ i, (∀ v, X i v) → ℚ} {r : ι → ℝ}
    (h : ∀ i, WittSubspaceNs1116 F ℓ G y (T i) (r i)) :
    WittSubspaceNs1116 F ℓ G y (sum_eq_lem_390 T) (∑ i, r i) := by
  have key (s : Finset ι) :
      WittSubspaceNs1116 F ℓ G y (fun z : ∀ v, ∀ i, X i v => ∏ i ∈ s, T i fun v => z v i) (∑ i ∈ s, r i) := by
    induction s using Finset.induction_on with
    | empty => rw [sum_empty]; exact witt_subspace_eq_lem_2130 h_ne_zero_hyp_1506 fun _ => prod_empty
    | @insert j s hj ih =>
      rw [sum_insert hj]
      exact ((h j).tensorKronecker h_ne_zero_hyp_1506 ih).witt_subspace_eq_lem_3330 h_ne_zero_hyp_1506 (CoreArithmeticNs1646.sub' (fun v a => (a j, a)) fun x => by
        rw [prod_insert hj]; rfl)
  exact key univ

protected theorem tensorPower (h : WittSubspaceNs1116 F ℓ G y S r) (n : ℕ) : WittSubspaceNs1116 F ℓ G y (tensorPower n S) (n * r) := by
  have := WittSubspaceNs1116.sum_eq_lem_390 h_ne_zero_hyp_1506 (X := fun _ : Fin n => X) fun _ => h
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  exact this

theorem padic_val_le_lem_4 (h : WittSubspaceNs1116 F ℓ G y S r) {x : ∀ v, X v} (hx : S x ≠ 0) :
    -(padicValRat ℓ (S x) : ℝ) ≤ r := by
  obtain ⟨J, t, m, ht, rfl, hr⟩ := h
  obtain ⟨j, hj⟩ := padic_val_sum_exists_lem ht hx
  have h1 := (single_le_sum (fun i _ => (Real.exp_pos ((F.val (core_arithmetic_eq_lem_4396 (t i) y) - m i) / G)).le)
    (mem_univ j)).trans hr
  rw [Real.exp_le_exp, div_le_div_iff_of_pos_right h_ne_zero_hyp_1506] at h1
  have h2 := F.tensor_liouville_le_lem_6 (core_arithmetic_eq_lem_4396 (t j) y)
  have h3 : (m j : ℝ) ≤ padicValRat ℓ ((∑ j, t j) x) := by exact_mod_cast hj
  linarith

end WittSubspaceNs1116

section sumDef_256
variable (h_ne_zero_hyp_1506 : 0 < G)
include h_ne_zero_hyp_1506

private theorem log_exp_sum_prop_lem {J : ℕ} {t : Fin J → (∀ v, X v) → ℚ} {m : Fin J → ℤ}
    (hm : ∀ j, WittSubspaceNs760 ℓ (m j) (t j)) (h0 : ∑ j, t j ≠ 0) :
    WittSubspaceNs1116 F ℓ G y (∑ j, t j) (G * Real.log (∑ j, Real.exp ((F.val (core_arithmetic_eq_lem_4396 (t j) y) - m j) / G))) := by
  obtain ⟨j, -, -⟩ := exists_ne_zero_of_sum_ne_zero h0
  refine ⟨J, t, m, hm, rfl, le_of_eq ?_⟩
  rw [mul_div_cancel_left₀ _ h_ne_zero_hyp_1506.ne',
    Real.exp_log (sum_pos (fun i _ => Real.exp_pos _) ⟨j, mem_univ j⟩)]

theorem WittSubspaceNs1116.witt_subspace_le_lem_788 (h : WittSubspaceNs1116 F ℓ G y S r) (h0 : S ≠ 0) : IsLogExpAbsExistsPred F ℓ G S y ≤ r := by
  classical
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  obtain ⟨J, t, m, ht, hS, hr⟩ := h
  let e := Fintype.equivFin {j // t j ≠ 0}
  have key {M : Type} [AddCommMonoid M] (f : Fin J → M) :
      ∑ i, f (e.symm i) = ∑ j ∈ univ.filter (fun j => t j ≠ 0), f j :=
    (Fintype.sum_equiv e.symm _ _ fun _ => rfl).trans (sum_subtype _ (by simp) f).symm
  have hpos : 0 < ∑ i, Real.exp ((F.val (core_arithmetic_eq_lem_4396 (t (e.symm i)) y) - m (e.symm i)) / G) := by
    obtain ⟨j, -, hj⟩ := exists_ne_zero_of_sum_ne_zero (hS ▸ h0 : ∑ j, t j ≠ 0)
    exact sum_pos (fun i _ => Real.exp_pos _) ⟨e ⟨j, hj⟩, mem_univ _⟩
  refine csInf_le_of_le ⟨-(padicValRat ℓ (S x) : ℝ), ?_⟩
    ⟨_, fun i => t (e.symm i), fun i => m (e.symm i), fun i => ⟨(e.symm i).2, ht _⟩, hS.trans ?_,
      rfl⟩ ?_
  · rintro _ ⟨J', t', m', ht', rfl, rfl⟩
    exact (log_exp_sum_prop_lem h_ne_zero_hyp_1506 (fun j => (ht' j).2) h0).padic_val_le_lem_4 h_ne_zero_hyp_1506 hx
  · rw [key t, sum_filter_ne_zero]
  · rw [mul_comm G, ← le_div_iff₀ h_ne_zero_hyp_1506, Real.log_le_iff_le_exp hpos,
      key fun j => Real.exp ((F.val (core_arithmetic_eq_lem_4396 (t j) y) - m j) / G)]
    exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      fun _ _ _ => (Real.exp_pos _).le).trans hr

theorem witt_subspace_eq_lem_2368 (h0 : S ≠ 0) (h : IsLogExpAbsExistsPred F ℓ G S y < r) : WittSubspaceNs1116 F ℓ G y S r := by
  obtain ⟨m, hm⟩ := witt_subspace_exists_lem_142 (ℓ := ℓ) S
  obtain ⟨_, ⟨J, t, m', ht, rfl, rfl⟩, ha⟩ := exists_lt_of_csInf_lt
    (by exact ⟨_, 1, fun _ => S, fun _ => m, fun _ => ⟨h0, hm⟩, by simp, rfl⟩) h
  exact (log_exp_sum_prop_lem h_ne_zero_hyp_1506 (fun j => (ht j).2) h0).mono h_ne_zero_hyp_1506 ha.le

end sumDef_256
end PlacedTensorLiouville.LiouvilleMeasureExtraction
