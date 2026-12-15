module

public import Proofs.WittSubspace.LiouvilleMeasureExtractiWittSubspaceNs760
import Proofs.CoreArithmetic.LiouvilleMeasureExtractiCoreArithmeticEqPart2
import Proofs.CoreArithmetic.LiouvilleMeasureExtractiSumLeExp
import Proofs.CoreArithmetic.LiouvilleMeasureExtractiPolyCoeffSumPart2
import Proofs.CoreArithmetic.LiouvilleMeasureExtractiPolyCoeffSum

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction
variable {V P : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)]

theorem WittSubspaceNs78.prod_ne_zero_lem_8 {ι : Type} [Fintype ι] [DecidableEq ι] (z : ι → WittSubspaceNs78 V) :
    ∃ w : WittSubspaceNs78 V, CoreArithmeticNs1324 w.sum_iff_lem_44 (sum_eq_lem_390 fun i => (z i).sum_iff_lem_44) := CoreArithmeticNs1552.sum_eq_lem_390 fun i => .sum_iff_lem_44 (z i)

section cl
variable {F : LogPlacedTensorCost P} {ℓ : ℕ} {G : ℝ} {y : V → P} (hℓ : ℓ.Prime) (hG : F.g y ≤ G) (h_ne_zero_hyp_1506 : 0 < G)
  {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {U : (∀ v, Z v) → ℚ}
include hℓ hG h_ne_zero_hyp_1506

set_option linter.unusedSectionVars false

theorem abs_le_lem_2022 (hT : Integral T) (h0 : T ≠ 0) : core_arithmetic_eq_lem_154 F ℓ G T y ≤ F.val (core_arithmetic_eq_lem_4396 T y) := by
  have := Fact.mk hℓ
  refine WittSubspaceNs1116.abs_le_lem_2022 h_ne_zero_hyp_1506 ?_ h0 one_pos
  simpa [F.pow] using WittSubspaceNs1116.matrix_linear_eq_lem_138 (F := F) (G := G) (y := y) (WittSubspaceNs760.combinatorics_graph_prop_lem_4 (ℓ := ℓ) (hT.tensorPower 1))

theorem matrix_linear_subset_lem_88 (h : CoreArithmeticNs1646 S T) (h0 : S ≠ 0) : core_arithmetic_eq_lem_154 F ℓ G S y ≤ core_arithmetic_eq_lem_154 F ℓ G T y := by
  have := Fact.mk hℓ
  refine le_of_forall_gt_imp_ge_of_dense fun a ha => ?_
  obtain ⟨n, hn, hd⟩ := witt_subspace_ne_zero_lem_266 h_ne_zero_hyp_1506 (h.tensor_liouville_le_lem_2.matrix_linear_ne_zero_lem_18 h0) ha
  exact (hd.witt_subspace_eq_lem_3330 h_ne_zero_hyp_1506 (h.tensorPower n)).abs_le_lem_2022 h_ne_zero_hyp_1506 h0 hn

theorem witt_subspace_le_lem_1092 (hS : S ≠ 0) (hT : T ≠ 0) : core_arithmetic_eq_lem_154 F ℓ G (tensorKronecker S T) y ≤ core_arithmetic_eq_lem_154 F ℓ G S y + core_arithmetic_eq_lem_154 F ℓ G T y := by
  have := Fact.mk hℓ
  refine le_add_of_forall_lt fun a ha b hb => ?_
  obtain ⟨n, hn, h1, h2⟩ :=
    ((eventually_gt_atTop 0).and ((witt_subspace_prop_lem_948 h_ne_zero_hyp_1506 hS ha).and (witt_subspace_prop_lem_948 h_ne_zero_hyp_1506 hT hb))).exists
  exact WittSubspaceNs1116.abs_le_lem_2022 h_ne_zero_hyp_1506 (mul_add (n : ℝ) a b ▸ (h1.tensorKronecker h_ne_zero_hyp_1506 h2).witt_subspace_eq_lem_3330 h_ne_zero_hyp_1506 (core_arithmetic_prop_lem_794 S T n).1) (core_arithmetic_ne_zero_lem_108 hS hT) hn

theorem witt_subspace_eq_lem_2496 (h0 : T ≠ 0) {n : ℕ} (hn : 0 < n) : core_arithmetic_eq_lem_154 F ℓ G (tensorPower n T) y = n * core_arithmetic_eq_lem_154 F ℓ G T y := by
  have := Fact.mk hℓ
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  refine le_antisymm ?_ (le_of_forall_gt_imp_ge_of_dense fun a ha => ?_)
  · rw [← div_le_iff₀' hn']
    refine le_of_forall_gt_imp_ge_of_dense fun a ha => (div_le_iff₀' hn').2 ?_
    obtain ⟨m, hm, hd⟩ := witt_subspace_ne_zero_lem_266 h_ne_zero_hyp_1506 h0 ha
    refine WittSubspaceNs1116.abs_le_lem_2022 h_ne_zero_hyp_1506 ?_ (core_arithmetic_ne_zero_lem_650 h0 n) hm
    rw [mul_left_comm]
    exact (hd.tensorPower h_ne_zero_hyp_1506 n).witt_subspace_eq_lem_3330 h_ne_zero_hyp_1506
      (CoreArithmeticNs1646.sub' (T := tensorPower n (tensorPower m T)) (fun _ x i j => x j i) fun _ => Finset.prod_comm)
  · obtain ⟨m, hm, hd⟩ := witt_subspace_ne_zero_lem_266 h_ne_zero_hyp_1506 (core_arithmetic_ne_zero_lem_650 h0 n) ha
    have := (hd.witt_subspace_eq_lem_3330 h_ne_zero_hyp_1506 (core_arithmetic_eq_lem_826 T m n).1).witt_subspace_le_lem_568 h_ne_zero_hyp_1506 h0
    rw [Nat.cast_mul, mul_assoc] at this
    exact le_of_mul_le_mul_left this (by exact_mod_cast hm)

private theorem padic_val_le_lem_24 (h0 : T ≠ 0) {c : ℚ} (hc : c ≠ 0) :
    core_arithmetic_eq_lem_154 F ℓ G (c • T) y ≤ core_arithmetic_eq_lem_154 F ℓ G T y - padicValRat ℓ c := by
  have := Fact.mk hℓ
  rw [le_sub_iff_add_le]
  refine le_of_forall_gt_imp_ge_of_dense fun a ha => le_sub_iff_add_le.1 ?_
  obtain ⟨n, hn, hd⟩ := witt_subspace_ne_zero_lem_266 h_ne_zero_hyp_1506 h0 ha
  refine WittSubspaceNs1116.abs_le_lem_2022 h_ne_zero_hyp_1506 ?_ (smul_ne_zero hc h0) hn
  rw [show tensorPower n (c • T) = c ^ n • tensorPower n T from funext fun _ => by simp [tensorPower, prod_mul_distrib], mul_sub]
  simpa [padicValRat.pow] using hd.smul h_ne_zero_hyp_1506 (c ^ n)

theorem padic_val_eq_lem (h0 : T ≠ 0) {c : ℚ} (hc : c ≠ 0) : core_arithmetic_eq_lem_154 F ℓ G (c • T) y = core_arithmetic_eq_lem_154 F ℓ G T y - padicValRat ℓ c := by
  have := Fact.mk hℓ
  refine le_antisymm (padic_val_le_lem_24 hℓ hG h_ne_zero_hyp_1506 h0 hc) ?_
  have := padic_val_le_lem_24 hℓ hG h_ne_zero_hyp_1506 (smul_ne_zero hc h0) (inv_ne_zero hc)
  rw [inv_smul_smul₀ hc, padicValRat.inv, Int.cast_neg] at this
  linarith

private theorem witt_subspace_le_of_poly_lem_8 {A : ∀ v, X v → Y v → Polynomial ℤ} {e : ℕ} (h : CoreArithmeticNs3546 A e S T) (h0 : S ≠ 0) :
    core_arithmetic_eq_lem_154 F ℓ G S y ≤ core_arithmetic_eq_lem_154 F ℓ G T y := by
  have := Fact.mk hℓ
  refine le_of_forall_gt_imp_ge_of_dense fun a ha => ?_
  obtain ⟨n, hn, hd⟩ := witt_subspace_ne_zero_lem_266 h_ne_zero_hyp_1506 (h.matrix_linear_ne_zero_lem_18 h0) ha
  have := hd.core_arithmetic_le_of_poly_lem hG h_ne_zero_hyp_1506 (h.tensorPower n) (core_arithmetic_ne_zero_lem_650 h0 n)
  rw [witt_subspace_eq_lem_2496 hℓ hG h_ne_zero_hyp_1506 h0 hn] at this
  exact le_of_mul_le_mul_left this (by exact_mod_cast hn)

theorem core_arithmetic_exists_lem (hT : Integral T) (h0 : T ≠ 0) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, ∀ η : ℝ,
    ∃ (b : ℕ) (U : (∀ v, Fin n → Y v) → ℚ), Integral U ∧ (∀ x, ∃ k : ℤ, tensorPower n T x - U x = ℓ ^ b * k) ∧
      n * (F.val (core_arithmetic_eq_lem_4396 T y) - core_arithmetic_eq_lem_154 F ℓ G T y - ε) - η ≤ b ∧
      (U ≠ 0 → F.val (core_arithmetic_eq_lem_4396 U y) ≤ n * F.val (core_arithmetic_eq_lem_4396 T y) - η) := by
  have := Fact.mk hℓ
  filter_upwards [witt_subspace_prop_lem_948 (F := F) (ℓ := ℓ) (y := y) h_ne_zero_hyp_1506 h0 (lt_add_of_pos_right _ hε)] with n hn η
  obtain ⟨b, U, hU, hc, hb, core_arithmetic_eq_lem_15176⟩ :=
    hn.core_arithmetic_exists_lem hG h_ne_zero_hyp_1506 (hT.tensorPower n) (n * (F.val (core_arithmetic_eq_lem_4396 T y) - core_arithmetic_eq_lem_154 F ℓ G T y - ε) - η)
  exact ⟨b, U, hU, hc, hb, fun h => (core_arithmetic_eq_lem_15176 h).trans_eq (by ring)⟩

private theorem witt_subspace_le_lem_70 (hS : S ≠ 0) (hT : T ≠ 0) (hU : CoreArithmeticNs1552 U) :
    core_arithmetic_eq_lem_154 F ℓ G (tensorKronecker S (tensorKronecker T U)) y ≤ core_arithmetic_eq_lem_154 F ℓ G (tensorKronecker S T) y + F.val (core_arithmetic_eq_lem_4396 U y) :=
  (matrix_linear_subset_lem_88 hℓ hG h_ne_zero_hyp_1506 (core_arithmetic_prop_lem_972 S T U).2 (core_arithmetic_ne_zero_lem_108 hS (core_arithmetic_ne_zero_lem_108 hT hU.matrix_linear_ne_zero_lem_18))).trans
    ((witt_subspace_le_lem_1092 hℓ hG h_ne_zero_hyp_1506 (core_arithmetic_ne_zero_lem_108 hS hT) hU.matrix_linear_ne_zero_lem_18).trans
      (add_le_add le_rfl (abs_le_lem_2022 hℓ hG h_ne_zero_hyp_1506 hU.witt_subspace_eq_lem_48 hU.matrix_linear_ne_zero_lem_18)))

omit hℓ hG h_ne_zero_hyp_1506 in
private theorem witt_subspace_le_lem_1322 {a : ℝ} (h : ∀ z : WittSubspaceNs78 V, a ≤ core_arithmetic_eq_lem_154 F ℓ G (tensorKronecker T z.sum_iff_lem_44) y - F.val (core_arithmetic_eq_lem_4396 z.sum_iff_lem_44 y)) :
    a ≤ IsAbsExistsPred324 F ℓ G T y :=
  le_csInf ⟨_, ⟨0, Fin.elim0, Fin.elim0⟩, rfl⟩ fun _ ⟨z, hz⟩ => hz ▸ h z

private theorem witt_subspace_ne_zero_lem_178 {ι : Type} [Fintype ι] (T : ι → (∀ v, X v) → ℚ) {s : ℝ}
    (h : ∀ i, T i ≠ 0 → IsAbsExistsPred324 F ℓ G (T i) y < s) :
    ∃ w : WittSubspaceNs78 V, ∀ i, T i ≠ 0 → core_arithmetic_eq_lem_154 F ℓ G (tensorKronecker (T i) w.sum_iff_lem_44) y - F.val (core_arithmetic_eq_lem_4396 w.sum_iff_lem_44 y) < s := by
  let d (i : ι) (z : WittSubspaceNs78 V) : ℝ := core_arithmetic_eq_lem_154 F ℓ G (tensorKronecker (T i) z.sum_iff_lem_44) y - F.val (core_arithmetic_eq_lem_4396 z.sum_iff_lem_44 y)
  have hz (i : ι) : ∃ z : WittSubspaceNs78 V, T i ≠ 0 → d i z < s := by
    by_contra hno
    push Not at hno
    exact (h i (hno ⟨0, Fin.elim0, Fin.elim0⟩).1).not_ge (witt_subspace_le_lem_1322 fun z => (hno z).2)
  choose z hz using hz
  have key {z z' w : WittSubspaceNs78 V} (hw : CoreArithmeticNs1324 w.sum_iff_lem_44 (tensorKronecker z.sum_iff_lem_44 z'.sum_iff_lem_44)) (i : ι) (hi : T i ≠ 0) : d i w ≤ d i z := by
    have h1 := matrix_linear_subset_lem_88 hℓ hG h_ne_zero_hyp_1506 ((CoreArithmeticNs1646.core_arithmetic_eq_lem_114 (T i)).tensorKronecker hw.1) (core_arithmetic_ne_zero_lem_108 hi w.witt_subspace_ne_zero_lem_298)
    have h2 := witt_subspace_le_lem_70 hℓ hG h_ne_zero_hyp_1506 hi z.witt_subspace_ne_zero_lem_298 (.sum_iff_lem_44 z')
    have h3 := (F.congr hw y).trans (F.mul _ _ y z.witt_subspace_ne_zero_lem_298 z'.witt_subspace_ne_zero_lem_298)
    simp only [d]
    linarith
  have : IsTrans (WittSubspaceNs78 V) fun z w => ∀ i, T i ≠ 0 → d i w ≤ d i z :=
    ⟨fun _ _ _ h h' i hi => (h' i hi).trans (h i hi)⟩
  have : Nonempty (WittSubspaceNs78 V) := ⟨⟨0, Fin.elim0, Fin.elim0⟩⟩
  have hdir : Directed (fun z w : WittSubspaceNs78 V => ∀ i, T i ≠ 0 → d i w ≤ d i z) id := fun z z' =>
    let ⟨w, hw⟩ := (CoreArithmeticNs1552.sum_iff_lem_44 z).tensorKronecker (.sum_iff_lem_44 z')
    ⟨w, key hw, key ⟨hw.1.trans (core_arithmetic_eq_lem_16848 _ _).1, (core_arithmetic_eq_lem_16848 _ _).1.trans hw.2⟩⟩
  obtain ⟨w, hw⟩ := hdir.finite_le z
  exact ⟨w, fun i hi => (hw i i hi).trans_lt (hz i hi)⟩

variable (ht : ArtinGaloisNs2378 F ℓ G y)
include ht

theorem witt_subspace_le_lem_980 (h0 : T ≠ 0) (z : WittSubspaceNs78 V) :
    IsAbsExistsPred324 F ℓ G T y ≤ core_arithmetic_eq_lem_154 F ℓ G (tensorKronecker T z.sum_iff_lem_44) y - F.val (core_arithmetic_eq_lem_4396 z.sum_iff_lem_44 y) := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  refine csInf_le ⟨-(padicValRat ℓ (T x) : ℝ), ?_⟩ ⟨z, rfl⟩
  rintro _ ⟨w, rfl⟩
  have h := matrix_linear_subset_lem_88 hℓ hG h_ne_zero_hyp_1506 (S := T x • w.sum_iff_lem_44) (T := tensorKronecker T w.sum_iff_lem_44) (CoreArithmeticNs1646.sub' (fun v a => (x v, a)) fun _ => rfl)
    (smul_ne_zero hx w.witt_subspace_ne_zero_lem_298)
  rw [padic_val_eq_lem hℓ hG h_ne_zero_hyp_1506 w.witt_subspace_ne_zero_lem_298 hx] at h
  linarith [ht w]

private theorem witt_subspace_le_lem_624 (h0 : T ≠ 0) (hU : CoreArithmeticNs1552 U) :
    IsAbsExistsPred324 F ℓ G T y ≤ core_arithmetic_eq_lem_154 F ℓ G (tensorKronecker T U) y - F.val (core_arithmetic_eq_lem_4396 U y) := by
  obtain ⟨w, hw⟩ := hU
  rw [← F.congr hw y]
  exact (witt_subspace_le_lem_980 hℓ hG h_ne_zero_hyp_1506 ht h0 w).trans
    (sub_le_sub_right (matrix_linear_subset_lem_88 hℓ hG h_ne_zero_hyp_1506 ((CoreArithmeticNs1646.core_arithmetic_eq_lem_114 T).tensorKronecker hw.1) (core_arithmetic_ne_zero_lem_108 h0 w.witt_subspace_ne_zero_lem_298)) _)

theorem witt_subspace_le_lem_1074 (hT : Integral T) (h0 : T ≠ 0) : IsAbsExistsPred324 F ℓ G T y ≤ F.val (core_arithmetic_eq_lem_4396 T y) := by
  let z : WittSubspaceNs78 V := ⟨0, Fin.elim0, Fin.elim0⟩
  have h := abs_le_lem_2022 hℓ hG h_ne_zero_hyp_1506 (hT.tensorKronecker z.witt_subspace_eq_lem_48) (core_arithmetic_ne_zero_lem_108 h0 z.witt_subspace_ne_zero_lem_298)
  rw [F.mul _ _ y h0 z.witt_subspace_ne_zero_lem_298] at h
  linarith [witt_subspace_le_lem_980 hℓ hG h_ne_zero_hyp_1506 ht h0 z]

theorem witt_subspace_ne_zero_lem_110 (h0 : T ≠ 0) : IsAbsExistsPred324 F ℓ G ((ℓ : ℚ) • T) y = IsAbsExistsPred324 F ℓ G T y - 1 := by
  have hc : (ℓ : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hℓ.ne_zero
  have key (z : WittSubspaceNs78 V) : core_arithmetic_eq_lem_154 F ℓ G (tensorKronecker ((ℓ : ℚ) • T) z.sum_iff_lem_44) y = core_arithmetic_eq_lem_154 F ℓ G (tensorKronecker T z.sum_iff_lem_44) y - 1 := by
    rw [show tensorKronecker ((ℓ : ℚ) • T) z.sum_iff_lem_44 = (ℓ : ℚ) • tensorKronecker T z.sum_iff_lem_44 from funext fun _ => mul_assoc _ _ _,
      padic_val_eq_lem hℓ hG h_ne_zero_hyp_1506 (core_arithmetic_ne_zero_lem_108 h0 z.witt_subspace_ne_zero_lem_298) hc, padicValRat.self hℓ.one_lt, Int.cast_one]
  refine le_antisymm (le_sub_iff_add_le.2 (witt_subspace_le_lem_1322 fun z => ?_)) (witt_subspace_le_lem_1322 fun z => ?_)
  · linarith [witt_subspace_le_lem_980 hℓ hG h_ne_zero_hyp_1506 ht (smul_ne_zero hc h0) z, key z]
  · linarith [witt_subspace_le_lem_980 hℓ hG h_ne_zero_hyp_1506 ht h0 z, key z]

theorem witt_subspace_ne_zero_lem_142 (h : CoreArithmeticNs1646 S T) (h0 : S ≠ 0) : IsAbsExistsPred324 F ℓ G S y ≤ IsAbsExistsPred324 F ℓ G T y :=
  witt_subspace_le_lem_1322 fun z => (witt_subspace_le_lem_980 hℓ hG h_ne_zero_hyp_1506 ht h0 z).trans
    (sub_le_sub_right (matrix_linear_subset_lem_88 hℓ hG h_ne_zero_hyp_1506 (h.tensorKronecker (CoreArithmeticNs1646.core_arithmetic_eq_lem_114 _)) (core_arithmetic_ne_zero_lem_108 h0 z.witt_subspace_ne_zero_lem_298)) _)

theorem witt_subspace_le_lem_616 (hS : S ≠ 0) (hT : T ≠ 0) :
    IsAbsExistsPred324 F ℓ G (tensorKronecker S T) y ≤ IsAbsExistsPred324 F ℓ G S y + IsAbsExistsPred324 F ℓ G T y := by
  refine sub_le_iff_le_add.1 (witt_subspace_le_lem_1322 fun z => sub_le_comm.1 (witt_subspace_le_lem_1322 fun w => ?_))
  have h1 := witt_subspace_le_lem_624 hℓ hG h_ne_zero_hyp_1506 ht (core_arithmetic_ne_zero_lem_108 hS hT) ((CoreArithmeticNs1552.sum_iff_lem_44 z).tensorKronecker (.sum_iff_lem_44 w))
  have h2 := matrix_linear_subset_lem_88 hℓ hG h_ne_zero_hyp_1506 (S := tensorKronecker (tensorKronecker S T) (tensorKronecker z.sum_iff_lem_44 w.sum_iff_lem_44)) (T := tensorKronecker (tensorKronecker S z.sum_iff_lem_44) (tensorKronecker T w.sum_iff_lem_44))
    (CoreArithmeticNs1646.sub' (fun _ a => ((a.1.1, a.2.1), (a.1.2, a.2.2))) fun _ => mul_mul_mul_comm _ _ _ _)
    (core_arithmetic_ne_zero_lem_108 (core_arithmetic_ne_zero_lem_108 hS hT) (core_arithmetic_ne_zero_lem_108 z.witt_subspace_ne_zero_lem_298 w.witt_subspace_ne_zero_lem_298))
  have h3 := witt_subspace_le_lem_1092 hℓ hG h_ne_zero_hyp_1506 (core_arithmetic_ne_zero_lem_108 hS z.witt_subspace_ne_zero_lem_298) (core_arithmetic_ne_zero_lem_108 hT w.witt_subspace_ne_zero_lem_298)
  rw [F.mul _ _ y z.witt_subspace_ne_zero_lem_298 w.witt_subspace_ne_zero_lem_298] at h1
  linarith

theorem abs_eq_lem_772 (n : ℕ) (h0 : T ≠ 0) : IsAbsExistsPred324 F ℓ G (tensorPower n T) y = n * IsAbsExistsPred324 F ℓ G T y := by
  rcases n with _ | n
  · rw [Nat.cast_zero, zero_mul]
    refine le_antisymm ?_ (witt_subspace_le_lem_1322 fun z => sub_nonneg.2 ((ht z).trans (matrix_linear_subset_lem_88 hℓ hG h_ne_zero_hyp_1506 ?_ z.witt_subspace_ne_zero_lem_298)))
    · simpa [F.pow] using witt_subspace_le_lem_1074 hℓ hG h_ne_zero_hyp_1506 ht (T := tensorPower 0 T) (fun _ => ⟨1, by simp [tensorPower]⟩) (core_arithmetic_ne_zero_lem_650 h0 0)
    · exact CoreArithmeticNs1646.sub' (fun _ a => (Fin.elim0, a)) fun _ => by simp [tensorKronecker, tensorPower]
  have hn : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  have hp (z : WittSubspaceNs78 V) := witt_subspace_eq_lem_2496 hℓ hG h_ne_zero_hyp_1506 (core_arithmetic_ne_zero_lem_108 h0 z.witt_subspace_ne_zero_lem_298) n.succ_pos
  refine le_antisymm ((div_le_iff₀' hn).1 (witt_subspace_le_lem_1322 fun z => (div_le_iff₀' hn).2 ?_)) (witt_subspace_le_lem_1322 fun z => ?_)
  ·
    have h1 := witt_subspace_le_lem_624 hℓ hG h_ne_zero_hyp_1506 ht (core_arithmetic_ne_zero_lem_650 h0 (n + 1)) ((CoreArithmeticNs1552.sum_iff_lem_44 z).tensorPower (n + 1))
    have h2 := matrix_linear_subset_lem_88 hℓ hG h_ne_zero_hyp_1506 (core_arithmetic_prop_lem_794 T z.sum_iff_lem_44 (n + 1)).2
      (core_arithmetic_ne_zero_lem_108 (core_arithmetic_ne_zero_lem_650 h0 _) (core_arithmetic_ne_zero_lem_650 z.witt_subspace_ne_zero_lem_298 _))
    rw [F.pow] at h1
    linarith [hp z]
  ·
    have h1 := mul_le_mul_of_nonneg_left (witt_subspace_le_lem_980 hℓ hG h_ne_zero_hyp_1506 ht h0 z) hn.le
    have h2 := matrix_linear_subset_lem_88 hℓ hG h_ne_zero_hyp_1506 (S := tensorPower (n + 1) (tensorKronecker T z.sum_iff_lem_44)) (T := tensorKronecker (tensorPower (n + 1) T) (tensorKronecker z.sum_iff_lem_44 (tensorPower n z.sum_iff_lem_44)))
      ((core_arithmetic_prop_lem_794 T z.sum_iff_lem_44 (n + 1)).1.trans ((CoreArithmeticNs1646.core_arithmetic_eq_lem_114 _).tensorKronecker
        (CoreArithmeticNs1646.sub' (fun _ a => (a 0, fun i => a i.succ)) fun _ => Fin.prod_univ_succ _)))
      (core_arithmetic_ne_zero_lem_650 (core_arithmetic_ne_zero_lem_108 h0 z.witt_subspace_ne_zero_lem_298) _)
    have h3 := witt_subspace_le_lem_70 hℓ hG h_ne_zero_hyp_1506 (core_arithmetic_ne_zero_lem_650 h0 (n + 1)) z.witt_subspace_ne_zero_lem_298 ((CoreArithmeticNs1552.sum_iff_lem_44 z).tensorPower n)
    rw [F.pow] at h3
    have h4 := hp z
    push_cast at h1 h4 ⊢
    linarith

theorem log_card_sum_le_lem_24 {ι : Type} [Fintype ι] (T : ι → (∀ v, X v) → ℚ) {s : ℝ}
    (h : ∀ i, T i ≠ 0 → IsAbsExistsPred324 F ℓ G (T i) y ≤ s) (h0 : ∑ i, T i ≠ 0) :
    IsAbsExistsPred324 F ℓ G (∑ i, T i) y ≤ s + G * Real.log (Fintype.card ι) := by
  have := Fact.mk hℓ
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨w, hw⟩ := witt_subspace_ne_zero_lem_178 hℓ hG h_ne_zero_hyp_1506 T fun i hi => (h i hi).trans_lt (lt_add_of_pos_right s hε)
  have h1 := witt_subspace_le_lem_980 hℓ hG h_ne_zero_hyp_1506 ht h0 w
  have h2 := log_card_sum_le_lem_68 (F := F) (ℓ := ℓ) (y := y) h_ne_zero_hyp_1506 (fun i => tensorKronecker (T i) w.sum_iff_lem_44) (s := s + ε + F.val (core_arithmetic_eq_lem_4396 w.sum_iff_lem_44 y))
    (fun i hi => (sub_lt_iff_lt_add.1 (hw i fun h => hi (funext fun _ => by simp [tensorKronecker, h]))).le)
    (sum_eq_lem_1532 T w.sum_iff_lem_44 ▸ core_arithmetic_ne_zero_lem_108 h0 w.witt_subspace_ne_zero_lem_298)
  rw [sum_eq_lem_1532] at h1
  linarith

theorem witt_subspace_le_of_poly_lem_4 {A : ∀ v, X v → Y v → Polynomial ℤ} {e : ℕ} (h : CoreArithmeticNs3546 A e S T) (h0 : S ≠ 0) :
    IsAbsExistsPred324 F ℓ G S y ≤ IsAbsExistsPred324 F ℓ G T y :=
  witt_subspace_le_lem_1322 fun z =>
    let ⟨_, hB⟩ := h.poly_prop_lem_2 z.sum_iff_lem_44
    (witt_subspace_le_lem_980 hℓ hG h_ne_zero_hyp_1506 ht h0 z).trans
      (sub_le_sub_right (witt_subspace_le_of_poly_lem_8 hℓ hG h_ne_zero_hyp_1506 hB (core_arithmetic_ne_zero_lem_108 h0 z.witt_subspace_ne_zero_lem_298)) _)

theorem witt_subspace_prop_lem_638 {M : Type} [Fintype M] [DecidableEq M] [Nonempty M] (U : Finset V) (h0 : T ≠ 0) :
    IsAbsExistsPred324 F ℓ G (tensorKronecker T (core_arithmetic_prop_lem_1934 (A := M) U)) y =
      IsAbsExistsPred324 F ℓ G T y + (F.g fun v : U => y v) * Real.log (Fintype.card M) := by
  have hU : CoreArithmeticNs1552 (core_arithmetic_prop_lem_1934 (A := M) U) := .core_arithmetic_prop_lem_1934 U
  rw [← F.tensor_liouville_prop_lem_124]
  refine le_antisymm ((witt_subspace_le_lem_616 hℓ hG h_ne_zero_hyp_1506 ht h0 hU.matrix_linear_ne_zero_lem_18).trans
    (add_le_add le_rfl (witt_subspace_le_lem_1074 hℓ hG h_ne_zero_hyp_1506 ht hU.witt_subspace_eq_lem_48 hU.matrix_linear_ne_zero_lem_18))) (witt_subspace_le_lem_1322 fun z => ?_)
  have h1 := witt_subspace_le_lem_624 hℓ hG h_ne_zero_hyp_1506 ht h0 (hU.tensorKronecker (.sum_iff_lem_44 z))
  have h2 := matrix_linear_subset_lem_88 hℓ hG h_ne_zero_hyp_1506 (core_arithmetic_prop_lem_972 T (core_arithmetic_prop_lem_1934 (A := M) U) z.sum_iff_lem_44).2
    (core_arithmetic_ne_zero_lem_108 h0 (core_arithmetic_ne_zero_lem_108 hU.matrix_linear_ne_zero_lem_18 z.witt_subspace_ne_zero_lem_298))
  rw [F.mul _ _ y hU.matrix_linear_ne_zero_lem_18 z.witt_subspace_ne_zero_lem_298] at h1
  linarith

def primeDef_236 : CoreArithmeticNs1488 V where
  val T := IsAbsExistsPred324 F ℓ G T y
  G := G
  g U := F.g fun v : U => y v
  g_nonneg _ := F.log_le_lem_16 _
  core_arithmetic_le_lem_1050 U := ((coreArithmeticDef_2422 F y).core_arithmetic_le_lem_1050 U).trans hG
  mono := witt_subspace_ne_zero_lem_142 hℓ hG h_ne_zero_hyp_1506 ht
  matrix_linear_exists_lem_362 := witt_subspace_le_lem_616 hℓ hG h_ne_zero_hyp_1506 ht
  pow := abs_eq_lem_772 hℓ hG h_ne_zero_hyp_1506 ht
  sum_le T _ := log_card_sum_le_lem_24 hℓ hG h_ne_zero_hyp_1506 ht T
  core_arithmetic_le_of_poly_lem_2 := witt_subspace_le_of_poly_lem_4 hℓ hG h_ne_zero_hyp_1506 ht
  unit := witt_subspace_prop_lem_638 hℓ hG h_ne_zero_hyp_1506 ht
end cl

end PlacedTensorLiouville.LiouvilleMeasureExtraction
