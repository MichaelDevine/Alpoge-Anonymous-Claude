module

public import Proofs.WittSubspace.LiouvilleMeasureExtractiWittSubspaceNs760Part2
import Proofs.CoreArithmetic.LiouvilleMeasureExtractiCoreArithmeticNs1552
import Proofs.CoreArithmetic.LiouvilleMeasureExtractiSumLeExpPart2
import Proofs.CoreArithmetic.LiouvilleMeasureExtractiPolyCoeffSumPart4
import Proofs.CoreArithmetic.LiouvilleMeasureExtractiPolyCoeffSumPart3

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction
variable {V P : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] [∀ v, Fintype (Z v)]

theorem WittSubspaceNs78.prod_ne_zero_lem_8 {ι : Type} [Fintype ι] [DecidableEq ι] (z : ι → WittSubspaceNs78 V) :
    ∃ w : WittSubspaceNs78 V, CoreArithmeticNs1324 w.sum_iff_lem_44 (sum_eq_lem_390 fun i => (z i).sum_iff_lem_44) :=
  CoreArithmeticNs1552.sum_eq_lem_390 fun i => CoreArithmeticNs1552.sum_iff_lem_44 (z i)

section cl
variable {F : LogPlacedTensorCost P} {ℓ : ℕ} {G : ℝ} {y : V → P} (hℓ : ℓ.Prime) (hG : F.g y ≤ G)
  (h_ne_zero_hyp_1506 : 0 < G)
  {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {U : (∀ v, Z v) → ℚ}
include hℓ hG h_ne_zero_hyp_1506

set_option linter.unusedSectionVars false

theorem abs_le_lem_2022 (hT : Integral T) (h0 : T ≠ 0) : core_arithmetic_eq_lem_154 F ℓ G T y ≤ F.val (core_arithmetic_eq_lem_4396 T y) := by
  haveI := Fact.mk hℓ
  exact WittSubspaceNs1116.abs_le_lem_2022 h_ne_zero_hyp_1506 (n := 1) (WittSubspaceNs1116.mono h_ne_zero_hyp_1506 (WittSubspaceNs1116.witt_subspace_eq_lem_3330 h_ne_zero_hyp_1506 (core_arithmetic_eq_lem_22838 T).1
    (WittSubspaceNs1116.matrix_linear_eq_lem_138 (WittSubspaceNs760.combinatorics_graph_prop_lem_4 hT))) (by simp)) h0 one_pos

theorem matrix_linear_subset_lem_88 (h : CoreArithmeticNs1646 S T) (h0 : S ≠ 0) : core_arithmetic_eq_lem_154 F ℓ G S y ≤ core_arithmetic_eq_lem_154 F ℓ G T y := by
  haveI := Fact.mk hℓ
  refine le_of_forall_gt_imp_ge_of_dense fun a ha => ?_
  obtain ⟨n, hn, hd⟩ := witt_subspace_ne_zero_lem_266 h_ne_zero_hyp_1506 (h.tensor_liouville_le_lem_2.matrix_linear_ne_zero_lem_18 h0) ha
  exact (hd.witt_subspace_eq_lem_3330 h_ne_zero_hyp_1506 (h.tensorPower n)).abs_le_lem_2022 h_ne_zero_hyp_1506 h0 hn

theorem witt_subspace_le_lem_1092 (hS : S ≠ 0) (hT : T ≠ 0) :
    core_arithmetic_eq_lem_154 F ℓ G (tensorKronecker S T) y ≤ core_arithmetic_eq_lem_154 F ℓ G S y + core_arithmetic_eq_lem_154 F ℓ G T y := by
  haveI := Fact.mk hℓ
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have h2 := half_pos hε
  obtain ⟨n, hn, hS', hT'⟩ := ((eventually_gt_atTop 0).and
    ((witt_subspace_prop_lem_948 h_ne_zero_hyp_1506 hS (lt_add_of_pos_right (core_arithmetic_eq_lem_154 F ℓ G S y) h2)).and
    (witt_subspace_prop_lem_948 h_ne_zero_hyp_1506 hT (lt_add_of_pos_right (core_arithmetic_eq_lem_154 F ℓ G T y) h2)))).exists
  have := (WittSubspaceNs1116.witt_subspace_eq_lem_3330 h_ne_zero_hyp_1506 (core_arithmetic_prop_lem_794 S T n).1 (hS'.tensorKronecker h_ne_zero_hyp_1506 hT')).mono h_ne_zero_hyp_1506 (mul_add _ _ _).symm.le
  linarith [this.abs_le_lem_2022 h_ne_zero_hyp_1506 (core_arithmetic_ne_zero_lem_108 hS hT) hn]

theorem witt_subspace_eq_lem_2496 (h0 : T ≠ 0) {n : ℕ} (hn : 0 < n) :
    core_arithmetic_eq_lem_154 F ℓ G (tensorPower n T) y = n * core_arithmetic_eq_lem_154 F ℓ G T y := by
  haveI := Fact.mk hℓ
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_)
    (le_of_forall_gt_imp_ge_of_dense fun a ha => ?_)
  · obtain ⟨m, hm, hd⟩ :=
      witt_subspace_ne_zero_lem_266 h_ne_zero_hyp_1506 h0 (lt_add_of_pos_right (core_arithmetic_eq_lem_154 F ℓ G T y) (div_pos hε hn'))
    have := WittSubspaceNs1116.witt_subspace_eq_lem_3330 h_ne_zero_hyp_1506 (S := tensorPower m (tensorPower n T)) (T := tensorPower n (tensorPower m T))
      (CoreArithmeticNs1646.sub' (fun _ x i j => x j i) fun _ => Finset.prod_comm) (hd.tensorPower h_ne_zero_hyp_1506 n)
    have := (this.mono h_ne_zero_hyp_1506 (mul_left_comm _ _ _).le).abs_le_lem_2022 h_ne_zero_hyp_1506 (core_arithmetic_ne_zero_lem_650 h0 n) hm
    rwa [mul_add, mul_div_cancel₀ _ hn'.ne'] at this
  · obtain ⟨m, hm, hd⟩ := witt_subspace_ne_zero_lem_266 h_ne_zero_hyp_1506 (core_arithmetic_ne_zero_lem_650 h0 n) ha
    have := (WittSubspaceNs1116.witt_subspace_eq_lem_3330 h_ne_zero_hyp_1506 (core_arithmetic_eq_lem_826 T m n).1 hd).witt_subspace_le_lem_568 h_ne_zero_hyp_1506 h0
    exact le_of_mul_le_mul_left (by rw [← mul_assoc]; exact_mod_cast this) (Nat.cast_pos.2 hm)

private theorem padic_val_le_lem_24 (h0 : T ≠ 0) {c : ℚ} (hc : c ≠ 0) :
    core_arithmetic_eq_lem_154 F ℓ G (c • T) y ≤ core_arithmetic_eq_lem_154 F ℓ G T y - padicValRat ℓ c := by
  haveI := Fact.mk hℓ
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨n, hn, hd⟩ := witt_subspace_ne_zero_lem_266 h_ne_zero_hyp_1506 h0 (lt_add_of_pos_right (core_arithmetic_eq_lem_154 F ℓ G T y) hε)
  have := (hd.smul h_ne_zero_hyp_1506 (c ^ n)).mono h_ne_zero_hyp_1506
    (s := n * (core_arithmetic_eq_lem_154 F ℓ G T y + ε - padicValRat ℓ c))
    (le_of_eq (by rw [padicValRat.pow]; push_cast; ring))
  rw [show c ^ n • tensorPower n T = tensorPower n (c • T) from funext fun _ => by
    simp [tensorPower, Finset.prod_mul_distrib]] at this
  linarith [this.abs_le_lem_2022 h_ne_zero_hyp_1506 (smul_ne_zero hc h0) hn]

theorem padic_val_eq_lem (h0 : T ≠ 0) {c : ℚ} (hc : c ≠ 0) :
    core_arithmetic_eq_lem_154 F ℓ G (c • T) y = core_arithmetic_eq_lem_154 F ℓ G T y - padicValRat ℓ c := by
  haveI := Fact.mk hℓ
  refine le_antisymm (padic_val_le_lem_24 hℓ hG h_ne_zero_hyp_1506 h0 hc) ?_
  have := padic_val_le_lem_24 hℓ hG h_ne_zero_hyp_1506 (smul_ne_zero hc h0) (inv_ne_zero hc)
  rw [inv_smul_smul₀ hc, padicValRat.inv] at this
  push_cast at this
  linarith

private theorem witt_subspace_le_of_poly_lem_8 {A : ∀ v, X v → Y v → Polynomial ℤ} {e : ℕ} (h : CoreArithmeticNs3546 A e S T)
    (h0 : S ≠ 0) :
    core_arithmetic_eq_lem_154 F ℓ G S y ≤ core_arithmetic_eq_lem_154 F ℓ G T y := by
  haveI := Fact.mk hℓ
  refine le_of_forall_gt_imp_ge_of_dense fun a ha => ?_
  obtain ⟨n, hn, hd⟩ := witt_subspace_ne_zero_lem_266 h_ne_zero_hyp_1506 (h.matrix_linear_ne_zero_lem_18 h0) ha
  have := WittSubspaceNs1116.core_arithmetic_le_of_poly_lem hG h_ne_zero_hyp_1506 (h.tensorPower n) (core_arithmetic_ne_zero_lem_650 h0 n) hd
  rw [witt_subspace_eq_lem_2496 hℓ hG h_ne_zero_hyp_1506 h0 hn] at this
  exact le_of_mul_le_mul_left this (Nat.cast_pos.2 hn)

theorem core_arithmetic_exists_lem (hT : Integral T) (h0 : T ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ η : ℝ,
    ∃ (b : ℕ) (U : (∀ v, Fin n → Y v) → ℚ), Integral U ∧
      (∀ x, ∃ k : ℤ, tensorPower n T x - U x = ℓ ^ b * k) ∧
      n * (F.val (core_arithmetic_eq_lem_4396 T y) - core_arithmetic_eq_lem_154 F ℓ G T y - ε) - η ≤ b ∧
      (U ≠ 0 → F.val (core_arithmetic_eq_lem_4396 U y) ≤ n * F.val (core_arithmetic_eq_lem_4396 T y) - η) := by
  haveI := Fact.mk hℓ
  filter_upwards [witt_subspace_prop_lem_948 h_ne_zero_hyp_1506 h0 (lt_add_of_pos_right (core_arithmetic_eq_lem_154 F ℓ G T y) hε)] with n hd η
  exact (hd.core_arithmetic_exists_lem hG h_ne_zero_hyp_1506 (hT.tensorPower n) _).imp fun b ⟨U, hU, hc, hb, core_arithmetic_eq_lem_15176⟩ =>
    ⟨U, hU, hc, hb, fun h => (core_arithmetic_eq_lem_15176 h).trans_eq (by ring)⟩

private theorem witt_subspace_le_lem_70 (hS : S ≠ 0) (hT : T ≠ 0) (hU : CoreArithmeticNs1552 U) :
    core_arithmetic_eq_lem_154 F ℓ G (tensorKronecker S (tensorKronecker T U)) y ≤ core_arithmetic_eq_lem_154 F ℓ G (tensorKronecker S T) y + F.val (core_arithmetic_eq_lem_4396 U y) := by
  linarith [matrix_linear_subset_lem_88 hℓ hG h_ne_zero_hyp_1506 (core_arithmetic_prop_lem_972 S T U).2 (core_arithmetic_ne_zero_lem_108 hS (core_arithmetic_ne_zero_lem_108 hT hU.matrix_linear_ne_zero_lem_18)),
    witt_subspace_le_lem_1092 hℓ hG h_ne_zero_hyp_1506 (core_arithmetic_ne_zero_lem_108 hS hT) hU.matrix_linear_ne_zero_lem_18, abs_le_lem_2022 hℓ hG h_ne_zero_hyp_1506 hU.witt_subspace_eq_lem_48 hU.matrix_linear_ne_zero_lem_18]

omit hℓ hG h_ne_zero_hyp_1506 in
private theorem witt_subspace_le_lem_1322 {a : ℝ}
    (h : ∀ z : WittSubspaceNs78 V, a ≤ core_arithmetic_eq_lem_154 F ℓ G (tensorKronecker T z.sum_iff_lem_44) y - F.val (core_arithmetic_eq_lem_4396 z.sum_iff_lem_44 y)) :
    a ≤ IsAbsExistsPred324 F ℓ G T y :=
  le_csInf ⟨_, ⟨0, Fin.elim0, Fin.elim0⟩, rfl⟩ (by rintro _ ⟨z, rfl⟩; exact h z)

private theorem witt_subspace_ne_zero_lem_178 {ι : Type} [Fintype ι] (T : ι → (∀ v, X v) → ℚ) {s : ℝ}
    (h : ∀ i, T i ≠ 0 → IsAbsExistsPred324 F ℓ G (T i) y < s) :
    ∃ w : WittSubspaceNs78 V, ∀ i, T i ≠ 0 →
      core_arithmetic_eq_lem_154 F ℓ G (tensorKronecker (T i) w.sum_iff_lem_44) y - F.val (core_arithmetic_eq_lem_4396 w.sum_iff_lem_44 y) < s := by
  let d : ι → WittSubspaceNs78 V → ℝ := fun i z => core_arithmetic_eq_lem_154 F ℓ G (tensorKronecker (T i) z.sum_iff_lem_44) y - F.val (core_arithmetic_eq_lem_4396 z.sum_iff_lem_44 y)
  have hz : ∀ i, ∃ z : WittSubspaceNs78 V, T i ≠ 0 → d i z < s := fun i => by
    by_contra! hc
    exact (h i (hc ⟨0, Fin.elim0, Fin.elim0⟩).1).not_ge (witt_subspace_le_lem_1322 fun z => (hc z).2)
  choose z hz using hz
  have key : ∀ i, T i ≠ 0 → ∀ a b w : WittSubspaceNs78 V, CoreArithmeticNs1324 w.sum_iff_lem_44 (tensorKronecker a.sum_iff_lem_44 b.sum_iff_lem_44) → d i w ≤ d i a :=
      fun i hi a b w e => by
    simp only [d]
    linarith [matrix_linear_subset_lem_88 hℓ hG h_ne_zero_hyp_1506 (CoreArithmeticNs1646.tensorKronecker (CoreArithmeticNs1646.core_arithmetic_eq_lem_114 (T i)) e.1) (core_arithmetic_ne_zero_lem_108 hi w.witt_subspace_ne_zero_lem_298),
      witt_subspace_le_lem_70 hℓ hG h_ne_zero_hyp_1506 hi a.witt_subspace_ne_zero_lem_298 (CoreArithmeticNs1552.sum_iff_lem_44 b), F.tensor_liouville_le_lem_2 e.2.tensor_liouville_le_lem_2 y,
      F.mul _ _ y a.witt_subspace_ne_zero_lem_298 b.witt_subspace_ne_zero_lem_298]
  let r : WittSubspaceNs78 V → WittSubspaceNs78 V → Prop := fun a b => ∀ i, T i ≠ 0 → d i b ≤ d i a
  haveI : IsTrans (WittSubspaceNs78 V) r := ⟨fun a b c h1 h2 i hi => (h2 i hi).trans (h1 i hi)⟩
  haveI : Nonempty (WittSubspaceNs78 V) := ⟨⟨0, Fin.elim0, Fin.elim0⟩⟩
  have hdir : Directed r id := fun a b => by
    obtain ⟨w, e⟩ := CoreArithmeticNs1552.tensorKronecker (CoreArithmeticNs1552.sum_iff_lem_44 a) (CoreArithmeticNs1552.sum_iff_lem_44 b)
    exact ⟨w, (key · · a b w e),
      (key · · b a w ⟨e.1.trans (core_arithmetic_eq_lem_16848 _ _).1, (core_arithmetic_eq_lem_16848 _ _).1.trans e.2⟩)⟩
  obtain ⟨w, hw⟩ := hdir.finite_le z
  exact ⟨w, fun i hi => (hw i i hi).trans_lt (hz i hi)⟩

variable (ht : ArtinGaloisNs2378 F ℓ G y)
include ht

theorem witt_subspace_le_lem_980 (h0 : T ≠ 0) (z : WittSubspaceNs78 V) :
    IsAbsExistsPred324 F ℓ G T y ≤ core_arithmetic_eq_lem_154 F ℓ G (tensorKronecker T z.sum_iff_lem_44) y - F.val (core_arithmetic_eq_lem_4396 z.sum_iff_lem_44 y) := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  refine csInf_le ⟨-(padicValRat ℓ (T x) : ℝ), ?_⟩ ⟨z, rfl⟩
  rintro _ ⟨w, rfl⟩
  have := matrix_linear_subset_lem_88 hℓ hG h_ne_zero_hyp_1506 (S := T x • w.sum_iff_lem_44) (T := tensorKronecker T w.sum_iff_lem_44)
    (CoreArithmeticNs1646.sub' (fun v a => (x v, a)) fun _ => by simp [tensorKronecker])
    (smul_ne_zero hx w.witt_subspace_ne_zero_lem_298)
  rw [padic_val_eq_lem hℓ hG h_ne_zero_hyp_1506 w.witt_subspace_ne_zero_lem_298 hx] at this
  linarith [ht w]

private theorem witt_subspace_le_lem_624 (h0 : T ≠ 0) (hU : CoreArithmeticNs1552 U) :
    IsAbsExistsPred324 F ℓ G T y ≤ core_arithmetic_eq_lem_154 F ℓ G (tensorKronecker T U) y - F.val (core_arithmetic_eq_lem_4396 U y) := by
  obtain ⟨w, e⟩ := hU
  linarith [matrix_linear_subset_lem_88 hℓ hG h_ne_zero_hyp_1506 (CoreArithmeticNs1646.tensorKronecker (CoreArithmeticNs1646.core_arithmetic_eq_lem_114 T) e.1) (core_arithmetic_ne_zero_lem_108 h0 w.witt_subspace_ne_zero_lem_298),
    witt_subspace_le_lem_980 hℓ hG h_ne_zero_hyp_1506 ht h0 w, F.congr e y]

theorem witt_subspace_le_lem_1074 (hT : Integral T) (h0 : T ≠ 0) : IsAbsExistsPred324 F ℓ G T y ≤ F.val (core_arithmetic_eq_lem_4396 T y) := by
  let z : WittSubspaceNs78 V := ⟨0, Fin.elim0, Fin.elim0⟩
  linarith [witt_subspace_le_lem_980 hℓ hG h_ne_zero_hyp_1506 ht h0 z, F.mul T z.sum_iff_lem_44 y h0 z.witt_subspace_ne_zero_lem_298,
    abs_le_lem_2022 hℓ hG h_ne_zero_hyp_1506 (hT.tensorKronecker z.witt_subspace_eq_lem_48) (core_arithmetic_ne_zero_lem_108 h0 z.witt_subspace_ne_zero_lem_298)]

theorem witt_subspace_ne_zero_lem_110 (h0 : T ≠ 0) : IsAbsExistsPred324 F ℓ G ((ℓ : ℚ) • T) y = IsAbsExistsPred324 F ℓ G T y - 1 := by
  have h_step_hyp_7750 : (ℓ : ℚ) ≠ 0 := by exact_mod_cast hℓ.ne_zero
  have hk (z : WittSubspaceNs78 V) :
      core_arithmetic_eq_lem_154 F ℓ G (tensorKronecker ((ℓ : ℚ) • T) z.sum_iff_lem_44) y = core_arithmetic_eq_lem_154 F ℓ G (tensorKronecker T z.sum_iff_lem_44) y - 1 := by
    rw [show tensorKronecker ((ℓ : ℚ) • T) z.sum_iff_lem_44 = (ℓ : ℚ) • tensorKronecker T z.sum_iff_lem_44 from
        funext fun _ => by simp [tensorKronecker, mul_assoc],
      padic_val_eq_lem hℓ hG h_ne_zero_hyp_1506 (core_arithmetic_ne_zero_lem_108 h0 z.witt_subspace_ne_zero_lem_298) h_step_hyp_7750, padicValRat.self hℓ.one_lt]
    simp
  refine le_antisymm (le_sub_iff_add_le.2 (witt_subspace_le_lem_1322 fun z => ?_)) (witt_subspace_le_lem_1322 fun z => ?_) <;>
    linarith [hk z, witt_subspace_le_lem_980 hℓ hG h_ne_zero_hyp_1506 ht (smul_ne_zero h_step_hyp_7750 h0) z, witt_subspace_le_lem_980 hℓ hG h_ne_zero_hyp_1506 ht h0 z]

theorem witt_subspace_ne_zero_lem_142 (h : CoreArithmeticNs1646 S T) (h0 : S ≠ 0) : IsAbsExistsPred324 F ℓ G S y ≤ IsAbsExistsPred324 F ℓ G T y :=
  witt_subspace_le_lem_1322 fun z => by
    linarith [witt_subspace_le_lem_980 hℓ hG h_ne_zero_hyp_1506 ht h0 z,
      matrix_linear_subset_lem_88 hℓ hG h_ne_zero_hyp_1506 (CoreArithmeticNs1646.tensorKronecker h (CoreArithmeticNs1646.core_arithmetic_eq_lem_114 z.sum_iff_lem_44)) (core_arithmetic_ne_zero_lem_108 h0 z.witt_subspace_ne_zero_lem_298)]

theorem witt_subspace_le_lem_616 (hS : S ≠ 0) (hT : T ≠ 0) :
    IsAbsExistsPred324 F ℓ G (tensorKronecker S T) y ≤ IsAbsExistsPred324 F ℓ G S y + IsAbsExistsPred324 F ℓ G T y :=
  sub_le_iff_le_add.1 <| witt_subspace_le_lem_1322 fun z => sub_le_comm.1 <| witt_subspace_le_lem_1322 fun w => by
    linarith [witt_subspace_le_lem_624 hℓ hG h_ne_zero_hyp_1506 ht (core_arithmetic_ne_zero_lem_108 hS hT) ((CoreArithmeticNs1552.sum_iff_lem_44 z).tensorKronecker (CoreArithmeticNs1552.sum_iff_lem_44 w)),
      matrix_linear_subset_lem_88 hℓ hG h_ne_zero_hyp_1506 (S := tensorKronecker (tensorKronecker S T) (tensorKronecker z.sum_iff_lem_44 w.sum_iff_lem_44)) (T := tensorKronecker (tensorKronecker S z.sum_iff_lem_44) (tensorKronecker T w.sum_iff_lem_44))
        (CoreArithmeticNs1646.sub' (fun _ p => ((p.1.1, p.2.1), (p.1.2, p.2.2))) fun _ => by simp only [tensorKronecker]; ring)
        (core_arithmetic_ne_zero_lem_108 (core_arithmetic_ne_zero_lem_108 hS hT) (core_arithmetic_ne_zero_lem_108 z.witt_subspace_ne_zero_lem_298 w.witt_subspace_ne_zero_lem_298)),
      witt_subspace_le_lem_1092 hℓ hG h_ne_zero_hyp_1506 (core_arithmetic_ne_zero_lem_108 hS z.witt_subspace_ne_zero_lem_298) (core_arithmetic_ne_zero_lem_108 hT w.witt_subspace_ne_zero_lem_298),
      F.mul z.sum_iff_lem_44 w.sum_iff_lem_44 y z.witt_subspace_ne_zero_lem_298 w.witt_subspace_ne_zero_lem_298]

theorem abs_eq_lem_772 (n : ℕ) (h0 : T ≠ 0) : IsAbsExistsPred324 F ℓ G (tensorPower n T) y = n * IsAbsExistsPred324 F ℓ G T y := by
  rcases n with _ | n
  · refine le_antisymm ?_ (witt_subspace_le_lem_1322 fun z => ?_)
    · simpa [F.pow] using
        witt_subspace_le_lem_1074 hℓ hG h_ne_zero_hyp_1506 ht (T := tensorPower 0 T) (fun _ => ⟨1, by simp [tensorPower]⟩) (core_arithmetic_ne_zero_lem_650 h0 0)
    · push_cast
      linarith [ht z, matrix_linear_subset_lem_88 hℓ hG h_ne_zero_hyp_1506 (S := z.sum_iff_lem_44) (T := tensorKronecker (tensorPower 0 T) z.sum_iff_lem_44)
        (CoreArithmeticNs1646.sub' (fun _ a => (Fin.elim0, a)) fun _ => by simp [tensorKronecker, tensorPower]) z.witt_subspace_ne_zero_lem_298]
  have hm' : (0 : ℝ) < ↑(n + 1) := by positivity
  refine le_antisymm ((div_le_iff₀' hm').1 (witt_subspace_le_lem_1322 fun z => ?_)) (witt_subspace_le_lem_1322 fun z => ?_)
  · rw [div_le_iff₀ hm']
    linarith [witt_subspace_le_lem_624 hℓ hG h_ne_zero_hyp_1506 ht (core_arithmetic_ne_zero_lem_650 h0 (n + 1)) ((CoreArithmeticNs1552.sum_iff_lem_44 z).tensorPower (n + 1)),
      matrix_linear_subset_lem_88 hℓ hG h_ne_zero_hyp_1506 (core_arithmetic_prop_lem_794 T z.sum_iff_lem_44 (n + 1)).2
        (core_arithmetic_ne_zero_lem_108 (core_arithmetic_ne_zero_lem_650 h0 _) (core_arithmetic_ne_zero_lem_650 z.witt_subspace_ne_zero_lem_298 _)),
      witt_subspace_eq_lem_2496 hℓ hG h_ne_zero_hyp_1506 (core_arithmetic_ne_zero_lem_108 h0 z.witt_subspace_ne_zero_lem_298) n.succ_pos, F.pow z.sum_iff_lem_44 y (n + 1)]
  · have := mul_le_mul_of_nonneg_left (witt_subspace_le_lem_980 hℓ hG h_ne_zero_hyp_1506 ht h0 z) hm'.le
    have := witt_subspace_eq_lem_2496 hℓ hG h_ne_zero_hyp_1506 (core_arithmetic_ne_zero_lem_108 h0 z.witt_subspace_ne_zero_lem_298) n.succ_pos
    have := matrix_linear_subset_lem_88 hℓ hG h_ne_zero_hyp_1506 (S := tensorPower (n + 1) (tensorKronecker T z.sum_iff_lem_44))
      (T := tensorKronecker (tensorPower (n + 1) T) (tensorKronecker z.sum_iff_lem_44 (tensorPower n z.sum_iff_lem_44)))
      (CoreArithmeticNs1646.sub' (fun _ x => (fun i => (x i).1, (x 0).2, fun j => (x j.succ).2)) fun _ => by
        simp only [tensorPower, tensorKronecker, Fin.prod_univ_succ, Finset.prod_mul_distrib])
      (core_arithmetic_ne_zero_lem_650 (core_arithmetic_ne_zero_lem_108 h0 z.witt_subspace_ne_zero_lem_298) _)
    push_cast at *
    linarith [witt_subspace_le_lem_70 hℓ hG h_ne_zero_hyp_1506 (core_arithmetic_ne_zero_lem_650 h0 (n + 1)) z.witt_subspace_ne_zero_lem_298 ((CoreArithmeticNs1552.sum_iff_lem_44 z).tensorPower n),
      F.pow z.sum_iff_lem_44 y n]

theorem log_card_sum_le_lem_24 {ι : Type} [Fintype ι] (T : ι → (∀ v, X v) → ℚ) {s : ℝ}
    (h : ∀ i, T i ≠ 0 → IsAbsExistsPred324 F ℓ G (T i) y ≤ s) (h0 : ∑ i, T i ≠ 0) :
    IsAbsExistsPred324 F ℓ G (∑ i, T i) y ≤ s + G * Real.log (Fintype.card ι) := by
  haveI := Fact.mk hℓ
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨w, hw⟩ := witt_subspace_ne_zero_lem_178 hℓ hG h_ne_zero_hyp_1506 T
    fun i hi => (h i hi).trans_lt (lt_add_of_pos_right s hε)
  have := log_card_sum_le_lem_68 h_ne_zero_hyp_1506 (fun i => tensorKronecker (T i) w.sum_iff_lem_44) (s := s + ε + F.val (core_arithmetic_eq_lem_4396 w.sum_iff_lem_44 y))
    (fun i hi => by
      linarith [hw i fun h => hi (by ext; simp [h, tensorKronecker])])
    (by rw [← sum_eq_lem_1532 T w.sum_iff_lem_44]; exact core_arithmetic_ne_zero_lem_108 h0 w.witt_subspace_ne_zero_lem_298)
  rw [← sum_eq_lem_1532 T w.sum_iff_lem_44] at this
  linarith [witt_subspace_le_lem_980 hℓ hG h_ne_zero_hyp_1506 ht h0 w]

theorem witt_subspace_le_of_poly_lem_4 {A : ∀ v, X v → Y v → Polynomial ℤ} {e : ℕ} (h : CoreArithmeticNs3546 A e S T)
    (h0 : S ≠ 0) :
    IsAbsExistsPred324 F ℓ G S y ≤ IsAbsExistsPred324 F ℓ G T y :=
  witt_subspace_le_lem_1322 fun z => by
    obtain ⟨B, hB⟩ := h.poly_prop_lem_2 z.sum_iff_lem_44
    linarith [witt_subspace_le_lem_980 hℓ hG h_ne_zero_hyp_1506 ht h0 z, witt_subspace_le_of_poly_lem_8 hℓ hG h_ne_zero_hyp_1506 hB (core_arithmetic_ne_zero_lem_108 h0 z.witt_subspace_ne_zero_lem_298)]

theorem witt_subspace_prop_lem_638 {M : Type} [Fintype M] [DecidableEq M] [Nonempty M] (U : Finset V)
    (h0 : T ≠ 0) :
    IsAbsExistsPred324 F ℓ G (tensorKronecker T (core_arithmetic_prop_lem_1934 (A := M) U)) y =
      IsAbsExistsPred324 F ℓ G T y + (F.g fun v : U => y v) * Real.log (Fintype.card M) := by
  have hu := F.tensor_liouville_prop_lem_124 (A := M) U y
  have hu0 := core_arithmetic_ne_zero_lem_664 (A := M) U
  refine le_antisymm ?_ (witt_subspace_le_lem_1322 fun z => ?_)
  · linarith [witt_subspace_le_lem_616 hℓ hG h_ne_zero_hyp_1506 ht h0 hu0, witt_subspace_le_lem_1074 hℓ hG h_ne_zero_hyp_1506 ht (core_arithmetic_exists_lem_546 (A := M) U) hu0]
  · linarith [matrix_linear_subset_lem_88 hℓ hG h_ne_zero_hyp_1506 (core_arithmetic_prop_lem_972 T (core_arithmetic_prop_lem_1934 (A := M) U) z.sum_iff_lem_44).2
        (core_arithmetic_ne_zero_lem_108 h0 (core_arithmetic_ne_zero_lem_108 hu0 z.witt_subspace_ne_zero_lem_298)),
      witt_subspace_le_lem_624 hℓ hG h_ne_zero_hyp_1506 ht h0 ((CoreArithmeticNs1552.core_arithmetic_prop_lem_1934 (M := M) U).tensorKronecker (CoreArithmeticNs1552.sum_iff_lem_44 z)),
      F.mul _ _ y hu0 z.witt_subspace_ne_zero_lem_298]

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
