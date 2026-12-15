module

public import Proofs.CoreArithmetic.CoreArithmeticNs62MvpolyPolyEqPart2
public import Foundations.TensorSpectrum.AbelianHeightsLePart2

@[expose] public section

open Finset

namespace PlacedTensorLiouville.CoreArithmeticNs62

set_option linter.unusedSectionVars false

variable {P V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] [Fintype P] [DecidableEq P] [Inhabited P] {φ : TensorSpectrum.PlacedSiteTensor ℚ P → ℝ}

def IsCombinatoricsGraphLePred28 (φ : TensorSpectrum.PlacedSiteTensor ℚ P → ℝ) (y : V → P) (T : (∀ v, X v) → ℚ) : ℝ :=
  φ (TensorSpectrum.mkPlacedTensor (push y T))

variable (h : TensorSpectrum.IsMultiplicativeSpectrumPoint φ) (y : V → P)
include h

theorem combinatorics_graph_ne_zero_lem_210 : IsCombinatoricsGraphLePred28 φ y (0 : (∀ v, X v) → ℚ) = 0 := h.zero _

theorem combinatorics_graph_le_lem_374 {T : (∀ v, X v) → ℚ} (hT : T ≠ 0) : 1 ≤ IsCombinatoricsGraphLePred28 φ y T := by
  obtain ⟨t, ht⟩ := Function.ne_iff.1 hT
  exact h.matrix_linear_le_lem_14 _ (fun _ => t) ht

theorem combinatorics_graph_le_lem_1896 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (H : TensorRestricts S T) :
    IsCombinatoricsGraphLePred28 φ y S ≤ IsCombinatoricsGraphLePred28 φ y T :=
  h.tensor_liouville_le_lem_2 (H.push y)

theorem combinatorics_graph_eq_lem_1388 (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) :
    IsCombinatoricsGraphLePred28 φ y (tensorKronecker S T) = IsCombinatoricsGraphLePred28 φ y S * IsCombinatoricsGraphLePred28 φ y T := by
  rw [IsCombinatoricsGraphLePred28, IsCombinatoricsGraphLePred28, IsCombinatoricsGraphLePred28, ← h.mul']
  exact le_antisymm (h.core_arithmetic_prop_lem_12 (fun _ z => (fun v => (z v).1, fun v => (z v).2)) fun _ => rfl)
    (h.core_arithmetic_prop_lem_12 (fun _ w v => (w.1 v, w.2 v)) fun _ => rfl)

theorem sum_le_lem_66 (T : (∀ v, X v) → ℚ) (n : ℕ) : IsCombinatoricsGraphLePred28 φ y (tensorPower n T) = IsCombinatoricsGraphLePred28 φ y T ^ n := by
  rw [IsCombinatoricsGraphLePred28, IsCombinatoricsGraphLePred28, ← h.pow]
  exact le_antisymm (h.core_arithmetic_prop_lem_12 (fun _ z i v => z v i) fun _ => rfl)
    (h.core_arithmetic_prop_lem_12 (fun _ w v i => w i v) fun _ => rfl)

theorem sum_le_lem_1538 {ι : Type} (s : Finset ι) (W : ι → (∀ v, X v) → ℚ) :
    IsCombinatoricsGraphLePred28 φ y (∑ i ∈ s, W i) ≤ ∑ i ∈ s, IsCombinatoricsGraphLePred28 φ y (W i) := by
  have : push y (∑ i ∈ s, W i) = ∑ i ∈ s, push y (W i) :=
    funext fun z => by simp [push, Finset.sum_apply]
  rw [IsCombinatoricsGraphLePred28, this]
  exact h.core_arithmetic_prop_lem_8 s _

omit y in
theorem combinatorics_graph_eq_lem_6108 {V' : Type} [Fintype V'] [DecidableEq V'] (f : V → V') (T : (∀ v, X v) → ℚ)
    (y : V' → P) : IsCombinatoricsGraphLePred28 φ y (push f T) = IsCombinatoricsGraphLePred28 φ (y ∘ f) T :=
  le_antisymm (h.core_arithmetic_prop_lem_12 (fun _ z v => z (f v) v) fun _ => rfl) (h.core_arithmetic_prop_lem_12 (fun _ w _ => w) fun _ => rfl)

theorem combinatorics_graph_le_lem_2136 [Nonempty V] {S T : (∀ v, X v) → ℚ} (hS : S ≠ 0) :
    IsCombinatoricsGraphLePred28 φ y (S + T) ≤
      max (IsCombinatoricsGraphLePred28 φ y S) (IsCombinatoricsGraphLePred28 φ y T) *
        IsCombinatoricsGraphLePred28 φ y (core_arithmetic_prop_lem_1934 (A := Bool) (univ : Finset V)) := by
  set m := max (IsCombinatoricsGraphLePred28 φ y S) (IsCombinatoricsGraphLePred28 φ y T)
  set u := IsCombinatoricsGraphLePred28 φ y (core_arithmetic_prop_lem_1934 (A := Bool) (univ : Finset V))
  have hm : 1 ≤ m := (combinatorics_graph_le_lem_374 h y hS).trans (le_max_left _ _)
  have hu : 1 ≤ u := combinatorics_graph_le_lem_374 h y (core_arithmetic_ne_zero_lem_664 _)
  refine TensorSpectrum.abelian_heights_le_lem_300 (C := 1) 1 (mul_pos (by linarith) (by linarith)) fun n => ?_
  obtain ⟨W, hW, hres⟩ := sum_mem_lem_1736 S T n
  rw [← sum_le_lem_66 h y, hW]
  refine (sum_le_lem_1538 h y _ _).trans <| (sum_le_card_nsmul _ _ ((m * u) ^ n) fun k hk => ?_).trans
    (le_of_eq (by rw [card_range, nsmul_eq_mul]; push_cast; ring))
  refine (combinatorics_graph_le_lem_1896 h y (hres k)).trans ?_
  rw [combinatorics_graph_eq_lem_1388 h, combinatorics_graph_eq_lem_1388 h, sum_le_lem_66 h, sum_le_lem_66 h]
  have h1 : IsCombinatoricsGraphLePred28 φ y (core_arithmetic_prop_lem_1934 (A := powersetCard k (univ : Finset (Fin n))) univ) ≤ u ^ n :=
    (combinatorics_graph_le_lem_1896 h y (core_arithmetic_prop_of_card_lem_10 (B := Fin n → Bool) univ
      (by simp [Nat.choose_le_two_pow])).tensor_liouville_le_lem_2).trans
      ((combinatorics_graph_le_lem_1896 h y (core_arithmetic_prop_lem_2816 (A := Bool) univ n).2.tensor_liouville_le_lem_2).trans (sum_le_lem_66 h y _ n).le)
  have val_fld_2864 : 0 ≤ IsCombinatoricsGraphLePred28 φ y T := h.tensor_liouville_le_lem_6 _
  have hS0 : 0 ≤ IsCombinatoricsGraphLePred28 φ y S := h.tensor_liouville_le_lem_6 _
  have h2 : IsCombinatoricsGraphLePred28 φ y S ^ k * IsCombinatoricsGraphLePred28 φ y T ^ (n - k) ≤ m ^ k * m ^ (n - k) :=
    mul_le_mul (pow_le_pow_left₀ hS0 (le_max_left _ _) k)
      (pow_le_pow_left₀ val_fld_2864 (le_max_right _ _) _) (pow_nonneg val_fld_2864 _)
      (pow_nonneg (zero_le_one.trans hm) _)
  refine (mul_le_mul h1 h2 (mul_nonneg (pow_nonneg hS0 _) (pow_nonneg val_fld_2864 _))
    (pow_nonneg (zero_le_one.trans hu) _)).trans (le_of_eq ?_)
  rw [← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.1 (mem_range.1 hk)), mul_pow, mul_comm]

theorem log_eq_zero_lem_26 (T : (∀ v, X v) → ℚ) (hy : ∀ u v, y u = y v) :
    Real.log (IsCombinatoricsGraphLePred28 φ y T) = 0 := by
  obtain ⟨p, hp⟩ : ∃ p, ∀ v, y v = p := by
    rcases isEmpty_or_nonempty V with hV | ⟨⟨v⟩⟩
    exacts [⟨default, fun u => hV.elim u⟩, ⟨y v, fun u => hy u v⟩]
  rcases eq_or_ne T 0 with rfl | hT
  · rw [combinatorics_graph_ne_zero_lem_210 h, Real.log_zero]
  have : push y T = fun z => T (z p) := funext fun z => by simp only [push, hp]
  refine (congrArg Real.log (le_antisymm ?_ (combinatorics_graph_le_lem_374 h y hT))).trans Real.log_one
  rw [IsCombinatoricsGraphLePred28, this]
  exact h.log_height_finrank_log_le_lem p T

omit y in
noncomputable def combinatoricsGraphDef_246 : LogPlacedTensorCost P where
  val x := Real.log (IsCombinatoricsGraphLePred28 φ x.y x.T)
  zero y := by rw [combinatorics_graph_ne_zero_lem_210 h, Real.log_zero]
  mono S T y H hS := Real.log_le_log (one_pos.trans_le (combinatorics_graph_le_lem_374 h y hS)) (combinatorics_graph_le_lem_1896 h y H)
  mul S T y hS hT := by
    rw [combinatorics_graph_eq_lem_1388 h, Real.log_mul (one_pos.trans_le (combinatorics_graph_le_lem_374 h y hS)).ne'
      (one_pos.trans_le (combinatorics_graph_le_lem_374 h y hT)).ne']
  push f T y _ := by rw [combinatorics_graph_eq_lem_6108 h]
  add := fun {V X} _ _ _ S T y hS hT hST => by
    rcases isEmpty_or_nonempty V with hV | hV
    · simp only [log_eq_zero_lem_26 h y _ fun u => hV.elim u, max_self, add_zero, le_refl]
    have h1 := one_pos.trans_le (combinatorics_graph_le_lem_374 h y hS)
    have h2 := one_pos.trans_le (combinatorics_graph_le_lem_374 h y hT)
    have h3 :=
      one_pos.trans_le (combinatorics_graph_le_lem_374 h y (core_arithmetic_ne_zero_lem_664 (A := Bool) (univ : Finset V)))
    refine (Real.log_le_log (one_pos.trans_le (combinatorics_graph_le_lem_374 h y hST))
      (combinatorics_graph_le_lem_2136 h y hS)).trans ?_
    rw [Real.log_mul (lt_max_of_lt_left h1).ne' h3.ne']
    gcongr
    rcases max_choice (IsCombinatoricsGraphLePred28 φ y S) (IsCombinatoricsGraphLePred28 φ y T) with H | H <;> rw [H]
    exacts [le_max_left .., le_max_right ..]
  matrix_linear_prop_lem_2592 T y hy := log_eq_zero_lem_26 h y T hy

end PlacedTensorLiouville.CoreArithmeticNs62
