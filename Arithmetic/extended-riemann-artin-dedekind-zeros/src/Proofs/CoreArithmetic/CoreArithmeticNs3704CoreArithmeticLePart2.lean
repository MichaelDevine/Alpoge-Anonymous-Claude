module

public import Proofs.TensorLiouville.CoreArithmeticNs3704CoreArithmeticNe

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs3704
set_option linter.unusedSectionVars false
variable {B P Z W V Z' W' V' A M : Type} {X : V → Type} {X' : V' → Type}
variable [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V]
  [∀ v, Fintype (X v)]
  [Fintype Z'] [Fintype W'] [Fintype V'] [DecidableEq V'] [∀ v, Fintype (X' v)] {G : ℝ}
variable (ψ : TensorLiouvilleExtNs P B G)

theorem core_arithmetic_le_of_log_lem_14 {a b C : ℝ} (D : ℕ) (hC : 0 ≤ C)
    (h : ∀ n : ℕ, n * a ≤ n * b + C * Real.log (D * n + 1 : ℕ)) :
    a ≤ b := by
  have hL : Tendsto (fun n : ℕ => C * Real.log (D + 1) / n + C * (Real.log n / n)) atTop
      (𝓝 0) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (C * Real.log (D + 1))).add
      ((Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
        tendsto_natCast_atTop_atTop).const_mul C)
  refine sub_nonpos.1 (ge_of_tendsto hL (eventually_atTop.2 ⟨1, fun n hn => ?_⟩))
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn : (0 : ℝ) < n := by linarith
  have hl : Real.log (D * n + 1 : ℕ) ≤ Real.log (D + 1) + Real.log n := by
    rw [← Real.log_mul (by positivity : (D + 1 : ℝ) ≠ 0) hn.ne']
    exact Real.log_le_log (by positivity) (by push_cast; nlinarith)
  rw [← mul_div_assoc, ← add_div, le_div_iff₀ hn]
  nlinarith [h n, mul_le_mul_of_nonneg_left hl hC]

theorem core_arithmetic_eq_lem_11306 {Y : V → Type} [∀ v, Fintype (Y v)] {S : (∀ v, X v) → ℚ}
    {T : (∀ v, Y v) → ℚ} (hS : S ≠ 0)
    (hT : T ≠ 0) (y : V → P) :
    ψ.val (ConvexMeasureNs1988.coreArithmeticDef_2494 B (tensorKronecker S T)) y = ψ.val (ConvexMeasureNs1988.coreArithmeticDef_2494 B S) y + ψ.val (ConvexMeasureNs1988.coreArithmeticDef_2494 B T) y := by
  rw [← ψ.mul y (core_arithmetic_iff_lem_528.2 hS) (core_arithmetic_iff_lem_528.2 hT)]
  exact tensor_liouville_eq_lem_710 ψ (TensorLiouvilleNs146.core_arithmetic_prop_lem_212 (Equiv.prodPUnit _).symm (fun _ => ((), ())) (g := id)
    (fun v _ _ h => h v rfl) fun _ _ _ => rfl) (TensorLiouvilleNs146.core_arithmetic_prop_lem_212 (Equiv.prodPUnit _) (fun _ => ())
    (g := id) (fun v _ _ h => h v rfl) fun _ _ _ => rfl)

theorem core_arithmetic_prop_lem_400 {n : ℕ} {T : Fin n → (∀ v, X v) → ℚ} (h : ∀ i, T i ≠ 0) (y : V → P) :
    ψ.val (ConvexMeasureNs1988.coreArithmeticDef_2494 B (sum_eq_lem_390 (X := fun _ => X) T)) y = ∑ i, ψ.val (ConvexMeasureNs1988.coreArithmeticDef_2494 B (T i)) y := by
  rw [← sum_eq_lem_1716 ψ _ (fun i => core_arithmetic_iff_lem_528.2 (h i))]
  exact tensor_liouville_eq_lem_710 ψ (TensorLiouvilleNs146.core_arithmetic_prop_lem_212 (.ofUnique _ _) (fun _ _ => ()) (g := id) (fun v _ _ h => h v rfl)
    fun _ _ _ => rfl) (TensorLiouvilleNs146.core_arithmetic_prop_lem_212 (.ofUnique _ _) (fun _ => ()) (g := id) (fun v _ _ h => h v rfl)
    fun _ _ _ => rfl)

def IsCardExistsPred {n : ℕ} (σ : Fin n → Bool) : Fin (n + 1) :=
  ⟨Fintype.card {i // σ i = true},
    Nat.lt_succ_of_le ((Fintype.card_subtype_le _).trans_eq (Fintype.card_fin n))⟩

theorem core_arithmetic_eq_lem_21882 {n : ℕ} {σ τ : Fin n → Bool} (h : IsCardExistsPred σ = IsCardExistsPred τ) :
    ∃ e : Fin n ≃ Fin n, ∀ i, σ (e i) = τ i := by
  have hc : ∀ c, Fintype.card {i // τ i = c} = Fintype.card {i // σ i = c} := by
    rintro (_ | _)
    · simpa using Fintype.card_compl_eq_card_compl (τ · = true) (σ · = true)
        (congrArg Fin.val h).symm
    · exact (congrArg Fin.val h).symm
  exact ⟨.ofFiberEquiv fun c => Fintype.equivOfCardEq (hc c), Equiv.ofFiberEquiv_map _⟩

theorem core_arithmetic_le_lem_5972 (hG : 0 < G) {S T : (∀ v, X v) → ℚ} (y : V → P) (hS : S ≠ 0) (hT : T ≠ 0)
    (h : S + T ≠ 0) :
    ψ.val (ConvexMeasureNs1988.coreArithmeticDef_2494 B (S + T)) y ≤ max (ψ.val (ConvexMeasureNs1988.coreArithmeticDef_2494 B S) y) (ψ.val (ConvexMeasureNs1988.coreArithmeticDef_2494 B T) y) +
      ψ.val (ConvexMeasureNs1988.coreArithmeticDef_2494 B (core_arithmetic_prop_lem_1934 (A := Bool) (univ : Finset V))) y := by
  rcases isEmpty_or_nonempty V with hV | hV
  · have h1 : ∀ {X : V → Type} [∀ v, Fintype (X v)] (R : (∀ v, X v) → ℚ),
        ψ.val (ConvexMeasureNs1988.coreArithmeticDef_2494 B R) y = 0 := fun R => ψ.matrix_linear_prop_lem_2592 R y fun u => isEmptyElim u
    simp [h1]
  refine core_arithmetic_le_of_log_lem_14 1 hG.le fun n => ?_
  set m := max (ψ.val (ConvexMeasureNs1988.coreArithmeticDef_2494 B S) y) (ψ.val (ConvexMeasureNs1988.coreArithmeticDef_2494 B T) y)
  set t := fun σ : Fin n → Bool => sum_eq_lem_390 (X := fun _ => X) fun i => cond (σ i) S T
  have hc : ∀ σ : Fin n → Bool, ∀ i, cond (σ i) S T ≠ 0 := fun σ i => by
    cases σ i; exacts [hT, hS]
  set U := fun k : Fin (n + 1) => ∑ σ : {σ // IsCardExistsPred σ = k}, t σ.1
  have hu := core_arithmetic_prop_lem_400 ψ (fun _ : Fin n => core_arithmetic_ne_zero_lem_664 (A := Bool) univ) y
  have hk : ∀ k : Fin (n + 1), ConvexMeasureNs1988.coreArithmeticDef_2494 B (U k) ≠ 0 →
      ψ.val (ConvexMeasureNs1988.coreArithmeticDef_2494 B (U k)) y ≤
        n * m + n * ψ.val (ConvexMeasureNs1988.coreArithmeticDef_2494 B (core_arithmetic_prop_lem_1934 (A := Bool) univ)) y := by
    intro k hk
    rcases isEmpty_or_nonempty {σ // IsCardExistsPred σ = k} with _ | coeff_ne_zero_of_val_lem
    · exact (hk ((congrArg (ConvexMeasureNs1988.coreArithmeticDef_2494 B) (Fintype.sum_empty _)).trans core_arithmetic_eq_zero_lem_476)).elim
    obtain ⟨σ₀⟩ := id coeff_ne_zero_of_val_lem
    have hr : PlacedTensorLiouville.TensorRestricts (U k) (tensorKronecker (core_arithmetic_prop_lem_1934 (A := {σ // IsCardExistsPred σ = k}) univ) (t σ₀.1)) :=
      TensorRestricts.core_arithmetic_prop_lem_8 fun σ => by
        obtain ⟨e, he⟩ := core_arithmetic_eq_lem_21882 (σ₀.2.trans σ.2.symm)
        refine TensorRestricts.sub' (fun v a j => a (e.symm j)) fun z => ?_
        simp only [t, sum_eq_lem_390]
        refine Eq.trans ?_ (e.prod_comp _)
        simp [he]
    calc _ ≤ _ := tensor_liouville_le_lem_220 ψ (TensorLiouvilleNs146.core_arithmetic_prop_lem_2110 hr)
      _ = _ := core_arithmetic_eq_lem_11306 ψ (core_arithmetic_ne_zero_lem_664 _) (core_arithmetic_ne_zero_lem_310 (hc σ₀.1)) y
      _ ≤ ψ.val (ConvexMeasureNs1988.coreArithmeticDef_2494 B (tensorPower n (core_arithmetic_prop_lem_1934 (A := Bool) univ))) y + n * m := by
        refine add_le_add ((tensor_liouville_le_lem_220 ψ (TensorLiouvilleNs146.core_arithmetic_prop_lem_2110 ((core_arithmetic_prop_of_card_lem_10 univ
          (Fintype.card_subtype_le _)).tensor_liouville_le_lem_2))).trans
          (tensor_liouville_le_lem_220 ψ (TensorLiouvilleNs146.core_arithmetic_prop_lem_2110 (core_arithmetic_prop_lem_2816 univ n).2.tensor_liouville_le_lem_2))) ?_
        rw [core_arithmetic_prop_lem_400 ψ (hc σ₀.1)]
        refine (sum_le_sum fun i _ => (?_ : _ ≤ m)).trans (by simp)
        cases (σ₀ : Fin n → Bool) i
        exacts [le_max_right _ _, le_max_left _ _]
      _ = _ := by rw [core_arithmetic_eq_lem_15606, hu]; simp [add_comm]
  have hF : ConvexMeasureNs1988.coreArithmeticDef_2494 B (sum_eq_lem_390 (X := fun _ => X) fun _ : Fin n => S + T) =
      ∑ k, ConvexMeasureNs1988.coreArithmeticDef_2494 B (U k) := by
    funext z w x
    simp only [ConvexMeasureNs1988.coreArithmeticDef_2494, Finset.sum_apply, U]
    rw [Fintype.sum_fiberwise IsCardExistsPred fun σ => t σ x]
    simp only [t, sum_eq_lem_390]
    exact (prod_congr rfl fun i _ => by simp [Fintype.sum_bool]).trans
      (Fintype.prod_sum fun i c => cond c S T fun v => x v i)
  have := log_card_sum_le_lem_2 ψ hG _ y hk (by rw [← hF]; exact core_arithmetic_iff_lem_528.2 (core_arithmetic_ne_zero_lem_310 fun _ => h))
  rw [← hF, core_arithmetic_prop_lem_400 ψ fun _ => h] at this
  simp at this
  push_cast [one_mul]
  nlinarith

theorem core_arithmetic_eq_lem_24816 (hG : 0 < G) : ∃ F : LogPlacedTensorCost P, ψ.SchemesCurvesNs66 F id id :=
  ⟨{ val := fun x => ψ.val (ConvexMeasureNs1988.coreArithmeticDef_2494 B x.T) x.y
     zero := ψ.zero
     mono := fun _ _ _ h _ => tensor_liouville_le_lem_220 ψ (TensorLiouvilleNs146.core_arithmetic_prop_lem_2110 h)
     mul := fun _ _ y hS hT => core_arithmetic_eq_lem_11306 ψ hS hT y
     push := fun h _ y hT => ψ.push h y (core_arithmetic_iff_lem_528.2 hT)
     add := fun _ _ => core_arithmetic_le_lem_5972 ψ hG
     matrix_linear_prop_lem_2592 := ψ.matrix_linear_prop_lem_2592 }, fun _ _ => rfl⟩

omit [Fintype W] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] in
theorem prod_eq_lem_446 (T : ConvexMeasureNs1988 B Z W V X) (m ν : ℕ)
    (u : Fin m → B → (Fin ν → Z) → Fin ν → W) (θ : Fin m → B → (Fin ν → Z) → ℚ)
    (hθ : ∀ s b z, θ s b z = 0 ∨ θ s b z = 1) :
    ∃ u' θ', (∀ b z, θ' b z = 0 ∨ θ' b z = 1) ∧ ∀ x : ∀ v, Fin (m * ν) → X v,
      (T.tensorPower (m * ν)).abelian_heights_le_lem u' θ' x =
        ∏ s, (T.tensorPower ν).abelian_heights_le_lem (u s) (θ s) fun v i => x v (finProdFinEquiv (s, i)) := by
  set e := @finProdFinEquiv m ν
  refine ⟨fun b z k => u (e.symm k).1 b (fun i => z (e ((e.symm k).1, i))) (e.symm k).2,
    fun b z => ∏ s, θ s b fun i => z (e (s, i)), fun b z => ?_, fun x => ?_⟩
  · exact prod_induction _ (fun a => a = 0 ∨ a = 1) (fun a b ha hb => by
      rcases ha with rfl | rfl <;> simpa) (.inr rfl) fun s _ => hθ _ _ _
  simp only [ConvexMeasureNs1988.abelian_heights_le_lem, ConvexMeasureNs1988.tensorPower, Fintype.prod_sum]
  refine Fintype.sum_equiv ⟨fun z s b i => z b (e (s, i)),
    fun z b k => z (e.symm k).1 b (e.symm k).2,
    fun z => by simp, fun z => by simp⟩ _ _ fun z => ?_
  rw [prod_mul_distrib]
  congr 1
  · exact prod_comm
  · rw [← e.prod_comp, ← univ_product_univ, prod_product]
    simp

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs3704
