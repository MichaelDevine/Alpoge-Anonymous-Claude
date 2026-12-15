module

public import Proofs.TensorLiouville.CoreArithmeticNs3704TensorLiouvilleLe

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs3704
set_option linter.unusedSectionVars false
variable {B P Z W V Z' W' V' A M : Type} {X : V → Type} {X' : V' → Type}
variable [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [Fintype Z'] [Fintype W'] [Fintype V'] [DecidableEq V'] [∀ v, Fintype (X' v)] {G : ℝ}
variable (ψ : TensorLiouvilleExtNs P B G)

theorem core_arithmetic_le_of_log_lem_14 {a b C : ℝ} (D : ℕ) (hC : 0 ≤ C) (h : ∀ n : ℕ, n * a ≤ n * b + C * Real.log (D * n + 1 : ℕ)) :
    a ≤ b := by
  have l1 : Tendsto (fun n : ℕ => Real.log n / n) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have sqrtNormIntegralDef := (tendsto_const_nhds (x := b)).add
    (((tendsto_const_div_atTop_nhds_zero_nat (Real.log (D + 1))).add l1).const_mul C)
  rw [add_zero, mul_zero, add_zero] at sqrtNormIntegralDef
  refine ge_of_tendsto sqrtNormIntegralDef (eventually_atTop.2 ⟨1, fun n hn => ?_⟩)
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have : Real.log (D * n + 1 : ℕ) ≤ Real.log (D + 1) + Real.log n := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    refine Real.log_le_log (by positivity) ?_
    push_cast; linarith
  have h2 := (h n).trans (add_le_add_right (mul_le_mul_of_nonneg_left this hC) _)
  refine le_of_mul_le_mul_left (h2.trans_eq ?_) (zero_lt_one.trans_le hn')
  field_simp

theorem core_arithmetic_eq_lem_11306 {Y : V → Type} [∀ v, Fintype (Y v)] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (hS : S ≠ 0)
    (hT : T ≠ 0) (y : V → P) :
    ψ.val (ConvexMeasureNs1988.coreArithmeticDef_2494 B (tensorKronecker S T)) y = ψ.val (ConvexMeasureNs1988.coreArithmeticDef_2494 B S) y + ψ.val (ConvexMeasureNs1988.coreArithmeticDef_2494 B T) y := by
  rw [← ψ.mul y (core_arithmetic_iff_lem_528.2 hS) (core_arithmetic_iff_lem_528.2 hT)]
  exact tensor_liouville_eq_lem_710 ψ (TensorLiouvilleNs146.core_arithmetic_prop_lem_212 (Equiv.prodPUnit _).symm default (g := id) (fun v _ _ h => h v rfl) fun _ _ _ => rfl)
    (TensorLiouvilleNs146.core_arithmetic_prop_lem_212 (Equiv.prodPUnit _) default (g := id) (fun v _ _ h => h v rfl) fun _ _ _ => rfl)

theorem core_arithmetic_prop_lem_400 {n : ℕ} {T : Fin n → (∀ v, X v) → ℚ} (h : ∀ i, T i ≠ 0) (y : V → P) :
    ψ.val (ConvexMeasureNs1988.coreArithmeticDef_2494 B (sum_eq_lem_390 (X := fun _ => X) T)) y = ∑ i, ψ.val (ConvexMeasureNs1988.coreArithmeticDef_2494 B (T i)) y := by
  rw [← sum_eq_lem_1716 ψ _ (fun i => core_arithmetic_iff_lem_528.2 (h i))]
  exact tensor_liouville_eq_lem_710 ψ (TensorLiouvilleNs146.core_arithmetic_prop_lem_212 (Equiv.ofUnique ..) default (g := id) (fun v _ _ h => h v rfl) fun _ _ _ => rfl)
    (TensorLiouvilleNs146.core_arithmetic_prop_lem_212 (Equiv.ofUnique ..) default (g := id) (fun v _ _ h => h v rfl) fun _ _ _ => rfl)

def IsCardExistsPred {n : ℕ} (σ : Fin n → Bool) : Fin (n + 1) :=
  ⟨Fintype.card {i // σ i = true}, Nat.lt_succ_of_le ((Fintype.card_subtype_le _).trans_eq (Fintype.card_fin n))⟩

theorem core_arithmetic_eq_lem_21882 {n : ℕ} {σ τ : Fin n → Bool} (h : IsCardExistsPred σ = IsCardExistsPred τ) :
    ∃ e : Fin n ≃ Fin n, ∀ i, σ (e i) = τ i := by
  have h1 : Fintype.card {i // τ i = true} = Fintype.card {i // σ i = true} := (congrArg Fin.val h).symm
  have h2 : Fintype.card {i // τ i = false} = Fintype.card {i // σ i = false} := by
    have := Fintype.card_compl_eq_card_compl _ _ h1
    simpa only [Bool.not_eq_true] using this
  exact ⟨Equiv.ofFiberEquiv fun c => Fintype.equivOfCardEq (by cases c; exacts [h2, h1]),
    Equiv.ofFiberEquiv_map _⟩

theorem core_arithmetic_le_lem_5972 (hG : 0 < G) {S T : (∀ v, X v) → ℚ} (y : V → P) (hS : S ≠ 0) (hT : T ≠ 0) (h : S + T ≠ 0) :
    ψ.val (ConvexMeasureNs1988.coreArithmeticDef_2494 B (S + T)) y ≤ max (ψ.val (ConvexMeasureNs1988.coreArithmeticDef_2494 B S) y) (ψ.val (ConvexMeasureNs1988.coreArithmeticDef_2494 B T) y) +
      ψ.val (ConvexMeasureNs1988.coreArithmeticDef_2494 B (core_arithmetic_prop_lem_1934 (A := Bool) (univ : Finset V))) y := by
  rcases isEmpty_or_nonempty V with _ | _
  · rw [ψ.matrix_linear_prop_lem_2592 _ y fun u => isEmptyElim u]
    exact add_nonneg (le_max_of_le_left (tensor_liouville_le_lem_6 ..)) (tensor_liouville_le_lem_6 ..)
  refine core_arithmetic_le_of_log_lem_14 1 hG.le fun n => ?_
  let t : (Fin n → Bool) → (∀ v, Fin n → X v) → ℚ := fun σ => sum_eq_lem_390 (X := fun _ => X) fun i => cond (σ i) S T
  have hc : ∀ β : Bool, cond β S T ≠ 0 := fun β => by cases β <;> assumption
  have expand : ConvexMeasureNs1988.coreArithmeticDef_2494 B (sum_eq_lem_390 (X := fun _ => X) fun _ : Fin n => S + T) =
      ∑ k : Fin (n + 1), ConvexMeasureNs1988.coreArithmeticDef_2494 B (∑ σ : {σ // IsCardExistsPred σ = k}, t σ) := by
    funext z w x
    simp only [Finset.sum_apply, ConvexMeasureNs1988.coreArithmeticDef_2494, Fintype.sum_fiberwise IsCardExistsPred fun σ => t σ x]
    simp only [t, sum_eq_lem_390]
    rw [← Fintype.piFinset_univ, ← prod_univ_sum (fun _ => univ) fun i β => cond β S T fun v => x v i]
    simp
  have h1 := core_arithmetic_prop_lem_400 ψ (T := fun _ : Fin n => S + T) (fun _ => h) y
  have h0 := (core_arithmetic_iff_lem_528 (B := B)).2 (core_arithmetic_ne_zero_lem_310 (X := fun _ => X) (T := fun _ : Fin n => S + T) fun _ => h)
  rw [expand] at h1 h0
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  rw [← h1, one_mul]
  refine (log_card_sum_le_lem_2 ψ hG _ y (fun k hk => ?_) h0).trans_eq (by rw [Fintype.card_fin])
  obtain ⟨σ₀⟩ : Nonempty {σ // IsCardExistsPred σ = k} := by
    by_contra coeff_ne_zero_of_val_lem
    rw [not_nonempty_iff] at coeff_ne_zero_of_val_lem
    exact hk (by rw [sum_of_isEmpty]; rfl)
  have : Nonempty {σ // IsCardExistsPred σ = k} := ⟨σ₀⟩
  have r1 : ∀ σ : {σ // IsCardExistsPred σ = k}, TensorRestricts (t σ) (t σ₀) := fun σ => by
    obtain ⟨e, he⟩ := core_arithmetic_eq_lem_21882 (σ.2.trans σ₀.2.symm)
    refine TensorRestricts.sub' (fun v a i => a (e i)) fun x => ?_
    simp only [t, sum_eq_lem_390, ← he]
    exact (e.prod_comp fun i => cond (σ.1 i) S T fun v => x v i).symm
  have r2 : TensorRestricts (core_arithmetic_prop_lem_1934 (A := {σ // IsCardExistsPred σ = k}) (univ : Finset V)) (tensorPower n (core_arithmetic_prop_lem_1934 (A := Bool) univ)) :=
    (core_arithmetic_prop_of_card_lem_10 _ (Fintype.card_subtype_le _)).tensor_liouville_le_lem_2.trans (core_arithmetic_prop_lem_2816 univ n).2.tensor_liouville_le_lem_2
  refine (tensor_liouville_le_lem_220 ψ (TensorLiouvilleNs146.core_arithmetic_prop_lem_2110 (TensorRestricts.core_arithmetic_prop_lem_8 r1))).trans ?_
  rw [core_arithmetic_eq_lem_11306 ψ (core_arithmetic_ne_zero_lem_664 _) (core_arithmetic_ne_zero_lem_310 fun i => hc _), mul_add, add_comm]
  refine add_le_add ?_ ((tensor_liouville_le_lem_220 ψ (TensorLiouvilleNs146.core_arithmetic_prop_lem_2110 r2)).trans_eq ?_)
  · rw [core_arithmetic_prop_lem_400 ψ fun i => hc _]
    refine (sum_le_card_nsmul _ _ _ fun i _ => ?_).trans_eq (by rw [card_univ, Fintype.card_fin, nsmul_eq_mul])
    cases σ₀.1 i
    exacts [le_max_right .., le_max_left ..]
  · rw [core_arithmetic_eq_lem_15606, core_arithmetic_prop_lem_400 ψ fun _ => core_arithmetic_ne_zero_lem_664 _]; simp

theorem core_arithmetic_eq_lem_24816 (hG : 0 < G) : ∃ F : LogPlacedTensorCost P, ψ.SchemesCurvesNs66 F id id :=
  ⟨{ val := fun x => ψ.val (ConvexMeasureNs1988.coreArithmeticDef_2494 B x.T) x.y
     zero := fun y => ψ.zero y
     mono := fun _ _ _ h _ => tensor_liouville_le_lem_220 ψ (TensorLiouvilleNs146.core_arithmetic_prop_lem_2110 h)
     mul := fun _ _ y hS hT => core_arithmetic_eq_lem_11306 ψ hS hT y
     push := fun h _ y h0 => ψ.push h y (core_arithmetic_iff_lem_528.2 h0)
     add := fun _ _ y hS hT h => core_arithmetic_le_lem_5972 ψ hG y hS hT h
     matrix_linear_prop_lem_2592 := fun T y h => ψ.matrix_linear_prop_lem_2592 T y h }, fun _ _ => rfl⟩

omit [Fintype W] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] in
theorem prod_eq_lem_446 (T : ConvexMeasureNs1988 B Z W V X) (m ν : ℕ)
    (u : Fin m → B → (Fin ν → Z) → Fin ν → W) (θ : Fin m → B → (Fin ν → Z) → ℚ)
    (hθ : ∀ s b z, θ s b z = 0 ∨ θ s b z = 1) :
    ∃ u' θ', (∀ b z, θ' b z = 0 ∨ θ' b z = 1) ∧ ∀ x : ∀ v, Fin (m * ν) → X v,
      (T.tensorPower (m * ν)).abelian_heights_le_lem u' θ' x =
        ∏ s, (T.tensorPower ν).abelian_heights_le_lem (u s) (θ s) fun v i => x v (finProdFinEquiv (s, i)) := by
  classical
  refine ⟨fun b z k => u (finProdFinEquiv.symm k).1 b (fun i => z (finProdFinEquiv ((finProdFinEquiv.symm k).1, i)))
    (finProdFinEquiv.symm k).2, fun b z => ∏ s, θ s b fun i => z (finProdFinEquiv (s, i)), fun b z => ?_,
    fun x => ?_⟩
  · by_cases h : ∀ s, θ s b (fun i => z (finProdFinEquiv (s, i))) = 1
    · exact Or.inr (prod_eq_one fun s _ => h s)
    · obtain ⟨s, hs⟩ := not_forall.1 h
      exact Or.inl (prod_eq_zero (mem_univ s) ((hθ ..).resolve_right hs))
  · let e : (B → Fin (m * ν) → Z) ≃ (Fin m → B → Fin ν → Z) :=
      { toFun := fun z s b i => z b (finProdFinEquiv (s, i))
        invFun := fun z b k => z (finProdFinEquiv.symm k).1 b (finProdFinEquiv.symm k).2
        left_inv := fun z => by funext b k; simp only [Prod.mk.eta, Equiv.apply_symm_apply]
        right_inv := fun z => by funext s b i; simp only [Equiv.symm_apply_apply] }
    simp only [ConvexMeasureNs1988.abelian_heights_le_lem, ConvexMeasureNs1988.tensorPower]
    rw [prod_univ_sum, Fintype.piFinset_univ, ← e.sum_comp]
    refine sum_congr rfl fun z _ => ?_
    rw [prod_mul_distrib, prod_comm (s := (univ : Finset B)), ← finProdFinEquiv.prod_comp, Fintype.prod_prod_type]
    simp only [Equiv.symm_apply_apply]
    rfl

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs3704
