module

public import Proofs.CoreArithmetic.CoreArithmeticNs2722CoreArithmetic448Part2
import Proofs.CombinatoricsGraph.CoreArithmeticNs2722CardAbsEq

@[expose] public section

open Finset
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs2722
variable {V X I J P G : Type} [Fintype V] [DecidableEq V] [Fintype X] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] [Group G] [MulAction G I]
variable (F : LogPlacedTensorCost P) (w : J → G) {T : (V → X) → ℚ} (u : V) (c : X → I) (y : V → P) (p : P)

omit [Fintype V] [DecidableEq V] [Fintype X] [Fintype I] in
theorem core_arithmetic_ne_zero_lem_376 (h0 : T ≠ 0) : coreArithmeticDef_448 T u c ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  exact Function.ne_iff.2 ⟨fun o => (o.elim (x u) x, c (x u)), by simpa [coreArithmeticDef_448] using hx⟩

theorem log_card_le_lem_108 [Nonempty J] (A : J → Finset I)
    (hinj : ∀ j j' i, i ∈ A j → i ∈ A j' → w j • i = w j' • i → j = j') {s : ℝ}
    (h : ∀ j, coreArithmeticDef_448 (core_arithmetic_prop_of_tendsto_lem_2 (A j) T u c) u c ≠ 0 ∧
      s ≤ F.val (core_arithmetic_eq_lem_4396 (coreArithmeticDef_448 (core_arithmetic_prop_of_tendsto_lem_2 (A j) T u c) u c) (coreArithmeticDef_2770 p y))) :
    s + F.g (coreArithmeticDef_2770 p y) * Real.log (Fintype.card J) ≤
      F.val (core_arithmetic_eq_lem_4396 (mvpolyPolyDef_18 w T u c) (coreArithmeticDef_588 p p y)) := by
  obtain ⟨j₀⟩ := ‹Nonempty J›
  have hc :=
    F.log_card_sum_le_lem (fun j => coreArithmeticDef_448 (core_arithmetic_prop_of_tendsto_lem_2 (A j) T u c) u c) (coreArithmeticDef_2770 p y) univ univ_nonempty h j₀
  rw [F.tensor_liouville_eq_lem_158 (y' := coreArithmeticDef_2770 p y) (Set.ext fun q => ⟨fun ⟨v, core_arithmetic_eq_lem_15176⟩ => ⟨v.1, core_arithmetic_eq_lem_15176⟩,
    fun ⟨v, core_arithmetic_eq_lem_15176⟩ => ⟨⟨v, mem_univ v⟩, core_arithmetic_eq_lem_15176⟩⟩)] at hc
  refine hc.trans ?_
  rw [show coreArithmeticDef_588 p p y = coreArithmeticDef_2770 p y ∘ Option.join from
    funext fun o => by rcases o with _ | _ | _ <;> rfl]
  refine F.tensor_liouville_le_of_prod_lem Option.join _ (mvpolyPolyDef_18 w T u c)
    (fun (o : Option V) (b : (X × I) × J) => o.elim (if b.1.2 ∈ A b.2 then (1 : ℚ) else 0)
      fun v => if v = u then (if c b.1.1 ∈ A b.2 then 1 else 0) else 1)
    (fun (o : Option (Option V)) (b : (X × I) × J) =>
      o.elim ((b.1.1, w b.2 • b.1.2), b.2) fun _ => b)
    (fun z => ?_) _
  rw [sum_eq_single (z (some u)).2 (fun m _ hm => if_neg fun hz => hm (hz.1 _ (mem_univ _)).symm)
    (fun h => absurd (mem_univ _) h)]
  by_cases hj : (z none).2 = (z (some u)).2
  · simp [coreArithmeticDef_448, core_arithmetic_prop_of_tendsto_lem_2, mvpolyPolyDef_18, Fintype.prod_option, Option.forall, hj]
    split_ifs <;> simp_all
  · simp [coreArithmeticDef_448, core_arithmetic_prop_of_tendsto_lem_2, mvpolyPolyDef_18, Fintype.prod_option, Option.forall, hj]
    intro h4 h5
    exact Eq.symm (if_neg fun ⟨_, h3, core_arithmetic_eq_lem_23628⟩ =>
      hj (hinj _ _ _ h4 (h3 ▸ h5) (core_arithmetic_eq_lem_23628.trans (by rw [h3]))).symm)

theorem log_ne_zero_of_card_lem [Nonempty I] [MulAction.IsPretransitive G I] (hG : ConvexMeasureNs1152 G T u c) (h0 : T ≠ 0)
    {A : Finset I} (hA : 2 * #Aᶜ ≤ Fintype.card I) {R : ℕ} (hR : Fintype.card I < 2 ^ R)
    (y' : Option V → P) :
    coreArithmeticDef_448 (core_arithmetic_prop_of_tendsto_lem_2 A T u c) u c ≠ 0 ∧
      F.val (core_arithmetic_eq_lem_4396 (coreArithmeticDef_448 T u c) y') - F.g y' * Real.log R ≤
        F.val (core_arithmetic_eq_lem_4396 (coreArithmeticDef_448 (core_arithmetic_prop_of_tendsto_lem_2 A T u c) u c) y') := by
  obtain ⟨g, κ, hκ⟩ := core_arithmetic_prop_lem_2340 G hA hR
  choose r hr hc using fun k => hG (g k)
  let a (k : Fin R) (o : Option V) (b : X × I) : ℚ :=
    o.elim (if κ b.2 = k then 1 else 0) fun _ => 1
  let r' (k : Fin R) (o : Option V) (b : X × I) : X × I :=
    o.elim (b.1, g k • b.2) fun v => (r k v b.1, b.2)
  have hS (k : Fin R) (z : Option V → X × I) :
      (if κ (z none).2 = k then coreArithmeticDef_448 T u c z else 0) =
        (∏ o, a k o (z o)) * coreArithmeticDef_448 (core_arithmetic_prop_of_tendsto_lem_2 A T u c) u c fun o => r' k o (z o) := by
    simp only [a, r', Fintype.prod_option, Option.elim, prod_const_one, mul_one, coreArithmeticDef_448, core_arithmetic_prop_of_tendsto_lem_2,
      hc, hr, smul_left_cancel_iff]
    by_cases hk : κ (z none).2 = k
    · subst hk
      by_cases he : c (z (some u)).1 = (z none).2
      · simp [he, hκ]
      · simp [he]
    · simp [hk]
  have hW : coreArithmeticDef_448 (core_arithmetic_prop_of_tendsto_lem_2 A T u c) u c ≠ 0 := by
    obtain ⟨z, hz⟩ := Function.ne_iff.1 (core_arithmetic_ne_zero_lem_376 (u := u) (c := c) h0)
    intro h
    apply hz
    simpa [h] using hS (κ (z none).2) z
  refine ⟨hW, ?_⟩
  have hsum : (∑ k, fun z => if κ (z none).2 = k then coreArithmeticDef_448 T u c z else 0) =
      coreArithmeticDef_448 T u c := by
    funext z; simp [Finset.sum_apply]
  have := F.log_card_sum_le_lem_2 (fun k z => if κ (z none).2 = k then coreArithmeticDef_448 T u c z else 0) y'
    (s := F.val (core_arithmetic_eq_lem_4396 (coreArithmeticDef_448 (core_arithmetic_prop_of_tendsto_lem_2 A T u c) u c) y'))
    (fun k _ => F.tensor_liouville_le_of_prod_lem id _ _ (a k) (r' k) (hS k) y')
    (by rw [hsum]; exact core_arithmetic_ne_zero_lem_376 (u := u) (c := c) h0)
  rw [hsum, Fintype.card_fin] at this
  linarith

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs2722
