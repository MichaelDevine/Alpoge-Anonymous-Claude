module
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section

noncomputable section
namespace AnalyticZeroFree.Field

theorem combinatorics_graph_exists_of_card_lem_6 {Y Λ : Type} [Fintype Y] [DecidableEq Λ] [Nonempty Λ] (lam : Y → Λ) (good : Λ → Prop)
    [DecidablePred good] {s : ℕ} (hs : 1 ≤ s) {h_step_hyp_53426 β : ℝ} (hsa : (s : ℝ) ≤ h_step_hyp_53426)
    (h_step_hyp_26934 : ∀ l, good l → s ≤ (Finset.univ.filter fun y => lam y = l).card ∧
      (((Finset.univ.filter fun y => lam y = l).card : ℕ) : ℝ) ≤ h_step_hyp_53426)
    (h_step_hyp_23802 : (((Finset.univ.filter fun y => ¬ good (lam y)).card : ℕ) : ℝ) ≤ β * Fintype.card Y) :
    ∃ (h : Y → ℕ) (i : Λ → ℕ) (j : ℕ → Λ),
      (∃ e : Y ≃ Fin (Fintype.card Y), ∀ y, h y = (e y : ℕ) / s) ∧
      (((Finset.univ.filter fun y => ¬ (good (lam y) ∧ j (h y) = lam y ∧ i (lam y) = h y)).card : ℕ) : ℝ) ≤
        (β + (1 - s / h_step_hyp_53426)) * Fintype.card Y := by
  classical
  have hT : ∀ l, ∃ t : Finset Y, (∀ y ∈ t, good l ∧ lam y = l) ∧ (good l → t.card = s) := by
    intro l
    by_cases hl : good l
    · obtain ⟨t, ht⟩ := Finset.powersetCard_nonempty.mpr (h_step_hyp_26934 l hl).1
      rw [Finset.mem_powersetCard] at ht
      refine ⟨t, fun y hy => ⟨hl, ?_⟩, fun _ => ht.2⟩
      exact (Finset.mem_filter.1 (ht.1 hy)).2
    · exact ⟨∅, by simp, fun h => absurd h hl⟩
  choose T h_ideal_mem_hyp_60 hTcard using hT
  obtain ⟨PolynomialRingsNs1066, h_le_hyp_6126⟩ : ∃ PolynomialRingsNs1066 : Finset Λ, ∀ l, l ∈ PolynomialRingsNs1066 ↔ good l ∧ ∃ y, lam y = l :=
    ⟨(Finset.univ.image lam).filter good, fun l => by simp [and_comm]⟩
  obtain ⟨k, ⟨h_le_hyp_10430⟩⟩ : ∃ k, Nonempty (PolynomialRingsNs1066 ≃ Fin k) := ⟨_, ⟨PolynomialRingsNs1066.equivFin⟩⟩
  obtain ⟨p, hp⟩ : ∃ p : Y → Prop, ∀ y, p y ↔ y ∈ T (lam y) := ⟨_, fun _ => Iff.rfl⟩
  have h_step_hyp_16424 : ∀ y, p y → good (lam y) := fun y hy => (h_ideal_mem_hyp_60 _ y ((hp y).1 hy)).1
  have h_dvd_hyp_36 : ∀ y, p y → lam y ∈ PolynomialRingsNs1066 := fun y hy => (h_le_hyp_6126 _).2 ⟨h_step_hyp_16424 y hy, y, rfl⟩
  let f : {y // p y} → PolynomialRingsNs1066 := fun y => ⟨lam y.1, h_dvd_hyp_36 y.1 y.2⟩
  have hfc : ∀ g : PolynomialRingsNs1066, Fintype.card {a : {y // p y} // f a = g} = s := by
    intro g
    have hg : good g.1 := ((h_le_hyp_6126 _).1 g.2).1
    rw [← hTcard g.1 hg, ← Fintype.card_coe (T g.1)]
    refine Fintype.card_congr
      { toFun := fun a => ⟨a.1.1, ?_⟩
        invFun := fun y => ⟨⟨y.1, ?_⟩, ?_⟩
        left_inv := fun a => rfl
        right_inv := fun y => rfl }
    · have h1 : a.1.1 ∈ T (lam a.1.1) := (hp _).1 a.1.2
      have h2 : lam a.1.1 = g.1 := congrArg Subtype.val a.2
      rwa [h2] at h1
    · rw [hp, (h_ideal_mem_hyp_60 _ _ y.2).2]; exact y.2
    · exact Subtype.ext (h_ideal_mem_hyp_60 _ _ y.2).2
  obtain ⟨coreArithmeticDef_660, h_mem_hyp_4246⟩ : ∃ coreArithmeticDef_660 : {y // p y} ≃ Fin k × Fin s, ∀ y, (coreArithmeticDef_660 y).1 = h_le_hyp_10430 (f y) :=
    ⟨(Equiv.sigmaFiberEquiv f).symm.trans
      ((Equiv.sigmaCongrRight fun g => Fintype.equivFinOfCardEq (hfc g)).trans
        ((Equiv.sigmaEquivProd PolynomialRingsNs1066 (Fin s)).trans (Equiv.prodCongr h_le_hyp_10430 (Equiv.refl _)))),
      fun y => rfl⟩
  have h_step_hyp_54798 : Fintype.card {y // p y} = k * s := by
    rw [Fintype.card_congr coreArithmeticDef_660, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have hcard : k * s + Fintype.card {y // ¬ p y} = Fintype.card Y := by
    have := Fintype.card_congr (Equiv.sumCompl p)
    rw [Fintype.card_sum, h_step_hyp_54798] at this
    exact this
  let e : Y ≃ Fin (Fintype.card Y) :=
    (Equiv.sumCompl p).symm.trans
      ((Equiv.sumCongr (coreArithmeticDef_660.trans finProdFinEquiv) (Fintype.equivFin {y // ¬ p y})).trans
        (finSumFinEquiv.trans (finCongr hcard)))
  have he : ∀ y (hy : p y), (e y : ℕ) = (coreArithmeticDef_660 ⟨y, hy⟩).2 + s * (coreArithmeticDef_660 ⟨y, hy⟩).1 := by
    intro y hy
    simp [e, Equiv.sumCompl_symm_apply_of_pos hy, finSumFinEquiv_apply_left]
  have log_height_le_lem_26 : ∀ y (hy : p y), (e y : ℕ) / s = h_le_hyp_10430 ⟨lam y, h_dvd_hyp_36 y hy⟩ := by
    intro y hy
    rw [he y hy, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (coreArithmeticDef_660 ⟨y, hy⟩).2.2, zero_add,
      h_mem_hyp_4246]
  refine ⟨fun y => (e y : ℕ) / s,
    fun l => if hl : l ∈ PolynomialRingsNs1066 then ((h_le_hyp_10430 ⟨l, hl⟩ : Fin k) : ℕ) else 0,
    fun n => if hn : n < k then ((h_le_hyp_10430.symm ⟨n, hn⟩ : PolynomialRingsNs1066) : Λ) else Classical.arbitrary Λ,
    ⟨e, fun y => rfl⟩, ?_⟩
  have hsub : (Finset.univ.filter fun y => ¬ (good (lam y) ∧
      (fun n => if hn : n < k then ((h_le_hyp_10430.symm ⟨n, hn⟩ : PolynomialRingsNs1066) : Λ) else Classical.arbitrary Λ)
        ((fun y => (e y : ℕ) / s) y) = lam y ∧
      (fun l => if hl : l ∈ PolynomialRingsNs1066 then ((h_le_hyp_10430 ⟨l, hl⟩ : Fin k) : ℕ) else 0) (lam y) =
        (fun y => (e y : ℕ) / s) y)) ⊆ Finset.univ.filter fun y => ¬ p y := by
    intro y hy
    rw [Finset.mem_filter] at hy ⊢
    refine ⟨Finset.mem_univ _, fun hpy => hy.2 ⟨h_step_hyp_16424 y hpy, ?_, ?_⟩⟩
    · simp only [log_height_le_lem_26 y hpy, Fin.is_lt, dif_pos, Fin.eta, Equiv.symm_apply_apply]
    · simp only [log_height_le_lem_26 y hpy, dif_pos (h_dvd_hyp_36 y hpy)]
  refine le_trans (Nat.cast_le.2 (Finset.card_le_card hsub)) ?_
  rw [← Fintype.card_subtype]
  have h_step_hyp_58940 : ((Finset.univ.filter fun y => good (lam y)).card : ℝ) ≤ k * h_step_hyp_53426 := by
    have h1 : (Finset.univ.filter fun y => good (lam y)).card =
        ∑ l ∈ PolynomialRingsNs1066, ((Finset.univ.filter fun y => good (lam y)).filter fun y => lam y = l).card := by
      refine Finset.card_eq_sum_card_fiberwise fun y hy => (h_le_hyp_6126 _).2 ⟨(Finset.mem_filter.1 hy).2, y, rfl⟩
    have h2 : ∀ l ∈ PolynomialRingsNs1066, (((Finset.univ.filter fun y => good (lam y)).filter fun y => lam y = l).card : ℝ)
        ≤ h_step_hyp_53426 := by
      intro l hl
      refine le_trans (Nat.cast_le.2 (Finset.card_le_card ?_)) (h_step_hyp_26934 l ((h_le_hyp_6126 l).1 hl).1).2
      intro y hy
      simp only [Finset.mem_filter] at hy ⊢
      exact ⟨Finset.mem_univ _, hy.2⟩
    rw [h1, Nat.cast_sum]
    have hk : PolynomialRingsNs1066.card = k := by simpa using Fintype.card_congr h_le_hyp_10430
    calc ∑ l ∈ PolynomialRingsNs1066, (((Finset.univ.filter fun y => good (lam y)).filter fun y => lam y = l).card : ℝ)
        ≤ ∑ _l ∈ PolynomialRingsNs1066, h_step_hyp_53426 := Finset.sum_le_sum h2
      _ = k * h_step_hyp_53426 := by rw [Finset.sum_const, nsmul_eq_mul, hk]
  have hsplit := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun y => good (lam y))
  rw [Finset.card_univ] at hsplit
  have hN : ((k * s : ℕ) : ℝ) + (Fintype.card {y // ¬ p y} : ℝ) = Fintype.card Y := by
    exact_mod_cast hcard
  have h_ne_zero_hyp_1574 : ((Finset.univ.filter fun y => good (lam y)).card : ℝ) +
      ((Finset.univ.filter fun y => ¬ good (lam y)).card : ℝ) = Fintype.card Y := by
    exact_mod_cast hsplit
  have ha : 0 < h_step_hyp_53426 := lt_of_lt_of_le (by exact_mod_cast hs) hsa
  have polynomial_rings_eq_lem_1442 : 0 ≤ (s : ℝ) / h_step_hyp_53426 := div_nonneg (Nat.cast_nonneg _) ha.le
  have polynomial_rings_eq_lem_774 : (s : ℝ) / h_step_hyp_53426 ≤ 1 := (div_le_one ha).2 hsa
  have hqa : (s : ℝ) / h_step_hyp_53426 * h_step_hyp_53426 = s := div_mul_cancel₀ _ ha.ne'
  have hB0 : (0 : ℝ) ≤ ((Finset.univ.filter fun y => ¬ good (lam y)).card : ℝ) := Nat.cast_nonneg _
  push_cast at hN
  nlinarith [mul_le_mul_of_nonneg_left h_step_hyp_58940 polynomial_rings_eq_lem_1442, mul_le_of_le_one_left hB0 polynomial_rings_eq_lem_774]

end AnalyticZeroFree.Field
