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
namespace aux_sym_9833.Field

theorem finset_card_le_lem_44 {Y Λ : Type} [Fintype Y] [DecidableEq Λ] [Nonempty Λ] (lam : Y → Λ) (good : Λ → Prop)
    [DecidablePred good] {s : ℕ} (hs : 1 ≤ s) {h_step_47306 β : ℝ} (hsa : (s : ℝ) ≤ h_step_47306)
    (h_step_23817 : ∀ l, good l → s ≤ (Finset.univ.filter fun y => lam y = l).card ∧
      (((Finset.univ.filter fun y => lam y = l).card : ℕ) : ℝ) ≤ h_step_47306)
    (h_step_21078 : (((Finset.univ.filter fun y => ¬ good (lam y)).card : ℕ) : ℝ) ≤ β * Fintype.card Y) :
    ∃ (h : Y → ℕ) (i : Λ → ℕ) (j : ℕ → Λ),
      (∃ e : Y ≃ Fin (Fintype.card Y), ∀ y, h y = (e y : ℕ) / s) ∧
      (((Finset.univ.filter fun y => ¬ (good (lam y) ∧ j (h y) = lam y ∧ i (lam y) = h y)).card : ℕ) : ℝ) ≤
        (β + (1 - s / h_step_47306)) * Fintype.card Y := by
  classical
  have hT : ∀ l, ∃ t : Finset Y, (∀ y ∈ t, good l ∧ lam y = l) ∧ (good l → t.card = s) := by
    intro l
    by_cases hl : good l
    · obtain ⟨t, ht⟩ := Finset.powersetCard_nonempty.mpr (h_step_23817 l hl).1
      rw [Finset.mem_powersetCard] at ht
      refine ⟨t, fun y hy => ⟨hl, ?_⟩, fun _ => ht.2⟩
      exact (Finset.mem_filter.1 (ht.1 hy)).2
    · exact ⟨∅, by simp, fun h => absurd h hl⟩
  choose T h_step_50408 hTcard using hT
  obtain ⟨aux_sym_4881, h_step_22058⟩ : ∃ aux_sym_4881 : Finset Λ, ∀ l, l ∈ aux_sym_4881 ↔ good l ∧ ∃ y, lam y = l :=
    ⟨(Finset.univ.image lam).filter good, fun l => by simp [and_comm]⟩
  obtain ⟨k, ⟨h_step_37178⟩⟩ : ∃ k, Nonempty (aux_sym_4881 ≃ Fin k) := ⟨_, ⟨aux_sym_4881.equivFin⟩⟩
  obtain ⟨p, hp⟩ : ∃ p : Y → Prop, ∀ y, p y ↔ y ∈ T (lam y) := ⟨_, fun _ => Iff.rfl⟩
  have h_step_14455 : ∀ y, p y → good (lam y) := fun y hy => (h_step_50408 _ y ((hp y).1 hy)).1
  have h_step_7780 : ∀ y, p y → lam y ∈ aux_sym_4881 := fun y hy => (h_step_22058 _).2 ⟨h_step_14455 y hy, y, rfl⟩
  let f : {y // p y} → aux_sym_4881 := fun y => ⟨lam y.1, h_step_7780 y.1 y.2⟩
  have hfc : ∀ g : aux_sym_4881, Fintype.card {a : {y // p y} // f a = g} = s := by
    intro g
    have hg : good g.1 := ((h_step_22058 _).1 g.2).1
    rw [← hTcard g.1 hg, ← Fintype.card_coe (T g.1)]
    refine Fintype.card_congr
      { toFun := fun a => ⟨a.1.1, ?_⟩
        invFun := fun y => ⟨⟨y.1, ?_⟩, ?_⟩
        left_inv := fun a => rfl
        right_inv := fun y => rfl }
    · have h1 : a.1.1 ∈ T (lam a.1.1) := (hp _).1 a.1.2
      have h2 : lam a.1.1 = g.1 := congrArg Subtype.val a.2
      rwa [h2] at h1
    · rw [hp, (h_step_50408 _ _ y.2).2]; exact y.2
    · exact Subtype.ext (h_step_50408 _ _ y.2).2
  obtain ⟨aux_sym_2418, h_step_54643⟩ : ∃ aux_sym_2418 : {y // p y} ≃ Fin k × Fin s, ∀ y, (aux_sym_2418 y).1 = h_step_37178 (f y) :=
    ⟨(Equiv.sigmaFiberEquiv f).symm.trans
      ((Equiv.sigmaCongrRight fun g => Fintype.equivFinOfCardEq (hfc g)).trans
        ((Equiv.sigmaEquivProd aux_sym_4881 (Fin s)).trans (Equiv.prodCongr h_step_37178 (Equiv.refl _)))),
      fun y => rfl⟩
  have h_step_48520 : Fintype.card {y // p y} = k * s := by
    rw [Fintype.card_congr aux_sym_2418, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have hcard : k * s + Fintype.card {y // ¬ p y} = Fintype.card Y := by
    have := Fintype.card_congr (Equiv.sumCompl p)
    rw [Fintype.card_sum, h_step_48520] at this
    exact this
  let e : Y ≃ Fin (Fintype.card Y) :=
    (Equiv.sumCompl p).symm.trans
      ((Equiv.sumCongr (aux_sym_2418.trans finProdFinEquiv) (Fintype.equivFin {y // ¬ p y})).trans
        (finSumFinEquiv.trans (finCongr hcard)))
  have he : ∀ y (hy : p y), (e y : ℕ) = (aux_sym_2418 ⟨y, hy⟩).2 + s * (aux_sym_2418 ⟨y, hy⟩).1 := by
    intro y hy
    simp [e, Equiv.sumCompl_symm_apply_of_pos hy, finSumFinEquiv_apply_left]
  have aux_sym_2075 : ∀ y (hy : p y), (e y : ℕ) / s = h_step_37178 ⟨lam y, h_step_7780 y hy⟩ := by
    intro y hy
    rw [he y hy, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (aux_sym_2418 ⟨y, hy⟩).2.2, zero_add,
      h_step_54643]
  refine ⟨fun y => (e y : ℕ) / s,
    fun l => if hl : l ∈ aux_sym_4881 then ((h_step_37178 ⟨l, hl⟩ : Fin k) : ℕ) else 0,
    fun n => if hn : n < k then ((h_step_37178.symm ⟨n, hn⟩ : aux_sym_4881) : Λ) else Classical.arbitrary Λ,
    ⟨e, fun y => rfl⟩, ?_⟩
  have hsub : (Finset.univ.filter fun y => ¬ (good (lam y) ∧
      (fun n => if hn : n < k then ((h_step_37178.symm ⟨n, hn⟩ : aux_sym_4881) : Λ) else Classical.arbitrary Λ)
        ((fun y => (e y : ℕ) / s) y) = lam y ∧
      (fun l => if hl : l ∈ aux_sym_4881 then ((h_step_37178 ⟨l, hl⟩ : Fin k) : ℕ) else 0) (lam y) =
        (fun y => (e y : ℕ) / s) y)) ⊆ Finset.univ.filter fun y => ¬ p y := by
    intro y hy
    rw [Finset.mem_filter] at hy ⊢
    refine ⟨Finset.mem_univ _, fun hpy => hy.2 ⟨h_step_14455 y hpy, ?_, ?_⟩⟩
    · simp only [aux_sym_2075 y hpy, Fin.is_lt, dif_pos, Fin.eta, Equiv.symm_apply_apply]
    · simp only [aux_sym_2075 y hpy, dif_pos (h_step_7780 y hpy)]
  refine le_trans (Nat.cast_le.2 (Finset.card_le_card hsub)) ?_
  rw [← Fintype.card_subtype]
  have h_step_52168 : ((Finset.univ.filter fun y => good (lam y)).card : ℝ) ≤ k * h_step_47306 := by
    have h1 : (Finset.univ.filter fun y => good (lam y)).card =
        ∑ l ∈ aux_sym_4881, ((Finset.univ.filter fun y => good (lam y)).filter fun y => lam y = l).card := by
      refine Finset.card_eq_sum_card_fiberwise fun y hy => (h_step_22058 _).2 ⟨(Finset.mem_filter.1 hy).2, y, rfl⟩
    have h2 : ∀ l ∈ aux_sym_4881, (((Finset.univ.filter fun y => good (lam y)).filter fun y => lam y = l).card : ℝ)
        ≤ h_step_47306 := by
      intro l hl
      refine le_trans (Nat.cast_le.2 (Finset.card_le_card ?_)) (h_step_23817 l ((h_step_22058 l).1 hl).1).2
      intro y hy
      simp only [Finset.mem_filter] at hy ⊢
      exact ⟨Finset.mem_univ _, hy.2⟩
    rw [h1, Nat.cast_sum]
    have hk : aux_sym_4881.card = k := by simpa using Fintype.card_congr h_step_37178
    calc ∑ l ∈ aux_sym_4881, (((Finset.univ.filter fun y => good (lam y)).filter fun y => lam y = l).card : ℝ)
        ≤ ∑ _l ∈ aux_sym_4881, h_step_47306 := Finset.sum_le_sum h2
      _ = k * h_step_47306 := by rw [Finset.sum_const, nsmul_eq_mul, hk]
  have hsplit := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun y => good (lam y))
  rw [Finset.card_univ] at hsplit
  have hN : ((k * s : ℕ) : ℝ) + (Fintype.card {y // ¬ p y} : ℝ) = Fintype.card Y := by
    exact_mod_cast hcard
  have h_step_43032 : ((Finset.univ.filter fun y => good (lam y)).card : ℝ) +
      ((Finset.univ.filter fun y => ¬ good (lam y)).card : ℝ) = Fintype.card Y := by
    exact_mod_cast hsplit
  have ha : 0 < h_step_47306 := lt_of_lt_of_le (by exact_mod_cast hs) hsa
  have aux_sym_2439 : 0 ≤ (s : ℝ) / h_step_47306 := div_nonneg (Nat.cast_nonneg _) ha.le
  have aux_sym_1386 : (s : ℝ) / h_step_47306 ≤ 1 := (div_le_one ha).2 hsa
  have hqa : (s : ℝ) / h_step_47306 * h_step_47306 = s := div_mul_cancel₀ _ ha.ne'
  have hB0 : (0 : ℝ) ≤ ((Finset.univ.filter fun y => ¬ good (lam y)).card : ℝ) := Nat.cast_nonneg _
  push_cast at hN
  nlinarith [mul_le_mul_of_nonneg_left h_step_52168 aux_sym_2439, mul_le_of_le_one_left hB0 aux_sym_1386]

end aux_sym_9833.Field
