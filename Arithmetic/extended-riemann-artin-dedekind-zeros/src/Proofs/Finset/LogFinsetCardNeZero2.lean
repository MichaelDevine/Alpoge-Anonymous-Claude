module

public import Proofs.Finset.FinsetOption4
import Proofs.Finset.FinsetCardSumEq25

@[expose] public section

open Finset
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs4664
variable {V X I J P G : Type} [Fintype V] [DecidableEq V] [Fintype X] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] [Group G] [MulAction G I]
variable (F : AuxStruct18 P) (w : J → G) {T : (V → X) → ℚ} (u : V) (c : X → I) (y : V → P) (p : P)

omit [Fintype V] [DecidableEq V] [Fintype X] [Fintype I] in
theorem aux_ne_zero_lem_564 (h0 : T ≠ 0) : optionDef_22 T u c ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  exact Function.ne_iff.2 ⟨fun o => (o.elim (x u) x, c (x u)), by simpa [optionDef_22] using hx⟩

theorem log_card_le_of_finset_lem_8 [Nonempty J] (A : J → Finset I)
    (hinj : ∀ j j' i, i ∈ A j → i ∈ A j' → w j • i = w j' • i → j = j') {s : ℝ}
    (h : ∀ j, optionDef_22 (aux_decl_445 (A j) T u c) u c ≠ 0 ∧
      s ≤ F.val (aux_sym_2072 (optionDef_22 (aux_decl_445 (A j) T u c) u c) (optionDef_142 p y))) :
    s + F.g (optionDef_142 p y) * Real.log (Fintype.card J) ≤
      F.val (aux_sym_2072 (aux_decl_96 w T u c) (optionDef_27 p p y)) := by
  obtain ⟨j₀⟩ := ‹Nonempty J›
  have hc :=
    F.aux_decl_49 (fun j => optionDef_22 (aux_decl_445 (A j) T u c) u c) (optionDef_142 p y) univ univ_nonempty h j₀
  rw [F.aux_eq_lem_2826 (y' := optionDef_142 p y) (Set.ext fun q => ⟨fun ⟨v, aux_sym_6589⟩ => ⟨v.1, aux_sym_6589⟩,
    fun ⟨v, aux_sym_6589⟩ => ⟨⟨v, mem_univ v⟩, aux_sym_6589⟩⟩)] at hc
  refine hc.trans ?_
  rw [show optionDef_27 p p y = optionDef_142 p y ∘ Option.join from
    funext fun o => by rcases o with _ | _ | _ <;> rfl]
  refine F.le_of_prod_lem_5 Option.join _ (aux_decl_96 w T u c)
    (fun (o : Option V) (b : (X × I) × J) => o.elim (if b.1.2 ∈ A b.2 then (1 : ℚ) else 0)
      fun v => if v = u then (if c b.1.1 ∈ A b.2 then 1 else 0) else 1)
    (fun (o : Option (Option V)) (b : (X × I) × J) =>
      o.elim ((b.1.1, w b.2 • b.1.2), b.2) fun _ => b)
    (fun z => ?_) _
  rw [sum_eq_single (z (some u)).2 (fun m _ hm => if_neg fun hz => hm (hz.1 _ (mem_univ _)).symm)
    (fun h => absurd (mem_univ _) h)]
  by_cases hj : (z none).2 = (z (some u)).2
  · simp [optionDef_22, aux_decl_445, aux_decl_96, Fintype.prod_option, Option.forall, hj]
    split_ifs <;> simp_all
  · simp [optionDef_22, aux_decl_445, aux_decl_96, Fintype.prod_option, Option.forall, hj]
    intro h4 h5
    exact Eq.symm (if_neg fun ⟨_, h3, aux_sym_10106⟩ =>
      hj (hinj _ _ _ h4 (h3 ▸ h5) (aux_sym_10106.trans (by rw [h3]))).symm)

theorem log_ne_zero_of_finset_card_lem [Nonempty I] [MulAction.IsPretransitive G I] (hG : AuxNs3684 G T u c) (h0 : T ≠ 0)
    {A : Finset I} (hA : 2 * #Aᶜ ≤ Fintype.card I) {R : ℕ} (hR : Fintype.card I < 2 ^ R)
    (y' : Option V → P) :
    optionDef_22 (aux_decl_445 A T u c) u c ≠ 0 ∧
      F.val (aux_sym_2072 (optionDef_22 T u c) y') - F.g y' * Real.log R ≤
        F.val (aux_sym_2072 (optionDef_22 (aux_decl_445 A T u c) u c) y') := by
  obtain ⟨g, κ, hκ⟩ := aux_lem_19667 G hA hR
  choose r hr hc using fun k => hG (g k)
  let a (k : Fin R) (o : Option V) (b : X × I) : ℚ :=
    o.elim (if κ b.2 = k then 1 else 0) fun _ => 1
  let r' (k : Fin R) (o : Option V) (b : X × I) : X × I :=
    o.elim (b.1, g k • b.2) fun v => (r k v b.1, b.2)
  have hS (k : Fin R) (z : Option V → X × I) :
      (if κ (z none).2 = k then optionDef_22 T u c z else 0) =
        (∏ o, a k o (z o)) * optionDef_22 (aux_decl_445 A T u c) u c fun o => r' k o (z o) := by
    simp only [a, r', Fintype.prod_option, Option.elim, prod_const_one, mul_one, optionDef_22, aux_decl_445,
      hc, hr, smul_left_cancel_iff]
    by_cases hk : κ (z none).2 = k
    · subst hk
      by_cases he : c (z (some u)).1 = (z none).2
      · simp [he, hκ]
      · simp [he]
    · simp [hk]
  have hW : optionDef_22 (aux_decl_445 A T u c) u c ≠ 0 := by
    obtain ⟨z, hz⟩ := Function.ne_iff.1 (aux_ne_zero_lem_564 (u := u) (c := c) h0)
    intro h
    apply hz
    simpa [h] using hS (κ (z none).2) z
  refine ⟨hW, ?_⟩
  have hsum : (∑ k, fun z => if κ (z none).2 = k then optionDef_22 T u c z else 0) =
      optionDef_22 T u c := by
    funext z; simp [Finset.sum_apply]
  have := F.aux_lem_504 (fun k z => if κ (z none).2 = k then optionDef_22 T u c z else 0) y'
    (s := F.val (aux_sym_2072 (optionDef_22 (aux_decl_445 A T u c) u c) y'))
    (fun k _ => F.le_of_prod_lem_5 id _ _ (a k) (r' k) (hS k) y')
    (by rw [hsum]; exact aux_ne_zero_lem_564 (u := u) (c := c) h0)
  rw [hsum, Fintype.card_fin] at this
  linarith

end aux_sym_4249.AuxNs65.AuxNs4664
