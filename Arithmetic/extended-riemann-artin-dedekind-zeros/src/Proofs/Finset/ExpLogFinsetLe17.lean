module

public import Proofs.Finset.ExpFinsetSum6

@[expose] public section

open Finset
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs2244
open Flat (aux_sym_9435)

variable {S M Q : Type} [Fintype S] [Fintype M] [Fintype Q] [DecidableEq Q] {μ : S → ℚ} {a : aux_sym_10314}
  {φ : S → ∀ v, a.X v} (F : Flat) {G : ℝ}

theorem AuxNs1640.exp_log_le_lem_65 [Nonempty M] (ha : AuxNs1640 a μ φ) (aux_sym_5829 : S → M) {U : Type} [Fintype U]
    [DecidableEq U] [Nonempty U] (y₀ : U → AuxNs119) (hk : ∀ u, AuxNs6446 a φ (y₀ u) aux_sym_5829) (q : Q → AuxNs119)
    (hG : 0 < G) :
    (ext a μ φ aux_sym_5829 q).ex F G ≤
      a.ex F G * Real.exp ((aux_sym_9435 (Sum.elim y₀ q) - aux_sym_9435 y₀) * Real.log (Fintype.card M) / G) := by
  obtain ⟨u₀⟩ := ‹Nonempty U›
  have hp := aux_lem_14794 (μ := μ) (φ := φ) aux_sym_5829 y₀
  have h1 := (hp.aux_sym_4418 ha (by rintro (w | u); exacts [aux_sym_7578 w, hk u])
    fun s => (aux_eq_lem_855 aux_sym_5829 y₀ s).le).aux_lem_7908 F hG
  let c : ∀ v, (ext a μ φ aux_sym_5829 y₀).X v → M :=
    fun | .inl _, _ => Classical.arbitrary M | .inr _, m => m
  have hc : (ext a μ φ aux_sym_5829 y₀).finsetDef_282 (univ.map .inr) c := by
    intro x hx u hu v aux_sym_6589
    obtain ⟨s, rfl⟩ := hp.aux_lem_426 hx
    obtain ⟨u, -, rfl⟩ := mem_map.1 hu
    obtain ⟨v, -, rfl⟩ := mem_map.1 aux_sym_6589
    rfl
  have hr : Set.range (fun v : (univ.map .inr : Finset (ext a μ φ aux_sym_5829 y₀).V) =>
      (ext a μ φ aux_sym_5829 y₀).y v) = Set.range y₀ := by
    ext p; constructor
    · rintro ⟨⟨v, aux_sym_6589⟩, rfl⟩; obtain ⟨u, -, rfl⟩ := mem_map.1 aux_sym_6589; exact ⟨u, rfl⟩
    · rintro ⟨u, rfl⟩; exact ⟨⟨.inr u, mem_map_of_mem _ (mem_univ u)⟩, rfl⟩
  have h2 := aux_sym_10314.exp_log_le_of_finset_lem_3 F _ _ c hc (v₀ := .inr u₀) (mem_map_of_mem _ (mem_univ u₀)) q hG
  rw [aux_eq_lem_2359 _ _ hr, aux_eq_lem_2359 _ (Sum.elim y₀ q)
    (by rw [Set.Sum.elim_range, Set.Sum.elim_range, hr])] at h2
  have h3 := (aux_lem_14794 (μ := μ) (φ := φ) aux_sym_5829 q).aux_sym_4418 (hp.aux_sym_5038 (.inr u₀) (c (.inr u₀)) q)
    (by rintro (w | p) s s' h; exacts [h (Sum.inl (Sum.inl w)) rfl, h (Sum.inr p) rfl])
    fun s => ((aux_eq_lem_855 (μ := μ) (φ := φ) aux_sym_5829 q s).trans
      ((aux_eq_lem_855 (μ := μ) (φ := φ) aux_sym_5829 y₀ s).symm.trans
        (aux_eq_lem_10015 (φ := auxDef_10479 a μ φ aux_sym_5829 y₀) _ _ _ s).symm)).le
  exact (h3.aux_lem_7908 F hG).trans (h2.trans (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le))

section action
variable {Γ I : Type} [Group Γ] [MulAction Γ M]

omit [Fintype M] in
theorem aux_ne_lem_243 {X : Type} (f : I × M → X)
    (hf : ∀ (g : Γ) s s', f s = f s' → f (s.1, g • s.2) = f (s'.1, g • s'.2)) :
    ∃ ρ : Γ →* Equiv.Perm X,
      (∀ g s, ρ g (f s) = f (s.1, g • s.2)) ∧ ∀ g x, (∀ s, x ≠ f s) → ρ g x = x := by
  classical
  let act (g : Γ) (x : X) : X := if h : ∃ s, x = f s then f (h.choose.1, g • h.choose.2) else x
  have hact (g : Γ) (s) : act g (f s) = f (s.1, g • s.2) := by
    have h : ∃ s', f s = f s' := ⟨s, rfl⟩
    simp only [act, dite_eq_left_of_eq_true (eq_true h)]; exact hf g _ _ h.choose_spec.symm
  have hout (g : Γ) (x) (h : ¬ ∃ s, x = f s) : act g x = x := dite_eq_right_of_eq_false (eq_false h)
  let _ : MulAction Γ X :=
    { smul := act
      one_smul x := by
        by_cases h : ∃ s, x = f s
        · obtain ⟨s, rfl⟩ := h; exact (hact 1 s).trans (by rw [one_smul])
        · exact hout 1 x h
      mul_smul g h x := by
        change act _ _ = act _ (act _ _)
        by_cases hx : ∃ s, x = f s
        · obtain ⟨s, rfl⟩ := hx; rw [hact, hact, hact, mul_smul]
        · rw [hout _ _ hx, hout _ _ hx, hout _ _ hx] }
  exact ⟨MulAction.toPermHom Γ X, hact, fun g x hx => hout g x fun ⟨s, hs⟩ => hx s hs⟩

theorem AuxNs1640.exp_log_le_lem_81 [MulAction.IsPretransitive Γ M] [Fintype I] {μ : I → ℚ}
    {φ : I × M → ∀ v, a.X v}
    (ha : AuxNs1640 a (fun s => μ s.1) φ)
    (hφ : ∀ v (g : Γ) s s', φ s v = φ s' v → φ (s.1, g • s.2) v = φ (s'.1, g • s'.2) v)
    (hw : ∀ v (g : Γ) s, a.wt v (φ (s.1, g • s.2) v) = a.wt v (φ s v)) (v₀ : a.V)
    (hk : AuxNs6446 a φ (a.y v₀) Prod.snd) (q : Q → AuxNs119) (hG : 0 < G) :
    a.ex F G * Real.exp ((aux_sym_9435 (Sum.elim a.y q) - aux_sym_9435 a.y) * Real.log (Fintype.card M) / G) ≤
      (ext a (fun s => μ s.1) φ Prod.snd q).ex F G := by
  classical
  have hp := aux_lem_14794 (μ := fun s : I × M => μ s.1) (φ := φ) Prod.snd fun _ : Unit => a.y v₀
  have h1 :=
    (ha.aux_sym_4418 hp (fun v => (aux_sym_7578 v).ext _ _) fun s => (aux_eq_lem_855 _ _ s).ge).aux_lem_7908 F hG
  choose ρ hρ h_step_39170 using fun w => aux_ne_lem_243 (Γ := Γ) (fun s : I × M => φ s w) (hφ w)
  let ρ₁ : ∀ v, Γ →* Equiv.Perm ((ext a (fun s => μ s.1) φ Prod.snd fun _ : Unit => a.y v₀).X v) :=
    fun | .inl w => ρ w | .inr _ => MulAction.toPermHom Γ M
  have key (g : Γ) (s) : (fun v => ρ₁ v g (auxDef_10479 a _ φ Prod.snd (fun _ : Unit => a.y v₀) s v)) =
      auxDef_10479 a (fun s => μ s.1) φ Prod.snd (fun _ : Unit => a.y v₀) (s.1, g • s.2) := by
    funext v; rcases v with w | _; exacts [hρ w g s, rfl]
  let c : (ext a (fun s => μ s.1) φ Prod.snd fun _ : Unit => a.y v₀).X (Sum.inr ()) → M := id
  have h2 := aux_sym_10314.exp_log_le_lem_99 (Γ := Γ) (M := M) F
    (ext a (fun s => μ s.1) φ Prod.snd fun _ : Unit => a.y v₀) ρ₁ (fun g x => by
      have hq := hp; unfold AuxNs1640 at hq; rw [hq, hq]; symm
      refine Fintype.sum_equiv ((Equiv.refl I).prodCongr (MulAction.toPerm g : Equiv.Perm M)) _ _
        fun s => ?_
      exact @if_congr _ _ _ (Classical.propDecidable _) (Classical.propDecidable _) _ _ _ _
        ⟨fun h => by subst h; exact key g s, fun h => by
        exact funext fun v => (ρ₁ v g).injective (congrFun (h.trans (key g s).symm) v)⟩ rfl rfl)
    (by
      rintro (w | _) g x
      · by_cases h : ∃ s, x = φ s w
        · obtain ⟨s, rfl⟩ := h; exact (congrArg (a.wt w) (hρ w g s)).trans (hw w g s)
        · exact congrArg (a.wt w) (h_step_39170 w g x fun s hs => h ⟨s, hs⟩)
      · rfl) (Sum.inr ()) c (by intros; rfl) q hG
  have hr :
      Set.range (ext a (fun s => μ s.1) φ Prod.snd fun _ : Unit => a.y v₀).y = Set.range a.y := by
    change Set.range (Sum.elim a.y fun _ : Unit => a.y v₀) = _
    rw [Set.Sum.elim_range, Set.range_const, Set.union_eq_left, Set.singleton_subset_iff]
    exact ⟨v₀, rfl⟩
  rw [aux_eq_lem_2359 _ _ hr, aux_eq_lem_2359 _ (Sum.elim a.y q)
    (by rw [Set.Sum.elim_range, Set.Sum.elim_range, hr])] at h2
  have h3 := (hp.aux_sym_5038 (Sum.inr ()) c q).aux_sym_4418
    (aux_lem_14794 (μ := fun s => μ s.1) (φ := φ) Prod.snd q)
    (by rintro ((w | _) | p); exacts [(aux_sym_7578 w).ext _ _, hk.ext _ _, aux_sym_5785 _ _ p])
    fun s => by
      have t1 := aux_eq_lem_10015 (φ := auxDef_10479 a _ φ Prod.snd fun _ : Unit => a.y v₀) (Sum.inr ()) c q s
      have t2 := aux_eq_lem_855 (μ := fun s => μ s.1) (φ := φ) Prod.snd (fun _ : Unit => a.y v₀) s
      have aux_sym_9222 := aux_eq_lem_855 (μ := fun s => μ s.1) (φ := φ) Prod.snd q s
      exact ((t1.trans t2).trans aux_sym_9222.symm).le
  exact (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans (h2.trans (h3.aux_lem_7908 F hG))

end action
end aux_sym_4249.AuxNs65.AuxNs2244
