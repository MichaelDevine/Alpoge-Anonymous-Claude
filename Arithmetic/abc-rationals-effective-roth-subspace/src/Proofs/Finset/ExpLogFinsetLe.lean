module

public import Proofs.Finset.ExpFinsetSum2

@[expose] public section

open Finset
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs2244
open Flat (aux_sym_9435)

variable {S M Q : Type} [Fintype S] [Fintype M] [Fintype Q] [DecidableEq Q] {μ : S → ℚ} {a : aux_sym_10314}
  {φ : S → ∀ v, a.X v} (F : Flat) {G : ℝ}

theorem AuxNs1640.exp_log_le_lem_65 [Nonempty M] (ha : AuxNs1640 a μ φ) (aux_sym_5829 : S → M) {U : Type} [Fintype U] [DecidableEq U]
    [Nonempty U] (y₀ : U → AuxNs119) (hk : ∀ u, AuxNs6446 a φ (y₀ u) aux_sym_5829) (q : Q → AuxNs119) (hG : 0 < G) :
    (ext a μ φ aux_sym_5829 q).ex F G ≤
      a.ex F G * Real.exp ((aux_sym_9435 (Sum.elim y₀ q) - aux_sym_9435 y₀) * Real.log (Fintype.card M) / G) := by
  classical
  obtain ⟨u₀⟩ := ‹Nonempty U›
  let a₁ := ext a μ φ aux_sym_5829 y₀
  have h₁ : AuxNs1640 a₁ μ (auxDef_10479 a μ φ aux_sym_5829 y₀) := aux_lem_14794 aux_sym_5829 y₀
  have hle : a₁.ex F G ≤ a.ex F G := by
    refine (h₁.aux_sym_4418 ha ?_ fun s => (aux_eq_lem_855 aux_sym_5829 y₀ s).le).aux_lem_7908 F hG
    rintro (v | u)
    exacts [aux_sym_7578 v, hk u]
  let T : Finset a₁.V := univ.map ⟨Sum.inr, Sum.inr_injective⟩
  let c : ∀ v, a₁.X v → M := Sum.rec (fun _ _ => Classical.arbitrary M) fun _ m => m
  have hT : ∀ v ∈ T, ∃ u, v = .inr u := fun v aux_sym_6589 => by
    obtain ⟨u, -, rfl⟩ := mem_map.1 aux_sym_6589
    exact ⟨u, rfl⟩
  have hmem : ∀ u, (.inr u : a₁.V) ∈ T := fun u => mem_map.2 ⟨u, mem_univ u, rfl⟩
  have h_step_2182 : a₁.finsetDef_282 T c := fun x hx u hu v aux_sym_6589 => by
    obtain ⟨s, rfl⟩ := h₁.aux_lem_426 hx
    obtain ⟨u, rfl⟩ := hT u hu
    obtain ⟨v, rfl⟩ := hT v aux_sym_6589
    rfl
  have hrange : Set.range (fun v : T => a₁.y v) = Set.range y₀ := by
    ext p
    refine ⟨?_, fun ⟨u, hu⟩ => ⟨⟨.inr u, hmem u⟩, hu⟩⟩
    rintro ⟨⟨v, aux_sym_6589⟩, rfl⟩
    obtain ⟨u, rfl⟩ := hT v aux_sym_6589
    exact ⟨u, rfl⟩
  have h_step_8397 := aux_sym_10314.exp_log_le_of_finset_lem_3 F a₁ T c h_step_2182 (hmem u₀) q hG
  rw [aux_eq_lem_2359 _ y₀ hrange, aux_eq_lem_2359 _ (Sum.elim y₀ q)
    (by rw [Set.Sum.elim_range, Set.Sum.elim_range, hrange])] at h_step_8397
  have h_step_5657 : (ext a μ φ aux_sym_5829 q).aux_sym_7606 (a₁.aux_sym_5038 (.inr u₀) (c (.inr u₀)) q) := by
    refine (aux_lem_14794 aux_sym_5829 q).aux_sym_4418 (h₁.aux_sym_5038 _ _ q) ?_ fun s =>
      ((aux_eq_lem_855 aux_sym_5829 q s).trans ((aux_eq_lem_10015 _ _ q s).trans (aux_eq_lem_855 aux_sym_5829 y₀ s)).symm).le
    rintro (v | p) s s' h
    exacts [h (.inl (.inl v)) rfl, h (.inr p) rfl]
  exact (h_step_5657.aux_lem_7908 F hG).trans (h_step_8397.trans (mul_le_mul_of_nonneg_right hle (Real.exp_nonneg _)))

section action
variable {Γ I : Type} [Group Γ] [MulAction Γ M]

omit [Fintype M] in
theorem aux_ne_lem_243 {X : Type} (f : I × M → X)
    (hf : ∀ (g : Γ) s s', f s = f s' → f (s.1, g • s.2) = f (s'.1, g • s'.2)) :
    ∃ ρ : Γ →* Equiv.Perm X, (∀ g s, ρ g (f s) = f (s.1, g • s.2)) ∧ ∀ g x, (∀ s, x ≠ f s) → ρ g x = x := by
  classical
  let act : Γ → X → X := fun g x => if h : ∃ s, x = f s then f (h.choose.1, g • h.choose.2) else x
  have h1 : ∀ g s, act g (f s) = f (s.1, g • s.2) := fun g s => by
    have h : ∃ s', f s = f s' := ⟨s, rfl⟩
    exact (dite_eq_left h).trans (hf g _ _ h.choose_spec.symm)
  have h0 : ∀ g x, (∀ s, x ≠ f s) → act g x = x := fun g x hx => dite_eq_right (not_exists.2 hx)
  let : MulAction Γ X :=
    { smul := act
      one_smul := fun x => by
        by_cases hx : ∃ s, x = f s
        · obtain ⟨s, rfl⟩ := hx
          exact (h1 1 s).trans (by rw [one_smul])
        · exact h0 1 x (not_exists.1 hx)
      mul_smul := fun g g' x => by
        change act (g * g') x = act g (act g' x)
        by_cases hx : ∃ s, x = f s
        · obtain ⟨s, rfl⟩ := hx
          rw [h1, h1, h1, mul_smul]
        · rw [h0 g' x (not_exists.1 hx), h0 g x (not_exists.1 hx), h0 _ x (not_exists.1 hx)] }
  exact ⟨MulAction.toPermHom Γ X, h1, h0⟩

theorem AuxNs1640.exp_log_le_lem_81 [MulAction.IsPretransitive Γ M] [Fintype I] {μ : I → ℚ} {φ : I × M → ∀ v, a.X v}
    (ha : AuxNs1640 a (fun s => μ s.1) φ)
    (hφ : ∀ v (g : Γ) s s', φ s v = φ s' v → φ (s.1, g • s.2) v = φ (s'.1, g • s'.2) v)
    (hw : ∀ v (g : Γ) s, a.wt v (φ (s.1, g • s.2) v) = a.wt v (φ s v)) (v₀ : a.V)
    (hk : AuxNs6446 a φ (a.y v₀) Prod.snd) (q : Q → AuxNs119) (hG : 0 < G) :
    a.ex F G * Real.exp ((aux_sym_9435 (Sum.elim a.y q) - aux_sym_9435 a.y) * Real.log (Fintype.card M) / G) ≤
      (ext a (fun s => μ s.1) φ Prod.snd q).ex F G := by
  classical
  rcases isEmpty_or_nonempty I with hI | ⟨⟨i₀⟩⟩
  · rw [ha.aux_eq_zero_lem_1634, zero_mul]
    exact aux_sym_10314.aux_le_lem_863 F G _
  let y₀ : Unit → AuxNs119 := fun _ => a.y v₀
  let a₁ := ext a (fun s => μ s.1) φ Prod.snd y₀
  let φ₁ := auxDef_10479 a (fun s => μ s.1) φ Prod.snd y₀
  have h₁ : AuxNs1640 a₁ (fun s => μ s.1) φ₁ := aux_lem_14794 _ y₀
  have hle : a.ex F G ≤ a₁.ex F G :=
    (ha.aux_sym_4418 h₁ (fun v => (aux_sym_7578 v).ext _ _) fun s => (aux_eq_lem_855 _ y₀ s).ge).aux_lem_7908 F hG
  have hφ₁ : ∀ v (g : Γ) s s', φ₁ s v = φ₁ s' v → φ₁ (s.1, g • s.2) v = φ₁ (s'.1, g • s'.2) v := by
    rintro (v | u) g s s' h
    exacts [hφ v g s s' h, congrArg (g • · : M → M) h]
  choose ρ hρ h_step_39170 using fun v => aux_ne_lem_243 (fun s => φ₁ s v) (hφ₁ v)
  have hT : ∀ g x, a₁.T (fun v => ρ v g (x v)) = a₁.T x := fun g x => by
    rw [h₁, h₁, ← ((Equiv.refl I).prodCongr (MulAction.toPerm g)).sum_comp]
    refine sum_congr rfl fun s _ => congrArg (fun p => @ite ℚ p (Classical.propDecidable p) (μ s.1) 0) (propext ?_)
    exact ⟨fun h => funext fun v => (ρ v g).injective ((congrFun h v).trans (hρ v g s).symm),
      fun h => funext fun v => h ▸ hρ v g s⟩
  have hwt : ∀ v g x, a₁.wt v (ρ v g x) = a₁.wt v x := fun v g x => by
    by_cases hx : ∃ s, x = φ₁ s v
    · obtain ⟨s, rfl⟩ := hx
      rw [hρ]
      rcases v with v | u
      exacts [hw v g s, rfl]
    · rw [h_step_39170 v g x (not_exists.1 hx)]
  have hC := aux_sym_10314.exp_log_le_lem_99 F a₁ ρ hT hwt (.inr ()) (fun m : M => m) (fun g m => hρ (.inr ()) g (i₀, m)) q hG
  have hrange : Set.range a₁.y = Set.range a.y := by
    refine (Set.Sum.elim_range _ _).trans (Set.union_eq_left.2 ?_)
    rintro _ ⟨u, rfl⟩
    exact ⟨v₀, rfl⟩
  rw [aux_eq_lem_2359 a₁.y a.y hrange, aux_eq_lem_2359 (Sum.elim a₁.y q) (Sum.elim a.y q)
    (by rw [Set.Sum.elim_range, Set.Sum.elim_range, hrange])] at hC
  have h_step_5657 : (a₁.aux_sym_5038 (.inr ()) (fun m : M => m) q).aux_sym_7606 (ext a (fun s => μ s.1) φ Prod.snd q) := by
    refine (h₁.aux_sym_5038 _ _ q).aux_sym_4418 (aux_lem_14794 _ q) ?_ fun s =>
      (((aux_eq_lem_10015 _ _ q s).trans (aux_eq_lem_855 _ y₀ s)).trans (aux_eq_lem_855 _ q s).symm).le
    rintro ((v | u) | p)
    exacts [(aux_sym_7578 v).ext _ _, hk.ext _ _, aux_sym_5785 _ q p]
  exact (mul_le_mul_of_nonneg_right hle (Real.exp_nonneg _)).trans (hC.trans (h_step_5657.aux_lem_7908 F hG))

end action
end aux_sym_4249.AuxNs65.AuxNs2244
