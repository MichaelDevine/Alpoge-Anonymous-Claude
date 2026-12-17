module

public import Proofs.Finset.FinsetSumEq23

@[expose] public section

open Finset
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs439
open Flat (aux_sym_9435)
variable {Ω V A C Γ : Type} [Fintype Ω] [Group Γ] [MulAction Γ Ω]

theorem aux_lem_1716 [Nonempty Ω] {σ σ' : Setoid Ω} (hσ : AuxNs2368 Γ σ) (hσ' : AuxNs2368 Γ σ')
    (ht : AuxNs341 Γ σ') (h : σ ≤ σ') :
    ∃ ρ : Setoid Ω, σ ≤ ρ ∧ σ' ⊓ ρ ≤ σ ∧ aux_decl_424 ρ + aux_decl_424 σ' ≤ aux_decl_424 σ := by
  obtain ⟨x₀⟩ : Nonempty Ω := inferInstance
  let π : Quotient σ → Quotient σ' := Quotient.map id h
  have hπ : ∀ (g : Γ) a, π (hσ.aux_decl_290 g a) = hσ'.aux_decl_290 g (π a) := fun g a =>
    Quotient.inductionOn a fun _ => rfl
  have hg : ∀ b : Quotient σ', ∃ g : Γ, hσ'.aux_decl_290 g b = ⟦x₀⟧ := fun b =>
    Quotient.inductionOn b fun x => (ht x x₀).imp fun _ => Quotient.sound
  choose g hg using hg
  let Fib := {a // π a = ⟦x₀⟧}
  let r : Quotient σ → Fib := fun a => ⟨hσ.aux_decl_290 (g (π a)) a, by rw [hπ, hg]⟩
  let f : Ω → Fib := fun x => r ⟦x⟧
  refine ⟨Setoid.ker f, fun x x' hx => congrArg r (Quotient.sound hx), fun x x' hx => ?_, ?_⟩
  · have e := congrArg Subtype.val hx.2
    change hσ.aux_decl_290 (g (π ⟦x⟧)) ⟦x⟧ = hσ.aux_decl_290 (g (π ⟦x'⟧)) ⟦x'⟧ at e
    rw [show π ⟦x⟧ = π ⟦x'⟧ from Quotient.sound hx.1] at e
    exact Quotient.exact ((hσ.aux_decl_290 _).injective e)
  have hb : ∀ b (a : Fib), π (hσ.aux_decl_290 (g b)⁻¹ a) = b := fun b a => by
    rw [hπ, a.2, ← hg b, ← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one,
      Equiv.Perm.one_apply]
  have hinj : Function.Injective fun p : Quotient σ' × Quotient (Setoid.ker f) =>
      hσ.aux_decl_290 (g p.1)⁻¹ (Setoid.kerLift f p.2).1 := by
    rintro ⟨b, a⟩ ⟨b', a'⟩ e
    obtain rfl : b = b' := (hb b _).symm.trans ((congrArg π e).trans (hb b' _))
    exact Prod.ext rfl (Setoid.kerLift_injective f (Subtype.ext ((hσ.aux_decl_290 _).injective e)))
  have hC := Nat.card_le_card_of_injective _ hinj
  rw [Nat.card_prod] at hC
  haveI : Nonempty (Quotient σ') := ⟨⟦x₀⟧⟩
  haveI : Nonempty (Quotient (Setoid.ker f)) := ⟨⟦x₀⟧⟩
  have h1 : (0 : ℝ) < Nat.card (Quotient (Setoid.ker f)) := Nat.cast_pos.2 Nat.card_pos
  have h2 : (0 : ℝ) < Nat.card (Quotient σ') := Nat.cast_pos.2 Nat.card_pos
  rw [aux_decl_424, aux_decl_424, aux_decl_424, ← Real.log_mul h1.ne' h2.ne']
  exact Real.log_le_log (mul_pos h1 h2) (by rw [mul_comm]; exact_mod_cast hC)

omit [Fintype Ω] in
theorem aux_eq_zero_lem_180 [Nonempty Ω] : aux_decl_424 (⊤ : Setoid Ω) = 0 := by
  rw [aux_decl_424, Nat.card_eq_one_iff_unique.2
    ⟨Quotient.subsingleton_iff.2 rfl, ⟨⟦Classical.arbitrary Ω⟧⟩⟩]
  simp

open Pointwise in
theorem eq_of_finset_lem_223 (y : V → AuxNs119) (k : A → AuxNs119) {D : Finset V} {M : Finset A} (hD : D.Nonempty)
    (hM : M.Nonempty) :
    aux_sym_10069 (fun p : V × A => y p.1 + k p.2) (D ×ˢ M) = aux_sym_10069 y D + aux_sym_10069 k M := by
  rw [aux_sym_10069, aux_sym_10069, aux_sym_10069, ← aux_eq_lem_8675 (D.finite_toSet.image y).isBounded (M.finite_toSet.image k).isBounded
    (hD.to_set.image y) (hM.to_set.image k), coe_product, ← Set.image2_add, Set.image2_image_left,
    Set.image2_image_right, ← Set.image_prod]

variable [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A] [Fintype C] [DecidableEq C]

def aux_sym_8607 (s : V → Setoid Ω) (B : Finset V) (σ : Setoid Ω) : V × (A ⊕ C) → Setoid Ω
  | (v, .inl _) => s v
  | (v, .inr _) => if v ∈ B then s v ⊔ σ else ⊤

variable (G : Flat) (w : Ω → ℚ) (y : V → AuxNs119) (k : A ⊕ C → AuxNs119) {s : V → Setoid Ω}
  {B : Finset V}

private theorem aux_le_lem_578 [Nonempty Ω] [Nonempty A] {u : V} (hu : u ∈ B) {σ' : Setoid Ω}
    (hs : AuxNs2368 Γ (s u)) (hσ' : AuxNs2368 Γ σ') (ht : AuxNs341 Γ σ') (h : s u ≤ σ')
    (hnext : ∀ v ∈ B, s v ≤ s u ∨ σ' ≤ s v) :
    auxDef_3963 G w (fun p => y p.1 + k p.2) (aux_sym_8607 s B (s u)) + (aux_sym_9435 k - aux_sym_9435 (k ∘ .inl)) * aux_decl_424 σ' ≤
      auxDef_3963 G w (fun p => y p.1 + k p.2) (aux_sym_8607 s B σ') + (aux_sym_9435 k - aux_sym_9435 (k ∘ .inl)) * aux_decl_424 (s u) := by
  classical
  haveI : Nonempty V := ⟨u⟩
  obtain ⟨ρ, h_step_3054, hρ, h_step_4828⟩ := aux_lem_1716 hs hσ' ht h
  let D := B.filter fun v => s v ≤ s u
  let M : Finset (A ⊕ C) := univ.image Sum.inl
  have h_step_51465 : u ∈ D := mem_filter.2 ⟨hu, le_rfl⟩
  have hM : M.Nonempty := univ_nonempty.image _
  have hle : ∀ p ∈ D ×ˢ M, aux_sym_8607 s B σ' p ≤ ρ := by
    simp only [M, mem_product, mem_image]
    rintro ⟨v, c⟩ ⟨aux_sym_6589, a, -, rfl⟩
    exact (mem_filter.1 aux_sym_6589).2.trans h_step_3054
  have tell := le_of_finset_lem_83 G w (fun p => y p.1 + k p.2)
    ⟨(u, hM.choose), mem_product.2 ⟨h_step_51465, hM.choose_spec⟩⟩ hle (D ×ˢ univ)
  rw [union_eq_left.2 (product_subset_product_right (subset_univ _)), eq_of_finset_lem_223 y k ⟨u, h_step_51465⟩
    univ_nonempty, eq_of_finset_lem_223 y k ⟨u, h_step_51465⟩ hM] at tell
  have e1 : aux_sym_10069 k univ = aux_sym_9435 k := by rw [aux_eq_lem_11216, aux_sym_10069, coe_univ, Set.image_univ]
  have e2 : aux_sym_10069 k M = aux_sym_9435 (k ∘ (Sum.inl : A → A ⊕ C)) := by
    show aux_sym_10069 k (univ.image Sum.inl) = _
    rw [aux_eq_lem_11216, aux_sym_10069, coe_image, coe_univ, Set.image_image, Set.image_univ]; try rfl
  have hc : aux_sym_9435 (k ∘ (Sum.inl : A → A ⊕ C)) ≤ aux_sym_9435 k :=
    le_of_convex_lem_2 _ _ fun a => subset_convexHull ℝ _ ⟨_, rfl⟩
  have hk : ∀ p : V × (A ⊕ C), aux_sym_9594 (aux_sym_8607 s B σ') (D ×ˢ univ) ρ p ≤ aux_sym_8607 s B (s u) p := by
    rintro ⟨v, c | c⟩
    · exact le_of_finset_lem_144 _ _ _ _
    by_cases aux_sym_6589 : v ∈ B
    swap
    · simp [aux_sym_8607, aux_sym_6589]
    by_cases hvu : s v ≤ s u
    · simpa [aux_sym_9594, D, aux_sym_8607, aux_sym_6589, hvu, sup_eq_right.2 (hvu.trans h)] using hρ
    have h' := (hnext v aux_sym_6589).resolve_left hvu
    simp [aux_sym_9594, D, aux_sym_8607, aux_sym_6589, hvu, sup_eq_left.2 h', sup_eq_left.2 (h.trans h')]
  have anti := aux_le_lem_9215 G w (fun p => y p.1 + k p.2) hk
  have hcb := mul_le_mul_of_nonneg_left h_step_4828 (sub_nonneg.2 hc)
  rw [e1, e2] at tell
  linarith

theorem aux_le_lem_9820 [Nonempty Ω] [Nonempty A] (hs : ∀ v, AuxNs2368 Γ (s v)) (ht : ∀ v ∈ B, AuxNs341 Γ (s v))
    (ξ : V → ℝ) (hξ : ∀ v ∈ B, ∀ v' ∈ B, ξ v ≤ ξ v' → s v ≤ s v') {u : V} (hu : u ∈ B) :
    auxDef_3963 G w (fun p => y p.1 + k p.2) (aux_sym_8607 s B (s u)) ≤
      auxDef_3963 G w (fun p => y p.1 + k p.2) (aux_sym_8607 s B ⊤) + (aux_sym_9435 k - aux_sym_9435 (k ∘ .inl)) * aux_decl_424 (s u) := by
  classical
  induction hn : (B.filter fun v => ¬ s v ≤ s u).card using Nat.strong_induction_on
    generalizing u with
  | _ n ih =>
    rcases (B.filter fun v => ¬ s v ≤ s u).eq_empty_or_nonempty with hE | hE
    · have := aux_le_lem_578 G w y k hu (hs u) aux_lem_6078 ((ht u hu).mono le_top) le_top fun v aux_sym_6589 =>
        .inl (not_not.1 (filter_eq_empty_iff.1 hE aux_sym_6589))
      rw [aux_eq_zero_lem_180] at this
      linarith
    obtain ⟨u', h_step_48121, aux_sym_2099⟩ := exists_min_image _ ξ hE
    obtain ⟨h_step_27455, hu'⟩ := mem_filter.1 h_step_48121
    have hle : s u ≤ s u' := (le_total (ξ u) (ξ u')).elim (hξ u hu u' h_step_27455) fun h' =>
      absurd (hξ u' h_step_27455 u hu h') hu'
    have hlt : (B.filter fun v => ¬ s v ≤ s u').card < n := hn ▸ card_lt_card
      ⟨fun v aux_sym_6589 => mem_filter.2 ⟨(mem_filter.1 aux_sym_6589).1, fun h' => (mem_filter.1 aux_sym_6589).2 (h'.trans hle)⟩,
        fun h' => (mem_filter.1 (h' h_step_48121)).2 le_rfl⟩
    have ih' := ih _ hlt (u := u') h_step_27455 rfl
    have step := aux_le_lem_578 G w y k hu (hs u) (hs u') (ht u' h_step_27455) hle fun v aux_sym_6589 => by
      by_cases hc : s v ≤ s u
      · exact .inl hc
      · exact .inr (hξ u' h_step_27455 v aux_sym_6589 (aux_sym_2099 v (mem_filter.2 ⟨aux_sym_6589, hc⟩)))
    linarith

end aux_sym_4249.AuxNs65.AuxNs439
