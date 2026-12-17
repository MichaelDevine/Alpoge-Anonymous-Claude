module

public import Proofs.Finset.FinsetSumEq3

@[expose] public section

open Finset
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs439
open Flat (aux_sym_9435)
variable {Ω V A C Γ : Type} [Fintype Ω] [Group Γ] [MulAction Γ Ω]

theorem aux_lem_1716 [Nonempty Ω] {σ σ' : Setoid Ω} (hσ : AuxNs2368 Γ σ) (hσ' : AuxNs2368 Γ σ') (ht : AuxNs341 Γ σ')
    (h : σ ≤ σ') : ∃ ρ : Setoid Ω, σ ≤ ρ ∧ σ' ⊓ ρ ≤ σ ∧ aux_decl_424 ρ + aux_decl_424 σ' ≤ aux_decl_424 σ := by
  obtain ⟨x₀⟩ := ‹Nonempty Ω›
  let π : Quotient σ → Quotient σ' := Quotient.map id h
  have hπ : ∀ g a, π (hσ.aux_decl_290 g a) = hσ'.aux_decl_290 g (π a) := fun g a => Quotient.inductionOn a fun _ => rfl
  have aux_sym_4717 : ∀ b : Quotient σ', ∃ g, hσ'.aux_decl_290 g b = Quotient.mk σ' x₀ := fun b =>
    Quotient.inductionOn b fun x => (ht x x₀).imp fun _ hg => Quotient.sound hg
  choose g hg using aux_sym_4717
  let Fib := {a : Quotient σ // π a = Quotient.mk σ' x₀}
  let r : Quotient σ → Fib := fun a => ⟨hσ.aux_decl_290 (g (π a)) a, by rw [hπ, hg]⟩
  let back : Quotient σ' × Fib → Quotient σ := fun p => hσ.aux_decl_290 (g p.1)⁻¹ p.2
  have h_step_14939 : ∀ p, π (back p) = p.1 := fun p => by
    rw [hπ, p.2.2, ← hg p.1, map_inv, Equiv.Perm.coe_inv, Equiv.symm_apply_apply]
  have hinj : Function.Injective back := fun p p' hp => by
    have h1 : p.1 = p'.1 := by rw [← h_step_14939 p, hp, h_step_14939]
    refine Prod.ext h1 (Subtype.ext ((hσ.aux_decl_290 (g p.1)⁻¹).injective ?_))
    simpa only [back, h1] using hp
  refine ⟨Setoid.ker fun x => r (Quotient.mk σ x), fun x x' hx => ?_, fun x x' hx => ?_, ?_⟩
  · exact congrArg r (Quotient.sound hx)
  · have h1 : π (Quotient.mk σ x) = π (Quotient.mk σ x') := Quotient.sound hx.1
    have h2 := congrArg Subtype.val (Setoid.ker_def.1 hx.2)
    simp only [r, h1, Equiv.apply_eq_iff_eq] at h2
    exact Quotient.exact h2
  · have h1 := Nat.card_le_card_of_injective _ hinj
    have h2 := Nat.card_le_card_of_injective _ (Setoid.kerLift_injective fun x => r (Quotient.mk σ x))
    have pos : ∀ s : Setoid Ω, 0 < Nat.card (Quotient s) := fun s =>
      have : Nonempty (Quotient s) := ⟨Quotient.mk s x₀⟩
      Nat.card_pos
    rw [Nat.card_prod] at h1
    rw [aux_decl_424, aux_decl_424, aux_decl_424, ← Real.log_mul (by exact_mod_cast (pos _).ne') (by exact_mod_cast (pos _).ne')]
    refine Real.log_le_log (by exact_mod_cast Nat.mul_pos (pos _) (pos _)) ?_
    exact_mod_cast (Nat.mul_le_mul_right _ h2).trans (by rwa [mul_comm])

omit [Fintype Ω] in
theorem aux_eq_zero_lem_180 [Nonempty Ω] : aux_decl_424 (⊤ : Setoid Ω) = 0 := by
  have : Subsingleton (Quotient (⊤ : Setoid Ω)) :=
    ⟨fun a b => Quotient.inductionOn₂ a b fun _ _ => Quotient.sound trivial⟩
  have : Nonempty (Quotient (⊤ : Setoid Ω)) := ⟨Quotient.mk _ (Classical.arbitrary Ω)⟩
  rw [aux_decl_424, Nat.card_unique, Nat.cast_one, Real.log_one]

open Pointwise in
theorem eq_of_finset_lem_223 (y : V → AuxNs119) (k : A → AuxNs119) {D : Finset V} {M : Finset A} (hD : D.Nonempty) (hM : M.Nonempty) :
    aux_sym_10069 (fun p : V × A => y p.1 + k p.2) (D ×ˢ M) = aux_sym_10069 y D + aux_sym_10069 k M := by
  rw [aux_sym_10069, aux_sym_10069, aux_sym_10069, ← aux_eq_lem_8675 (D.finite_toSet.image y).isBounded (M.finite_toSet.image k).isBounded
    (hD.to_set.image y) (hM.to_set.image k), coe_product, ← Set.image2_add, Set.image2_image_left,
    Set.image2_image_right, ← Set.image_prod]

variable [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A] [Fintype C] [DecidableEq C]

def aux_sym_8607 (s : V → Setoid Ω) (B : Finset V) (σ : Setoid Ω) : V × (A ⊕ C) → Setoid Ω
  | (v, .inl _) => s v
  | (v, .inr _) => if v ∈ B then s v ⊔ σ else ⊤

variable (G : Flat) (w : Ω → ℚ) (y : V → AuxNs119) (k : A ⊕ C → AuxNs119) {s : V → Setoid Ω} {B : Finset V}

omit [DecidableEq A] [DecidableEq C] in
theorem aux_le_lem_4509 : aux_sym_9435 (k ∘ .inl) ≤ aux_sym_9435 k :=
  le_of_convex_lem_2 _ _ fun a => subset_convexHull ℝ _ ⟨.inl a, rfl⟩

private theorem aux_le_lem_578 [Nonempty Ω] [Nonempty A] {u : V} (hu : u ∈ B) {σ' : Setoid Ω} (hs : AuxNs2368 Γ (s u))
    (hσ' : AuxNs2368 Γ σ') (ht : AuxNs341 Γ σ') (h : s u ≤ σ') (hnext : ∀ v ∈ B, s v ≤ s u ∨ σ' ≤ s v) :
    auxDef_3963 G w (fun p => y p.1 + k p.2) (aux_sym_8607 s B (s u)) + (aux_sym_9435 k - aux_sym_9435 (k ∘ .inl)) * aux_decl_424 σ' ≤
      auxDef_3963 G w (fun p => y p.1 + k p.2) (aux_sym_8607 s B σ') + (aux_sym_9435 k - aux_sym_9435 (k ∘ .inl)) * aux_decl_424 (s u) := by
  classical
  obtain ⟨ρ, hρ, h_step_39170, h_step_4828⟩ := aux_lem_1716 hs hσ' ht h
  let D := B.filter fun v => s v ≤ s u
  have hD : D.Nonempty := ⟨u, mem_filter.2 ⟨hu, le_rfl⟩⟩
  let aux_sym_6542 : Finset (A ⊕ C) := univ.map Function.Embedding.inl
  have aux_sym_6193 : aux_sym_6542.Nonempty := univ_nonempty.map
  have tell := le_of_finset_lem_83 G w (fun p => y p.1 + k p.2) (κ := aux_sym_8607 s B σ') (σ := ρ) (hD.product aux_sym_6193)
    (fun p hp => ?_) (D ×ˢ univ)
  · have hvol : aux_sym_10069 k aux_sym_6542 = aux_sym_9435 (k ∘ .inl) := by
      rw [aux_eq_lem_11216, aux_sym_10069, Set.range_comp]
      simp [aux_sym_6542]
    have h_step_17524 : aux_sym_10069 k univ = aux_sym_9435 k := by rw [aux_eq_lem_11216, aux_sym_10069, coe_univ, Set.image_univ]
    rw [union_eq_left.2 (product_subset_product_right (subset_univ _)), eq_of_finset_lem_223 y k hD aux_sym_6193,
      eq_of_finset_lem_223 y k hD (aux_sym_6193.mono (subset_univ _)), hvol, h_step_17524] at tell
    have : Nonempty (V × (A ⊕ C)) := ⟨(u, .inl (Classical.arbitrary A))⟩
    have aux_sym_6007 := aux_le_lem_9215 G w (fun p => y p.1 + k p.2) (κ := aux_sym_9594 (aux_sym_8607 s B σ') (D ×ˢ univ) ρ)
      (κ' := aux_sym_8607 s B (s u)) ?_
    · nlinarith [mul_le_mul_of_nonneg_left h_step_4828 (sub_nonneg.2 (aux_le_lem_4509 k))]
    rintro ⟨v, a | c⟩
    · exact le_of_finset_lem_144 ..
    by_cases aux_sym_6589 : v ∈ B
    · by_cases hvu : s v ≤ s u
      · rw [eq_of_finset_lem_224 _ _ (by simp [D, aux_sym_6589, hvu])]
        simp only [aux_sym_8607, aux_sym_6589, ite_true, sup_eq_right.2 hvu, sup_eq_right.2 (hvu.trans h)]
        exact h_step_39170
      · refine (le_of_finset_lem_144 ..).trans ?_
        simp only [aux_sym_8607, aux_sym_6589, ite_true, sup_eq_left.2 ((hnext v aux_sym_6589).resolve_left hvu)]
        exact le_sup_left
    · simp [aux_sym_8607, aux_sym_6589]
  · obtain ⟨hp1, hp2⟩ := mem_product.1 hp
    obtain ⟨a, -, ha⟩ := mem_map.1 hp2
    rw [show p = (p.1, .inl a) from Prod.ext rfl ha.symm]
    exact (mem_filter.1 hp1).2.trans hρ

theorem aux_le_lem_9820 [Nonempty Ω] [Nonempty A] (hs : ∀ v, AuxNs2368 Γ (s v)) (ht : ∀ v ∈ B, AuxNs341 Γ (s v)) (ξ : V → ℝ)
    (hξ : ∀ v ∈ B, ∀ v' ∈ B, ξ v ≤ ξ v' → s v ≤ s v') {u : V} (hu : u ∈ B) :
    auxDef_3963 G w (fun p => y p.1 + k p.2) (aux_sym_8607 s B (s u)) ≤
      auxDef_3963 G w (fun p => y p.1 + k p.2) (aux_sym_8607 s B ⊤) + (aux_sym_9435 k - aux_sym_9435 (k ∘ .inl)) * aux_decl_424 (s u) := by
  classical
  induction hn : #(B.filter fun v => ¬s v ≤ s u) using Nat.strong_induction_on generalizing u with | _ n ih => ?_
  rcases (B.filter fun v => ¬s v ≤ s u).eq_empty_or_nonempty with h0 | aux_sym_8036
  · have step := aux_le_lem_578 G w y k hu (hs u) aux_lem_6078 ((ht u hu).mono le_top) le_top
      fun v aux_sym_6589 => .inl (by simpa using filter_eq_empty_iff.1 h0 aux_sym_6589)
    rwa [aux_eq_zero_lem_180, mul_zero, add_zero] at step
  · obtain ⟨u', hu', aux_sym_2099⟩ := exists_min_image _ ξ aux_sym_8036
    obtain ⟨hB, hu'u⟩ := mem_filter.1 hu'
    have huu' : s u ≤ s u' := (le_total (ξ u) (ξ u')).elim (hξ u hu u' hB) fun h => absurd (hξ u' hB u hu h) hu'u
    have step := aux_le_lem_578 G w y k hu (hs u) (hs u') (ht u' hB) huu' fun v aux_sym_6589 =>
      (em (s v ≤ s u)).imp_right fun h => hξ u' hB v aux_sym_6589 (aux_sym_2099 v (mem_filter.2 ⟨aux_sym_6589, h⟩))
    have hlt : #(B.filter fun v => ¬s v ≤ s u') < n := by
      rw [← hn]
      refine card_lt_card ⟨monotone_filter_right _ fun v _ h h' => h (h'.trans huu'), fun h => ?_⟩
      exact (mem_filter.1 (h hu')).2 le_rfl
    linarith [ih _ hlt hB rfl]

end aux_sym_4249.AuxNs65.AuxNs439
