module

public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs36CombinatoricsGraphEq

@[expose] public section

open Finset
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CombinatoricsGraphNs36
open Flat (PolynomialRingsNs1990)
variable {Ω V A C Γ : Type} [Fintype Ω] [Group Γ] [MulAction Γ Ω]

theorem combinatorics_graph_le_lem_132 [Nonempty Ω] {σ σ' : Setoid Ω} (hσ : CombinatoricsGraphNs352 Γ σ) (hσ' : CombinatoricsGraphNs352 Γ σ') (ht : CombinatoricsGraphNs28 Γ σ')
    (h : σ ≤ σ') : ∃ ρ : Setoid Ω, σ ≤ ρ ∧ σ' ⊓ ρ ≤ σ ∧ core_arithmetic_prop_lem_58 ρ + core_arithmetic_prop_lem_58 σ' ≤ core_arithmetic_prop_lem_58 σ := by
  obtain ⟨x₀⟩ := ‹Nonempty Ω›
  let π : Quotient σ → Quotient σ' := Quotient.map id h
  have hπ : ∀ g a, π (hσ.combinatoricsGraphDef_24 g a) = hσ'.combinatoricsGraphDef_24 g (π a) := fun g a => Quotient.inductionOn a fun _ => rfl
  have matrix_linear_mem_of_ideal_lem_42 : ∀ b : Quotient σ', ∃ g, hσ'.combinatoricsGraphDef_24 g b = Quotient.mk σ' x₀ := fun b =>
    Quotient.inductionOn b fun x => (ht x x₀).imp fun _ hg => Quotient.sound hg
  choose g hg using matrix_linear_mem_of_ideal_lem_42
  let Fib := {a : Quotient σ // π a = Quotient.mk σ' x₀}
  let r : Quotient σ → Fib := fun a => ⟨hσ.combinatoricsGraphDef_24 (g (π a)) a, by rw [hπ, hg]⟩
  let back : Quotient σ' × Fib → Quotient σ := fun p => hσ.combinatoricsGraphDef_24 (g p.1)⁻¹ p.2
  have h_step_hyp_16948 : ∀ p, π (back p) = p.1 := fun p => by
    rw [hπ, p.2.2, ← hg p.1, map_inv, Equiv.Perm.coe_inv, Equiv.symm_apply_apply]
  have hinj : Function.Injective back := fun p p' hp => by
    have h1 : p.1 = p'.1 := by rw [← h_step_hyp_16948 p, hp, h_step_hyp_16948]
    refine Prod.ext h1 (Subtype.ext ((hσ.combinatoricsGraphDef_24 (g p.1)⁻¹).injective ?_))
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
    rw [core_arithmetic_prop_lem_58, core_arithmetic_prop_lem_58, core_arithmetic_prop_lem_58, ← Real.log_mul (by exact_mod_cast (pos _).ne') (by exact_mod_cast (pos _).ne')]
    refine Real.log_le_log (by exact_mod_cast Nat.mul_pos (pos _) (pos _)) ?_
    exact_mod_cast (Nat.mul_le_mul_right _ h2).trans (by rwa [mul_comm])

omit [Fintype Ω] in
theorem combinatorics_graph_eq_zero_lem_54 [Nonempty Ω] : core_arithmetic_prop_lem_58 (⊤ : Setoid Ω) = 0 := by
  have : Subsingleton (Quotient (⊤ : Setoid Ω)) :=
    ⟨fun a b => Quotient.inductionOn₂ a b fun _ _ => Quotient.sound trivial⟩
  have : Nonempty (Quotient (⊤ : Setoid Ω)) := ⟨Quotient.mk _ (Classical.arbitrary Ω)⟩
  rw [core_arithmetic_prop_lem_58, Nat.card_unique, Nat.cast_one, Real.log_one]

open Pointwise in
theorem combinatorics_graph_eq_lem_3224 (y : V → EuclideanPlaneR2) (k : A → EuclideanPlaneR2) {D : Finset V} {M : Finset A} (hD : D.Nonempty) (hM : M.Nonempty) :
    convex_measure_eq_lem_7024 (fun p : V × A => y p.1 + k p.2) (D ×ˢ M) = convex_measure_eq_lem_7024 y D + convex_measure_eq_lem_7024 k M := by
  rw [convex_measure_eq_lem_7024, convex_measure_eq_lem_7024, convex_measure_eq_lem_7024, ← convex_measure_eq_lem_3910 (D.finite_toSet.image y).isBounded (M.finite_toSet.image k).isBounded
    (hD.to_set.image y) (hM.to_set.image k), coe_product, ← Set.image2_add, Set.image2_image_left,
    Set.image2_image_right, ← Set.image_prod]

variable [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A] [Fintype C] [DecidableEq C]

def log_exp_le_of_norm_lem_12 (s : V → Setoid Ω) (B : Finset V) (σ : Setoid Ω) : V × (A ⊕ C) → Setoid Ω
  | (v, .inl _) => s v
  | (v, .inr _) => if v ∈ B then s v ⊔ σ else ⊤

variable (G : Flat) (w : Ω → ℚ) (y : V → EuclideanPlaneR2) (k : A ⊕ C → EuclideanPlaneR2) {s : V → Setoid Ω} {B : Finset V}

omit [DecidableEq A] [DecidableEq C] in
theorem combinatorics_graph_le_lem_1298 : PolynomialRingsNs1990 (k ∘ .inl) ≤ PolynomialRingsNs1990 k :=
  convex_measure_le_lem_1976 _ _ fun a => subset_convexHull ℝ _ ⟨.inl a, rfl⟩

private theorem combinatorics_graph_le_lem_154 [Nonempty Ω] [Nonempty A] {u : V} (hu : u ∈ B) {σ' : Setoid Ω} (hs : CombinatoricsGraphNs352 Γ (s u))
    (hσ' : CombinatoricsGraphNs352 Γ σ') (ht : CombinatoricsGraphNs28 Γ σ') (h : s u ≤ σ') (hnext : ∀ v ∈ B, s v ≤ s u ∨ σ' ≤ s v) :
    coreArithmeticDef_842 G w (fun p => y p.1 + k p.2) (log_exp_le_of_norm_lem_12 s B (s u)) + (PolynomialRingsNs1990 k - PolynomialRingsNs1990 (k ∘ .inl)) * core_arithmetic_prop_lem_58 σ' ≤
      coreArithmeticDef_842 G w (fun p => y p.1 + k p.2) (log_exp_le_of_norm_lem_12 s B σ') + (PolynomialRingsNs1990 k - PolynomialRingsNs1990 (k ∘ .inl)) * core_arithmetic_prop_lem_58 (s u) := by
  classical
  obtain ⟨ρ, hρ, h_le_hyp_10960, h_lt_hyp_186⟩ := combinatorics_graph_le_lem_132 hs hσ' ht h
  let D := B.filter fun v => s v ≤ s u
  have hD : D.Nonempty := ⟨u, mem_filter.2 ⟨hu, le_rfl⟩⟩
  let core_arithmetic_eq_lem_15082 : Finset (A ⊕ C) := univ.map Function.Embedding.inl
  have tensorLiouvilleDef_128 : core_arithmetic_eq_lem_15082.Nonempty := univ_nonempty.map
  have tell := combinatorics_graph_le_lem_1806 G w (fun p => y p.1 + k p.2) (κ := log_exp_le_of_norm_lem_12 s B σ') (σ := ρ) (hD.product tensorLiouvilleDef_128)
    (fun p hp => ?_) (D ×ˢ univ)
  · have hvol : convex_measure_eq_lem_7024 k core_arithmetic_eq_lem_15082 = PolynomialRingsNs1990 (k ∘ .inl) := by
      rw [convex_measure_eq_lem_5086, convex_measure_eq_lem_7024, Set.range_comp]
      simp [core_arithmetic_eq_lem_15082]
    have h_step_hyp_19796 : convex_measure_eq_lem_7024 k univ = PolynomialRingsNs1990 k := by rw [convex_measure_eq_lem_5086, convex_measure_eq_lem_7024, coe_univ, Set.image_univ]
    rw [union_eq_left.2 (product_subset_product_right (subset_univ _)), combinatorics_graph_eq_lem_3224 y k hD tensorLiouvilleDef_128,
      combinatorics_graph_eq_lem_3224 y k hD (tensorLiouvilleDef_128.mono (subset_univ _)), hvol, h_step_hyp_19796] at tell
    have : Nonempty (V × (A ⊕ C)) := ⟨(u, .inl (Classical.arbitrary A))⟩
    have core_arithmetic_eq_lem_13762 := core_arithmetic_le_lem_5846 G w (fun p => y p.1 + k p.2) (κ := combinatorics_graph_le_lem_2692 (log_exp_le_of_norm_lem_12 s B σ') (D ×ˢ univ) ρ)
      (κ' := log_exp_le_of_norm_lem_12 s B (s u)) ?_
    · nlinarith [mul_le_mul_of_nonneg_left h_lt_hyp_186 (sub_nonneg.2 (combinatorics_graph_le_lem_1298 k))]
    rintro ⟨v, a | c⟩
    · exact core_arithmetic_le_lem_6464 ..
    by_cases core_arithmetic_eq_lem_15176 : v ∈ B
    · by_cases hvu : s v ≤ s u
      · rw [core_arithmetic_eq_lem_13632 _ _ (by simp [D, core_arithmetic_eq_lem_15176, hvu])]
        simp only [log_exp_le_of_norm_lem_12, core_arithmetic_eq_lem_15176, ite_true, sup_eq_right.2 hvu, sup_eq_right.2 (hvu.trans h)]
        exact h_le_hyp_10960
      · refine (core_arithmetic_le_lem_6464 ..).trans ?_
        simp only [log_exp_le_of_norm_lem_12, core_arithmetic_eq_lem_15176, ite_true, sup_eq_left.2 ((hnext v core_arithmetic_eq_lem_15176).resolve_left hvu)]
        exact le_sup_left
    · simp [log_exp_le_of_norm_lem_12, core_arithmetic_eq_lem_15176]
  · obtain ⟨hp1, hp2⟩ := mem_product.1 hp
    obtain ⟨a, -, ha⟩ := mem_map.1 hp2
    rw [show p = (p.1, .inl a) from Prod.ext rfl ha.symm]
    exact (mem_filter.1 hp1).2.trans hρ

theorem combinatorics_graph_le_lem_2900 [Nonempty Ω] [Nonempty A] (hs : ∀ v, CombinatoricsGraphNs352 Γ (s v)) (ht : ∀ v ∈ B, CombinatoricsGraphNs28 Γ (s v)) (ξ : V → ℝ)
    (hξ : ∀ v ∈ B, ∀ v' ∈ B, ξ v ≤ ξ v' → s v ≤ s v') {u : V} (hu : u ∈ B) :
    coreArithmeticDef_842 G w (fun p => y p.1 + k p.2) (log_exp_le_of_norm_lem_12 s B (s u)) ≤
      coreArithmeticDef_842 G w (fun p => y p.1 + k p.2) (log_exp_le_of_norm_lem_12 s B ⊤) + (PolynomialRingsNs1990 k - PolynomialRingsNs1990 (k ∘ .inl)) * core_arithmetic_prop_lem_58 (s u) := by
  classical
  induction hn : #(B.filter fun v => ¬s v ≤ s u) using Nat.strong_induction_on generalizing u with | _ n ih => ?_
  rcases (B.filter fun v => ¬s v ≤ s u).eq_empty_or_nonempty with h0 | coeff_ne_zero_of_val_lem
  · have step := combinatorics_graph_le_lem_154 G w y k hu (hs u) combinatorics_graph_eq_lem_1028 ((ht u hu).mono le_top) le_top
      fun v core_arithmetic_eq_lem_15176 => .inl (by simpa using filter_eq_empty_iff.1 h0 core_arithmetic_eq_lem_15176)
    rwa [combinatorics_graph_eq_zero_lem_54, mul_zero, add_zero] at step
  · obtain ⟨u', hu', artin_galois_exists_of_submodule_matrix_lem⟩ := exists_min_image _ ξ coeff_ne_zero_of_val_lem
    obtain ⟨hB, hu'u⟩ := mem_filter.1 hu'
    have huu' : s u ≤ s u' := (le_total (ξ u) (ξ u')).elim (hξ u hu u' hB) fun h => absurd (hξ u' hB u hu h) hu'u
    have step := combinatorics_graph_le_lem_154 G w y k hu (hs u) (hs u') (ht u' hB) huu' fun v core_arithmetic_eq_lem_15176 =>
      (em (s v ≤ s u)).imp_right fun h => hξ u' hB v core_arithmetic_eq_lem_15176 (artin_galois_exists_of_submodule_matrix_lem v (mem_filter.2 ⟨core_arithmetic_eq_lem_15176, h⟩))
    have hlt : #(B.filter fun v => ¬s v ≤ s u') < n := by
      rw [← hn]
      refine card_lt_card ⟨monotone_filter_right _ fun v _ h h' => h (h'.trans huu'), fun h => ?_⟩
      exact (mem_filter.1 (h hu')).2 le_rfl
    linarith [ih _ hlt hB rfl]

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CombinatoricsGraphNs36
