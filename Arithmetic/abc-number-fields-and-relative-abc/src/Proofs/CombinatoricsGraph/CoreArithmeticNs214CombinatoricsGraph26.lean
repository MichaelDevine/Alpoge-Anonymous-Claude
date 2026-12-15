module

public import Proofs.CombinatoricsGraph.CoreArithmeticNs214Mono

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs214
open Finset CombinatoricsGraphNs1028 Classical
open TensorSpectrum (BitHypercube)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

def combinatoricsGraphDef_26 (G₁ G : Type) [Fintype G₁] [Fintype G] (q : Option (G₁ ⊕ G)) : ℕ :=
  q.elim (card G₁ * card G) (Sum.elim (fun _ => card G) fun _ => card G₁)
abbrev MatrixLinearNs1698 (G₁ G : Type) [Fintype G₁] [Fintype G] := Σ q, Fin (combinatoricsGraphDef_26 G₁ G q)

namespace WalshCayleyExpander
variable {H D G₁ G : Type} [Fintype H] [Fintype D] [Fintype G₁] [Fintype G]

theorem finish [Nonempty G₁] [Nonempty G] (port : D × Bool ↪ H) (g : G₁ ⊕ G → Equiv.Perm H) (c : ℕ) :
    ∃ c', ∀ (𝒜 : CoreArithmeticNs3622) (X X' R Λ : Type) [Fintype X] [Fintype X'] [Fintype R] [Fintype Λ]
    (π' : D → Equiv.Perm X') (ε : X' × H ≃ X) (convexMeasureDef_462 : R → Option (ℕ × Bool)) (V : (R → F) → (𝒜.MatrixLinearNs1324 → 𝒜.W) → ConvexMeasureNs1494)
    (ne : D → X' → (R → F) → ℕ) (ce : D → Bool → Fin 𝒜.z → Λ) (be : X' → (R → F) → H × (G₁ ⊕ G) → ℕ)
    (mvpolyPolyDef_574 : H → (H × (G₁ ⊕ G)) × Fin 𝒜.z → Λ) (K N coreArithmeticDef_382 : ℕ) (Ψ : ℝ), CoreArithmeticLawsNs 𝒜.P 𝒜.k 𝒜.f convexMeasureDef_462 V →
    (∀ k o, CoreArithmeticNs1426 𝒜.Γ c (ne k o)) → (∀ o p, CoreArithmeticNs1426 𝒜.Γ c (be o · p)) →
    AbelianHeightsNs16 𝒜 c N (CoreArithmeticNs3170 𝒜.σ₁ convexMeasureDef_462) V (fun ω (a : X → Λ → 𝒜.W) => propIndicator ((∀ k o (j : Fin 𝒜.z), j < ne k o ω →
      a (ε (o, port (k, false))) (ce k false j) = a (ε (π' k o, port (k, true))) (ce k true j)) ∧
      ∀ o, PolynomialRingsNs712 (combinatoricsGraphDef_280 g) (be o ω) fun v s => a (ε (o, v)) (mvpolyPolyDef_574 v s))) →
    (∀ k o ω, ne k o ω ≤ K) → (∀ o ω p, be o ω p ≤ K) → c' * (K + 1) < 𝒜.z →
    (∀ ω, CoreArithmeticNs3170 𝒜.σ₁ convexMeasureDef_462 ω → ∑ k, ∑ o, ne k o ω + ∑ o, ∑ p, be o ω p ≤ coreArithmeticDef_382) →
    (∀ ω, CoreArithmeticNs3170 𝒜.σ₁ convexMeasureDef_462 ω → ((∑ k, ∑ o, ne k o ω ^ 2 + ∑ o, (card G₁ * ∑ u, ∑ i, be o ω (u, .inl i) ^ 2 +
      card G * ∑ u, ∑ i, be o ω (u, .inr i) ^ 2) : ℕ) : ℝ) ≤ Ψ) →
    ∃ (pm : MatrixLinearNs1698 G₁ G → H → Equiv.Perm X') (h_step_hyp_14056 : MatrixLinearNs1698 G₁ G → Equiv.Perm H),
      (∀ k u, pm k u = 1 ∨ ∃ i, pm k u = π' i) ∧
      CombinatoricsGraphNs734 𝒜 c' (card R) (N + 6 * coreArithmeticDef_382) (combinatorics_graph_eq_lem_5482 fun k => mvpolyPolySumDef_28 ε (pm k) (h_step_hyp_14056 k)) (c' * (K + 1))
        (2 * (Ψ / (card G₁ * card G)) + c' * card X) := by
  obtain ⟨c', hn⟩ := norm (Option (G₁ ⊕ G)) Unit (combinatoricsGraphDef_26 G₁ G)
    (by rintro (_ | _ | _) <;> simp [combinatoricsGraphDef_26, Fintype.card_pos]) c one_pos
  refine ⟨c', fun 𝒜 X X' R Λ _ _ _ _ π' ε convexMeasureDef_462 V ne ce be mvpolyPolyDef_574 K N coreArithmeticDef_382 Ψ hR matrix_linear_le_lem_2040 polynomial_rings_le_lem_1078 h mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 hz hW hΨ => ?_⟩
  have hi : Function.Injective fun k => port (k, false) := fun a b h => by simpa using h
  let fl : Equiv.Perm H := Equiv.Perm.viaEmbedding ((Equiv.refl D).prodCongr (Equiv.swap false true)) port
  let pm : H → Equiv.Perm X' := Function.extend (fun k => port (k, false)) π' 1
  let mid : (D → ℕ) → H → AbelianHeightsNs314 𝒜.z Λ := fun s u => Function.extend (fun k => port (k, false))
    (fun k => (s k, (false, true), ce k))
    (fun u => (0, (false, true), fun _ j => mvpolyPolyDef_574 u ((u, .inl (Classical.arbitrary G₁)), j))) u
  have m1 : ∀ s k, mid s (port (k, false)) = (s k, (false, true), ce k) := fun s k => hi.extend_apply ..
  have log_sum_prod_exists_lem : ∀ s u, (¬ ∃ k, port (k, false) = u) →
      mid s u = (0, (false, true), fun _ j => mvpolyPolyDef_574 u ((u, .inl (Classical.arbitrary G₁)), j)) :=
    fun s u hu => Function.extend_apply' _ _ _ hu
  have abelian_heights_eq_lem_2914 : ∀ s (φ : ℕ → ℕ), φ 0 = 0 → ∑ u, φ (mid s u).1 = ∑ k, φ (s k) := fun s φ h =>
    (Fintype.sum_of_injective _ hi _ _ (fun u hu => by rw [log_sum_prod_exists_lem s u hu, h]) fun k => by rw [m1]).symm
  have val_fld_1812 : ∀ s u, (mid s u).convexMeasureDef_8 = (mid s u).1 := fun s u => by
    simp only [mid, Function.extend_def]; split_ifs <;> rfl
  have hG : (0 : ℝ) < card G := by exact_mod_cast Fintype.card_pos
  have hG' : (0 : ℝ) < card G₁ := by exact_mod_cast Fintype.card_pos
  have key := hn 𝒜 X X R Λ (combinatorics_graph_eq_lem_5482 fun q : Option (G₁ ⊕ G) => mvpolyPolySumDef_28 ε (q.elim pm fun _ => 1) (q.elim fl g))
    (fun q _ x ω => q.elim (mid (fun k => ne k (ε.symm x).1 ω) (ε.symm x).2) fun i =>
      (be (ε.symm x).1 ω ((ε.symm x).2, i), (false, true),
        fun b j => mvpolyPolyDef_574 (combinatoricsGraphDef_280 g ((ε.symm x).2, i) b) (((ε.symm x).2, i), j))) K N coreArithmeticDef_382 (Ψ / (card G₁ * card G))
    convexMeasureDef_462 V hR (inj_eq_lem_318 _) ?_ (h.congr fun ω a => ?_) ?_ hz (fun ω hω => ?_) fun ω hω => ?_
  · refine ⟨fun k => k.1.elim pm fun _ => 1, fun k => k.1.elim fl g, ?_, one_add_one_eq_two (R := ℝ) ▸ key⟩
    rintro ⟨_ | _, _⟩ u
    · by_cases hu : ∃ k, port (k, false) = u
      · obtain ⟨k, rfl⟩ := hu
        exact .inr ⟨k, hi.extend_apply ..⟩
      · exact .inl (Function.extend_apply' _ _ _ hu)
    · exact .inl rfl
  · rintro (_ | i) _ x
    · by_cases hu : ∃ k, port (k, false) = (ε.symm x).2
      · obtain ⟨k, hk⟩ := hu
        exact ((matrix_linear_le_lem_2040 k (ε.symm x).1).map fun s => ((s, (false, true), ce k) : AbelianHeightsNs314 _ _)).congr fun ω => by
          simp only [Option.elim, ← hk, m1]
      · exact (CoreArithmeticNs1426.const _).congr fun ω => log_sum_prod_exists_lem (fun k => ne k (ε.symm x).1 ω) _ hu
    · exact (polynomial_rings_le_lem_1078 (ε.symm x).1 ((ε.symm x).2, i)).map fun s => ((s, (false, true),
        fun b j => mvpolyPolyDef_574 (combinatoricsGraphDef_280 g ((ε.symm x).2, i) b) (((ε.symm x).2, i), j)) : AbelianHeightsNs314 _ _)
  · simp only [Option.forall, ε.surjective.forall, Prod.forall, Equiv.symm_apply_apply, Option.elim,
      forall_const, CombinatoricsGraphNs1028.PolynomialRingsNs712]
    refine core_arithmetic_eq_lem_7614 (and_congr ⟨fun H k o => ?_, fun H o u => ?_⟩ ?_)
    · simpa [m1, pm, fl, combinatorics_graph_eq_lem_5482, hi.extend_apply, Equiv.Perm.viaEmbedding_apply] using H o (port (k, false))
    · by_cases hu : ∃ k, port (k, false) = u
      · obtain ⟨k, rfl⟩ := hu
        simpa [m1, pm, fl, combinatorics_graph_eq_lem_5482, hi.extend_apply, Equiv.Perm.viaEmbedding_apply] using H k o
      · simp [log_sum_prod_exists_lem _ _ hu]
    · simp only [combinatorics_graph_eq_lem_5482, Bool.cond_true, Bool.cond_false, combinatorics_graph_eq_lem_1302, combinatoricsGraphDef_280, id]
      exact ⟨fun H o u i => H i o u, fun H i o u => H o u i⟩
  · rintro (_ | i) _ x ω
    · by_cases hu : ∃ k, port (k, false) = (ε.symm x).2
      · obtain ⟨k, hk⟩ := hu
        simpa only [Option.elim, ← hk, m1] using mvpoly_poly_eq_lem_1986 ..
      · simp [log_sum_prod_exists_lem _ _ hu]
    · exact polynomial_rings_eq_lem_4406 ..
  · refine le_trans (le_of_eq ?_) (hW ω hω)
    simp only [Fintype.sum_option, ← ε.sum_comp, Fintype.sum_prod_type, Equiv.symm_apply_apply,
      Option.elim, Fintype.sum_unique]
    congr 1
    · rw [sum_comm (s := (univ : Finset D))]
      exact sum_congr rfl fun o _ => abelian_heights_eq_lem_2914 _ id rfl
    · rw [sum_comm]
      exact sum_congr rfl fun o _ => sum_comm
  · have linear_recurrence_eq_lem_476 := hΨ ω hω
    have linear_recurrence_eq_lem_486 : ∑ o, ∑ u, ((mid (fun k => ne k o ω) u).convexMeasureDef_8 : ℝ) ^ 2 = ∑ k, ∑ o, (ne k o ω : ℝ) ^ 2 := by
      rw [sum_comm (s := (univ : Finset D))]
      refine sum_congr rfl fun o _ => ?_
      simp only [val_fld_1812]
      exact_mod_cast abelian_heights_eq_lem_2914 _ (· ^ 2) rfl
    have linear_recurrence_eq_lem_500 : ∀ {T : Type} [Fintype T] (φ : X' → H → T → ℝ),
        ∑ o, ∑ u, ∑ i, φ o u i = ∑ i, ∑ o, ∑ u, φ o u i := fun φ => by
      rw [sum_comm (t := (univ : Finset X'))]
      exact sum_congr rfl fun o _ => sum_comm
    push_cast at linear_recurrence_eq_lem_476
    simp only [sum_add_distrib, ← mul_sum] at linear_recurrence_eq_lem_476
    rw [linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_500, ← linear_recurrence_eq_lem_486] at linear_recurrence_eq_lem_476
    simp only [Fintype.sum_option, Fintype.sum_sum_type, ← ε.sum_comp, Fintype.sum_prod_type, Equiv.symm_apply_apply,
      Option.elim, Fintype.sum_unique, ← sum_div, combinatoricsGraphDef_26, Sum.elim_inl, Sum.elim_inr, Nat.cast_mul]
    simp only [AbelianHeightsNs314.convexMeasureDef_8, Bool.false_eq_true, ite_false] at linear_recurrence_eq_lem_476 ⊢
    rw [div_add_div _ _ hG.ne' hG'.ne', mul_comm (card G : ℝ) (card G₁), ← add_div]
    gcongr ?_ / _
    linarith

end WalshCayleyExpander

end
end PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs214
