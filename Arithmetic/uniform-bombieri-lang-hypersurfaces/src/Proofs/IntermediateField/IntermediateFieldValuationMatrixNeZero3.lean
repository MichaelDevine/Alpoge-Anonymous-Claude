module
public import Proofs.Sheaf.SheafIntermediateFieldNumberField3
public import Proofs.Derivation.DerivationMatrixDet39
public import Proofs.IntermediateField.IntermediateFieldNumberFieldValuationEq10

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs416.AuxNs4368.AuxNs5093
open aux_sym_4157 aux_sym_5167.V aux_sym_5167.V.aux_sym_7037

theorem aux_ne_zero_lem_288 (P : Pair) (O : ValuationSubring P.K) {S : Set P.K} (hS : S.Finite)
    {τ : Fin P.n → P.K} (h_step_24743 : ∀ c, τ c ∈ S) (hτ : P.aux_sym_10671 τ ≠ 0) :
    ∃ u : Fin P.n → P.K, (∀ l, u l ∈ S) ∧ P.aux_sym_10671 u ≠ 0 ∧
      ∀ l, ∀ a ∈ S, AuxNs2660.AuxNs3507.derivationSumDef_12 P u l a / a ∈ O := by
  have : Finite S := hS.to_subtype
  have : Nonempty (Fin P.n → S) := ⟨fun c => ⟨τ c, h_step_24743 c⟩⟩
  obtain ⟨w, hw⟩ := Finite.exists_max fun w : Fin P.n → S =>
    O.valuation (P.aux_sym_10671 fun l => (w l : P.K))
  have aux_sym_8036 : P.aux_sym_10671 (fun l => (w l : P.K)) ≠ 0 := by
    intro h0
    have h₁ := hw fun c => ⟨τ c, h_step_24743 c⟩
    rw [h0, map_zero, le_zero_iff, Valuation.zero_iff] at h₁
    exact hτ h₁
  refine ⟨fun l => w l, fun l => (w l).2, aux_sym_8036, fun l a ha => ?_⟩
  have h := AuxNs2660.AuxNs3507.aux_eq_lem_11631 P (fun l => (w l : P.K)) aux_sym_8036 l a
  have hmax := hw (Function.update w l ⟨a, ha⟩)
  have aux_sym_10764 : (fun m => ((Function.update w l ⟨a, ha⟩ m : S) : P.K)) =
      Function.update (fun m => (w m : P.K)) l a := by
    funext m
    by_cases hm : m = l
    · subst hm
      simp
    · simp [hm]
  rw [aux_sym_10764] at hmax
  rw [← O.valuation_le_one_iff, eq_div_of_mul_eq aux_sym_8036 h.symm, map_div₀]
  exact div_le_one_of_le₀ hmax zero_le

theorem prod_eq_lem_104 {P : Pair} {T : Fin P.n → Fin (P.M + 1)} (hT : aux_sym_8946.auxDef_5423 P T) :
    P.aux_sym_10671 (P.x ∘ T) = ∏ c, (P.x (T c))⁻¹ := by
  have h : (Matrix.of fun i j => P.aux_sym_1508 j ((P.x ∘ T) i) / (P.x ∘ T) i) =
      Matrix.diagonal fun c => (P.x (T c))⁻¹ := by
    ext i j
    simp only [Matrix.of_apply, Function.comp_apply, Matrix.diagonal_apply, hT i j]
    split_ifs <;> simp
  rw [Pair.aux_sym_10671, h, Matrix.det_diagonal]

theorem aux_lem_15004 {g : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)}
    (h : auxDef_4018 g P T) : IsTranscendenceBasis ℚ (P.x ∘ T) := by
  obtain ⟨-, hind, halg, -⟩ := h
  set F := IntermediateField.adjoin ℚ (Set.range (P.x ∘ T))
  have hF : ∀ b, IsAlgebraic F (P.x b) := fun b =>
    AuxNs2660.AuxNs3507.aux_sym_6781 hind (halg b)
  have htop : algebraicClosure F P.K = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hle : IntermediateField.adjoin ℚ (Set.range P.x) ≤
        (algebraicClosure F P.K).restrictScalars ℚ :=
      IntermediateField.adjoin_le_iff.2 (Set.range_subset_iff.2 fun b =>
        mem_algebraicClosure_iff.2 (hF b))
    exact hle (P.intermediate_field_fld_3 ▸ IntermediateField.mem_top)
  have : Algebra.IsAlgebraic F P.K := (algebraicClosure.eq_top_iff F P.K).1 htop
  have : Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range (P.x ∘ T))) P.K :=
    IntermediateField.isAlgebraic_adjoin_iff_top.1 this
  exact hind.isTranscendenceBasis_iff_isAlgebraic.2 this

theorem intermediate_field_lem (P : Pair) : (⊤ : IntermediateField ℚ P.K).FG :=
  ⟨(Set.finite_range P.x).toFinset, by rw [Set.Finite.coe_toFinset, P.intermediate_field_fld_3]⟩

end aux_sym_5167.AuxNs416.AuxNs4368.AuxNs5093
