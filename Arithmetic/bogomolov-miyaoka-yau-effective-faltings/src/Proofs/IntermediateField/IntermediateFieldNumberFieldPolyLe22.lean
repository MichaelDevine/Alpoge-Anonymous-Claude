module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceLt7
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace61

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module aux_sym_4157 Polynomial IntermediateField aux_sym_6463.V AuxNs4718
open scoped Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

variable {hT : AuxStruct81} {s : AuxNs1294} {d : ℕ} {Ω : Type}

theorem AuxNs1083.exp_le_lem_34 (h_step_50015 : numberFieldPlaceMvpolyDef_12) (hs : s.AuxNs670) (V : AuxNs1083 hT s d Ω)
    {δ : ℝ} (hδ : 0 < δ) : ∃ ρ > (0 : ℝ), ∀ o, (V.X o).size ≤ ρ * V.J o →
      ∀ a, Real.exp (-(δ * V.J o)) ≤ V.lam o ⟨AuxNs175.aux_decl_225 s.σ.g s.σ.two_le, a⟩ := by
  classical
  obtain ⟨R, A, ρ₁, h_step_44265, aux_sym_9897⟩ := V.aux_le_lem_10629 hδ
  rcases isEmpty_or_nonempty Ω with h_step_54887 | ⟨⟨h_step_41578⟩⟩
  · exact ⟨1, one_pos, fun o => isEmptyElim o⟩
  have root : Fin s.β.r := ⟨0, by have := (V.C h_step_41578).two_le; omega⟩
  have h_step_34073 : ∀ o, ((V.X o).size ≤ ρ₁ * V.J o ∧
      ∃ a, V.lam o ⟨AuxNs175.aux_decl_225 s.σ.g s.σ.two_le, a⟩ < Real.exp (-(δ * V.J o))) →
      ∃ (τ : AuxNs1325 s R) (hτ : τ.AuxNs627 root),
        Nonempty ((V.C o).AuxNs6870 (τ.aux_sym_16 A root hτ) (V.lam o) (δ * V.J o)) := by
    rintro o ⟨hs, a, ha⟩
    obtain ⟨U, q, h⟩ := aux_sym_9897 o hs
    exact h.aux_lem_12647 hT ha.le root
  choose τ hτ hF using h_step_34073
  let σ : Ω → Option (AuxNs1325 s R) := fun o =>
    if h : (V.X o).size ≤ ρ₁ * V.J o ∧
      ∃ a, V.lam o ⟨AuxNs175.aux_decl_225 s.σ.g s.σ.two_le, a⟩ < Real.exp (-(δ * V.J o)) then some (τ o h) else none
  refine aux_exists_lem_439 σ
    (P := fun ρ o => (V.X o).size ≤ ρ * V.J o →
      ∀ a, Real.exp (-(δ * V.J o)) ≤ V.lam o ⟨AuxNs175.aux_decl_225 s.σ.g s.σ.two_le, a⟩) ?_ ?_
  · intro ρ ρ' o _ hle hP hs
    exact hP (hs.trans (mul_le_mul_of_nonneg_right hle (zero_le_one.trans (V.aux_sym_95 o))))
  rintro (_ | t)
  · refine ⟨ρ₁, h_step_44265, fun o ho hs a => ?_⟩
    by_contra hlt
    have hb : (V.X o).size ≤ ρ₁ * V.J o ∧
        ∃ a, V.lam o ⟨AuxNs175.aux_decl_225 s.σ.g s.σ.two_le, a⟩ < Real.exp (-(δ * V.J o)) :=
      ⟨hs, a, not_le.1 hlt⟩
    simp [σ, hb] at ho
  by_cases ht : t.AuxNs627 root
  swap
  · refine ⟨1, one_pos, fun o ho => ?_⟩
    simp only [σ] at ho
    split_ifs at ho with hb
    cases Option.some_inj.1 ho
    exact absurd (hτ o hb) ht
  have key : ∀ o : {o // σ o = some t},
      Nonempty ((V.C o.1).AuxNs6870 (t.aux_sym_16 A root ht) (V.lam o.1) (δ * V.J o.1)) := by
    rintro ⟨o, ho⟩
    simp only [σ] at ho
    split_ifs at ho with hb
    obtain rfl := Option.some_inj.1 ho
    exact hF o hb
  obtain ⟨ρ, hρ, hlt⟩ := (V.aux_sym_254 (Subtype.val : {o // σ o = some t} → Ω)).aux_lt_lem_1198 h_step_50015 hs
    (t.aux_sym_16 A root ht) rfl (fun _ => rfl) hδ fun o => Classical.choice (key o)
  exact ⟨ρ, hρ, fun o ho hs => absurd hs (not_le.2 (hlt ⟨o, ho⟩))⟩

end aux_sym_5167.aux_sym_3096
