module
public import Proofs.ArtinGalois.CurveReductionArtinGaloisExistsPart4
public import Proofs.WittSubspace.CurveReductionWittSubspaceStruct288

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement Polynomial IntermediateField ArtinGaloisNs1868.V ArtinGaloisNs2170
open scoped Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

variable {hT : CoreArithmeticStruct80} {s : ArtinGaloisNs502} {d : ℕ} {Ω : Type}

theorem ArtinGaloisNs388.exp_exists_lem_2 (h_step_hyp_56518 : IsMvpolyPolyInfPlaceExistsPred2) (hs : s.MatrixLinearNs220) (V : ArtinGaloisNs388 hT s d Ω)
    {δ : ℝ} (hδ : 0 < δ) : ∃ ρ > (0 : ℝ), ∀ o, (V.X o).size ≤ ρ * V.J o →
      ∀ a, Real.exp (-(δ * V.J o)) ≤ V.lam o ⟨CoreArithmeticNs88.mvpoly_poly_nat_deg_le_lem s.σ.g s.σ.two_le, a⟩ := by
  classical
  obtain ⟨R, A, ρ₁, h_le_hyp_12318, mvpoly_poly_supp_mem_lem_114⟩ := V.witt_subspace_prop_lem_1030 hδ
  rcases isEmpty_or_nonempty Ω with h_step_hyp_61992 | ⟨⟨h_eq_hyp_7248⟩⟩
  · exact ⟨1, one_pos, fun o => isEmptyElim o⟩
  have root : Fin s.β.r := ⟨0, by have := (V.C h_eq_hyp_7248).two_le; omega⟩
  have h_eq_hyp_5914 : ∀ o, ((V.X o).size ≤ ρ₁ * V.J o ∧
      ∃ a, V.lam o ⟨CoreArithmeticNs88.mvpoly_poly_nat_deg_le_lem s.σ.g s.σ.two_le, a⟩ < Real.exp (-(δ * V.J o))) →
      ∃ (τ : ArtinGaloisNs520 s R) (hτ : τ.ConvexMeasureAlgebraNs root),
        Nonempty ((V.C o).ArtinGaloisNs3190 (τ.combinatoricsGraphDef A root hτ) (V.lam o) (δ * V.J o)) := by
    rintro o ⟨hs, a, ha⟩
    obtain ⟨U, q, h⟩ := mvpoly_poly_supp_mem_lem_114 o hs
    exact h.matrix_linear_ne_of_prime_inj_lem hT ha.le root
  choose τ hτ hF using h_eq_hyp_5914
  let σ : Ω → Option (ArtinGaloisNs520 s R) := fun o =>
    if h : (V.X o).size ≤ ρ₁ * V.J o ∧
      ∃ a, V.lam o ⟨CoreArithmeticNs88.mvpoly_poly_nat_deg_le_lem s.σ.g s.σ.two_le, a⟩ < Real.exp (-(δ * V.J o)) then some (τ o h) else none
  refine witt_subspace_exists_lem_156 σ
    (P := fun ρ o => (V.X o).size ≤ ρ * V.J o →
      ∀ a, Real.exp (-(δ * V.J o)) ≤ V.lam o ⟨CoreArithmeticNs88.mvpoly_poly_nat_deg_le_lem s.σ.g s.σ.two_le, a⟩) ?_ ?_
  · intro ρ ρ' o _ hle hP hs
    exact hP (hs.trans (mul_le_mul_of_nonneg_right hle (zero_le_one.trans (V.matrix_linear_le_lem_14 o))))
  rintro (_ | t)
  · refine ⟨ρ₁, h_le_hyp_12318, fun o ho hs a => ?_⟩
    by_contra hlt
    have hb : (V.X o).size ≤ ρ₁ * V.J o ∧
        ∃ a, V.lam o ⟨CoreArithmeticNs88.mvpoly_poly_nat_deg_le_lem s.σ.g s.σ.two_le, a⟩ < Real.exp (-(δ * V.J o)) :=
      ⟨hs, a, not_le.1 hlt⟩
    simp [σ, hb] at ho
  by_cases ht : t.ConvexMeasureAlgebraNs root
  swap
  · refine ⟨1, one_pos, fun o ho => ?_⟩
    simp only [σ] at ho
    split_ifs at ho with hb
    cases Option.some_inj.1 ho
    exact absurd (hτ o hb) ht
  have key : ∀ o : {o // σ o = some t},
      Nonempty ((V.C o.1).ArtinGaloisNs3190 (t.combinatoricsGraphDef A root ht) (V.lam o.1) (δ * V.J o.1)) := by
    rintro ⟨o, ho⟩
    simp only [σ] at ho
    split_ifs at ho with hb
    obtain rfl := Option.some_inj.1 ho
    exact hF o hb
  obtain ⟨ρ, hρ, hlt⟩ := (V.tensorLiouvilleDef_10 (Subtype.val : {o // σ o = some t} → Ω)).artin_galois_exists_lem_932 h_step_hyp_56518 hs
    (t.combinatoricsGraphDef A root ht) rfl (fun _ => rfl) hδ fun o => Classical.choice (key o)
  exact ⟨ρ, hρ, fun o ho hs => absurd hs (not_le.2 (hlt ⟨o, ho⟩))⟩

end Arithmetic2.CurveReduction
