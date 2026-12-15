module
public import Proofs.ArtinGalois.GeneratedCotangentSpecialise
public import Proofs.CoreArithmetic.GeneratedCotangentCoreArithmeticLePart2
import Proofs.CombinatoricsGraph.EffectiveFormNormMvpolyPolySupp
import Proofs.ArtinGalois.GeneratedCotangentArtinGaloisEq

@[expose] public section

noncomputable section
namespace Corollaries.GeneratedCotangent
open NumberField Height Module MvPolynomial Arithmetic2.V.EffectiveForm EffectiveForm.PolynomialRingsNs764

section OneVariable

private lemma poly_eq_of_mvpoly_lem_172 {A : Type} [CommRing A] [Algebra ℤ A] (a : A)
    (Q : MvPolynomial Unit ℤ) :
    Polynomial.aeval a (uniqueAlgEquiv ℤ Unit Q) = aeval (fun _ => a) Q := by
  rw [Polynomial.aeval_def, MvPolynomial.aeval_def, eval₂_const_uniqueAlgEquiv]

private lemma poly_deriv_eq_of_mvpoly_lem_40 (Q : MvPolynomial Unit ℤ) :
    Polynomial.derivative (uniqueAlgEquiv ℤ Unit Q) = uniqueAlgEquiv ℤ Unit (pderiv () Q) := by
  have hX : uniqueAlgEquiv ℤ Unit (X ()) = Polynomial.X := by simp
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, Polynomial.derivative_add, hp, hq, map_add, map_add]
  | mul_X p u hp =>
    cases u
    rw [map_mul, Polynomial.derivative_mul, hp, hX, Polynomial.derivative_X, pderiv_mul,
      pderiv_X_self, map_add, map_mul, map_mul, hX, map_one]

end OneVariable

theorem mvpoly_poly_exists_lem_162 {g : ℕ} {k : Type} [Field k] [NumberField k] {θ : k} {r : ℕ}
    {h_step_hyp_20042 : Type} [Fintype h_step_hyp_20042] {ρ : h_step_hyp_20042 → MvPolynomial (Fin (r + 1)) k} {ω : ArtinGaloisHelpersNs4 ρ}
    (hD : PolynomialRingsNs1504 g θ ρ ω) (F : Type) [Field F] [Algebra k F]
    (z : Fin (r + 1) → F) (o : Fin (r + 1)) (h_coeff_ne_hyp : z o = 1) :
    ∃ (ρ₀ : Option (Fin (r + 1)) → MvPolynomial (Option (Fin (r + 1))) ℤ) (P : Polynomial ℤ),
      Arithmetic2.V.EffectiveForm.IsMvpolyPolyPropPred238 ((Finset.univ.erase o).map ⟨some, Option.some_injective _⟩) ρ₀
        (fun i => i.elim (algebraMap k F θ) z) ∧
      (∀ i, Arithmetic2.V.EffectiveForm.Bounded2 (EffectiveForm.polynomialRingsDef_1238 g) (ρ₀ i)) ∧ ρ₀ (some o) = X (some o) - 1 ∧
      ρ₀ none = Polynomial.aeval (X none) P ∧
      (P.map (Int.castRingHom k)).derivative.eval θ ≠ 0 := by
  obtain ⟨μ, hμ0, h_step_hyp_38966, h_step_hyp_47262⟩ := hD.poly_nat_deg_ne_zero_of_mvpoly_lem
  obtain ⟨H, ⟨⟩, h_step_hyp_60686, h0, h1⟩ :=
    h_step_hyp_38966.mvpoly_poly_deriv_exists_lem_8 hμ0 h_step_hyp_47262 (g' := EffectiveForm.polynomialRingsDef_1238 g) (by unfold EffectiveForm.polynomialRingsDef_1238; nlinarith)
  set x : Option (Fin (r + 1)) → F := fun i => i.elim (algebraMap k F θ) z
  set T : Finset (Option (Fin (r + 1))) := (Finset.univ.erase o).map ⟨some, Option.some_injective _⟩
    with hT
  let ρ₀ : Option (Fin (r + 1)) → MvPolynomial (Option (Fin (r + 1))) ℤ :=
    fun i => i.elim (rename (fun _ : Unit => none) H) fun l => if l = o then X (some o) - 1 else 0
  have h_step_hyp_23720 : ρ₀ (some o) = X (some o) - 1 := by simp [ρ₀]
  have h_norm_hyp_176 : ρ₀ none = rename (fun _ : Unit => none) H := rfl
  have h_le_hyp_8126 : none ∉ T := by simp [hT]
  have h_sum_hyp_338 : ∀ l, some l ∈ T ↔ l ≠ o := fun l => by simp [hT]
  have h_le_hyp_8698 : ∀ Q : MvPolynomial Unit ℤ, aeval x (rename (fun _ : Unit => none) Q) =
      algebraMap k F (aeval (fun _ : Unit => θ) Q) := fun Q => by
    rw [aeval_rename, ← aeval_algebraMap_apply]
    rfl
  refine ⟨ρ₀, uniqueAlgEquiv ℤ Unit H, ⟨fun i hi => ?_, fun v core_arithmetic_eq_lem_15176 det_exists_lem_30 => ?_⟩, fun i => ?_, h_step_hyp_23720,
    ?_, ?_⟩
  · rcases i with _ | l
    · rw [h_norm_hyp_176, h_le_hyp_8698, h0, map_zero]
    · change aeval x (if l = o then X (some o) - 1 else 0) = 0
      split_ifs with hl
      · rw [map_sub, aeval_X, map_one]
        change z o - 1 = 0
        rw [h_coeff_ne_hyp, sub_self]
      · exact map_zero _
  · have key : ∀ i ∉ T, mvpolyPolyDerivDef_32 x v (ρ₀ i) = 0 := det_exists_lem_30
    have hvo : v (some o) = 0 := by
      have h := key (some o) fun h => (h_sum_hyp_338 o).mp h rfl
      rwa [h_step_hyp_23720, polynomial_rings_eq_of_mvpoly_poly_lem_490, deriv_eq_zero_lem_12, mvpoly_poly_eq_zero_lem_292, sub_zero] at h
    have h_eq_hyp_8526 : v none = 0 := by
      have h := key none h_le_hyp_8126
      rw [h_norm_hyp_176, deriv_eq_of_mvpoly_poly_lem_206, h_le_hyp_8698] at h
      exact (mul_eq_zero.mp h).resolve_right ((map_ne_zero _).mpr h1)
    funext i
    rcases i with _ | l
    · exact h_eq_hyp_8526
    · by_cases hl : l = o
      · rw [hl]
        exact hvo
      · exact core_arithmetic_eq_lem_15176 _ ((h_sum_hyp_338 l).mpr hl)
  · have hg2 : 2 ≤ EffectiveForm.polynomialRingsDef_1238 g :=
      (by omega : 2 ≤ g + 2).trans (Nat.le_self_pow two_ne_zero _)
    rcases i with _ | l
    · rw [h_norm_hyp_176]
      exact h_step_hyp_60686.rename _
    · change Arithmetic2.V.EffectiveForm.Bounded2 (EffectiveForm.polynomialRingsDef_1238 g) (if l = o then X (some o) - 1 else 0)
      split_ifs
      · exact ((mvpoly_poly_inj_le_lem_8 _).core_arithmetic_prop_lem_12 (mvpoly_poly_eq_lem_34 1)).mono hg2
      · exact mvpoly_poly_le_lem_90 _
  · rw [h_norm_hyp_176, poly_eq_of_mvpoly_lem_172, rename_eq_aeval]
    rfl
  · rw [Polynomial.derivative_map, Polynomial.eval_map, ← algebraMap_int_eq, ← Polynomial.aeval_def,
      poly_deriv_eq_of_mvpoly_lem_40, poly_eq_of_mvpoly_lem_172]
    exact h1

end Corollaries.GeneratedCotangent
