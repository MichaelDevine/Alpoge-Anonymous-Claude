module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly94
public import Proofs.General.AuxLemmas951
import Proofs.MvPolynomial.MvpolyMatrixDet143
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpolyEq42

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs4389
open NumberField Height Module MvPolynomial aux_sym_5167.V.aux_sym_7037 aux_sym_7037.MvpolyFinsetNs5

section OneVariable

private lemma poly_aeval_eq_of_mvpoly_lem_27 {A : Type} [CommRing A] [Algebra ℤ A] (a : A)
    (Q : MvPolynomial Unit ℤ) :
    Polynomial.aeval a (uniqueAlgEquiv ℤ Unit Q) = aeval (fun _ => a) Q := by
  rw [Polynomial.aeval_def, MvPolynomial.aeval_def, eval₂_const_uniqueAlgEquiv]

private lemma mvpoly_poly_eq_lem_54 (Q : MvPolynomial Unit ℤ) :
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

theorem mvpoly_poly_ne_zero_of_number_field_lem {g : ℕ} {k : Type} [Field k] [NumberField k] {θ : k} {r : ℕ}
    {h_step_17734 : Type} [Fintype h_step_17734] {ρ : h_step_17734 → MvPolynomial (Fin (r + 1)) k} {ω : AuxNs2798 ρ}
    (hD : AuxNs4373 g θ ρ ω) (F : Type) [Field F] [Algebra k F]
    (z : Fin (r + 1) → F) (o : Fin (r + 1)) (h_step_49849 : z o = 1) :
    ∃ (ρ₀ : Option (Fin (r + 1)) → MvPolynomial (Option (Fin (r + 1))) ℤ) (P : Polynomial ℤ),
      aux_sym_5167.V.aux_sym_7037.mvpolyFinsetAevalDef_14 ((Finset.univ.erase o).map ⟨some, Option.some_injective _⟩) ρ₀
        (fun i => i.elim (algebraMap k F θ) z) ∧
      (∀ i, aux_sym_5167.V.aux_sym_7037.aux_sym_388 (aux_sym_7037.auxDef_14122 g) (ρ₀ i)) ∧ ρ₀ (some o) = X (some o) - 1 ∧
      ρ₀ none = Polynomial.aeval (X none) P ∧
      (P.map (Int.castRingHom k)).derivative.eval θ ≠ 0 := by
  obtain ⟨μ, hμ0, h_step_34433, h_step_41775⟩ := hD.aeval_ne_zero_lem_14
  obtain ⟨H, ⟨⟩, h_step_53716, h0, h1⟩ :=
    h_step_34433.mvpoly_aeval_ne_zero_lem_9 hμ0 h_step_41775 (g' := aux_sym_7037.auxDef_14122 g) (by unfold aux_sym_7037.auxDef_14122; nlinarith)
  set x : Option (Fin (r + 1)) → F := fun i => i.elim (algebraMap k F θ) z
  set T : Finset (Option (Fin (r + 1))) := (Finset.univ.erase o).map ⟨some, Option.some_injective _⟩
    with hT
  let ρ₀ : Option (Fin (r + 1)) → MvPolynomial (Option (Fin (r + 1))) ℤ :=
    fun i => i.elim (rename (fun _ : Unit => none) H) fun l => if l = o then X (some o) - 1 else 0
  have h_step_21009 : ρ₀ (some o) = X (some o) - 1 := by simp [ρ₀]
  have h_step_54782 : ρ₀ none = rename (fun _ : Unit => none) H := rfl
  have h_step_29166 : none ∉ T := by simp [hT]
  have h_step_53037 : ∀ l, some l ∈ T ↔ l ≠ o := fun l => by simp [hT]
  have h_step_31109 : ∀ Q : MvPolynomial Unit ℤ, aeval x (rename (fun _ : Unit => none) Q) =
      algebraMap k F (aeval (fun _ : Unit => θ) Q) := fun Q => by
    rw [aeval_rename, ← aeval_algebraMap_apply]
    rfl
  refine ⟨ρ₀, uniqueAlgEquiv ℤ Unit H, ⟨fun i hi => ?_, fun v aux_sym_6589 aux_sym_5181 => ?_⟩, fun i => ?_, h_step_21009,
    ?_, ?_⟩
  · rcases i with _ | l
    · rw [h_step_54782, h_step_31109, h0, map_zero]
    · change aeval x (if l = o then X (some o) - 1 else 0) = 0
      split_ifs with hl
      · rw [map_sub, aeval_X, map_one]
        change z o - 1 = 0
        rw [h_step_49849, sub_self]
      · exact map_zero _
  · have key : ∀ i ∉ T, aux_sym_3509 x v (ρ₀ i) = 0 := aux_sym_5181
    have hvo : v (some o) = 0 := by
      have h := key (some o) fun h => (h_step_53037 o).mp h rfl
      rwa [h_step_21009, eq_of_mvpoly_lem_102, aux_eq_lem_1862, aux_eq_zero_lem_2092, sub_zero] at h
    have h_step_48820 : v none = 0 := by
      have h := key none h_step_29166
      rw [h_step_54782, mvpoly_aeval_lem_74, h_step_31109] at h
      exact (mul_eq_zero.mp h).resolve_right ((map_ne_zero _).mpr h1)
    funext i
    rcases i with _ | l
    · exact h_step_48820
    · by_cases hl : l = o
      · rw [hl]
        exact hvo
      · exact aux_sym_6589 _ ((h_step_53037 l).mpr hl)
  · have hg2 : 2 ≤ aux_sym_7037.auxDef_14122 g :=
      (by omega : 2 ≤ g + 2).trans (Nat.le_self_pow two_ne_zero _)
    rcases i with _ | l
    · rw [h_step_54782]
      exact h_step_53716.rename _
    · change aux_sym_5167.V.aux_sym_7037.aux_sym_388 (aux_sym_7037.auxDef_14122 g) (if l = o then X (some o) - 1 else 0)
      split_ifs
      · exact ((mvpoly_lem_226 _).aux_sym_60 (aux_sym_413 1)).mono hg2
      · exact mvpoly_lem_83 _
  · rw [h_step_54782, poly_aeval_eq_of_mvpoly_lem_27, rename_eq_aeval]
    rfl
  · rw [Polynomial.derivative_map, Polynomial.eval_map, ← algebraMap_int_eq, ← Polynomial.aeval_def,
      mvpoly_poly_eq_lem_54, poly_aeval_eq_of_mvpoly_lem_27]
    exact h1

end AuxNs3019.AuxNs4389
