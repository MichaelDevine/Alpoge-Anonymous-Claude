import Proofs.Galois.GaloisNumberFieldPlace2
import Proofs.Galois.GaloisIntermediateFieldNumberField23
import Proofs.MvPolynomial.MvpolyPolyMatrix83

noncomputable section

namespace aux_sym_5167.aux_sym_7962.Cone
open MvPolynomial aux_sym_5167.V.aux_sym_7037 AuxNs2938

private theorem option_aeval_eq_of_mvpoly_lem_9 {σ S : Type} [CommRing S] (t : σ → S) (x : S)
    (R : MvPolynomial (Option σ) ℤ) :
    aeval (fun o : Option σ => o.elim x t) R = (optionEquivLeft ℤ σ R).eval₂ (aeval t).toRingHom x := by
  have h : (aeval (fun o : Option σ => o.elim x t)).toRingHom =
      (Polynomial.eval₂RingHom (aeval t).toRingHom x).comp
        (optionEquivLeft ℤ σ).toAlgHom.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp
    · rintro (_ | i) <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some]
  simpa using RingHom.congr_fun h R

private theorem mvpoly_poly_eq_of_option_lem {σ : Type} (R : MvPolynomial (Option σ) ℤ) :
    optionEquivLeft ℤ σ (pderiv none R) = Polynomial.derivative (optionEquivLeft ℤ σ R) := by
  induction R using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    rcases i with _ | i <;>
      simp [Derivation.leibniz, hp, optionEquivLeft_X_none, optionEquivLeft_X_some,
        Polynomial.derivative_mul] <;> ring

private theorem aux_le_lem_8671 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (b : ℕ) : b + 2 ≤ G b :=
  (Nat.le_self_pow (by omega) (b + 2)).trans (hG.2 b)

private theorem aux_lem_27607 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (b : ℕ) : Monotone fun k => G^[k] b :=
  monotone_nat_of_le_succ fun k => by
    rw [Function.iterate_succ_apply']
    have := aux_le_lem_8671 hG (G^[k] b)
    omega

private theorem aux_le_lem_5780 (a : ℕ) : 2 * (2 * a + 1) ≤ (a + 2) ^ (a + 2) :=
  calc 2 * (2 * a + 1) ≤ (a + 2) ^ 2 := by nlinarith
    _ ≤ (a + 2) ^ (a + 2) := Nat.pow_le_pow_right (by omega) (by omega)

theorem aux_lem_18804 : auxDef_11453 := by
  intro aux_sym_5102 G G' hlift hsize hgen aux_sym_1515 s n X F E _ _ _ _ z v aux_sym_3171 h_step_28510 hint
  obtain ⟨h_step_52168, hG'⟩ := hlift
  obtain ⟨hnS, h_step_15022, r, w, aux_sym_9871, h_step_41195, hadj⟩ := aux_sym_3171
  have mono : ∀ {g g' : ℕ} {x : X.K}, g ≤ g' → aux_sym_9536 g X.τ x → aux_sym_9536 g' X.τ x := by
    rintro g g' x hg ⟨H, hH, hb, he⟩
    exact ⟨H, hH, (aux_lem_31905 (Option (Fin n)) (Option (Fin n)) g g' H 0).1 hg hb, he⟩
  have aux_sym_7162 : ∀ {e : ℕ}, e ≤ G' s → X.AuxNs4317 z e := fun he f hf => h_step_28510 f (mono he hf)
  set a := G s with ha
  have hsa : s + 2 ≤ a := aux_le_lem_8671 h_step_52168 s
  have h_step_30175 : 2 * (2 * a + 1) ≤ G a := (aux_le_lem_5780 a).trans (h_step_52168.2 a)
  have aux_sym_4670 : G (G (G a)) ≤ G' s := by
    have h := aux_lem_27607 h_step_52168 s (show 4 ≤ 99 by norm_num)
    exact h.trans (hG' s)
  have aux_sym_7114 : G (G (2 * (2 * a + 1))) ≤ G' s := (h_step_52168.1 (h_step_52168.1 h_step_30175)).trans aux_sym_4670
  have h_step_16401 : G a ≤ G' s := (h_step_52168.1 ((by have := aux_le_lem_8671 h_step_52168 a; omega : a ≤ G a).trans
    (by have := aux_le_lem_8671 h_step_52168 (G a); omega))).trans aux_sym_4670
  set S := G (2 * (2 * a + 1)) with hS
  have h_step_50900 : S ≤ G' s := (by have := aux_le_lem_8671 h_step_52168 S; omega : S ≤ G S).trans aux_sym_7114
  have haS : a ≤ S := by have := aux_le_lem_8671 h_step_52168 (2 * (2 * a + 1)); omega
  let B : AuxNs1828 := { K := X.K, τ := Fin n, y := X.τ, indep := X.basis.1 }
  have hτ : ∀ l, aux_sym_9536 2 X.τ (X.τ l) := by
    intro l
    have hL := aux_lem_31905 (Option (Fin n)) (Option (Fin n)) 1 1 (MvPolynomial.X none) (-MvPolynomial.X (some l))
    have hL' := aux_lem_31905 (Option (Fin n)) (Option (Fin n)) 1 1 (MvPolynomial.X (some l)) 0
    refine ⟨MvPolynomial.X none - MvPolynomial.X (some l),
      sub_ne_zero.mpr fun h => by simpa using MvPolynomial.X_injective (σ := Option (Fin n)) (R := ℤ) h, ?_, by simp⟩
    rw [sub_eq_add_neg]
    exact hL.2.2.2.2.2.1 (hL.2.2.1 none) (hL'.2.2.2.2.1 (hL.2.2.1 (some l)))
  have hB1 : ∀ (σ : Type) (g : ℕ), aux_sym_388 g (1 : MvPolynomial σ ℤ) := fun σ g => by
    simpa using (aux_lem_31905 σ σ g g 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)
  obtain ⟨y, W, ⟨h_step_52881, h_step_22255, h_step_2235, hyg⟩, h_step_39649, aux_sym_3988⟩ :=
    hgen s X.K n X.τ ⟨X.basis.1, hnS, r, aux_sym_9871.1, w, aux_sym_9871.2, h_step_41195⟩
  choose b hb using fun l => RingHom.mem_range.mp (h_step_15022 l)
  obtain ⟨-, hinv, h_step_53332⟩ := aux_sym_1515 S n X E z (by omega) (aux_sym_7162 aux_sym_7114)
  have h_step_13489 : ∀ o, aux_sym_9536 S X.τ ((fun o : Option (Fin n) => o.elim y X.τ) o) := by
    rintro (_ | l)
    · exact mono haS aux_sym_3988
    · exact mono (by omega) (hτ l)
  obtain ⟨aux_sym_8159, aux_sym_446⟩ := h_step_53332 (Option (Fin n)) (fun o => o.elim y X.τ) h_step_13489
  obtain ⟨h_step_44125, -⟩ := h_step_53332 (Fin n) X.τ fun l => mono (by omega) (hτ l)
  have h_step_27364 : (z.val ∘ fun o : Option (Fin n) => o.elim y X.τ) =
      fun o : Option (Fin n) => o.elim (z.val y) (z.val ∘ X.τ) := by
    funext o; cases o <;> rfl
  have hspec : ∀ Q : MvPolynomial (Option (Fin n)) ℤ,
      z.val ((optionEquivLeft ℤ (Fin n) Q).eval₂ (aeval X.τ).toRingHom y) =
        ((optionEquivLeft ℤ (Fin n) Q).map (aeval (z.val ∘ X.τ)).toRingHom).eval (z.val y) := by
    intro Q
    rw [Polynomial.eval_map, ← option_aeval_eq_of_mvpoly_lem_9, ← option_aeval_eq_of_mvpoly_lem_9, (aux_sym_8159 Q).1, h_step_27364]
  have h_step_18726 : z.val 0 = 0 := by
    have h0 : (0 : X.K) ∈ z.A := z.A.zero_mem
    simp only [aux_sym_3292.val, h0, ↓reduceDIte]
    exact map_zero z.φ
  set R := (optionEquivLeft ℤ (Fin n)).symm W with hR
  have h_step_28865 : optionEquivLeft ℤ (Fin n) R = W := by simp [hR]
  have h_step_48056 : optionEquivLeft ℤ (Fin n) (pderiv none R) = W.derivative := by
    rw [mvpoly_poly_eq_of_option_lem, h_step_28865]
  have h_step_49886 : aux_sym_388 (2 * a + 1) R :=
    (aux_lem_31905 (Fin n) (Fin n) a a 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 R (h_step_28865 ▸ h_step_39649)
  have h_step_40061 : aux_sym_388 (2 * (2 * a + 1)) (pderiv none R) :=
    (aux_lem_31905 (Option (Fin n)) (Fin n) (2 * a + 1) 0 R 0).2.2.2.2.2.2.2.2.1 h_step_49886 none
  have hd : aeval (fun o : Option (Fin n) => o.elim y X.τ) (pderiv none R) =
      auxDef_7241 X.τ y W.derivative := by
    rw [option_aeval_eq_of_mvpoly_lem_9, h_step_48056]; rfl
  have h_step_38753 : ∀ o, aux_sym_9536 (2 * (2 * a + 1)) X.τ ((fun o : Option (Fin n) => o.elim y X.τ) o) := by
    rintro (_ | l)
    · exact mono (by omega) aux_sym_3988
    · exact mono (by omega) (hτ l)
  have h_step_17771 : aux_sym_9536 S X.τ (auxDef_7241 X.τ y W.derivative) :=
    (hsize.2.1 B (2 * (2 * a + 1)) (Option (Fin n))).1 _ _ h_step_38753
      ⟨pderiv none R, 1, h_step_40061, hB1 _ _, by simp, by rw [hd, map_one, one_mul]⟩
  have h_step_54352 : aux_sym_9536 S X.τ (auxDef_7241 X.τ y W.derivative)⁻¹ :=
    (hsize.2.1 B (2 * (2 * a + 1)) (Option (Fin n))).1 _ _ h_step_38753
      ⟨1, pderiv none R, hB1 _ _, h_step_40061, by rw [hd]; exact h_step_2235, by rw [hd, mul_inv_cancel₀ h_step_2235, map_one]⟩
  obtain ⟨h_step_40833, h_step_4949⟩ := hinv _ h_step_2235 h_step_17771
  have h_step_35170 : v (z.val (auxDef_7241 X.τ y W.derivative)) = 1 := by
    have h1 := hint _ (mono h_step_50900 h_step_17771)
    have h2 := hint _ (mono h_step_50900 h_step_54352)
    rw [h_step_4949, map_inv₀] at h2
    exact le_antisymm h1 ((inv_le_one₀ (NumberField.FinitePlace.pos_iff.mpr h_step_40833)).mp h2)
  have hcoeff : ∀ i, (W.map (aeval (z.val ∘ X.τ)).toRingHom).coeff i ∈ IntermediateField.adjoin F (∅ : Set E) ∧
      v ((W.map (aeval (z.val ∘ X.τ)).toRingHom).coeff i) ≤ 1 := by
    intro i
    rw [Polynomial.coeff_map]
    refine ⟨?_, ?_⟩
    · have h_step_47604 : z.val ∘ X.τ = algebraMap F E ∘ b := funext fun l => (hb l).symm
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rw [h_step_47604, MvPolynomial.aeval_algebraMap_apply]
      exact IntermediateField.algebraMap_mem _ _
    · have hc : aux_sym_9536 (G a) X.τ (aeval X.τ (W.coeff i)) :=
        (hsize.2.1 B a (Fin n)).1 _ _ (fun l => mono (by omega) (hτ l))
          ⟨W.coeff i, 1, h_step_39649.2 i, hB1 _ _, by simp, by simp⟩
      have := hint _ (mono h_step_16401 hc)
      simpa [(h_step_44125 (W.coeff i)).1] using this
  have heval : (W.map (aeval (z.val ∘ X.τ)).toRingHom).eval (z.val y) = 0 := by
    rw [← h_step_28865, ← hspec R, h_step_28865]
    exact (congrArg z.val h_step_22255).trans h_step_18726
  have hderiv : v ((W.map (aeval (z.val ∘ X.τ)).toRingHom).derivative.eval (z.val y)) = 1 := by
    rw [Polynomial.derivative_map, ← h_step_48056, ← hspec, h_step_48056]
    exact h_step_35170
  have h_step_9489 : intermediateFieldAlgHomDef_19 F v (∅ : Set E) := by
    intro x hx
    rw [IntermediateField.adjoin_empty] at hx
    obtain ⟨c, rfl⟩ := IntermediateField.mem_bot.mp hx
    exact ⟨c, rfl⟩
  have h_step_52900 := aux_sym_5102 F E v ∅ (z.val y) _ h_step_9489 (h_step_52881.map _) hcoeff heval hderiv
  rw [LawfulSingleton.insert_empty_eq] at h_step_52900
  have htop : IntermediateField.adjoin F {z.val y} = ⊤ := by
    rw [eq_top_iff, ← hadj, IntermediateField.adjoin_le_iff]
    rintro _ ⟨j, rfl⟩
    have hmem := aux_sym_446 (by simp; omega) (w j) (by rw [hyg]; trivial) (mono (by omega) (aux_sym_9871.2 j))
    refine (Subfield.closure_le (t := (IntermediateField.adjoin F {z.val y}).toSubfield)).mpr ?_ hmem
    rintro _ ⟨(_ | l), rfl⟩
    · exact IntermediateField.subset_adjoin F _ rfl
    · show z.val (X.τ l) ∈ _
      rw [← hb l]
      exact IntermediateField.algebraMap_mem _ (b l)
  intro x _
  exact h_step_52900 x (htop ▸ trivial)

end aux_sym_5167.aux_sym_7962.Cone
