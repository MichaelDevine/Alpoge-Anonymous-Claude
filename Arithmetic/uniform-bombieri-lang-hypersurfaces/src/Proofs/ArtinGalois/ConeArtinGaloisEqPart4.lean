import Proofs.WittSubspace.ConeConvexMeasureNs16
import Proofs.ArtinGalois.ConePlace
import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySuppPart2

noncomputable section

namespace Arithmetic2.MilnorWood.Cone
open MvPolynomial Arithmetic2.V.EffectiveForm PolynomialRingsNs966

private theorem artin_galois_eq_of_mvpoly_poly_lem_262 {σ S : Type} [CommRing S] (t : σ → S) (x : S)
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

private theorem poly_deriv_eq_of_mvpoly_lem_8 {σ : Type} (R : MvPolynomial (Option σ) ℤ) :
    optionEquivLeft ℤ σ (pderiv none R) = Polynomial.derivative (optionEquivLeft ℤ σ R) := by
  induction R using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    rcases i with _ | i <;>
      simp [Derivation.leibniz, hp, optionEquivLeft_X_none, optionEquivLeft_X_some,
        Polynomial.derivative_mul] <;> ring

private theorem polynomial_rings_le_lem_1586 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (b : ℕ) : b + 2 ≤ G b :=
  (Nat.le_self_pow (by omega) (b + 2)).trans (hG.2 b)

private theorem polynomial_rings_le_lem_1630 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (b : ℕ) : Monotone fun k => G^[k] b :=
  monotone_nat_of_le_succ fun k => by
    rw [Function.iterate_succ_apply']
    have := polynomial_rings_le_lem_1586 hG (G^[k] b)
    omega

private theorem artin_galois_le_lem_2024 (a : ℕ) : 2 * (2 * a + 1) ≤ (a + 2) ^ (a + 2) :=
  calc 2 * (2 * a + 1) ≤ (a + 2) ^ 2 := by nlinarith
    _ ≤ (a + 2) ^ (a + 2) := Nat.pow_le_pow_right (by omega) (by omega)

theorem artin_galois_eq_lem_5862 : IsArtinGaloisEqPred1794 := by
  intro witt_subspace_prop_of_mvpoly_poly_lem_138 G G' hlift hsize hgen zmodDef_48 s n X F E _ _ _ _ z v val_fld_1804 h_step_hyp_32344 hint
  obtain ⟨h_step_hyp_58940, hG'⟩ := hlift
  obtain ⟨hnS, h_mem_hyp_1220, r, w, sumDef_588, h_step_hyp_46626, hadj⟩ := val_fld_1804
  have mono : ∀ {g g' : ℕ} {x : X.K}, g ≤ g' → AlgOfSize g X.τ x → AlgOfSize g' X.τ x := by
    rintro g g' x hg ⟨H, hH, hb, he⟩
    exact ⟨H, hH, (combinatorics_graph_eq_lem_6106 (Option (Fin n)) (Option (Fin n)) g g' H 0).1 hg hb, he⟩
  have generic : ∀ {e : ℕ}, e ≤ G' s → X.ArtinGaloisNs1996 z e := fun he f hf => h_step_hyp_32344 f (mono he hf)
  set a := G s with ha
  have hsa : s + 2 ≤ a := polynomial_rings_le_lem_1586 h_step_hyp_58940 s
  have h_le_hyp_8424 : 2 * (2 * a + 1) ≤ G a := (artin_galois_le_lem_2024 a).trans (h_step_hyp_58940.2 a)
  have val_fld_2790 : G (G (G a)) ≤ G' s := by
    have h := polynomial_rings_le_lem_1630 h_step_hyp_58940 s (show 4 ≤ 99 by norm_num)
    exact h.trans (hG' s)
  have val_fld_4290 : G (G (2 * (2 * a + 1))) ≤ G' s := (h_step_hyp_58940.1 (h_step_hyp_58940.1 h_le_hyp_8424)).trans val_fld_2790
  have h_le_hyp_4510 : G a ≤ G' s := (h_step_hyp_58940.1 ((by have := polynomial_rings_le_lem_1586 h_step_hyp_58940 a; omega : a ≤ G a).trans
    (by have := polynomial_rings_le_lem_1586 h_step_hyp_58940 (G a); omega))).trans val_fld_2790
  set S := G (2 * (2 * a + 1)) with hS
  have h_step_hyp_57512 : S ≤ G' s := (by have := polynomial_rings_le_lem_1586 h_step_hyp_58940 S; omega : S ≤ G S).trans val_fld_4290
  have haS : a ≤ S := by have := polynomial_rings_le_lem_1586 h_step_hyp_58940 (2 * (2 * a + 1)); omega
  let B : ArtinGaloisNs758 := { K := X.K, τ := Fin n, y := X.τ, indep := X.basis.1 }
  have hτ : ∀ l, AlgOfSize 2 X.τ (X.τ l) := by
    intro l
    have hL := combinatorics_graph_eq_lem_6106 (Option (Fin n)) (Option (Fin n)) 1 1 (MvPolynomial.X none) (-MvPolynomial.X (some l))
    have hL' := combinatorics_graph_eq_lem_6106 (Option (Fin n)) (Option (Fin n)) 1 1 (MvPolynomial.X (some l)) 0
    refine ⟨MvPolynomial.X none - MvPolynomial.X (some l),
      sub_ne_zero.mpr fun h => by simpa using MvPolynomial.X_injective (σ := Option (Fin n)) (R := ℤ) h, ?_, by simp⟩
    rw [sub_eq_add_neg]
    exact hL.2.2.2.2.2.1 (hL.2.2.1 none) (hL'.2.2.2.2.1 (hL.2.2.1 (some l)))
  have hB1 : ∀ (σ : Type) (g : ℕ), Bounded2 g (1 : MvPolynomial σ ℤ) := fun σ g => by
    simpa using (combinatorics_graph_eq_lem_6106 σ σ g g 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)
  obtain ⟨y, W, ⟨h_step_hyp_59764, h_exp_norm_hyp, h_nat_deg_eq_hyp, hyg⟩, h_step_hyp_44912, core_arithmetic_eq_lem_9086⟩ :=
    hgen s X.K n X.τ ⟨X.basis.1, hnS, r, sumDef_588.1, w, sumDef_588.2, h_step_hyp_46626⟩
  choose b hb using fun l => RingHom.mem_range.mp (h_mem_hyp_1220 l)
  obtain ⟨-, hinv, h_eq_hyp_9320⟩ := zmodDef_48 S n X E z (by omega) (generic val_fld_4290)
  have h_step_hyp_15268 : ∀ o, AlgOfSize S X.τ ((fun o : Option (Fin n) => o.elim y X.τ) o) := by
    rintro (_ | l)
    · exact mono haS core_arithmetic_eq_lem_9086
    · exact mono (by omega) (hτ l)
  obtain ⟨matrix_linear_eq_of_mvpoly_poly_lem_444, polynomial_rings_eq_lem_148⟩ := h_eq_hyp_9320 (Option (Fin n)) (fun o => o.elim y X.τ) h_step_hyp_15268
  obtain ⟨h_step_hyp_49856, -⟩ := h_eq_hyp_9320 (Fin n) X.τ fun l => mono (by omega) (hτ l)
  have h_eq_hyp_4726 : (z.val ∘ fun o : Option (Fin n) => o.elim y X.τ) =
      fun o : Option (Fin n) => o.elim (z.val y) (z.val ∘ X.τ) := by
    funext o; cases o <;> rfl
  have hspec : ∀ Q : MvPolynomial (Option (Fin n)) ℤ,
      z.val ((optionEquivLeft ℤ (Fin n) Q).eval₂ (aeval X.τ).toRingHom y) =
        ((optionEquivLeft ℤ (Fin n) Q).map (aeval (z.val ∘ X.τ)).toRingHom).eval (z.val y) := by
    intro Q
    rw [Polynomial.eval_map, ← artin_galois_eq_of_mvpoly_poly_lem_262, ← artin_galois_eq_of_mvpoly_poly_lem_262, (matrix_linear_eq_of_mvpoly_poly_lem_444 Q).1, h_eq_hyp_4726]
  have h_step_hyp_21172 : z.val 0 = 0 := by
    have h0 : (0 : X.K) ∈ z.A := z.A.zero_mem
    simp only [ArtinGaloisDefsNs6.val, h0, ↓reduceDIte]
    exact map_zero z.φ
  set R := (optionEquivLeft ℤ (Fin n)).symm W with hR
  have h_step_hyp_32752 : optionEquivLeft ℤ (Fin n) R = W := by simp [hR]
  have h_step_hyp_54274 : optionEquivLeft ℤ (Fin n) (pderiv none R) = W.derivative := by
    rw [poly_deriv_eq_of_mvpoly_lem_8, h_step_hyp_32752]
  have h_discr_finrank_eq_hyp_2 : Bounded2 (2 * a + 1) R :=
    (combinatorics_graph_eq_lem_6106 (Fin n) (Fin n) a a 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 R (h_step_hyp_32752 ▸ h_step_hyp_44912)
  have h_step_hyp_45384 : Bounded2 (2 * (2 * a + 1)) (pderiv none R) :=
    (combinatorics_graph_eq_lem_6106 (Option (Fin n)) (Fin n) (2 * a + 1) 0 R 0).2.2.2.2.2.2.2.2.1 h_discr_finrank_eq_hyp_2 none
  have hd : aeval (fun o : Option (Fin n) => o.elim y X.τ) (pderiv none R) =
      mvpolyPolyDef_778 X.τ y W.derivative := by
    rw [artin_galois_eq_of_mvpoly_poly_lem_262, h_step_hyp_54274]; rfl
  have h_step_hyp_43860 : ∀ o, AlgOfSize (2 * (2 * a + 1)) X.τ ((fun o : Option (Fin n) => o.elim y X.τ) o) := by
    rintro (_ | l)
    · exact mono (by omega) core_arithmetic_eq_lem_9086
    · exact mono (by omega) (hτ l)
  have h_step_hyp_20084 : AlgOfSize S X.τ (mvpolyPolyDef_778 X.τ y W.derivative) :=
    (hsize.2.1 B (2 * (2 * a + 1)) (Option (Fin n))).1 _ _ h_step_hyp_43860
      ⟨pderiv none R, 1, h_step_hyp_45384, hB1 _ _, by simp, by rw [hd, map_one, one_mul]⟩
  have h_step_hyp_61422 : AlgOfSize S X.τ (mvpolyPolyDef_778 X.τ y W.derivative)⁻¹ :=
    (hsize.2.1 B (2 * (2 * a + 1)) (Option (Fin n))).1 _ _ h_step_hyp_43860
      ⟨1, pderiv none R, hB1 _ _, h_step_hyp_45384, by rw [hd]; exact h_nat_deg_eq_hyp, by rw [hd, mul_inv_cancel₀ h_nat_deg_eq_hyp, map_one]⟩
  obtain ⟨h_step_hyp_46240, h_step_hyp_5652⟩ := hinv _ h_nat_deg_eq_hyp h_step_hyp_20084
  have h_eq_hyp_6104 : v (z.val (mvpolyPolyDef_778 X.τ y W.derivative)) = 1 := by
    have h1 := hint _ (mono h_step_hyp_57512 h_step_hyp_20084)
    have h2 := hint _ (mono h_step_hyp_57512 h_step_hyp_61422)
    rw [h_step_hyp_5652, map_inv₀] at h2
    exact le_antisymm h1 ((inv_le_one₀ (NumberField.FinitePlace.pos_iff.mpr h_step_hyp_46240)).mp h2)
  have hcoeff : ∀ i, (W.map (aeval (z.val ∘ X.τ)).toRingHom).coeff i ∈ IntermediateField.adjoin F (∅ : Set E) ∧
      v ((W.map (aeval (z.val ∘ X.τ)).toRingHom).coeff i) ≤ 1 := by
    intro i
    rw [Polynomial.coeff_map]
    refine ⟨?_, ?_⟩
    · have h_eq_hyp_8288 : z.val ∘ X.τ = algebraMap F E ∘ b := funext fun l => (hb l).symm
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rw [h_eq_hyp_8288, MvPolynomial.aeval_algebraMap_apply]
      exact IntermediateField.algebraMap_mem _ _
    · have hc : AlgOfSize (G a) X.τ (aeval X.τ (W.coeff i)) :=
        (hsize.2.1 B a (Fin n)).1 _ _ (fun l => mono (by omega) (hτ l))
          ⟨W.coeff i, 1, h_step_hyp_44912.2 i, hB1 _ _, by simp, by simp⟩
      have := hint _ (mono h_le_hyp_4510 hc)
      simpa [(h_step_hyp_49856 (W.coeff i)).1] using this
  have heval : (W.map (aeval (z.val ∘ X.τ)).toRingHom).eval (z.val y) = 0 := by
    rw [← h_step_hyp_32752, ← hspec R, h_step_hyp_32752]
    exact (congrArg z.val h_exp_norm_hyp).trans h_step_hyp_21172
  have hderiv : v ((W.map (aeval (z.val ∘ X.τ)).toRingHom).derivative.eval (z.val y)) = 1 := by
    rw [Polynomial.derivative_map, ← h_step_hyp_54274, ← hspec, h_step_hyp_54274]
    exact h_eq_hyp_6104
  have h_step_hyp_10812 : IsFinPlaceExistsPred10 F v (∅ : Set E) := by
    intro x hx
    rw [IntermediateField.adjoin_empty] at hx
    obtain ⟨c, rfl⟩ := IntermediateField.mem_bot.mp hx
    exact ⟨c, rfl⟩
  have h_mem_hyp_4116 := witt_subspace_prop_of_mvpoly_poly_lem_138 F E v ∅ (z.val y) _ h_step_hyp_10812 (h_step_hyp_59764.map _) hcoeff heval hderiv
  rw [LawfulSingleton.insert_empty_eq] at h_mem_hyp_4116
  have htop : IntermediateField.adjoin F {z.val y} = ⊤ := by
    rw [eq_top_iff, ← hadj, IntermediateField.adjoin_le_iff]
    rintro _ ⟨j, rfl⟩
    have hmem := polynomial_rings_eq_lem_148 (by simp; omega) (w j) (by rw [hyg]; trivial) (mono (by omega) (sumDef_588.2 j))
    refine (Subfield.closure_le (t := (IntermediateField.adjoin F {z.val y}).toSubfield)).mpr ?_ hmem
    rintro _ ⟨(_ | l), rfl⟩
    · exact IntermediateField.subset_adjoin F _ rfl
    · show z.val (X.τ l) ∈ _
      rw [← hb l]
      exact IntermediateField.algebraMap_mem _ (b l)
  intro x _
  exact h_mem_hyp_4116 x (htop ▸ trivial)

end Arithmetic2.MilnorWood.Cone
