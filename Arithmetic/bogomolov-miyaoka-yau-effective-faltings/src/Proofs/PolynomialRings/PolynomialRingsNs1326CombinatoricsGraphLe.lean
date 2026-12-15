module
public import Proofs.PolynomialRings.LogCotangentPolynomialRingsEqPart11
public import Proofs.ArtinGalois.ArtinGaloisNs594ArtinGaloisEq
public import Proofs.PolynomialRings.ArtinGaloisNs1152MvpolyPolySupp
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.PolynomialRingsNs1326
open MvPolynomial Arithmetic2.V.EffectiveForm

private theorem combinatorics_graph_le_lem_1332 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (M : ℕ) :
    M ≤ G M ∧ 2 * M + 1 ≤ G M ∧ (M + 1) ^ (M + 1) ≤ G M := by
  have h2 : (M + 2) ^ 2 ≤ (M + 2) ^ (M + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h3 : (M + 1) ^ (M + 1) ≤ (M + 2) ^ (M + 2) :=
    (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have val_fld_4718 := hG.2 M
  refine ⟨?_, ?_, h3.trans val_fld_4718⟩ <;> nlinarith

private theorem polynomial_rings_eq_lem_5134 {E : Type} [CommRing E] {M : ℕ} {w : E}
    (h : Exceptional M fun _ : Unit => w) : AlgOfSize M (fun i : Empty => i.elim) w := by
  obtain ⟨H, hH, hb, hz⟩ := h
  have hinj : Function.Injective (fun _ : Unit => (none : Option Empty)) := fun _ _ _ => rfl
  refine ⟨rename (fun _ => none) H, fun h0 => hH (rename_injective _ hinj (by rw [h0, map_zero])),
    hb.rename _, ?_⟩
  rw [aeval_rename]
  exact hz

theorem polynomial_rings_eq_of_mvpoly_poly_lem_926 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (hT : PolynomialRingsNs54 G) {E : Type} [Field E] [CharZero E]
    {P : Type} (W : P → E) {M : ℕ} (hW : ∀ i, Exceptional M fun _ : Unit => W i)
    {A B : MvPolynomial P ℤ}
    (hA : Bounded2 M A) (hB : Bounded2 M B) (hB0 : aeval W B ≠ 0) :
    Exceptional (G^[2] M) fun _ : Unit => aeval W A / aeval W B := by
  let B₀ : ArtinGaloisNs758 := @ArtinGaloisNs758.mk E _ _ Empty _ (fun i => i.elim) algebraicIndependent_empty_type
  have hx : AlgOfSize (G M) B₀.y (aeval W A / aeval W B) :=
    (hT.1.2.1 B₀ M P).1 W _ (fun i => polynomial_rings_eq_lem_5134 (hW i))
      ⟨A, B, hA, hB, hB0, by field_simp⟩
  exact (ArtinGaloisNs594.artin_galois_eq_lem_9264 hx).mono
    ((core_arithmetic_eq_lem_4820 G hG).2.2.2.1 1 2 M M (by norm_num) le_rfl)

private def supp_coeff_deg_le_lem {A : Type} [CommRing A] {r : ℕ} (o : Fin (r + 1)) (N : ℕ)
    (q : MvPolynomial (Fin (r + 1)) A) : MvPolynomial (Fin (r + 1)) A :=
  ∑ j ∈ Finset.range (q.totalDegree + 1), X o ^ (N - j) * homogeneousComponent j q

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_1004 {A : Type} [CommRing A] {r : ℕ} (o : Fin (r + 1))
    {N : ℕ} {q : MvPolynomial (Fin (r + 1)) A} (hN : q.totalDegree ≤ N) :
    (supp_coeff_deg_le_lem o N q).IsHomogeneous N := by
  apply IsHomogeneous.sum
  intro j hj
  have h_le_hyp_8252 : j ≤ N := le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hN
  have := ((isHomogeneous_X A o).pow (N - j)).mul (homogeneousComponent_isHomogeneous j q)
  rwa [one_mul, Nat.sub_add_cancel h_le_hyp_8252] at this

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_114 {A E R : Type} [CommRing A] [CommRing E] [CommRing R]
    [Algebra E R] {r : ℕ} (φ : A →+* E) (o : Fin (r + 1)) (N : ℕ) (q : MvPolynomial (Fin (r + 1)) A)
    (x : Fin (r + 1) → R) (hx : x o = 1) :
    aeval x (map φ (supp_coeff_deg_le_lem o N q)) = aeval x (map φ q) := by
  conv_rhs => rw [← sum_homogeneousComponent q]
  simp [supp_coeff_deg_le_lem, map_sum, hx]

private theorem coeff_exists_of_mvpoly_poly_lem_26 {A : Type} [CommRing A] {r : ℕ} (o : Fin (r + 1)) (N : ℕ)
    (q : MvPolynomial (Fin (r + 1)) A) (α : Fin (r + 1) →₀ ℕ) (j : ℕ) :
    (X o ^ (N - j) * homogeneousComponent j q).coeff α = 0 ∨
      ∃ β, (X o ^ (N - j) * homogeneousComponent j q).coeff α = q.coeff β := by
  classical
  rw [X_pow_eq_monomial, coeff_monomial_mul', coeff_homogeneousComponent]
  split_ifs
  · exact Or.inr ⟨_, one_mul _⟩
  · exact Or.inl (mul_zero _)
  · exact Or.inl rfl

private theorem coeff_tot_deg_prop_of_mvpoly_poly_lem {P : Type} {r : ℕ} (o : Fin (r + 1)) (N : ℕ) {M : ℕ}
    {q : MvPolynomial (Fin (r + 1)) (MvPolynomial P ℤ)} (hq : ∀ β, Bounded2 M (q.coeff β))
    (α : Fin (r + 1) →₀ ℕ) :
    Bounded2 (M + (q.totalDegree + 1)) ((supp_coeff_deg_le_lem o N q).coeff α) := by
  rw [supp_coeff_deg_le_lem, coeff_sum]
  have h := Bounded2.core_arithmetic_prop_lem_8 (g := M) (Finset.range (q.totalDegree + 1))
    (fun j => (X o ^ (N - j) * homogeneousComponent j q).coeff α) fun j _ => by
      rcases coeff_exists_of_mvpoly_poly_lem_26 o N q α j with h | ⟨β, h⟩
      · rw [h]; exact mvpoly_poly_le_lem_90 M
      · rw [h]; exact hq β
  rwa [Finset.card_range] at h

private theorem tot_deg_le_of_mvpoly_poly_lem_360 {σ τ : Type} {g : ℕ} {R : MvPolynomial (σ ⊕ τ) ℤ}
    (hR : Bounded2 g R) :
    (sumAlgEquiv ℤ σ τ R).totalDegree ≤ g := by
  refine Finset.sup_le fun m hm => ?_
  obtain ⟨n, hn⟩ := MvPolynomial.ne_zero_iff.mp (mem_support_iff.mp hm)
  rw [PolynomialRingsNs10.ArtinGaloisNs1152.coeff_eq_of_mvpoly_poly_lem_292] at hn
  refine le_trans ?_ ((le_totalDegree (mem_support_iff.mpr hn)).trans hR.1)
  rw [PolynomialRingsNs10.ArtinGaloisNs1152.polynomial_rings_eq_lem_46]
  exact Nat.le_add_right _ _

private theorem card_supp_le_of_mvpoly_poly_lem_30 {E : Type} [CommRing E] {r N : ℕ} {f : MvPolynomial (Fin (r + 1)) E}
    (hf : f.IsHomogeneous N) : f.support.card ≤ (N + 1) ^ (r + 1) := by
  classical
  have hsub : f.support ⊆ (Finset.univ : Finset (Fin (r + 1) → Fin (N + 1))).image
      fun v => Finsupp.equivFunOnFinite.symm fun i => (v i : ℕ) := by
    intro α hα
    refine Finset.mem_image.mpr ⟨fun i => ⟨α i, Nat.lt_succ_of_le ?_⟩, Finset.mem_univ _, ?_⟩
    · exact (monomial_le_degreeOf i hα).trans
        ((degreeOf_le_totalDegree f i).trans hf.totalDegree_le)
    · ext i; simp
  calc f.support.card ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_image_le
    _ = (N + 1) ^ (r + 1) := by simp

theorem mvpoly_poly_exists_lem_232 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (hT : PolynomialRingsNs54 G) {E : Type} [Field E]
    [CharZero E] {r : ℕ} {P : Type} (W : P → E) {M : ℕ}
    (hW : ∀ i, Exceptional M fun _ : Unit => W i)
    (U : Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ P) ℤ) (hU : ∀ l, Bounded2 M (U l))
    (hr : r + 1 ≤ M)
    {PolynomialRingsNs654 : MvPolynomial P ℤ} (h_det_hyp_42 : Bounded2 M PolynomialRingsNs654) (hμ : aeval W PolynomialRingsNs654 ≠ 0) (o : Fin (r + 1)) :
    ∃ (N : ℕ) (f : Fin (r + 1) → MvPolynomial (Fin (r + 1)) E) (V : Finset E),
      PolynomialRingsNs2214 (G^[3] M) V ∧
      (∀ l α, (f l).coeff α ∈ V) ∧ (∀ l, (f l).IsHomogeneous N) ∧
      ∀ (R : Type) [CommRing R] [Algebra E R] (x : Fin (r + 1) → R), x o = 1 → ∀ l,
        aeval x (f l) = algebraMap E R (aeval W PolynomialRingsNs654)⁻¹ *
          aeval (Sum.elim x fun i => algebraMap E R (W i)) (U l) := by
  classical
  obtain ⟨h_step_hyp_13306, h_step_hyp_36464, h_exp_le_hyp_94⟩ := combinatorics_graph_le_lem_1332 hG M
  have h_le_hyp_12564 : G M ≤ G^[3] M := (core_arithmetic_eq_lem_4820 G hG).2.2.2.1 1 3 M M (by norm_num) le_rfl
  have h_step_hyp_24324 : ∀ l, (sumAlgEquiv ℤ (Fin (r + 1)) P (U l)).totalDegree ≤ M := fun l =>
    tot_deg_le_of_mvpoly_poly_lem_360 (hU l)
  obtain ⟨f, hfd⟩ : ∃ f : Fin (r + 1) → MvPolynomial (Fin (r + 1)) E, ∀ l, f l = C (aeval W PolynomialRingsNs654)⁻¹ *
      map (aeval (R := ℤ) W : MvPolynomial P ℤ →+* E)
        (supp_coeff_deg_le_lem o M (sumAlgEquiv ℤ (Fin (r + 1)) P (U l))) :=
    ⟨_, fun _ => rfl⟩
  have hf : ∀ l, (f l).IsHomogeneous M := fun l => by
    rw [hfd]; exact ((polynomial_rings_prop_of_mvpoly_poly_lem_1004 o (h_step_hyp_24324 l)).map _).C_mul _
  have hcoeff : ∀ l α, Exceptional (G^[3] M) fun _ : Unit => (f l).coeff α := by
    intro l α
    have hb : Bounded2 (G M) ((supp_coeff_deg_le_lem o M (sumAlgEquiv ℤ (Fin (r + 1)) P (U l))).coeff α) :=
      (coeff_tot_deg_prop_of_mvpoly_poly_lem o M
        (fun β => PolynomialRingsNs10.ArtinGaloisNs1152.coeff_prop_of_mvpoly_poly_lem_66 (hU l) β) α).mono
        (by have := h_step_hyp_24324 l; omega)
    have core_arithmetic_eq_lem_15176 : (f l).coeff α =
        aeval W ((supp_coeff_deg_le_lem o M (sumAlgEquiv ℤ (Fin (r + 1)) P (U l))).coeff α) /
          aeval W PolynomialRingsNs654 := by
      rw [hfd, coeff_C_mul, coeff_map, inv_mul_eq_div]
      rfl
    rw [core_arithmetic_eq_lem_15176]
    exact polynomial_rings_eq_of_mvpoly_poly_lem_926 hG hT W (fun i => (hW i).mono h_step_hyp_13306) hb (h_det_hyp_42.mono h_step_hyp_13306) hμ
  refine ⟨M, f, insert 0 (Finset.univ.biUnion fun l => (f l).support.image fun α => (f l).coeff α),
    ⟨?_, ?_⟩, ?_, hf, ?_⟩
  · have deriv_coeff_nat_deg_le_lem_6 : (r + 1) * (M + 1) ^ (r + 1) + 1 ≤ (M + 1) ^ (M + 1) := by
      have h1 : 1 ≤ (M + 1) ^ M := Nat.one_le_pow _ _ (Nat.succ_pos M)
      have h2 : (M + 1) ^ (r + 1) ≤ (M + 1) ^ M := Nat.pow_le_pow_right (Nat.succ_pos M) hr
      calc (r + 1) * (M + 1) ^ (r + 1) + 1 ≤ M * (M + 1) ^ M + (M + 1) ^ M :=
            Nat.add_le_add (Nat.mul_le_mul hr h2) h1
        _ = (M + 1) ^ (M + 1) := by ring
    calc _ ≤ (Finset.univ.biUnion fun l => (f l).support.image fun α => (f l).coeff α).card + 1 :=
          Finset.card_insert_le _ _
      _ ≤ (∑ l : Fin (r + 1), ((f l).support.image fun α => (f l).coeff α).card) + 1 := by
          gcongr; exact Finset.card_biUnion_le
      _ ≤ (∑ _l : Fin (r + 1), (M + 1) ^ (r + 1)) + 1 := by
          gcongr with l; exact Finset.card_image_le.trans (card_supp_le_of_mvpoly_poly_lem_30 (hf l))
      _ = (r + 1) * (M + 1) ^ (r + 1) + 1 := by simp
      _ ≤ G^[3] M := deriv_coeff_nat_deg_le_lem_6.trans (h_exp_le_hyp_94.trans h_le_hyp_12564)
  · intro t ht
    rcases Finset.mem_insert.mp ht with rfl | ht
    · have h1 : 1 ≤ G^[3] M :=
        (Nat.lt_of_le_of_lt (Nat.zero_le M) ((core_arithmetic_eq_lem_4820 G hG).1 M)).trans_le h_le_hyp_12564
      exact ⟨X (), X_ne_zero (), (mvpoly_poly_inj_le_lem_8 ()).mono h1, by simp⟩
    · obtain ⟨l, -, hl⟩ := Finset.mem_biUnion.mp ht
      obtain ⟨α, -, rfl⟩ := Finset.mem_image.mp hl
      exact hcoeff l α
  · intro l α
    by_cases hα : α ∈ (f l).support
    · exact Finset.mem_insert_of_mem
        (Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ _, Finset.mem_image_of_mem _ hα⟩)
    · rw [notMem_support_iff.mp hα]
      exact Finset.mem_insert_self _ _
  · intro R _ _ x hx l
    rw [hfd, map_mul, aeval_C, polynomial_rings_eq_of_mvpoly_poly_lem_114 _ o M _ x hx,
      PolynomialRingsNs10.ArtinGaloisNs1152.polynomial_rings_prop_of_mvpoly_poly_lem_734]
    rfl

end Corollaries.LogCotangent.PolynomialRingsNs1326
