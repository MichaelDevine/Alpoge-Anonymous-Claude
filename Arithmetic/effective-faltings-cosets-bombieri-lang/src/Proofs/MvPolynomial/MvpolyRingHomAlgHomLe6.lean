module
public import Proofs.MvPolynomial.MvpolyPolyRingHomEq20
public import Proofs.IntermediateField.IntermediateFieldMvpolyAlgHom20
public import Proofs.MvPolynomial.MvpolyRingHomAlgHom24
public import Proofs.General.AuxLeLemmas21

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs3869
open MvPolynomial aux_sym_5167.V.aux_sym_7037

private theorem aux_sym_5016 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (M : ℕ) :
    M ≤ G M ∧ 2 * M + 1 ≤ G M ∧ (M + 1) ^ (M + 1) ≤ G M := by
  have h2 : (M + 2) ^ 2 ≤ (M + 2) ^ (M + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h3 : (M + 1) ^ (M + 1) ≤ (M + 2) ^ (M + 2) :=
    (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have aux_sym_7803 := hG.2 M
  refine ⟨?_, ?_, h3.trans aux_sym_7803⟩ <;> nlinarith

private theorem aux_lem_23015 {E : Type} [CommRing E] {M : ℕ} {w : E}
    (h : aux_sym_6190 M fun _ : Unit => w) : aux_sym_9536 M (fun i : Empty => i.elim) w := by
  obtain ⟨H, hH, hb, hz⟩ := h
  have hinj : Function.Injective (fun _ : Unit => (none : Option Empty)) := fun _ _ _ => rfl
  refine ⟨rename (fun _ => none) H, fun h0 => hH (rename_injective _ hinj (by rw [h0, map_zero])),
    hb.rename _, ?_⟩
  rw [aeval_rename]
  exact hz

theorem aeval_of_mvpoly_lem_68 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (hT : AuxNs210 G) {E : Type} [Field E] [CharZero E]
    {P : Type} (W : P → E) {M : ℕ} (hW : ∀ i, aux_sym_6190 M fun _ : Unit => W i)
    {A B : MvPolynomial P ℤ}
    (hA : aux_sym_388 M A) (hB : aux_sym_388 M B) (hB0 : aeval W B ≠ 0) :
    aux_sym_6190 (G^[2] M) fun _ : Unit => aeval W A / aeval W B := by
  let B₀ : AuxNs1828 := @AuxNs1828.mk E _ _ Empty _ (fun i => i.elim) algebraicIndependent_empty_type
  have hx : aux_sym_9536 (G M) B₀.y (aeval W A / aeval W B) :=
    (hT.1.2.1 B₀ M P).1 W _ (fun i => aux_lem_23015 (hW i))
      ⟨A, B, hA, hB, hB0, by field_simp⟩
  exact (AuxNs1488.aux_lem_29299 hx).mono
    ((aux_lem_6251 G hG).2.2.2.1 1 2 M M (by norm_num) le_rfl)

private def aux_decl_462 {A : Type} [CommRing A] {r : ℕ} (o : Fin (r + 1)) (N : ℕ)
    (q : MvPolynomial (Fin (r + 1)) A) : MvPolynomial (Fin (r + 1)) A :=
  ∑ j ∈ Finset.range (q.totalDegree + 1), X o ^ (N - j) * homogeneousComponent j q

private theorem of_mvpoly_lem_400 {A : Type} [CommRing A] {r : ℕ} (o : Fin (r + 1))
    {N : ℕ} {q : MvPolynomial (Fin (r + 1)) A} (hN : q.totalDegree ≤ N) :
    (aux_decl_462 o N q).IsHomogeneous N := by
  apply IsHomogeneous.sum
  intro j hj
  have h_step_29609 : j ≤ N := le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hN
  have := ((isHomogeneous_X A o).pow (N - j)).mul (homogeneousComponent_isHomogeneous j q)
  rwa [one_mul, Nat.sub_add_cancel h_step_29609] at this

private theorem aeval_eq_of_mvpoly_ring_hom_lem_2 {A E R : Type} [CommRing A] [CommRing E] [CommRing R]
    [Algebra E R] {r : ℕ} (φ : A →+* E) (o : Fin (r + 1)) (N : ℕ) (q : MvPolynomial (Fin (r + 1)) A)
    (x : Fin (r + 1) → R) (hx : x o = 1) :
    aeval x (map φ (aux_decl_462 o N q)) = aeval x (map φ q) := by
  conv_rhs => rw [← sum_homogeneousComponent q]
  simp [aux_decl_462, map_sum, hx]

private theorem aux_sym_9705 {A : Type} [CommRing A] {r : ℕ} (o : Fin (r + 1)) (N : ℕ)
    (q : MvPolynomial (Fin (r + 1)) A) (α : Fin (r + 1) →₀ ℕ) (j : ℕ) :
    (X o ^ (N - j) * homogeneousComponent j q).coeff α = 0 ∨
      ∃ β, (X o ^ (N - j) * homogeneousComponent j q).coeff α = q.coeff β := by
  classical
  rw [X_pow_eq_monomial, coeff_monomial_mul', coeff_homogeneousComponent]
  split_ifs
  · exact Or.inr ⟨_, one_mul _⟩
  · exact Or.inl (mul_zero _)
  · exact Or.inl rfl

private theorem mvpoly_coeff_lem_2 {P : Type} {r : ℕ} (o : Fin (r + 1)) (N : ℕ) {M : ℕ}
    {q : MvPolynomial (Fin (r + 1)) (MvPolynomial P ℤ)} (hq : ∀ β, aux_sym_388 M (q.coeff β))
    (α : Fin (r + 1) →₀ ℕ) :
    aux_sym_388 (M + (q.totalDegree + 1)) ((aux_decl_462 o N q).coeff α) := by
  rw [aux_decl_462, coeff_sum]
  have h := aux_sym_388.aux_sym_39 (g := M) (Finset.range (q.totalDegree + 1))
    (fun j => (X o ^ (N - j) * homogeneousComponent j q).coeff α) fun j _ => by
      rcases aux_sym_9705 o N q α j with h | ⟨β, h⟩
      · rw [h]; exact mvpoly_lem_83 M
      · rw [h]; exact hq β
  rwa [Finset.card_range] at h

private theorem mvpoly_le_lem_348 {σ τ : Type} {g : ℕ} {R : MvPolynomial (σ ⊕ τ) ℤ}
    (hR : aux_sym_388 g R) :
    (sumAlgEquiv ℤ σ τ R).totalDegree ≤ g := by
  refine Finset.sup_le fun m hm => ?_
  obtain ⟨n, hn⟩ := MvPolynomial.ne_zero_iff.mp (mem_support_iff.mp hm)
  rw [AuxNs32.AuxNs2626.coeff_eq_of_mvpoly_lem_63] at hn
  refine le_trans ?_ ((le_totalDegree (mem_support_iff.mpr hn)).trans hR.1)
  rw [AuxNs32.AuxNs2626.finsupp_sum_eq_lem]
  exact Nat.le_add_right _ _

private theorem aux_le_lem_8643 {E : Type} [CommRing E] {r N : ℕ} {f : MvPolynomial (Fin (r + 1)) E}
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

theorem mvpoly_alg_hom_eq_lem_56 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (hT : AuxNs210 G) {E : Type} [Field E]
    [CharZero E] {r : ℕ} {P : Type} (W : P → E) {M : ℕ}
    (hW : ∀ i, aux_sym_6190 M fun _ : Unit => W i)
    (U : Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ P) ℤ) (hU : ∀ l, aux_sym_388 M (U l))
    (hr : r + 1 ≤ M)
    {aux_sym_2916 : MvPolynomial P ℤ} (h_step_19339 : aux_sym_388 M aux_sym_2916) (hμ : aeval W aux_sym_2916 ≠ 0) (o : Fin (r + 1)) :
    ∃ (N : ℕ) (f : Fin (r + 1) → MvPolynomial (Fin (r + 1)) E) (V : Finset E),
      AuxNs6548 (G^[3] M) V ∧
      (∀ l α, (f l).coeff α ∈ V) ∧ (∀ l, (f l).IsHomogeneous N) ∧
      ∀ (R : Type) [CommRing R] [Algebra E R] (x : Fin (r + 1) → R), x o = 1 → ∀ l,
        aeval x (f l) = algebraMap E R (aeval W aux_sym_2916)⁻¹ *
          aeval (Sum.elim x fun i => algebraMap E R (W i)) (U l) := by
  classical
  obtain ⟨h_step_11737, h_step_32180, h_step_37117⟩ := aux_sym_5016 hG M
  have h_step_45095 : G M ≤ G^[3] M := (aux_lem_6251 G hG).2.2.2.1 1 3 M M (by norm_num) le_rfl
  have h_step_21559 : ∀ l, (sumAlgEquiv ℤ (Fin (r + 1)) P (U l)).totalDegree ≤ M := fun l =>
    mvpoly_le_lem_348 (hU l)
  obtain ⟨f, hfd⟩ : ∃ f : Fin (r + 1) → MvPolynomial (Fin (r + 1)) E, ∀ l, f l = C (aeval W aux_sym_2916)⁻¹ *
      map (aeval (R := ℤ) W : MvPolynomial P ℤ →+* E)
        (aux_decl_462 o M (sumAlgEquiv ℤ (Fin (r + 1)) P (U l))) :=
    ⟨_, fun _ => rfl⟩
  have hf : ∀ l, (f l).IsHomogeneous M := fun l => by
    rw [hfd]; exact ((of_mvpoly_lem_400 o (h_step_21559 l)).map _).C_mul _
  have hcoeff : ∀ l α, aux_sym_6190 (G^[3] M) fun _ : Unit => (f l).coeff α := by
    intro l α
    have hb : aux_sym_388 (G M) ((aux_decl_462 o M (sumAlgEquiv ℤ (Fin (r + 1)) P (U l))).coeff α) :=
      (mvpoly_coeff_lem_2 o M
        (fun β => AuxNs32.AuxNs2626.coeff_of_mvpoly_lem_27 (hU l) β) α).mono
        (by have := h_step_21559 l; omega)
    have aux_sym_6589 : (f l).coeff α =
        aeval W ((aux_decl_462 o M (sumAlgEquiv ℤ (Fin (r + 1)) P (U l))).coeff α) /
          aeval W aux_sym_2916 := by
      rw [hfd, coeff_C_mul, coeff_map, inv_mul_eq_div]
      rfl
    rw [aux_sym_6589]
    exact aeval_of_mvpoly_lem_68 hG hT W (fun i => (hW i).mono h_step_11737) hb (h_step_19339.mono h_step_11737) hμ
  refine ⟨M, f, insert 0 (Finset.univ.biUnion fun l => (f l).support.image fun α => (f l).coeff α),
    ⟨?_, ?_⟩, ?_, hf, ?_⟩
  · have aux_sym_5406 : (r + 1) * (M + 1) ^ (r + 1) + 1 ≤ (M + 1) ^ (M + 1) := by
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
          gcongr with l; exact Finset.card_image_le.trans (aux_le_lem_8643 (hf l))
      _ = (r + 1) * (M + 1) ^ (r + 1) + 1 := by simp
      _ ≤ G^[3] M := aux_sym_5406.trans (h_step_37117.trans h_step_45095)
  · intro t ht
    rcases Finset.mem_insert.mp ht with rfl | ht
    · have h1 : 1 ≤ G^[3] M :=
        (Nat.lt_of_le_of_lt (Nat.zero_le M) ((aux_lem_6251 G hG).1 M)).trans_le h_step_45095
      exact ⟨X (), X_ne_zero (), (mvpoly_lem_226 ()).mono h1, by simp⟩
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
    rw [hfd, map_mul, aeval_C, aeval_eq_of_mvpoly_ring_hom_lem_2 _ o M _ x hx,
      AuxNs32.AuxNs2626.mvpoly_alg_hom_lem_21]
    rfl

end AuxNs3019.AuxNs3294.AuxNs3869
