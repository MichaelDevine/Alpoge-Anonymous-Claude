module
public import Proofs.MvPolynomial.MvpolyPolyIdealMem
public import Proofs.MvPolynomial.MvpolyMatrixDet78
public import Proofs.Derivation.DerivationMvpolyMatrix44

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial

variable {g M : ℕ}

namespace AuxNs3551

variable (P : AuxNs3551 g M)

abbrev aux_decl_310 : Type := MvPolynomial P.AuxNs73 ℤ ⧸ P.aux_decl_323

theorem aeval_iff_of_mvpoly_lem_2 (G : MvPolynomial P.AuxNs73 ℤ) : G ∈ P.aux_decl_323 ↔ aeval P.auxDef_10981 G = 0 :=
  RingHom.mem_ker

private theorem aeval_mem_lem_8 (G : MvPolynomial P.AuxNs73 ℤ) {S : Set (aux_sym_10545 g)}
    (hS : Set.range P.auxDef_10981 ⊆ S) : aeval P.auxDef_10981 G ∈ Algebra.adjoin ℚ S := by
  induction G using MvPolynomial.induction_on with
  | C n =>
    rw [aeval_C, algebraMap_int_eq, eq_intCast]
    exact intCast_mem _ n
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p v hp => rw [map_mul, aeval_X]; exact mul_mem hp (Algebra.subset_adjoin (hS ⟨v, rfl⟩))

private theorem alg_hom_mem_lem_45 {F : aux_sym_765 g} (hF : F ∈ aux_sym_7552 g M) {S : Set (aux_sym_10545 g)}
    (hS : Set.range P.auxDef_10981 ⊆ S) : algebraMap (aux_sym_765 g) (aux_sym_10545 g) F ∈ Algebra.adjoin ℚ S := by
  obtain ⟨n, G, hn, hG⟩ := P.aeval_lem_21 hF
  have h := P.aeval_mem_lem_8 G hS
  rw [hG] at h
  have hn' : (n : ℚ)⁻¹ • ((n : aux_sym_10545 g) * algebraMap (aux_sym_765 g) (aux_sym_10545 g) F) =
      algebraMap (aux_sym_765 g) (aux_sym_10545 g) F := by
    rw [Algebra.smul_def, ← mul_assoc, ← map_natCast (algebraMap ℚ (aux_sym_10545 g)) n, ← map_mul,
      inv_mul_cancel₀ (by exact_mod_cast hn.ne'), map_one, one_mul]
  rw [← hn']
  exact Subalgebra.smul_mem _ h _

private theorem aux_sym_5262 (f : Frame g M) (i : optionDef_95 g) {F : aux_sym_765 g}
    (hF : F ∈ aux_sym_7552 g M) {S : Set (aux_sym_10545 g)} (hS : Set.range P.auxDef_10981 ⊆ S) :
    ((Matrix.of fun a j : optionDef_95 g => aux_sym_2545 a (P.auxDef_10981 (Sum.inl (f j)))).updateCol i
      fun a => aux_sym_2545 a (algebraMap (aux_sym_765 g) (aux_sym_10545 g) F)).det ∈ Algebra.adjoin ℚ S := by
  have heq : (Matrix.of fun a j : optionDef_95 g => aux_sym_2545 a (P.auxDef_10981 (Sum.inl (f j)))).updateCol i
      (fun a => aux_sym_2545 a (algebraMap (aux_sym_765 g) (aux_sym_10545 g) F)) =
      Matrix.of fun a j => aux_sym_2545 a (algebraMap (aux_sym_765 g) (aux_sym_10545 g)
        (Function.update (fun s => aux_sym_3115 M (f s)) i F j)) := by
    ext a j
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj, auxDef_10981]
  rw [heq, matrix_det_lem_38]
  exact P.alg_hom_mem_lem_45 (aux_mem_lem_673 hF f i) hS

private theorem injective_of_mvpoly_alg_hom_lem {c : ℕ} (W : Frame g M → MvPolynomial P.AuxNs73 ℤ)
    (hW : ∀ f, aeval P.auxDef_10981 (W f) = c * algebraMap (aux_sym_765 g) (aux_sym_10545 g) (auxDef_10476 M f))
    {f : Frame g M} (hf : W f ∉ P.aux_decl_323) : Function.Injective f := by
  intro i j hij
  by_contra aux_sym_8036
  apply hf
  rw [aeval_iff_of_mvpoly_lem_2, hW]
  have h := matrix_det_lem_38 (fun s => aux_sym_3115 M (f s))
  rw [Matrix.det_zero_of_column_eq aux_sym_8036 (fun a => by simp only [Matrix.of_apply, hij])] at h
  change (c : aux_sym_10545 g) * algebraMap (aux_sym_765 g) (aux_sym_10545 g) (cardDef_99 fun s => aux_sym_3115 M (f s)) = 0
  rw [← h, mul_zero]

private theorem of_ring_hom_lem_7 {R S : Type*} [CommRing R] [CommRing S] [Subsingleton S]
    (f : R →+* S) : f.Etale := by
  let := f.toAlgebra
  exact RingHom.etale_algebraMap.2 inferInstance

private theorem mvpoly_matrix_eq_lem_2 {V : Type*} [DecidableEq V] [Fintype V] {s s' : Finset V} (h : s = s')
    (e : (sᶜ : Finset V) → MvPolynomial V ℤ) :
    ∃ e' : (s'ᶜ : Finset V) → MvPolynomial V ℤ, Set.range e' = Set.range e ∧
      (Matrix.of fun i j : (s'ᶜ : Finset V) => pderiv (j : V) (e' i)).det =
        (Matrix.of fun i j : (sᶜ : Finset V) => pderiv (j : V) (e i)).det := by
  subst h
  exact ⟨e, rfl, rfl⟩

theorem aux_lem_15981 (hfin : submoduleFinsetDef_6 g M) (aux_sym_6778 : cardDef_86 g M)
    (h_step_3470 : matrixIdealComplexDef g M) {c : ℕ} (hc : 0 < c) (W : Frame g M → MvPolynomial P.AuxNs73 ℤ)
    (h_step_21476 : ∀ f, (W f).IsWeightedHomogeneous P.aux_sym_257 (auxDef_4242 g))
    (hW : ∀ f, aeval P.auxDef_10981 (W f) = c * algebraMap (aux_sym_765 g) (aux_sym_10545 g) (auxDef_10476 M f))
    (D : (Fin g → aux_sym_10374 g M) → MvPolynomial P.AuxNs73 ℤ)
    (h_step_39816 : ∀ E, (D E).IsWeightedHomogeneous P.aux_sym_257 (g + 2))
    (hD : ∀ E, aeval P.auxDef_10981 (D E) = c * algebraMap (aux_sym_765 g) (aux_sym_10545 g) (matrixDetDef_33 M E))
    {r : ℕ} (ch : Fin r → MvPolynomial P.AuxNs73 ℤ)
    (h_step_54433 : ∀ k, (ch k).IsWeightedHomogeneous P.aux_sym_257 (4 ^ g))
    (hch : ∀ k, ∃ n : (aux_sym_10374 g 2 → aux_sym_10374 g M) → ℤ,
      (∀ σ, n σ ≠ 0 → auxDef_13019 σ) ∧
        aeval P.auxDef_10981 (ch k) = algebraMap (aux_sym_765 g) (aux_sym_10545 g) (sumDef_171 M n)) :
    ∃ (a : ℤ) (m : ℕ) (aux_sym_7565 : Fin m → Fin r × Frame g M × (Fin g → aux_sym_10374 g M))
      (eqn : ∀ α, ((Finset.univ.image fun i => (Sum.inl ((aux_sym_7565 α).2.1 i) : P.AuxNs73))ᶜ : Finset P.AuxNs73) →
        MvPolynomial P.AuxNs73 ℤ)
      (Δ : Fin m → MvPolynomial P.AuxNs73 ℤ), a ≠ 0 ∧
      (∀ α i, eqn α i ∈ P.aux_decl_323) ∧ (∀ α, ∃ e, (Δ α).IsWeightedHomogeneous P.aux_sym_257 e) ∧
      (∀ α, (Matrix.of fun i j :
        ((Finset.univ.image fun i => (Sum.inl ((aux_sym_7565 α).2.1 i) : P.AuxNs73))ᶜ : Finset P.AuxNs73) =>
          pderiv (j : P.AuxNs73) (eqn α i)).det ∣ Δ α) ∧
      (∀ α, ∀ G ∈ P.aux_decl_323, Δ α * G ∈ Ideal.span (Set.range (eqn α))) ∧
      (∀ α, W (aux_sym_7565 α).2.1 ∉ P.aux_decl_323 ∧ D (aux_sym_7565 α).2.2 ∉ P.aux_decl_323 ∧
        C a * (ch (aux_sym_7565 α).1 * D (aux_sym_7565 α).2.2 * W (aux_sym_7565 α).2.1) ∣ Δ α) ∧
      (∀ k f E, C a * (ch k * D E * W f) ∈ (P.aux_decl_323 ⊔ Ideal.span (Set.range Δ)).radical) ∧
      ∀ k f E, (aeval fun i : optionDef_95 g => algebraMap P.aux_decl_310
          (Localization.Away (Ideal.Quotient.mk P.aux_decl_323 (C a * (ch k * D E * W f))))
          (Ideal.Quotient.mk P.aux_decl_323 (X (Sum.inl (f i)))) :
        MvPolynomial (optionDef_95 g) ℤ →ₐ[ℤ]
          Localization.Away (Ideal.Quotient.mk P.aux_decl_323 (C a * (ch k * D E * W f)))).toRingHom.Etale := by
  classical
  let t : Fin r × Frame g M × (Fin g → aux_sym_10374 g M) → MvPolynomial P.AuxNs73 ℤ :=
    fun x => ch x.1 * D x.2.2 * W x.2.1
  let Φ := {x : Fin r × Frame g M × (Fin g → aux_sym_10374 g M) // t x ∉ P.aux_decl_323}
  have h_step_39242 : ∀ l : Φ, W l.1.2.1 ∉ P.aux_decl_323 := fun l h => l.2 (P.aux_decl_323.mul_mem_left _ h)
  have h_step_32580 : ∀ l : Φ, D l.1.2.2 ∉ P.aux_decl_323 := fun l h =>
    l.2 (P.aux_decl_323.mul_mem_right (W l.1.2.1) (P.aux_decl_323.mul_mem_left (ch l.1.1) h))
  let fr : Φ → optionDef_95 g ↪ P.AuxNs73 := fun l =>
    ⟨fun i => Sum.inl (l.1.2.1 i), Sum.inl_injective.comp (P.injective_of_mvpoly_alg_hom_lem W hW (h_step_39242 l))⟩
  have aux_sym_1515 : ∀ l : Φ, aeval P.auxDef_10981 (t l.1) ≠ 0 := fun l h => l.2 ((P.aeval_iff_of_mvpoly_lem_2 _).2 h)
  let t' : Φ → aux_sym_10545 g := fun l => (aeval P.auxDef_10981 (t l.1))⁻¹
  have ht' : ∀ l, aeval P.auxDef_10981 (t l.1) * t' l = 1 := fun l => mul_inv_cancel₀ (aux_sym_1515 l)
  let S : Φ → Set (aux_sym_10545 g) := fun l => insert (t' l) (Set.range P.auxDef_10981)
  have hsub : ∀ l, Set.range P.auxDef_10981 ⊆ S l := fun l => Set.subset_insert _ _
  let w : Φ → aux_sym_10545 g := fun l =>
    (c : aux_sym_10545 g) * aeval P.auxDef_10981 (ch l.1.1) * aeval P.auxDef_10981 (D l.1.2.2) * t' l
  have hw : ∀ l, w l ∈ Algebra.adjoin ℚ (S l) := fun l =>
    mul_mem (mul_mem (mul_mem (natCast_mem _ c) (P.aeval_mem_lem_8 _ (hsub l)))
      (P.aeval_mem_lem_8 _ (hsub l))) (Algebra.subset_adjoin (Set.mem_insert _ _))
  have h_step_47478 : ∀ l : Φ, (Matrix.of fun a j => aux_sym_2545 a (P.auxDef_10981 (fr l j))) =
      Matrix.of fun a j : optionDef_95 g => aux_sym_2545 a (P.auxDef_10981 (Sum.inl (l.1.2.1 j))) :=
    fun l => rfl
  have aux_sym_6395 : ∀ l, w l * (Matrix.of fun a j => aux_sym_2545 a (P.auxDef_10981 (fr l j))).det = 1 := by
    intro l
    have hm : (Matrix.of fun a j : optionDef_95 g => aux_sym_2545 a (P.auxDef_10981 (Sum.inl (l.1.2.1 j)))) =
        Matrix.of fun a j => aux_sym_2545 a
          (algebraMap (aux_sym_765 g) (aux_sym_10545 g) ((fun s => aux_sym_3115 M (l.1.2.1 s)) j)) := by
      ext a j; simp [auxDef_10981]
    rw [h_step_47478, hm, matrix_det_lem_38]
    have hf : algebraMap (aux_sym_765 g) (aux_sym_10545 g) (cardDef_99 fun s => aux_sym_3115 M (l.1.2.1 s)) =
        algebraMap (aux_sym_765 g) (aux_sym_10545 g) (auxDef_10476 M l.1.2.1) := rfl
    have h1 := ht' l
    simp only [t, map_mul, hW] at h1
    rw [hf]
    simp only [w]
    linear_combination h1
  have hinv : ∀ l : Φ, (aeval P.auxDef_10981 (ch l.1.1))⁻¹ ∈ Algebra.adjoin ℚ (S l) := by
    intro l
    have h1 := ht' l
    simp only [t, map_mul] at h1
    have h2 : (aeval P.auxDef_10981 (D l.1.2.2) * aeval P.auxDef_10981 (W l.1.2.1) * t' l) *
        aeval P.auxDef_10981 (ch l.1.1) = 1 := by linear_combination h1
    rw [← eq_inv_of_mul_eq_one_left h2]
    exact mul_mem (mul_mem (P.aeval_mem_lem_8 _ (hsub l)) (P.aeval_mem_lem_8 _ (hsub l)))
      (Algebra.subset_adjoin (Set.mem_insert _ _))
  have hs : ∀ l v i, ((Matrix.of fun a j => aux_sym_2545 a (P.auxDef_10981 (fr l j))).updateCol i
      fun a => aux_sym_2545 a (P.auxDef_10981 v)).det ∈ Algebra.adjoin ℚ (S l) := by
    intro l v i
    rw [h_step_47478]
    rcases v with b | y
    · exact P.aux_sym_5262 l.1.2.1 i (aux_sym_4061 M b) (hsub l)
    · obtain ⟨nn, hnn, h_step_45082⟩ := hch l.1.1
      obtain ⟨h_step_16375, hint⟩ := P.aeval_mem_of_mvpoly_lem_22 (X (Sum.inr y))
      rw [aeval_X] at h_step_16375 hint
      obtain ⟨m, hm⟩ := alg_hom_mem_lem_56 hfin aux_sym_6778 h_step_3470 hnn h_step_16375 hint
      obtain ⟨F, hF, h_step_47360⟩ := Subalgebra.mem_map.1 hm
      set χ := algebraMap (aux_sym_765 g) (aux_sym_10545 g) (sumDef_171 M nn) with h_step_8569
      have hF' : algebraMap (aux_sym_765 g) (aux_sym_10545 g) F = P.auxDef_10981 (Sum.inr y) * χ ^ m := by
        rw [← h_step_47360]; rfl
      have hχ : χ ≠ 0 := by
        intro h0
        apply aux_sym_1515 l
        simp only [t, map_mul, h_step_45082, h0, zero_mul]
      have h_step_576 : χ ∈ Algebra.adjoin ℚ (S l) := h_step_45082 ▸ P.aeval_mem_lem_8 _ (hsub l)
      have h_step_618 : χ⁻¹ ∈ Algebra.adjoin ℚ (S l) := h_step_45082 ▸ hinv l
      have h_step_50931 : χ⁻¹ ^ m * χ ^ m = 1 := by rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hχ)]
      have hcol : (fun a => aux_sym_2545 a (P.auxDef_10981 (Sum.inr y))) =
          (χ⁻¹ ^ m) • (fun a => aux_sym_2545 a (algebraMap (aux_sym_765 g) (aux_sym_10545 g) F)) +
          (-(χ⁻¹ ^ m * ((m : aux_sym_10545 g) * P.auxDef_10981 (Sum.inr y) * χ ^ (m - 1)))) •
            (fun a => aux_sym_2545 a χ) := by
        funext a
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hF', Derivation.leibniz, Derivation.leibniz_pow,
          nsmul_eq_mul]
        linear_combination (-(aux_sym_2545 a (P.auxDef_10981 (Sum.inr y)))) * h_step_50931
      rw [hcol, Matrix.det_updateCol_add, Matrix.det_updateCol_smul, Matrix.det_updateCol_smul]
      refine add_mem (mul_mem (pow_mem h_step_618 m) (P.aux_sym_5262 _ i hF (hsub l)))
        (mul_mem (neg_mem (mul_mem (pow_mem h_step_618 m) (mul_mem (mul_mem (natCast_mem _ m)
          (Algebra.subset_adjoin (hsub l ⟨_, rfl⟩))) (pow_mem h_step_576 _))))
          (P.aux_sym_5262 _ i (aux_mem_lem_865 M nn) (hsub l)))
  obtain ⟨a, n, frame, eqn, Δ, ha, h_step_32307, hhom, h_step_6582, h_step_26873, hdvd, h_step_17129, het⟩ :=
    AuxNs5190.mvpoly_matrix_ne_zero_of_derivation_lem (K := ℚ) (H := aux_sym_10545 g) (ι := optionDef_95 g) P.aux_sym_257 P.auxDef_10981
      P.aux_decl_323 P.aeval_iff_of_mvpoly_lem_2 (fun G hG m => P.mem_of_mvpoly_lem_28 hG m) fr
      (fun l => t l.1) (fun l => ⟨_, ((h_step_54433 l.1.1).mul (h_step_39816 l.1.2.2)).mul (h_step_21476 l.1.2.1)⟩) t' ht'
      (fun _ a => aux_sym_2545 a) w hw aux_sym_6395 hs (P.aux_le_lem_8484 aux_sym_6778)
  have h_step_2731 : ∀ α, ∃ e' : ((Finset.univ.image fun i => (Sum.inl ((frame α).1.2.1 i) : P.AuxNs73))ᶜ :
      Finset P.AuxNs73) → MvPolynomial P.AuxNs73 ℤ, Set.range e' = Set.range (eqn α) ∧
      (Matrix.of fun i j : ((Finset.univ.image fun i => (Sum.inl ((frame α).1.2.1 i) : P.AuxNs73))ᶜ :
        Finset P.AuxNs73) => pderiv (j : P.AuxNs73) (e' i)).det =
      (Matrix.of fun i j : ((Finset.univ.map (fr (frame α)))ᶜ : Finset P.AuxNs73) =>
        pderiv (j : P.AuxNs73) (eqn α i)).det :=
    fun α => mvpoly_matrix_eq_lem_2 (by rw [Finset.map_eq_image]; rfl) (eqn α)
  choose h_step_6629 hrange hdet' using h_step_2731
  refine ⟨a, n, fun α => (frame α).1, h_step_6629, Δ, ha, ?_, hhom, ?_, ?_, ?_, ?_, ?_⟩
  · intro α i
    obtain ⟨j, hj⟩ : h_step_6629 α i ∈ Set.range (eqn α) := hrange α ▸ ⟨i, rfl⟩
    rw [← hj]
    exact h_step_32307 α j
  · intro α
    rw [hdet' α]
    exact h_step_6582 α
  · intro α G hG
    rw [hrange α]
    exact h_step_26873 α G hG
  · intro α
    exact ⟨h_step_39242 _, h_step_32580 _, hdvd α⟩
  · intro k f E
    by_cases hx : t (k, f, E) ∈ P.aux_decl_323
    · exact Ideal.le_radical (Ideal.mem_sup_left (P.aux_decl_323.mul_mem_left _ hx))
    · exact h_step_17129 ⟨(k, f, E), hx⟩
  · intro k f E
    by_cases hx : t (k, f, E) ∈ P.aux_decl_323
    · have h0 : Ideal.Quotient.mk P.aux_decl_323 (C a * (ch k * D E * W f)) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.2 (P.aux_decl_323.mul_mem_left _ hx)
      have : Subsingleton (Localization.Away (Ideal.Quotient.mk P.aux_decl_323 (C a * (ch k * D E * W f)))) :=
        IsLocalization.subsingleton (M := Submonoid.powers (Ideal.Quotient.mk P.aux_decl_323 (C a * (ch k * D E * W f))))
          (by rw [h0]; exact Submonoid.mem_powers 0)
      exact of_ring_hom_lem_7 _
    · exact het ⟨(k, f, E), hx⟩

end AuxNs3551

end aux_sym_5167.aux_sym_6953
