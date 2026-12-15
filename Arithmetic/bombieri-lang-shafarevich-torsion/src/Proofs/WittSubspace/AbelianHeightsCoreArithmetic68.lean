module
public import Proofs.PolynomialRings.AbelianHeightsWittSubspaceMem
public import Proofs.SchemesCurves.AbelianHeightsSchemesCurves568
public import Proofs.WittSubspace.CoreArithmeticNs3048MvpolyPoly310

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial

variable {g M : ℕ}

namespace PolynomialRingsNs1208

variable (P : PolynomialRingsNs1208 g M)

abbrev coreArithmeticDef_68 : Type := MvPolynomial P.WittSubspaceNs16 ℤ ⧸ P.mvpolyPolyIdealDef_2

theorem polynomial_rings_iff_of_mvpoly_poly_lem_6 (G : MvPolynomial P.WittSubspaceNs16 ℤ) : G ∈ P.mvpolyPolyIdealDef_2 ↔ aeval P.wittSubspaceDef_824 G = 0 :=
  RingHom.mem_ker

private theorem artin_galois_mem_of_mvpoly_poly_lem_28 (G : MvPolynomial P.WittSubspaceNs16 ℤ) {S : Set (WittSubspaceStruct322 g)}
    (hS : Set.range P.wittSubspaceDef_824 ⊆ S) : aeval P.wittSubspaceDef_824 G ∈ Algebra.adjoin ℚ S := by
  induction G using MvPolynomial.induction_on with
  | C n =>
    rw [aeval_C, algebraMap_int_eq, eq_intCast]
    exact intCast_mem _ n
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p v hp => rw [map_mul, aeval_X]; exact mul_mem hp (Algebra.subset_adjoin (hS ⟨v, rfl⟩))

private theorem witt_subspace_mem_lem_476 {F : combinatoricsGraphDef_64 g} (hF : F ∈ IsAbsMemPred30 g M) {S : Set (WittSubspaceStruct322 g)}
    (hS : Set.range P.wittSubspaceDef_824 ⊆ S) : algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) F ∈ Algebra.adjoin ℚ S := by
  obtain ⟨n, G, hn, hG⟩ := P.mvpoly_poly_eq_of_matrix_lem_10 hF
  have h := P.artin_galois_mem_of_mvpoly_poly_lem_28 G hS
  rw [hG] at h
  have hn' : (n : ℚ)⁻¹ • ((n : WittSubspaceStruct322 g) * algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) F) =
      algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) F := by
    rw [Algebra.smul_def, ← mul_assoc, ← map_natCast (algebraMap ℚ (WittSubspaceStruct322 g)) n, ← map_mul,
      inv_mul_cancel₀ (by exact_mod_cast hn.ne'), map_one, one_mul]
  rw [← hn']
  exact Subalgebra.smul_mem _ h _

private theorem matrix_prop_lem_30 (f : Frame g M) (i : matrixDef_596 g) {F : combinatoricsGraphDef_64 g}
    (hF : F ∈ IsAbsMemPred30 g M) {S : Set (WittSubspaceStruct322 g)} (hS : Set.range P.wittSubspaceDef_824 ⊆ S) :
    ((Matrix.of fun a j : matrixDef_596 g => matrixLinearDef_372 a (P.wittSubspaceDef_824 (Sum.inl (f j)))).updateCol i
      fun a => matrixLinearDef_372 a (algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) F)).det ∈ Algebra.adjoin ℚ S := by
  have heq : (Matrix.of fun a j : matrixDef_596 g => matrixLinearDef_372 a (P.wittSubspaceDef_824 (Sum.inl (f j)))).updateCol i
      (fun a => matrixLinearDef_372 a (algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) F)) =
      Matrix.of fun a j => matrixLinearDef_372 a (algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g)
        (Function.update (fun s => matrixSumMatrixDef_10 M (f s)) i F j)) := by
    ext a j
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj, wittSubspaceDef_824]
  rw [heq, matrix_det_eq_lem_284]
  exact P.witt_subspace_mem_lem_476 (matrix_linear_mem_lem_682 hF f i) hS

private theorem inj_prop_of_mvpoly_poly_lem_6 {c : ℕ} (W : Frame g M → MvPolynomial P.WittSubspaceNs16 ℤ)
    (hW : ∀ f, aeval P.wittSubspaceDef_824 (W f) = c * algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) (combinatoricsGraphDef_520 M f))
    {f : Frame g M} (hf : W f ∉ P.mvpolyPolyIdealDef_2) : Function.Injective f := by
  intro i j hij
  by_contra coeff_ne_zero_of_val_lem
  apply hf
  rw [polynomial_rings_iff_of_mvpoly_poly_lem_6, hW]
  have h := matrix_det_eq_lem_284 (fun s => matrixSumMatrixDef_10 M (f s))
  rw [Matrix.det_zero_of_column_eq coeff_ne_zero_of_val_lem (fun a => by simp only [Matrix.of_apply, hij])] at h
  change (c : WittSubspaceStruct322 g) * algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) (cardDef_72 fun s => matrixSumMatrixDef_10 M (f s)) = 0
  rw [← h, mul_zero]

private theorem witt_subspace_prop_lem_20 {R S : Type*} [CommRing R] [CommRing S] [Subsingleton S]
    (f : R →+* S) : f.Etale := by
  let := f.toAlgebra
  exact RingHom.etale_algebraMap.2 inferInstance

private theorem mvpoly_poly_matrix_eq_lem_4 {V : Type*} [DecidableEq V] [Fintype V] {s s' : Finset V} (h : s = s')
    (e : (sᶜ : Finset V) → MvPolynomial V ℤ) :
    ∃ e' : (s'ᶜ : Finset V) → MvPolynomial V ℤ, Set.range e' = Set.range e ∧
      (Matrix.of fun i j : (s'ᶜ : Finset V) => pderiv (j : V) (e' i)).det =
        (Matrix.of fun i j : (sᶜ : Finset V) => pderiv (j : V) (e i)).det := by
  subst h
  exact ⟨e, rfl, rfl⟩

theorem schemes_curves_eq_lem_1968 (hfin : IsSubmoduleExistsPred54 g M) (matrix_linear_mem_lem_1702 : IsCardLePred74 g M)
    (h_integral_hyp_2 : IsIdealMatrixExistsPred g M) {c : ℕ} (hc : 0 < c) (W : Frame g M → MvPolynomial P.WittSubspaceNs16 ℤ)
    (h_step_hyp_24238 : ∀ f, (W f).IsWeightedHomogeneous P.mvpolyPolyIdealDef (abelianHeightsDef_282 g))
    (hW : ∀ f, aeval P.wittSubspaceDef_824 (W f) = c * algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) (combinatoricsGraphDef_520 M f))
    (D : (Fin g → CoreArithmeticNs3768 g M) → MvPolynomial P.WittSubspaceNs16 ℤ)
    (h_eq_hyp_6942 : ∀ E, (D E).IsWeightedHomogeneous P.mvpolyPolyIdealDef (g + 2))
    (hD : ∀ E, aeval P.wittSubspaceDef_824 (D E) = c * algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) (matrixDetDef_70 M E))
    {r : ℕ} (ch : Fin r → MvPolynomial P.WittSubspaceNs16 ℤ)
    (h_step_hyp_61516 : ∀ k, (ch k).IsWeightedHomogeneous P.mvpolyPolyIdealDef (4 ^ g))
    (hch : ∀ k, ∃ n : (CoreArithmeticNs3768 g 2 → CoreArithmeticNs3768 g M) → ℤ,
      (∀ σ, n σ ≠ 0 → IsCombinatoricsGraphEqPred32 σ) ∧
        aeval P.wittSubspaceDef_824 (ch k) = algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) (sumDef_478 M n)) :
    ∃ (a : ℤ) (m : ℕ) (artin_galois_eq_lem_7100 : Fin m → Fin r × Frame g M × (Fin g → CoreArithmeticNs3768 g M))
      (eqn : ∀ α, ((Finset.univ.image fun i => (Sum.inl ((artin_galois_eq_lem_7100 α).2.1 i) : P.WittSubspaceNs16))ᶜ : Finset P.WittSubspaceNs16) →
        MvPolynomial P.WittSubspaceNs16 ℤ)
      (Δ : Fin m → MvPolynomial P.WittSubspaceNs16 ℤ), a ≠ 0 ∧
      (∀ α i, eqn α i ∈ P.mvpolyPolyIdealDef_2) ∧ (∀ α, ∃ e, (Δ α).IsWeightedHomogeneous P.mvpolyPolyIdealDef e) ∧
      (∀ α, (Matrix.of fun i j :
        ((Finset.univ.image fun i => (Sum.inl ((artin_galois_eq_lem_7100 α).2.1 i) : P.WittSubspaceNs16))ᶜ : Finset P.WittSubspaceNs16) =>
          pderiv (j : P.WittSubspaceNs16) (eqn α i)).det ∣ Δ α) ∧
      (∀ α, ∀ G ∈ P.mvpolyPolyIdealDef_2, Δ α * G ∈ Ideal.span (Set.range (eqn α))) ∧
      (∀ α, W (artin_galois_eq_lem_7100 α).2.1 ∉ P.mvpolyPolyIdealDef_2 ∧ D (artin_galois_eq_lem_7100 α).2.2 ∉ P.mvpolyPolyIdealDef_2 ∧
        C a * (ch (artin_galois_eq_lem_7100 α).1 * D (artin_galois_eq_lem_7100 α).2.2 * W (artin_galois_eq_lem_7100 α).2.1) ∣ Δ α) ∧
      (∀ k f E, C a * (ch k * D E * W f) ∈ (P.mvpolyPolyIdealDef_2 ⊔ Ideal.span (Set.range Δ)).radical) ∧
      ∀ k f E, (aeval fun i : matrixDef_596 g => algebraMap P.coreArithmeticDef_68
          (Localization.Away (Ideal.Quotient.mk P.mvpolyPolyIdealDef_2 (C a * (ch k * D E * W f))))
          (Ideal.Quotient.mk P.mvpolyPolyIdealDef_2 (X (Sum.inl (f i)))) :
        MvPolynomial (matrixDef_596 g) ℤ →ₐ[ℤ]
          Localization.Away (Ideal.Quotient.mk P.mvpolyPolyIdealDef_2 (C a * (ch k * D E * W f)))).toRingHom.Etale := by
  classical
  let t : Fin r × Frame g M × (Fin g → CoreArithmeticNs3768 g M) → MvPolynomial P.WittSubspaceNs16 ℤ :=
    fun x => ch x.1 * D x.2.2 * W x.2.1
  let Φ := {x : Fin r × Frame g M × (Fin g → CoreArithmeticNs3768 g M) // t x ∉ P.mvpolyPolyIdealDef_2}
  have h_step_hyp_44426 : ∀ l : Φ, W l.1.2.1 ∉ P.mvpolyPolyIdealDef_2 := fun l h => l.2 (P.mvpolyPolyIdealDef_2.mul_mem_left _ h)
  have h_step_hyp_36908 : ∀ l : Φ, D l.1.2.2 ∉ P.mvpolyPolyIdealDef_2 := fun l h =>
    l.2 (P.mvpolyPolyIdealDef_2.mul_mem_right (W l.1.2.1) (P.mvpolyPolyIdealDef_2.mul_mem_left (ch l.1.1) h))
  let fr : Φ → matrixDef_596 g ↪ P.WittSubspaceNs16 := fun l =>
    ⟨fun i => Sum.inl (l.1.2.1 i), Sum.inl_injective.comp (P.inj_prop_of_mvpoly_poly_lem_6 W hW (h_step_hyp_44426 l))⟩
  have zmodDef_48 : ∀ l : Φ, aeval P.wittSubspaceDef_824 (t l.1) ≠ 0 := fun l h => l.2 ((P.polynomial_rings_iff_of_mvpoly_poly_lem_6 _).2 h)
  let t' : Φ → WittSubspaceStruct322 g := fun l => (aeval P.wittSubspaceDef_824 (t l.1))⁻¹
  have ht' : ∀ l, aeval P.wittSubspaceDef_824 (t l.1) * t' l = 1 := fun l => mul_inv_cancel₀ (zmodDef_48 l)
  let S : Φ → Set (WittSubspaceStruct322 g) := fun l => insert (t' l) (Set.range P.wittSubspaceDef_824)
  have hsub : ∀ l, Set.range P.wittSubspaceDef_824 ⊆ S l := fun l => Set.subset_insert _ _
  let w : Φ → WittSubspaceStruct322 g := fun l =>
    (c : WittSubspaceStruct322 g) * aeval P.wittSubspaceDef_824 (ch l.1.1) * aeval P.wittSubspaceDef_824 (D l.1.2.2) * t' l
  have hw : ∀ l, w l ∈ Algebra.adjoin ℚ (S l) := fun l =>
    mul_mem (mul_mem (mul_mem (natCast_mem _ c) (P.artin_galois_mem_of_mvpoly_poly_lem_28 _ (hsub l)))
      (P.artin_galois_mem_of_mvpoly_poly_lem_28 _ (hsub l))) (Algebra.subset_adjoin (Set.mem_insert _ _))
  have h_eq_hyp_8270 : ∀ l : Φ, (Matrix.of fun a j => matrixLinearDef_372 a (P.wittSubspaceDef_824 (fr l j))) =
      Matrix.of fun a j : matrixDef_596 g => matrixLinearDef_372 a (P.wittSubspaceDef_824 (Sum.inl (l.1.2.1 j))) :=
    fun l => rfl
  have diff_det_eq_of_matrix_lem_6 : ∀ l, w l * (Matrix.of fun a j => matrixLinearDef_372 a (P.wittSubspaceDef_824 (fr l j))).det = 1 := by
    intro l
    have hm : (Matrix.of fun a j : matrixDef_596 g => matrixLinearDef_372 a (P.wittSubspaceDef_824 (Sum.inl (l.1.2.1 j)))) =
        Matrix.of fun a j => matrixLinearDef_372 a
          (algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) ((fun s => matrixSumMatrixDef_10 M (l.1.2.1 s)) j)) := by
      ext a j; simp [wittSubspaceDef_824]
    rw [h_eq_hyp_8270, hm, matrix_det_eq_lem_284]
    have hf : algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) (cardDef_72 fun s => matrixSumMatrixDef_10 M (l.1.2.1 s)) =
        algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) (combinatoricsGraphDef_520 M l.1.2.1) := rfl
    have h1 := ht' l
    simp only [t, map_mul, hW] at h1
    rw [hf]
    simp only [w]
    linear_combination h1
  have hinv : ∀ l : Φ, (aeval P.wittSubspaceDef_824 (ch l.1.1))⁻¹ ∈ Algebra.adjoin ℚ (S l) := by
    intro l
    have h1 := ht' l
    simp only [t, map_mul] at h1
    have h2 : (aeval P.wittSubspaceDef_824 (D l.1.2.2) * aeval P.wittSubspaceDef_824 (W l.1.2.1) * t' l) *
        aeval P.wittSubspaceDef_824 (ch l.1.1) = 1 := by linear_combination h1
    rw [← eq_inv_of_mul_eq_one_left h2]
    exact mul_mem (mul_mem (P.artin_galois_mem_of_mvpoly_poly_lem_28 _ (hsub l)) (P.artin_galois_mem_of_mvpoly_poly_lem_28 _ (hsub l)))
      (Algebra.subset_adjoin (Set.mem_insert _ _))
  have hs : ∀ l v i, ((Matrix.of fun a j => matrixLinearDef_372 a (P.wittSubspaceDef_824 (fr l j))).updateCol i
      fun a => matrixLinearDef_372 a (P.wittSubspaceDef_824 v)).det ∈ Algebra.adjoin ℚ (S l) := by
    intro l v i
    rw [h_eq_hyp_8270]
    rcases v with b | y
    · exact P.matrix_prop_lem_30 l.1.2.1 i (matrix_linear_mem_lem_1004 M b) (hsub l)
    · obtain ⟨nn, hnn, h_eq_hyp_7828⟩ := hch l.1.1
      obtain ⟨h_step_hyp_18522, hint⟩ := P.witt_subspace_mem_of_mvpoly_poly_lem_42 (X (Sum.inr y))
      rw [aeval_X] at h_step_hyp_18522 hint
      obtain ⟨m, hm⟩ := schemes_curves_mem_lem_352 hfin matrix_linear_mem_lem_1702 h_integral_hyp_2 hnn h_step_hyp_18522 hint
      obtain ⟨F, hF, h_norm_lt_hyp_86⟩ := Subalgebra.mem_map.1 hm
      set χ := algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) (sumDef_478 M nn) with h_step_hyp_9744
      have hF' : algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) F = P.wittSubspaceDef_824 (Sum.inr y) * χ ^ m := by
        rw [← h_norm_lt_hyp_86]; rfl
      have hχ : χ ≠ 0 := by
        intro h0
        apply zmodDef_48 l
        simp only [t, map_mul, h_eq_hyp_7828, h0, zero_mul]
      have h_mem_hyp_60 : χ ∈ Algebra.adjoin ℚ (S l) := h_eq_hyp_7828 ▸ P.artin_galois_mem_of_mvpoly_poly_lem_28 _ (hsub l)
      have h_step_hyp_748 : χ⁻¹ ∈ Algebra.adjoin ℚ (S l) := h_eq_hyp_7828 ▸ hinv l
      have h_step_hyp_57550 : χ⁻¹ ^ m * χ ^ m = 1 := by rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hχ)]
      have hcol : (fun a => matrixLinearDef_372 a (P.wittSubspaceDef_824 (Sum.inr y))) =
          (χ⁻¹ ^ m) • (fun a => matrixLinearDef_372 a (algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) F)) +
          (-(χ⁻¹ ^ m * ((m : WittSubspaceStruct322 g) * P.wittSubspaceDef_824 (Sum.inr y) * χ ^ (m - 1)))) •
            (fun a => matrixLinearDef_372 a χ) := by
        funext a
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hF', Derivation.leibniz, Derivation.leibniz_pow,
          nsmul_eq_mul]
        linear_combination (-(matrixLinearDef_372 a (P.wittSubspaceDef_824 (Sum.inr y)))) * h_step_hyp_57550
      rw [hcol, Matrix.det_updateCol_add, Matrix.det_updateCol_smul, Matrix.det_updateCol_smul]
      refine add_mem (mul_mem (pow_mem h_step_hyp_748 m) (P.matrix_prop_lem_30 _ i hF (hsub l)))
        (mul_mem (neg_mem (mul_mem (pow_mem h_step_hyp_748 m) (mul_mem (mul_mem (natCast_mem _ m)
          (Algebra.subset_adjoin (hsub l ⟨_, rfl⟩))) (pow_mem h_mem_hyp_60 _))))
          (P.matrix_prop_lem_30 _ i (matrix_linear_mem_lem_862 M nn) (hsub l)))
  obtain ⟨a, n, frame, eqn, Δ, ha, h_mem_hyp_2504, hhom, h_step_hyp_7502, h_mem_hyp_2074, hdvd, h_eq_hyp_2980, het⟩ :=
    CoreArithmeticNs3048.witt_subspace_prop_of_mvpoly_poly_lem_318 (K := ℚ) (H := WittSubspaceStruct322 g) (ι := matrixDef_596 g) P.mvpolyPolyIdealDef P.wittSubspaceDef_824
      P.mvpolyPolyIdealDef_2 P.polynomial_rings_iff_of_mvpoly_poly_lem_6 (fun G hG m => P.witt_subspace_mem_of_mvpoly_poly_lem_38 hG m) fr
      (fun l => t l.1) (fun l => ⟨_, ((h_step_hyp_61516 l.1.1).mul (h_eq_hyp_6942 l.1.2.2)).mul (h_step_hyp_24238 l.1.2.1)⟩) t' ht'
      (fun _ a => matrixLinearDef_372 a) w hw diff_det_eq_of_matrix_lem_6 hs (P.mvpoly_poly_le_lem_284 matrix_linear_mem_lem_1702)
  have h_exists_hyp_16 : ∀ α, ∃ e' : ((Finset.univ.image fun i => (Sum.inl ((frame α).1.2.1 i) : P.WittSubspaceNs16))ᶜ :
      Finset P.WittSubspaceNs16) → MvPolynomial P.WittSubspaceNs16 ℤ, Set.range e' = Set.range (eqn α) ∧
      (Matrix.of fun i j : ((Finset.univ.image fun i => (Sum.inl ((frame α).1.2.1 i) : P.WittSubspaceNs16))ᶜ :
        Finset P.WittSubspaceNs16) => pderiv (j : P.WittSubspaceNs16) (e' i)).det =
      (Matrix.of fun i j : ((Finset.univ.map (fr (frame α)))ᶜ : Finset P.WittSubspaceNs16) =>
        pderiv (j : P.WittSubspaceNs16) (eqn α i)).det :=
    fun α => mvpoly_poly_matrix_eq_lem_4 (by rw [Finset.map_eq_image]; rfl) (eqn α)
  choose h_step_hyp_7562 hrange hdet' using h_exists_hyp_16
  refine ⟨a, n, fun α => (frame α).1, h_step_hyp_7562, Δ, ha, ?_, hhom, ?_, ?_, ?_, ?_, ?_⟩
  · intro α i
    obtain ⟨j, hj⟩ : h_step_hyp_7562 α i ∈ Set.range (eqn α) := hrange α ▸ ⟨i, rfl⟩
    rw [← hj]
    exact h_mem_hyp_2504 α j
  · intro α
    rw [hdet' α]
    exact h_step_hyp_7502 α
  · intro α G hG
    rw [hrange α]
    exact h_mem_hyp_2074 α G hG
  · intro α
    exact ⟨h_step_hyp_44426 _, h_step_hyp_36908 _, hdvd α⟩
  · intro k f E
    by_cases hx : t (k, f, E) ∈ P.mvpolyPolyIdealDef_2
    · exact Ideal.le_radical (Ideal.mem_sup_left (P.mvpolyPolyIdealDef_2.mul_mem_left _ hx))
    · exact h_eq_hyp_2980 ⟨(k, f, E), hx⟩
  · intro k f E
    by_cases hx : t (k, f, E) ∈ P.mvpolyPolyIdealDef_2
    · have h0 : Ideal.Quotient.mk P.mvpolyPolyIdealDef_2 (C a * (ch k * D E * W f)) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.2 (P.mvpolyPolyIdealDef_2.mul_mem_left _ hx)
      have : Subsingleton (Localization.Away (Ideal.Quotient.mk P.mvpolyPolyIdealDef_2 (C a * (ch k * D E * W f)))) :=
        IsLocalization.subsingleton (M := Submonoid.powers (Ideal.Quotient.mk P.mvpolyPolyIdealDef_2 (C a * (ch k * D E * W f))))
          (by rw [h0]; exact Submonoid.mem_powers 0)
      exact witt_subspace_prop_lem_20 _
    · exact het ⟨(k, f, E), hx⟩

end PolynomialRingsNs1208

end Arithmetic2.AbelianHeights
