import Proofs.Derivation.DerivationMvpolyPolyNeZero5

noncomputable section

namespace aux_sym_5167.AuxNs5782.AuxNs2384

open MvPolynomial V.aux_sym_956 V.aux_sym_7037 Module aux_sym_4157

variable {c : AuxNs5881} {N : ℕ} {T : List ℕ} {η : ℕ → ℂ} (aux_sym_6589 : c.AuxNs91 N T η) (hT : ∀ i ∈ T, i < N)
  (δ : Basis (Fin T.length) (aux_sym_4696 c N T η) (Derivation ℚ (aux_sym_4696 c N T η) (aux_sym_4696 c N T η)))
  (hδ : ∀ l a, δ l (aux_sym_10772 aux_sym_6589 hT a) = if l = a then 1 else 0)

include aux_sym_6589 hT in
theorem aux_lem_9988 (hg : AuxNs4317 T η) (l : Fin T.length) :
    ∃ j : Fin ((aux_sym_352 aux_sym_6589 δ).M + 1), aux_sym_1184 c N T η j = aux_sym_10772 aux_sym_6589 hT l := by
  have aux_sym_8036 : aux_sym_10772 aux_sym_6589 hT l ≠ 0 := (aux_lem_3507 aux_sym_6589 hT hg).ne_zero l
  rcases aux_sym_6589.2.2.2.2.1 (T.get l) (hT _ (List.get_mem _ _)) with h | ⟨j, hj, h⟩
  · exact absurd (Subtype.ext h) aux_sym_8036
  · refine ⟨⟨j, ?_⟩, Subtype.ext h.symm⟩
    show j < c.2.1.length - 1 + 1
    have := aux_sym_8964 aux_sym_6589
    omega

variable (T' : Fin T.length → Fin ((aux_sym_352 aux_sym_6589 δ).M + 1)) (hT' : ∀ l, aux_sym_1184 c N T η (T' l) = aux_sym_10772 aux_sym_6589 hT l)

include hδ hT' in
theorem aux_lem_19218 : (aux_sym_352 aux_sym_6589 δ).aux_sym_10671 ((aux_sym_352 aux_sym_6589 δ).x ∘ T') = ∏ l, (aux_sym_10772 aux_sym_6589 hT l)⁻¹ := by
  rw [Pair.aux_sym_10671, ← Matrix.det_diagonal]
  congr 1
  ext a l
  simp only [Function.comp_apply, hT', Matrix.of_apply, Matrix.diagonal_apply]
  rw [hδ]
  by_cases h : a = l
  · subst h
    simp
  · simp [h, Ne.symm h]

include hT' in
theorem prod_lem_69 (hC : MvpolyMatrixDetStruct3) (hB : AuxNs3435) (hg : AuxNs4317 T η) (A B : AuxNs44) (m : ℕ) {g : ℕ}
    (hA : size A + T.length * m ≤ g) (hBs : size B ≤ g) :
    AuxNs6360 g (aux_sym_352 aux_sym_6589 δ).x (A.val (aux_sym_1184 c N T η) / B.val (aux_sym_1184 c N T η) / (∏ l, (aux_sym_10772 aux_sym_6589 hT l)⁻¹) ^ m) := by
  let vA : ℕ → MvPolynomial (Fin ((aux_sym_352 aux_sym_6589 δ).M + 1)) ℤ := fun j =>
    if h : j < (aux_sym_352 aux_sym_6589 δ).M + 1 then X ⟨j, h⟩ else 0
  have h_step_3190 : ∀ p : AuxNs44, aeval (aux_sym_352 aux_sym_6589 δ).x (p.val vA) = p.val (aux_sym_1184 c N T η) := by
    intro p
    rw [← AlgHom.coe_toRingHom, aux_eq_lem_13763]
    congr 1
    funext j
    by_cases h : j < (aux_sym_352 aux_sym_6589 δ).M + 1
    · simp only [Function.comp_apply, vA, h, ↓reduceDIte, AlgHom.coe_toRingHom, aeval_X]
    · simp only [Function.comp_apply, vA, h, ↓reduceDIte, map_zero]
      have h2 : ¬ j < c.2.1.length - 1 + 1 := h
      have := aux_sym_8964 aux_sym_6589
      exact (aux_eq_zero_lem_1085 c N T η (by omega)).symm
  have h_step_54478 : ∀ k, vA k = 0 ∨ ∃ t, vA k = X t := fun k => by
    by_cases h : k < (aux_sym_352 aux_sym_6589 δ).M + 1
    · exact Or.inr ⟨⟨k, h⟩, by simp only [vA, h, ↓reduceDIte]⟩
    · exact Or.inl (by simp only [vA, h, ↓reduceDIte])
  have aux_sym_8036 : ∀ l, aux_sym_10772 aux_sym_6589 hT l ≠ 0 := (aux_lem_3507 aux_sym_6589 hT hg).ne_zero
  by_cases hB0 : B.val (aux_sym_1184 c N T η) = 0
  · refine ⟨0, 1, (hB _ (Fin 1) g g 0 0).2.1, aux_sym_413 hB g, by simp, ?_⟩
    simp [hB0]
  · refine ⟨A.val vA * ∏ l, X (T' l) ^ m, B.val vA, ?_, aux_sym_6714 hB hBs (hC.bounded B vA h_step_54478), ?_, ?_⟩
    · have h3 := aux_lem_8754 hB (hC.bounded A vA h_step_54478) (mvpoly_prod_mem_of_finset_lem hB Finset.univ T' m)
      rw [Finset.card_univ, Fintype.card_fin] at h3
      exact aux_sym_6714 hB hA h3
    · rwa [h_step_3190]
    · rw [map_mul, h_step_3190, h_step_3190, map_prod]
      simp only [map_pow, aeval_X, hT']
      rw [Finset.prod_inv_distrib, inv_pow, div_inv_eq_mul, Finset.prod_pow]
      field_simp

include hδ hT' in
theorem aux_lem_2248 (hC : MvpolyMatrixDetStruct3) (hB : AuxNs3435) (hg : AuxNs4317 T η) {g : ℕ} (i : ℕ)
    (hA : size (c.2.2.2.2.1.getD i ([], [])).1 + T.length * c.2.2.2.1 ≤ g)
    (hBs : size (c.2.2.2.2.1.getD i ([], [])).2 ≤ g) :
    AuxNs6360 g (aux_sym_352 aux_sym_6589 δ).x (auxDef_11454 c N T η i / (aux_sym_352 aux_sym_6589 δ).aux_sym_10671 ((aux_sym_352 aux_sym_6589 δ).x ∘ T') ^ c.2.2.2.1) := by
  rw [aux_lem_19218 aux_sym_6589 hT δ hδ T' hT']
  exact prod_lem_69 aux_sym_6589 hT δ T' hT' hC hB hg _ _ _ hA hBs

include hT' in
theorem aux_lem_33378 (hL : mvpolyCoeffMultisetDef) (hC : MvpolyMatrixDetStruct3) (hB : AuxNs3435) {g : ℕ} (b : Fin ((aux_sym_352 aux_sym_6589 δ).M + 1))
    (hQ : size (c.2.2.1.getD b []) ≤ g) : aux_sym_9536 g ((aux_sym_352 aux_sym_6589 δ).x ∘ T') ((aux_sym_352 aux_sym_6589 δ).x b) := by
  have hb : (b : ℕ) < c.2.1.length := by
    have h2 : (b : ℕ) < c.2.1.length - 1 + 1 := b.2
    have := aux_sym_8964 aux_sym_6589
    omega
  obtain ⟨-, hs0, hs1⟩ := aux_sym_6589.2.2.2.1 b hb
  let h_step_4605 : ℕ → MvPolynomial (Option (Fin T.length)) ℤ :=
    aux_decl_83 (X none) fun k => if h : k < T.length then X (some ⟨k, h⟩) else 0
  have h_step_41411 : ∀ k, h_step_4605 k = 0 ∨ ∃ t, h_step_4605 k = X t := by
    intro k
    cases k with
    | zero => exact Or.inr ⟨none, rfl⟩
    | succ k =>
      by_cases h : k < T.length
      · exact Or.inr ⟨some ⟨k, h⟩, by simp [h_step_4605, h]⟩
      · exact Or.inl (by simp [h_step_4605, h])
  let ψ : MvPolynomial (Option (Fin T.length)) ℤ →+* aux_sym_4696 c N T η :=
    ((aeval fun o : Option (Fin T.length) => o.elim ((aux_sym_352 aux_sym_6589 δ).x b) ((aux_sym_352 aux_sym_6589 δ).x ∘ T') :
      MvPolynomial (Option (Fin T.length)) ℤ →ₐ[ℤ] aux_sym_4696 c N T η) : _ →+* _)
  have aux_sym_398 : ψ ∘ h_step_4605 = aux_decl_83 (aux_sym_1184 c N T η b) (aux_sym_10779 aux_sym_6589 hT) := by
    funext k
    cases k with
    | zero => simp [ψ, h_step_4605]
    | succ k =>
      by_cases h : k < T.length
      · simp [ψ, h_step_4605, h, aux_sym_10779, hT']
      · simp [ψ, h_step_4605, h, aux_sym_10779]
  let φ : MvPolynomial (Option (Fin T.length)) ℤ →+* Polynomial (aux_sym_4696 c N T η) :=
    ((aeval fun o : Option (Fin T.length) => o.elim Polynomial.X fun l => Polynomial.C (aux_sym_10772 aux_sym_6589 hT l) :
      MvPolynomial (Option (Fin T.length)) ℤ →ₐ[ℤ] Polynomial (aux_sym_4696 c N T η)) : _ →+* _)
  have hφ : φ ∘ h_step_4605 = aux_decl_83 Polynomial.X fun k => Polynomial.C (aux_sym_10779 aux_sym_6589 hT k) := by
    funext k
    cases k with
    | zero => simp [φ, h_step_4605]
    | succ k =>
      by_cases h : k < T.length
      · simp [φ, h_step_4605, h, aux_sym_10779]
      · simp [φ, h_step_4605, h, aux_sym_10779]
  refine ⟨(c.2.2.1.getD b []).val h_step_4605, fun h0 => poly_ne_zero_lem_22 hL (c.2.2.1.getD b []) (aux_sym_1184 c N T η b) (aux_sym_10779 aux_sym_6589 hT) ?_ ?_,
    aux_sym_6714 hB hQ (hC.bounded _ h_step_4605 h_step_41411), ?_⟩
  · intro e
    apply hs1
    rw [← aux_eq_lem_10306, ← aux_eq_lem_14234 aux_sym_6589 hT, e, map_zero]
  · have h3 := aux_eq_lem_13763 φ h_step_4605 (c.2.2.1.getD b [])
    rw [h0, map_zero, hφ] at h3
    exact h3.symm
  · have h3 := aux_eq_lem_13763 ψ h_step_4605 (c.2.2.1.getD b [])
    rw [aux_sym_398] at h3
    exact h3.trans (aux_injective_lem_249 c N T η ((aux_eq_lem_14234 aux_sym_6589 hT _ _).trans (hs0.trans (map_zero _).symm)))

end aux_sym_5167.AuxNs5782.AuxNs2384

