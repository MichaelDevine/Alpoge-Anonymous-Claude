import Proofs.PolynomialRings.PolynomialRingsNs52PolynomialRings1138Part2

section

noncomputable section
namespace ExplicitBounds.PolynomialRingsNs1930.PolynomialRingsNs52
open Arithmetic2 MvPolynomial Arithmetic2.V Arithmetic2.V.EffectiveForm PolynomialRingsNs1930.WittSubspaceNs138

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_1018 {σ τ : Type} {f : σ → τ}
    (hf : Function.Injective f) {g : ℕ}
    {P : MvPolynomial σ ℤ} (h : Bounded2 g P) : Bounded2 g (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans h.1, ?_⟩
  rw [support_rename_of_injective hf,
    Finset.sum_image fun a _ b _ hab => Finsupp.mapDomain_injective hf hab]
  simpa only [coeff_rename_mapDomain f hf] using h.2

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_1012 {σ γ γ' : Type} {r : ℕ} (c : γ → ℚ) (c' : γ' → ℚ)
    (P : MvPolynomial (γ ⊕ σ) ℤ) :
    MatrixLinearNs1236.PolynomialRingsNs14.subst (Sum.elim c c') (rename (Sum.map Sum.inl (Sum.inl : σ → σ ⊕ Fin r))
        P) =
      rename Sum.inl (MatrixLinearNs1236.PolynomialRingsNs14.subst c P) := by
  simp only [MatrixLinearNs1236.PolynomialRingsNs14.subst, aeval_rename]
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => rcases i with k | l <;> simp [hp]

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_1174 {ι γ γ' : Type} (c : γ → ℚ) (c' : γ' → ℚ)
    (P : MvPolynomial (γ ⊕ ι) ℤ) :
    MatrixLinearNs1236.PolynomialRingsNs14.subst (Sum.elim c c') (rename (Sum.map Sum.inl id) P) =
        MatrixLinearNs1236.PolynomialRingsNs14.subst c P := by
  have h : (Sum.elim (fun k => C (Sum.elim c c' k)) X ∘ Sum.map Sum.inl id : γ ⊕ ι →
      MvPolynomial ι ℚ) = Sum.elim (fun k => C (c k)) X := by
    funext i
    rcases i with k | l <;> rfl
  simp only [MatrixLinearNs1236.PolynomialRingsNs14.subst, aeval_rename, h]

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_232 {γ ι : Type} (c : γ → ℚ) (x : ι → ℚ) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval x (MatrixLinearNs1236.PolynomialRingsNs14.subst c P) = mvpolyPolyDef_56 c x P := by
  have h : ((aeval x).toRingHom.comp (aeval (Sum.elim (fun k => C (c k)) X)).toRingHom :
      MvPolynomial (γ ⊕ ι) ℤ →+* ℚ) = mvpolyPolyDef_56 c x := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [mvpolyPolyDef_56]
    · rintro (k | l) <;> simp [mvpolyPolyDef_56]
  exact RingHom.congr_fun h P

private theorem deriv_eq_zero_of_mvpoly_poly_lem_2 {σ ν : Type} (Q : MvPolynomial σ ℚ) (j : ν) :
    pderiv (Sum.inr j : σ ⊕ ν) (rename Sum.inl Q) = 0 := by
  classical
  apply pderiv_eq_zero_of_notMem_vars
  intro h
  obtain ⟨k, -, hk⟩ := Finset.mem_image.1 (vars_rename _ _ h)
  exact Sum.inl_ne_inr hk

theorem polynomial_rings_eq_lem_2882 : PolynomialRingsStruct242 := by
  intro σ γ' _ _ r g 𝓛 c' x V A hS hA
  classical
  have hF : ∀ l, MatrixLinearNs1236.PolynomialRingsNs14.subst (Sum.elim 𝓛.c c') (IsMvpolyPolyPropPred144 𝓛 γ' (.inl l)) =
      rename Sum.inl (MatrixLinearNs1236.PolynomialRingsNs14.subst 𝓛.c (𝓛.R l)) :=
    fun l => polynomial_rings_eq_of_mvpoly_poly_lem_1012 𝓛.c c' (𝓛.R l)
  have hG : ∀ i, MatrixLinearNs1236.PolynomialRingsNs14.subst (Sum.elim 𝓛.c c') (IsMvpolyPolyPropPred144 𝓛 γ' (.inr i)) =
      MatrixLinearNs1236.PolynomialRingsNs14.subst 𝓛.c (𝓛.ρ i) :=
    fun i => polynomial_rings_eq_of_mvpoly_poly_lem_1174 𝓛.c c' (𝓛.ρ i)
  have hT : ∀ l, Sum.inl l ∈ Finset.univ.map (𝓛.e.trans (Function.Embedding.inl (β := Fin r))) ↔
      l ∈ Finset.univ.map 𝓛.e := by
    intro l; simp [Finset.mem_map]
  have hT' : ∀ i, Sum.inr i ∉ Finset.univ.map
      (𝓛.e.trans (Function.Embedding.inl (β := Fin r))) := by
    intro i; simp [Finset.mem_map]
  refine ⟨?_, ?_, ?_⟩
  · rintro (l | i)
    · exact polynomial_rings_prop_of_mvpoly_poly_lem_1018 (Sum.map_injective.2 ⟨Sum.inl_injective, Sum.inl_injective⟩)
          (hS.2.1 l)
    · exact polynomial_rings_prop_of_mvpoly_poly_lem_1018 (Sum.map_injective.2
          ⟨Sum.inl_injective, Function.injective_id⟩)
        (hS.2.2 i)
  · rintro (l | i) hi <;> dsimp only
    · rw [hF, aeval_rename]
      exact hA.etale.1 l fun h => hi ((hT l).2 h)
    · rw [hG, polynomial_rings_eq_of_mvpoly_poly_lem_232]
      exact hA.zero i
  · intro v core_arithmetic_eq_lem_15176 hsum
    have h1 : v ∘ Sum.inl = 0 := by
      apply hA.etale.2
      · intro l hl
        exact core_arithmetic_eq_lem_15176 _ ((hT l).2 hl)
      · intro l hl
        dsimp only
        have := hsum (.inl l) fun h => hl ((hT l).1 h)
        dsimp only at this
        rw [hF, Fintype.sum_sum_type] at this
        simpa [pderiv_rename Sum.inl_injective, aeval_rename, deriv_eq_zero_of_mvpoly_poly_lem_2] using this
    have h2 : v ∘ Sum.inr = 0 := by
      have diff_det_eq_of_matrix_lem_6 := hA.prop_fld_1786
      rw [matrixDetDerivDef, AlgHom.map_det] at diff_det_eq_of_matrix_lem_6
      by_contra coeff_ne_zero_of_val_lem
      refine diff_det_eq_of_matrix_lem_6 (Matrix.exists_mulVec_eq_zero_iff.1 ⟨_, coeff_ne_zero_of_val_lem, ?_⟩)
      funext i
      have := hsum (.inr i) (hT' i)
      dsimp only at this
      rw [hG, Fintype.sum_sum_type] at this
      simpa [Matrix.mulVec, dotProduct, mul_comm, show ∀ l, v (.inl l) = 0 from congrFun h1]
          using this
    funext l
    rcases l with l | j
    · exact congrFun h1 l
    · exact congrFun h2 j

end ExplicitBounds.PolynomialRingsNs1930.PolynomialRingsNs52
