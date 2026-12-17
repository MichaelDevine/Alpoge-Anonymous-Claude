import Proofs.MvPolynomial.MvpolyMatrixDet179

section

noncomputable section
namespace aux_sym_4781.aux_sym_9190.AuxNs207
open aux_sym_5167 MvPolynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_9190.AuxNs896

private theorem of_mvpoly_lem_408 {σ τ : Type} {f : σ → τ}
    (hf : Function.Injective f) {g : ℕ}
    {P : MvPolynomial σ ℤ} (h : aux_sym_388 g P) : aux_sym_388 g (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans h.1, ?_⟩
  rw [support_rename_of_injective hf,
    Finset.sum_image fun a _ b _ hab => Finsupp.mapDomain_injective hf hab]
  simpa only [coeff_rename_mapDomain f hf] using h.2

private theorem of_mvpoly_lem_335 {σ γ γ' : Type} {r : ℕ} (c : γ → ℚ) (c' : γ' → ℚ)
    (P : MvPolynomial (γ ⊕ σ) ℤ) :
    AuxNs3157.AuxNs47.subst (Sum.elim c c') (rename (Sum.map Sum.inl (Sum.inl : σ → σ ⊕ Fin r))
        P) =
      rename Sum.inl (AuxNs3157.AuxNs47.subst c P) := by
  simp only [AuxNs3157.AuxNs47.subst, aeval_rename]
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => rcases i with k | l <;> simp [hp]

private theorem of_mvpoly_lem_379 {ι γ γ' : Type} (c : γ → ℚ) (c' : γ' → ℚ)
    (P : MvPolynomial (γ ⊕ ι) ℤ) :
    AuxNs3157.AuxNs47.subst (Sum.elim c c') (rename (Sum.map Sum.inl id) P) =
        AuxNs3157.AuxNs47.subst c P := by
  have h : (Sum.elim (fun k => C (Sum.elim c c' k)) X ∘ Sum.map Sum.inl id : γ ⊕ ι →
      MvPolynomial ι ℚ) = Sum.elim (fun k => C (c k)) X := by
    funext i
    rcases i with k | l <;> rfl
  simp only [AuxNs3157.AuxNs47.subst, aeval_rename, h]

private theorem aux_sym_2151 {γ ι : Type} (c : γ → ℚ) (x : ι → ℚ) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval x (AuxNs3157.AuxNs47.subst c P) = aux_sym_416 c x P := by
  have h : ((aeval x).toRingHom.comp (aeval (Sum.elim (fun k => C (c k)) X)).toRingHom :
      MvPolynomial (γ ⊕ ι) ℤ →+* ℚ) = aux_sym_416 c x := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [aux_sym_416]
    · rintro (k | l) <;> simp [aux_sym_416]
  exact RingHom.congr_fun h P

private theorem mvpoly_eq_zero_lem_7 {σ ν : Type} (Q : MvPolynomial σ ℚ) (j : ν) :
    pderiv (Sum.inr j : σ ⊕ ν) (rename Sum.inl Q) = 0 := by
  classical
  apply pderiv_eq_zero_of_notMem_vars
  intro h
  obtain ⟨k, -, hk⟩ := Finset.mem_image.1 (vars_rename _ _ h)
  exact Sum.inl_ne_inr hk

theorem aux_lem_13021 : finsetDef_250 := by
  intro σ γ' _ _ r g 𝓛 c' x V A hS hA
  classical
  have hF : ∀ l, AuxNs3157.AuxNs47.subst (Sum.elim 𝓛.c c') (mvpolyDef_219 𝓛 γ' (.inl l)) =
      rename Sum.inl (AuxNs3157.AuxNs47.subst 𝓛.c (𝓛.R l)) :=
    fun l => of_mvpoly_lem_335 𝓛.c c' (𝓛.R l)
  have hG : ∀ i, AuxNs3157.AuxNs47.subst (Sum.elim 𝓛.c c') (mvpolyDef_219 𝓛 γ' (.inr i)) =
      AuxNs3157.AuxNs47.subst 𝓛.c (𝓛.ρ i) :=
    fun i => of_mvpoly_lem_379 𝓛.c c' (𝓛.ρ i)
  have hT : ∀ l, Sum.inl l ∈ Finset.univ.map (𝓛.e.trans (Function.Embedding.inl (β := Fin r))) ↔
      l ∈ Finset.univ.map 𝓛.e := by
    intro l; simp [Finset.mem_map]
  have hT' : ∀ i, Sum.inr i ∉ Finset.univ.map
      (𝓛.e.trans (Function.Embedding.inl (β := Fin r))) := by
    intro i; simp [Finset.mem_map]
  refine ⟨?_, ?_, ?_⟩
  · rintro (l | i)
    · exact of_mvpoly_lem_408 (Sum.map_injective.2 ⟨Sum.inl_injective, Sum.inl_injective⟩)
          (hS.2.1 l)
    · exact of_mvpoly_lem_408 (Sum.map_injective.2
          ⟨Sum.inl_injective, Function.injective_id⟩)
        (hS.2.2 i)
  · rintro (l | i) hi <;> dsimp only
    · rw [hF, aeval_rename]
      exact hA.etale.1 l fun h => hi ((hT l).2 h)
    · rw [hG, aux_sym_2151]
      exact hA.zero i
  · intro v aux_sym_6589 hsum
    have h1 : v ∘ Sum.inl = 0 := by
      apply hA.etale.2
      · intro l hl
        exact aux_sym_6589 _ ((hT l).2 hl)
      · intro l hl
        dsimp only
        have := hsum (.inl l) fun h => hl ((hT l).1 h)
        dsimp only at this
        rw [hF, Fintype.sum_sum_type] at this
        simpa [pderiv_rename Sum.inl_injective, aeval_rename, mvpoly_eq_zero_lem_7] using this
    have h2 : v ∘ Sum.inr = 0 := by
      have aux_sym_6395 := hA.aeval_fld_4
      rw [aux_sym_343, AlgHom.map_det] at aux_sym_6395
      by_contra aux_sym_8036
      refine aux_sym_6395 (Matrix.exists_mulVec_eq_zero_iff.1 ⟨_, aux_sym_8036, ?_⟩)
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

end aux_sym_4781.aux_sym_9190.AuxNs207
