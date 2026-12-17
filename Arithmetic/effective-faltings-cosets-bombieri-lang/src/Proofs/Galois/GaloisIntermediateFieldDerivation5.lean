module
public import Proofs.Derivation.DerivationMvpolyAlgHomEq5

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs1690
open Module MvPolynomial

variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

theorem of_alg_hom_lem_196 {ω : AuxNs3590 ρ} {L L' : Type} [Field L] [Field L'] [Algebra k L] [Algebra k L']
    (f : L →ₐ[k] L') {o : Fin (r + 1)} {x : Fin (r + 1) → L} (h : ω.auxDef_5983 o x) :
    ω.auxDef_5983 o fun l => f (x l) :=
  ⟨h.1, show f (x o) = 1 by rw [h.2.1, map_one], fun i => by rw [← comp_aeval_apply, h.2.2 i, map_zero]⟩

theorem alg_hom_mem_lem_12 {C : Type} [Field C] [CharZero C] {z : AlgebraicClosure C}
    (h : ∀ τ : AlgebraicClosure C ≃ₐ[C] AlgebraicClosure C, τ z = z) :
    z ∈ (algebraMap C (AlgebraicClosure C)).range := by
  haveI : IsGalois C (AlgebraicClosure C) := {}
  have := (InfiniteGalois.mem_bot_iff_fixed z).mpr h
  rwa [IntermediateField.mem_bot] at this

theorem alg_hom_sum_exists_lem [CharZero k] (hρ : AuxNs70 ρ) {ω : AuxNs3590 ρ} (G : ω.AuxNs4382) {C C₁ : Type}
    [Field C] [Field C₁] [Algebra k C] [Algebra C C₁] [Algebra k C₁] [IsScalarTower k C C₁] [FiniteDimensional C C₁]
    (P : G.AuxStruct13 C₁) : ∃ Q : G.AuxStruct13 C, G.map hρ (IsScalarTower.toAlgHom k C (AlgebraicClosure C)) Q =
      ∑ σ : C₁ →ₐ[C] AlgebraicClosure C, G.map hρ (σ.restrictScalars k) P := by
  classical
  haveI : CharZero C := charZero_of_injective_algebraMap (algebraMap k C).injective
  set S := ∑ σ : C₁ →ₐ[C] AlgebraicClosure C, G.map hρ (σ.restrictScalars k) P with hS
  have hfix : ∀ τ : AlgebraicClosure C ≃ₐ[C] AlgebraicClosure C,
      G.map hρ ((τ : AlgebraicClosure C →ₐ[C] AlgebraicClosure C).restrictScalars k) S = S := fun τ => by
    let e : (C₁ →ₐ[C] AlgebraicClosure C) ≃ (C₁ →ₐ[C] AlgebraicClosure C) :=
      { toFun := fun σ => (τ : AlgebraicClosure C →ₐ[C] AlgebraicClosure C).comp σ
        invFun := fun σ => (τ.symm : AlgebraicClosure C →ₐ[C] AlgebraicClosure C).comp σ
        left_inv := fun σ => AlgHom.ext fun c => by simp
        right_inv := fun σ => AlgHom.ext fun c => by simp }
    rw [hS, map_sum]
    refine Fintype.sum_equiv e _ _ fun σ => ?_
    rw [G.aux_eq_lem_195 hρ]
    rfl
  obtain ⟨o', z, hz, h_step_40194⟩ := AuxNs3590.AuxStruct13.aux_exists_lem_557 hρ (S : ω.AuxStruct13 (AlgebraicClosure C))
  have h_step_40383 : ∀ l (τ : AlgebraicClosure C ≃ₐ[C] AlgebraicClosure C), τ (z l) = z l := fun l τ => by
    have h1 := G.aux_lem_17408 hρ ((τ : AlgebraicClosure C →ₐ[C] AlgebraicClosure C).restrictScalars k) h_step_40194
    rw [hfix τ] at h1
    obtain ⟨u, -, hu⟩ := h_step_40194.aux_lem_11091 h1
    have hu1 : u = 1 := by
      have := congrFun hu o'
      simp only [AlgHom.coe_restrictScalars', AlgEquiv.coe_algHom, Pi.smul_apply, smul_eq_mul, hz.2.1,
        map_one, mul_one] at this
      exact this.symm
    have := congrFun hu l
    simpa [hu1] using this
  have hmem : S ∈ (G.map hρ (IsScalarTower.toAlgHom k C (AlgebraicClosure C))).range := by
    rw [G.aux_iff_lem_36 hρ _ h_step_40194 hz.2.1]
    intro l
    obtain ⟨c, hc⟩ := alg_hom_mem_lem_12 (h_step_40383 l)
    exact ⟨c, hc⟩
  obtain ⟨Q, hQ⟩ := hmem
  exact ⟨Q, hQ⟩

theorem aux_lem_23307 [CharZero k] (hρ : AuxNs70 ρ) {ω : AuxNs3590 ρ} (G : ω.AuxNs4382) {C C₁ : Type} [Field C]
    [Field C₁] [Algebra k C] [Algebra C C₁] [Algebra k C₁] [IsScalarTower k C C₁] [FiniteDimensional C C₁]
    {o : Fin (r + 1)} {x : Fin (r + 1) → C₁} (hx : ω.auxDef_5983 o x) :
    ∃ (s : Finset (C₁ →ₐ[C] AlgebraicClosure C)) (o' : Fin (r + 1)) (y : Fin (r + 1) → C), 0 < s.card ∧
      ω.auxDef_5983 o' y ∧ ∀ (D : Derivation k (AlgebraicClosure C) (AlgebraicClosure C)) a,
        ω.aux_sym_42 a o' (fun l => algebraMap C (AlgebraicClosure C) (y l)) D =
          ∑ σ ∈ s, ω.aux_sym_42 a o (fun l => σ (x l)) D := by
  classical
  obtain ⟨P, hP⟩ := AuxNs3590.AuxStruct13.aux_sym_4080 (ω := ω) hρ hx.2.2 ⟨o, hx.1, by rw [hx.2.1]; exact one_ne_zero⟩
  obtain ⟨Q, hQ⟩ := alg_hom_sum_exists_lem hρ G (C := C) (P : G.AuxStruct13 C₁)
  obtain ⟨o', y, hy, h_step_34435⟩ := AuxNs3590.AuxStruct13.aux_exists_lem_557 hρ (Q : ω.AuxStruct13 C)
  haveI : Nonempty (C₁ →ₐ[C] AlgebraicClosure C) := ⟨IsAlgClosed.lift⟩
  refine ⟨Finset.univ, o', y, Finset.univ_nonempty.card_pos, hy, fun D a => ?_⟩
  have hQ' := G.aux_lem_17408 hρ (IsScalarTower.toAlgHom k C (AlgebraicClosure C)) h_step_34435
  refine (G.aux_lem_11449 hρ a D hQ' (of_alg_hom_lem_196 _ hy)).symm.trans ?_
  rw [hQ, map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  exact G.aux_lem_11449 hρ a D (G.aux_lem_17408 hρ (σ.restrictScalars k) hP) (of_alg_hom_lem_196 (σ.restrictScalars k) hx)

end AuxNs3019.AuxNs3294.AuxNs1690
