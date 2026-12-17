module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace53
public import Proofs.MvPolynomial.MvpolyMatrixDet143

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs1802
open MvPolynomial aux_sym_5167.V.aux_sym_7037

variable (S : AuxNs1802)

theorem eval_ne_zero_of_mvpoly_lem_9 {σ : Type} [Finite σ] {A : MvPolynomial σ ℤ} (hA : A ≠ 0) {N : ℕ}
    (hN : A.totalDegree ≤ N) : ∃ c : σ → ℕ, (∀ i, c i ≤ N) ∧ eval (fun i => (c i : ℤ)) A ≠ 0 := by
  classical
  by_contra h
  push_neg at h
  refine hA (eq_zero_of_eval_zero_at_prod_finset A (fun _ => (Finset.range (N + 1)).image (Nat.cast : ℕ → ℤ))
    (fun i => ?_) fun x hx => ?_)
  · rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    exact Nat.lt_succ_of_le ((degreeOf_le_totalDegree A i).trans hN)
  · choose c hc hcx using fun i => Finset.mem_image.1 (hx i)
    have hx' : x = fun i => (c i : ℤ) := funext fun i => (hcx i).symm
    subst hx'
    exact h c fun i => Nat.lt_succ_iff.1 (Finset.mem_range.1 (hc i))

theorem AuxNs5504.aux_exists_lem_51 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (h_step_27836 : AuxNs3687 G) {g : ℕ} {θ : S.k} {Ω C : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra S.k Ω]
    [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] [Field C] [Algebra S.k C] [Algebra S.E C] [IsScalarTower S.k S.E C]
    [Algebra C Ω] [IsScalarTower S.E C Ω] [IsScalarTower S.k C Ω] {P : S.G.AuxStruct13 Ω} {o : Fin (S.r + 1)}
    {ξ : Fin (S.r + 1) → Ω}
    (Γ : S.AuxNs5504 g θ P o ξ C) :
    ∃ (Q : S.G.AuxStruct13 C) (η : Fin (S.r + 1) → C), S.ω.auxDef_5983 o η ∧ Q.AuxNs346 η ∧
      (∀ l, aux_sym_9536 (G (G (2 * g))) Γ.u (η l)) ∧ AuxNs2546 C ξ η := by
  classical
  have hcard : Fintype.card (Fin Γ.a) + Fintype.card Γ.T + Fintype.card (Fin (S.r + 1)) ≤ 2 * g := by
    have h0 := Γ.card
    have h1 : Γ.T.card ≤ S.r + 1 := by simpa using Finset.card_le_univ Γ.T
    simp only [Fintype.card_fin, Fintype.card_coe]
    omega
  obtain ⟨A, h_step_37854, h_step_29732, hA⟩ := h_step_27836 (2 * g) Ω C (Fin Γ.a) Γ.T (Fin (S.r + 1)) Γ.u (fun t : Γ.T => ξ t) ξ hcard
    Γ.basis.1 Γ.closure fun l => (Γ.size l).mono (by omega)
  obtain ⟨c, hc, h_step_54585⟩ := eval_ne_zero_of_mvpoly_lem_9 h_step_37854 h_step_29732
  obtain ⟨η, h_step_50033, aux_sym_2720⟩ := hA _ c (hG.aux_sym_117 _).le hc h_step_54585
  have hspec : AuxNs2546 C ξ η := fun q hq => by
    simpa [aeval_rename] using aux_sym_2720 (rename Sum.inr q) (by simpa [aeval_rename] using hq)
  obtain ⟨hΛ, h_step_52872, hρ⟩ := Γ.aux_sym_9201
  have h_step_4986 : η o = 1 := by
    have h := hspec (X o - 1) (by simp [h_step_52872])
    rw [map_sub, aeval_X, map_one] at h
    exact sub_eq_zero.1 h
  have h_step_2032 : ∀ i, aeval η (S.ρ i) = 0 := fun i => by
    have := hspec (map (algebraMap S.k C) (S.ρ i)) (by rw [aeval_map_algebraMap]; exact hρ i)
    rwa [aeval_map_algebraMap] at this
  obtain ⟨Q, hQ⟩ : ∃ Q : S.G.AuxStruct13 C, Q.AuxNs346 η :=
    AuxNs3590.AuxStruct13.aux_sym_4080 (ω := S.ω) S.homogeneous h_step_2032 ⟨o, hΛ, by rw [h_step_4986]; exact one_ne_zero⟩
  exact ⟨Q, η, ⟨hΛ, h_step_4986, h_step_2032⟩, hQ, h_step_50033, hspec⟩

end AuxNs3019.AuxNs3294.AuxNs1802
