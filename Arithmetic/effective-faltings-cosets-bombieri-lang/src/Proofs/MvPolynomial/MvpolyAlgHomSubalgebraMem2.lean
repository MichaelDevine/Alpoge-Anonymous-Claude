module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace53
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationIff2

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs5908
open MvPolynomial Pointwise

theorem mem_of_mvpoly_alg_hom_lem_7 (S : AuxNs1802) {Ω C : Type} [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω]
    [IsScalarTower S.k S.E Ω] [Field C] [Algebra S.k C] [Algebra S.E C] [IsScalarTower S.k S.E C] [Algebra C Ω]
    [IsScalarTower S.E C Ω] [IsScalarTower S.k C Ω] {aux_sym_1448 : S.G.AuxStruct13 Ω} {ξ : Fin (S.r + 1) → Ω} (h_step_42658 : aux_sym_1448.AuxNs346 ξ)
    {aux_sym_3882 : S.G.AuxStruct13 C} {η : Fin (S.r + 1) → C} (h_step_34479 : aux_sym_3882.AuxNs346 η) (h_step_30771 : AuxNs2546 C ξ η)
    {H : AddSubgroup (S.G.AuxStruct13 S.E)}
    (hH : S.aux_sym_2671 (aux_sym_1448 - S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) aux_sym_3882) = H)
    (hstab : H ≤ S.aux_sym_9847 aux_sym_1448) {ι' : Type} {σ : ι' → MvPolynomial (Fin (S.r + 1)) S.k} (hσ : AuxNs70 σ)
    (h_step_41680 : aux_sym_1448.aux_sym_7508 σ) (A : Subalgebra S.E Ω) (φ : A →ₐ[S.E] S.E) (h_step_50307 : ∀ l, ξ l ∈ A)
    (h_step_19991 : ∀ l, algebraMap C Ω (η l) ∈ A) {P Q : S.G.AuxStruct13 S.E} (hP : P.AuxNs346 fun l => φ ⟨ξ l, h_step_50307 l⟩)
    (hQ : Q.AuxNs346 fun l => φ ⟨algebraMap C Ω (η l), h_step_19991 l⟩) : P - Q ∈ H ∧ ∀ b ∈ H, (Q + b).aux_sym_7508 σ := by
  classical
  have h_step_1687 : ∀ (t : Fin (S.r + 1) → A) (q : MvPolynomial (Fin (S.r + 1)) S.E),
      aeval (fun l => (t l : Ω)) q = 0 → aeval (fun l => φ (t l)) q = 0 := by
    intro t q hq
    have h2 : A.val (aeval t q) = aeval (fun l => (t l : Ω)) q :=
      DFunLike.congr_fun (MvPolynomial.comp_aeval t A.val) q
    have h1 : aeval t q = 0 := Subtype.val_injective (by
      change A.val (aeval t q) = A.val 0
      rw [h2, hq, map_zero])
    have h3 : φ (aeval t q) = aeval (fun l => φ (t l)) q := DFunLike.congr_fun (MvPolynomial.comp_aeval t φ) q
    rw [← h3, h1, map_zero]
  have hspec : ∀ {K : Type} [Field K] [Algebra S.k K] [Algebra S.E K] (X : S.G.AuxStruct13 K) (p : S.G.AuxStruct13 S.E)
      (t : Fin (S.r + 1) → K) (s : Fin (S.r + 1) → S.E), X.AuxNs346 t → p.AuxNs346 s →
      (∀ q : MvPolynomial (Fin (S.r + 1)) S.E, aeval t q = 0 → aeval s q = 0) → X.AuxNs3351 S.E p := by
    intro K _ _ _ X p t s hX hp h q e hq h0
    have h_step_19629 : AuxNs70 (fun _ : Unit => q) := fun _ => ⟨e, hq⟩
    have h1 := (hX.aux_sym_7477 h_step_19629).1 (fun _ => h0) ()
    exact (hp.aux_sym_7477 h_step_19629).2 (fun _ => h q h1) ()
  obtain ⟨J, aux_sym_5952, -⟩ := S.aux_lem_8981 A.val Subtype.val_injective φ
  have hPJ : (aux_sym_1448, P) ∈ J := (aux_sym_5952 _ _).2 ⟨fun l => ⟨ξ l, h_step_50307 l⟩, h_step_42658, hP⟩
  have h_step_38694 : (S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) aux_sym_3882, Q) ∈ J :=
    (aux_sym_5952 _ _).2 ⟨fun l => ⟨algebraMap C Ω (η l), h_step_19991 l⟩, S.G.aux_lem_17408 S.homogeneous _ h_step_34479, hQ⟩
  obtain ⟨t, h_step_29547, h_step_8505⟩ := (aux_sym_5952 _ _).1 (J.sub_mem hPJ h_step_38694)
  refine ⟨?_, fun b hb => ?_⟩
  · have h : P - Q ∈ S.aux_sym_2671 (aux_sym_1448 - S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) aux_sym_3882) :=
      hspec _ _ _ _ h_step_29547 h_step_8505 fun q hq => h_step_1687 t q hq
    rw [hH] at h
    exact h
  ·
    have h_step_37742 : Q ∈ S.aux_sym_2671 aux_sym_1448 := by
      refine hspec _ _ _ _ h_step_42658 hQ fun q hq => h_step_1687 (fun l => ⟨algebraMap C Ω (η l), h_step_19991 l⟩) q ?_
      have h1 : aeval η (map (algebraMap S.E C) q) = 0 := h_step_30771 _ (by rw [aeval_map_algebraMap]; exact hq)
      rw [aeval_map_algebraMap] at h1
      change aeval (algebraMap C Ω ∘ η) q = 0
      rw [aeval_algebraMap_apply, h1, map_zero]
    have hbs : b +ᵥ S.aux_sym_2671 aux_sym_1448 = S.aux_sym_2671 aux_sym_1448 := AddAction.mem_stabilizer_iff.1 (hstab hb)
    have hQb : Q + b ∈ S.aux_sym_2671 aux_sym_1448 := by
      rw [← hbs, add_comm]
      exact Set.vadd_mem_vadd_set h_step_37742
    intro i
    obtain ⟨e, he⟩ := hσ i
    have h := hQb (map (algebraMap S.k S.E) (σ i)) e (he.map _) (by rw [aeval_map_algebraMap]; exact h_step_41680 i)
    rwa [aeval_map_algebraMap] at h

end AuxNs3019.AuxNs3294.AuxNs5908
