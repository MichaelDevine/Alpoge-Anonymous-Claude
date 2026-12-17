module
public import Proofs.IntermediateField.IntermediateFieldMvpolyAlgHomNeZero2
public import Proofs.MvPolynomial.MvpolyLocalizationOptionExists2
public import Proofs.MvPolynomial.MvpolyFinsetAeval6
public import Proofs.MvPolynomial.MvpolySubmoduleIdealEq2

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs890.AuxNs5613
open aux_sym_4157 MvPolynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_7037

theorem aux_exists_lem_212 (P : Pair) (m k N : ℕ) (f : Fin N → P.K)
    (hf : ∀ i, P.prodDef_20 m k (f i)) :
    ∃ g T, auxDef_12992 g P T m k f ∧ AuxNs3507 g P m k f := by
  classical
  obtain ⟨𝒞⟩ := AuxNs6103.aux_lem_26020 P m k N f hf
  obtain ⟨T, hT⟩ := exists_of_intermediate_field_lem_4 P P.x P.intermediate_field_fld_3
  let ι : Type :=
    (Fin 𝒞.aux_sym_5798 × Fin 𝒞.aux_sym_10853 × Fin m × Fin P.n) ⊕ (Fin (P.M + 1) × Fin (P.M + 1) × Bool)
  let v : ι → P.K := Sum.elim (fun q => 𝒞.u q.1 q.2.1 q.2.2.1 q.2.2.2)
    fun q => if q.2.2 then 1 + P.x q.1 / P.x q.2.1 else P.x q.1 / P.x q.2.1
  let e := Fintype.equivFin ι
  let u := v ∘ e.symm
  have h_step_43326 : auxDef_5547 P m k u f := aux_lem_22952 𝒞 u
    (fun p a l i => ⟨e (.inl (p, a, l, i)), by simp [u, v]⟩)
    fun i b => ⟨⟨e (.inr (i, b, false)), by simp [u, v]⟩, ⟨e (.inr (i, b, true)), by simp [u, v]⟩⟩
  obtain ⟨g₁, hg₁⟩ := aux_exists_lem_256 P u
  obtain ⟨g₂, hg₂⟩ := aux_exists_lem_256 P fun i => f i / P.aux_sym_10671 (P.x ∘ T) ^ m
  choose g₃ hg₃ using aux_exists_lem_547 P hT
  choose g₄ hg₄ using fun j => aux_lem_13398 (P.g j)
  have h₃ : ∀ b, g₃ b ≤ ∑ b, g₃ b := fun b =>
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)
  have h₄ : ∀ j, g₄ j ≤ ∑ j, g₄ j := fun j =>
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  obtain ⟨G, hM, hN, ht, hG₁, hG₂, h_step_32713, h_step_16145⟩ : ∃ G, P.M + P.r ≤ G ∧ m + k + N ≤ G ∧
      Fintype.card ι ≤ G ∧ g₁ ≤ G ∧ g₂ ≤ G ∧ (∀ b, g₃ b ≤ G) ∧ ∀ j, g₄ j ≤ G :=
    ⟨P.M + P.r + (m + k + N) + Fintype.card ι + g₁ + g₂ + ∑ b, g₃ b + ∑ j, g₄ j,
      by omega, by omega, by omega, by omega, by omega,
      fun b => by have := h₃ b; omega, fun j => by have := h₄ j; omega⟩
  refine ⟨G, T, ⟨⟨hM, hT.1, fun b => aux_sym_10705 (h_step_32713 b) (hg₃ b),
    fun j => aux_sym_6714 (h_step_16145 j) (hg₄ j)⟩, hN, fun i => aux_sym_3880 hG₂ (hg₂ i)⟩, _, ht, u,
    fun l => aux_sym_3880 hG₁ (hg₁ l), h_step_43326⟩

end aux_sym_5167.AuxNs890.AuxNs5613
