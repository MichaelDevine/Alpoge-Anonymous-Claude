module

public import Proofs.Convex.ConvexDistNnreal

@[expose] public section

noncomputable section

namespace aux_sym_10207.AuxNs1824.AuxNs6320.DistNs3

open aux_sym_4249 aux_sym_4249.aux_sym_10020 aux_sym_4249.aux_sym_1256

variable {𝔏 : Type*} [aux_sym_7861 𝔏] {X : Type*} [MetricSpace X]


variable (S : AuxNs6320 𝔏 X)

theorem aux_lem_29300 (aux_sym_7570 : Set (aux_sym_6440 𝔏)) (n : X) {k k' : ℕ} (h : k ≤ k') :
    S.aux_sym_427 aux_sym_7570 n k ⊆ S.aux_sym_427 aux_sym_7570 n k' := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans fun m hm => Or.inl hm

theorem aux_subset_lem_122 (aux_sym_7570 : Set (aux_sym_6440 𝔏)) {n m : X} {j : ℕ} (hm : m ∈ S.aux_sym_427 aux_sym_7570 n j) (i : ℕ) :
    S.aux_sym_427 aux_sym_7570 m i ⊆ S.aux_sym_427 aux_sym_7570 n (j + i) := by
  induction i with
  | zero =>
    intro μ hμ
    have h : μ = m := hμ
    subst h
    exact hm
  | succ i ih =>
    rintro μ (hμ | ⟨n', hn', z, hz, rfl⟩)
    · exact Or.inl (ih hμ)
    · exact Or.inr ⟨n', ih hn', z, hz, rfl⟩

theorem aux_sym_10336 {aux_sym_7570 : Set (aux_sym_6440 𝔏)} {Λ μ : X} (hμ : μ ∈ S.aux_sym_427 aux_sym_7570 Λ 2) :
    μ = Λ ∨ (∃ z ∈ aux_sym_7570, μ = S.R Λ z) ∨ ∃ z ∈ aux_sym_7570, ∃ w ∈ aux_sym_7570, μ = S.R (S.R Λ z) w := by
  rcases hμ with (hμ | ⟨n', hn', z, hz, rfl⟩) | ⟨n', hn', w, hw, rfl⟩
  · exact Or.inl hμ
  · have h : n' = Λ := hn'
    subst h
    exact Or.inr (Or.inl ⟨z, hz, rfl⟩)
  · rcases hn' with hn' | ⟨n'', hn'', z, hz, rfl⟩
    · have h : n' = Λ := hn'
      subst h
      exact Or.inr (Or.inl ⟨w, hw, rfl⟩)
    · have h : n'' = Λ := hn''
      subst h
      exact Or.inr (Or.inr ⟨z, hz, w, hw, rfl⟩)

theorem dist_le_lem_43 {m m' : X} (hm : m ∈ S.Z) (hm' : m' ∈ S.Z) {y : aux_sym_6440 𝔏} (hy : auxDef_1821 y) :
    |S.b y m - S.b y m'| ≤ aux_sym_2804 y * dist m m' := by
  have h0 : auxDef_1821 (0 : aux_sym_6440 𝔏) := aux_sym_6440.aux_sym_8397
  have h := S.aux_sym_2541 m hm m' hm' y 0 hy h0
  rw [S.aux_sym_4556 m hm, S.aux_sym_4556 m' hm', sub_zero, sub_zero] at h
  exact h

end aux_sym_10207.AuxNs1824.AuxNs6320.DistNs3

