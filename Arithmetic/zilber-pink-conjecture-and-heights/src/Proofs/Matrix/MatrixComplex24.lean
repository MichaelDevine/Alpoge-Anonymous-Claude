import Proofs.MvPolynomial.MvpolyMatrixSubgroup13
import Proofs.General.AuxLemmas1515
import Proofs.MvPolynomial.MvpolySubringSubfieldIff
import Proofs.MvPolynomial.MvpolyMatrixFinrankIff4

set_option autoImplicit false
namespace AuxNs5875.aux_sym_10759
open aux_sym_6671 AuxNs1671 AuxNs1671.AuxNs6218
theorem aux_decl_389 (a : AuxStruct182) {g r M : ℕ} {B : AuxNs6218 g} {κ : Type} [Fintype κ] {θ : aux_sym_3583 B.D.n ℝ → κ → ℂ} {𝒯} (b : B.D.Base M θ 𝒯) (M0 : 0 < M)
    (h3 : 3 ∣ M) (go : ∃ c 𝒯, aux_sym_2832.aux_sym_8606 g M c 𝒯) (aux_sym_1403 : ∃ 𝒯, aux_sym_9078.F.AuxNs400 (B.X r) (aux_sym_2838 (aux_sym_2832.co M) θ) 𝒯) 
    (al : ∀ (l : B.L r) x, aux_sym_5787 l x → aux_sym_9078.F.auxDef_14139 (B.X r) (aux_sym_9078.F.aux_sym_4243 (aux_sym_2838 (aux_sym_2832.co M) θ)) (aux_sym_1032 M (aux_sym_179 l x)) ∧
      aux_sym_9078.F.dim (B.X r) (aux_sym_9078.F.aux_sym_4243 (aux_sym_2838 (aux_sym_2832.co M) θ)) (aux_sym_1032 M (aux_sym_179 l x)) = aux_sym_5355 l x) : aux_sym_8736 B r M θ := by
  refine ⟨⟨M0, h3, go, _, b⟩, aux_sym_1403, fun x u z v => ?_, al⟩
  obtain ⟨c, 𝒮, go⟩ := go
  obtain ⟨_, aux_sym_1403⟩ := aux_sym_1403
  have aux_sym_9404 := a.b.aux_sym_9596 g r M c 𝒮 go
  refine ⟨fun p => ?_, ?_⟩
  · obtain ⟨p1, p2⟩ := AuxNs1671.M.of_complex_lem_609 p (aux_sym_1403.ne _ v)
    obtain ⟨γ, c, e⟩ := aux_sym_9404.sep _ u.1 _ v.1 p1
    obtain ⟨δ, d, e'⟩ := (b.sep _ u.2 _ v.2).1 p2
    exact ⟨γ, c, δ, d, x, rfl, Prod.ext e e'⟩
  · rintro ⟨γ, c, δ, d, y, rfl, rfl⟩
    exact AuxNs1671.T.of_complex_lem_365 (((aux_sym_9404.mem γ).1 c).2 _ u.1) ((b.sep _ u.2 _ v.2).2 ⟨δ, d, rfl⟩)
theorem aux_sym_4960 {r : ℕ} : ∀ S ∈ (⊥ : aux_sym_2832.Sub r), S.IsSymm := fun S u => by rw [show S = 0 from u]; exact Matrix.isSymm_zero
theorem aux_sym_10224 (a : AuxStruct182) (f : AuxNs5269.aux_sym_4831 7) : complexDef_563 := fun g M l r B κ _ θ 𝒯 b =>
  have h3 := AuxNs5269.aux_sym_162 l
  (f.lb.aux_sym_3079 g M l r ⊥ aux_sym_4960).elim fun 𝒟 =>
    aux_decl_389 a b l.1 h3 (f.lb.good g M l) (f.aux_sym_10135 g M l r ⊥ 𝒟 h3 B κ θ 𝒯 b).1 (f.aux_sym_1285 g M l r ⊥ 𝒟 h3 B κ θ 𝒯 b)
theorem aux_lem_16925 (a : AuxStruct182) (aux_sym_3798 : auxDef_4049) (aux_sym_10135 : finrankSubfieldComplexDef) (al : auxDef_11638) : complexDef_656 := fun g =>
  aux_sym_2832.AuxNs1460.mono (aux_sym_2832.AuxNs1460.aux_decl_400 (aux_sym_2832.AuxNs1460.aux_decl_400 (a.b.fld_134 g) (a.b.fld_2600 g)) (aux_sym_2832.AuxNs1460.aux_decl_400 (aux_sym_10135 g) (aux_sym_1285 a aux_sym_3798 aux_sym_10135 al g)))
    fun _ M0 ⟨⟨go, mu⟩, aux_sym_10135, al⟩ h3 r B κ _ θ 𝒯 b => (mu r ⊥ aux_sym_4960).elim fun 𝒟 =>
      aux_decl_389 a b M0 h3 go (aux_sym_10135 r ⊥ 𝒟 h3 B κ θ 𝒯 b).1 (al r ⊥ 𝒟 h3 B κ θ 𝒯 b)
end AuxNs5875.aux_sym_10759
