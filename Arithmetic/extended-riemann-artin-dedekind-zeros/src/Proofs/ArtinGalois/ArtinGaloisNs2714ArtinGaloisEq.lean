module

public import Proofs.ArtinGalois.ArtinGaloisNs2714DiffLt

@[expose] public section

namespace ArtinDedekindLSeries.ArtinGaloisNs2714

noncomputable section

open NumberField IsDedekindDomain

variable {G : Type} [Group G] [Fintype G]

namespace ArtinGaloisNs2938

theorem artin_galois_eq_of_rep_lem_6 {ι : Type} {E : ι → Type} [∀ i, AddCommGroup (E i)] [∀ i, Module ℂ (E i)]
    (σ : ∀ i, Representation ℂ G (E i)) (g : G) (x : ∀ i, E i) (i : ι) :
    IsRepRepPropPred σ g x i = σ i g (x i) := rfl

def IsRepPropPred {V : Type} [AddCommGroup V] [Module ℂ V] {ι : Type} {E : ι → Type}
    [∀ i, AddCommGroup (E i)] [∀ i, Module ℂ (E i)] (ρ : Representation ℂ G V)
    (σ : ∀ i, Representation ℂ G (E i)) :
    (ρ.linHom (IsRepRepPropPred σ)).invariants ≃ₗ[ℂ] ∀ i, (ρ.linHom (σ i)).invariants where
  toFun f i := ⟨LinearMap.proj i ∘ₗ f.1, fun g => by
    ext v
    have h := congrArg (fun F : V →ₗ[ℂ] (∀ j, E j) => F v i) (f.2 g)
    simpa only [Representation.linHom_apply, LinearMap.comp_apply, artin_galois_eq_of_rep_lem_6,
      LinearMap.proj_apply] using h⟩
  invFun F := ⟨LinearMap.pi fun i => (F i).1, fun g => by
    ext v i
    have h := congrArg (fun F' : V →ₗ[ℂ] E i => F' v) ((F i).2 g)
    simpa only [Representation.linHom_apply, LinearMap.comp_apply, artin_galois_eq_of_rep_lem_6,
      LinearMap.pi_apply] using h⟩
  map_add' f f' := by
    funext i
    rfl
  map_smul' c f := by
    funext i
    rfl
  left_inv f := by
    ext v i
    rfl
  right_inv F := by
    funext i
    rfl

end ArtinGaloisNs2938

theorem finrank_sum_eq_of_rep_lem {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {ι : Type} [Fintype ι] {E : ι → Type} [∀ i, AddCommGroup (E i)]
    [∀ i, Module ℂ (E i)] [∀ i, FiniteDimensional ℂ (E i)] (ρ : Representation ℂ G V)
    (σ : ∀ i, Representation ℂ G (E i)) :
    Module.finrank ℂ (ρ.linHom (IsRepRepPropPred σ)).invariants =
      ∑ i, Module.finrank ℂ (ρ.linHom (σ i)).invariants := by
  rw [(ArtinGaloisNs2938.IsRepPropPred ρ σ).finrank_eq, Module.finrank_pi_fintype]

end

end ArtinDedekindLSeries.ArtinGaloisNs2714
