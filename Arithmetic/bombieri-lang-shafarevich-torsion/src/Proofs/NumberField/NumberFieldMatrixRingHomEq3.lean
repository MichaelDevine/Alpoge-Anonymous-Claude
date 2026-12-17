import Proofs.NumberField.NumberFieldMatrixFinrankDefs
import Proofs.MvPolynomial.MvpolyMatrixRingHomLe
set_option autoImplicit false

namespace aux_sym_3085.P.AuxNs4800
open aux_sym_3085.P.AuxNs104

theorem move {g : ℕ} {I J G T : Type} [Fintype I] [Fintype J] [AddCommGroup G] [AddCommGroup T] {e : Q →+* ℂ} {Λ : AddSubgroup (Fin g → ℂ)}
    {u : AddSubgroup ((Fin g → ℂ) × G)} {H : Matrix (Fin g) (Fin g) ℂ} {ϑ : (Fin g → ℂ) → I → ℂ} {y : G → I → Q} (f : aux_decl_960 e Λ u H ϑ y)
    (θ : G ≃+ T) (σ : I ≃ J) (x : T → J → Q) (p : ∀ P, aux_sym_5591 (y P) (x (θ P) ∘ σ)) :
    ∃ u', aux_decl_960 e Λ u' H (fun z => ϑ z ∘ σ.symm) x := by
  obtain ⟨u', m⟩ : ∃ u' : AddSubgroup ((Fin g → ℂ) × T), ∀ z a, (z, a) ∈ u' ↔ (z, θ.symm a) ∈ u :=
    ⟨u.comap ((AddMonoidHom.id _).prodMap θ.symm.toAddMonoidHom), fun _ _ => Iff.rfl⟩
  have k : ∀ z, (∃ a, (z, a) ∈ u) → ∃ a, (z, a) ∈ u' := fun z ⟨a, h⟩ => ⟨θ a, (m _ _).2 (by rwa [θ.symm_apply_apply])⟩
  refine ⟨u', ⟨f.base.aux_sym_5846, f.base.aux_sym_3763, fun a => (f.base.aux_sym_1139 _).imp fun z h => (m z a).2 h, ⟨fun z => ?_, fun a h => ?_⟩,
      fun z n n0 h => k z (f.base.tor z n n0 h)⟩,
    ⟨f.aux_sym_6746.aux_sym_8293, differentiable_pi.2 fun j => differentiable_pi.1 f.aux_sym_6746.diff (σ.symm j),
      fun l hl => (f.aux_sym_6746.aux_sym_5201 l hl).imp fun χ h => ⟨h.1, fun z => funext fun j => congrFun (h.2 z) (σ.symm j)⟩⟩,
    fun z h => f.ne z (aux_decl_16 σ h), fun z a h => ?_, fun z w c h => f.inj z w c (aux_decl_16 σ h), fun z c η h => k z (f.all z c _ (all e σ h))⟩
  · rw [m, map_zero]
    exact f.base.ker.1 z
  · exact θ.symm.map_eq_zero_iff.1 (f.base.ker.2 _ ((m _ _).1 h))
  · obtain ⟨κ, hκ⟩ := f.val z _ ((m _ _).1 h)
    obtain ⟨c, -, hc⟩ := p (θ.symm a)
    rw [θ.apply_symm_apply] at hc
    exact ⟨_, val e σ hκ hc⟩

theorem aux_sym_353 (mod : auxDef_229) (aux_sym_7594 : AuxNs6879) (vr : auxDef_5444) (aux_sym_1346 : auxDef_3961) {ι T D : Type} [Fintype ι] [AddCommGroup T] [AddCommGroup D] {k : aux_sym_789} [NumberField k]
    {R β : ℕ} {x : T → ι → Q} {ξ : D → ι → Q} {τ : D →+ T} (M : AuxNs5612 k R β x ξ τ) (e : Q →+* ℂ) :
    ∃ (A : aux_sym_5167.aux_sym_6953.AuxNs6036 k) (_ : AuxNs43 A (Fintype.card ι)) (θ : AuxStruct92 A ≃+ T), (∀ a, aux_sym_9773 k (x a) → ∃ P, θ (up A P) = a) ∧
      ∃ (Λ : AddSubgroup (Fin A.dim → ℂ)) (u H ϑ : _), aux_decl_960 e Λ u H ϑ x := by
  obtain ⟨L, G, q, -⟩ := mod ι T D k R β x ξ τ M
  obtain ⟨A, c, θ, σ, h1, h2, -⟩ := vr k ι T x L q.aux_sym_8728 q.aux_sym_9241 M.inj (fun y aux_sym_3129 h => M.cut y aux_sym_3129 fun p hp => by
    obtain ⟨P, hP⟩ := aux_sym_198 p
    have := hP 1 y
    rw [one_smul, one_pow, one_mul] at this
    exact this.symm.trans (h P fun a c => (hP c _).trans (mul_eq_zero_of_right _ (hp a)))) M.aux_sym_5331.aux_sym_4779 fun γ a =>
      (aux_sym_7594 ι T D k R β x ξ τ M γ.toRingEquiv fun z m => γ.commutes ⟨z, m⟩).elim fun ρ h => ⟨ρ a, h a⟩
  obtain ⟨y, Ω, j, Λ, u, E⟩ := aux_sym_1346 k A _ c e
  obtain ⟨H, ϑ, t1, -, t2, aux_sym_9222, aux_sym_8421, aux_sym_9739⟩ := E.aux_sym_5344
  obtain ⟨u', f⟩ := move ⟨E.base, t1, t2, aux_sym_9222, aux_sym_8421, aux_sym_9739⟩ θ σ x (h1 y E.aux_sym_1184)
  exact ⟨A, c, θ, h2, Λ, u', H, _, f⟩

end aux_sym_3085.P.AuxNs4800

theorem aux_sym_3085.P.aux_sym_4255 (mod : aux_sym_3085.auxDef_229) (aux_sym_7594 : aux_sym_3085.AuxNs6879) (vr : aux_sym_3085.auxDef_5444) (aux_sym_1346 : aux_sym_3085.auxDef_3961) : aux_sym_3085.complexDef_83 := by
  intro ι T D _ _ _ k R β x ξ τ M e
  have : NumberField k := @NumberField.mk k _ _ M.fd
  obtain ⟨A, -, -, -, h⟩ := aux_sym_3085.P.AuxNs4800.aux_sym_353 mod aux_sym_7594 vr aux_sym_1346 M e
  exact ⟨_, h⟩
