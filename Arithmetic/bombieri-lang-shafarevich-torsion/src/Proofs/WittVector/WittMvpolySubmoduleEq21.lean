import Proofs.MvPolynomial.MvpolyPrimeLe

noncomputable section
namespace aux_sym_5167.AuxNs1036.AuxNs793
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_10678.AuxNs243 aux_sym_5167.aux_sym_10058
open aux_sym_5167.V.aux_sym_280 (submoduleDef_114)
open aux_sym_4249.aux_sym_1256 (aux_sym_7932)

namespace AuxStruct29
variable {p : ℕ} [Fact p.Prime] {α β κ : Type} [Fintype α] [Fintype β] [Fintype κ] (D : AuxStruct29 p α β κ)

private theorem aux_eq_lem_15879 : D.aux_sym_296 ∘ Sum.inl = D.aux_sym_10398 := rfl

private theorem alg_hom_eq_lem_37 (F : AuxNs536 (aux_sym_7932 p) D.n α) :
    ev (aux_sym_7932 p) (fun _ : α => D.n) D.aux_sym_10398 F = algebraMap _ D.Field F := by
  have h : ev (aux_sym_7932 p) (fun _ : α => D.n) D.aux_sym_10398 = IsScalarTower.toAlgHom (aux_sym_7932 p) (AuxNs536 (aux_sym_7932 p) D.n α) D.Field := by
    refine MvPolynomial.algHom_ext fun v => ?_
    rw [aux_lem_23598, IsScalarTower.coe_toAlgHom', aux_sym_10398, WittVector.map_coeff]
    simp [aux_sym_3790, v.2]
    rfl
  rw [h, IsScalarTower.coe_toAlgHom']

private theorem witt_alg_hom_of_mvpoly_lem_2 (P : MvPolynomial α (AuxNs265 p)) :
    wittMvpolyRingHomDef p (aux_sym_7932 p) D.aux_sym_10398 P =
      WittVector.map (algebraMap (AuxNs536 (aux_sym_7932 p) D.n α) D.Field) (wittMvpolyRingHomDef p (aux_sym_7932 p) (aux_sym_3790 p _ (aux_sym_7932 p)) P) := by
  rw [wittMvpolyRingHomDef, wittMvpolyRingHomDef, coe_eval₂Hom, coe_eval₂Hom, eval₂_comp_left]
  congr 1

theorem aux_eq_lem_16152 : pull p (aux_sym_7932 p) D.n .inl D.coeffDef_34 = aux_sym_5221 p (aux_sym_7932 p) D.n (β := β) D.den := by
  have h := congrArg (fun w => WittVector.coeff w 0) (aux_sym_5167.V.aux_sym_309.AuxNs3557.witt_eval_of_mvpoly_lem (p := p) (K := aux_sym_7932 p) D.n
    (Sum.inl : α → α ⊕ β) id D.den)
  simp only [WittVector.map_coeff, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, id] at h
  rw [coeffDef_34, map_pow, aux_sym_5221, wittMvpolyRingHomDef, wittMvpolyRingHomDef, coe_eval₂Hom, coe_eval₂Hom, MvPolynomial.algebraMap_eq]
  exact congrArg (· ^ p ^ (D.n - 1)) h

theorem coeff_ne_zero_lem_5 : (wittMvpolyRingHomDef p (aux_sym_7932 p) (D.aux_sym_296 ∘ .inl) D.den).coeff 0 ≠ 0 := by
  rw [aux_eq_lem_15879, witt_alg_hom_of_mvpoly_lem_2, WittVector.map_coeff]
  refine (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 fun h0 => D.fld_988 ?_
  rw [← aux_eq_lem_16152, coeffDef_34, h0, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero), map_zero]

theorem aux_eq_lem_6626 : wittMvpolyRingHomDef p (aux_sym_7932 p) D.aux_sym_10398 D.den * D.wittDef_26 = 1 := by
  have : CharP D.Field p :=
    charP_of_injective_algebraMap (algebraMap (aux_sym_7932 p) D.Field).injective p
  exact Ring.mul_inverse_cancel _ (WittVector.isUnit_of_coeff_zero_ne_zero _ D.coeff_ne_zero_lem_5)

theorem aux_lem_21515 (l : β) :
    wittMvpolyRingHomDef p (aux_sym_7932 p) (D.aux_sym_296 ∘ .inl) D.den * D.aux_sym_296 (.inr l) = wittMvpolyRingHomDef p (aux_sym_7932 p) (D.aux_sym_296 ∘ .inl) (D.num l) := by
  rw [aux_eq_lem_15879, show D.aux_sym_296 (.inr l) = D.wittDef_26 * wittMvpolyRingHomDef p (aux_sym_7932 p) D.aux_sym_10398 (D.num l) from rfl,
    ← mul_assoc, aux_eq_lem_6626, one_mul]

theorem aux_lem_31100 (F : AuxNs536 (aux_sym_7932 p) D.n α) : D.algHomDef_22 (pull p (aux_sym_7932 p) D.n .inl F) = algebraMap _ D.Field F := by
  rw [algHomDef_22, (D.aux_sym_6574 Sum.inl Sum.inl_injective).2.2.1, aux_eq_lem_15879, alg_hom_eq_lem_37]

theorem aux_injective_lem_105 : Function.Injective (ev (aux_sym_7932 p) (fun _ : α => D.n) (D.aux_sym_296 ∘ .inl)) := by
  intro F G h
  rw [aux_eq_lem_15879, alg_hom_eq_lem_37, alg_hom_eq_lem_37] at h
  exact IsFractionRing.injective _ _ h

theorem submodule_exists_lem (h : auxDef_5240 p D.n D.den D.num D.ρ D.u (D.τ ∘ .inl) D.γ D.k D.len) :
    ∃ 𝒞 : ℕ → Submodule (aux_sym_7932 p) D.Field, D.submodule_aux_3 𝒞 := by
  obtain ⟨𝒞, h𝒞⟩ := h D.Field D.aux_sym_296 D.wittDef_26 D.aux_eq_lem_6626 fun _ => rfl
  exact ⟨𝒞, h𝒞⟩

end AuxStruct29
end aux_sym_5167.AuxNs1036.AuxNs793
