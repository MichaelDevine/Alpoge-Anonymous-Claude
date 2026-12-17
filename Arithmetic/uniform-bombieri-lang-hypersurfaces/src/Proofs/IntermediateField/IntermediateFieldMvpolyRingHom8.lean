import Proofs.IntermediateField.IntermediateFieldMvpolyPoly20
import Proofs.IntermediateField.IntermediateFieldDerivationSubmodule
import Proofs.Valuation.ValuationMvpolyPolyEq2

set_option autoImplicit false
noncomputable section
namespace AuxNs2186.AuxNs6832
open MvPolynomial IntermediateField Set
open Filter hiding map

theorem aux_sym_9828 (d0 : AuxNs2186.mvpolyAlgHomCoeffDef_2) (aux_sym_572 : AuxNs2186.mvpolyDef_49) : AuxNs2186.auxDef_11408 := by
  intro k K _ _ _ _ fg ι _ _ ac ne τ y tb R hR
  have s : ∀ c : K, aux_sym_43 c R = ev (RingHom.id K) c R := fun c => aux_decl_338 c R
  obtain ⟨g, B, E, nz⟩ := aux_decl_22 ((s _).symm.trans_ne (hR 0))
  obtain ⟨δ, h_step_10505⟩ := (d0 k K fg ι ac ne (Option τ) y tb B).2.1 fun z => nz K (RingHom.id K) 0 (by rw [z, map_zero])
  have aux_sym_6713 : ∀ c, g.eval (algebraMap k K c) ≠ 0 := fun c z => hR c (by rw [s, E, z, map_zero, zero_mul])
  refine ⟨δ, B, h_step_10505, fun c => ⟨_, inv_ne_zero (aux_sym_6713 c), fun O o => ?_⟩, ?_⟩
  · have b : ∀ β, O.valuation (B.coeff β) ≤ aux_sym_10007 O B := fun β => by
      by_cases u : β ∈ B.support
      · exact Finset.le_sup (f := fun α => O.valuation (B.coeff α)) u
      · rw [notMem_support_iff.1 u, map_zero]
        exact zero_le
    have : aux_sym_10007 O (aux_sym_43 (algebraMap k K c) R) ≤ O.valuation (g.eval (algebraMap k K c)) * aux_sym_10007 O B := Finset.sup_le fun α _ => by
      rw [s, E, coeff_C_mul, map_mul]
      exact mul_le_mul' le_rfl (val _ b (O.valuation_le_one ⟨_, o.1 c⟩) α)
    rw [pow_zero, mul_one, map_inv₀]
    exact (mul_le_mul' le_rfl this).trans_eq (inv_mul_cancel_left₀ ((map_ne_zero _).2 (aux_sym_6713 c)) _)
  obtain ⟨c₀, c0, P, aux_sym_5409, aux_sym_2418⟩ := h_step_10505
  have := tb.isAlgebraic_field
  have := (fg.top (adjoin k (range y))).fin
  have : Fintype (K →ₐ[adjoin k (range y)] AlgebraicClosure K) := minpoly.AlgHom.fintype _ _ _
  obtain ⟨φ, hφ⟩ : ∃ φ : MvPolynomial ι k →ₐ[k] AlgebraicClosure K, φ = aeval (algebraMap K (AlgebraicClosure K) ∘ y) := ⟨_, rfl⟩
  have inj : Function.Injective φ.toRingHom := hφ ▸
    tb.1.map' (f := IsScalarTower.toAlgHom k K (AlgebraicClosure K)) (algebraMap K (AlgebraicClosure K)).injective
  have key : ∀ t, ∏ σ : K →ₐ[adjoin k (range y)] AlgebraicClosure K, ev σ.toRingHom t B = C c₀ * ev φ.toRingHom t P := fun t => by
    have := congrArg (ev (RingHom.id _) t) aux_sym_2418
    rw [aux_sym_225, finprod_eq_prod_of_fintype, map_prod, map_mul, aux_lem_6943, aux_sym_5223, ← hφ] at this
    simpa only [aux_lem_7174, RingHom.id_comp, RingHom.id_apply] using this
  have h2 : ∀ t, ev φ.toRingHom t P ≠ 0 := fun t =>
    right_ne_zero_of_mul ((key t).symm.trans_ne (Finset.prod_ne_zero_iff.2 fun σ _ => nz _ _ _))
  filter_upwards [aux_sym_168 (k := k) inj aux_sym_5409.1 h2, aux_sym_92 (P := P) fun z => h2 0 (by rw [z, map_zero])] with c p1 p2
  have aux_sym_7769 : aux_sym_235 k y δ (ev (RingHom.id K) (algebraMap k K c) B) := ⟨c₀, c0, _, ⟨p1, p2.trans aux_sym_5409.2⟩, by
    have q : φ.toRingHom (algebraMap k _ c) = algebraMap k _ c := φ.commutes c
    rw [aux_sym_225, finprod_eq_prod_of_fintype, aux_sym_5223, ← hφ, aux_eq_lem_16167, RingHom.comp_id, q, ← key]
    refine Finset.prod_congr rfl fun σ _ => ?_
    have q' : σ.toRingHom (algebraMap k K c) = algebraMap k _ c := (σ.restrictScalars k).commutes c
    rw [aux_eq_lem_16167, RingHom.comp_id, q']⟩
  have a := aux_sym_572 k K fg ι ac ne τ y tb
  have := (a.2 _ 0 δ (a.1 _ (aux_sym_6713 c))).1 _ aux_sym_7769
  rwa [zero_add, ← E, ← s] at this

end AuxNs2186.AuxNs6832
