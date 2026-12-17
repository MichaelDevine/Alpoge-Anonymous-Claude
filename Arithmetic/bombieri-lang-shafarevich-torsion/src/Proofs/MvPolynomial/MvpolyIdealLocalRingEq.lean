import Proofs.General.AuxDefs4
import Proofs.IntermediateField.IntermediateFieldMatrixDetIff
import Proofs.Valuation.ValuationMatrixDetEq

set_option autoImplicit false
namespace aux_sym_7646.MvpolyIdealNs6
open MvPolynomial IsLocalRing
variable {N n d a b : ℕ} {L : Type} [Field L] (O : ValuationSubring L)

theorem aux_sym_303 {J : Ideal (aux_sym_123 N O)} {e : ℕ} {γ : aux_decl_973 N n a O} (hγ : AuxNs3658 n a b e J γ) {L' : Type} [Field L'] (φ : L →+* L')
    (O' : ValuationSubring L') (x : Fin N → L') (hO : O'.comap φ = O) (hx : aux_sym_7508 J (φ.comp O.subtype) x) (aux_sym_8180 : ∀ i, x i ∈ O')
    (i : Fin N) (hi : O'.valuation (x i) = 1) : ∃ S, O'.valuation (eval₂ (φ.comp O.subtype) x (γ i S)) = 1 := by
  obtain ⟨ψ, hψ⟩ : ∃ ψ : O →+* O', O'.subtype.comp ψ = φ.comp O.subtype :=
    ⟨(φ.comp O.subtype).codRestrict O' fun y => ValuationSubring.mem_comap.1 (hO.ge y.2), rfl⟩
  obtain ⟨x', rfl⟩ : ∃ x' : Fin N → O', O'.subtype ∘ x' = x := ⟨fun i => ⟨x i, aux_sym_8180 i⟩, rfl⟩
  have e1 : ∀ f : aux_sym_123 N O, ((eval₂ ψ x' f : O') : L') = eval₂ (φ.comp O.subtype) (O'.subtype ∘ x') f := fun f => by
    rw [← hψ]
    exact eval₂_comp_left O'.subtype ψ x' f
  have e2 : ∀ f, residue O' (eval₂ ψ x' f) = eval₂ ((residue O').comp ψ) (residue O' ∘ x') f := eval₂_comp_left _ _ _
  have aux_sym_6817 : (residue O' ∘ x') i ≠ 0 := (residue_ne_zero_iff_isUnit _).2 ((O'.valuation_eq_one_iff (x' i)).2 hi)
  obtain ⟨w, c, li, -, c0, aux_sym_6589⟩ := hγ.2 _ ((residue O').comp ψ) (residue O' ∘ x') (fun z => aux_sym_6817 (congrFun z i)) fun f hf => by
    rw [← e2, show eval₂ ψ x' f = 0 from Subtype.ext ((e1 f).trans (hx.2 f hf)), map_zero]
  obtain ⟨S, hS⟩ := aux_sym_7646.aux_sym_5021.aux_sym_4720 li
  refine ⟨fun _ => S, ?_⟩
  rw [← e1]
  refine (O'.valuation_eq_one_iff _).1 ((residue_ne_zero_iff_isUnit _).1 ?_)
  rw [e2, aux_sym_6589]
  exact mul_ne_zero (mul_ne_zero c0 (pow_ne_zero _ aux_sym_6817)) (Finset.prod_ne_zero_iff.2 fun _ _ => hS)

theorem ext {L' : Type} [Field L'] (O' : ValuationSubring L') (ρ : O →+* O') (aux_sym_6612 : ∀ u, ρ u = 0 → u = 0)
    (aux_sym_5652 : ∀ u, IsUnit (ρ u) → IsUnit u) : ∃ φ : L →+* L', (∀ u : O, φ u = ρ u) ∧ O'.comap φ = O := by
  have inj : Function.Injective (O'.subtype.comp ρ) := (injective_iff_map_eq_zero _).2 fun u z => aux_sym_6612 u (Subtype.ext z)
  obtain ⟨φ, hφ⟩ : ∃ φ : L →+* L', ∀ u : O, φ u = ρ u := ⟨IsFractionRing.lift inj, fun u => IsFractionRing.lift_algebraMap inj u⟩
  refine ⟨φ, hφ, ValuationSubring.ext _ _ fun y => ?_⟩
  rw [ValuationSubring.mem_comap]
  refine ⟨fun hy => ?_, fun hy => ?_⟩
  · by_contra hn
    have hi := (O.mem_or_inv_mem y).resolve_left hn
    have aux_sym_3129 : y ≠ 0 := fun z => hn (by rw [z]; exact O.zero_mem)
    have e : (ρ ⟨y⁻¹, hi⟩ : L') * φ y = 1 := by
      rw [← hφ, ← map_mul]
      exact (congrArg φ (inv_mul_cancel₀ aux_sym_3129)).trans (map_one φ)
    obtain ⟨v, aux_sym_6589⟩ := (aux_sym_5652 ⟨y⁻¹, hi⟩ (IsUnit.of_mul_eq_one ⟨φ y, hy⟩ (Subtype.ext e))).exists_right_inv
    have e' : y⁻¹ * (v : L) = 1 := congrArg Subtype.val aux_sym_6589
    rw [inv_mul_eq_one₀ aux_sym_3129] at e'
    exact hn (by rw [e']; exact v.2)
  · rw [show φ y = _ from hφ ⟨y, hy⟩]
    exact Subtype.prop _

theorem aux_sym_90 {J : Ideal (aux_sym_123 N O)} (h : idealLocalRingSumDef J) (l : Fin N → O) (hl : ∃ i, IsUnit (l i)) : ∃ (L' : Type) (_ : Field L') (φ : L →+* L')
    (O' : ValuationSubring L') (x : Fin N → L'), O'.comap φ = O ∧ aux_sym_7508 J (φ.comp O.subtype) x ∧ (∀ i, x i ∈ O') ∧
      O'.valuation (∑ i, φ (l i) * x i) = 1 := by
  obtain ⟨Q, P, hQ, hP, h_step_42608, aux_sym_10925, aux_sym_9284, aux_sym_8069, aux_sym_8911, -⟩ := h l hl
  obtain ⟨L', _, O', π, h_step_47251, h_step_42667⟩ : ∃ (L' : Type) (_ : Field L') (O' : ValuationSubring L') (π : aux_sym_123 N O →+* O'),
      (∀ r, π r = 0 ↔ r ∈ Q) ∧ ∀ r, IsUnit (π r) ↔ r ∉ P := ⟨_, inferInstance, aux_sym_7725.aux_sym_195 aux_sym_10925⟩
  obtain ⟨φ, hφ, hO⟩ := ext O O' (π.comp C) (fun u z => aux_sym_9284 u ((h_step_47251 _).1 z)) fun u z => by
    by_contra hn
    exact (h_step_42667 _).1 z (aux_sym_8069 (Ideal.mem_map_of_mem _ ((mem_maximalIdeal _).2 hn)))
  have ev : ∀ f : aux_sym_123 N O, eval₂ (φ.comp O.subtype) (fun i => (π (X i) : L')) f = π f := by
    intro f
    induction f using MvPolynomial.induction_on with
    | C u => rw [eval₂_C]; exact hφ u
    | add p q hp hq => rw [eval₂_add, hp, hq, map_add]; rfl
    | mul_X p i hp => rw [eval₂_mul, eval₂_X, hp, map_mul]; rfl
  have aux_sym_10448 : ∑ i, φ (l i) * (π (X i) : L') = π (∑ i, C (l i) * X i) := by
    rw [← ev, eval₂_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [eval₂_mul, eval₂_C, eval₂_X]; rfl
  have u1 : O'.valuation (∑ i, φ (l i) * (π (X i) : L')) = 1 := by
    rw [aux_sym_10448]
    exact (O'.valuation_eq_one_iff _).1 ((h_step_42667 _).2 aux_sym_8911)
  refine ⟨L', inferInstance, φ, O', fun i => π (X i), hO, ⟨fun z => ?_, fun f hf => ?_⟩, fun i => (π (X i)).2, u1⟩
  · have : ∀ i, (π (X i) : L') = 0 := congrFun z
    simp only [this, mul_zero, Finset.sum_const_zero, map_zero] at u1
    exact zero_ne_one u1
  · rw [ev, (h_step_47251 f).2 (h_step_42608 hf)]
    rfl

theorem aux_sym_3679 (o : AuxStruct3) (I : Ideal (aux_sym_123 N L)) (h : AuxNs6188 n d a b (I.comap (map O.subtype))) : aux_sym_7087 n a b O 1 I := by
  have fl : Flat (I.comap (map O.subtype)) := fun u f u0 m => by
    rw [Ideal.mem_comap, map_mul, map_C] at m
    exact (Ideal.unit_mul_mem_iff_mem I ((Ne.isUnit fun z => u0 (Subtype.ext z)).map C)).1 m
  obtain ⟨J, aux_sym_5952, aux_sym_1403, rfl⟩ : ∃ J : Ideal (aux_sym_123 N O), AuxNs6188 n d a b J ∧ idealLocalRingSumDef J ∧ J.map (map O.subtype) = I :=
    ⟨_, h, o.fld_2114 N n d a b O _ h fl, (o.closure N L L O O (RingHom.id O) I fun _ => rfl).1⟩
  obtain ⟨-, on, can, -⟩ := (o.sat N O J).2.2.2.2.2.2 L O.subtype
  obtain ⟨e, γ, hγ⟩ := aux_sym_5952.canonical
  refine ⟨⟨e, _, can n a b e γ hγ, fun l S α => ?_, fun L' _ φ O' x hO hx aux_sym_8180 ⟨i, hi⟩ => ?_⟩, fun l h_step_30870 ⟨i, hi⟩ => ?_⟩
  · rw [coeff_map]
    exact Subtype.prop _
  · obtain ⟨S, hS⟩ := aux_sym_303 O hγ φ O' x hO ((on L' φ x).1.1 hx) aux_sym_8180 i hi
    refine ⟨i, S, ?_⟩
    rw [map_one, map_one, eval₂_map, hS]
  · obtain ⟨L', _, φ, O', x, h1, h2, h3, h4⟩ := aux_sym_90 O aux_sym_1403 (fun i => ⟨l i, h_step_30870 i⟩) ⟨i, (O.valuation_eq_one_iff _).2 hi⟩
    refine ⟨L', inferInstance, φ, O', x, h1, (on L' φ x).1.2 h2, h3, ?_⟩
    rw [map_one, map_one]
    exact h4.ge
end aux_sym_7646.MvpolyIdealNs6

namespace aux_sym_7646
theorem aux_lem_4085 : AuxStruct3 → auxDef_9437 := fun o _ _ _ _ _ _ _ _ O _ h => MvpolyIdealNs6.aux_sym_3679 O o _ h.2
end aux_sym_7646
