import Proofs.MvPolynomial.MvpolyMatrixDet56
import Proofs.MvPolynomial.MvpolyRingHomOptionEq
set_option autoImplicit false

namespace aux_sym_7646.E
open aux_sym_4033 aux_sym_4033.aux_sym_7037 aux_sym_4033.aux_sym_7037.aux_sym_6164
namespace AuxNs452
variable {K L : Type} [Field K] [Field L] (φ : K →+* L) {p q m : ℕ}

theorem nz {α : Type} (t : α → K) : (fun a => φ (t a)) = 0 ↔ t = 0 :=
  ⟨fun h => _root_.funext fun a => (map_eq_zero φ).1 (congrFun h a),
    fun h => _root_.funext fun a => (congrArg φ (congrFun h a)).trans (map_zero φ)⟩

theorem aux_sym_1850 (x : K) : aux_decl_695 (φ x) = φ (aux_decl_695 x) := by
  unfold aux_decl_695
  by_cases h : x = 0
  · rw [if_pos h, if_pos ((map_eq_zero φ).2 h), map_one]
  · rw [if_neg h, if_neg ((map_ne_zero φ).2 h), map_inv₀]

theorem aux_sym_9003 (t : Fin p → K) (x : K) : auxDef_6053 (fun a => φ (t a)) (φ x) = φ (auxDef_6053 t x) := by
  unfold auxDef_6053
  by_cases h : t = 0
  · rw [if_pos h, if_pos ((nz φ t).2 h), map_one]
  · rw [if_neg h, if_neg fun u => h ((nz φ t).1 u)]

theorem aux_decl_150 (τ : Fin p → K) (π : (Fin m → Fin p) → K) (t : Fin q → Fin p → K) (u : Option (Fin p) × (Fin m → Fin q)) :
    aux_decl_695 (u.1.elim 1 (φ ∘ τ) * aux_decl_828 (fun I => φ (π I)) ((fun l a => φ (t l a)) ∘ u.2)) =
      φ (aux_decl_695 (u.1.elim 1 τ * aux_decl_828 π (t ∘ u.2))) := by
  have a : u.1.elim 1 (φ ∘ τ) = φ (u.1.elim 1 τ) := by
    cases u.1 with
    | none => exact (map_one φ).symm
    | some i => rfl
  have b : aux_decl_828 (fun I => φ (π I)) ((fun l a => φ (t l a)) ∘ u.2) = φ (aux_decl_828 π (t ∘ u.2)) := by
    simp only [aux_decl_828, map_sum, map_mul, map_prod, Function.comp_apply]
  rw [a, b, ← map_mul, aux_sym_1850]

theorem e2 (τ : Fin p → K) (π : (Fin m → Fin p) → K) (t : Fin q → Fin p → K) (z : Fin q → K)
    (k : Option (Fin p) × (Fin m → Fin q) ⊕ Fin q ⊕ Fin q) :
    Sum.elim (fun u : Option (Fin p) × (Fin m → Fin q) =>
        aux_decl_695 (u.1.elim 1 (φ ∘ τ) * aux_decl_828 (fun I => φ (π I)) ((fun l a => φ (t l a)) ∘ u.2)))
      (fun l : Fin q ⊕ Fin q => auxDef_6053 (fun a => φ (t (l.elim id id) a)) (l.elim (fun l => φ (z l)) fun l => (φ (z l))⁻¹)) k =
    φ (Sum.elim (fun u : Option (Fin p) × (Fin m → Fin q) => aux_decl_695 (u.1.elim 1 τ * aux_decl_828 π (t ∘ u.2)))
      (fun l : Fin q ⊕ Fin q => auxDef_6053 (t (l.elim id id)) (l.elim z fun l => (z l)⁻¹)) k) := by
  rcases k with u | l | l
  · exact aux_decl_150 φ τ π t u
  · exact aux_sym_9003 φ (t l) (z l)
  · exact (congrArg (auxDef_6053 fun a => φ (t l a)) (map_inv₀ φ (z l)).symm).trans (aux_sym_9003 φ (t l) (z l)⁻¹)

theorem aux_sym_7858 (t v z : Fin q → K) (c : Prop) [Decidable c] :
    (∑ l, φ (t l) * (φ (v l) / φ (z l)) = if c then 1 else 0) ↔ ∑ l, t l * (v l / z l) = if c then 1 else 0 := by
  rw [← φ.injective.eq_iff, map_sum, apply_ite φ, map_one, map_zero]
  simp only [map_mul, map_div₀]

end AuxNs452
open AuxNs452

theorem aux_lem_29768 : AuxStruct3 → AuxStruct338 → ringHomDef_22 := by
  intro _ _ ι K L _ _ _ φ E b p y τ'
  have n0 : ∀ {s : K}, φ s ≠ 0 ↔ s ≠ 0 := map_ne_zero φ
  refine ⟨fun ⟨k, aux_sym_3262, q, lq, c, lc, m, lm, f, aux_sym_444, z', v', t', π', h1, h2, h3, h4, h5, aux_sym_10106, h7, h_step_21241, h_step_256, h_step_42554⟩ => ?_, ?_⟩
  · choose ξ hξ using fun i => aux_lem_15407 φ (aux_sym_10106 i).2
    obtain rfl : φ ∘ ξ = aux_sym_444 := _root_.funext hξ
    choose π hπ using fun I => aux_lem_15407 φ (h5 I)
    obtain rfl : (fun I => φ (π I)) = π' := _root_.funext hπ
    choose z hz using fun l => aux_lem_15407 φ (h7 l).2.1
    obtain rfl : (fun l => φ (z l)) = z' := _root_.funext hz
    choose t ht using fun h l a => aux_lem_15407 φ ((h7 l).2.2.2 h a)
    obtain rfl : (fun h l a => φ (t h l a)) = t' := _root_.funext fun h => _root_.funext fun l => _root_.funext (ht h l)
    choose v aux_sym_6589 using fun l i => aux_sym_7262 φ (u := z l) (h7 l).2.2.1 i
    obtain rfl : (fun l i => φ (v l i)) = v' := _root_.funext fun l => _root_.funext (aux_sym_6589 l)
    obtain rfl : φ ∘ ξ ∘ f = τ' := h3.symm
    exact ⟨ξ ∘ f, rfl, k, aux_sym_3262, q, lq, c, lc, m, lm, f, ξ, z, v, t, π, (aux_sym_2410 φ).1 h1, h2, rfl, fun u => h4 ((nz φ π).2 u),
      fun I => (aux_sym_10745 φ).1 (h5 I), fun i => ⟨n0.1 (aux_sym_10106 i).1, (aux_sym_10745 φ).1 (aux_sym_10106 i).2⟩,
      fun l => ⟨n0.1 (h7 l).1, (aux_sym_10745 φ).1 (h7 l).2.1, (aux_sym_196 φ).1 (h7 l).2.2.1, fun h a => (aux_sym_10745 φ).1 ((h7 l).2.2.2 h a)⟩,
      fun h a i => (aux_sym_7858 φ (fun l => t h l a) (fun l => v l i) z _).1 (h_step_21241 h a i),
      (aux_sym_5928 φ (fun _ => (map_zero φ).symm) (fun j => aux_decl_150 φ (ξ ∘ f) π (t j)) fun _ _ => (map_zero φ).symm).1 h_step_256,
      (aux_sym_5928 φ (fun _ => rfl) (fun j => e2 φ (ξ ∘ f) π (t j) z) fun _ _ => (map_zero φ).symm).1 h_step_42554⟩
  · rintro ⟨τ, rfl, k, aux_sym_3262, q, lq, c, lc, m, lm, f, ξ, z, v, t, π, h1, h2, h3, h4, h5, aux_sym_10106, h7, h_step_21241, h_step_256, h_step_42554⟩
    exact ⟨k, aux_sym_3262, q, lq, c, lc, m, lm, f, φ ∘ ξ, fun l => φ (z l), fun l i => φ (v l i), fun h l a => φ (t h l a),
      fun I => φ (π I), (aux_sym_2410 φ).2 h1, h2, congrArg (φ ∘ ·) h3, fun u => h4 ((nz φ π).1 u), fun I => (aux_sym_10745 φ).2 (h5 I),
      fun i => ⟨n0.2 (aux_sym_10106 i).1, (aux_sym_10745 φ).2 (aux_sym_10106 i).2⟩,
      fun l => ⟨n0.2 (h7 l).1, (aux_sym_10745 φ).2 (h7 l).2.1, (aux_sym_196 φ).2 (h7 l).2.2.1, fun h a => (aux_sym_10745 φ).2 ((h7 l).2.2.2 h a)⟩,
      fun h a i => (aux_sym_7858 φ (fun l => t h l a) (fun l => v l i) z _).2 (h_step_21241 h a i),
      (aux_sym_5928 φ (fun _ => (map_zero φ).symm) (fun j => aux_decl_150 φ τ π (t j)) fun _ _ => (map_zero φ).symm).2 h_step_256,
      (aux_sym_5928 φ (fun _ => rfl) (fun j => e2 φ τ π (t j) z) fun _ _ => (map_zero φ).symm).2 h_step_42554⟩

end aux_sym_7646.E
