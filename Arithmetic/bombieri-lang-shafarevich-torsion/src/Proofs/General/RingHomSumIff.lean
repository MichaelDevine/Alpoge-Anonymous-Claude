import Proofs.MvPolynomial.MvpolyComplex2
import Proofs.General.RingHomOptionSumEq
set_option autoImplicit false

namespace aux_sym_7646.C
open aux_sym_4033 aux_sym_4033.aux_sym_7037 aux_sym_4033.aux_sym_7037.aux_sym_6164 aux_sym_7646.E aux_sym_7646.E.AuxNs452
namespace AuxNs452
variable {K L ι : Type} [Field K] [Field L] [Fintype ι] (φ : K →+* L) {p q m c k : ℕ}

theorem aux_sym_10061 (y : ι → K) (τ : Fin p → K) (π : (Fin m → Fin p) → K) (z : Fin q → K) (Ξ : Fin c → Fin p × Fin q → K) (t : Fin c → Fin p → Fin p → K) :
    AuxNs295 k (φ ∘ y) (φ ∘ τ) (fun I => φ (π I)) (fun l => φ (z l)) (fun h u => φ (Ξ h u)) (fun h a b => φ (t h a b)) ↔ AuxNs295 k y τ π z Ξ t := by
  have a : ∀ h u, aux_decl_164 (φ ∘ τ) (fun I => φ (π I)) (fun u => φ (Ξ h u)) (fun a b => φ (t h a b)) u = φ (aux_decl_164 τ π (Ξ h) (t h) u) := fun h =>
    Sum.forall.2 ⟨aux_decl_150 φ τ π (t h), fun u => aux_sym_1850 φ (Ξ h u)⟩
  have b : ∀ s x : K, auxDef_6053 ![φ s] (φ x) = φ (auxDef_6053 ![s] x) := fun s x => (congrArg (auxDef_6053 · (φ x)) (show ![φ s] = fun a => φ (![s] a) from _root_.funext (Fin.forall_fin_one.2 rfl))).trans (aux_sym_9003 φ ![s] x)
  exact and_congr (aux_sym_5928 φ (fun _ => (map_zero φ).symm) a fun _ _ => (map_zero φ).symm) (aux_sym_5928 φ (fun _ => rfl)
    (fun h => Sum.forall.2 ⟨a h, Sum.forall.2 ⟨fun u => b _ _, fun u => (congrArg (auxDef_6053 ![φ (Ξ h u)]) (map_inv₀ φ (z u.2)).symm).trans (b _ _)⟩⟩)
    fun h => Sum.forall.2 ⟨fun _ => (map_zero φ).symm, fun u => (map_inv₀ φ _).symm⟩)
theorem aux_decl_124 (t : Fin p → K) (Ξ : Fin p × Fin q → K) (v z : Fin q → K) (c : Prop) [Decidable c] :
    (∑ j, φ (t j) * ∑ l, φ (Ξ (j, l)) * (φ (v l) / φ (z l)) = if c then 1 else 0) ↔ ∑ j, t j * ∑ l, Ξ (j, l) * (v l / z l) = if c then 1 else 0 := by
  rw [← φ.injective.eq_iff, apply_ite φ, map_one, map_zero]
  simp only [map_sum, map_mul, map_div₀]

end AuxNs452
open AuxNs452

theorem aux_lem_3526 : AuxStruct259 → ringHomDef_42 := by
  intro _ ι K L _ _ _ φ E b p y τ'
  have n0 : ∀ {s : K}, φ s ≠ 0 ↔ s ≠ 0 := map_ne_zero φ
  refine ⟨fun ⟨q, lq, c, lc, m, lm, z', v', h_step_14826, t', π', h1, h4, h5, aux_sym_10106, h7, h_step_21241, h_step_256⟩ => ?_, ?_⟩
  · choose τ hτ using fun i => aux_lem_15407 φ (aux_sym_10106 i).2
    obtain rfl : φ ∘ τ = τ' := _root_.funext hτ
    choose π hπ using fun I => aux_lem_15407 φ (h5 I)
    obtain rfl : (fun I => φ (π I)) = π' := _root_.funext hπ
    choose z hz using fun l => aux_lem_15407 φ (h7 l).2.1
    obtain rfl : (fun l => φ (z l)) = z' := _root_.funext hz
    choose t ht using fun h a i => aux_lem_15407 φ ((h_step_21241 h).2 a i).1
    obtain rfl : (fun h a i => φ (t h a i)) = t' := _root_.funext fun h => _root_.funext fun a => _root_.funext (ht h a)
    choose Ξ h_step_53136 using fun h u => aux_lem_15407 φ ((h_step_21241 h).1 u)
    obtain rfl : (fun h u => φ (Ξ h u)) = h_step_14826 := _root_.funext fun h => _root_.funext (h_step_53136 h)
    choose v aux_sym_6589 using fun l i => aux_sym_7262 φ (u := z l) (h7 l).2.2 i
    obtain rfl : (fun l i => φ (v l i)) = v' := _root_.funext fun l => _root_.funext (aux_sym_6589 l)
    exact ⟨τ, rfl, q, lq, c, lc, m, lm, z, v, Ξ, t, π, (aux_sym_2410 φ).1 h1, fun u => h4 ((nz φ π).2 u), fun I => (aux_sym_10745 φ).1 (h5 I), fun i => ⟨n0.1 (aux_sym_10106 i).1, (aux_sym_10745 φ).1 (aux_sym_10106 i).2⟩,
      fun l => ⟨n0.1 (h7 l).1, (aux_sym_10745 φ).1 (h7 l).2.1, (aux_sym_196 φ).1 (h7 l).2.2⟩, fun h => ⟨fun u => (aux_sym_10745 φ).1 ((h_step_21241 h).1 u), fun a i => ⟨(aux_sym_10745 φ).1 ((h_step_21241 h).2 a i).1,
        (aux_decl_124 φ (fun j => t h j a) (Ξ h) (fun l => v l i) z _).1 ((h_step_21241 h).2 a i).2⟩⟩, (aux_sym_10061 φ y τ π z Ξ t).1 h_step_256⟩
  · rintro ⟨τ, rfl, q, lq, c, lc, m, lm, z, v, Ξ, t, π, h1, h4, h5, aux_sym_10106, h7, h_step_21241, h_step_256⟩
    exact ⟨q, lq, c, lc, m, lm, fun l => φ (z l), fun l i => φ (v l i), fun h u => φ (Ξ h u), fun h a i => φ (t h a i), fun I => φ (π I), (aux_sym_2410 φ).2 h1,
      fun u => h4 ((nz φ π).1 u), fun I => (aux_sym_10745 φ).2 (h5 I), fun i => ⟨n0.2 (aux_sym_10106 i).1, (aux_sym_10745 φ).2 (aux_sym_10106 i).2⟩,
      fun l => ⟨n0.2 (h7 l).1, (aux_sym_10745 φ).2 (h7 l).2.1, (aux_sym_196 φ).2 (h7 l).2.2⟩, fun h => ⟨fun u => (aux_sym_10745 φ).2 ((h_step_21241 h).1 u), fun a i => ⟨(aux_sym_10745 φ).2 ((h_step_21241 h).2 a i).1,
        (aux_decl_124 φ (fun j => t h j a) (Ξ h) (fun l => v l i) z _).2 ((h_step_21241 h).2 a i).2⟩⟩, (aux_sym_10061 φ y τ π z Ξ t).2 h_step_256⟩

end aux_sym_7646.C
