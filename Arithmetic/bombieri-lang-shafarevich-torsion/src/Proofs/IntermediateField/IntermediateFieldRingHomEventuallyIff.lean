import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly59
import Proofs.MvPolynomial.MvpolyRingHomOptionEq

set_option autoImplicit false
namespace AuxNs2186.AuxNs4716
open Filter aux_sym_4033.aux_sym_7037 aux_sym_4033.aux_sym_7037.aux_sym_6164

theorem aux_decl_322 {K L : Type} [Field K] [Field L] (φ : K →+* L) {E b m p c : ℕ} (τ : Fin p → K) (u : Fin c → Fin p → K) (f : K) :
    aux_sym_9593 E b m (φ ∘ τ) (fun j => φ ∘ u j) (φ f) ↔ aux_sym_9593 E b m τ u f := by
  have z : ∀ {s : K}, φ s ≠ 0 ↔ s ≠ 0 := map_ne_zero φ
  have aux_sym_3336 : ∀ (u : Fin p → K) (v : Fin p → Fin p → K), aux_sym_211 (φ ∘ u) (fun a i => φ (v a i)) ≠ 0 ↔ aux_sym_211 u v ≠ 0 := fun u v => by rw [aux_sym_7980, z]
  have e : ∀ (u : Fin p → K) (v : Fin p → Fin p → K) k,
      aux_sym_7269 (aux_sym_211 (φ ∘ u) (fun a i => φ (v a i)) ^ m / φ f) (φ ∘ τ) (φ ∘ u) 1 k = φ (aux_sym_7269 (aux_sym_211 u v ^ m / f) τ u 1 k) := fun u v k => by
    rw [aux_sym_7980, ← map_pow, ← map_div₀, ← aux_sym_8675, map_one]
  constructor
  · rintro ⟨a1, a2, a3, aux_sym_6438, h1, h2, h3, v', h4, h5⟩
    choose v aux_sym_6589 using fun j a i => aux_sym_7262 φ (u := u j i) ((h4 j).2 i) a
    obtain rfl : (fun j a i => φ (v j a i)) = v' := funext fun j => funext fun a => funext (aux_sym_6589 j a)
    exact ⟨a1, a2, a3, aux_sym_6438, (aux_sym_2410 φ).1 h1, z.1 h2, fun a => z.1 (h3 a), v, fun j => ⟨(aux_sym_3336 _ _).1 (h4 j).1, fun i => (aux_sym_196 φ).1 ((h4 j).2 i)⟩,
      (aux_sym_5928 φ (fun _ => (map_zero φ).symm) (fun j => e (u j) (v j)) fun _ _ => (map_zero φ).symm).1 h5⟩
  · rintro ⟨a1, a2, a3, aux_sym_6438, h1, h2, h3, v, h4, h5⟩
    exact ⟨a1, a2, a3, aux_sym_6438, (aux_sym_2410 φ).2 h1, z.2 h2, fun a => z.2 (h3 a), fun j a i => φ (v j a i),
      fun j => ⟨(aux_sym_3336 _ _).2 (h4 j).1, fun i => (aux_sym_196 φ).2 ((h4 j).2 i)⟩,
      (aux_sym_5928 φ (fun _ => (map_zero φ).symm) (fun j => e (u j) (v j)) fun _ _ => (map_zero φ).symm).2 h5⟩

theorem aux_sym_1776 (grw : AuxNs2186.auxDef_9543) : AuxNs2186.auxDef_13312 := by
  intro E Ω _ _ L _ _ φ e
  refine ⟨?_, fun top n => ?_⟩
  · rintro b n ⟨m, p, c, τ', u', f', l, q, h⟩ g
    obtain ⟨f, rfl⟩ := aux_lem_15407 φ (y := pre e n) q
    choose τ hτ using fun i => aux_lem_15407 φ (y := pre e n) (h i).1
    choose u hu using fun j i => aux_lem_15407 φ (y := pre e n) ((h i).2 j)
    obtain rfl : φ ∘ τ = τ' := funext hτ
    obtain rfl : (fun j => φ ∘ u j) = u' := funext fun j => funext (hu j)
    exact g b m p c τ u f ((aux_decl_322 φ τ u f).1 l)
  · have ex : ∃ b m p c, ∃ (τ : Fin p → Ω) (u : Fin c → Fin p → Ω) (f : Ω), aux_sym_9593 (E b) b m τ u f :=
      by_contra fun x => n fun b m p c τ u f l => x ⟨b, m, p, c, τ, u, f, l⟩
    obtain ⟨b, m, p, c, τ, u, f, l⟩ := ex
    have q : ∀ t : Ω, ∀ᶠ n in atTop, auxDef_11332 n (pre (φ ∘ e) n) (φ t) := fun t =>
      (((grw Ω Unit (fun _ => 0) t).2 e).1 (top.ge IntermediateField.mem_top)).mono fun n h => (aux_sym_10745 φ (y := pre e n)).2 h
    refine ⟨b, ?_⟩
    filter_upwards [q f, eventually_all.2 fun i => q (τ i), eventually_all.2 fun i => eventually_all.2 fun j => q (u j i)] with n aux_sym_1323 aux_sym_1492 aux_sym_4257
    exact ⟨m, p, c, φ ∘ τ, fun j => φ ∘ u j, φ f, (aux_decl_322 φ τ u f).2 l, aux_sym_1323, fun i => ⟨aux_sym_1492 i, aux_sym_4257 i⟩⟩

end AuxNs2186.AuxNs4716
