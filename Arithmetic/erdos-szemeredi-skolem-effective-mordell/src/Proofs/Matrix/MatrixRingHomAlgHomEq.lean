module
public import Proofs.General.AuxLemmas259
public import Mathlib.FieldTheory.Fixed

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.Dual
namespace AuxNs1670
open Module

variable {g M : ℕ}

theorem aux_lem_8407 (τ : Matrix (Fin g) (Fin g) ℂ) (q q' : Fin g ⊕ Fin g → ℚ) :
    aux_sym_5201 τ (q + q') = aux_sym_5201 τ q + aux_sym_5201 τ q' := by
  simp only [aux_sym_5201, ← Matrix.mulVec_add]
  congr 1
  funext j
  simp

def aux_sym_9537 (a : AuxNs345 g M) : Fin g ⊕ Fin g → ℤ := fun j => ((a j).val : ℤ)

theorem zmod_eq_lem_258 [NeZero (M ^ 2)] (a : AuxNs345 g M) : (fun j => ((aux_sym_9537 a j : ℤ) : ZMod (M ^ 2))) = a := by
  funext j
  simp [aux_sym_9537]

section Group
variable {E H : Type} [Field E] [Algebra aux_sym_7787 E] [AddCommGroup H] (Θ : AuxNs3784 E H)

theorem aux_eq_lem_10778 (y : E) : Θ.t 0 y = y := by
  have h := Θ.aux_sym_5575 0 0 y
  rw [add_zero] at h
  exact ((Θ.t 0).injective h).symm

theorem aux_lem_693 {a b : H} (h : ∀ y, Θ.t a y = Θ.t b y) : a = b := by
  have h0 : ∀ y, Θ.t (a - b) y = y := fun y => by
    have h1 := Θ.aux_sym_5575 b (a - b) y
    rw [add_sub_cancel, h] at h1
    exact ((Θ.t b).injective h1).symm
  exact sub_eq_zero.1 (Θ.faithful _ h0)

end Group

public theorem aux_lem_21271 : auxDef_11697 := by
  classical
  intro aux_sym_2575 _ h_step_22745 _ g M hM τ hEven hτ E _ _ x hx Θ Λ G z ev σ w hT hR hz h_step_13865
  haveI : NeZero (M ^ 2) := ⟨pow_ne_zero _ hM.ne'⟩
  have aux_sym_7333 : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  have hM2 : ((M : ZMod (M ^ 2))) ^ 2 = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  obtain ⟨-, h_step_8686, -, -⟩ := h_step_22745 g M hM τ hEven hτ E x hx z ev hz
  have hw : AuxNs1041 τ x w ((σ : ℂ →ₐ[aux_sym_7787] ℂ).comp ev) := (h_step_8686 σ w).1 h_step_13865
  obtain ⟨h_step_95, -, h_step_12871, -⟩ := h_step_22745 g M hM τ hEven hτ E x hx w _ hw
  constructor
  · intro hfix
    obtain ⟨a, haG, ha⟩ : ∃ a ∈ G, (σ : ℂ →ₐ[aux_sym_7787] ℂ).comp ev = ev.comp (Θ.t a : E →ₐ[aux_sym_7787] E) := by
      obtain ⟨h_step_43080, h_step_5677⟩ := aux_sym_2575 E (AuxNs345 g M) Θ
      obtain ⟨Fg, hFg⟩ := h_step_43080 G
      have aux_sym_8526 : Θ.algHomDef_87 ⊥ (AlgHom.id aux_sym_7787 E) := fun y => by simp [aux_eq_lem_10778]
      obtain ⟨_, hrank, -⟩ := h_step_5677 Fg E ⊥ G (AlgHom.id aux_sym_7787 E) Fg.val bot_le aux_sym_8526 hFg (fun _ => rfl)
      rw [AddSubgroup.relIndex_bot_left] at hrank
      letI : Algebra Fg ℂ := ((ev : E →+* ℂ).comp (algebraMap Fg E)).toAlgebra
      let ι : E →ₐ[Fg] ℂ := { (ev : E →+* ℂ) with commutes' := fun _ => rfl }
      let ρ : E →ₐ[Fg] ℂ := { ((σ : ℂ →ₐ[aux_sym_7787] ℂ).comp ev : E →+* ℂ) with
        commutes' := fun c => hfix _ ((hFg _).1 ⟨c, rfl⟩) }
      let aux_sym_987 : G → (E →ₐ[Fg] E) := fun a => { (Θ.t a : E →+* E) with
        commutes' := fun c => (hFg _).1 ⟨c, rfl⟩ a a.2 }
      by_contra aux_sym_8036
      push_neg at aux_sym_8036
      let f : Option G → (E →ₐ[Fg] ℂ) := fun o => o.elim ρ fun a => ι.comp (aux_sym_987 a)
      have key : ∀ a : G, ρ ≠ ι.comp (aux_sym_987 a) := fun a h => aux_sym_8036 a a.2 (AlgHom.ext fun y => DFunLike.congr_fun h y)
      have hf : Function.Injective f := by
        rintro (_ | a) (_ | b) h
        · rfl
        · exact absurd h (key b)
        · exact absurd h.symm (key a)
        · congr 1
          exact Subtype.ext (aux_lem_693 Θ fun y => (ev : E →+* ℂ).injective (DFunLike.congr_fun h y))
      have hcard := ((linearIndependent_toLinearMap Fg E ℂ).comp f hf).fintype_card_le_finrank
      rw [Module.finrank_linearMap_self, hrank, Fintype.card_option, Nat.card_eq_fintype_card] at hcard
      omega
    have aux_sym_6589 := hT.value (aux_sym_9537 a) z ev hz
    rw [zmod_eq_lem_258, ← ha] at aux_sym_6589
    obtain ⟨m, hm⟩ := (h_step_12871 _).1 aux_sym_6589
    refine (hR (w - z)).2 ⟨fun j => aux_sym_9537 a j + (M : ℤ) ^ 2 * m j, ?_, ?_⟩
    · have e : w - z = aux_sym_5201 τ (fun j => (aux_sym_9537 a j : ℚ) / M) + aux_sym_5201 τ (fun j => (M : ℚ) * m j) := by
        rw [← hm]; abel
      rw [e, ← aux_lem_8407]
      congr 1
      funext j
      simp only [Pi.add_apply]
      push_cast
      field_simp
    · convert haG using 1
      funext j
      simp [aux_sym_9537, hM2]
  · intro hΛ y hy
    obtain ⟨n, hn, h_step_22317⟩ := (hR (w - z)).1 hΛ
    have aux_sym_6589 := hT.value n z ev hz
    have hzw : z + aux_sym_5201 τ (fun j => (n j : ℚ) / M) = w := by rw [← hn]; abel
    rw [hzw] at aux_sym_6589
    have h := DFunLike.congr_fun (h_step_95 _ aux_sym_6589) y
    simp only [AlgHom.comp_apply, AlgHom.coe_coe] at h
    rw [AlgEquiv.coe_algHom, hy _ h_step_22317] at h
    exact h.symm

end AuxNs1670
end aux_sym_5167.aux_sym_6953.Dual
