import Proofs.Matrix.MatrixSubmoduleLinearMapEqZero4
import Proofs.Matrix.MatrixSubmoduleSubgroup

namespace AuxNs4304.AuxNs98.AuxNs4974

open AuxNs2092.K aux_sym_1701 Matrix

variable {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {e : V (Fin g) →ₗ[ℝ] V (Fin g)}

theorem aux_eq_lem_1404 (he : AuxNs5517 Ω e) (a b : V (Fin g)) :
    sym (a - e a) (b - e b) + sym (e a) (e b) = sym a b := by
  have h₁ : sym (e a) (e b) = sym a (e b) := by rw [he.adjoint, he.idempotent]
  have h₂ : sym (e a) b = sym a (e b) := he.adjoint a b
  simp only [sym, Prod.fst_sub, Prod.snd_sub, sub_dotProduct, dotProduct_sub] at h₁ h₂ ⊢
  linarith

theorem aux_lem_20929 (h_step_54887 : aux_sym_4990 Ω) (he : AuxNs5517 Ω e) {L : AddSubgroup (aux_sym_9092 (Fin g))}
    {F₁ F₂ : V (Fin g) → ℂ} (c : ℕ) (h₁ : AuxNs3529 Ω (AuxStruct291 (Fin g)) (2 ^ 2) F₁)
    (h₂ : AuxNs3529 Ω (AuxStruct291 (Fin g)) (2 ^ 2) F₂)
    (int : ∀ l ∈ L, (∃ m, (c : ℝ) • (aux_sym_152 l - e (aux_sym_152 l)) = aux_sym_5846 m) ∧ ∃ m, (c : ℝ) • e (aux_sym_152 l) = aux_sym_5846 m) :
    AuxNs3529 Ω L ((2 * c) ^ 2) fun x => F₁ ((c : ℝ) • (x - e x)) * F₂ ((c : ℝ) • e x) := by
  obtain ⟨N, hN⟩ := he.linear
  obtain ⟨N', hN'⟩ := he.aux_lem_479.linear
  have scale (a b : V (Fin g)) : ((2 ^ 2 : ℕ) : ℝ) * sym ((c : ℝ) • (a - e a)) ((c : ℝ) • (b - e b)) +
      ((2 ^ 2 : ℕ) : ℝ) * sym ((c : ℝ) • e a) ((c : ℝ) • e b) = (((2 * c) ^ 2 : ℕ) : ℝ) * sym a b := by
    rw [aux_sym_6445.aux_eq_lem_6377, aux_sym_6445.aux_eq_lem_9227, aux_sym_6445.aux_eq_lem_6377, aux_sym_6445.aux_eq_lem_9227, ← aux_eq_lem_1404 he a b]
    push_cast
    ring
  refine ⟨?_, fun l hl => funext fun x => ?_⟩
  · have := aux_sym_8435.aux_decl_100 h_step_54887 (α := Fin 2) (W := fun _ => Ω) (fun _ => h_step_54887) (l := fun _ => (c : ℝ) ^ 2 * ((2 ^ 2 : ℕ) : ℝ))
      (G := ![fun y => F₁ ((c : ℝ) • y), fun y => F₂ ((c : ℝ) • y)])
      (Fin.forall_fin_two.2 ⟨aux_lem_1884 h₁.1 _, aux_lem_1884 h₂.1 _⟩) ![LinearMap.id - e, e] ![N', N]
      (Fin.forall_fin_two.2 ⟨hN', hN⟩) (k := (((2 * c) ^ 2 : ℕ) : ℝ)) (fun a b => by
        rw [Fin.sum_univ_two, ← scale]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, LinearMap.sub_apply, LinearMap.id_apply,
          aux_sym_6445.aux_eq_lem_6377, aux_sym_6445.aux_eq_lem_9227]
        ring)
    convert this using 1
    funext x
    simp [Fin.prod_univ_two]
  · obtain ⟨⟨m₁, hm₁⟩, m₂, hm₂⟩ := int l hl
    have e₁ := congrFun (h₁.2 _ (aux_mem_lem_1041 m₁)) ((c : ℝ) • (x - e x))
    have e₂ := congrFun (h₂.2 _ (aux_mem_lem_1041 m₂)) ((c : ℝ) • e x)
    simp only [aux_sym_79, aux_eq_lem_2621] at e₁ e₂ ⊢
    have s₁ : (c : ℝ) • (x + aux_sym_152 l - e (x + aux_sym_152 l)) = (c : ℝ) • (x - e x) + aux_sym_5846 m₁ := by
      rw [← hm₁, map_add, ← smul_add]
      congr 1
      abel
    have s₂ : (c : ℝ) • e (x + aux_sym_152 l) = (c : ℝ) • e x + aux_sym_5846 m₂ := by rw [← hm₂, map_add, smul_add]
    have hex : ex (((((2 * c) ^ 2 : ℕ) : ℝ) : ℂ) * (sym (aux_sym_152 l) x : ℂ)) =
        ex ((((2 ^ 2 : ℕ) : ℝ) : ℂ) * (sym (aux_sym_5846 m₁) ((c : ℝ) • (x - e x)) : ℂ)) *
          ex ((((2 ^ 2 : ℕ) : ℝ) : ℂ) * (sym (aux_sym_5846 m₂) ((c : ℝ) • e x) : ℂ)) := by
      rw [← aux_sym_6445.aux_lem_32162, ← hm₁, ← hm₂]
      congr 1
      exact_mod_cast (scale (aux_sym_152 l) x).symm
    rw [s₁, s₂, ← e₁, ← e₂, hex]
    ring

end AuxNs4304.AuxNs98.AuxNs4974
