import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly59
import Proofs.NumberField.NumberFieldMvpolyFinrank16

set_option autoImplicit false
namespace AuxNs2186.AuxNs4716
open MvPolynomial aux_sym_4033.aux_sym_7037

theorem aux_lem_127 (aux_sym_3549 : aux_sym_4033.aux_sym_7037.computableDef_20) (wd : aux_sym_4033.aux_sym_7037.mvpolyEventuallyFilterDef_2) (ch : aux_sym_4033.aux_sym_7037.numberFieldFinrankLogDef_19) (grw : AuxNs2186.auxDef_9543) : AuxNs2186.aux_sym_9037 := by
  obtain ⟨E₀, p0, k, aux_sym_8905, H⟩ := ch
  refine ⟨fun b => E₀ b + 3 ^ 2 ^ k b, ((aux_sym_3549 _ _).2 p0.to_comp ((aux_sym_3549 _ _).2 (Computable.const 3) ((aux_sym_3549 _ _).2 (Computable.const 2) aux_sym_8905).2.2.1).2.2.1).1, ?_⟩
  rintro b m p c τ u f ⟨p1, pb, aux_sym_3044, aux_sym_9404, fr, aux_sym_1305, t0, v, aux_sym_6589, aux_sym_3836⟩
  have aux_sym_8407 : 1 ≤ b := le_trans p1 pb
  obtain ⟨q, aux_sym_1323, aux_sym_1492, aux_sym_4257, aux_sym_9620⟩ : ∃ q : Bool ⊕ Fin p ⊕ Fin c × Fin p → ℚ, q (.inl true) = f ∧ q (.inl false) = 1 ∧ (∀ a, q (.inr (.inl a)) = τ a) ∧
      ∀ j i, q (.inr (.inr (j, i))) = u j i := ⟨Sum.elim (cond · f 1) (Sum.elim τ fun x => u x.1 x.2), rfl, rfl, fun _ => rfl, fun _ _ => rfl⟩
  obtain ⟨y, aux_sym_2778, y2⟩ : ∃ y : (Bool ⊕ Fin p ⊕ Fin c × Fin p) × Bool → ℤ, (∀ t, y (t, true) = (q t).num) ∧ ∀ t, y (t, false) = (q t).den :=
    ⟨fun x => cond x.2 (q x.1).num (q x.1).den, fun _ => rfl, fun _ => rfl⟩
  have aux_sym_10462 : ∀ x, Val b (fun x => (y x : ℚ)) (y x) := fun x => ⟨X x, (wd _ _ b).1 (aux_sym_10903 x aux_sym_8407).1 (aux_sym_10903 x aux_sym_8407).2, aeval_X _ x⟩
  have aux_sym_7971 : ∀ t, auxDef_11332 b (fun x => (y x : ℚ)) (q t) := fun t => by
    refine ⟨_, ?_, aux_sym_10462 (t, false), ?_⟩
    · rw [y2]
      exact Int.cast_ne_zero.2 (Int.natCast_ne_zero.2 (q t).den_nz)
    · rw [y2, Int.cast_natCast, Rat.den_mul_eq_num, ← aux_sym_2778]
      exact aux_sym_10462 _
  have aux_sym_3081 : optionDef_24 (E₀ b) b (fun x => (y x : ℚ)) τ := by
    refine ⟨c, aux_sym_3044, m, aux_sym_9404, u, v, fun _ => 1, f, fun P w => fr P (((wd _ P _).2.2 w).1 _ (Nat.le_add_right _ _)), aux_sym_1305, aux_sym_1323 ▸ aux_sym_7971 _,
      fun a => ⟨t0 a, aux_sym_4257 a ▸ aux_sym_7971 _⟩, fun j => ⟨one_ne_zero, (aux_sym_6589 j).1, aux_sym_1492 ▸ aux_sym_7971 _, fun i => ⟨aux_sym_9620 j i ▸ aux_sym_7971 _, (aux_sym_6589 j).2 i⟩⟩,
      fun k => aux_sym_3836 fun j => .inl (k j), fun k => ?_⟩
    obtain ⟨N, n1, aux_sym_6544, Q, h1, h2⟩ := aux_sym_3836 k
    simp only [mul_one]
    refine ⟨N, n1, aux_sym_6544, Q, fun j => ?_, h2⟩
    obtain ⟨_, ⟨a, a1, rfl⟩, e⟩ := h1 j
    refine ((grw ℚ (Fin c) (fun j => aux_sym_7269 (aux_sym_211 (u j) (v j) ^ m / f) τ (u j) 1 (k j)) (Q j)).1 _ _
      (Function.Embedding.inl.trans Function.Embedding.inr) b b le_rfl rfl).1 ⟨_, ⟨fun w => a (Option.map
        (Function.Embedding.inl.trans Function.Embedding.inr : Fin c ↪ Unit ⊕ Fin c ⊕ Fin c) ∘ w), fun _ => a1 _, rfl⟩, Eq.trans ?_ e⟩
    refine aux_decl_178 (Function.Embedding.inl.trans Function.Embedding.inr : Fin c ↪ Unit ⊕ Fin c ⊕ Fin c)
      (Sum.elim (fun _ => 0) (Sum.elim (fun j => aux_sym_7269 (aux_sym_211 (u j) (v j) ^ m / f) τ (u j) 1 (k j)) fun _ => 0)) ?_ a
    rintro (_ | i | _) n
    exacts [rfl, absurd ⟨i, rfl⟩ n, rfl]
  obtain ⟨P, d1, d2, z, n⟩ := rel τ ⟨0, p1⟩ (H b b p 1 _ ℚ _ τ le_rfl pb one_pos aux_sym_3081 (fun O _ i => intCast_mem O _) ⟨0, p1⟩)
    (Nat.le_add_left _ (E₀ b))
  exact n (fr P ((wd _ P _).1 d1 d2) z)

end AuxNs2186.AuxNs4716
