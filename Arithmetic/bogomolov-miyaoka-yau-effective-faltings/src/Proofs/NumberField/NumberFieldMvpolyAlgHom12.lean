module
public import Proofs.NumberField.NumberFieldMvpolyFinset9
import Proofs.MvPolynomial.MvpolyMatrixDet143
import Proofs.MvPolynomial.MvpolyFinsetCoeffNeZero

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs4389
open NumberField Height Module MvPolynomial

namespace aux_sym_7037
open aux_sym_5167.V.aux_sym_7037 MvpolyFinsetNs5

variable {r : ℕ} {B : Finset (Fin (r + 1))}

section AuxStruct121

private lemma aux_lem_2536 (o : Fin (r + 1)) :
    (aux_sym_4987.aux_sym_153 : aux_sym_4987 r B) ∉ aux_sym_452 o := by
  simp [aux_sym_452, aux_sym_4987.aux_sym_153, aux_sym_4987.aux_sym_271]

private lemma aux_iff_lem_580 (o l : Fin (r + 1)) :
    (aux_sym_4987.aux_sym_271 l : aux_sym_4987 r B) ∈ aux_sym_452 o ↔ l ≠ o := by
  simp [aux_sym_452, aux_sym_4987.aux_sym_271]

private lemma aux_lem_20541 (o l : Fin (r + 1)) (b : B) :
    aux_sym_4987.aux_decl_310 l b ∉ aux_sym_452 o := by
  simp [aux_sym_452, aux_sym_4987.aux_decl_310, aux_sym_4987.aux_sym_271]

private lemma aux_lem_16799 (o l : Fin (r + 1)) (b : B) :
    aux_sym_4987.shift l b ∉ aux_sym_452 o := by
  simp [aux_sym_452, aux_sym_4987.shift, aux_sym_4987.aux_sym_271]

private lemma aux_lem_20057 (o : Fin (r + 1)) (b : B) :
    aux_sym_4987.aux_decl_265 b ∉ aux_sym_452 o := by
  simp [aux_sym_452, aux_sym_4987.aux_decl_265, aux_sym_4987.aux_sym_271]

end AuxStruct121

theorem mvpoly_alg_hom_eq_zero_of_number_field_lem {G : ℕ → ℕ} (hG : aux_sym_8606 G) {k : Type} [Field k] [NumberField k]
    {θ : k} {g : ℕ} (hμ : ∃ μ : MvPolynomial Unit ℤ, μ ≠ 0 ∧ aux_sym_388 g μ ∧ aeval (fun _ => θ) μ = 0)
    (qs : MvPolynomial (Option (Fin (r + 1))) ℤ) (hq : aux_sym_388 g qs) {e : ℕ} (he : e ≤ g)
    (hr : r + 1 ≤ g) {F : Type} [Field F] [NumberField F] [Algebra k F] (ζ : Fin (r + 1) → F)
    (o : Fin (r + 1)) (ho : ζ o = 1) (hB : ∀ b ∈ B, ζ b ≠ 0) :
    ∃ μ' : MvPolynomial Unit ℤ, aux_sym_388 (G g) μ' ∧ aeval (fun _ => θ) μ' = 0 ∧
      mvpolyFinsetAevalDef_14 (aux_sym_452 o) (mvpolyOptionDef_12 (B := B) μ' qs e o)
        (aux_sym_6358 (algebraMap k F θ) ζ e (aeval ζ (aux_sym_9076 θ qs))) ∧
      (∀ i ∉ aux_sym_452 o, aux_sym_388 (G g) (mvpolyOptionDef_12 (B := B) μ' qs e o i)) ∧
      Fintype.card (aux_sym_4987 r B) ≤ G g := by
  obtain ⟨μ, hμ0, h_step_34433, h_step_41775⟩ := hμ
  obtain ⟨μ', ⟨⟩, h_step_15455, h0, h1⟩ := h_step_34433.mvpoly_aeval_ne_zero_lem_9 hμ0 h_step_41775 (g' := G g)
    ((by nlinarith : g * (g + 1) ≤ (g + 2) ^ 2).trans
      ((Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 g)))
  have hg : 1 ≤ g := by omega
  have h_step_2695 : g + 2 ≤ G g := (Nat.le_self_pow (by omega) (g + 2)).trans (hG.2 g)
  set x : aux_sym_4987 r B → F := aux_sym_6358 (algebraMap k F θ) ζ e (aeval ζ (aux_sym_9076 θ qs))
    with hx
  have h_step_31109 : aeval x (rename (fun _ : Unit => (aux_sym_4987.aux_sym_153 : aux_sym_4987 r B)) μ') = 0 := by
    rw [aeval_rename]
    change aeval (algebraMap k F ∘ fun _ : Unit => θ) μ' = 0
    rw [aeval_algebraMap_apply, h0, map_zero]
  have h_step_44774 : aeval x (rename (fun _ : Unit => (aux_sym_4987.aux_sym_153 : aux_sym_4987 r B))
      (pderiv () μ')) ≠ 0 := by
    rw [aeval_rename]
    change aeval (algebraMap k F ∘ fun _ : Unit => θ) (pderiv () μ') ≠ 0
    rw [aeval_algebraMap_apply]
    exact (map_ne_zero _).mpr h1
  have hb : ∀ b : B, ζ b ≠ 0 := fun b => hB b b.2
  refine ⟨μ', h_step_15455, h0, ⟨fun i _ => ?_, fun v aux_sym_6589 aux_sym_5181 => ?_⟩, fun i _ => ?_, ?_⟩
  · rcases i with ⟨⟩ | l | ⟨l, b⟩ | ⟨l, b⟩ | b
    · exact h_step_31109
    · change aeval x (if l = o then X (aux_sym_4987.aux_sym_271 l) - 1 else 0) = 0
      split_ifs with hl
      · rw [map_sub, aeval_X, map_one]
        change ζ l - 1 = 0
        rw [hl, ho, sub_self]
      · exact map_zero _
    · change aeval x (X (aux_sym_4987.aux_decl_310 l b) * X (aux_sym_4987.aux_sym_271 b.1) - X (aux_sym_4987.aux_sym_271 l)) = 0
      simp only [map_sub, map_mul, aeval_X]
      change ζ l / ζ b * ζ b - ζ l = 0
      rw [div_mul_cancel₀ _ (hb b), sub_self]
    · change aeval x (X (aux_sym_4987.shift l b) - 1 - X (aux_sym_4987.aux_decl_310 l b)) = 0
      simp only [map_sub, map_one, aeval_X]
      change 1 + ζ l / ζ b - 1 - ζ l / ζ b = 0
      ring
    · change aeval x (X (aux_sym_4987.aux_decl_265 b) * X (aux_sym_4987.aux_sym_271 b.1) ^ e - aux_sym_9201 qs) = 0
      have hs : aeval x (aux_sym_9201 (B := B) qs) = aeval ζ (aux_sym_9076 θ qs) := by
        rw [option_aeval_eq_of_mvpoly_lem_11, aeval_of_mvpoly_lem_96]
        rfl
      rw [map_sub, map_mul, map_pow, aeval_X, aeval_X, hs]
      change aeval ζ (aux_sym_9076 θ qs) / ζ b ^ e * ζ b ^ e - aeval ζ (aux_sym_9076 θ qs) = 0
      rw [div_mul_cancel₀ _ (pow_ne_zero e (hb b)), sub_self]
  · have key : ∀ i ∉ aux_sym_452 o, aux_sym_3509 x v (mvpolyOptionDef_12 (B := B) μ' qs e o i) = 0 := aux_sym_5181
    have hc : ∀ l, v (aux_sym_4987.aux_sym_271 l) = 0 := by
      intro l
      by_cases hl : l = o
      · have h := key (aux_sym_4987.aux_sym_271 o) fun h => (aux_iff_lem_580 o o).mp h rfl
        have hrel : mvpolyOptionDef_12 (B := B) μ' qs e o (aux_sym_4987.aux_sym_271 o) = X (aux_sym_4987.aux_sym_271 o) - 1 := by
          simp [mvpolyOptionDef_12, aux_sym_4987.aux_sym_271]
        rw [hrel, eq_of_mvpoly_lem_102, aux_eq_lem_1862, aux_eq_zero_lem_2092, sub_zero] at h
        rw [hl]
        exact h
      · exact aux_sym_6589 _ ((aux_iff_lem_580 o l).mpr hl)
    have hθ : v aux_sym_4987.aux_sym_153 = 0 := by
      have h := key _ (aux_lem_2536 o)
      have hrel : mvpolyOptionDef_12 (B := B) μ' qs e o aux_sym_4987.aux_sym_153 =
          rename (fun _ : Unit => (aux_sym_4987.aux_sym_153 : aux_sym_4987 r B)) μ' := rfl
      rw [hrel, mvpoly_aeval_lem_74] at h
      exact (mul_eq_zero.mp h).resolve_right h_step_44774
    have aux_sym_7472 : aux_sym_3509 x v (aux_sym_9201 qs) = 0 := eq_zero_of_mvpoly_lem_7 x v fun l hl => by
      obtain ⟨i, -, rfl⟩ :=
        mem_vars_rename (fun o : Option (Fin (r + 1)) => o.elim aux_sym_4987.aux_sym_153 aux_sym_4987.aux_sym_271) qs hl
      cases i with
      | none => exact hθ
      | some l => exact hc l
    have hq : ∀ l (b : B), v (aux_sym_4987.aux_decl_310 l b) = 0 := by
      intro l b
      have h := key _ (aux_lem_20541 o l b)
      have hrel : mvpolyOptionDef_12 (B := B) μ' qs e o (aux_sym_4987.aux_decl_310 l b) =
          X (aux_sym_4987.aux_decl_310 l b) * X (aux_sym_4987.aux_sym_271 b.1) - X (aux_sym_4987.aux_sym_271 l) := rfl
      simp only [hrel, eq_of_mvpoly_lem_102, aeval_eq_of_mvpoly_lem_157, aux_eq_lem_1862, hc, mul_zero, add_zero,
        sub_zero, aeval_X] at h
      exact (mul_eq_zero.mp h).resolve_right (hb b)
    have hs : ∀ l (b : B), v (aux_sym_4987.shift l b) = 0 := by
      intro l b
      have h := key _ (aux_lem_16799 o l b)
      have hrel : mvpolyOptionDef_12 (B := B) μ' qs e o (aux_sym_4987.shift l b) =
          X (aux_sym_4987.shift l b) - 1 - X (aux_sym_4987.aux_decl_310 l b) := rfl
      simpa only [hrel, eq_of_mvpoly_lem_102, aux_eq_lem_1862, aux_eq_zero_lem_2092, hq, sub_zero] using h
    have hd : ∀ b : B, v (aux_sym_4987.aux_decl_265 b) = 0 := by
      intro b
      have h := key _ (aux_lem_20057 o b)
      have hrel : mvpolyOptionDef_12 (B := B) μ' qs e o (aux_sym_4987.aux_decl_265 b) =
          X (aux_sym_4987.aux_decl_265 b) * X (aux_sym_4987.aux_sym_271 b.1) ^ e - aux_sym_9201 qs := rfl
      have aux_sym_5406 : aux_sym_3509 x v (X (aux_sym_4987.aux_sym_271 (B := B) b.1) ^ e) = 0 :=
        eq_zero_of_mvpoly_lem_7 x v fun l hl => by
          have h' := vars_pow (X (aux_sym_4987.aux_sym_271 (B := B) b.1) : MvPolynomial (aux_sym_4987 r B) ℤ) e hl
          rw [vars_X, Finset.mem_singleton] at h'
          rw [h']
          exact hc _
      simp only [hrel, eq_of_mvpoly_lem_102, aeval_eq_of_mvpoly_lem_157, aux_eq_lem_1862, aux_sym_5406, aux_sym_7472, mul_zero,
        add_zero, sub_zero, map_pow, aeval_X] at h
      exact (mul_eq_zero.mp h).resolve_right (pow_ne_zero e (hb b))
    funext w
    rcases w with ⟨⟩ | l | ⟨l, b⟩ | ⟨l, b⟩ | b
    · exact hθ
    · exact hc l
    · exact hq l b
    · exact hs l b
    · exact hd b
  · rcases i with ⟨⟩ | l | ⟨l, b⟩ | ⟨l, b⟩ | b
    · exact aux_sym_388.rename _ h_step_15455
    · change aux_sym_388 (G g) (if l = o then X (aux_sym_4987.aux_sym_271 l) - 1 else 0)
      split_ifs
      · exact aux_sym_388.mono (by omega) (aux_sym_388.aux_sym_60 (mvpoly_lem_226 _) (aux_sym_413 1))
      · exact mvpoly_lem_83 _
    · change aux_sym_388 (G g) (X (aux_sym_4987.aux_decl_310 l b) * X (aux_sym_4987.aux_sym_271 b.1) - X (aux_sym_4987.aux_sym_271 l))
      exact aux_sym_388.mono (by omega) (aux_sym_388.aux_sym_60 (aux_sym_388.mul (mvpoly_lem_226 _) (mvpoly_lem_226 _))
        (aux_sym_388.mono (by norm_num) (mvpoly_lem_226 _)))
    · change aux_sym_388 (G g) (X (aux_sym_4987.shift l b) - 1 - X (aux_sym_4987.aux_decl_310 l b))
      exact aux_sym_388.mono (by omega) (aux_sym_388.aux_sym_60 (aux_sym_388.aux_sym_60 (mvpoly_lem_226 _)
        (aux_sym_413 1)) (aux_sym_388.mono (by norm_num) (mvpoly_lem_226 _)))
    · change aux_sym_388 (G g) (X (aux_sym_4987.aux_decl_265 b) * X (aux_sym_4987.aux_sym_271 b.1) ^ e - aux_sym_9201 qs)
      have h1 := aux_sym_388.mul (mvpoly_lem_226 (aux_sym_4987.aux_decl_265 b))
        (mvpoly_lem_247 (aux_sym_4987.aux_sym_271 (B := B) b.1) e)
      have h2 : aux_sym_388 g (aux_sym_9201 (B := B) qs) := aux_sym_388.rename _ hq
      exact aux_sym_388.mono (by omega)
        (aux_sym_388.aux_sym_60 (aux_sym_388.mono (by omega) h1) (aux_sym_388.mono (Nat.le_succ g) h2))
  · exact card_le_lem_349 hG hr

end aux_sym_7037

end AuxNs3019.AuxNs4389
