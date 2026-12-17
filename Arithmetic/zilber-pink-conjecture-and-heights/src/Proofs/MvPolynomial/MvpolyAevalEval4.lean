import Proofs.Scheme.SchemeMvpolyMatrix5
import Proofs.MvPolynomial.MvpolySubmoduleLinIndep5

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.AuxNs165.aux_sym_7528
open MvPolynomial Set
open aux_sym_9078 (aux_sym_5591)
open aux_sym_9078.F (AuxNs400 aux_sym_4243 aux_sym_3151 aux_sym_138 aux_decl_106 aux_sym_4114 AuxNs5689)

theorem aux_sym_347 : auxDef_10310 := by
  intro aux_sym_5336 aux_sym_5555 aux_sym_6806 A A' B κ κ' _ _ X X' Y j θ θ' η 𝒯 h_step_53088 M M' o h Z W z w s
  obtain ⟨𝒮, N⟩ := aux_sym_2838 M M' o h
  have aux_sym_10634 : ∀ x y, j x y ∈ W → x ∈ X ∧ y ∈ X' := fun x y u => (h x y).1.1 (w.1.choose_spec.2.le u).1
  obtain ⟨z₀, aux_sym_7014⟩ := w.2.1
  obtain ⟨x₀, y₀, rfl⟩ := o z₀
  obtain ⟨⟨a, b⟩, aux_sym_619⟩ := Function.ne_iff.1 (N.ne _ ((h _ _).1.2 (aux_sym_10634 _ _ aux_sym_7014)))
  obtain ⟨p, e, -⟩ := ((aux_sym_5555 _ _ Y η 𝒮 N).2 (a, b)).1 W w ⟨_, aux_sym_7014, aux_sym_619⟩
  have aux_sym_2634 : ∃ x ∈ Z, θ x a ≠ 0 := ⟨x₀, s _ _ aux_sym_7014, left_ne_zero_of_mul (((h _ _).2 _).symm.trans_ne aux_sym_619)⟩
  rw [(aux_sym_6806 _ _ Y η 𝒮 N).2 W _ w ⟨_, aux_sym_7014, aux_sym_619⟩, (aux_sym_6806 _ _ X θ 𝒯 M).2 Z a z aux_sym_2634]
  have aux_sym_638 : ∀ x y, aux_sym_138 η (a, b) (j x y) = fun p => aux_sym_138 θ a x p.1 * aux_sym_138 θ' b y p.2 := fun x y => funext fun p => by
    simp only [aux_sym_138, (h x y).2, mul_div_mul_comm]
  have mp : ∀ G, G ∈ aux_sym_3151 η (a, b) W ↔ ∀ x y, j x y ∈ W → θ x a ≠ 0 ∧ θ' y b ≠ 0 →
      aeval (fun p : κ × κ' => aux_sym_138 θ a x p.1 * aux_sym_138 θ' b y p.2) G = 0 := fun G => ⟨fun u x y v t => aux_sym_638 x y ▸ u _ ⟨_, ⟨v, ((h x y).2 _).trans_ne
    (mul_ne_zero_iff.2 t)⟩, rfl⟩, fun u => forall_mem_image.2 fun τ v => by
      obtain ⟨x, y, rfl⟩ := o τ
      exact aux_sym_638 x y ▸ u x y v.1 (mul_ne_zero_iff.1 (((h x y).2 _).symm.trans_ne v.2))⟩
  generalize aux_sym_3151 η (a, b) W = P at p e mp
  have r1 : ∀ x, θ x a ≠ 0 → aux_sym_138 θ a x a = 1 := fun _ t => div_self t
  have r2 : ∀ y, θ' y b ≠ 0 → aux_sym_138 θ' b y b = 1 := fun _ t => div_self t
  obtain ⟨r, m, c, i, D, aux_sym_1531, c1, c2, aux_sym_10146, aux_sym_10046⟩ := aux_sym_10745 aux_sym_5336 p (a := a) (b := b) fun p => (mp _).2 fun x y _ t => by
    simp only [map_sub, map_mul, aeval_X, r1 x t.1, r2 y t.2, mul_one, one_mul, sub_self]
  obtain ⟨n, H, H1, H2⟩ := aux_sym_5556 D (a, b)
  replace H2 : ∀ x y, eval (η (j x y)) H ≠ 0 ↔ (θ x a ≠ 0 ∧ θ' y b ≠ 0) ∧
      aeval (fun p : κ × κ' => aux_sym_138 θ a x p.1 * aux_sym_138 θ' b y p.2) D ≠ 0 := fun x y => by rw [H2, ← aux_sym_638, (h x y).2, mul_ne_zero_iff, ← (h x y).2 (a, b)]; rfl
  have ev := fun x y (u : j x y ∈ W \ {τ ∈ Y | eval (η τ) H = 0}) => (H2 x y).1 fun v => u.2 ⟨(h _ _).1.2 (aux_sym_10634 _ _ u.1), v⟩
  refine ⟨m, c, {τ ∈ Y | eval (η τ) H = 0}, ⟨{fun τ => eval (η τ) H}, singleton_subset_iff.2 ⟨n, H, H1, fun _ => trivial, rfl⟩, by simp⟩,
    fun u => aux_sym_1531 ((mp D).2 fun x y v t => not_not.1 fun d => (H2 x y).2 ⟨t, d⟩ (u v).2), c2.trans (Nat.add_le_add_right
      (((aux_sym_5336 _ _ (((aux_sym_5555 _ _ X θ 𝒯 M).2 a).1 Z z aux_sym_2634).1).1 r).2 ⟨i, fun Q u => c1 Q ((mp _).2 fun x y v t => ?_)⟩) m), fun x y u => ?_,
    fun m0 x S u v => ?_⟩
  · have := u _ ⟨x, ⟨s x y v, t.1⟩, rfl⟩
    rw [aeval_rename] at this ⊢
    simpa only [Function.comp_def, r2 y t.2, mul_one] using this
  · obtain ⟨t, d⟩ := ev x y u
    obtain ⟨P', p', aux_sym_1323, aux_sym_1492, aux_sym_4257⟩ := aux_sym_10146 _ (fun G v => (mp G).1 v x y u.1 t) d
    simp only [r1 x t.1, r2 y t.2, mul_one, one_mul] at aux_sym_1492 aux_sym_4257
    obtain ⟨f1, f2, aux_sym_2616⟩ := aux_eq_lem_14110 aux_sym_5555 aux_sym_6806 M' p' (aux_sym_10634 x y u.1).2 t.2 (fun Q v => by
      rw [← (complex_aeval_eq_of_mvpoly_lem_3 Q a (r1 x t.1)).1]
      refine aux_sym_4257 _ ((mp _).2 fun x' y' v' t' => ?_)
      rw [(complex_aeval_eq_of_mvpoly_lem_3 Q a (r1 x' t'.1)).2]
      exact v _ ⟨y', ⟨(aux_sym_10634 x' y' v').2, t'.2⟩, rfl⟩) aux_sym_1492
    refine ⟨_, f1, f2, fun τ v => e.le ⟨(h _ _).1.2 ⟨(aux_sym_10634 x y u.1).1, v.1⟩, fun G g k g' => ?_⟩, aux_sym_1323.trans aux_sym_2616.ge⟩
    rw [funext (h x τ).2]
    exact (aux_sym_6591 g' (θ x) t.1).2 _ (v.2 _ (aux_sym_4257 G g) _ (aux_sym_6591 g' (θ x) t.1).1)
  · have t := fun y : S => ev x y (u y.2)
    rw [← Fintype.card_coe]
    refine aux_sym_10046 m0 S (fun y p => aux_sym_138 θ a x p.1 * aux_sym_138 θ' b y p.2) (fun y y' g => Subtype.ext (v _ y.2 _ y'.2 (aux_sym_4935 (t y).1.2 (t y').1.2
      fun k => ?_))) (fun y G g => (mp G).1 g x y (u y.2).1 (t y).1) (fun y y' i => ?_) fun y => (t y).2
    · exact mul_left_cancel₀ ((r1 x (t y).1.1).trans_ne one_ne_zero) (congrFun g (a, k))
    · simp only [r2 _ (t _).1.2]
end aux_sym_6671.AuxNs165.aux_sym_7528
