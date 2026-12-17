import Proofs.NumberField.NumberFieldMatrixDet2
import Proofs.Matrix.MatrixSubmoduleFinsetMem
set_option autoImplicit false

namespace aux_sym_3085.P.MatrixSubmoduleNs5
open Matrix
variable {ι T : Type} [Fintype ι] {y : T → ι → Q}
theorem mono (ne : ∀ a, y a ≠ 0) (S : Set T) {n m : ℕ} (h : n ≤ m) : auxDef_778 m y S ⊆ auxDef_778 n y S := by
  induction h with
  | refl => exact subset_rfl
  | @step m _ ih =>
    refine fun b hb => ih fun p hp => ?_
    obtain ⟨k, aux_sym_5270⟩ := Function.ne_iff.1 (ne b)
    have a1 : (∑ w, p w • fun z : ι → Q => ∏ s, z (w s)) ∈ AuxNs2883.V Q ι m :=
      Submodule.sum_mem _ fun w _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
    have a2 : (fun z : ι → Q => z k) ∈ AuxNs2883.V Q ι 1 := Submodule.subset_span ⟨fun _ => k, funext fun z => by simp⟩
    obtain ⟨q, hq⟩ := (Submodule.mem_span_range_iff_exists_fun Q).1 (AuxNs2883.aux_mem_lem_2404 a1 a2)
    have aux_sym_10448 : ∀ z, q ⬝ᵥ aux_sym_176 (m + 1) z = (p ⬝ᵥ aux_sym_176 m z) * z k := fun z => by
      simpa only [Finset.sum_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, dotProduct, aux_sym_176] using congrFun hq z
    exact (mul_eq_zero.1 ((aux_sym_10448 _).symm.trans (hb q fun a ha => by rw [aux_sym_10448, hp a ha, zero_mul]))).resolve_right aux_sym_5270
variable [AddCommGroup T] {L : aux_sym_4778 ι}
theorem aux_sym_79 (c : aux_decl_75 y L) (w : T) {e : ℕ} (p : AuxStruct153 e ι) {S : Set T} {b : T} (hb : b ∈ auxDef_778 (2 * e) y S) :
    ((∀ a ∈ S, p ⬝ᵥ aux_sym_176 e (y (w + a)) = 0) → p ⬝ᵥ aux_sym_176 e (y (w + b)) = 0) ∧
      ((∀ a ∈ S, p ⬝ᵥ aux_sym_176 e (y (w - a)) = 0) → p ⬝ᵥ aux_sym_176 e (y (w - b)) = 0) := by
  choose t t0 ht using c.add w
  have q : ∀ r, (fun z => aux_decl_3 L (y w) z r) ∈ AuxNs2883.V Q ι 2 := fun r => by
    rw [show (fun z => aux_decl_3 L (y w) z r) = ∑ u, (L r u * aux_sym_176 2 (y w) u.1) • fun z : ι → Q => ∏ s, z (u.2 s) from funext fun z => by
      simp only [aux_decl_3, mulVec, dotProduct, aux_sym_4751, aux_sym_176, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_assoc]]
    exact Submodule.sum_mem _ fun u _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  have key : ∀ (φ : T → T) (u : T → Q) (r : ι → ι × ι), u b ≠ 0 → (∀ a j, aux_decl_3 L (y w) (y a) (r j) = u a * y (φ a) j) →
      (∀ a ∈ S, p ⬝ᵥ aux_sym_176 e (y (φ a)) = 0) → p ⬝ᵥ aux_sym_176 e (y (φ b)) = 0 := fun φ u r u0 h hp => by
    obtain ⟨q', hq⟩ := AuxNs2883.comp (fun z j => aux_decl_3 L (y w) z (r j)) (fun j => q _) p
    have aux_sym_10448 : ∀ a, q' ⬝ᵥ aux_sym_176 (2 * e) (y a) = u a ^ e * (p ⬝ᵥ aux_sym_176 e (y (φ a))) := fun a => (hq _).trans (by
      simp only [h, aux_sym_176, dotProduct, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.mul_sum,
        mul_left_comm])
    exact (mul_eq_zero.1 ((aux_sym_10448 b).symm.trans (hb q' fun a ha => by rw [aux_sym_10448, hp a ha, mul_zero]))).resolve_left (pow_ne_zero e u0)
  obtain ⟨k, aux_sym_5270⟩ := Function.ne_iff.1 (c.ne (w - b))
  obtain ⟨l, aux_sym_7933⟩ := Function.ne_iff.1 (c.ne (w + b))
  exact ⟨key (w + ·) (fun a => t a * y (w - a) k) (·, k) (mul_ne_zero (t0 b) aux_sym_5270) fun a j => (congrFun (ht a) _).trans (by
      simp only [Pi.smul_apply, aux_sym_4751, smul_eq_mul]; ring),
    key (w - ·) (fun a => t a * y (w + a) l) (l, ·) (mul_ne_zero (t0 b) aux_sym_7933) fun a j => (congrFun (ht a) _).trans (by
      simp only [Pi.smul_apply, aux_sym_4751, smul_eq_mul]; ring)⟩
end aux_sym_3085.P.MatrixSubmoduleNs5
open aux_sym_3085 aux_sym_3085.P.MatrixSubmoduleNs5 in
theorem aux_sym_3085.P.aux_sym_5353 : aux_sym_3085.auxDef_4493 := by
  intro ι T _ _ y L Γ e c
  let Z : Set T := {z | ∀ a ∈ Γ, z + a ∈ auxDef_778 (2 * e) y Γ}
  let H : AddSubgroup T :=
    { carrier := {g | ∀ z ∈ Z, z + g ∈ Z ∧ z - g ∈ Z}
      zero_mem' := fun z h => by simpa using h
      add_mem' := fun a b z h => by
        rw [← add_assoc, ← sub_sub]
        exact ⟨(b _ (a z h).1).1, (b _ (a z h).2).2⟩
      neg_mem' := fun a z h => by
        rw [← sub_eq_add_neg, sub_neg_eq_add]
        exact (a z h).symm }
  have z0 : (0 : T) ∈ Z := fun a m p h => by rw [zero_add]; exact h a m
  have le : Γ ≤ H := fun g m z h => ⟨fun a n => by rw [add_assoc]; exact h _ (Γ.add_mem m n),
    fun a n => by rw [sub_add_eq_add_sub, add_sub_assoc]; exact h _ (Γ.sub_mem n m)⟩
  have up : ∀ g ∈ H, g ∈ auxDef_778 (2 * e) y Γ := fun g m => by simpa using (m 0 z0).1 0 Γ.zero_mem
  refine ⟨H, le, fun g m z h => ?_, fun g m n ne => ?_⟩
  · have m := mono c.ne _ (by omega : 2 * (2 * e) ≤ 4 * e) m
    refine ⟨fun a n p hp => ?_, fun a n p hp => ?_⟩
    · rw [add_right_comm]
      exact (aux_sym_79 c _ p m).1 fun b hb => by rw [add_right_comm]; exact (hb z h).1 a n p hp
    · rw [sub_add_eq_add_sub]
      exact (aux_sym_79 c _ p m).2 fun b hb => by rw [← sub_add_eq_add_sub]; exact (hb z h).2 a n p hp
  · refine Set.ext fun b => forall_congr' fun p => imp_congr_left ⟨fun h a ha => ?_, ?_⟩
    · have := (aux_sym_79 c g p (mono c.ne _ (by omega : 2 * n ≤ 2 * e) (up _ (H.sub_mem (le ha) m)))).1 fun a' h' => h _ ⟨a', h', add_comm _ _⟩
      rwa [add_sub_cancel] at this
    · rintro h _ ⟨a, ha, rfl⟩
      exact mono c.ne _ (by omega : n ≤ 2 * e) (up _ (H.add_mem (le ha) m)) p h
