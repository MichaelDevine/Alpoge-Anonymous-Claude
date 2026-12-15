import Proofs.MatrixLinear.CanonicalHeightsSubmodule172
import Proofs.MatrixLinear.ArtinGaloisNs1262SubmoduleProdLe
set_option autoImplicit false

namespace CanonicalHeights.P.MatrixLinearNs714
open Matrix
variable {ι T : Type} [Fintype ι] {y : T → ι → Q}
theorem mono (ne : ∀ a, y a ≠ 0) (S : Set T) {n m : ℕ} (h : n ≤ m) : IsAbsEqZeroPred2 m y S ⊆ IsAbsEqZeroPred2 n y S := by
  induction h with
  | refl => exact subset_rfl
  | @step m _ ih =>
    refine fun b hb => ih fun p hp => ?_
    obtain ⟨k, linear_recurrence_eq_lem_476⟩ := Function.ne_iff.1 (ne b)
    have a1 : (∑ w, p w • fun z : ι → Q => ∏ s, z (w s)) ∈ ArtinGaloisNs1262.V Q ι m :=
      Submodule.sum_mem _ fun w _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
    have a2 : (fun z : ι → Q => z k) ∈ ArtinGaloisNs1262.V Q ι 1 := Submodule.subset_span ⟨fun _ => k, funext fun z => by simp⟩
    obtain ⟨q, hq⟩ := (Submodule.mem_span_range_iff_exists_fun Q).1 (ArtinGaloisNs1262.submodule_prod_le_lem_2 a1 a2)
    have matrix_linear_le_lem_2338 : ∀ z, q ⬝ᵥ prod_eq_lem_2 (m + 1) z = (p ⬝ᵥ prod_eq_lem_2 m z) * z k := fun z => by
      simpa only [Finset.sum_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, dotProduct, prod_eq_lem_2] using congrFun hq z
    exact (mul_eq_zero.1 ((matrix_linear_le_lem_2338 _).symm.trans (hb q fun a ha => by rw [matrix_linear_le_lem_2338, hp a ha, zero_mul]))).resolve_right linear_recurrence_eq_lem_476
variable [AddCommGroup T] {L : CoreArithmeticNs1810 ι}
theorem mvpoly_poly_eq_lem_4 (c : MatrixLinearStruct4 y L) (w : T) {e : ℕ} (p : ArtinGaloisNs1316 e ι) {S : Set T} {b : T} (hb : b ∈ IsAbsEqZeroPred2 (2 * e) y S) :
    ((∀ a ∈ S, p ⬝ᵥ prod_eq_lem_2 e (y (w + a)) = 0) → p ⬝ᵥ prod_eq_lem_2 e (y (w + b)) = 0) ∧
      ((∀ a ∈ S, p ⬝ᵥ prod_eq_lem_2 e (y (w - a)) = 0) → p ⬝ᵥ prod_eq_lem_2 e (y (w - b)) = 0) := by
  choose t t0 ht using c.add w
  have q : ∀ r, (fun z => schemes_curves_eq_lem_2 L (y w) z r) ∈ ArtinGaloisNs1262.V Q ι 2 := fun r => by
    rw [show (fun z => schemes_curves_eq_lem_2 L (y w) z r) = ∑ u, (L r u * prod_eq_lem_2 2 (y w) u.1) • fun z : ι → Q => ∏ s, z (u.2 s) from funext fun z => by
      simp only [schemes_curves_eq_lem_2, mulVec, dotProduct, sum_iff_lem_44, prod_eq_lem_2, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_assoc]]
    exact Submodule.sum_mem _ fun u _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  have key : ∀ (φ : T → T) (u : T → Q) (r : ι → ι × ι), u b ≠ 0 → (∀ a j, schemes_curves_eq_lem_2 L (y w) (y a) (r j) = u a * y (φ a) j) →
      (∀ a ∈ S, p ⬝ᵥ prod_eq_lem_2 e (y (φ a)) = 0) → p ⬝ᵥ prod_eq_lem_2 e (y (φ b)) = 0 := fun φ u r u0 h hp => by
    obtain ⟨q', hq⟩ := ArtinGaloisNs1262.comp (fun z j => schemes_curves_eq_lem_2 L (y w) z (r j)) (fun j => q _) p
    have matrix_linear_le_lem_2338 : ∀ a, q' ⬝ᵥ prod_eq_lem_2 (2 * e) (y a) = u a ^ e * (p ⬝ᵥ prod_eq_lem_2 e (y (φ a))) := fun a => (hq _).trans (by
      simp only [h, prod_eq_lem_2, dotProduct, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.mul_sum,
        mul_left_comm])
    exact (mul_eq_zero.1 ((matrix_linear_le_lem_2338 b).symm.trans (hb q' fun a ha => by rw [matrix_linear_le_lem_2338, hp a ha, mul_zero]))).resolve_left (pow_ne_zero e u0)
  obtain ⟨k, linear_recurrence_eq_lem_476⟩ := Function.ne_iff.1 (c.ne (w - b))
  obtain ⟨l, convexMeasureDef_642⟩ := Function.ne_iff.1 (c.ne (w + b))
  exact ⟨key (w + ·) (fun a => t a * y (w - a) k) (·, k) (mul_ne_zero (t0 b) linear_recurrence_eq_lem_476) fun a j => (congrFun (ht a) _).trans (by
      simp only [Pi.smul_apply, sum_iff_lem_44, smul_eq_mul]; ring),
    key (w - ·) (fun a => t a * y (w + a) l) (l, ·) (mul_ne_zero (t0 b) convexMeasureDef_642) fun a j => (congrFun (ht a) _).trans (by
      simp only [Pi.smul_apply, sum_iff_lem_44, smul_eq_mul]; ring)⟩
end CanonicalHeights.P.MatrixLinearNs714
open CanonicalHeights CanonicalHeights.P.MatrixLinearNs714 in
theorem CanonicalHeights.P.artin_galois_eq_lem_4852 : CanonicalHeights.MatrixLinearStruct122 := by
  intro ι T _ _ y L Γ e c
  let Z : Set T := {z | ∀ a ∈ Γ, z + a ∈ IsAbsEqZeroPred2 (2 * e) y Γ}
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
  have up : ∀ g ∈ H, g ∈ IsAbsEqZeroPred2 (2 * e) y Γ := fun g m => by simpa using (m 0 z0).1 0 Γ.zero_mem
  refine ⟨H, le, fun g m z h => ?_, fun g m n ne => ?_⟩
  · have m := mono c.ne _ (by omega : 2 * (2 * e) ≤ 4 * e) m
    refine ⟨fun a n p hp => ?_, fun a n p hp => ?_⟩
    · rw [add_right_comm]
      exact (mvpoly_poly_eq_lem_4 c _ p m).1 fun b hb => by rw [add_right_comm]; exact (hb z h).1 a n p hp
    · rw [sub_add_eq_add_sub]
      exact (mvpoly_poly_eq_lem_4 c _ p m).2 fun b hb => by rw [← sub_add_eq_add_sub]; exact (hb z h).2 a n p hp
  · refine Set.ext fun b => forall_congr' fun p => imp_congr_left ⟨fun h a ha => ?_, ?_⟩
    · have := (mvpoly_poly_eq_lem_4 c g p (mono c.ne _ (by omega : 2 * n ≤ 2 * e) (up _ (H.sub_mem (le ha) m)))).1 fun a' h' => h _ ⟨a', h', add_comm _ _⟩
      rwa [add_sub_cancel] at this
    · rintro h _ ⟨a, ha, rfl⟩
      exact mono c.ne _ (by omega : n ≤ 2 * e) (up _ (H.add_mem (le ha) m)) p h
