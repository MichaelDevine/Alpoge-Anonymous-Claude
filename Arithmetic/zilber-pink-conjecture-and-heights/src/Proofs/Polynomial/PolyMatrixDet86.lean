import Proofs.Polynomial.PolyMatrixDetEq49
import Proofs.IntermediateField.IntermediateFieldDetComplex
import Proofs.Polynomial.PolyMatrixDet80
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [aux_sym_4729.AuxNs5718.aux_sym_703]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4504.AuxNs2718
open Matrix Polynomial aux_sym_6671.L aux_sym_6671.aux_sym_5566.aux_sym_5531
open IsNilpotent (exp)
variable {n : ℕ} {L : MatrixSumStruct n} {K : Type} [Field K] [CharZero K] {A X Y : aux_sym_5046 n K} {x e h t : aux_sym_3583 n K} {a : K}
variable {s : Finset ℤ} {O : Finset (aux_sym_3583 n K)} {χ ψ : aux_sym_3583 n K → ℤ}
theorem aux_lem_19971 : polyDetSubmonoidDef := by
  refine fun n L u => ⟨_, Nat.factorial_pos ((n + 1) ^ n), fun K _ _ h z z0 ⟨s, hs⟩ => ?_⟩
  classical
  replace u : (aux_sym_9261 L K).det ≠ 0 := by
    rw [show aux_sym_9261 L K = (Rat.castHom K).mapMatrix (aux_sym_9261 L ℚ) from Matrix.ext fun _ _ => (Rat.cast_intCast _).symm, ← RingHom.map_det]
    exact (_root_.map_ne_zero _).2 u
  replace hs : aux_sym_8743 L s h := by
    rw [← aeval_map_algebraMap K] at hs
    simpa [aux_sym_8743, Lagrange.nodal, Polynomial.map_prod] using hs
  have it : ∀ t, (∃ w ∈ U L K, w *ᵥ h = t) → aux_sym_8743 L s t := by
    rintro _ ⟨w, aux_sym_3055, rfl⟩
    obtain ⟨a, ⟨w', -, j⟩, -⟩ := aux_eq_lem_4972 aux_sym_3055
    rw [aux_sym_8743, ← mul_one (aeval _ _), ← j, ← mul_assoc, ← aux_sym_6198 (a h), hs, mul_zero, zero_mul]
  obtain ⟨O, ⟨aux_sym_9003, aux_sym_6212, aux_sym_2337⟩, aux_sym_4537⟩ := Set.Finite.exists_maximalFor' Finset.card
    {O : Finset (aux_sym_3583 n K) | h ∈ O ∧ (∀ t ∈ O, aux_sym_7418 L O 0 t) ∧ ∀ t ∈ O, ∃ w ∈ U L K, w *ᵥ h = t}
    ((Set.finite_Iic _).subset (Set.forall_mem_image.2 fun O m => bound u (fun t a => it t (m.2.2 t a)) m.2.1 m.2.2))
    ⟨{h}, by simp, by simp [aux_sym_7418, aux_sym_6513], by simpa using ⟨1, one_mem _, one_mulVec h⟩⟩
  have i := fun t a => it t (aux_sym_2337 t a)
  obtain ⟨q, hq⟩ := Nat.dvd_factorial (Finset.card_pos.2 ⟨h, aux_sym_9003⟩) (bound u i aux_sym_6212 aux_sym_2337)
  have D : ∀ (j : ℤ) χ x, aux_sym_7418 L O χ x → ∀ t ∈ O, aux_sym_3081 L s (fun i => z ^ (j * i)) t *ᵥ x = z ^ (j * χ t) • x :=
    fun j χ x v t m => (i t m).aux_sym_3081 (v t m) _
  have aux_sym_10448 : ∀ χ x, aux_sym_7418 L O χ x → x ≠ 0 → ∑ t ∈ O, χ t = 0 := fun χ x v x0 => by_contra fun ne => by
    obtain ⟨t, m, z⟩ := Finset.exists_ne_zero_of_sum_ne_zero ne
    obtain ⟨r, r1, k, aux_sym_5336, aux_sym_5555, r2⟩ := aux_sym_169 u i aux_sym_6212 v m z
    obtain ⟨-, ⟨r', -, j⟩, -⟩ := aux_eq_lem_4972 r1
    have st : ∀ t ∈ O, r *ᵥ t ∈ O := fun t m => by_contra fun n => by
      have c : ∀ t' ∈ O, ad L K t' *ᵥ r *ᵥ t = 0 := fun t' m' => by
        rw [r2 t m, mulVec_sub, mulVec_smul, aux_sym_6212 t m t' m', aux_sym_5336 t' m']
        simp
      have := aux_sym_4537 (j := insert (r *ᵥ t) O) ⟨Finset.mem_insert_of_mem aux_sym_9003, by
        simp only [aux_sym_7418, Finset.forall_mem_insert, Pi.zero_apply, Int.cast_zero, zero_smul] at aux_sym_6212 ⊢
        exact ⟨⟨aux_sym_6513 _, c⟩, fun t' m' => ⟨by rw [aux_eq_lem_10312, c t' m', neg_zero], aux_sym_6212 t' m'⟩⟩,
        (Finset.forall_mem_insert _ _ _).2 ⟨(aux_sym_2337 t m).elim fun w e => ⟨_, mul_mem r1 e.1, by rw [← mulVec_mulVec, e.2]⟩, aux_sym_2337⟩⟩
        (Finset.card_le_card (Finset.subset_insert _ _))
      rw [Finset.card_insert_of_notMem n] at this
      omega
    have inj : Function.Injective r.mulVec := mulVec_injective_iff_isUnit.2 (.of_mul_eq_one _ j)
    have := Finset.sum_image (s := O) (f := id) inj.injOn
    rw [Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 st) (Finset.card_image_of_injective _ inj).ge,
      Finset.sum_congr rfl (show ∀ t ∈ O, id (r *ᵥ t) = id t - _ from r2), Finset.sum_sub_distrib, ← Finset.sum_smul, eq_comm,
      sub_eq_self, ← Int.cast_sum] at this
    rw [(smul_eq_zero.1 this).resolve_left (Int.cast_ne_zero.2 ne), aux_eq_zero_lem_1359, zero_mulVec] at aux_sym_5555
    exact smul_ne_zero two_ne_zero x0 aux_sym_5555.symm
  have aut : aux_sym_10576 L (aux_sym_3081 L s (fun i => z ^ (q * i)) h) := aux_decl_369 i aux_sym_6212 (LinearMap.eqLocus (aux_sym_3102 _ (aux_sym_5248 L K)) (aux_sym_6506 _ (aux_sym_8069 _ (aux_sym_5248 L K))))
    fun χ x v => aux_eq_lem_4159 i aux_sym_6212 fun ψ y v' => by
      rw [aux_eq_lem_13556, aux_eq_lem_5436, aux_eq_lem_1398, ← aux_eq_lem_15803, ← aux_eq_lem_15803, ← mulVec_mulVec, ← mulVec_mulVec, D _ _ _ (v.aux_sym_1028 v') h aux_sym_9003, D _ _ _ v h aux_sym_9003,
        D _ _ _ v' h aux_sym_9003, aux_sym_8511, mulVec_smul, smul_mulVec, smul_smul, Pi.add_apply, mul_add, zpow_add₀ z0, mul_comm]
  obtain ⟨τ, t1, t2⟩ := aux_decl_100 (L := L) (O := O) (U L K) (fun t χ => z ^ (-q * χ t) * z ^ (q * χ h)) O fun t m => by
    obtain ⟨w, aux_sym_3055, rfl⟩ := aux_sym_2337 t m
    obtain ⟨a, ⟨w', aux_sym_2416, j⟩, c⟩ := aux_eq_lem_4972 aux_sym_3055
    refine ⟨_, mul_mem (c _ (aux_sym_3081 L s (fun i => z ^ (-q * i)) h) aut (aux_eq_lem_4159 i aux_sym_6212 fun χ x v => ?_)) aux_sym_2416, fun χ x v => ?_⟩
    · rw [← mulVec_mulVec, D _ _ _ v h aux_sym_9003, mulVec_smul, D _ _ _ v h aux_sym_9003, smul_smul, ← zpow_add₀ z0]
      simp
    · rw [mul_assoc _ w, show w * aux_sym_3081 L s _ h = aux_sym_3081 L s _ (w *ᵥ h) * w from aux_sym_6198 (a h) _, mul_assoc, mul_assoc, j, mul_one,
        ← mulVec_mulVec, D _ _ _ v _ m, mulVec_smul, D _ _ _ v h aux_sym_9003, smul_smul]
  refine ⟨τ, t1, fun x j e => ?_⟩
  rw [show τ = aux_sym_3081 L s (fun i => z ^ ((O.card * q : ℕ) * i)) h from aux_eq_lem_4159 i aux_sym_6212 fun χ x v => ?_, hq]
  · exact hs.aux_sym_3081 e _
  obtain rfl | x0 := eq_or_ne x 0
  · simp
  rw [t2 χ x v, D _ _ _ v h aux_sym_9003, Finset.prod_mul_distrib, Finset.prod_const, ← _root_.zpow_natCast, ← _root_.zpow_mul,
    show ∏ t ∈ O, z ^ (-q * χ t) = z ^ ∑ t ∈ O, -q * χ t from ?_, ← Finset.mul_sum, aux_sym_10448 χ x v x0, mul_zero, zpow_zero, one_mul,
    Nat.cast_mul, mul_comm _ (O.card : ℤ), mul_assoc]
  exact O.induction_on (by simp) fun a T m ih => by rw [Finset.prod_insert m, Finset.sum_insert m, zpow_add₀ z0, ih]
end aux_sym_6671.aux_sym_4504.AuxNs2718
