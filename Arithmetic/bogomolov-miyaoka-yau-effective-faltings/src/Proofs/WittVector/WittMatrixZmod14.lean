import Proofs.WittVector.WittZmodPrime2

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_4249.AuxNs4096 aux_sym_5167.aux_sym_10058
open aux_sym_4249.aux_sym_1256 (aux_sym_7932 zmodPrimeDef_17)

namespace AuxNs2449

theorem aux_lem_10313 {p : ℕ} {L : Type} [aux_sym_7861 L] {e f : ℕ → AuxNs723 L} {x : ℕ → aux_sym_6440 L} {y z : aux_sym_6440 L}
    (h : eventuallyFilterDef_6 p (fun D => e D • x D) y) (h' : eventuallyFilterDef_6 p (fun D => f D • y) z) :
    eventuallyFilterDef_6 p (fun D => f D • e D • x D) z := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨c', hc'⟩ := h'
  refine ⟨c + c', ?_⟩
  filter_upwards [hc, hc'] with D hD hD'
  exact add_div c c' _ ▸ (hD.smul (f D)).trans hD'

variable {p : ℕ} [Fact p.Prime]

theorem witt_eq_lem_19 (hp : p ≠ 2) : WittVector.teichmuller p (-1 : aux_sym_7932 p) = -1 := by
  have sq : WittVector.teichmuller p (-1 : aux_sym_7932 p) * WittVector.teichmuller p (-1 : aux_sym_7932 p) = 1 := by
    rw [← map_mul, neg_one_mul, neg_neg, map_one]
  refine (mul_self_eq_one_iff.1 sq).resolve_left fun h => ?_
  have h0 := congrArg (fun x : AuxNs265 p => x.coeff 0) h
  simp only [WittVector.teichmuller_coeff_zero, WittVector.one_coeff_zero] at h0
  have two : ((2 : ℕ) : aux_sym_7932 p) = 0 := by push_cast; linear_combination -h0
  have dvd : p ∣ 2 := (CharP.cast_eq_zero_iff (aux_sym_7932 p) p 2).1 two
  exact hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 dvd)

theorem aux_eq_lem_626 (D : ℕ) : auxDef_10369 D (-1 : (aux_sym_7932 p)ˣ) = -1 :=
  Units.ext (by simp [auxDef_10369])

variable {W : zmodPrimeDef_17 p} {n : ℕ}

theorem of_zmod_lem_95 (L : ZMod (p ^ n) → AuxNs5727 W.M) (D : ℕ) (w : ZMod (p ^ n)) (u : (aux_sym_7932 p)ˣ) :
    auxDef_4375 (zmodDef_163 L D w (auxDef_13542 D (u : aux_sym_7932 p))) =
      auxDef_4375 ((L 0).tor p D (auxDef_10369 D u⁻¹)) * auxDef_4375 ((L (w * 2⁻¹)).tor p D (auxDef_10369 D (-1))) *
        auxDef_4375 ((L 0).tor p D (auxDef_10369 D (-1))) * auxDef_4375 ((L 0).tor p D (auxDef_10369 D u)) := by
  have h : auxDef_13542 D (u : aux_sym_7932 p) ≠ 0 := (auxDef_10369 D u).ne_zero
  have hu : Units.mk0 (auxDef_13542 D (u : aux_sym_7932 p)) h = auxDef_10369 D u := Units.ext rfl
  have hi : auxDef_10369 D u⁻¹ = (auxDef_10369 D u)⁻¹ := map_inv (Units.map _) u
  unfold zmodDef_163
  simp only [h, ↓reduceDIte]
  rw [hu, aux_sym_6707, hi, aux_eq_lem_626]
  simp only [map_mul, map_inv, mul_assoc]

end AuxNs2449

open AuxNs2449 in
theorem aux_lem_4432 : AuxNs2449 := by
  intro p _ _ W n ζ ξ V L hp h_step_39066 hU hT w t y a
  by_cases ht : t = 0
  · subst ht
    refine ⟨0, .of_forall fun D => ?_⟩
    have root : auxDef_13542 D (0 : aux_sym_7932 p) = 0 := map_zero _
    beta_reduce
    simp only [root, eq_of_zmod_lem_83, map_one, one_smul, zero_div, WittVector.teichmuller_zero, zero_mul, add_zero]
    exact aux_sym_7087.aux_sym_169 _ le_rfl
  · set u := Units.mk0 t ht
    have step := aux_lem_10313 (aux_lem_10313 (aux_lem_10313 (hT 0 u y a) (hT 0 (-1) _ a))
      (hT (w * 2⁻¹) (-1) _ a)) (hT 0 u⁻¹ _ a)
    convert step using 1
    · funext D
      rw [show t = (u : aux_sym_7932 p) from rfl, of_zmod_lem_95, mul_smul, mul_smul, mul_smul]
    · have hframe : AuxNs564 (matrixDef_132 (y + WittVector.teichmuller p t * (w.val : AuxNs265 p))) := by
        refine linearIndependent_unique_iff.2 fun h => ?_
        have h1 := congrFun h false
        simp [matrixDef_132] at h1
      refine h_step_39066.congr V _ _ a hU hframe fun _ l => ?_
      cases l
      · simp [matrixDef_132]
      · simp only [matrixDef_132, Matrix.of_apply, ite_true, ZMod.val_zero, Nat.cast_zero, sub_zero, zero_add, inv_inv,
          Units.val_inv_eq_inv_val, Units.val_neg, Units.val_one, inv_neg, inv_one, witt_eq_lem_19 hp]
        rw [show (u : aux_sym_7932 p) = t from rfl]
        have h_step_23329 : WittVector.teichmuller p t * WittVector.teichmuller p t⁻¹ = 1 := by
          rw [← map_mul, mul_inv_cancel₀ ht, map_one]
        have hw : (p : AuxNs265 p) ^ n ∣ (w.val : AuxNs265 p) - 2 * ((w * 2⁻¹).val : AuxNs265 p) := by
          have hcop : Nat.Coprime 2 (p ^ n) :=
            ((Nat.coprime_primes Nat.prime_two Fact.out).2 (Ne.symm hp)).pow_right n
          have h2 : (2 : ZMod (p ^ n)) * 2⁻¹ = 1 := by exact_mod_cast ZMod.coe_mul_inv_eq_one 2 hcop
          have hz : (((w.val : ℤ) - 2 * ((w * 2⁻¹).val : ℤ) : ℤ) : ZMod (p ^ n)) = 0 := by
            push_cast
            simp only [ZMod.natCast_val, ZMod.cast_id', id]
            rw [mul_left_comm, h2, mul_one, sub_self]
          have hd := map_dvd (Int.castRingHom (AuxNs265 p)) ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 hz)
          rw [Int.coe_castRingHom] at hd
          push_cast at hd
          exact hd
        convert hw.mul_left (WittVector.teichmuller p t) using 1
        linear_combination (-y) * h_step_23329

end aux_sym_5167.aux_sym_10058.AuxNs4129
