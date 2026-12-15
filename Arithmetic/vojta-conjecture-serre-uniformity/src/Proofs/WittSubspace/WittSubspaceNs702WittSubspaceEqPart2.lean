import Proofs.WittSubspace.WittSubspaceNs702WittSubspaceNs862

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs1650 Arithmetic2.AllDegreesForm
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6 primeZmodDef_40)

namespace WittSubspaceNs406

theorem witt_subspace_eq_lem_1076 {p : ℕ} {L : Type} [CoreArithmeticExtendNs4 L] {e f : ℕ → ConvexMeasureLatticeNs L} {x : ℕ → FilteredRingGrading L} {y z : FilteredRingGrading L}
    (h : IsPrimeEventuallyPred8 p (fun D => e D • x D) y) (h' : IsPrimeEventuallyPred8 p (fun D => f D • y) z) :
    IsPrimeEventuallyPred8 p (fun D => f D • e D • x D) z := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨c', hc'⟩ := h'
  refine ⟨c + c', ?_⟩
  filter_upwards [hc, hc'] with D hD hD'
  exact add_div c c' _ ▸ (hD.smul (f D)).trans hD'

variable {p : ℕ} [Fact p.Prime]

theorem witt_teichmuller_eq_lem_32 (hp : p ≠ 2) : WittVector.teichmuller p (-1 : AlgClosureLoc6 p) = -1 := by
  have sq : WittVector.teichmuller p (-1 : AlgClosureLoc6 p) * WittVector.teichmuller p (-1 : AlgClosureLoc6 p) = 1 := by
    rw [← map_mul, neg_one_mul, neg_neg, map_one]
  refine (mul_self_eq_one_iff.1 sq).resolve_left fun h => ?_
  have h0 := congrArg (fun x : WittSubspaceNs46 p => x.coeff 0) h
  simp only [WittVector.teichmuller_coeff_zero, WittVector.one_coeff_zero] at h0
  have two : ((2 : ℕ) : AlgClosureLoc6 p) = 0 := by push_cast; linear_combination -h0
  have dvd : p ∣ 2 := (CharP.cast_eq_zero_iff (AlgClosureLoc6 p) p 2).1 two
  exact hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 dvd)

theorem zmod_eq_lem_28 (D : ℕ) : wittSubspaceDef_788 D (-1 : (AlgClosureLoc6 p)ˣ) = -1 :=
  Units.ext (by simp [wittSubspaceDef_788])

variable {W : primeZmodDef_40 p} {n : ℕ}

theorem witt_subspace_eq_of_zmod_lem_8 (L : ZMod (p ^ n) → ConvexMeasureCellNs8 W.M) (D : ℕ) (w : ZMod (p ^ n)) (u : (AlgClosureLoc6 p)ˣ) :
    convexMeasureDef_274 (wittZmodDef L D w (wittSubspaceDef_1002 D (u : AlgClosureLoc6 p))) =
      convexMeasureDef_274 ((L 0).tor p D (wittSubspaceDef_788 D u⁻¹)) * convexMeasureDef_274 ((L (w * 2⁻¹)).tor p D (wittSubspaceDef_788 D (-1))) *
        convexMeasureDef_274 ((L 0).tor p D (wittSubspaceDef_788 D (-1))) * convexMeasureDef_274 ((L 0).tor p D (wittSubspaceDef_788 D u)) := by
  have h : wittSubspaceDef_1002 D (u : AlgClosureLoc6 p) ≠ 0 := (wittSubspaceDef_788 D u).ne_zero
  have hu : Units.mk0 (wittSubspaceDef_1002 D (u : AlgClosureLoc6 p)) h = wittSubspaceDef_788 D u := Units.ext rfl
  have hi : wittSubspaceDef_788 D u⁻¹ = (wittSubspaceDef_788 D u)⁻¹ := map_inv (Units.map _) u
  unfold wittZmodDef
  simp only [h, ↓reduceDIte]
  rw [hu, zmodZmodDef_172, hi, zmod_eq_lem_28]
  simp only [map_mul, map_inv, mul_assoc]

end WittSubspaceNs406

open WittSubspaceNs406 in
theorem witt_subspace_eq_zero_lem_48 : WittSubspaceNs406 := by
  intro p _ _ W n ζ ξ V L hp h_eq_hyp_6812 hU hT w t y a
  by_cases ht : t = 0
  · subst ht
    refine ⟨0, .of_forall fun D => ?_⟩
    have root : wittSubspaceDef_1002 D (0 : AlgClosureLoc6 p) = 0 := map_zero _
    beta_reduce
    simp only [root, zmod_eq_lem_292, map_one, one_smul, zero_div, WittVector.teichmuller_zero, zero_mul, add_zero]
    exact MatrixLinearExpansionNs.core_arithmetic_eq_lem_114 _ le_rfl
  · set u := Units.mk0 t ht
    have step := witt_subspace_eq_lem_1076 (witt_subspace_eq_lem_1076 (witt_subspace_eq_lem_1076 (hT 0 u y a) (hT 0 (-1) _ a))
      (hT (w * 2⁻¹) (-1) _ a)) (hT 0 u⁻¹ _ a)
    convert step using 1
    · funext D
      rw [show t = (u : AlgClosureLoc6 p) from rfl, witt_subspace_eq_of_zmod_lem_8, mul_smul, mul_smul, mul_smul]
    · have hframe : IsFrame (matrixZmodDef_6 (y + WittVector.teichmuller p t * (w.val : WittSubspaceNs46 p))) := by
        refine linearIndependent_unique_iff.2 fun h => ?_
        have h1 := congrFun h false
        simp [matrixZmodDef_6] at h1
      refine h_eq_hyp_6812.congr V _ _ a hU hframe fun _ l => ?_
      cases l
      · simp [matrixZmodDef_6]
      · simp only [matrixZmodDef_6, Matrix.of_apply, ite_true, ZMod.val_zero, Nat.cast_zero, sub_zero, zero_add, inv_inv,
          Units.val_inv_eq_inv_val, Units.val_neg, Units.val_one, inv_neg, inv_one, witt_teichmuller_eq_lem_32 hp]
        rw [show (u : AlgClosureLoc6 p) = t from rfl]
        have h_step_hyp_26376 : WittVector.teichmuller p t * WittVector.teichmuller p t⁻¹ = 1 := by
          rw [← map_mul, mul_inv_cancel₀ ht, map_one]
        have hw : (p : WittSubspaceNs46 p) ^ n ∣ (w.val : WittSubspaceNs46 p) - 2 * ((w * 2⁻¹).val : WittSubspaceNs46 p) := by
          have hcop : Nat.Coprime 2 (p ^ n) :=
            ((Nat.coprime_primes Nat.prime_two Fact.out).2 (Ne.symm hp)).pow_right n
          have h2 : (2 : ZMod (p ^ n)) * 2⁻¹ = 1 := by exact_mod_cast ZMod.coe_mul_inv_eq_one 2 hcop
          have hz : (((w.val : ℤ) - 2 * ((w * 2⁻¹).val : ℤ) : ℤ) : ZMod (p ^ n)) = 0 := by
            push_cast
            simp only [ZMod.natCast_val, ZMod.cast_id', id]
            rw [mul_left_comm, h2, mul_one, sub_self]
          have hd := map_dvd (Int.castRingHom (WittSubspaceNs46 p)) ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 hz)
          rw [Int.coe_castRingHom] at hd
          push_cast at hd
          exact hd
        convert hw.mul_left (WittVector.teichmuller p t) using 1
        linear_combination (-y) * h_step_hyp_26376

end Arithmetic2.AllDegreesForm.WittSubspaceNs702
