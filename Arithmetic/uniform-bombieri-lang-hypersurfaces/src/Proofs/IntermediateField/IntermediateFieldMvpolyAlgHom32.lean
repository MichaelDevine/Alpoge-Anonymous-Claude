import Proofs.General.AuxModule88
import Proofs.IntermediateField.IntermediateFieldMvpolyIdeal33
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceLe49
import Proofs.MvPolynomial.MvpolyPolyRingHom59
import Proofs.MvPolynomial.MvpolyAlgHomCardLe
import Proofs.General.AuxModule83
set_option autoImplicit false
open MvPolynomial IntermediateField aux_sym_10583 AuxNs AuxNs6474 aux_sym_1217.aux_sym_7037
open Fintype (card)
noncomputable section
namespace AuxNs5378.K

theorem aux_lem_12053 (ids : auxDef_7507) : auxDef_8225 := by
  intro K σ κ _ _ _ _ g hc a b hs aux_sym_6589
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap aux_sym_7787 K).injective
  obtain ⟨τ, _, y, c1, ind, sub, al⟩ := aux_sym_3493.aux_decl_210 (k := aux_sym_7787) (Sum.elim a b)
  have c2 := hs.1
  have x : ∀ c {j}, AuxNs3482.Le j (AuxNs3482.T 0 (U c g)) (U c g) := fun c _ => .aux_decl_256 (AuxNs3482.aux_le_lem_4708 0 _)
  have aux_sym_6713 := aux_le_lem_2112 0 g
  have g1 : U 0 g + U 0 g ≤ U 1 g := aux_le_lem_9081 0 1 (.add (x 0) (x 0))
  have g2 : U 1 g ≤ U 41 g := aux_sym_2393
  have aux_sym_8244 : g + 65536 ≤ U 41 g := aux_le_lem_7045 40 g
  have aux_sym_10718 := AuxNs3482.aux_le_lem_4708 20 (U 41 g)
  have sz : ∀ l, aux_sym_1601 y (U 41 g) (Sum.elim a b l) := fun l => by
    have := (ids K (σ ⊕ κ) τ (U 1 g) (by omega) _ y ind).2.2 (hs.mono (aux_le_lem_2112 1 g)) sub l (AuxNs6474.aux_iff_lem_589.2 (al l))
    rwa [aux_eq_lem_10980] at this
  have key : ∀ i, a i ≠ 0 → ∃ R : MvPolynomial κ ℤ, aux_sym_388 (AuxNs3482.T 20 (AuxNs3482.T 20 (U 41 g))) R ∧
      aeval (fun l => b l / a i) R = 0 ∧ R.coeff 0 ≠ 0 := fun i hi =>
    AuxNs3482.B.aux_sym_1389 K τ κ (AuxNs3482.T 20 (U 41 g)) y (fun l => b l / a i) ⟨aux_sym_3493.aux_sym_1220 ind, by omega, fun l =>
      ((AuxNs6474.aux_sym_299 K τ (σ ⊕ κ) (U 41 g) y _ ind (by omega) (by omega) sz).2.1 _ ⟨X (.inr l), X (.inl i), aux_sym_3493.aux_sym_768 (by omega) _,
        aux_sym_3493.aux_sym_768 (by omega) _, by rwa [aeval_X], by rw [aeval_X, aeval_X]; exact mul_div_cancel₀ _ hi⟩).2⟩
      fun O hO => aux_sym_3493.aux_sym_3399 O (aux_sym_6589 O (aux_sym_3493.aux_sym_7916 (AlgebraicClosure.isAlgebraic ℚ) O hO)) hi
  have aux_sym_1654 : AuxNs3482.T 20 (AuxNs3482.T 20 (U 41 g)) ≤ U 43 g := aux_le_lem_5916 (c := 42) (aux_le_lem_5916 (c := 41) le_rfl)
  have aux_sym_4651 : 2 * (2 ^ U 43 g).factorial ≤ U 44 g := aux_le_lem_9081 43 5 (.mul .aux_sym_373 (.aux_lem_357 (.pow (j := 0) .aux_sym_373 (x 43))))
  have aux_sym_421 : U 44 g ≤ U 90 g := aux_sym_2393
  have aux_sym_9160 : U 44 g ≤ U 91 g := aux_sym_2393
  have aux_sym_3759 := Nat.factorial_pos (2 ^ U 43 g)
  refine ⟨(2 ^ U 43 g).factorial, aux_sym_3759, by omega, fun α β h => ?_⟩
  obtain ⟨hi, hf⟩ := aux_sym_3493.both (α := α) (β := β) (G := 2 ^ U 43 g) fun i e => by
    obtain ⟨p, q⟩ := aux_sym_3493.spec (k := aux_sym_7787) (z := Sum.elim a b) (z' := Sum.elim α β) (fun P p => h p) (.inl i) .inr e
    obtain ⟨R, r1, r2, aux_sym_1252⟩ := key i p
    exact ⟨R, r1.2.trans (Nat.pow_le_pow_right two_pos aux_sym_1654), q R r2, aux_sym_1252⟩
  refine ⟨hi, fun q => hf q.1, fun ha => ?_⟩
  have m := log_ennreal_le_of_place_lem (b := β) ha aux_lem_6877 0 0 _ aux_sym_3759 (fun v => ⟨(), by rw [pow_zero, map_one, one_mul]; exact hi v⟩)
    fun O => ⟨(), by rw [pow_zero, map_one, one_mul]; exact hf O.1⟩
  generalize (2 ^ U 43 g).factorial = N at m aux_sym_4651
  have l1 := Real.log_natCast_nonneg N
  have aux_sym_1247 := Real.log_le_self (Nat.cast_nonneg N)
  have aux_sym_2187 : (2 : ℝ) * N ≤ U 91 g := by exact_mod_cast aux_sym_4651.trans aux_sym_9160
  have aux_sym_3490 := aux_le_lem_7207 β
  simp only [Nat.cast_zero, zero_mul, add_zero] at m
  rw [ENNReal.ofReal_le_ofReal_iff (by linarith)] at m
  linarith

end AuxNs5378.K
