import Proofs.AbelianHeights.FieldFinPlaceLog
import Proofs.CoreArithmetic.ExplicitInequalitiesAbsLe814
import Proofs.CoreArithmetic.CorollariesCoreArithmetic3642

namespace Arithmetic2.LevelSeven.Field
open Corollaries Arithmetic2.LevelSeven.ExplicitInequalities NumberField Height Module

def LogHeightDiscrFinrankStruct6 : Prop := ∀ (F : Type) [Field F] [NumberField F] (s : Fin 4 → F), IsPolynomialRingsPropPred2 s →
  (ArtinGaloisNs780.IsPolynomialRingsEqPred1046 fun i => algebraMap F (AlgebraicClosure F) (s i)) ∨
    logHeight s ≤ ack 13 28 * IsPrimeSpectrumValExistsPred4 s + ack 13 (finrank ℚ F + 28) * (1 + Real.log |(discr F : ℝ)|)

variable {G : ℕ → ℕ} {A : ℕ → ℕ → ℕ} (hG : ∀ b, G b ≤ ack 12 b)
  (hA : ∀ d n, A d n ≤ ack 4 (9 + 2 ^ (d + 14) * (n + 2)))
include hG hA

theorem polynomial_rings_le_lem_68 {x y d : ℕ} (hx : 84 ≤ x) (hy : y ≤ x) (hd : d ≤ x) : Le 5 19 x
    (bound x ((y + 3) ^ 3) d G (fun m => G m * (2 * m + 3)) (coreArithmeticDef_2808 linearRecurrenceDef_98 linearRecurrenceDef_146 A)) := by
  have hn : Le 5 2 x ((y + 3) ^ 3) := by tac_step_30
  generalize (y + 3) ^ 3 = n at hn
  have h1 : Le 5 6 x (polynomialRingsDef_12 n) := by unfold polynomialRingsDef_12; tac_step_30
  have h2 : Le 5 4 x (polynomialRingsDef_480 n) := by unfold polynomialRingsDef_480; tac_step_30
  have h3 : Le 5 6 x (G (polynomialRingsDef_480 n ^ 4)) := .core_arithmetic_le_lem_54 (hG _) le_rfl (by tac_step_30)
  have h4 : Le 5 7 x (coreArithmeticDef_438 n + 1) := by unfold coreArithmeticDef_438; tac_step_30
  have h5 : Le 5 7 x (2 * polynomialRingsDef_12 n) := by tac_step_30
  have core_arithmetic_eq_lem_23628 : Le 5 4 x (6 * n ^ 2) := by tac_step_30
  have h7 : Le 5 7 x (polynomialRingsDef_988 G n) := by unfold polynomialRingsDef_988; tac_step_30
  have h_dvd_hyp_98 : Le 5 8 x (d * polynomialRingsDef_988 G n) := by tac_step_30
  have h_eq_hyp_32 : Le 5 9 x (G (d * polynomialRingsDef_988 G n)) := .core_arithmetic_le_lem_54 (hG _) le_rfl h_dvd_hyp_98
  have h0 : Le 5 14 x ((Finset.range (6 * n ^ 2 + 1) ×ˢ Finset.range (d * polynomialRingsDef_988 G n + 1)).sup fun p =>
      coreArithmeticDef_2808 linearRecurrenceDef_98 linearRecurrenceDef_146 A p.1 (coreArithmeticDef_438 n) p.2 (2 * polynomialRingsDef_12 n)) := ⟨Finset.sup_le fun ⟨e, m⟩ h => by
    have he : Le 5 4 x e := ⟨(Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_product.1 h).1)).trans core_arithmetic_eq_lem_23628.le⟩
    have hm : Le 5 8 x m := ⟨(Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_product.1 h).2)).trans h_dvd_hyp_98.le⟩
    have hz : Le 5 7 x ((ack (5 + 7))^[7] x) := ⟨le_rfl⟩
    obtain ⟨a, b⟩ := core_arithmetic_le_lem_1556 (Le.ArtinGaloisStruct12 (m := 5) (j := 7) (show 4 ≤ x by omega)).le e 0 _ _ _
      ⟨(he.mono (by omega)).le⟩ ⟨h4.le⟩ ⟨h5.le⟩
    generalize (ack (5 + 7))^[7] x = z at hz a b
    have a : Le 5 9 x (linearRecurrenceDef_98 e (coreArithmeticDef_438 n) (2 * polynomialRingsDef_12 n)) := .core_arithmetic_le_lem_54 (a.le.trans (abs_le_lem_244 _ _ _)) (by omega) (by tac_step_30)
    have b : Le 5 9 x (linearRecurrenceDef_146 e (coreArithmeticDef_438 n) (2 * polynomialRingsDef_12 n)) := .core_arithmetic_le_lem_54 (b.le.trans (abs_le_lem_244 _ _ _)) (by omega) (by tac_step_30)
    have c : Le 5 13 x (A m (linearRecurrenceDef_98 e (coreArithmeticDef_438 n) (2 * polynomialRingsDef_12 n))) := .core_arithmetic_le_lem_54 (hA _ _) (by omega) (by tac_step_30)
    exact (c.add (b.mono (by omega))).le⟩
  unfold bound
  beta_reduce
  tac_step_30

theorem abelian_heights_prop_lem_6 {e : ℕ → ℕ} {C : ℕ → ℕ → ℕ} (he : e 3 = ack 12 8) (hC : ∀ d, C 3 d = ack 12 (d + 8))
    (h : WittSubspaceNs38 e C G (fun m => G m * (2 * m + 3)) (coreArithmeticDef_2808 linearRecurrenceDef_98 linearRecurrenceDef_146 A)) : LogHeightDiscrFinrankStruct6 := by
  intro F _ _ s p
  refine (h F s p).imp_right fun a => a.trans ?_
  have hx : 84 ≤ e 3 := (le_trans (by norm_num) (core_arithmetic_le_lem_4970 (a := 8) (b := 8) 5 le_rfl le_rfl).2.2).trans_eq he.symm
  have up : ∀ d x, x = ack 12 (d + 8) → (ack (5 + 7))^[19] x ≤ ack 13 (d + 28) := fun d x c =>
    c ▸ (Function.iterate_succ_apply (ack 12) 19 _).ge.trans (abs_le_lem_244 12 20 _)
  have y : e 3 ≤ C 3 (finrank ℚ F) := he.trans_le ((ack_mono_right 12 (Nat.le_add_left _ _)).trans_eq (hC _).symm)
  have k := (ExplicitInequalities.polynomial_rings_le_lem_68 hG (K := fun _ => 0) (fun _ => Nat.zero_le _) hx).2.le.trans (up 0 _ he)
  have b := (polynomial_rings_le_lem_68 hG hA (hx.trans y) y (d := finrank ℚ F)
    (((Nat.le_add_right _ 8).trans (lt_ack_right 12 _).le).trans_eq (hC _).symm)).le.trans (up _ _ (hC _))
  have l : 0 ≤ Real.log |(discr F : ℝ)| := Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))
  exact add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.2 ((Nat.le_add_right _ 2).trans k))
    (finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _))
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 b) (by positivity))

end Arithmetic2.LevelSeven.Field
