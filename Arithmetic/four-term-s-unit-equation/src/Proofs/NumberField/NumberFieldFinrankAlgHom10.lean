import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace100
import Proofs.Finset.FinsetLe11
import Proofs.NumberField.NumberFieldPolyLog4

namespace aux_sym_5167.aux_sym_6426.Field
open AuxNs3019 aux_sym_5167.aux_sym_6426.AuxNs3439 NumberField Height Module

def numberFieldFinrankAlgHomDef_14 : Prop := ∀ (F : Type) [Field F] [NumberField F] (s : Fin 4 → F), auxDef_210 s →
  (AuxNs1900.auxDef_8992 fun i => algebraMap F (AlgebraicClosure F) (s i)) ∨
    logHeight s ≤ ack 13 28 * numberFieldExpDef_8 s + ack 13 (finrank ℚ F + 28) * (1 + Real.log |(discr F : ℝ)|)

variable {G : ℕ → ℕ} {A : ℕ → ℕ → ℕ} (hG : ∀ b, G b ≤ ack 12 b)
  (hA : ∀ d n, A d n ≤ ack 4 (9 + 2 ^ (d + 14) * (n + 2)))
include hG hA

theorem aux_lem_1077 {x y d : ℕ} (hx : 84 ≤ x) (hy : y ≤ x) (hd : d ≤ x) : Le 5 19 x
    (bound x ((y + 3) ^ 3) d G (fun m => G m * (2 * m + 3)) (auxDef_13606 auxDef_5491 auxDef_8750 A)) := by
  have hn : Le 5 2 x ((y + 3) ^ 3) := by aux_sym_9406
  generalize (y + 3) ^ 3 = n at hn
  have h1 : Le 5 6 x (aux_decl_113 n) := by unfold aux_decl_113; aux_sym_9406
  have h2 : Le 5 4 x (aux_sym_4206 n) := by unfold aux_sym_4206; aux_sym_9406
  have h3 : Le 5 6 x (G (aux_sym_4206 n ^ 4)) := .aux_lem_217 (hG _) le_rfl (by aux_sym_9406)
  have h4 : Le 5 7 x (aux_sym_1700 n + 1) := by unfold aux_sym_1700; aux_sym_9406
  have h5 : Le 5 7 x (2 * aux_decl_113 n) := by aux_sym_9406
  have aux_sym_10106 : Le 5 4 x (6 * n ^ 2) := by aux_sym_9406
  have h7 : Le 5 7 x (aux_sym_8643 G n) := by unfold aux_sym_8643; aux_sym_9406
  have h_step_21241 : Le 5 8 x (d * aux_sym_8643 G n) := by aux_sym_9406
  have h_step_256 : Le 5 9 x (G (d * aux_sym_8643 G n)) := .aux_lem_217 (hG _) le_rfl h_step_21241
  have h0 : Le 5 14 x ((Finset.range (6 * n ^ 2 + 1) ×ˢ Finset.range (d * aux_sym_8643 G n + 1)).sup fun p =>
      auxDef_13606 auxDef_5491 auxDef_8750 A p.1 (aux_sym_1700 n) p.2 (2 * aux_decl_113 n)) := ⟨Finset.sup_le fun ⟨e, m⟩ h => by
    have he : Le 5 4 x e := ⟨(Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_product.1 h).1)).trans aux_sym_10106.le⟩
    have hm : Le 5 8 x m := ⟨(Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_product.1 h).2)).trans h_step_21241.le⟩
    have hz : Le 5 7 x ((ack (5 + 7))^[7] x) := ⟨le_rfl⟩
    obtain ⟨a, b⟩ := aux_lem_7311 (Le.aux_sym_363 (m := 5) (j := 7) (show 4 ≤ x by omega)).le e 0 _ _ _
      ⟨(he.mono (by omega)).le⟩ ⟨h4.le⟩ ⟨h5.le⟩
    generalize (ack (5 + 7))^[7] x = z at hz a b
    have a : Le 5 9 x (auxDef_5491 e (aux_sym_1700 n) (2 * aux_decl_113 n)) := .aux_lem_217 (a.le.trans (aux_le_lem_991 _ _ _)) (by omega) (by aux_sym_9406)
    have b : Le 5 9 x (auxDef_8750 e (aux_sym_1700 n) (2 * aux_decl_113 n)) := .aux_lem_217 (b.le.trans (aux_le_lem_991 _ _ _)) (by omega) (by aux_sym_9406)
    have c : Le 5 13 x (A m (auxDef_5491 e (aux_sym_1700 n) (2 * aux_decl_113 n))) := .aux_lem_217 (hA _ _) (by omega) (by aux_sym_9406)
    exact (c.add (b.mono (by omega))).le⟩
  unfold bound
  beta_reduce
  aux_sym_9406

theorem aux_lem_681 {e : ℕ → ℕ} {C : ℕ → ℕ → ℕ} (he : e 3 = ack 12 8) (hC : ∀ d, C 3 d = ack 12 (d + 8))
    (h : AuxNs239 e C G (fun m => G m * (2 * m + 3)) (auxDef_13606 auxDef_5491 auxDef_8750 A)) : numberFieldFinrankAlgHomDef_14 := by
  intro F _ _ s p
  refine (h F s p).imp_right fun a => a.trans ?_
  have hx : 84 ≤ e 3 := (le_trans (by norm_num) (aux_le_lem_7694 (a := 8) (b := 8) 5 le_rfl le_rfl).2.2).trans_eq he.symm
  have up : ∀ d x, x = ack 12 (d + 8) → (ack (5 + 7))^[19] x ≤ ack 13 (d + 28) := fun d x c =>
    c ▸ (Function.iterate_succ_apply (ack 12) 19 _).ge.trans (aux_le_lem_991 12 20 _)
  have y : e 3 ≤ C 3 (finrank ℚ F) := he.trans_le ((ack_mono_right 12 (Nat.le_add_left _ _)).trans_eq (hC _).symm)
  have k := (AuxNs3439.aux_lem_1077 hG (K := fun _ => 0) (fun _ => Nat.zero_le _) hx).2.le.trans (up 0 _ he)
  have b := (aux_lem_1077 hG hA (hx.trans y) y (d := finrank ℚ F)
    (((Nat.le_add_right _ 8).trans (lt_ack_right 12 _).le).trans_eq (hC _).symm)).le.trans (up _ _ (hC _))
  have l : 0 ≤ Real.log |(discr F : ℝ)| := Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))
  exact add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.2 ((Nat.le_add_right _ 2).trans k))
    (finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _))
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 b) (by positivity))

end aux_sym_5167.aux_sym_6426.Field
