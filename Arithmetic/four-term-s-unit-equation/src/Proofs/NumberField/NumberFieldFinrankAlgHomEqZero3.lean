import Proofs.Polynomial.Poly11
import Proofs.NumberField.NumberFieldIdealAlgHomEq2
import Proofs.NumberField.NumberFieldValuationPolyNe
import Proofs.Computability.PrimeComputable3
import Proofs.General.AuxLemmas255
import Proofs.Finset.FinsetLe
import Proofs.NumberField.NumberFieldPolyComputable4
import Proofs.MvPolynomial.MvpolyPolyMatrixEq56
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpolyLe23
import Proofs.IntermediateField.IntermediateFieldNumberFieldPolyEq28
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace102
import Proofs.NumberField.NumberFieldFinrankAlgHom10
import Proofs.Finset.FinsetEq11
import Proofs.NumberField.NumberFieldPlaceValuation20
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpolyEqZero4
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceIff3
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly143
import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation85
import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationEq30
import Proofs.IntermediateField.IntermediateFieldNumberFieldValuation38
import Proofs.IntermediateField.IntermediateFieldNumberFieldValuation39
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly144
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly141
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpolyLe25
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace101
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceLe56
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpolyLe26
import Proofs.NumberField.NumberFieldMvpolyPolyEq45

namespace aux_sym_5167.AuxNs391
open aux_sym_5167.V.aux_sym_7037 AuxNs3019 aux_sym_5167.aux_sym_6426 aux_sym_5167.aux_sym_6426.Field AuxNs5844.aux_sym_223 NumberField IsDedekindDomain Height Module

theorem sum_eq_zero_lem_32 {R : Type} [Field R] {u : Fin 4 → R} (h : AuxNs1900.auxDef_8992 u) : ∑ i, u i = 0 := by
  obtain ⟨σ, α, A, B, C, E, a, h0, h1, h2, h3, e, e'⟩ := h
  have p : ∀ x y : R, x ^ 8 + y ^ 8 =
      (x ^ 2 + y ^ 2) ^ 4 - 4 * (x * y) ^ 2 * (x ^ 2 + y ^ 2) ^ 2 + 2 * (x * y) ^ 4 := fun x y => by ring
  have p1 := p A B
  have p2 := p C E
  rw [e] at p1
  rw [e'] at p2
  rw [← Equiv.sum_comp σ, Fin.sum_univ_four]
  linear_combination p1 - p2 - h0 - h1 + h2 + h3 + ((C * E) ^ 4 - (A * B) ^ 4) * a

def aux_sym_5676 : ℕ → ℕ := aux_sym_1727^[2] fun b => (b + 2) ^ (b + 2)

theorem aux_le_lem_2593 (b : ℕ) : aux_sym_5676 b ≤ ack 12 b :=
  (aux_le_lem_872 AuxNs3439.aux_le_lem_8612 2 b).trans ((AuxNs3439.aux_le_lem_991 6 5 b).trans (AuxNs3439.aux_le_lem_3653 7 b 5))

theorem aux_lem_28836 {G : ℕ → ℕ} (h : aux_sym_8606 G) :
    AuxNs3439.AuxNs5824 (aux_sym_1727^[2] G) ∧ auxDef_5149 fun m => aux_sym_1727^[2] G m * (2 * m + 3) :=
  have aux_sym_3336 : AuxNs156 1 G (aux_sym_1727^[1] G) := ⟨h, fun _ => le_rfl⟩
  have aux_sym_7167 : AuxNs156 1 (aux_sym_1727^[1] G) (aux_sym_1727^[2] G) := ⟨h.aux_sym_9103 1, fun _ => le_rfl⟩
  ⟨AuxNs3895.aux_sym_8672 _ _ aux_sym_7167 (AuxNs6255.aux_lem_16940 _ _ aux_sym_3336.lift) (AuxNs3895.aux_sym_723 _ _ aux_sym_3336.lift),
    aux_lem_31954 (h.aux_sym_9103 2).1 (AuxNs6255.aux_lem_16940 _ _ aux_sym_7167.lift)⟩

theorem aux_sym_7950 : AuxNs239 auxDef_13551 (auxDef_4561 auxDef_13551) aux_sym_5676 (fun m => aux_sym_5676 m * (2 * m + 3))
    (auxDef_13606 auxDef_5491 auxDef_8750 E.aux_sym_2105) :=
  have j := aux_lem_28836 (G := fun b => (b + 2) ^ (b + 2)) ⟨fun a b h =>
    (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega)), fun _ => le_rfl⟩
  aux_lem_25020 _ _ _ _ _ (aux_lem_32108 aux_lem_26347.2.2.1) (aux_lem_26544 (aux_lem_4253 aux_lem_23775)) j.1 j.2 aux_lem_14544
    AuxNs5366 aux_sym_8647 AuxNs2608 AuxNs5936 (aux_sym_5611 aux_sym_3781 aux_lem_7587 aux_lem_6147) aux_lem_4142
    AuxNs2212 AuxNs2999 AuxNs1656 AuxNs5512 aux_lem_13481 AuxNs3347

theorem aux_eq_lem_2463 : auxDef_13551 3 = ack 12 8 := congrArg (ack 12) (rfl : 3 + 5 = 8)

theorem aux_decl_1004 : numberFieldFinrankAlgHomDef_14 :=
  aux_lem_681 aux_le_lem_2593 (fun d n => (E.aux_le_lem_4299 d n).trans (aux_le_lem_10278 9 _)) aux_eq_lem_2463
    (fun d => congrArg (ack 12) (by omega : 3 + d + 5 = d + 8)) aux_sym_7950

theorem aux_lem_10054 : numberFieldAlgHomExpDef_2 := aux_sym_9806 _ (aux_lem_26544 (aux_lem_4253 aux_lem_23775))

theorem finrank_alg_hom_le_of_number_field_lem (F : Type) [Field F] [NumberField F] (s : Fin 4 → F) (h : auxDef_210 s) :
    (AuxNs1900.auxDef_8992 fun i => algebraMap F (AlgebraicClosure F) (s i)) ∨
      logHeight s ≤ ack 13 28 * numberFieldExpDef_8 s + ack 13 (finrank ℚ F + 28) * (1 + Real.log |(discr F : ℝ)|) :=
  aux_decl_1004 F s h

theorem aux_lem_20257 : Field.auxDef_2810 := aux_sym_1022 _ _ _ _ _ aux_sym_7950 aux_lem_10054

theorem finrank_alg_hom_le_of_number_field_lem_4 (F : Type) [Field F] [NumberField F] (N : ℕ) (hN : 7 ≤ N) (c x : Fin 4 → F)
    (h : auxDef_210 fun i => c i * x i ^ N) :
    (AuxNs1900.auxDef_8992 fun i => algebraMap F (AlgebraicClosure F) (c i * x i ^ N)) ∨ logHeight (fun i => c i * x i ^ N) ≤
      ack 13 28 * (aux_decl_297 fun v : HeightOneSpectrum (𝓞 F) => ∃ i, v.valuation F (c i) ≠ 1) +
        ack 13 (finrank ℚ F + 28) * (1 + Real.log |(discr F : ℝ)|) :=
  (finrank_alg_hom_le_of_number_field_lem F _ h).imp_right fun a => a.trans (add_le_add (mul_le_mul_of_nonneg_left (by
    simpa only [div_one] using aux_le_lem_4624 (t := 1) hN fun i => (div_one _).trans_ne (h.2.1 i))
      (Nat.cast_nonneg _)) le_rfl)

theorem eq_of_number_field_lem_46 (F : Type) [Field F] [NumberField F] (N : ℕ) (hN : 7 ≤ N) (h_step_21241 : N ≠ 8) (c : Fin 4 → F) :
    {x : Fin 4 → F | x 0 = 1 ∧ auxDef_210 fun i => c i * x i ^ N}.Finite :=
  eq_of_alg_hom_lem_117 (Nat.cast_nonneg _) aux_lem_10054 hN h_step_21241 (finrank_alg_hom_le_of_number_field_lem F)

theorem aux_lem_32394 {A : ℕ} {B : ℕ → ℕ} {s : Fin 4 → ℚ} (p : auxDef_210 s)
    (h : (AuxNs1900.auxDef_8992 fun i => algebraMap ℚ (AlgebraicClosure ℚ) (s i)) ∨
      logHeight s ≤ A * numberFieldExpDef_8 s + B (finrank ℚ ℚ + 28) * (1 + Real.log |(discr ℚ : ℝ)|)) :
    logHeight s ≤ A * numberFieldExpDef_8 s + B 29 := by
  simpa [discr_rat] using h.resolve_left (by simpa only [eq_ratCast] using AuxNs3439.AuxNs1864 _ s p)

theorem aux_lem_194 {A B R n : ℕ} (hA : A ≤ B) (hR : R ≠ 0) (h : n ≤ 3 ^ B * R ^ A) : n ≤ (3 * R) ^ B :=
  h.trans ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.pos_of_ne_zero hR) hA)).trans_eq (mul_pow 3 R B).symm)

theorem le_of_finset_lem_92 (s : Fin 4 → ℤ) (h : auxDef_210 s) (hg : Finset.univ.gcd s = 1) (i : Fin 4) :
    (s i).natAbs ≤ (3 * AuxNs3439.aux_decl_426 s) ^ ack 13 29 :=
  aux_lem_194 (ack_mono_right 13 (Nat.le_succ 28)) (Finset.prod_ne_zero_iff.2 fun l hl =>
    (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_filter l hl)).ne_zero)
    (aux_le_lem_7643 (fun s p => aux_lem_32394 (B := ack 13) p (finrank_alg_hom_le_of_number_field_lem ℚ s p)) s h hg i)

theorem prod_le_of_finset_lem_29 (c x : Fin 4 → ℤ) (k : Fin 4 → ℕ) (hk : ∀ i, 7 ≤ k i) (h : auxDef_210 fun i => c i * x i ^ k i)
    (hg : Finset.univ.gcd x = 1) (i : Fin 4) : (c i * x i ^ k i).natAbs ≤ (3 * (∏ j, c j).natAbs) ^ ack 13 29 :=
  aux_lem_194 (Nat.succ_le_of_lt (ack_strictMono_right 13 (Nat.lt_succ_self 28)))
    (Int.natAbs_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun j _ => left_ne_zero_of_mul (h.2.1 j)))
    (prod_le_of_finset_lem_3 (fun s p => aux_lem_32394 (B := ack 13) p (finrank_alg_hom_le_of_number_field_lem ℚ s p)) c x k hk h hg i)

end aux_sym_5167.AuxNs391
