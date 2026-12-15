import Proofs.CoreArithmetic.ArtinGaloisNs3152CountSumMem402
import Proofs.ArtinGalois.ArtinGaloisNs3152ArtinGaloisEqPart11
import Proofs.MatrixLinear.CoreArithmeticNs3662ArtinGaloisEq

namespace Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs3152

open Module Polynomial IntermediateField
open scoped NNReal Classical

private theorem clear {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [MatrixLinearNs232 Ω F]
    {b : Valuation Ω ℝ≥0} (hC : LinearRecurrenceNs64) (core_arithmetic_ne_zero_lem_632 : CoeffStruct8 L b) (f a : F) :
    ∃ p : Polynomial Ω, mvpolyPolySuppDef_90 b p = 1 ∧ (∀ x : Place Ω F, x.suppSumProdDef 0 f → x.suppSumProdDef 0 (aeval f p * a)) ∧
      ∀ c, p.IsRoot c → ∃ x : Place Ω F, x.suppSumProdDef 0 f ∧ x.val f = c ∧ ¬x.suppSumProdDef 0 a := by
  have fin : {x : Place Ω F | x.suppSumProdDef 0 f ∧ ¬x.suppSumProdDef 0 a}.Finite := by
    by_cases ha : a = 0
    · simp [ha, Place.suppSumProdDef]
    · exact (hC.val_fld_6160 Ω F a ha).subset fun x h h0 => h.2 (Or.inr h0.ge)
  let q : Polynomial Ω := ∏ x ∈ fin.toFinset, (X - C (x.val f)) ^ (-x.nat_deg_exists_lem a).toNat
  have q0 : q ≠ 0 := Finset.prod_ne_zero_iff.2 fun x _ => pow_ne_zero _ (X_sub_C_ne_zero _)
  obtain ⟨k, hk⟩ := core_arithmetic_ne_zero_lem_632.core_arithmetic_le_of_exp_norm_lem q
  have matrixLinearDef_936 : mvpolyPolySuppDef_90 b q ≠ 0 := fun h => q0 ((core_arithmetic_ne_zero_lem_632.zero q).1 h)
  refine ⟨C (q.coeff k)⁻¹ * q, by rw [core_arithmetic_ne_zero_lem_632.mul, core_arithmetic_ne_zero_lem_632.const, map_inv₀, ← hk, inv_mul_cancel₀ matrixLinearDef_936], fun x hx => ?_,
    fun c hc => ?_⟩
  · have reg : ∀ p : Polynomial Ω, x.suppSumProdDef 0 (aeval f p) := fun p => by
      rw [aeval_eq_sum_range]
      exact x.sum_mem_lem_1008 hC.artinGaloisDef_482 _ _ _ fun n _ => by
        simpa [Algebra.smul_def] using x.matrix_linear_le_lem_176 hC.val_eq_lem_308 (x.artin_galois_eq_lem_1500 hC.val_fld_270 _) (x.artin_galois_prop_lem_1450 hC hx n)
    by_cases h : x.suppSumProdDef 0 a
    · simpa using x.matrix_linear_le_lem_176 hC.val_eq_lem_308 (reg (C (q.coeff k)⁻¹ * q)) h
    · obtain ⟨r, hr⟩ : (X - C (x.val f)) ^ (-x.nat_deg_exists_lem a).toNat ∣ C (q.coeff k)⁻¹ * q :=
        (Finset.dvd_prod_of_mem _ (fin.mem_toFinset.2 ⟨hx, h⟩)).mul_left _
      have h1 : ∀ n : ℕ, x.suppSumProdDef n ((f - algebraMap Ω F (x.val f)) ^ n) := fun n => by
        induction n with
        | zero => simpa using x.artin_galois_eq_lem_1500 hC.val_fld_270 1
        | succ n ih => simpa [pow_succ] using x.matrix_linear_le_lem_176 hC.val_eq_lem_308 ih (x.core_arithmetic_eq_lem_11278 hC hx)
      rw [hr, map_mul, map_pow, map_sub, aeval_X, aeval_C]
      exact x.sum_mem_lem_1812 (by omega) (x.matrix_linear_le_lem_176 hC.val_eq_lem_308 (x.matrix_linear_le_lem_176 hC.val_eq_lem_308 (h1 _) (reg r)) (Or.inr le_rfl))
  · have linear_recurrence_eq_lem_476 : q.coeff k ≠ 0 := fun h => matrixLinearDef_936 (by simp [hk, h])
    simp only [IsRoot.def, eval_mul, eval_C, mul_eq_zero, inv_eq_zero, linear_recurrence_eq_lem_476, false_or] at hc
    simp only [q, eval_prod, Finset.prod_eq_zero_iff, eval_pow, eval_sub, eval_X, eval_C] at hc
    obtain ⟨x, hx, h⟩ := hc
    exact ⟨x, (fin.mem_toFinset.1 hx).1, (sub_eq_zero.1 (pow_eq_zero_iff'.1 h).1).symm, (fin.mem_toFinset.1 hx).2⟩

theorem artin_galois_eq_lem_5202 : IsPolynomialRingsEqPred1038 := by
  intro hC hP hG hK hI L Ω F _ _ _ _ _ _ b S V hb hV f hf
  have k := hK L Ω F b S V hb hV
  have val_eq_of_prime_lem_22 := hI L Ω F b S V hb hV f hf
  have g : ∀ i, ArtinGaloisNs1820 b (V.v i) f := fun i => (hf _).2 ⟨i, rfl⟩
  have self : f ∈ V.A Ω f := ⟨fun _ h => h, fun i => ((k.matrix_linear_dvd_of_ideal_prime_lem i f).1 (g i)).1⟩
  have fib : ∀ l : L, {β : S.CoreArithmeticNs3758 | V.MatrixLinearNs2330 f β ∧ V.ev β f = l}.Finite := fun l => by
    refine (Set.finite_iUnion fun i => (hC.val_fld_6160 L (S.K i) _
      (sub_ne_zero.2 (((k.matrix_linear_dvd_of_ideal_prime_lem i f).1 (g i)).2 l))).image (Sigma.mk i)).subset ?_
    rintro ⟨i, P⟩ ⟨h1, rfl⟩
    have := (P.matrix_linear_iff_lem_570 (sub_ne_zero.2 (((k.matrix_linear_dvd_of_ideal_prime_lem i f).1 (g i)).2 _))).1 (P.core_arithmetic_eq_lem_11278 hC h1)
    exact Set.mem_iUnion.2 ⟨i, P, fun h => absurd (this.trans h.le) (by norm_num), rfl⟩
  refine ⟨g, ((hG L Ω F b hb _ f).2 (g S.pos.some)).2.2.1, ⟨{
      carrier := V.A Ω f
      mul_mem' ha hb := ⟨fun x hx => by simpa using x.matrix_linear_le_lem_176 hC.val_eq_lem_308 (ha.1 x hx) (hb.1 x hx),
        fun i => hV.core_arithmetic_le_lem_4136 (ha.2 i) (hb.2 i)⟩
      one_mem' := ⟨fun x _ => by simpa using x.artin_galois_eq_lem_1500 hC.val_fld_270 1, by simp⟩
      add_mem' ha hb := ⟨fun x hx => hC.artinGaloisDef_482 _ _ x 0 _ _ (ha.1 x hx) (hb.1 x hx),
        fun i => hV.core_arithmetic_le_lem_6336 (ha.2 i) (hb.2 i)⟩
      zero_mem' := ⟨fun _ _ => Or.inl rfl, by simp⟩
      neg_mem' ha := ⟨fun x hx => x.matrix_linear_eq_lem_9004 hC.val_eq_lem_308 (ha.1 x hx), by simpa using ha.2⟩ }, rfl⟩, self,
    fun c hc => ⟨fun x _ => x.artin_galois_eq_lem_1500 hC.val_fld_270 c, fun i => by rwa [hV.ext]⟩, fun a ha => (val_eq_of_prime_lem_22 a ha).1,
    fun a ha => (val_eq_of_prime_lem_22 a ha).2.1, fun a ha => (val_eq_of_prime_lem_22 a ha).2.2, fun β hβ a ha a' ha' => ?_, fun β hβ a ha a' ha' => ?_,
    fun β c l h => ?_, fun l => ⟨fib l, fun i => ?_⟩, fun β => (fib (V.ev β f)).subset fun β' h => ⟨h.2.1,
      (h.2.2 f self).symm⟩, fun β β' x h => ⟨fun h' => ⟨h.1, h'.1, fun a ha => hb.core_arithmetic_le_lem_3692 (h.2.2 a ha)
      (h'.2.2 a ha)⟩, fun h' => ⟨h'.2.1, h.2.1, fun a ha => h'.2.2 a ha ▸ h.2.2 a ha⟩⟩, clear hC (hP L Ω b hb) f⟩
  · unfold CoreArithmeticNs3360.ev
    rw [hV.zmod_le_lem_42 _ _ _ (ha.2 _) (ha'.2 _)]
    exact β.2.artin_galois_mem_lem_22 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816 ((val_eq_of_prime_lem_22 a ha).1 β hβ) ((val_eq_of_prime_lem_22 a' ha').1 β hβ)
  · unfold CoreArithmeticNs3360.ev
    rw [hV.zmod_le_lem_74 _ _ _ (ha.2 _) (ha'.2 _)]
    exact β.2.artin_galois_mem_lem_24 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816 ((val_eq_of_prime_lem_22 a ha).1 β hβ) ((val_eq_of_prime_lem_22 a' ha').1 β hβ)
  · unfold CoreArithmeticNs3360.ev
    rw [k.const _ c l h, β.2.val_iff_lem_102 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816]
  · have n := ((k.matrix_linear_dvd_of_ideal_prime_lem i f).1 (g i)).2
    obtain ⟨P, hP⟩ := matrix_linear_exists_lem_1142 (k := L) hC (a := (V.red i f - algebraMap L _ l)⁻¹) fun c hc =>
      n (c⁻¹ + l) (by rw [map_add, map_inv₀, ← hc, inv_inv, sub_add_cancel])
    have h1 : P.suppSumProdDef 1 (V.red i f - algebraMap L _ l) := Or.inr (by
      have := P.artin_galois_eq_lem_9850 hC.val_eq_lem_308 (sub_ne_zero.2 (n l))
      have : ¬0 ≤ P.nat_deg_exists_lem (V.red i f - algebraMap L _ l)⁻¹ := fun h => hP (Or.inr h)
      omega)
    have h2 : P.suppSumProdDef 0 (V.red i f) := by
      simpa using hC.artinGaloisDef_482 _ _ P 0 _ _ (P.sum_mem_lem_1812 (by norm_num) h1) (P.artin_galois_eq_lem_1500 hC.val_fld_270 l)
    have h3 := (P.matrix_linear_iff_lem_4 hC (P.sum_mem_lem_1812 (by norm_num) h1)).2 h1
    rw [P.artin_galois_mem_lem_14 hC h2 (P.artin_galois_eq_lem_1500 hC.val_fld_270 l), P.val_iff_lem_102 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816] at h3
    exact ⟨P, h2, sub_eq_zero.1 h3⟩

end Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs3152
