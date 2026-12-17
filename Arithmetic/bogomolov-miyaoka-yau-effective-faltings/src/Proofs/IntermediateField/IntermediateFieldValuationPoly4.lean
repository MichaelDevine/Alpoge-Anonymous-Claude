import Proofs.Valuation.ValuationAlgHomSubringEq2
import Proofs.IntermediateField.IntermediateFieldValuationPoly14
import Proofs.Submodule.SubmoduleLocalRingAlgHomEqZero2

namespace aux_sym_5167.AuxNs6291.AuxNs6813

open Module Polynomial IntermediateField
open scoped NNReal Classical

private theorem clear {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [AuxNs699 Ω F]
    {b : Valuation Ω ℝ≥0} (hC : AuxNs2638) (aux_sym_8905 : ValuationPolyMatrixStruct L b) (f a : F) :
    ∃ p : Polynomial Ω, aux_sym_10007 b p = 1 ∧ (∀ x : aux_sym_9762 Ω F, x.aux_decl_218 0 f → x.aux_decl_218 0 (aeval f p * a)) ∧
      ∀ c, p.IsRoot c → ∃ x : aux_sym_9762 Ω F, x.aux_decl_218 0 f ∧ x.val f = c ∧ ¬x.aux_decl_218 0 a := by
  have fin : {x : aux_sym_9762 Ω F | x.aux_decl_218 0 f ∧ ¬x.aux_decl_218 0 a}.Finite := by
    by_cases ha : a = 0
    · simp [ha, aux_sym_9762.aux_decl_218]
    · exact (hC.fld_2726 Ω F a ha).subset fun x h h0 => h.2 (Or.inr h0.ge)
  let q : Polynomial Ω := ∏ x ∈ fin.toFinset, (X - C (x.val f)) ^ (-x.aux_sym_61 a).toNat
  have q0 : q ≠ 0 := Finset.prod_ne_zero_iff.2 fun x _ => pow_ne_zero _ (X_sub_C_ne_zero _)
  obtain ⟨k, hk⟩ := aux_sym_8905.aux_sym_6565 q
  have aux_sym_6713 : aux_sym_10007 b q ≠ 0 := fun h => q0 ((aux_sym_8905.zero q).1 h)
  refine ⟨C (q.coeff k)⁻¹ * q, by rw [aux_sym_8905.mul, aux_sym_8905.const, map_inv₀, ← hk, inv_mul_cancel₀ aux_sym_6713], fun x hx => ?_,
    fun c hc => ?_⟩
  · have reg : ∀ p : Polynomial Ω, x.aux_decl_218 0 (aeval f p) := fun p => by
      rw [aeval_eq_sum_range]
      exact x.sum_mem_of_finset_lem_38 hC.aux_sym_3120 _ _ _ fun n _ => by
        simpa [Algebra.smul_def] using x.aux_sym_1014 hC.aux_sym_7194 (x.aux_sym_1816 hC.fld_124 _) (x.aux_lem_14900 hC hx n)
    by_cases h : x.aux_decl_218 0 a
    · simpa using x.aux_sym_1014 hC.aux_sym_7194 (reg (C (q.coeff k)⁻¹ * q)) h
    · obtain ⟨r, hr⟩ : (X - C (x.val f)) ^ (-x.aux_sym_61 a).toNat ∣ C (q.coeff k)⁻¹ * q :=
        (Finset.dvd_prod_of_mem _ (fin.mem_toFinset.2 ⟨hx, h⟩)).mul_left _
      have h1 : ∀ n : ℕ, x.aux_decl_218 n ((f - algebraMap Ω F (x.val f)) ^ n) := fun n => by
        induction n with
        | zero => simpa using x.aux_sym_1816 hC.fld_124 1
        | succ n ih => simpa [pow_succ] using x.aux_sym_1014 hC.aux_sym_7194 ih (x.alg_hom_lem_99 hC hx)
      rw [hr, map_mul, map_pow, map_sub, aeval_X, aeval_C]
      exact x.aux_lem_27824 (by omega) (x.aux_sym_1014 hC.aux_sym_7194 (x.aux_sym_1014 hC.aux_sym_7194 (h1 _) (reg r)) (Or.inr le_rfl))
  · have aux_sym_5270 : q.coeff k ≠ 0 := fun h => aux_sym_6713 (by simp [hk, h])
    simp only [IsRoot.def, eval_mul, eval_C, mul_eq_zero, inv_eq_zero, aux_sym_5270, false_or] at hc
    simp only [q, eval_prod, Finset.prod_eq_zero_iff, eval_pow, eval_sub, eval_X, eval_C] at hc
    obtain ⟨x, hx, h⟩ := hc
    exact ⟨x, (fin.mem_toFinset.1 hx).1, (sub_eq_zero.1 (pow_eq_zero_iff'.1 h).1).symm, (fin.mem_toFinset.1 hx).2⟩

theorem aux_lem_16778 : auxDef_8947 := by
  intro hC hP hG hK hI L Ω F _ _ _ _ _ _ b S V hb hV f hf
  have k := hK L Ω F b S V hb hV
  have aux_sym_6253 := hI L Ω F b S V hb hV f hf
  have g : ∀ i, AuxNs4021 b (V.v i) f := fun i => (hf _).2 ⟨i, rfl⟩
  have self : f ∈ V.A Ω f := ⟨fun _ h => h, fun i => ((k.aux_sym_3533 i f).1 (g i)).1⟩
  have fib : ∀ l : L, {β : S.aux_sym_10325 | V.aux_sym_8954 f β ∧ V.ev β f = l}.Finite := fun l => by
    refine (Set.finite_iUnion fun i => (hC.fld_2726 L (S.K i) _
      (sub_ne_zero.2 (((k.aux_sym_3533 i f).1 (g i)).2 l))).image (Sigma.mk i)).subset ?_
    rintro ⟨i, P⟩ ⟨h1, rfl⟩
    have := (P.aux_iff_lem_967 (sub_ne_zero.2 (((k.aux_sym_3533 i f).1 (g i)).2 _))).1 (P.alg_hom_lem_99 hC h1)
    exact Set.mem_iUnion.2 ⟨i, P, fun h => absurd (this.trans h.le) (by norm_num), rfl⟩
  refine ⟨g, ((hG L Ω F b hb _ f).2 (g S.pos.some)).2.2.1, ⟨{
      carrier := V.A Ω f
      mul_mem' ha hb := ⟨fun x hx => by simpa using x.aux_sym_1014 hC.aux_sym_7194 (ha.1 x hx) (hb.1 x hx),
        fun i => hV.aux_le_lem_6363 (ha.2 i) (hb.2 i)⟩
      one_mem' := ⟨fun x _ => by simpa using x.aux_sym_1816 hC.fld_124 1, by simp⟩
      add_mem' ha hb := ⟨fun x hx => hC.aux_sym_3120 _ _ x 0 _ _ (ha.1 x hx) (hb.1 x hx),
        fun i => hV.aux_le_lem_9934 (ha.2 i) (hb.2 i)⟩
      zero_mem' := ⟨fun _ _ => Or.inl rfl, by simp⟩
      neg_mem' ha := ⟨fun x hx => x.aux_sym_7075 hC.aux_sym_7194 (ha.1 x hx), by simpa using ha.2⟩ }, rfl⟩, self,
    fun c hc => ⟨fun x _ => x.aux_sym_1816 hC.fld_124 c, fun i => by rwa [hV.ext]⟩, fun a ha => (aux_sym_6253 a ha).1,
    fun a ha => (aux_sym_6253 a ha).2.1, fun a ha => (aux_sym_6253 a ha).2.2, fun β hβ a ha a' ha' => ?_, fun β hβ a ha a' ha' => ?_,
    fun β c l h => ?_, fun l => ⟨fib l, fun i => ?_⟩, fun β => (fib (V.ev β f)).subset fun β' h => ⟨h.2.1,
      (h.2.2 f self).symm⟩, fun β β' x h => ⟨fun h' => ⟨h.1, h'.1, fun a ha => hb.aux_eq_lem_8815 (h.2.2 a ha)
      (h'.2.2 a ha)⟩, fun h' => ⟨h'.2.1, h.2.1, fun a ha => h'.2.2 a ha ▸ h.2.2 a ha⟩⟩, clear hC (hP L Ω b hb) f⟩
  · unfold AuxStruct285.ev
    rw [hV.aux_sym_3771 _ _ _ (ha.2 _) (ha'.2 _)]
    exact β.2.aux_lem_530 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926 ((aux_sym_6253 a ha).1 β hβ) ((aux_sym_6253 a' ha').1 β hβ)
  · unfold AuxStruct285.ev
    rw [hV.aux_sym_6601 _ _ _ (ha.2 _) (ha'.2 _)]
    exact β.2.aux_lem_585 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926 ((aux_sym_6253 a ha).1 β hβ) ((aux_sym_6253 a' ha').1 β hβ)
  · unfold AuxStruct285.ev
    rw [k.const _ c l h, β.2.alg_hom_eq_lem_71 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926]
  · have n := ((k.aux_sym_3533 i f).1 (g i)).2
    obtain ⟨P, hP⟩ := aux_lem_24872 (k := L) hC (a := (V.red i f - algebraMap L _ l)⁻¹) fun c hc =>
      n (c⁻¹ + l) (by rw [map_add, map_inv₀, ← hc, inv_inv, sub_add_cancel])
    have h1 : P.aux_decl_218 1 (V.red i f - algebraMap L _ l) := Or.inr (by
      have := P.aux_eq_lem_15486 hC.aux_sym_7194 (sub_ne_zero.2 (n l))
      have : ¬0 ≤ P.aux_sym_61 (V.red i f - algebraMap L _ l)⁻¹ := fun h => hP (Or.inr h)
      omega)
    have h2 : P.aux_decl_218 0 (V.red i f) := by
      simpa using hC.aux_sym_3120 _ _ P 0 _ _ (P.aux_lem_27824 (by norm_num) h1) (P.aux_sym_1816 hC.fld_124 l)
    have h3 := (P.aux_iff_lem_8 hC (P.aux_lem_27824 (by norm_num) h1)).2 h1
    rw [P.aux_lem_432 hC h2 (P.aux_sym_1816 hC.fld_124 l), P.alg_hom_eq_lem_71 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926] at h3
    exact ⟨P, h2, sub_eq_zero.1 h3⟩

end aux_sym_5167.AuxNs6291.AuxNs6813
