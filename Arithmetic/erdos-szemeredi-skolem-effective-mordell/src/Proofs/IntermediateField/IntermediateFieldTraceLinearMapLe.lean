module
public import Proofs.IntermediateField.IntermediateFieldTraceLinearMapEq
public import Proofs.IntermediateField.IntermediateFieldValuationAlgHomLe3
public import Proofs.IntermediateField.IntermediateFieldValuationDerivationEq32
public import Proofs.IntermediateField.IntermediateFieldDerivationMatrixEq13
public import Proofs.IntermediateField.IntermediateFieldDerivationPolyLe3
public import Proofs.IntermediateField.IntermediateFieldAlgHomPrimeEq

@[expose] public section

noncomputable section

open aux_sym_6463.V IntermediateField
open scoped WithZero

namespace AuxNs4718

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [aux_sym_6047 k F]

theorem exp_le_of_prime_lem (p : ℕ) [Fact p.Prime] [CharP F p] {w : F} (hw : auxDef_12956 k w)
    (Q : aux_sym_360 k F) {h : F} {M : ℕ} (hM : 2 ≤ M)
    (hh : Q.1 (h * aux_sym_1376 k Q.u w) ≤ WithZero.exp (M : ℤ)) :
    Q.1 (primeDef_79 p w h * aux_sym_1376 k Q.u w) ≤ WithZero.exp ((M : ℤ) - 1) := by
  have hd : aux_sym_1376 k Q.u w ≠ 0 := (aux_iff_lem_1412 (aux_lem_28459 Q)).1 hw
  have hp := (Fact.out : p.Prime).two_le
  by_cases h0 : h = 0
  · have : primeDef_79 p w h = 0 := by
      have e := aux_eq_lem_5280 p hw 0 0
      rw [add_zero] at e
      rw [h0]
      linear_combination -e
    rw [this, zero_mul, map_zero]
    exact zero_le
  by_cases hc : primeDef_79 p w h = 0
  · rw [hc, zero_mul, map_zero]
    exact zero_le
  have key := aux_le_lem_10112 p hw Q h0 hc
  rw [auxDef_1521] at key
  rw [Q.aux_eq_lem_12141 (mul_ne_zero h0 hd), Q.aux_lem_136 h0 hd] at hh
  rw [Q.aux_eq_lem_12141 (mul_ne_zero hc hd), Q.aux_lem_136 hc hd, WithZero.exp_le_exp]
  rw [WithZero.exp_le_exp] at hh
  have hp0 : (0 : ℤ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have e1 : (-(M : ℤ)) / p ≤ (Q.aux_sym_61 h + Q.aux_sym_61 (aux_sym_1376 k Q.u w)) / p := Int.ediv_le_ediv hp0 (by omega)
  have e2 : -((M : ℤ) - 1) ≤ (-(M : ℤ)) / p := by
    rw [Int.le_ediv_iff_mul_le hp0]
    have : (2 : ℤ) ≤ M := by exact_mod_cast hM
    have : (2 : ℤ) ≤ p := by exact_mod_cast hp
    nlinarith
  omega

section auxDef_3405

variable {x : F} [aux_sym_6047 k k⟮x⟯] {w : k⟮x⟯} (hwK : auxDef_12956 k w) (h_step_35565 : auxDef_12956 k (w : F))
  (b : aux_sym_360 k k⟮x⟯)

def intermediateFieldTraceLinearMapDef : F →ₗ[k] k where
  toFun h := ∑ Q ∈ ((aux_sym_328.aux_sym_378 (IntermediateField.val k⟮x⟯)).aux_lem_16053 b).toFinset,
      aux_sym_269 k (w : F) Q h - aux_sym_269 k w b (Algebra.trace k⟮x⟯ F h)
  map_add' h h' := by
    simp only [aux_eq_lem_8275 h_step_35565, Finset.sum_add_distrib, map_add, aux_eq_lem_8275 hwK]
    ring
  map_smul' a h := by
    rw [← algebraMap_smul k⟮x⟯ a h, map_smul, smul_eq_mul, aux_eq_lem_9274 hwK, algebraMap_smul,
      Algebra.smul_def]
    simp only [aux_eq_lem_9274 h_step_35565, ← Finset.mul_sum, RingHom.id_apply, smul_eq_mul]
    ring

theorem intermediate_field_trace_mem_lem (h : F) : intermediateFieldTraceLinearMapDef hwK h_step_35565 b h =
    ∑ Q ∈ ((aux_sym_328.aux_sym_378 (IntermediateField.val k⟮x⟯)).aux_lem_16053 b).toFinset,
      aux_sym_269 k (w : F) Q h - aux_sym_269 k w b (Algebra.trace k⟮x⟯ F h) := rfl

theorem eq_zero_of_intermediate_field_lem (hb : b.aux_sym_61 w = 1) {h : F}
    (hh : ∀ Q : aux_sym_360 k F, (aux_sym_328.aux_sym_378 (IntermediateField.val k⟮x⟯)).aux_sym_81 Q = b →
      Q.1 (h * aux_sym_1376 k Q.u (w : F)) ≤ 1) : intermediateFieldTraceLinearMapDef hwK h_step_35565 b h = 0 := by
  rw [intermediate_field_trace_mem_lem]
  rw [Finset.sum_eq_zero fun Q hQ => aux_eq_zero_lem_1551 h_step_35565 Q
    (hh Q ((aux_sym_328.aux_lem_16053 _ b).mem_toFinset.1 hQ)), zero_sub, neg_eq_zero]
  refine aux_eq_zero_lem_1551 hwK b ?_
  rw [map_mul]
  exact mul_le_one' (trace_le_of_intermediate_field_lem w hwK h_step_35565 b hb h hh)
    (aux_le_lem_2068 b ((b.aux_lem_29087 w).1 (by omega)))

theorem aux_eq_zero_lem_1606 (G : F) : intermediateFieldTraceLinearMapDef hwK h_step_35565 b (aux_sym_1376 k (w : F) G) = 0 := by
  rw [intermediate_field_trace_mem_lem]
  rw [Finset.sum_eq_zero fun Q _ => aux_eq_zero_lem_463 h_step_35565 Q G, trace_eq_lem_63 w hwK h_step_35565,
    aux_eq_zero_lem_463 hwK, sub_zero]

theorem aux_eq_zero_lem_2137 {f : F} (hf : f ≠ 0) :
    intermediateFieldTraceLinearMapDef hwK h_step_35565 b (aux_sym_1376 k (w : F) f / f) = 0 := by
  rw [intermediate_field_trace_mem_lem]
  have hN : Algebra.norm k⟮x⟯ f ≠ 0 := aux_ne_zero_lem_395 (aux_sym_328.aux_sym_378 (IntermediateField.val k⟮x⟯)) hf
  have aux_sym_6589 : b.aux_sym_61 (Algebra.norm k⟮x⟯ f) = _ := sum_eq_lem_151 (aux_sym_328.aux_sym_378 (IntermediateField.val k⟮x⟯)) b f
  rw [Finset.sum_congr rfl fun Q _ => aux_eq_lem_7321 h_step_35565 Q hf, trace_norm_lem w hwK h_step_35565 hf,
    aux_eq_lem_7321 hwK b hN, sub_eq_zero, aux_sym_6589]
  push_cast
  rfl

theorem eq_of_prime_lem_20 (p : ℕ) [Fact p.Prime] [CharP F p] (hx : auxDef_12956 k x) (h : F) :
    intermediateFieldTraceLinearMapDef hwK h_step_35565 b h = intermediateFieldTraceLinearMapDef hwK h_step_35565 b (primeDef_79 p (w : F) h) ^ p := by
  have : CharP k⟮x⟯ p := (algebraMap k⟮x⟯ F).charP (algebraMap k⟮x⟯ F).injective p
  have : CharP k p := (algebraMap k F).charP (algebraMap k F).injective p
  rw [intermediate_field_trace_mem_lem, intermediate_field_trace_mem_lem]
  rw [sub_pow_char, sum_pow_char, trace_eq_lem_74 p hx w hwK h_step_35565,
    aux_eq_lem_13127 p hwK]
  simp only [aux_eq_lem_13127 p h_step_35565]

theorem intermediate_field_exp_eq_zero_lem (hx : auxDef_12956 k x) (hb : b.aux_sym_61 w = 1) :
    ∀ (M : ℕ) (h : F), (∀ Q : aux_sym_360 k F, (aux_sym_328.aux_sym_378 (IntermediateField.val k⟮x⟯)).aux_sym_81 Q = b →
      Q.1 (h * aux_sym_1376 k Q.u (w : F)) ≤ WithZero.exp (M : ℤ)) → intermediateFieldTraceLinearMapDef hwK h_step_35565 b h = 0
  | 0, h, hh => eq_zero_of_intermediate_field_lem hwK h_step_35565 b hb fun Q hQ => by
      simpa using hh Q hQ
  | 1, h, hh => by
      have hS := fun Q => ((aux_sym_328.aux_sym_378 (IntermediateField.val k⟮x⟯)).aux_lem_16053 b).mem_toFinset (a := Q)
      obtain ⟨f, a, hf, hreg⟩ := alg_hom_sum_ne_zero_of_exp_lem h_step_35565
        ((aux_sym_328.aux_sym_378 (IntermediateField.val k⟮x⟯)).aux_lem_16053 b).toFinset (h := h) fun Q hQ => by
          simpa using hh Q ((hS Q).1 hQ)
      have := eq_zero_of_intermediate_field_lem hwK h_step_35565 b hb fun Q hQ => hreg Q ((hS Q).2 hQ)
      rw [map_sub, map_sum, sub_eq_zero] at this
      rw [this]
      refine Finset.sum_eq_zero fun Q hQ => ?_
      rw [← Algebra.smul_def, map_smul, aux_eq_zero_lem_2137 hwK h_step_35565 b (hf Q hQ), smul_zero]
  | M + 2, h, hh => by
      have hS := fun Q => ((aux_sym_328.aux_sym_378 (IntermediateField.val k⟮x⟯)).aux_lem_16053 b).mem_toFinset (a := Q)
      have e : ((M + 2 : ℕ) : ℤ) - 1 = ((M + 1 : ℕ) : ℤ) := by push_cast; ring
      by_cases hk : ((M + 2 - 1 : ℕ) : k) ≠ 0
      · obtain ⟨G, hG⟩ := exp_le_of_finset_lem_5 h_step_35565
          ((aux_sym_328.aux_sym_378 (IntermediateField.val k⟮x⟯)).aux_lem_16053 b).toFinset (M := M + 2) (by omega)
          hk fun Q hQ => hh Q ((hS Q).1 hQ)
        have := intermediate_field_exp_eq_zero_lem hx hb (M + 1) (h - aux_sym_1376 k (w : F) G)
          fun Q hQ => e ▸ hG Q ((hS Q).2 hQ)
        rwa [map_sub, aux_eq_zero_lem_1606, sub_zero] at this
      · push Not at hk
        have hp0 : ringChar k ≠ 0 := fun e0 => by
          have := (CharP.cast_eq_zero_iff k (ringChar k) (M + 2 - 1)).1 hk
          rw [e0, zero_dvd_iff] at this
          omega
        have hpp : (ringChar k).Prime := (CharP.char_is_prime_or_zero k _).resolve_right hp0
        have : Fact (ringChar k).Prime := ⟨hpp⟩
        have : CharP F (ringChar k) := charP_of_injective_algebraMap (algebraMap k F).injective _
        rw [eq_of_prime_lem_20 hwK h_step_35565 b (ringChar k) hx h,
          intermediate_field_exp_eq_zero_lem hx hb (M + 1) _ fun Q hQ =>
            e ▸ exp_le_of_prime_lem (ringChar k) h_step_35565 Q (M := M + 2) (by omega) (hh Q hQ),
          zero_pow hpp.ne_zero]

end auxDef_3405

theorem intermediate_field_trace_eq_lem_2 {x : F} (hx : auxDef_12956 k x)
    [aux_sym_6047 k k⟮x⟯] (w : k⟮x⟯) (hwK : auxDef_12956 k w) (h_step_35565 : auxDef_12956 k (w : F)) (b : aux_sym_360 k k⟮x⟯)
    (hb : b.aux_sym_61 w = 1) (h : F) :
    ∑ᶠ (Q : aux_sym_360 k F) (_ : (aux_sym_328.aux_sym_378 (IntermediateField.val k⟮x⟯)).aux_sym_81 Q = b),
      aux_sym_269 k (w : F) Q h = aux_sym_269 k w b (Algebra.trace k⟮x⟯ F h) := by
  rw [sum_eq_lem_379 (aux_sym_328.aux_sym_378 (IntermediateField.val k⟮x⟯)) b fun Q => aux_sym_269 k (w : F) Q h]
  obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ Q ∈ ((aux_sym_328.aux_sym_378 (IntermediateField.val k⟮x⟯)).aux_lem_16053 b).toFinset,
      Q.1 (h * aux_sym_1376 k Q.u (w : F)) ≤ WithZero.exp (M : ℤ) := by
    refine ⟨((aux_sym_328.aux_sym_378 (IntermediateField.val k⟮x⟯)).aux_lem_16053 b).toFinset.sup
      fun Q => (-Q.aux_sym_61 (h * aux_sym_1376 k Q.u (w : F))).toNat, fun Q hQ => ?_⟩
    by_cases h0 : h * aux_sym_1376 k Q.u (w : F) = 0
    · rw [h0, map_zero]
      exact zero_le
    rw [Q.aux_eq_lem_12141 h0, WithZero.exp_le_exp]
    have h1 := Finset.le_sup (f := fun Q : aux_sym_360 k F => (-Q.aux_sym_61 (h * aux_sym_1376 k Q.u (w : F))).toNat) hQ
    have h2 := Int.self_le_toNat (-Q.aux_sym_61 (h * aux_sym_1376 k Q.u (w : F)))
    omega
  have := intermediate_field_exp_eq_zero_lem hwK h_step_35565 b hx hb M h fun Q hQ =>
    hM Q (((aux_sym_328.aux_sym_378 (IntermediateField.val k⟮x⟯)).aux_lem_16053 b).mem_toFinset.2 hQ)
  rwa [intermediate_field_trace_mem_lem, sub_eq_zero] at this

end AuxNs4718
