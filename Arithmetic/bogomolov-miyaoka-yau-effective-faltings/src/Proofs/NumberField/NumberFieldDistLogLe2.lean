import Proofs.General.AuxLemmas933
import Proofs.General.CardLe3
import Proofs.General.AuxLemmas511

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 NumberField aux_sym_349
open aux_sym_5167.E (auxDef_263 AuxNs6477 aux_sym_10349 auxDef_1178)
open aux_sym_5167.E.AuxStruct286 (aux_sym_387)
open aux_sym_5167.G (aux_sym_788 AuxStruct196)

namespace AuxNs6711

variable {A : AuxStruct6} {q : Nat.Primes}

theorem dist_nnreal_le_lem_17 (m : ℕ) (y y' : A.M.F) :
    dist ((A.aux_sym_68 q).aux_sym_344 ((m : ℝ≥0) • y)) ((A.aux_sym_68 q).aux_sym_344 ((m : ℝ≥0) • y')) ≤ m * dist y y' := by
  refine ((A.aux_sym_68 q).dist_nnreal_eq_zero_lem _ _).1.trans ?_
  rw [aux_sym_6440.eq_of_nnreal_lem_268, aux_sym_6440.eq_of_nnreal_lem_268, aux_sym_10020.dist_eq_of_nnreal_lem, NNReal.coe_natCast]
  exact mul_le_mul_of_nonneg_left (aux_sym_6440.dist_le_lem_184 (A.aux_sym_68 q).aux_sym_1852 y y') (Nat.cast_nonneg m)

theorem dist_nnreal_le_lem_21 (g : aux_sym_4202) (m : ℕ) (y : A.M.F) :
    dist (g • (A.aux_sym_68 q).aux_sym_344 ((m : ℝ≥0) • y)) ((A.aux_sym_68 q).aux_sym_344 ((m : ℝ≥0) • y)) ≤ m * dist (g • y) y := by
  have h : g • (A.aux_sym_68 q).aux_sym_344 ((m : ℝ≥0) • y) = (A.aux_sym_68 q).aux_sym_344 ((m : ℝ≥0) • (g • y)) :=
    (A.aux_eq_lem_8588 q g ((m : ℝ≥0) • y) y ((A.aux_sym_68 q).aux_sym_344 y)).1.symm.trans
      (congrArg (A.aux_sym_68 q).aux_sym_344 (A.toAuxStruct53.eq_of_nnreal_lem_290 g (m : ℝ≥0) y))
  rw [h]
  exact dist_nnreal_le_lem_17 m (g • y) y

end AuxNs6711

open AuxNs6711 in
theorem aux_lem_30393 : auxDef_10519 := by
  intro aux_sym_9492 aux_sym_5956 aux_sym_9045 aux_sym_7655 aux_sym_4745 aux_sym_4086 aux_sym_6576 A n ι _ _ K dep τ hK hS R q m hG
  have h_step_45265 := aux_sym_9492 K dep τ hK hS
  have h_step_28269 := aux_sym_5956 K dep τ hK hS
  have hloc : ∀ α, Loc (R.Z α) := R.aux_sym_662.1
  have h_step_34892 : ∀ α, K.aux_sym_10236 ≤ aux_decl_53 K dep τ α := fun α => (h_step_45265.size α).2
  have aux_sym_9871 : K.S.AuxStruct302 R.Z ((10 : ℕ) * K.π) :=
    ((aux_sym_7655 K hK).2 R.Z (aux_decl_53 K dep τ) R.aux_sym_662 h_step_45265.card.1).1 h_step_34892 10 (by norm_num)
  have hc : (1 : ℕ) + 1 ≤ K.Q ^ 59 := by
    have h := hK.aux_le_lem_7539 (i := 0) (j := 59) (by norm_num)
    rw [pow_zero, mul_one] at h
    linarith
  have h_step_12285 : 1 ≤ K.aux_sym_5656 60 := hK.aux_le_lem_8983 le_rfl
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  refine ⟨?_, ?_, ?_⟩
  ·
    have hL := aux_sym_6576 K dep τ hK hS q R.Z ((A.aux_sym_68 q).aux_sym_344 ((m : ℝ≥0) • R.yp)) (((q : ℕ) : ℤ) ^ m)
      (K.π / (K.Q : ℝ) ^ 20) (m * K.aux_sym_5656 59) hloc (div_nonneg hK.aux_sym_10912.1.le (hK.aux_lt_lem_883 20).le)
      (mul_nonneg hm (hK.aux_lt_lem_457 59).le) hG.step
    have hB := (aux_sym_4086 R.Z ((A.aux_sym_68 q).aux_sym_344 ((m : ℝ≥0) • R.yp)) hloc).2.2.2 _ _ _ (R.aux_sym_283 q m) hL
    have h5 := aux_sym_4745 K hK R.Z (K.aux_sym_6674 _) (aux_decl_275 K dep τ) (aux_sym_7430 K dep τ) R.y₀ R.yp (K.aux_sym_5656 60) (K.aux_sym_5656 60)
      100 100 1 1 aux_sym_9871 R.fld_1797 R.aux_sym_4476.2 (by norm_num) (by norm_num) hc
    have hdist : dist R.yp R.y₀ ≤ 7 / 10 * (K.Q : ℝ) ^ 2 * K.lam + (K.aux_sym_5656 60 + K.aux_sym_5656 60 + 1) := by
      rw [dist_comm]
      linarith [(abs_le.1 h5.1).2, h_step_28269.aux_sym_1207]
    have hd : dist ((A.aux_sym_68 q).aux_sym_344 ((m : ℝ≥0) • R.yp)) (R.aux_sym_283 q m) ≤
        m * (7 / 10 * (K.Q : ℝ) ^ 2 * K.lam + (K.aux_sym_5656 60 + K.aux_sym_5656 60 + 1)) :=
      (dist_nnreal_le_lem_17 m R.yp R.y₀).trans (mul_le_mul_of_nonneg_left hdist hm)
    have e1 : (K.Q : ℝ) ^ 15 * (m * K.aux_sym_5656 59) = m * K.aux_sym_5656 44 := by
      rw [mul_left_comm, hK.aux_eq_lem_9808 (a := 15) (i := 44) (j := 59) (by norm_num)]
    have h_step_21208 : 100 ≤ (K.Q : ℝ) ^ 2 := by
      have h := hK.aux_le_lem_2126 (i := 0) (j := 2) (by norm_num)
      rwa [pow_zero, mul_one] at h
    have hunit : K.aux_sym_5656 44 + 2 * (7 / 10 * (K.Q : ℝ) ^ 2 * K.lam + (K.aux_sym_5656 60 + K.aux_sym_5656 60 + 1)) ≤
        2 * (K.Q : ℝ) ^ 2 * K.lam := by
      have h_step_20334 : K.aux_sym_5656 44 ≤ K.lam :=
        (hK.aux_le_lem_9100 (i := 0) (j := 44) (by norm_num)).trans_eq aux_sym_190.AuxNs2514.aux_eq_lem_16061
      have h_step_14821 : K.aux_sym_5656 60 ≤ K.lam :=
        (hK.aux_le_lem_9100 (i := 0) (j := 60) (by norm_num)).trans_eq aux_sym_190.AuxNs2514.aux_eq_lem_16061
      have hQl : 100 * K.lam ≤ (K.Q : ℝ) ^ 2 * K.lam := mul_le_mul_of_nonneg_right h_step_21208 hK.aux_sym_9855.le
      linarith [hK.aux_le_lem_6335]
    have hp : (K.Q : ℝ) ^ 15 * (K.π / (K.Q : ℝ) ^ 20) ≤ K.π / 4 := by
      rw [hK.aux_lem_21413 K.π (a := 15) (i := 5) (j := 20) (by norm_num)]
      have h := hK.aux_le_lem_2126 (i := 0) (j := 5) (by norm_num)
      rw [pow_zero, mul_one] at h
      exact div_le_div_of_nonneg_left hK.aux_sym_10912.1.le (by norm_num) (by linarith)
    refine (aux_sym_4086 R.Z (R.aux_sym_283 q m) hloc).2.1 _ _ _ _ _ hB hp ?_
    rw [e1]
    have h_step_53620 := mul_le_mul_of_nonneg_left hunit hm
    nlinarith [hd, h_step_53620]
  ·
    intro g hoff
    have h_step_52002 : AuxNs6477 (R.Z ∘ Prod.map Sum.inl id) (K.aux_decl_311 (aux_decl_53 K dep τ ∘ Sum.inl)) 0 :=
      aux_sym_5167.E.aux_lem_24737.1 R.Z _ 0 R.aux_sym_662
        ⟨Prod.map Sum.inl id, Sum.inl_injective.prodMap Function.injective_id⟩
    have h_step_19310 : K.S.AuxStruct302 (R.Z ∘ Prod.map Sum.inl id) ((10 : ℕ) * K.π) :=
      ((aux_sym_7655 K hK).2 _ (aux_decl_53 K dep τ ∘ Sum.inl) h_step_52002 h_step_45265.card.2.1).1 (fun α => h_step_34892 _) 10
        (by norm_num)
    have aux_sym_3375 : aux_sym_7624 id (K.aux_sym_6674 (aux_sym_404 K dep)) (K.aux_sym_6674 (aux_sym_404 K dep)) :=
      ⟨⟨fun _ _ => rfl, Function.surjective_id⟩, fun _ _ => rfl⟩
    have h_step_18213 : aux_sym_10349 (auxDef_1178 g (R.Z ∘ Prod.map Sum.inl id)) (aux_sym_387 id (R.Z ∘ Prod.map Sum.inl id))
        ((1 : ℕ) * K.π) := by
      rw [Nat.cast_one, one_mul]
      exact hoff
    have h2 := (aux_sym_9045 K hK (R.Z ∘ Prod.map Sum.inl id) (K.aux_sym_6674 (aux_sym_404 K dep))).carry
      (R.Z ∘ Prod.map Sum.inl id) id (K.aux_sym_6674 (aux_sym_404 K dep)) g (aux_sym_10625 K dep τ) R.y₀ (K.aux_sym_5656 60) 99 1 1
      (fun α => hloc _) h_step_18213 aux_sym_3375 R.aux_sym_4390
    have h3 := aux_sym_4745 K hK (R.Z ∘ Prod.map Sum.inl id) (K.aux_sym_6674 (aux_sym_404 K dep)) (aux_sym_10625 K dep τ) (aux_sym_10625 K dep τ)
      (g • R.y₀) R.y₀ (K.aux_sym_5656 60) (K.aux_sym_5656 60) 99 100 1 1 h_step_19310 h2 R.aux_sym_4390 (by norm_num) (by norm_num) hc
    have hy : dist (g • R.y₀) R.y₀ ≤ 3 * K.aux_sym_5656 60 := by
      linarith [(abs_le.1 h3.1).2, h3.2.2.2.2]
    exact (dist_nnreal_le_lem_21 g m R.y₀).trans (mul_le_mul_of_nonneg_left hy hm)
  ·
    have h4 := aux_sym_4745 K hK R.Z (K.aux_sym_6674 _) (aux_decl_275 K dep τ) (aux_decl_275 K dep τ) R.y₀ R.y₀ (K.aux_sym_5656 60) (K.aux_sym_5656 60)
      100 100 1 1 aux_sym_9871 R.fld_1797 R.fld_1797 (by norm_num) (by norm_num) hc
    have hN : 0 ≤ aux_sym_2804 R.y₀.aux_sym_2728 := by
      have h := dist_nonneg (x := (A.aux_sym_68 q).aux_sym_344 R.y₀) (y := AuxNs423.o)
      rwa [aux_sym_9762.dist_eq_lem_21] at h
    have hlu : m * Real.log (q : ℕ) ≤ K.L := by linarith [hG.hi, hK.aux_sym_9445.1]
    unfold distLogDef AuxNs62.aux_sym_283
    rw [aux_sym_9762.dist_eq_lem_21, aux_sym_6440.eq_of_nnreal_lem_268, aux_eq_lem_14871, NNReal.coe_natCast]
    calc Real.log (q : ℕ) * (m * aux_sym_2804 R.y₀.aux_sym_2728) = (m * Real.log (q : ℕ)) * aux_sym_2804 R.y₀.aux_sym_2728 := by ring
      _ ≤ K.L * aux_sym_2804 R.y₀.aux_sym_2728 := mul_le_mul_of_nonneg_right hlu hN
      _ ≤ K.L * (aux_sym_1573 K.S (aux_decl_275 K dep τ) 0 + K.aux_sym_5656 60) :=
          mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 h4.2.2.1).2]) hK.aux_sym_9473.le
      _ = K.L * aux_sym_1573 K.S (aux_decl_275 K dep τ) 0 + K.aux_sym_5656 73 * K.J := by rw [mul_add, aux_sym_190.AuxNs2514.aux_eq_lem_15160]
      _ ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J := by
          have h_step_8553 : K.aux_sym_5656 73 ≤ K.lam :=
            (hK.aux_le_lem_9100 (i := 0) (j := 73) (by norm_num)).trans_eq aux_sym_190.AuxNs2514.aux_eq_lem_16061
          have h_step_21241 := hK.aux_le_lem_2126 (i := 0) (j := 8) (by norm_num)
          rw [pow_zero, mul_one] at h_step_21241
          have h_step_17263 : K.aux_sym_5656 73 * K.J ≤ (K.Q : ℝ) ^ 8 * K.lam / 2 * K.J :=
            mul_le_mul_of_nonneg_right (by nlinarith [hK.aux_sym_9855]) hK.aux_lt_lem_956.le
          linarith [h_step_28269.all]

end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
