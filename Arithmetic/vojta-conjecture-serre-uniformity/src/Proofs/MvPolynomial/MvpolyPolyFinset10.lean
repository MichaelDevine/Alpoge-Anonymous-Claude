module
public import Proofs.MvPolynomial.MvpolyPolyFinset9
public import Proofs.MvPolynomial.MvpolyFinsetCoeffEq2
public import Proofs.MvPolynomial.MvpolyFinsetCoeffEq7
public import Proofs.MvPolynomial.MvpolyFinsetEq2

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs105.AuxNs6835.AuxNs285.MvpolyPolyNs72
open Polynomial aux_sym_5167.V.aux_sym_7037
open aux_sym_5167.AuxNs2404.AuxNs3439.AuxNs302 (mvpolyCoeffSumDef_22 aux_lem_26199 aux_lem_16481)

variable {σ : Type}

def AuxNs302 (d b : ℕ) (F : (MvPolynomial σ ℤ)[X]) : Prop := F.natDegree ≤ d ∧ ∀ k, aux_sym_388 b (F.coeff k)

theorem of_mvpoly_lem_82 {b b' : ℕ} {P : MvPolynomial σ ℤ} (h : aux_sym_388 b P) (hb : b ≤ b') : aux_sym_388 b' P :=
  ⟨h.1.trans hb, h.2.trans (Nat.pow_le_pow_right (by norm_num) hb)⟩

theorem mvpoly_lem_95 (b : ℕ) : aux_sym_388 b (0 : MvPolynomial σ ℤ) := ⟨by simp, by simp⟩

theorem of_mvpoly_lem_242 {b : ℕ} {P Q : MvPolynomial σ ℤ} (hP : aux_sym_388 b P) (hQ : aux_sym_388 b Q) :
    aux_sym_388 (b + 1) (P + Q) := by
  refine ⟨(MvPolynomial.totalDegree_add P Q).trans (max_le (hP.1.trans (Nat.le_succ _)) (hQ.1.trans (Nat.le_succ _))),
    ?_⟩
  have h := aux_lem_16481 P Q
  have hP2 : mvpolyCoeffSumDef_22 P ≤ 2 ^ b := hP.2
  have h_step_21208 : mvpolyCoeffSumDef_22 Q ≤ 2 ^ b := hQ.2
  show mvpolyCoeffSumDef_22 (P + Q) ≤ 2 ^ (b + 1)
  rw [pow_succ]
  omega

theorem of_mvpoly_lem_354 {b : ℕ} {P : MvPolynomial σ ℤ} (hP : aux_sym_388 b P) : aux_sym_388 b (-P) := by
  refine ⟨by rw [MvPolynomial.totalDegree_neg]; exact hP.1, ?_⟩
  simpa [MvPolynomial.support_neg] using hP.2

theorem of_mvpoly_lem_8 {b : ℕ} {P Q : MvPolynomial σ ℤ} (hP : aux_sym_388 b P) (hQ : aux_sym_388 b Q) :
    aux_sym_388 (b + 1) (P - Q) := by
  rw [sub_eq_add_neg]
  exact of_mvpoly_lem_242 hP (of_mvpoly_lem_354 hQ)

theorem of_mvpoly_lem_243 {b b' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : aux_sym_388 b P) (hQ : aux_sym_388 b' Q) :
    aux_sym_388 (b + b') (P * Q) :=
  aux_sym_5167.AuxNs2404.AuxNs3439.AuxNs302.AuxNs5083.aux_lem_8754 aux_lem_26199 hP hQ

theorem card_sum_of_mvpoly_lem_5 {ι : Type} (s : Finset ι) {b : ℕ} (f : ι → MvPolynomial σ ℤ) (hf : ∀ i ∈ s, aux_sym_388 b (f i)) :
    aux_sym_388 (b + s.card) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using mvpoly_lem_95 b
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, ← add_assoc]
    have h1 := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have h2 := of_mvpoly_lem_82 (hf a (Finset.mem_insert_self a s)) (Nat.le_add_right b s.card)
    exact of_mvpoly_lem_242 h2 h1

theorem aux_lem_20031 {d d' b b' : ℕ} {F : (MvPolynomial σ ℤ)[X]} (h : AuxNs302 d b F) (hd : d ≤ d') (hb : b ≤ b') :
    AuxNs302 d' b' F := ⟨h.1.trans hd, fun k => of_mvpoly_lem_82 (h.2 k) hb⟩

theorem of_mvpoly_lem_200 {b : ℕ} {P : MvPolynomial σ ℤ} (hP : aux_sym_388 b P) : AuxNs302 0 b (C P) := by
  refine ⟨by simp, fun k => ?_⟩
  rw [coeff_C]
  split_ifs
  · exact hP
  · exact mvpoly_lem_95 b

theorem mvpoly_lem_165 (b : ℕ) : AuxNs302 1 b (X : (MvPolynomial σ ℤ)[X]) := by
  refine ⟨natDegree_X_le, fun k => ?_⟩
  rw [coeff_X]
  split_ifs
  · exact ⟨by simp, by simpa using Nat.one_le_two_pow⟩
  · exact mvpoly_lem_95 b

theorem of_mvpoly_lem_207 {d b : ℕ} {F G : (MvPolynomial σ ℤ)[X]} (hF : AuxNs302 d b F) (hG : AuxNs302 d b G) :
    AuxNs302 d (b + 1) (F + G) :=
  ⟨(natDegree_add_le F G).trans (max_le hF.1 hG.1), fun k => by rw [coeff_add]; exact of_mvpoly_lem_242 (hF.2 k) (hG.2 k)⟩

theorem of_mvpoly_lem_320 {d b : ℕ} {F : (MvPolynomial σ ℤ)[X]} (hF : AuxNs302 d b F) : AuxNs302 d b (-F) :=
  ⟨by rw [natDegree_neg]; exact hF.1, fun k => by rw [coeff_neg]; exact of_mvpoly_lem_354 (hF.2 k)⟩

theorem of_mvpoly_lem_55 {d b : ℕ} {F G : (MvPolynomial σ ℤ)[X]} (hF : AuxNs302 d b F) (hG : AuxNs302 d b G) :
    AuxNs302 d (b + 1) (F - G) := by
  rw [sub_eq_add_neg]
  exact of_mvpoly_lem_207 hF (of_mvpoly_lem_320 hG)

theorem card_sum_of_mvpoly_lem {ι : Type} (s : Finset ι) {d b : ℕ} (f : ι → (MvPolynomial σ ℤ)[X])
    (hf : ∀ i ∈ s, AuxNs302 d b (f i)) : AuxNs302 d (b + s.card) (∑ i ∈ s, f i) := by
  refine ⟨natDegree_sum_le_of_forall_le s f fun i hi => (hf i hi).1, fun k => ?_⟩
  rw [finsetSum_coeff]
  exact card_sum_of_mvpoly_lem_5 s _ fun i hi => (hf i hi).2 k

theorem of_mvpoly_lem_353 {d d' b b' : ℕ} {F G : (MvPolynomial σ ℤ)[X]} (hF : AuxNs302 d b F) (hG : AuxNs302 d' b' G) :
    AuxNs302 (d + d') (b + b' + (d + 1)) (F * G) := by
  refine ⟨natDegree_mul_le.trans (Nat.add_le_add hF.1 hG.1), fun k => ?_⟩
  rw [coeff_mul]
  have h : aux_sym_388 (b + b' + ((Finset.HasAntidiagonal.antidiagonal k).filter (fun x : ℕ × ℕ => x.1 ≤ d)).card)
      (∑ x ∈ (Finset.HasAntidiagonal.antidiagonal k).filter (fun x : ℕ × ℕ => x.1 ≤ d), F.coeff x.1 * G.coeff x.2) :=
    card_sum_of_mvpoly_lem_5 _ _ fun x _ => of_mvpoly_lem_243 (hF.2 _) (hG.2 _)
  have hsum : ∑ x ∈ Finset.HasAntidiagonal.antidiagonal k, F.coeff x.1 * G.coeff x.2 =
      ∑ x ∈ (Finset.HasAntidiagonal.antidiagonal k).filter (fun x : ℕ × ℕ => x.1 ≤ d), F.coeff x.1 * G.coeff x.2 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs with hx
    · rfl
    · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hF.1 (not_le.mp hx)), zero_mul]
  rw [hsum]
  refine of_mvpoly_lem_82 h (Nat.add_le_add_left ?_ _)
  calc ((Finset.HasAntidiagonal.antidiagonal k).filter (fun x : ℕ × ℕ => x.1 ≤ d)).card
      ≤ (Finset.range (d + 1)).card := by
        refine Finset.card_le_card_of_injOn Prod.fst (fun x hx => ?_) (fun x hx y hy hxy => ?_)
        · simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hx
          simp [Nat.lt_succ_of_le hx.2]
        · simp only [Finset.coe_filter, Finset.HasAntidiagonal.mem_antidiagonal, Set.mem_ofPred_eq] at hx hy
          ext
          · exact hxy
          · omega
    _ = d + 1 := Finset.card_range _

theorem of_mvpoly_lem_52 {d b : ℕ} {F : (MvPolynomial σ ℤ)[X]} (hF : AuxNs302 d b F) (k : ℕ) :
    AuxNs302 (k * d) (k * (b + (k + 1) * (d + 1))) (F ^ k) := by
  induction k with
  | zero =>
    simp only [zero_mul]
    refine ⟨by simp, fun j => ?_⟩
    rw [pow_zero, coeff_one]
    split_ifs
    · exact aux_sym_5167.AuxNs2404.AuxNs3439.AuxNs302.AuxNs5083.aux_sym_413
    · exact mvpoly_lem_95 0
  | succ k ih =>
    rw [pow_succ]
    refine aux_lem_20031 (of_mvpoly_lem_353 ih hF) (by ring_nf; omega) ?_
    nlinarith

theorem of_mvpoly_lem_257 {d b : ℕ} {F : (MvPolynomial σ ℤ)[X]} (hF : AuxNs302 d b F) :
    AuxNs302 d (b + d) (derivative F) := by
  refine ⟨(natDegree_derivative_le F).trans ((Nat.sub_le _ _).trans hF.1), fun k => ?_⟩
  rw [coeff_derivative]
  by_cases hk : k + 1 ≤ d
  · have h := hF.2 (k + 1)
    refine ⟨?_, ?_⟩
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [show ((k : MvPolynomial σ ℤ) + 1) = MvPolynomial.C ((k : ℤ) + 1) by simp,
        MvPolynomial.totalDegree_C]
      have := h.1
      omega
    · rw [show F.coeff (k + 1) * ((k : MvPolynomial σ ℤ) + 1) = ((k : ℤ) + 1) • F.coeff (k + 1) by
        rw [zsmul_eq_mul]; push_cast; ring]
      have h2 : mvpolyCoeffSumDef_22 (F.coeff (k + 1)) ≤ 2 ^ b := h.2
      show mvpolyCoeffSumDef_22 (((k : ℤ) + 1) • F.coeff (k + 1)) ≤ 2 ^ (b + d)
      have hs : mvpolyCoeffSumDef_22 (((k : ℤ) + 1) • F.coeff (k + 1)) ≤ (k + 1) * mvpolyCoeffSumDef_22 (F.coeff (k + 1)) := by
        unfold mvpolyCoeffSumDef_22
        rw [Finset.mul_sum]
        refine (Finset.sum_le_sum_of_subset_of_nonneg (MvPolynomial.support_smul) (fun _ _ _ => Nat.zero_le _)).trans
          (Finset.sum_le_sum fun a _ => ?_)
        rw [MvPolynomial.coeff_smul, smul_eq_mul, Int.natAbs_mul]
        exact Nat.mul_le_mul_right _ (by omega)
      have aux_sym_969 : k + 1 ≤ 2 ^ d := hk.trans (Nat.lt_two_pow_self).le
      calc _ ≤ (k + 1) * mvpolyCoeffSumDef_22 (F.coeff (k + 1)) := hs
        _ ≤ 2 ^ d * 2 ^ b := Nat.mul_le_mul aux_sym_969 h2
        _ = 2 ^ (b + d) := by rw [pow_add, mul_comm]
  · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hF.1 (by omega)), zero_mul]
    exact mvpoly_lem_95 _

theorem of_mvpoly_poly_lem_41 {g d D b : ℕ} {W F : (MvPolynomial σ ℤ)[X]} (hW : W.Monic) (hWs : AuxNs302 d g W)
    (hF : AuxNs302 D b F) : AuxNs302 d (b + (g + 1) * D + (D + 2)) (F %ₘ W) := by
  classical
  have hsplit : F %ₘ W = ∑ k ∈ Finset.range (D + 1), C (F.coeff k) * (X ^ k %ₘ W) := by
    conv_lhs => rw [F.as_sum_range' (D + 1) (Nat.lt_succ_of_le hF.1)]
    rw [← modByMonicHom_apply, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [modByMonicHom_apply, ← C_mul_X_pow_eq_monomial, ← smul_eq_C_mul, smul_modByMonic, smul_eq_C_mul]
  rw [hsplit]
  have h_step_12338 : ∀ k ∈ Finset.range (D + 1), AuxNs302 d (b + (g + 1) * D + 1) (C (F.coeff k) * (X ^ k %ₘ W)) := by
    intro k hk
    have hk' : k ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    refine ⟨?_, fun j => ?_⟩
    · refine natDegree_C_mul_le _ _ |>.trans ?_
      by_cases aux_sym_6200 : W = 1
      · subst aux_sym_6200; simp
      · exact (natDegree_modByMonic_le _ hW).trans hWs.1
    · rw [coeff_C_mul]
      have h1 := aux_sym_5167.V.aux_sym_7037.AuxNs32.aux_lem_19629 σ g k W hW (fun i => hWs.2 i) j
      refine of_mvpoly_lem_82 (of_mvpoly_lem_243 (hF.2 k) h1) ?_
      have : (g + 1) * k ≤ (g + 1) * D := Nat.mul_le_mul_left _ hk'
      omega
  have := card_sum_of_mvpoly_lem _ _ h_step_12338
  rw [Finset.card_range] at this
  exact aux_lem_20031 this le_rfl (by omega)

end aux_sym_5167.AuxNs105.AuxNs6835.AuxNs285.MvpolyPolyNs72
