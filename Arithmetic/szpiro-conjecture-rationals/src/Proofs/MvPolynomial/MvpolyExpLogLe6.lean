import Proofs.General.LogCard2
import Proofs.MvPolynomial.MvpolyZmodPrime2
import Proofs.General.AuxLemmas627

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.AuxNs258
open aux_sym_4249 aux_sym_4249.AuxNs1028 MvPolynomial E E.AuxStruct286 E.AuxNs6906
open aux_sym_4249.AuxNs4096.AuxNs5507 (aux_decl_877)

theorem aux_lem_4866 {Q J : ℝ} {K : ℕ} (hQ : 2 ≤ Q) (hK : 0 < K) (h_step_31141 : K ≤ Q ^ 6) (aux_sym_5952 : Q ^ (200 * K) ≤ J) :
    ∃ t : ℝ, Q ^ 200 ≤ t ∧ t ^ K ≤ J ∧ Real.log J ≤ t := by
  have aux_sym_9284 : 0 < Q := by linarith
  have aux_sym_9461 : 0 < J := (pow_pos aux_sym_9284 _).trans_le aux_sym_5952
  have K0 : (0 : ℝ) < K := Nat.cast_pos.2 hK
  have hL : 200 * (K : ℝ) * Real.log Q ≤ Real.log J := by
    have := Real.log_le_log (pow_pos aux_sym_9284 _) aux_sym_5952
    rw [Real.log_pow] at this
    exact_mod_cast this
  obtain ⟨x, hx⟩ : ∃ x, Real.log J = K * (x + x) := ⟨Real.log J / K / 2, by field_simp; ring⟩
  have hQx : Q ^ 100 ≤ Real.exp x := by
    rw [← Real.exp_log (pow_pos aux_sym_9284 100), Real.exp_le_exp, Real.log_pow]
    push_cast
    refine le_of_mul_le_mul_left ?_ K0
    linarith
  refine ⟨Real.exp (x + x), ?_, ?_, ?_⟩
  · rw [Real.exp_add, show 200 = 100 + 100 from rfl, pow_add]
    exact mul_le_mul hQx hQx (pow_pos aux_sym_9284 _).le (Real.exp_pos _).le
  · rw [← Real.exp_nat_mul, ← hx, Real.exp_log aux_sym_9461]
  · have h₁ : 2 * (K : ℝ) ≤ Real.exp x :=
      calc 2 * (K : ℝ) ≤ Q * Q ^ 6 := mul_le_mul hQ h_step_31141 K0.le aux_sym_9284.le
        _ = Q ^ 7 := by ring
        _ ≤ Q ^ 100 := pow_le_pow_right₀ (by linarith) (by norm_num)
        _ ≤ _ := hQx
    have h₂ : x ≤ Real.exp x := (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp x)
    rw [hx, Real.exp_add]
    calc (K : ℝ) * (x + x) = 2 * K * x := by ring
      _ ≤ 2 * K * Real.exp x := mul_le_mul_of_nonneg_left h₂ (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right h₁ (Real.exp_pos _).le

theorem aux_le_lem_537 {n Q : ℕ} (hQ : 100 ≤ Q) (hn : n ≤ Q) : auxDef_13677 n ≤ Q ^ 6 := by
  have q : 100 * Q ≤ Q * Q := Nat.mul_le_mul_right Q hQ
  have hb : auxDef_12698 n ≤ 220 * (Q * Q) := by
    have h₁ : (108 * n + 72) * (n + 1) ≤ 109 * Q * (2 * Q) := Nat.mul_le_mul (by omega) (by omega)
    have h₂ : aux_sym_5687 2000 n ≤ 20 * Q := by unfold aux_sym_5687; omega
    have h₃ : 109 * Q * (2 * Q) = 218 * (Q * Q) := by ring
    unfold auxDef_12698
    omega
  have hc : auxDef_1777 n ≤ 230 * Q := by unfold auxDef_1777; omega
  have h₁ : auxDef_12698 n * auxDef_1777 n ≤ 50600 * (Q * Q * Q) := (Nat.mul_le_mul hb hc).trans_eq (by ring)
  have h₂ : Q * Q ≤ Q * Q * Q := Nat.le_mul_of_pos_right _ (by omega)
  have h₃ : 100 * 100 * 100 * (Q * Q * Q) ≤ Q ^ 6 :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul hQ hQ) hQ)).trans_eq (by ring)
  unfold auxDef_13677
  omega

theorem aux_le_lem_1165 {n a : ℕ} (h : n ≤ a) : auxDef_13677 n ≤ auxDef_13677 a := by
  unfold auxDef_13677 auxDef_1777 auxDef_12698 aux_sym_5687
  gcongr

theorem aux_lem_9012 (hL : finsetDef_199) {T : AuxNs4834} {s : AuxNs4096.AuxStruct286} {m a : ℕ} {J : ℝ}
    (hyp : AuxNs3967.AuxNs327 T s m) (hn : T.n ≤ a) (aux_sym_5952 : (aux_sym_4564 a m : ℝ) ≤ J) :
    AuxNs3967.zmodPrimeDef_9 T s m (aux_sym_4564 a m) J := by
  obtain ⟨aux_sym_1403⟩ := G.aux_sym_1987
  obtain ⟨A⟩ := aux_nonempty_lem_94 aux_sym_1403
  obtain ⟨d⟩ := aux_nonempty_lem_42 A
  obtain ⟨-, n0, hQ, h_step_46465⟩ := aux_le_lem_8539 hyp
  have mono := aux_le_lem_1165 hn
  have aux_sym_5336 : 0 < auxDef_13677 T.n := by unfold auxDef_13677; omega
  have low : (100 * m ^ 3) ^ (200 * auxDef_13677 T.n) ≤ aux_sym_4564 a m := Nat.pow_le_pow_right (by omega) (by omega)
  have aux_sym_8728 : 10 ^ 6 * (aux_sym_5687 2000 T.n + 1) ^ 3 ≤ (100 * m ^ 3) ^ 200 := by
    generalize 100 * m ^ 3 = Q at hQ h_step_46465
    have h₁ : aux_sym_5687 2000 T.n + 1 ≤ Q * Q := le_trans (by unfold aux_sym_5687; omega) (Nat.mul_le_mul_right Q hQ)
    calc 10 ^ 6 * (aux_sym_5687 2000 T.n + 1) ^ 3 ≤ Q ^ 3 * (Q * Q) ^ 3 :=
          Nat.mul_le_mul (le_trans (by norm_num) (Nat.pow_le_pow_left hQ 3)) (Nat.pow_le_pow_left h₁ 3)
      _ = Q ^ 9 := by ring
      _ ≤ Q ^ 200 := Nat.pow_le_pow_right (by omega) (by norm_num)
  obtain ⟨t, h_step_40429, hK, aux_sym_5417⟩ := aux_lem_4866 (Q := ((100 * m ^ 3 : ℕ) : ℝ)) (J := J)
    (by exact_mod_cast le_trans (by norm_num) hQ) aux_sym_5336
    ((Nat.cast_le.2 (aux_le_lem_537 hQ h_step_46465)).trans_eq (Nat.cast_pow _ _))
    ((Nat.cast_pow _ _).symm.trans_le ((Nat.cast_le.2 low).trans aux_sym_5952))
  have hT : 10 ^ 6 * ((aux_sym_5687 2000 T.n : ℝ) + 1) ^ 3 ≤ t := by
    refine le_trans ?_ h_step_40429
    rw [← Nat.cast_pow (100 * m ^ 3)]
    refine le_trans (le_of_eq ?_) (Nat.cast_le.2 aux_sym_8728)
    push_cast
    norm_num
  obtain ⟨s₁, s₂⟩ := aux_sym_7389.aux_sym_3056 aux_sym_8572 T.n _ _ _ _ J t (of_log_lem_38 hT hK aux_sym_5417) hQ h_step_46465 h_step_40429
  obtain ⟨S, num, aux_sym_7269, sizes⟩ := hL d (AuxNs5538.aux_lem_7009 d) T.n J t _ n0 hT hK aux_sym_5417 s₁ s₂
  exact aux_lem_11186 aux_sym_8572 aux_sym_7389 ⟨num, aux_sym_7269, hQ, n0, h_step_46465, h_step_40429, sizes⟩ hyp
    (Nat.pow_le_pow_right (by omega) (by omega))

open AuxNs3967 in
theorem aux_lem_31781 {T : AuxNs4834} {s : AuxNs4096.AuxStruct286} {m Q : ℕ} {J : ℝ} (hH : AuxNs327 T s m) (h_step_35628 : 0 ≤ J)
    (hF : zmodPrimeDef_9 T s m Q J) : zmodPrimeDef_3 T s m Q J := by
  have h_step_9421 := aux_sym_8188.aux_lem_27313 aux_sym_8188.aux_lem_24845
  have h_step_23767 := aux_lem_19554 h_step_9421 aux_lem_21708 aux_lem_1042 aux_lem_1814 aux_lem_25386 aux_lem_28000 aux_sym_8188.aux_lem_27814
  have hPl := aux_lem_14196 h_step_9421 h_step_23767 aux_lem_1814 aux_lem_1042 aux_lem_25386 aux_lem_28000 aux_sym_8188.aux_lem_27814 aux_sym_8188.aux_lem_18170
  have hR : sumDef_99 := aux_lem_11094 hPl aux_sym_8188.aux_lem_24845 aux_lem_1814 aux_lem_1042 aux_lem_25386 aux_sym_8188.aux_lem_10636 aux_sym_8188.aux_lem_17978 aux_lem_28000
    aux_sym_8188.aux_lem_27814 aux_sym_8188.aux_lem_18170
  have h_step_10213 : zmodPrimeDef_2 := aux_sym_8188.aux_lem_23769 aux_lem_33273 aux_sym_8572.aux_sym_4681 aux_lem_15011
  have hT := hH.wf
  intro M hM h_step_19980
  obtain ⟨q, hq, h_step_44009, aux_sym_5010, h_step_31961⟩ := hF M hM h_step_19980
  have h_step_15765 : 0 < J := aux_lem_14919 q J hq h_step_35628 aux_sym_5010
  refine ⟨q, hq, h_step_44009, aux_sym_5010, fun y e hV => ?_⟩
  obtain ⟨L, hL⟩ := h_step_31961 y e hV
  obtain ⟨p, hp, hp0, W, ζ, σ, E, h_step_3452, h_step_9502, hU, h_step_52631, h_step_11501, h_step_23599⟩ := hL
  refine ⟨p, hp, hp0, W, ζ, σ, E, h_step_3452, h_step_9502, hU, h_step_52631, h_step_11501, fun y' hy' => ?_⟩
  have h0 := aux_lem_24803 T _ J q y e p y' hT hV hy'
  have hrd := h_step_10213 T s m _ _ _ L hH (by positivity) le_rfl p W ζ σ E y' h0 (h_step_23599 y' hy')
  have aux_sym_4142 := aux_lem_3146 T _ J q y e hT h_step_15765 hV
  have hk : 1 ≤ T.k := hT.card.2.2
  intro r hr
  have h_step_39066 := hR T s m _ _ _ L hH (by positivity) (by have : 0 ≤ m ^ 3 := Nat.zero_le _; omega) r hr
  obtain ⟨-, -, -, h_step_29846, h_step_20840, hlen, aux_sym_7039⟩ := aux_sym_8188.aux_lem_27814 T hT T.k le_rfl r hr
  have hc : ∀ f ∈ r.pl, 0 ≤ aux_sym_5167.aux_sym_17 (y r.z f.ϖ) / J * f.g ∧ aux_sym_5167.aux_sym_17 (y r.z f.ϖ) / J * f.g ≤ T.k := by
    intro f hf
    have h_step_48525 := aux_sym_4142 r hr f hf
    have h2' := aux_sym_7039 f hf
    refine ⟨mul_nonneg h_step_48525.1 h2'.1, ?_⟩
    have := mul_le_mul h_step_48525.2 h2'.2.1 h2'.1 (by norm_num)
    linarith
  obtain ⟨aux_sym_9176, hC⟩ := aux_lem_16589 r.pl (fun f => aux_sym_5167.aux_sym_17 (y r.z f.ϖ) / J * f.g) T.k T.k hlen (Nat.cast_nonneg _) hc
  obtain ⟨hr1, aux_sym_4352⟩ := hrd r hr
  have ht := aux_lem_30685 r.pl (fun f => aux_sym_5167.aux_sym_17 (y r.z f.ϖ) / J * f.g)
    (fun f => AuxStruct315.rel (L.ev T true r.S) (L.ev T false f.P))
    (fun f => AuxStruct315.rel (L.ev T true r.S) (L.ev T true (.atom (.t r.z {f.ϖ} r.θ))))
    (fun f => AuxStruct315.rel (G.aux_sym_7206 s ζ E σ y' r.S) (G.aux_sym_7206 s ζ E σ y' f.P))
    (fun f => AuxStruct315.rel (G.aux_sym_7206 s ζ E σ y' r.S) (G.aux_sym_7206 s ζ E σ y' (.atom (.t r.z {f.ϖ} r.θ))))
    r.γ (AuxStruct315.rel (L.ev T true r.S) (L.ev T false (r.K T.o)))
    (AuxStruct315.rel (G.aux_sym_7206 s ζ E σ y' r.S) (G.aux_sym_7206 s ζ E σ y' (r.K T.o)))
    (14 * (m : ℝ) * ((35 * m ^ 3 : ℕ) : ℝ) * (1 / (1200 * (m : ℝ) ^ 6)) / s.N)
    (2 * (((35 * m ^ 3 : ℕ) : ℝ) * (1 / (1200 * (m : ℝ) ^ 6)))) (by positivity) (fun f hf => (hc f hf).1)
    hr1 aux_sym_4352 h_step_39066
  have he := aux_decl_862 T.k m _ r.γ s.N hk hH.k hH.aux_sym_1412 aux_sym_9176 hC h_step_29846 h_step_20840
  exact ht.trans (add_le_add le_rfl he)

open AuxNs3967 in
theorem aux_lem_25762 : auxDef_12365 := by
  intro hL T a hT hτ hι hn
  have hk : 1 ≤ T.k := hT.card.2.2
  have h_step_54209 : T.k + 1 ≤ 20 * T.k ^ 4 := (aux_lem_30490 T.k 1 (2 * T.k * 1) 1 1 hk rfl (by norm_num) le_rfl (by norm_num)).1
  obtain ⟨s, hsA, h_step_11817, hsN, h_step_29068, hs⟩ := zmod_prime_le_of_card_lem_2 T.dep T.n a (20 * T.k ^ 4) hT.ne hT.dep hι hn (by omega)
  obtain ⟨-, aux_sym_9143, h_step_5902, hmN⟩ := aux_lem_30490 T.k (aux_sym_5792.aux_decl_712 (a ^ 2) a (20 * T.k ^ 4)) (2 * T.k * aux_sym_5792.aux_decl_712 (a ^ 2) a (20 * T.k ^ 4)) s.A s.N hk rfl hsA hsN h_step_29068
  intro J aux_sym_5952 M hM h_step_19980
  have hJ1 : ((aux_sym_4564 a (2 * T.k * aux_sym_5792.aux_decl_712 (a ^ 2) a (20 * T.k ^ 4)) : ℕ) : ℝ) ≤ J := aux_sym_5952
  have h_step_35628 : 0 ≤ J := le_trans (Nat.cast_nonneg _) hJ1
  have h_step_24035 : aux_sym_5167.aux_sym_17 M ≤ ((2 * T.k * aux_sym_5792.aux_decl_712 (a ^ 2) a (20 * T.k ^ 4) : ℕ) : ℝ) * J :=
    h_step_19980.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast aux_sym_9143) h_step_35628)
  obtain ⟨q, hq, h_step_44009, aux_sym_5010, hy⟩ := aux_lem_31781 ⟨hT, hτ, aux_sym_9143, h_step_5902, h_step_11817, hsN, hmN⟩ h_step_35628
    (aux_lem_9012 hL ⟨hT, hτ, aux_sym_9143, h_step_5902, h_step_11817, hsN, hmN⟩ hn hJ1) M hM h_step_24035
  have h_step_15765 : 0 < J := aux_lem_14919 q J hq h_step_35628 aux_sym_5010
  refine ⟨q, hq, h_step_44009, aux_sym_5010, fun y e hV => ?_⟩
  obtain ⟨p, hp, hp0, W, ζ, σ, E, h_step_3452, h_step_9502, hU, h_step_52631, h_step_11501, hR⟩ := hy y e hV
  obtain ⟨h_step_47642, aux_sym_4271, hkp, h_step_42235⟩ :=
    aux_lem_21420 T.k (aux_sym_5792.aux_decl_712 (a ^ 2) a (20 * T.k ^ 4)) (2 * T.k * aux_sym_5792.aux_decl_712 (a ^ 2) a (20 * T.k ^ 4)) p s.N σ hk rfl h_step_29068 hsN h_step_52631 h_step_11501
  refine ⟨p, hp, s.N * σ, h_step_3452, hkp, h_step_47642, aux_sym_4271, fun y' hy' => ?_⟩
  obtain ⟨h_step_17229, h_step_38064⟩ := hs p W ζ σ E y' h_step_9502 hU h_step_42235 h_step_11501
  have h_step_47733 := hR y' hy'
  have aux_sym_4142 := aux_lem_3146 T _ J q y e hT h_step_15765 hV
  intro r hr
  obtain ⟨hS, hK, h_step_13535, h_step_29846, h_step_20840, hlen, aux_sym_7039⟩ := aux_sym_8188.aux_lem_27814 T hT (20 * T.k ^ 4) (by omega) r hr
  have hc : ∀ f ∈ r.pl, 0 ≤ aux_sym_5167.aux_sym_17 (y r.z f.ϖ) / J * f.g ∧ aux_sym_5167.aux_sym_17 (y r.z f.ϖ) / J * f.g ≤ 3 * T.k := by
    intro f hf
    have h_step_48525 := aux_sym_4142 r hr f hf
    have h2' := aux_sym_7039 f hf
    refine ⟨mul_nonneg h_step_48525.1 h2'.1, ?_⟩
    have := mul_le_mul h_step_48525.2 h2'.2.1 h2'.1 (by norm_num)
    have : (0 : ℝ) ≤ T.k := Nat.cast_nonneg _
    linarith
  obtain ⟨aux_sym_9176, hC⟩ := aux_lem_16589 r.pl (fun f => aux_sym_5167.aux_sym_17 (y r.z f.ϖ) / J * f.g) T.k (3 * T.k) hlen (by positivity) hc
  have h_step_1806 := aux_lem_18294 T.k (aux_sym_5792.aux_decl_712 (a ^ 2) a (20 * T.k ^ 4)) (2 * T.k * aux_sym_5792.aux_decl_712 (a ^ 2) a (20 * T.k ^ 4)) _ r.γ _ hk rfl h_step_17229 aux_sym_9176 hC h_step_29846 h_step_20840
  have h_step_23548 : 0 < G.zmodEvalDef s ζ E σ := by
    by_contra h
    push_neg at h
    have : (aux_sym_5792.aux_decl_712 (a ^ 2) a (20 * T.k ^ 4) : ℝ) * G.zmodEvalDef s ζ E σ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h
    linarith
  have h_step_41470 : aux_decl_877 r.S = 1 := rfl
  have ht := aux_sym_8188.aux_lem_24819 r.pl (fun f => aux_sym_5167.aux_sym_17 (y r.z f.ϖ) / J * f.g)
    (fun f => AuxStruct315.rel (G.aux_sym_7206 s ζ E σ y' r.S) (G.aux_sym_7206 s ζ E σ y' f.P))
    (fun f => AuxStruct315.rel (G.aux_sym_7206 s ζ E σ y' r.S) (G.aux_sym_7206 s ζ E σ y' (.atom (.t r.z {f.ϖ} r.θ))))
    (fun f => aux_sym_5167.aux_sym_8177 p T.dep (s.N * σ) y' r.S f.P)
    (fun f => aux_sym_5167.aux_sym_8177 p T.dep (s.N * σ) y' r.S (.atom (.t r.z {f.ϖ} r.θ)))
    r.γ (AuxStruct315.rel (G.aux_sym_7206 s ζ E σ y' r.S) (G.aux_sym_7206 s ζ E σ y' (r.K T.o)))
    (aux_sym_5167.aux_sym_8177 p T.dep (s.N * σ) y' r.S (r.K T.o)) (G.zmodEvalDef s ζ E σ) (1 / ((20 * T.k ^ 4 : ℕ) : ℝ))
    (1 / ((2 * T.k * aux_sym_5792.aux_decl_712 (a ^ 2) a (20 * T.k ^ 4) : ℕ) : ℝ)) h_step_23548 (by positivity) (fun f hf => (hc f hf).1)
    (h_step_38064 _ _ hS hK (by rw [h_step_41470]; omega))
    (fun f hf => ⟨h_step_38064 _ _ hS (aux_sym_7039 f hf).2.2.1 (by have := (aux_sym_7039 f hf).2.2.2.1; rw [h_step_41470]; omega),
      h_step_38064 _ _ hS (aux_sym_7039 f hf).2.2.2.2 (by rw [h_step_41470]; show 1 + 1 ≤ _; omega)⟩)
    (h_step_47733 r hr)
  exact ht.trans (add_le_add le_rfl h_step_1806)

end aux_sym_5167.AuxNs258
