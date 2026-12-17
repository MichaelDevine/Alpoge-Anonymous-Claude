import Proofs.General.LogNnrealCardDefs
import Proofs.General.CardLe6

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxStruct286
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_5167.E.aux_sym_96 aux_sym_5167.E.AuxNs124
open aux_sym_5167.G (aux_sym_788 AuxStruct196)
open aux_sym_4249.AuxNs4096 (aux_sym_7815)
open aux_sym_4249.AuxNs4096.AuxNs5507 (aux_decl_877)

private theorem aux_le_lem_3889 (A : aux_sym_279) (q : Nat.Primes) (S T : A.M.Sub Unit) :
    0 ≤ AuxStruct315.rel S T ∧ AuxStruct315.rel S T ≤ 1 := by
  have hm := (A.pl q).aux_sym_1852
  refine ⟨sub_nonneg.2 (AuxStruct315.strict.monotone inf_le_left), ?_⟩
  exact (sub_le_self _ (aux_sym_6440.aux_sym_10201 _)).trans ((aux_sym_6440.aux_sym_630 _).trans_eq hm)

private theorem aux_le_lem_2336 (A : aux_sym_279) (q : Nat.Primes) (T : A.M.Sub Unit) :
    aux_sym_2804 (aux_sym_6440.aux_sym_294 T).aux_sym_2728 ≤ 1 := by
  have hm := (A.pl q).aux_sym_1852
  have h₁ := aux_sym_6440.aux_le_lem_2853 hm (aux_sym_6440.aux_sym_294 T)
  have h₂ : aux_sym_2804 (aux_sym_6440.aux_sym_294 T) ^ 2 ≤ 1 := (aux_sym_6440.aux_eq_lem_10643 T).trans_le ((aux_sym_6440.aux_sym_630 T).trans_eq hm)
  exact h₁.trans ((sq_le_one_iff₀ (aux_sym_6881 _)).1 h₂)

private theorem aux_le_lem_3970 {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} {K : aux_sym_190 d n} (hK : K.AuxNs2514) :
    4 + 2 * (K.aux_sym_5656 3 * K.J) + 2 * (K.aux_sym_5656 10 * K.J) + K.aux_sym_5656 10 * K.J +
      K.J * (2 * K.aux_sym_5656 60 + 1 + 2 * K.aux_sym_5656 10) + 2 * K.aux_sym_5656 4 * K.J ≤ K.aux_sym_5656 2 * K.J := by
  have aux_sym_5952 := hK.aux_le_lem_4201
  have h_step_14821 := hK.aux_le_lem_8983 (i := 60) (by norm_num)
  have a₁ := hK.aux_le_lem_760 (i := 2) (j := 3) (by norm_num)
  have a₂ := hK.aux_le_lem_760 (i := 3) (j := 4) (by norm_num)
  have a₃ := hK.aux_le_lem_760 (i := 4) (j := 10) (by norm_num)
  have a₄ := hK.aux_le_lem_760 (i := 10) (j := 60) (by norm_num)
  have hsum : 2 * K.aux_sym_5656 3 + 2 * K.aux_sym_5656 4 + 5 * K.aux_sym_5656 10 + 7 * K.aux_sym_5656 60 ≤ K.aux_sym_5656 2 := by
    linarith [hK.aux_lt_lem_457 60]
  have hJ' := mul_le_mul_of_nonneg_right hsum (zero_le_one.trans aux_sym_5952)
  have aux_sym_8200 := mul_nonneg (sub_nonneg.2 h_step_14821) (zero_le_one.trans aux_sym_5952)
  nlinarith

theorem aux_lem_16390 : auxDef_8650 := by
  intro aux_sym_8572 aux_sym_9492 aux_sym_9045 aux_sym_3173 aux_sym_7849 aux_sym_4745 aux_sym_2436 aux_sym_10065 aux_sym_1044 corner
  intro A d n ι _ _ K dep τ a hK hS V
  intro z ω γ x x' hz h_step_2240 hω h_step_41287 hx hx' aux_sym_2965 h_step_4763 h_step_26491
  obtain ⟨p, h_step_38339, h_step_36475, h_step_52017⟩ := h_step_2240
  have h_step_35628 : 0 ≤ K.J := hK.aux_lt_lem_956.le
  obtain ⟨y', h_step_33741, hsub⟩ := corner a hK hS V (fun β => ω (G.aux_sym_788.aux_sym_73 β)) (fun β => hω _)
  have h_step_19796 : aux_decl_877 x ≤ K.Q := le_trans (Nat.le_add_right _ _) aux_sym_2965
  have h_step_37016 : aux_decl_877 x' ≤ K.Q := le_trans (Nat.le_add_left _ _) aux_sym_2965
  have h_step_18403 := (aux_sym_10065 a hK hS V x hx h_step_19796).1
  have h_step_49586 := (aux_sym_10065 a hK hS V x' hx' h_step_37016).1
  have hrep := (V.rep 0 (fun β => ω (G.aux_sym_788.aux_sym_73 β)) (fun β => ⟨by simp, hω _⟩)).2.1
  have h_step_2527 := aux_sym_9045 K hK (AuxStruct196 dep)
  have h_step_47770 := h_step_2527.mono a.F _ _ _ (K.aux_sym_5656 50) _ 10 _ (K.Q ^ 10) hrep (hK.aux_le_lem_9100 (by norm_num : 50 ≤ 60))
    (by norm_num) (hK.aux_le_lem_971 10)
  have h_step_45986 := h_step_36475 _ h_step_47770
  have h_step_47537 : ∀ T, AuxNs3026 d a.q a.Λ T + K.J * aux_sym_6129 (aux_sym_6440.aux_sym_294 T).aux_sym_2728 (V.x 0 fun β => ω (G.aux_sym_788.aux_sym_73 β)).aux_sym_2728 -
      K.aux_sym_5656 10 * K.J ≤ AuxNs3026 d a.q p T := by
    intro T
    have hΛ := (aux_sym_8572.exact.aux_sym_9222 A d a.q a.Λ a.aux_sym_10069).1 T 1
    have hp := (aux_sym_8572.exact.aux_sym_9222 A d a.q p h_step_38339).1 T 1
    simp only [logDef_120, one_smul, NNReal.coe_one, one_mul] at hΛ hp
    have hb := h_step_45986.2 (aux_sym_6440.aux_sym_294 T)
    have hn := mul_le_mul_of_nonneg_left (aux_le_lem_2336 A a.q T)
      (mul_nonneg (hK.aux_lt_lem_457 10).le h_step_35628)
    linarith
  have heU : ∀ T, T = x.eval V.val ⊔ x'.eval V.val ∨ T = x.eval V.val ⊓ x'.eval V.val →
      AuxNs3026 d a.q p T ≤ K.J * aux_sym_6129 (aux_sym_6440.aux_sym_294 T).aux_sym_2728 (V.x 0 fun β => ω (G.aux_sym_788.aux_sym_73 β)).aux_sym_2728 + K.aux_sym_5656 3 * K.J := by
    rintro T (rfl | rfl)
    · exact aux_sym_1044 a hK hS V ω p (x ⊔ x') hω h_step_38339 h_step_36475 ⟨hx, hx'⟩ aux_sym_2965
    · exact aux_sym_1044 a hK hS V ω p (x ⊓ x') hω h_step_38339 h_step_36475 ⟨hx, hx'⟩ aux_sym_2965
  have h_step_7586 := h_step_52017 z hz h_step_41287
  have hgx : dist (a.mv z • V.x 0 fun β => ω (G.aux_sym_788.aux_sym_73 β)) (V.x 0 fun β => ω (G.aux_sym_788.aux_sym_73 β)) ≤
      2 * K.aux_sym_5656 60 + 1 := by
    have h₁ := h_step_2527.mv a.F _ _ _ _ _ (a.mv z) a.aux_sym_662.1 hrep
    have h₂ := h_step_2527.off _ (G.aux_sym_53 dep z a.F) _ _ _ 99 _ (a.fld_1858 z hz) h₁
    have h₃ : K.aux_sym_8586 a.F (G.wt dep 0 fun β => ω (G.aux_sym_788.aux_sym_73 β)) (a.mv z • V.x 0 fun β => ω (G.aux_sym_788.aux_sym_73 β))
        (K.aux_sym_5656 60) 99 1 := by
      have := (aux_sym_3173 K a.F z 0 (fun β => ω (G.aux_sym_788.aux_sym_73 β)) 1 _ _ 99 1 fun β => Or.inl (by simp)).1
        (by rwa [one_smul])
      rwa [one_smul] at this
    have aux_sym_9871 := (aux_sym_7849 K hK a.F a.F a.aux_sym_10777 1 a.aux_sym_662 (fun α => (a.size α).2)
      (aux_sym_9492 K dep τ hK hS).card.2.2).2.1
    have hc : 1 + 1 ≤ K.Q ^ 59 := by
      have h_step_40367 := hK.aux_le_lem_7539 (i := 0) (j := 59) (by norm_num)
      rw [pow_zero, mul_one] at h_step_40367
      omega
    have hd := aux_sym_4745 K hK a.F _ _ _ _ _ _ 99 100 1 1 aux_sym_9871 h₃ hrep (by norm_num) (by norm_num) hc
    rw [hd.2.2.2.2, sub_zero] at hd
    linarith [(abs_le.1 hd.1).2]
  have h_step_21305 := (V.aux_sym_3054 0 (fun β => ω (G.aux_sym_788.aux_sym_73 β)) γ).2
  have h_step_50155 : (x.eval V.val ⊔ x'.eval V.val) ⊓
      (V.x 0 fun β => ω (G.aux_sym_788.aux_sym_73 β)).step ((V.aux_sym_5807 0 (fun β => ω (G.aux_sym_788.aux_sym_73 β)) γ : ℤ) : ℝ) ≤ x'.eval V.val := by
    have e : V.val ⟨0, 0, fun β => ω (G.aux_sym_788.aux_sym_73 β), γ⟩ =
        (V.x 0 fun β => ω (G.aux_sym_788.aux_sym_73 β)).step ((V.aux_sym_5807 0 (fun β => ω (G.aux_sym_788.aux_sym_73 β)) γ : ℤ) : ℝ) := by
      simp only [AuxNs97.AuxNs3819.val, a.aux_sym_4690]
      exact A.act.one Unit _
    rw [← e]
    exact h_step_26491
  have hIB := aux_sym_2436 d K.J ((V.aux_sym_5807 0 (fun β => ω (G.aux_sym_788.aux_sym_73 β)) γ : ℤ) : ℝ) (K.aux_sym_5656 3 * K.J)
    (K.aux_sym_5656 10 * K.J) (K.aux_sym_5656 10 * K.J) a.q a.Λ p (a.mv z) (V.x 0 fun β => ω (G.aux_sym_788.aux_sym_73 β)) y'
    (x.eval V.val) (x'.eval V.val) h_step_18403 h_step_49586 h_step_38339 h_step_35628 h_step_50155 (hsub _ h_step_4763) heU h_step_47537 h_step_7586
  obtain ⟨hr0, hr1⟩ := aux_le_lem_3889 A a.q (x.eval V.val) (x'.eval V.val)
  have h_step_20187 : a.auxDef_140 0 (x'.eval V.val) = AuxNs3026 d a.q a.Λ (x'.eval V.val) := by
    simp [AuxNs97.auxDef_140, a.aux_sym_4690]
  have h_step_37133 : a.auxDef_140 z (x.eval V.val) = AuxNs3026 d a.q (a.mv z • a.Λ) (x.eval V.val) := rfl
  have hA : K.J * ((V.aux_sym_5807 0 (fun β => ω (G.aux_sym_788.aux_sym_73 β)) γ : ℤ) : ℝ) * AuxStruct315.rel (x.eval V.val) (x'.eval V.val) ≤
      γ * K.sig * K.J * AuxStruct315.rel (x.eval V.val) (x'.eval V.val) + 2 * K.aux_sym_5656 4 * K.J := by
    have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_step_21305 h_step_35628) hr0
    have h₂ := mul_le_of_le_one_right (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
      (hK.aux_lt_lem_457 4).le) h_step_35628) hr1
    nlinarith
  have hB := mul_le_mul_of_nonneg_left
    (add_le_add hgx (mul_le_mul_of_nonneg_left h_step_33741 (by norm_num : (0 : ℝ) ≤ 2))) h_step_35628
  have hE := aux_le_lem_3970 hK
  rw [h_step_20187, h_step_37133]
  linarith

end aux_sym_5167.E.AuxStruct286
