import Proofs.General.AuxLemmas633
import Proofs.General.AuxLemmas17
import Proofs.General.AuxLemmas1001

namespace aux_sym_5167.AuxNs1710
def auxDef_5953 (m : ℕ) : ℕ := (100 * m ^ 3) ^ 12
def auxDef_7099 (c n E k : ℕ) : ℕ := (k + 1) * AuxNs6095.logDef_136 c n E ^ 2
def auxDef_5895 (a s n k : ℕ) : ℕ :=
  auxDef_7099 ((2 * s + 3) * a) n (AuxNs6095.auxDef_9770 s k) (aux_sym_6479.auxDef_11267 a s n k)
def auxDef_5098 (a s n k : ℕ) : ℕ := (auxDef_5953 (auxDef_5895 a s n k) + 1) * aux_sym_6479.auxDef_11267 a s n k
end aux_sym_5167.AuxNs1710

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10514.AuxNs3032
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial AuxNs6095 aux_sym_5167.E aux_sym_5167.E.AuxNs5223

variable [AuxNs32] {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ} {e : ℝ}

theorem of_card_lem_47 (span : aux_sym_2246) {J₀ Q : ℕ} (hι : Fintype.card ι ≤ k) (hκ : Fintype.card κ ≤ k)
    (hφ : Fintype.card φ ≤ k) (hn : 0 < n) (hnk : n ≤ k) (hL : AuxNs6177 ι κ φ n s k) (he : 0 ≤ e)
    (aux_sym_10411 : (2 * s + 8) * e ≤ auxDef_12410 k s) (aux_sym_4685 : (8 * (k : ℝ) ^ 4 + 2) ^ s * (32 * k ^ 4 + 1 + 1 / auxDef_12410 k s) ≤ AuxNs32.sz k)
    (hF : ∀ x : AuxStruct7 ι φ s k, (listDef_82 ι κ φ n s k x).AuxNs406 → (∀ l, (listDef_82 ι κ φ n s k x).τ l ≤ 1) →
      auxDef_7664 (listDef_82 ι κ φ n s k x) (auxDef_13487 e) e → primeDef_20 (listDef_82 ι κ φ n s k x) (auxDef_13487 e) e J₀ Q) :
    mvpolyPrimeLogDef_3 ι κ φ n s k (max J₀ ((Q + 1) * AuxNs32.sz k)) ((Q + 1) * AuxNs32.sz k) := by
  intro J pl w g τ γ M hJ' hτ aux_sym_7039 hM h_step_19980
  have h_step_35628 : (J₀ : ℝ) ≤ J := (Nat.cast_le.2 (le_max_left _ _)).trans hJ'
  have aux_sym_5952 : (((Q + 1) * AuxNs32.sz k : ℕ) : ℝ) ≤ J := (Nat.cast_le.2 (le_max_right _ _)).trans hJ'
  have hs := hL.le
  have aux_sym_6640 : 1 ≤ k := le_trans hn hnk
  obtain ⟨hk, hwf⟩ := aux_lem_30933 ι κ φ n s k hι hκ hφ hn hnk hL
  have h_step_44336 : 1 ≤ AuxNs32.sz k := le_trans aux_sym_6640 hk.le
  have h_step_15765 : (0 : ℝ) < J :=
    lt_of_lt_of_le (by exact_mod_cast Nat.mul_pos (Nat.succ_pos _) h_step_44336) aux_sym_5952
  obtain ⟨x, hA, hG, -⟩ := aux_lem_10575 ι φ s k hι hφ aux_sym_6640 hs g τ γ (fun j f => aux_sym_17 (w j f) / J) hτ
    (fun j hj => ⟨fun f => ⟨((aux_sym_7039 j hj).1 f).1, div_nonneg (Real.log_nonneg (le_max_left _ _)) h_step_15765.le, by
      rw [div_le_iff₀ h_step_15765]; linarith [((aux_sym_7039 j hj).1 f).2.2.2]⟩, (aux_sym_7039 j hj).2.2.1, (aux_sym_7039 j hj).2.2.2⟩)
  have hM' : aux_sym_17 M ≤ ((listDef_82 ι κ φ n s k x).k : ℝ) * J :=
    h_step_19980.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk.le) h_step_15765.le)
  obtain ⟨q, hq, h_step_44009, aux_sym_5010, aux_sym_3246⟩ := hF x (hwf x) (aux_lem_2356 ι κ φ n s k x aux_sym_6640) (aux_lem_27307 aux_sym_6640 he aux_sym_10411 x) J h_step_35628 M hM hM'
  refine ⟨q, hq, h_step_44009, aux_sym_5010, ?_⟩
  intro y ex ρ h_step_25185 hρ h_step_16510
  obtain ⟨p, hp, N, h_step_3452, hkp, h_step_47642, aux_sym_4271, h_step_52211⟩ := aux_sym_3246 _ _
    (aux_lem_29615 aux_lem_5042 ι κ φ n s k hι hκ hφ hn hnk hL Q J pl w g τ γ M q y ex ρ x aux_sym_5952 hτ
      (fun j hj => ⟨(aux_sym_7039 j hj).1, (aux_sym_7039 j hj).2.1⟩) h_step_44009 h_step_25185 (fun i => (hρ i).1) h_step_16510 hA)
  refine ⟨p, hp, h_step_3452, lt_trans hk hkp, ?_⟩
  intro z hz
  have hpq : ¬ (p : ℤ) ∣ q := fun h => h_step_3452 (Dvd.dvd.mul_right h M)
  obtain ⟨hrep, aux_sym_2075⟩ := aux_lem_13787 ι κ φ n s k pl w y ex ρ q p z hp.out hpq (fun i => (hρ i).2) h_step_16510 hz
  obtain ⟨len, aux_sym_8186, rules⟩ := h_step_52211 _ hrep
  exact of_mvpoly_prime_lem span hι hκ hφ hn hnk hL (fun c => ⟨(hρ c).1.1, aux_sym_2075 c⟩)
    (fun j _ f => by rw [totalDegree_X]; exact aux_sym_6640) hkp h_step_47642 aux_sym_4271 (fun _ _ => Int.ModEq.refl _) he aux_sym_10411 aux_sym_4685 aux_sym_8186
    (dq := fun i f => aux_sym_17 (w i f) / J) (fun _ _ => rfl) hG rules hA

end aux_sym_5167.aux_sym_10514.AuxNs3032

namespace aux_sym_5167.AuxNs1710
open AuxNs6095

section
open aux_sym_4249 aux_sym_4249.AuxNs1028 E E.AuxStruct286 E.AuxNs6720

theorem aux_lem_15614 (T : AuxNs4834) (aux_sym_5190 : T.V → ℝ) (s : AuxNs4096.AuxStruct286) (m : ℕ) (J : ℝ) (hyp : AuxNs3967.AuxNs327 T s m)
    (hl : ∀ r ∈ T.rules, 0 ≤ aux_sym_5190 r.z ∧ aux_sym_5190 r.z ≤ T.k) (aux_sym_5952 : auxDef_3990 T.n m ≤ J) :
    zmodPrimeDef_6 T aux_sym_5190 s m (auxDef_5953 m) J := by
  obtain ⟨aux_sym_1403⟩ := G.aux_sym_1987
  obtain ⟨A⟩ := aux_nonempty_lem_94 aux_sym_1403
  obtain ⟨d⟩ := aux_nonempty_lem_42 A
  obtain ⟨-, n0, hQ, h_step_46465⟩ := aux_le_lem_8539 hyp
  have aux_sym_8728 : 10 ^ 6 * (aux_sym_5687 2000 T.n + 1) ^ 3 ≤ (100 * m ^ 3) ^ 200 := by
    generalize 100 * m ^ 3 = Q at hQ h_step_46465
    have h₁ : aux_sym_5687 2000 T.n + 1 ≤ Q * Q := le_trans (by unfold aux_sym_5687; omega) (Nat.mul_le_mul_right Q hQ)
    calc 10 ^ 6 * (aux_sym_5687 2000 T.n + 1) ^ 3 ≤ Q ^ 3 * (Q * Q) ^ 3 :=
          Nat.mul_le_mul (le_trans (by norm_num) (Nat.pow_le_pow_left hQ 3)) (Nat.pow_le_pow_left h₁ 3)
      _ = Q ^ 9 := by ring
      _ ≤ Q ^ 200 := Nat.pow_le_pow_right (by omega) (by norm_num)
  obtain ⟨t, h_step_40429, hK, depth⟩ := aux_lem_24531 T.n (((100 * m ^ 3 : ℕ) : ℝ) ^ 200) J n0
    (one_le_pow₀ (by exact_mod_cast le_trans (by norm_num) hQ)) (le_of_eq_of_le (by
      simp only [auxDef_3990, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat]) aux_sym_5952)
  have hT : 10 ^ 6 * ((aux_sym_5687 2000 T.n : ℝ) + 1) ^ 3 ≤ t := by
    refine le_trans ?_ h_step_40429
    rw [← Nat.cast_pow (100 * m ^ 3)]
    refine le_trans (le_of_eq ?_) (Nat.cast_le.2 aux_sym_8728)
    push_cast
    norm_num
  obtain ⟨s₁, s₂⟩ := aux_sym_7389.aux_sym_3056 aux_sym_8572 T.n _ _ _ _ J t (of_log_lem_15 hT hK (log_le_lem_767 n0 hT hK depth)) hQ h_step_46465 h_step_40429
  obtain ⟨S, num, aux_sym_7269, sizes⟩ :=
    aux_lem_7558 @aux_lem_11345 d (AuxNs5538.aux_lem_7009 d) T.n J t _ n0 hT hK depth s₁ s₂
  exact aux_lem_2634 ⟨num, aux_sym_7269, hQ, n0, h_step_46465, h_step_40429, sizes⟩ hyp hl ((Nat.cast_nonneg _).trans aux_sym_5952) le_rfl
end

section
open aux_sym_4249 aux_sym_4249.AuxNs1028 E

theorem of_card_lem_37 (T : AuxNs4834) (aux_sym_5190 : T.V → ℝ) (c E : ℕ) (wf : T.AuxNs406) (hτ : ∀ l, T.τ l ≤ 1)
    (hc : Fintype.card T.ι ≤ c) (hE : 4 ≤ E) (sp : auxDef_7664 T aux_sym_5190 (1 / E)) :
    primeDef_20 T aux_sym_5190 (1 / E) (auxDef_3990 T.n (auxDef_7099 c T.n E T.k)) (auxDef_5953 (auxDef_7099 c T.n E T.k)) := by
  intro J aux_sym_5952 M hM h_step_19980
  obtain ⟨s, aux_sym_10768, h_step_6009, aux_sym_1581, sF, aux_sym_8186⟩ := aux_sym_5357 T.dep T.n c E wf.ne wf.dep hc hE
  have aux_sym_4995 : 4 ≤ logDef_136 c T.n E := by
    have pos : 0 < logDef_136 c T.n E := Nat.pos_of_ne_zero fun h => by
      rw [h, Nat.cast_zero, zero_mul] at sF
      exact absurd sF (by norm_num)
    exact Nat.le_of_dvd pos ((Dvd.intro _ rfl).mul_right _)
  unfold auxDef_7099 at aux_sym_5952 ⊢
  generalize logDef_136 c T.n E = F at *
  have aux_sym_6929 : (4 : ℝ) ≤ E := by exact_mod_cast hE
  have he : (0 : ℝ) ≤ 1 / E := by positivity
  have aux_sym_7719 : (1 : ℝ) / E ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) aux_sym_6929
  generalize (1 : ℝ) / E = e at *
  have aux_sym_5270 : (0 : ℝ) < T.k := Nat.cast_pos.2 wf.card.2.2
  have h_step_38146 : (4 : ℝ) ≤ F := by exact_mod_cast aux_sym_4995
  have hm : (((T.k + 1) * F ^ 2 : ℕ) : ℝ) = (T.k + 1) * F * F := by push_cast; ring
  have h_step_28570 : 4 * ((T.k : ℝ) + 1) ≤ (T.k + 1) * F := by nlinarith
  have AuxStruct153 : (F : ℝ) ≤ ((T.k + 1) * F ^ 2 : ℕ) := by rw [hm]; nlinarith
  have km : (T.k : ℝ) + 1 ≤ ((T.k + 1) * F ^ 2 : ℕ) := by rw [hm]; nlinarith
  have aux_sym_9461 : 0 ≤ J := (Nat.cast_nonneg _).trans aux_sym_5952
  obtain ⟨q, hq, h_step_44009, aux_sym_5010, hy⟩ :=
    aux_lem_15614 (auxDef_6030 e T) (fun v => (1 - e) * aux_sym_5190 v - e) s ((T.k + 1) * F ^ 2) J
    ⟨aux_lem_33377 wf he aux_sym_7719 sp, hτ, Nat.cast_le.1 ((le_add_of_nonneg_right zero_le_one).trans km), aux_sym_10768.trans AuxStruct153, h_step_6009, aux_sym_1581,
      sF.trans (mul_le_mul_of_nonneg_right AuxStruct153 s.aux_sym_2120.le)⟩
    (fun r' hr' => by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hr'
      exact aux_le_lem_252 he aux_sym_7719 (sp r hr).1 (sp r hr).2.1)
    aux_sym_5952 M hM (h_step_19980.trans (mul_le_mul_of_nonneg_right (by linarith) aux_sym_9461))
  refine ⟨q, hq, h_step_44009, aux_sym_5010, fun y a hV => ?_⟩
  obtain ⟨p, hp, hp0, W, ζ, σ, X, h_step_41104, ex, un, h_step_28114, h_step_43158, rules⟩ := hy y a (aux_lem_14030 hV)
  have σ1 : 1 ≤ σ := by linarith
  have aux_sym_3759 := s.aux_sym_2120
  have low : ((T.k : ℝ) + 1) * F ≤ s.N * σ :=
    calc ((T.k : ℝ) + 1) * F ≤ (T.k + 1) * F * (F * s.N) := le_mul_of_one_le_right (by positivity) sF
      _ = s.N * ((T.k + 1) * F * F) := by ring
      _ ≤ s.N * σ := mul_le_mul_of_nonneg_left (hm ▸ h_step_28114) aux_sym_3759.le
  have high : s.N * σ ≤ σ := mul_le_of_le_one_left (by linarith) aux_sym_1581
  refine ⟨p, hp, (1 - e) * (s.N * σ), h_step_41104, ?_, by nlinarith, ?_, fun y' hy' => ?_⟩
  · exact_mod_cast (km.trans h_step_28114).trans ((le_self_pow₀ σ1 (by norm_num)).trans h_step_43158)
  · exact (pow_le_pow_left₀ (mul_nonneg (by linarith) (by positivity)) (by nlinarith) 3).trans h_step_43158
  · have law := aux_sym_8186 p W ζ σ X y' T.k wf.card.2.2 ex un h_step_28114 h_step_43158
    refine ⟨_, law, aux_lem_4107 he aux_sym_7719 (by linarith) ?_ law.nonneg (rules y' hy')⟩
    rw [hm, mul_one_div, mul_one_div, div_le_div_iff₀ (by positivity) aux_sym_5270, ← mul_assoc, mul_comm (F : ℝ)]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
end

open aux_sym_10514 aux_sym_10514.AuxNs3032 in
theorem of_card_lem_34 (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s a k : ℕ) (hι : Fintype.card ι ≤ a)
    (hκ : Fintype.card κ ≤ a) (hφ : Fintype.card φ ≤ a) (ha : 0 < a) (hak : a ≤ k) (hn : 0 < n) (hnk : n ≤ k)
    (hs : s ≤ k) : E.mvpolyPrimeLogDef_3 ι κ φ n s k (max (auxDef_3990 n (auxDef_5895 a s n k)) (auxDef_5098 a s n k))
      (auxDef_5098 a s n k) := by
  letI := aux_sym_6479.auxDef_6303 a s n
  have hk : 1 ≤ k := hn.trans_le hnk
  have aux_sym_9646 : AuxNs6177 ι κ φ n s k :=
    aux_sym_6479.of_card_lem_35 hι hκ hφ ha hak hn hnk hs (E := (4 * s + 14) * ((2 * s + 3) * a * n) + 10 * (s + 2)) rfl
      le_rfl (min_le_left (aux_sym_9444.aux_sym_9927 (Fintype.card ι) n (aux_sym_3479 k s)) (aux_sym_5025 (Fintype.card ι) n (aux_sym_3479 k s)))
  have four : 4 ≤ auxDef_9770 s k := le_trans (by omega) (Nat.le_self_pow (by omega) (2 * k + 2))
  refine of_card_lem_47 (aux_sym_6479.aux_lem_19600 a s n aux_sym_9444.aux_lem_18834) (hι.trans hak)
    (hκ.trans hak) (hφ.trans hak) hn hnk aux_sym_9646
    (by positivity) (aux_le_lem_2767 hk hs) (aux_le_lem_2929 hk a s n)
    fun x wf hτ sp => of_card_lem_37 _ _ ((2 * s + 3) * a) (auxDef_9770 s k) wf hτ ?_ four sp
  show Fintype.card (aux_sym_6157 ι κ φ s) ≤ _
  exact aux_sym_6479.card_le_lem_218 hι hκ hφ ha

end aux_sym_5167.AuxNs1710
