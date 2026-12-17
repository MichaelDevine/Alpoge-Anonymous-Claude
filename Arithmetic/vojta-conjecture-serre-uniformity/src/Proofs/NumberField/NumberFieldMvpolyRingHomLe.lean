import Proofs.NumberField.NumberFieldMvpolyPrime
import Proofs.WittVector.WittNumberFieldMvpoly9
import Proofs.MvPolynomial.MvpolyPrimeLogLe

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxStruct12
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField aux_sym_10514
open aux_sym_4249.AuxNs4096 (aux_sym_7815 finrankSubmoduleDef_10)
open aux_sym_349

private theorem aux_le_lem_7951 {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : 0 ≤ aux_sym_4393 x :=
  div_nonneg (Real.log_nonneg (le_max_left _ _)) (Nat.cast_nonneg _)

private theorem mvpoly_le_lem_341 {ι R S : Type} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (P : MvPolynomial ι R) : (MvPolynomial.map f P).totalDegree ≤ P.totalDegree :=
  Finset.sup_mono (support_map_subset _ _)

theorem aux_lem_21142 (hT : numberFieldFinrankLogDef_28) (h1 : AuxNs5972) (h_step_17385 : AuxNs5497) (h1f : AuxNs4403) (h2 : AuxNs4345)
    (h_step_12823 : cardDef_119) (h_step_31623 : cardSumDef_12) (h_step_256 : primeProdDef_3) (h_step_42554 : AuxNs1878) (h_step_8106 : AuxNs5318) (h_step_11541 : logDef_131)
    (hτ1 : E.AuxNs5223.auxDef_1757) (aux_sym_9255 : auxDef_4213) (aux_sym_8119 : AuxNs4549) (hV : AuxNs2163) (hR : AuxNs3585) :
    auxDef_8451 := by
  intro B hM F _ _ ι κ _ _ n s k J hι hκ hn hnk hs aux_sym_5952 pl w g τ γ M hτ aux_sym_7039 aux_sym_7333 h_step_19980
  have aux_sym_6640 : 1 ≤ k := le_trans hn hnk
  have hU : Fintype.card Unit ≤ k := by simpa using aux_sym_6640
  obtain ⟨hk, hwf⟩ := h_step_12823 ι κ Unit n s k hι hκ hU hn hnk hs
  have h_step_44336 : 1 ≤ aux_sym_5464 k := le_trans aux_sym_6640 hk.le
  have h_step_9736 : ((E.aux_decl_628 B k : ℕ) : ℝ) ≤ J := le_trans ((hT F).2.2.1 _) aux_sym_5952
  have h_step_15765 : (0 : ℝ) < J := lt_of_lt_of_le (by
    exact_mod_cast (show 0 < E.aux_decl_628 B k from Nat.mul_pos (Nat.succ_pos _) h_step_44336)) h_step_9736
  obtain ⟨x, hA, hG, -⟩ := h_step_31623 ι Unit s k hι hU aux_sym_6640 hs (fun j _ => g j) τ γ (fun j _ => aux_sym_4393 (w j) / J) hτ
    (fun j hj => ⟨fun _ => ⟨(aux_sym_7039 j hj).1, div_nonneg (aux_le_lem_7951 _) h_step_15765.le, by rw [div_le_iff₀ h_step_15765]; linarith [(aux_sym_7039 j hj).2.2.1]⟩,
      (aux_sym_7039 j hj).2.2.2.1, by simpa using (aux_sym_7039 j hj).2.2.2.2⟩)
  have h_step_50523 : B (aux_sym_5464 k) ≤ E.aux_decl_628 B k := le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_right _ h_step_44336)
  have h_step_35628 : auxDef_26 (B (listDef_82 ι κ Unit n s k x).k) F ≤ J := le_trans ((hT F).2.1 _ _ h_step_50523) aux_sym_5952
  have hM' : aux_sym_4393 M ≤ ((listDef_82 ι κ Unit n s k x).k : ℝ) * J :=
    h_step_19980.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk.le) h_step_15765.le)
  obtain ⟨q, hq, h_step_43330, aux_sym_3246⟩ := hM F _ J (hwf x) (aux_sym_9255 ι κ n s k x) (hτ1 ι κ Unit n s k x aux_sym_6640) h_step_35628 M aux_sym_7333 hM'
  refine ⟨q, hq, h_step_43330, ?_⟩
  intro y e ρ h_step_25185 hρ h_step_16510
  obtain ⟨p, hp, σ, N, hpq, h_step_32357, hkp, h_step_47642, aux_sym_4271, h_step_52211⟩ := aux_sym_3246 _ _
    (hV aux_sym_8119 h_step_11541 F ι κ n s k hι hκ hn hnk hs (B (aux_sym_5464 k)) J pl w g τ γ M q y e ρ x h_step_9736 hτ
      (fun j hj => ⟨(aux_sym_7039 j hj).1, (aux_sym_7039 j hj).2.1, (aux_sym_7039 j hj).2.2.1⟩) h_step_25185 (fun i => (hρ i).1) h_step_16510 hA)
  refine ⟨p, hp, σ, hpq, h_step_32357, lt_trans hk hkp, ?_⟩
  intro z hz
  obtain ⟨hrep, aux_sym_5102⟩ := hR F ι κ n s k p σ q pl y e ρ z hq hpq (fun i => (hρ i).2) hz
  exact h_step_8106 h1 h_step_17385 h1f h2 h_step_256 h_step_42554 h_step_11541 ι κ n s k hι hκ hn hnk hs p z (fun c => MvPolynomial.map σ (ρ c)) pl g τ γ x N
    (fun v l => aux_sym_4393 (mvpolyEvalDef_50 (s := s) (k := k) n y ρ pl v l) / J) (fun i _ => aux_sym_4393 (w i) / J)
    (fun c => ⟨(mvpoly_le_lem_341 σ (ρ c)).trans (hρ c).1.1, aux_sym_5102 c⟩) hkp h_step_47642 aux_sym_4271
    (fun i => by show aux_sym_4393 (y (pl i)) / J = aux_sym_4393 (w i) / J; rw [h_step_16510 i i.2]) hG (h_step_52211 _ hrep) hA

end aux_sym_5167.aux_sym_10058.AuxStruct12
