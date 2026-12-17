import Proofs.NumberField.NumberFieldMvpolyFinrank81
import Proofs.NumberField.NumberFieldMvpolyLogEq3
import Proofs.NumberField.NumberFieldMvpolySubmodule3
import Proofs.WittVector.WittNumberFieldMvpoly7
import Proofs.NumberField.NumberFieldMvpolySubmoduleMem3
import Proofs.NumberField.NumberFieldMvpolySubmoduleEq
import Proofs.NumberField.NumberFieldMvpolyFinrankEq5
import Proofs.NumberField.NumberFieldFinrankLog21
import Proofs.General.AuxLemmas262
import Proofs.NumberField.NumberFieldMvpolyFinrank33
import Proofs.NumberField.NumberFieldMvpolySubmoduleLe
import Proofs.MvPolynomial.MvpolyPrimeNnrealLe2
import Proofs.WittVector.WittMvpolyPrime13
import Proofs.NumberField.NumberFieldMvpolyExpLe
import Proofs.WittVector.WittNumberFieldMvpolyEq
import Proofs.MvPolynomial.MvpolyNnrealCard
import Proofs.General.LogCardLe2

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10514.AuxNs3032.Over
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxStruct12 aux_sym_5167.aux_sym_10058.AuxNs21 aux_sym_349

private theorem aux_le_lem_7951 {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : 0 ≤ aux_sym_4393 x :=
  div_nonneg (Real.log_nonneg (le_max_left _ _)) (Nat.cast_nonneg _)

private theorem mvpoly_le_lem_341 {ι R S : Type} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (P : MvPolynomial ι R) : (MvPolynomial.map f P).totalDegree ≤ P.totalDegree :=
  Finset.sup_mono (support_map_subset _ _)

theorem aux_lem_23967 (flat : auxDef_5163) {n a : ℕ} {B : ℕ → ℕ → ℕ} (hn : 0 < n) (hna : n ≤ a)
    (hM : cardDef_107 (auxDef_5922 n) n (5 * a ^ 2) (B (5 * a ^ 2))) :
    Flat.numberFieldFinrankLogDef_99 (auxDef_5922 n) n a (auxDef_427 n B a) := by
  intro F _ _ ι κ _ _ s k J h_step_23635 h_step_21035 hsa hak aux_sym_5952 pl w g τ γ M hF hτ' aux_sym_7039 aux_sym_7333 h_step_19980
  have aux_sym_9303 : 1 ≤ (1 + Real.log (Module.finrank ℚ F)) ^ auxDef_5922 n :=
    one_le_pow₀ (le_add_of_nonneg_right (Real.log_natCast_nonneg _))
  have hF0 : 0 ≤ numberFieldFinrankLogDef_47 n F := mul_nonneg (by positivity) (add_nonneg (sq_nonneg _) (div_nonneg (Real.log_nonneg (by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F))) (Nat.cast_nonneg _)))
  letI := aux_sym_6479.auxDef_6303 a a n
  have a1 : 1 ≤ a := hn.trans_le hna
  have hL : AuxNs6177 ι κ Unit n s k := aux_sym_6479.of_card_lem_35 h_step_23635 h_step_21035 (by simpa using a1) a1 hak hn (hna.trans hak)
    (hsa.trans hak) (E := (4 * a + 14) * ((2 * a + 3) * a * n) + 10 * (a + 2)) rfl (by gcongr)
    (min_le_left (aux_sym_9444.aux_sym_9927 (Fintype.card ι) n (aux_sym_3479 k s)) (aux_sym_5025 (Fintype.card ι) n (aux_sym_3479 k s)))
  have card : Fintype.card (aux_sym_6157 ι κ Unit s) ≤ 5 * a ^ 2 := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
    nlinarith [Nat.mul_le_mul hsa h_step_23635]
  have hι := h_step_23635.trans hak
  have hκ := h_step_21035.trans hak
  have hnk := hna.trans hak
  have hs := hsa.trans hak
  have aux_sym_6640 : 1 ≤ k := le_trans hn hnk
  have hU : Fintype.card Unit ≤ k := by simpa using aux_sym_6640
  obtain ⟨hk, hwf⟩ := aux_lem_30933 ι κ Unit n s k hι hκ hU hn hnk hL
  have h_step_44336 : 1 ≤ AuxNs32.sz k := le_trans aux_sym_6640 hk.le
  have h_step_9736 : ((auxDef_427 n B a k : ℕ) : ℝ) ≤ J := (le_mul_of_one_le_right (Nat.cast_nonneg _) aux_sym_9303).trans aux_sym_5952
  have h_step_15765 : (0 : ℝ) < J := lt_of_lt_of_le (by
    exact_mod_cast (show 0 < auxDef_427 n B a k from Nat.mul_pos (Nat.succ_pos _) h_step_44336)) h_step_9736
  have hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4 := fun l => ⟨nonneg_of_mul_nonneg_left (hF0.trans (hτ' l).1) h_step_15765, (hτ' l).2⟩
  obtain ⟨x, hA, hG, -⟩ := aux_lem_10575 ι Unit s k hι hU aux_sym_6640 hs (fun j _ => g j) τ γ (fun j _ => aux_sym_4393 (w j) / J) hτ
    (fun j hj => ⟨fun _ => ⟨(aux_sym_7039 j hj).1, div_nonneg (aux_le_lem_7951 _) h_step_15765.le, by rw [div_le_iff₀ h_step_15765]; linarith [(aux_sym_7039 j hj).2.2.1]⟩,
      (aux_sym_7039 j hj).2.2.2.1, by simpa using (aux_sym_7039 j hj).2.2.2.2⟩)
  have h_step_50523 : B (5 * a ^ 2) (AuxNs32.sz k) ≤ auxDef_427 n B a k := le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_right _ h_step_44336)
  have h_step_35628 : aux_sym_217 (auxDef_5922 n) (B (5 * a ^ 2) (listDef_82 ι κ Unit n s k x).k) F ≤ J := finrank_log_iff_of_number_field_lem.2
    ⟨(mul_le_mul_of_nonneg_right (Nat.cast_le.2 h_step_50523) (zero_le_one.trans aux_sym_9303)).trans aux_sym_5952, by linarith⟩
  have hM' : aux_sym_4393 M ≤ ((listDef_82 ι κ Unit n s k x).k : ℝ) * J :=
    h_step_19980.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk.le) h_step_15765.le)
  obtain ⟨q, hq, h_step_43330, aux_sym_3246⟩ := hM F _ J (hwf x) (aux_lem_10423 ι κ n s k x) (aux_lem_2356 ι κ Unit n s k x aux_sym_6640) rfl card h_step_35628 M aux_sym_7333 hM'
  refine ⟨q, hq, h_step_43330, ?_⟩
  intro y e ρ₀ h_step_25185 h_step_8417 h_step_16510
  obtain ⟨ρ, h_step_54755⟩ : ∃ ρ : κ → MvPolynomial ι (𝓞 F), ∀ i, ρ i = MvPolynomial.map (Int.castRingHom _) (ρ₀ i) := ⟨_, fun _ => rfl⟩
  have hρ : ∀ i, numberFieldMvpolyCoeffDef_7 k (auxDef_427 n B a k) J (ρ i) ∧ aeval (fun l => (y l : F) / (q : F) ^ e l) (ρ i) = 0 := fun i => by
    rw [h_step_54755]
    refine ⟨⟨(mvpoly_le_lem_341 _ _).trans (h_step_8417 i).1.1, fun c => ?_⟩, (aeval_map_algebraMap (𝓞 F) _ _).trans (h_step_8417 i).2⟩
    rw [coeff_map, eq_intCast, AuxNs2163.aux_sym_3995]
    exact (h_step_8417 i).1.2 c
  obtain ⟨p, hp, σ, N, hpq, h_step_32357, hkp, h_step_47642, aux_sym_4271, h_step_52211⟩ := aux_sym_3246 _ _
    (aux_lem_19318 flat aux_lem_12904 F ι κ n s k hι hκ hn hnk hL (B (5 * a ^ 2) (AuxNs32.sz k)) J pl w g τ γ M q y e ρ x h_step_9736 hτ
      (fun j hj => ⟨(aux_sym_7039 j hj).1, (aux_sym_7039 j hj).2.1, (aux_sym_7039 j hj).2.2.1⟩) (fun l => (h_step_25185 l).2) (fun i => (hρ i).1) h_step_16510 hA
      (by linarith) (fun l => ⟨(hτ' l).1, (h_step_25185 l).1⟩) fun i => ⟨_, h_step_54755 i⟩)
  refine ⟨p, hp, σ, hpq, h_step_32357, lt_trans hk hkp, ?_⟩
  intro z hz
  obtain ⟨hrep, aux_sym_5102⟩ := aux_lem_27907 F ι κ n s k p σ q pl y e ρ z hq hpq (fun i => (hρ i).2) hz
  have aux_sym_5391 : (fun i => MvPolynomial.map (Int.castRingHom (AuxNs265 p)) (ρ₀ i)) = fun c => MvPolynomial.map σ (ρ c) :=
    funext fun c => by rw [h_step_54755, map_map, RingHom.ext_int (σ.comp _) (Int.castRingHom _)]
  rw [aux_sym_5391]
  exact aux_lem_27376 aux_lem_13471 aux_lem_9314 aux_lem_24982 aux_lem_32430
    (aux_lem_21328 aux_lem_24982 aux_lem_32573 aux_lem_6761 aux_lem_24574 aux_lem_14409 aux_lem_9002) aux_lem_19029 ι κ n s k hι hκ hn hnk hL p z (fun c => MvPolynomial.map σ (ρ c)) pl g τ γ x N
    (fun v l => aux_sym_4393 (mvpolyEvalDef_50 (s := s) (k := k) n y ρ pl v l) / J) (fun i _ => aux_sym_4393 (w i) / J)
    (fun c => ⟨(mvpoly_le_lem_341 σ (ρ c)).trans (hρ c).1.1, aux_sym_5102 c⟩) hkp h_step_47642 aux_sym_4271
    (fun i => by show aux_sym_4393 (y (pl i)) / J = aux_sym_4393 (w i) / J; rw [h_step_16510 i i.2]) hG (h_step_52211 _ hrep) hA

end aux_sym_5167.aux_sym_10514.AuxNs3032.Over
