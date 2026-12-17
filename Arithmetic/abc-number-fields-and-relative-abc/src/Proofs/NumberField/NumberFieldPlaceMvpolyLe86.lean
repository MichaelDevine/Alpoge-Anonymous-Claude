import Proofs.WittVector.WittNumberFieldMvpoly58
import Proofs.MvPolynomial.MvpolyZmodPrime3
import Proofs.MvPolynomial.MvpolySubmodulePrime23
import Proofs.WittVector.WittMvpolyRingHom42
import Proofs.WittVector.WittNumberFieldMvpolyLe14
import Proofs.WittVector.WittMvpolySubmodule117
import Proofs.WittVector.WittMvpolySubmoduleEq59
import Proofs.MvPolynomial.MvpolySubmodulePrimeLe20
import Proofs.MvPolynomial.MvpolyFinrankSubmodule17
import Proofs.MvPolynomial.MvpolySubmodulePrime21
import Proofs.Finset.FinsetSumEq18
import Proofs.MvPolynomial.MvpolyAlgHomPrime10
import Proofs.WittVector.WittMvpolyFinrankLt
import Proofs.MvPolynomial.MvpolySubmoduleAlgHomMem4
import Proofs.NumberField.NumberFieldMvpolyFinrankEq20
import Proofs.NumberField.NumberFieldMvpolyFinrank133
import Proofs.MvPolynomial.MvpolyPrimeNnreal5
import Proofs.WittVector.WittMvpolyRingHom3
import Proofs.WittVector.WittMvpolySubmodule100
import Proofs.MvPolynomial.MvpolySubmodulePrimeEqZero
import Proofs.WittVector.WittMvpolyLinearMapEq
import Proofs.MvPolynomial.MvpolyFinrankSubmoduleLe
import Proofs.WittVector.WittMvpolyRingHom7
import Proofs.MvPolynomial.MvpolyNnrealFinsetEq5
import Proofs.General.Nnreal28
import Proofs.MvPolynomial.MvpolyFinrankSubmoduleLe8
import Proofs.MvPolynomial.MvpolySubmodulePrime20
import Proofs.General.LogCardLe7
import Proofs.General.AuxLemmas1376
import Proofs.MvPolynomial.MvpolyNnrealCardLe3
import Proofs.WittVector.WittNumberFieldPlace20
import Proofs.WittVector.WittNumberFieldPlaceLe3
import Proofs.WittVector.WittNumberFieldMvpolyLe13
import Proofs.NumberField.NumberFieldPlaceMatrix59

section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10514.AuxNs3032.Over
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxStruct12
  aux_sym_5167.aux_sym_10058.AuxNs21 aux_sym_349

private theorem aux_le_lem_7951 {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : 0 ≤ aux_sym_4393 x :=
  div_nonneg (Real.log_nonneg (le_max_left _ _)) (Nat.cast_nonneg _)

private theorem mvpoly_le_lem_341 {ι R S : Type} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (P : MvPolynomial ι R) : (MvPolynomial.map f P).totalDegree ≤ P.totalDegree :=
  Finset.sup_mono (support_map_subset _ _)

theorem aux_lem_17319 {e₀ n a : ℕ} {B : ℕ → ℕ → ℕ} (hn : 0 < n) (hna : n ≤ a)
    (hM : cardDef_107 e₀ n (5 * a ^ 2) (B (5 * a ^ 2))) :
    numberFieldCardDef_3 (fun F _ _ ι κ _ _ => mvpolyRingHomPrimeDef_4 F ι κ) e₀ n a (auxDef_427 n B a) := by
  intro F _ _ ι κ _ _ s k J h_step_23635 h_step_21035 hsa hak aux_sym_5952 pl w g τ γ M hτ aux_sym_7039 aux_sym_7333 h_step_19980
  letI := aux_sym_6479.auxDef_6303 a a n
  have a1 : 1 ≤ a := hn.trans_le hna
  have hL : AuxNs6177 ι κ Unit n s k := aux_sym_6479.of_card_lem_35 h_step_23635 h_step_21035 (by simpa using a1) a1 hak hn
      (hna.trans hak)
    (hsa.trans hak) (E := (4 * a + 14) * ((2 * a + 3) * a * n) + 10 * (a + 2)) rfl (by gcongr)
    (min_le_left (aux_sym_9444.aux_sym_9927 (Fintype.card ι) n (aux_sym_3479 k s))
        (aux_sym_5025 (Fintype.card ι) n (aux_sym_3479 k s)))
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
  have h_step_9736 : ((auxDef_427 n B a k : ℕ) : ℝ) ≤ J := le_trans ((aux_sym_6226 e₀ F).2.2.1 _) aux_sym_5952
  have h_step_15765 : (0 : ℝ) < J := lt_of_lt_of_le (by
    exact_mod_cast (show 0 < auxDef_427 n B a k from Nat.mul_pos (Nat.succ_pos _) h_step_44336)) h_step_9736
  obtain ⟨x, hA, hG, -⟩ := aux_lem_10575 ι Unit s k hι hU aux_sym_6640 hs (fun j _ => g j) τ γ
      (fun j _ => aux_sym_4393 (w j) / J) hτ
    (fun j hj => ⟨fun _ => ⟨(aux_sym_7039 j hj).1, div_nonneg
        (aux_le_lem_7951 _) h_step_15765.le, by rw [div_le_iff₀ h_step_15765]; linarith [(aux_sym_7039 j hj).2.2.1]⟩,
      (aux_sym_7039 j hj).2.2.2.1, by simpa using (aux_sym_7039 j hj).2.2.2.2⟩)
  have h_step_50523 : B (5 * a ^ 2) (AuxNs32.sz k) ≤ auxDef_427 n B a k :=
      le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_right _ h_step_44336)
  have h_step_35628 : aux_sym_217 e₀ (B (5 * a ^ 2) (listDef_82 ι κ Unit n s k x).k) F ≤ J :=
      le_trans ((aux_sym_6226 e₀ F).2.1 _ _ h_step_50523) aux_sym_5952
  have hM' : aux_sym_4393 M ≤ ((listDef_82 ι κ Unit n s k x).k : ℝ) * J :=
    h_step_19980.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk.le) h_step_15765.le)
  obtain ⟨q, hq, h_step_43330, aux_sym_3246⟩ := hM F _ J (hwf x) (aux_lem_10423 ι κ n s k x)
      (aux_lem_2356 ι κ Unit n s k x aux_sym_6640) rfl card h_step_35628 M aux_sym_7333 hM'
  refine ⟨q, hq, h_step_43330, ?_⟩
  intro y e ρ h_step_25185 hρ h_step_16510
  obtain ⟨p, hp, σ, N, hpq, h_step_32357, hkp, h_step_47642, aux_sym_4271, h_step_52211⟩ := aux_sym_3246 _ _
    (aux_lem_1481 aux_lem_12904 F ι κ n s k hι hκ hn hnk hL
        (B (5 * a ^ 2) (AuxNs32.sz k)) J pl w g τ γ M q y e ρ x h_step_9736 hτ
      (fun j hj => ⟨(aux_sym_7039 j hj).1, (aux_sym_7039 j hj).2.1, (aux_sym_7039 j hj).2.2.1⟩) h_step_25185
          (fun i => (hρ i).1) h_step_16510 hA)
  refine ⟨p, hp, σ, hpq, h_step_32357, lt_trans hk hkp, ?_⟩
  intro z hz
  obtain ⟨hrep, aux_sym_5102⟩ := aux_lem_27907 F ι κ n s k p σ q pl y e ρ z hq hpq (fun i => (hρ i).2) hz
  exact aux_lem_27376 aux_lem_13471 aux_lem_9314 aux_lem_24982 aux_lem_32430
    (aux_lem_21328 aux_lem_24982 aux_lem_32573 aux_lem_6761 aux_lem_24574 aux_lem_14409 aux_lem_9002) aux_lem_19029 ι κ n s k hι hκ hn
        hnk hL p z (fun c => MvPolynomial.map σ (ρ c)) pl g τ γ x N
    (fun v l => aux_sym_4393 (mvpolyEvalDef_50 (s := s) (k := k) n y ρ pl v l) / J) (fun i _ => aux_sym_4393 (w i) / J)
    (fun c => ⟨(mvpoly_le_lem_341 σ (ρ c)).trans (hρ c).1.1, aux_sym_5102 c⟩) hkp h_step_47642 aux_sym_4271
    (fun i => by show aux_sym_4393 (y (pl i)) / J = aux_sym_4393 (w i) / J; rw [h_step_16510 i i.2]) hG
        (h_step_52211 _ hrep) hA

end aux_sym_5167.aux_sym_10514.AuxNs3032.Over

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs21
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField
open aux_sym_5167.aux_sym_349 (aux_sym_2211)
open aux_sym_5167.E.AuxNs5223 (auxDef_1121 auxDef_12142 aux_sym_6521 aux_sym_1981 aux_sym_6686 aux_sym_10288 aux_sym_1369 auxDef_12700 auxDef_709 aux_decl_585 auxDef_6641 aux_sym_671 aux_sym_6111)
open aux_sym_5167.E.AuxNs5223 (auxDef_6706)
open Module AuxNs5223
variable {e₀ : ℕ} (he : 1 ≤ e₀)
include he

open AuxNs5761 in
theorem aux_lem_27792 : ∀ (F : Type) [Field F] [NumberField F] (k Q' q : ℕ) (J : ℝ), 1 ≤ k →
  aux_sym_217 e₀ ((10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2) F ≤ J → q.Prime → (q : ℝ) ≤ 2 * (auxDef_12700 k * J) ^ 10 →
  0 < J ∧ 0 < Real.log q ∧ (aux_sym_1369 k : ℝ) * (Q' + 1) * Real.log q ≤ auxDef_12700 k * J ∧ Real.log q ≤
      auxDef_6706 k * J ∧
    Q' * Real.log q ≤ auxDef_12700 k * J ∧ Q' * Real.log (3 + aux_sym_91 F) ≤ auxDef_12700 k * J := by
  intro F _ _ k Q' q J hk aux_sym_5952 hq h_step_43330
  obtain ⟨h_step_14704, -, hB, hBc, -⟩ := aux_sym_6226 e₀ F
  have aux_sym_6640 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h_step_10197 : (1 : ℝ) ≤ (k : ℝ) ^ 8 := one_le_pow₀ aux_sym_6640
  have h_step_17208 : (0 : ℝ) ≤ Q' := Nat.cast_nonneg _
  set a : ℝ := 10 ^ 4 * (k : ℝ) ^ 8 * (Q' + 1) with ha
  have h_step_37978 : (((10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2 : ℕ) : ℝ) = a ^ 2 := by rw [ha]; push_cast; ring
  have aux_sym_4153 : 10 ^ 4 * (Q' + 1) ≤ a := by rw [ha]; nlinarith
  have h_step_6214 : a ^ 2 ≤ J := h_step_37978 ▸ (hB _).trans aux_sym_5952
  have h_step_35628 : 0 < J := by nlinarith
  have aux_sym_9897 : ((auxDef_12700 k : ℕ) : ℝ) = 4 * k := by simp [auxDef_12700]
  have h_step_6777 : ((aux_sym_1369 k : ℕ) : ℝ) = 1000 * (k : ℝ) ^ 8 := by simp [aux_sym_1369]
  have h_step_6856 : (auxDef_12700 k : ℝ) * J = 4 * k * J := by rw [aux_sym_9897]
  have h_step_23792 : J ≤ (auxDef_12700 k : ℝ) * J := by rw [h_step_6856]; nlinarith
  have h_step_15949 : 4 * a ^ 2 ≤ (auxDef_12700 k : ℝ) * J := by rw [h_step_6856]; nlinarith
  have aux_sym_1386 : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq.one_lt)
  have h_step_7688 := log_le_of_prime_lem_3 a ((auxDef_12700 k : ℝ) * J) q (by nlinarith) h_step_15949 hq h_step_43330
  have h_step_25545 : (aux_sym_1369 k : ℝ) * (Q' + 1) = a / 10 := by rw [h_step_6777, ha]; ring
  refine ⟨h_step_35628, aux_sym_1386, by rw [h_step_25545]; exact h_step_7688, ?_, ?_, ?_⟩
  · have h1 : 1000 * (k : ℝ) ^ 8 * Real.log q ≤ 4 * k * J := by
      have hle : 1000 * (k : ℝ) ^ 8 ≤ a / 10 := by rw [ha]; nlinarith
      calc 1000 * (k : ℝ) ^ 8 * Real.log q ≤ a / 10 * Real.log q :=
            mul_le_mul_of_nonneg_right hle aux_sym_1386.le
        _ ≤ (auxDef_12700 k : ℝ) * J := h_step_7688
        _ = 4 * k * J := h_step_6856
    have h2 : 4 * (k : ℝ) * J ≤ 25 * (k : ℝ) ^ 2 * J := by nlinarith
    have h3 : 40 * (k : ℝ) ^ 6 * Real.log q ≤ J := by
      have hpos : 0 < 25 * (k : ℝ) ^ 2 := by positivity
      by_contra hc
      rw [not_le] at hc
      have := mul_lt_mul_of_pos_left hc hpos
      nlinarith
    rw [auxDef_6706, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
    linarith
  · have hle : (Q' : ℝ) ≤ a / 10 := by rw [ha]; nlinarith
    calc (Q' : ℝ) * Real.log q ≤ a / 10 * Real.log q := mul_le_mul_of_nonneg_right hle aux_sym_1386.le
      _ ≤ (auxDef_12700 k : ℝ) * J := h_step_7688
  · have hr := finrank_log_le_of_number_field_lem_12 F h_step_14704
    have hc := hBc ((10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2) 1 he
    rw [h_step_37978, pow_one] at hc
    have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
    have aux_sym_5417 : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg hd
    have aux_sym_8200 : 1 + Real.log (finrank ℚ F) + numberFieldFinrankLogDef_102 F ≤
        (1 + Real.log (finrank ℚ F) + numberFieldFinrankLogDef_102 F) := by nlinarith
    have h_step_45210 : 4 * (Q' : ℝ) ≤ a ^ 2 := by nlinarith
    have hS : 0 ≤ 1 + Real.log (finrank ℚ F) + numberFieldFinrankLogDef_102 F := by linarith
    calc (Q' : ℝ) * Real.log (3 + aux_sym_91 F)
          ≤ Q' * (4 * (1 + Real.log (finrank ℚ F) + numberFieldFinrankLogDef_102 F)) :=
          mul_le_mul_of_nonneg_left hr h_step_17208
      _ = 4 * Q' * (1 + Real.log (finrank ℚ F) + numberFieldFinrankLogDef_102 F) := by ring
      _ ≤ a ^ 2 * (1 + Real.log (finrank ℚ F) + numberFieldFinrankLogDef_102 F) :=
          mul_le_mul h_step_45210 aux_sym_8200 hS (by positivity)
      _ ≤ aux_sym_217 e₀ ((10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2) F := hc
      _ ≤ J := aux_sym_5952
      _ ≤ (auxDef_12700 k : ℝ) * J := h_step_23792

omit he in
private theorem aux_le_lem_70 {F : Type} [Field F] [NumberField F] {x : 𝓞 F} {t J : ℝ} (aux_sym_5952 : 0 < J)
    (h : aux_sym_2211 x ≤ t * J) : 0 ≤ t := by
  have h1 : 0 ≤ aux_sym_2211 x := Real.log_nonneg (le_max_left _ _)
  by_contra h2
  rw [not_le] at h2
  have : t * J < 0 := mul_neg_of_neg_of_pos h2 aux_sym_5952
  linarith

theorem aux_sym_5794 : ∀ (F : Type) [Field F] [NumberField F] (ι : Type) [Fintype ι] (n s k : ℕ),
  Fintype.card ι ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (Q' : ℕ) (J : ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (τ : ι → ℝ) (q : ℕ) (c : ℕ → 𝓞 F),
    aux_sym_217 e₀ ((10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2) F ≤ J → (∀ l, aux_sym_2211 (z l) ≤ τ l * J ∧ τ l ≤ 1 / 4) →
    (∀ j < s, z (u j) ≠ 0 ∧ ∀ φ : F →+* ℂ, house (z (u j) : F) ≤ 3 * ‖φ (z (u j))‖) →
    q.Prime → (q : ℝ) ≤ 2 * (auxDef_12700 k * J) ^ 10 →
    (∀ j < s, ∀ w : InfinitePlace F,
      w (((q : 𝓞 F) ^ (aux_sym_6111 n k q J + aux_sym_10904 q (z (u j)) + 1) - c j * z (u j) : 𝓞 F) : F) ≤
          aux_sym_91 F * w (z (u j) : F)) →
  (∀ l : auxDef_1121 ι Unit s, auxDef_12334 n k q J τ z u l * Real.log q ≤ auxDef_10361 n k τ u l * (auxDef_12700 k * J) ∧
    Q' * (aux_sym_2211 (auxDef_10073 n k q J z u c l) - auxDef_12334 n k q J τ z u l * Real.log q) ≤ auxDef_12700 k * J) ∧
  (aux_sym_1369 k : ℝ) * (Q' + 1) * Real.log q ≤ auxDef_12700 k * J := by
  intro F _ _ ι _ n s k _ hn hnk _ Q' J z u τ q c aux_sym_5952 hz h_step_43223 hq aux_sym_5010 hc
  have hk : 1 ≤ k := le_trans hn hnk
  obtain ⟨h_step_35628, -, h_step_2030, h_step_55422, hQq, h_step_37700⟩ := aux_lem_27792 he F k Q' q J hk aux_sym_5952 hq aux_sym_5010
  have hz' : ∀ l, aux_sym_2211 (z l) ≤ τ l * J ∧ 0 ≤ τ l ∧ τ l ≤ 1 / 4 :=
    fun l => ⟨(hz l).1, aux_le_lem_70 h_step_35628 (hz l).1, (hz l).2⟩
  have h_step_27837 := aux_lem_24061 F ι n s k hn hnk Q' J z u τ q c h_step_35628 hq h_step_55422 hz'
  have h_step_11222 := aux_lem_24082 aux_lem_23513 F ι n s k hn hnk Q' J z u τ q c h_step_35628 hq h_step_55422 hQq hz'
      (fun j => (h_step_43223 j j.2).1)
  have h_step_30424 := aux_lem_4401 aux_lem_23513 F ι n s k hn hnk Q' J z u τ q c h_step_35628 hq h_step_55422 hQq h_step_37700 hz'
      (fun j => h_step_43223 j j.2)
    (fun j => hc j j.2)
  refine ⟨?_, h_step_2030⟩
  rintro (l | ⟨⟩ | ⟨⟨j, ⟨⟩⟩, a⟩)
  · exact h_step_27837.1 l
  · exact h_step_27837.2
  · fin_cases a
    · exact h_step_11222 j 0 (Or.inl rfl)
    · exact h_step_11222 j 1 (Or.inr rfl)
    · exact h_step_30424 j 2 (Or.inl rfl)
    · exact h_step_30424 j 3 (Or.inr rfl)

theorem aux_lem_13835 (hR : numberFieldPlaceDef_8) {n a : ℕ} {B : ℕ → ℕ} (hn : 0 < n) (hna : n ≤ a)
    (hA : numberFieldCardDef_3 (fun F _ _ ι κ _ _ => mvpolyRingHomPrimeDef_4 F ι κ) e₀ n (6 * a ^ 2) B) :
    numberFieldCardDef_3 (fun F _ _ ι κ _ _ => ringHomComplexNormDef_6 F ι κ) e₀ n a (E.aux_sym_3576 B) := by
  intro F _ _ ι κ _ _ s k J h_step_23635 h_step_21035 hsa hak aux_sym_5952 z ρ u g τ γ M hz hρ hu aux_sym_7333 h_step_19980
  have hι := h_step_23635.trans hak
  have hκ := h_step_21035.trans hak
  have hnk := hna.trans hak
  have hs := hsa.trans hak
  obtain ⟨hι', hκ', -, -, hs', h_step_35688⟩ := AuxStruct14.card_le_lem_276 (φ := Unit) h_step_23635 h_step_21035
      (by simp only [Fintype.card_unit]; omega) hn hna hsa hak
  classical
  obtain ⟨-, hmono, aux_sym_1561, -, -⟩ := aux_sym_6226 e₀ F
  obtain ⟨-, -, -, -, -, h_step_3248, aux_sym_6640⟩ :=
    aux_sym_5167.E.AuxNs5223.aux_sym_7774 ι κ Unit n s k hι hκ (by simp only [Fintype.card_unit]; omega) hn hnk hs
  have h_step_50523 : B (aux_sym_1369 k) + 1 ≤ E.aux_sym_3576 B k := by
    unfold E.aux_sym_3576 aux_sym_1369
    have hA1 : 1 ≤ 10 ^ 4 * k ^ 8 := Nat.one_le_iff_ne_zero.2 (by positivity)
    calc B (1000 * k ^ 8) + 1 ≤ 10 ^ 4 * k ^ 8 * (B (1000 * k ^ 8) + 1) :=
          Nat.le_mul_of_pos_left _ hA1
      _ ≤ (10 ^ 4 * k ^ 8 * (B (1000 * k ^ 8) + 1)) ^ 2 := Nat.le_self_pow (by norm_num) _
  have h_step_15765 : (0 : ℝ) < J :=
    lt_of_lt_of_le (by exact_mod_cast (Nat.succ_pos _).trans_le h_step_50523) ((aux_sym_1561 _).trans aux_sym_5952)
  have aux_sym_9897 : (1 : ℝ) ≤ auxDef_12700 k := by exact_mod_cast (show 1 ≤ auxDef_12700 k by unfold auxDef_12700; omega)
  have hJ' : aux_sym_217 e₀ (B (aux_sym_1369 k)) F ≤ auxDef_12700 k * J :=
    ((hmono _ _ (Nat.le_of_succ_le h_step_50523)).trans aux_sym_5952).trans (le_mul_of_one_le_left h_step_15765.le aux_sym_9897)
  obtain ⟨h_step_31128, hτ', aux_sym_7039, h_step_42814, h_step_36249⟩ := aux_sym_7519 F ι n s k hι hn hnk hs J z u g τ γ M h_step_15765 hz
    (fun j hj => ⟨(hu j hj).1, (hu j hj).2.2.1, (hu j hj).2.2.2⟩) aux_sym_7333 h_step_19980
  obtain ⟨q, hq, aux_sym_5010, aux_sym_3246⟩ := hA F (auxDef_1121 ι Unit s) (auxDef_12142 κ Unit s) s (aux_sym_1369 k)
      (auxDef_12700 k * J) hι' hκ' hs' h_step_35688 hJ'
    (auxDef_11943 s) (fun j => z (u j)) g (auxDef_10361 n k τ u) (auxDef_6641 k γ) (aux_decl_868 s z u M) hτ'
    (fun j hj => ⟨(aux_sym_7039 j hj).1, (aux_sym_7039 j hj).2.2.1, (aux_sym_7039 j hj).2.2.2.1, (aux_sym_7039 j hj).2.2.2.2.1,
        (aux_sym_7039 j hj).2.2.2.2.2.1⟩)
    h_step_42814 h_step_36249
  have hDiv := aux_lem_5473 hR
  let c : ℕ → 𝓞 F := fun j => if h : z (u j) ≠ 0 then
    Classical.choose (hDiv F ((q : 𝓞 F) ^ (aux_sym_6111 n k q J + aux_sym_10904 q (z (u j)) + 1)) (z (u j)) h) else 0
  have hc : ∀ j < s, ∀ w : InfinitePlace F,
      w (((q : 𝓞 F) ^ (aux_sym_6111 n k q J + aux_sym_10904 q (z (u j)) + 1) - c j * z (u j) : 𝓞 F) : F) ≤
          aux_sym_91 F * w (z (u j) : F) := by
    intro j hj w
    have h := (aux_sym_7039 j hj).2.1
    simp only [c, ne_eq, h, not_false_eq_true, ↓reduceDIte]
    exact Classical.choose_spec (hDiv F _ _ h) w
  have h_step_16030 : aux_sym_217 e₀ ((10 ^ 4 * k ^ 8 * (B (aux_sym_1369 k) + 1)) ^ 2) F ≤ J := aux_sym_5952
  obtain ⟨hadm, -⟩ := aux_sym_5794 he F ι n s k hι hn hnk hs (B (aux_sym_1369 k)) J z u τ q c h_step_16030 hz
    (fun j hj => ⟨(aux_sym_7039 j hj).2.1, (hu j hj).2.1⟩) hq aux_sym_5010 hc
  have h_step_47604 : ∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4 := fun l => ⟨h_step_31128 l, (hz l).2⟩
  obtain ⟨hrel, h_step_10562⟩ := aux_sym_9300 F ι κ n s k hι hκ hn hnk hs (E.aux_sym_3576 B k)
      (B (aux_sym_1369 k)) J z ρ u τ q c h_step_15765 h_step_50523 h_step_47604 hρ hq
  obtain ⟨p, hp, σ, hpq, hunit, hkp, h_step_12634⟩ := aux_sym_3246 (auxDef_10073 n k q J z u c) (auxDef_12334 n k q J τ z u)
    (auxDef_2074 n k τ (auxDef_7055 n k τ ρ) ρ u) hadm hrel h_step_10562
  obtain ⟨aux_sym_7971, h_step_22354⟩ := aux_lem_23086 p q ((Nat.coprime_primes hq hp.out).2 (Ne.symm hpq))
  let z' : auxDef_1121 ι Unit s → AuxNs265 p := fun l =>
      (↑aux_sym_7971⁻¹ : AuxNs265 p) ^ auxDef_12334 n k q J τ z u l * σ (auxDef_10073 n k q J z u c l)
  have hz' : ∀ l, ((q : ℕ) : AuxNs265 p) ^ auxDef_12334 n k q J τ z u l * z' l = σ (auxDef_10073 n k q J z u c l) := by
    intro l
    simp only [z']
    rw [← h_step_22354, ← mul_assoc, ← mul_pow, Units.mul_inv, one_pow, one_mul]
  have aux_sym_5060 := aux_lem_3953 F ι κ n s k τ ρ u (AuxNs265 p) σ h_step_47604 (fun i => (hρ i).1.1)
  have hK2 : mvpolyPrimeDef_17 p n s (aux_sym_1369 k) z' (auxDef_2074 n k τ (auxDef_7055 n k τ ρ)
      (fun i => MvPolynomial.map σ (ρ i)) u)
      (auxDef_11943 s) g (auxDef_10361 n k τ u) (auxDef_6641 k γ) := by
    have e : (fun i => MvPolynomial.map σ (auxDef_2074 (s := s) n k τ (auxDef_7055 n k τ ρ) ρ u i)) =
        auxDef_2074 n k τ (auxDef_7055 n k τ ρ) (fun i => MvPolynomial.map σ (ρ i)) u := funext aux_sym_5060.1
    rw [← e]
    exact h_step_12634 z' hz'
  have hmt : ((q : ℕ) : AuxNs265 p) ^ aux_sym_6111 n k q J * z' aux_sym_6521 = 1 := (hz' aux_sym_6521).trans (map_one σ)
  have h_step_2971 := aux_sym_9364 ι κ n s k hι hκ hn hnk hs τ γ u g p (fun i => MvPolynomial.map σ (ρ i))
      (auxDef_7055 n k τ ρ) h_step_47604
    (fun j hj => ⟨(hu j hj).1, (hu j hj).2.2.1, (aux_sym_7039 j hj).2.2.2.2.2.2⟩) aux_sym_5060.2 _ z' hmt hK2
  have aux_sym_2202 : (fun l => (((q : ℕ) : AuxNs265 p) ^ aux_sym_6111 n k q J) ^ aux_sym_10288 n k τ l * z' (Sum.inl l)) = fun l =>
      σ (z l) := by
    funext l
    rw [← pow_mul]
    exact hz' (Sum.inl l)
  rw [aux_sym_2202] at h_step_2971
  refine ⟨p, hp, σ, ?_, h_step_3248.trans hkp, h_step_2971⟩
  have e : σ (aux_decl_868 s z u M) = σ M * σ (∏ j : Fin s, z (u j)) := by rw [aux_decl_868, map_mul]
  rw [e] at hunit
  exact isUnit_of_mul_isUnit_left hunit

end aux_sym_5167.aux_sym_10058.AuxNs21

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs21
open aux_sym_4249 MvPolynomial NumberField aux_sym_349 Module AuxNs5223.AuxNs42

private theorem of_ring_hom_lem_77 {R S : Type} [CommRing R] [CommRing S] (σ : R →+* S) {ι : Type} {s : ℕ}
    (z : ι → R)
    (U V : Fin s → R) : (fun l => σ (auxDef_10818 z U V l)) =
        auxDef_10818 (fun l => σ (z l)) (fun j => σ (U j)) fun j => σ (V j) := by
  funext l
  rcases l with l | j | j <;> rfl

private theorem mvpoly_of_ring_hom_lem_8 {R S : Type} [CommRing R] [CommRing S] (σ : R →+* S) {ι κ : Type} {s : ℕ}
    (ρ : κ → MvPolynomial ι R) (u : ℕ → ι) (m : Fin s → R) :
    (fun i => MvPolynomial.map σ (mvpolyDef_63 ρ u m i)) =
        mvpolyDef_63 (fun i => MvPolynomial.map σ (ρ i)) u fun j => σ (m j) := by
  funext i
  rcases i with i | j
  · simp [mvpolyDef_63, map_rename]
  · simp [mvpolyDef_63]

private theorem of_prod_lem_3 {S : Type} [CommRing S] {s : ℕ} (f : Fin s → S)
    (h : IsUnit (∏ j, f j))
    (j : Fin s) : IsUnit (f j) := by
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ j)] at h
  exact isUnit_of_mul_isUnit_left h

variable {e₀ : ℕ} (he : 1 ≤ e₀)
include he

open AuxNs5223.AuxNs42.AuxNs4368 in
theorem number_field_log_le_lem_6 :
  ∀ (F : Type) [Field F] [NumberField F] (B : ℕ → ℕ) (k : ℕ) (J : ℝ), 1 ≤ k →
    aux_sym_217 e₀ (auxDef_1681 B k) F ≤ J →
    2 ≤ numberFieldFinrankExpDef_4 F ∧ 0 < J ∧ aux_sym_217 e₀ (B (auxDef_5527 k)) F ≤ 2 * J ∧
    (B (auxDef_5527 k) : ℝ) * Real.log (9 * numberFieldFinrankExpDef_4 F ^ 2) ≤ 2 * J ∧
    k * Real.log (9 * numberFieldFinrankExpDef_4 F ^ 2) ≤ J ∧ Real.log (9 * numberFieldFinrankExpDef_4 F) ≤ J / 4 := by
  intro F _ _ B k J hk aux_sym_5952
  obtain ⟨hb, hmono, -, aux_sym_8976, -⟩ := aux_sym_6226 e₀ F
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have ha : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg hd
  have aux_sym_6640 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hβ : (0 : ℝ) ≤ B (auxDef_5527 k) := Nat.cast_nonneg _
  have hq : (auxDef_1681 B k : ℝ) = 100 * (k : ℝ) ^ 2 * (B (auxDef_5527 k) + 1) := by
    simp only [auxDef_1681, auxDef_5527]
    push_cast
    ring
  have aux_sym_1386 : 100 * ((B (auxDef_5527 k) : ℝ) + 1) ≤ auxDef_1681 B k := by
    rw [hq]
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (B (auxDef_5527 k) : ℝ) + 1)
        (by nlinarith : (0 : ℝ) ≤ (k : ℝ) ^ 2 - 1)]
  have aux_sym_5010 : 100 * (k : ℝ) ≤ auxDef_1681 B k := by
    rw [hq]
    nlinarith [mul_nonneg (by nlinarith : (0 : ℝ) ≤ (k : ℝ) ^ 2) hβ]
  have h_step_22160 := aux_sym_8976 (auxDef_1681 B k) 1 he
  rw [pow_one] at h_step_22160
  have hab : 0 ≤ Real.log (finrank ℚ F) * numberFieldFinrankLogDef_102 F := mul_nonneg ha hb
  have hP1 : 1 + Real.log (finrank ℚ F) + numberFieldFinrankLogDef_102 F ≤
      (1 + Real.log (finrank ℚ F) + numberFieldFinrankLogDef_102 F) := by
    nlinarith
  have h_step_38416 : (auxDef_1681 B k : ℝ) * (1 + Real.log (finrank ℚ F) + numberFieldFinrankLogDef_102 F) ≤ J := by
    linarith
  have h_step_8840 : 100 * (1 + Real.log (finrank ℚ F) + numberFieldFinrankLogDef_102 F) ≤
      (auxDef_1681 B k : ℝ) * (1 + Real.log (finrank ℚ F) + numberFieldFinrankLogDef_102 F) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have h_step_35628 : 0 < J := by linarith
  have hμ := lt_of_number_field_lem F
  have h_step_11020 := finrank_log_eq_of_number_field_lem_5 F
  have h_step_11388 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have h_step_17969 : Real.log 9 ≤ 8 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 9)
    linarith
  have hL : Real.log (9 * numberFieldFinrankExpDef_4 F ^ 2) ≤
      10 * (1 + Real.log (finrank ℚ F) + numberFieldFinrankLogDef_102 F) := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    push_cast
    nlinarith
  have aux_sym_9303 : Real.log (9 * numberFieldFinrankExpDef_4 F) ≤ 9 * (1 + Real.log (finrank ℚ F) + numberFieldFinrankLogDef_102 F) := by
    rw [Real.log_mul (by norm_num) hμ.ne']
    nlinarith
  refine ⟨?_, h_step_35628, ?_, ?_, ?_, by linarith⟩
  · have h1 : (1 : ℝ) ≤ (finrank ℚ F : ℝ) ^ 2 := one_le_pow₀ hd
    have h2 : (1 : ℝ) ≤ Real.exp (numberFieldFinrankLogDef_102 F) := Real.one_le_exp hb
    unfold numberFieldFinrankExpDef_4
    nlinarith
  · have hle : B (auxDef_5527 k) ≤ auxDef_1681 B k := by
      have : (B (auxDef_5527 k) : ℝ) ≤ auxDef_1681 B k := by linarith
      exact_mod_cast this
    have := hmono _ _ hle
    linarith
  · have h1 := mul_le_mul_of_nonneg_left hL hβ
    have h2 : 10 * (B (auxDef_5527 k) : ℝ) * (1 + Real.log (finrank ℚ F) + numberFieldFinrankLogDef_102 F) ≤
        (auxDef_1681 B k : ℝ) * (1 + Real.log (finrank ℚ F) + numberFieldFinrankLogDef_102 F) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith
  · have h1 := mul_le_mul_of_nonneg_left hL (by linarith : (0 : ℝ) ≤ k)
    have h2 : 10 * (k : ℝ) * (1 + Real.log (finrank ℚ F) + numberFieldFinrankLogDef_102 F) ≤
        (auxDef_1681 B k : ℝ) * (1 + Real.log (finrank ℚ F) + numberFieldFinrankLogDef_102 F) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith

theorem aux_lem_16694 (hE : numberFieldPlaceProdDef_3) {n a : ℕ} {B : ℕ → ℕ} (hn : 0 < n) (hna : n ≤ a)
    (hB : numberFieldCardDef_3 (fun F _ _ ι κ _ _ => ringHomComplexNormDef_6 F ι κ) e₀ n (3 * a) B) :
    numberFieldCardDef_3 (fun F _ _ ι κ _ _ => auxDef_7476 F ι κ) e₀ n a (auxDef_1681 B) := by
  intro F _ _ ι κ _ _ s k J hι hκ hsa hak aux_sym_5952
  have hnk := hna.trans hak
  have hs := hsa.trans hak
  intro z ρ u g τ γ M hz hρ hu hM h_step_19980
  have hk : 1 ≤ k := hn.trans_le hnk
  obtain ⟨-, h_step_35628, h_step_16030, hB', h_step_22207, aux_sym_9456⟩ := number_field_log_le_lem_6 he F B k J hk aux_sym_5952
  have h_step_46044 : ∀ j : Fin s, ∃ U V m : 𝓞 F, m * z (u j) = U * V ∧ m ≠ 0 ∧
      (∀ φ : F →+* ℂ, house (U : F) ≤ 3 * ‖φ U‖) ∧ aux_sym_4393 (z (u j)) ≤ aux_sym_4393 U ∧
      aux_sym_2211 U ≤ aux_sym_2211 (z (u j)) + Real.log (9 * numberFieldFinrankExpDef_4 F) ∧ aux_sym_2211 V ≤
          aux_sym_2211 (z (u j)) + Real.log (9 * numberFieldFinrankExpDef_4 F) ∧
      aux_sym_2211 m ≤ Real.log (9 * numberFieldFinrankExpDef_4 F ^ 2) ∧ aux_sym_4393 m ≤ Real.log (9 * numberFieldFinrankExpDef_4 F ^ 2) :=
    fun j => aux_lem_24272 (aux_lem_9727 hE) aux_lem_5738 F (z (u j)) (hu j j.2).2.1
  choose U V m h_step_21153 using h_step_46044
  have h_step_54400 : k ≤ auxDef_5527 k := by unfold auxDef_5527; nlinarith
  have h_step_3084 : 3 * k ≤ auxDef_5527 k := by unfold auxDef_5527; nlinarith
  have h_step_10088 : Fintype.card (auxDef_3217 ι s) ≤ 3 * a := by
    simp only [auxDef_3217, Fintype.card_sum, Fintype.card_fin]
    omega
  have h_step_46564 : Fintype.card (auxDef_6829 κ s) ≤ 3 * a := by
    simp only [auxDef_6829, Fintype.card_sum, Fintype.card_fin]
    omega
  have hQ : B (auxDef_5527 k) ≤ auxDef_1681 B k := by
    unfold auxDef_1681 auxDef_5527
    exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _
        (Nat.mul_pos (by norm_num) (pow_pos hk 2)))
  have aux_sym_2965 := aux_lem_865 F ι s J z u τ U V h_step_35628 aux_sym_9456 hz fun j =>
      ⟨(h_step_21153 j).2.2.2.2.1, (h_step_21153 j).2.2.2.2.2.1⟩
  have aux_sym_8119 := aux_lem_5491 F ι κ s k (auxDef_1681 B k)
      (B (auxDef_5527 k)) J z ρ u U V m hk hQ h_step_35628 hρ fun j =>
    ⟨(h_step_21153 j).1, (mul_le_mul_of_nonneg_left (h_step_21153 j).2.2.2.2.2.2.1 (Nat.cast_nonneg _)).trans hB'⟩
  obtain ⟨hst, hM', h_step_36249⟩ := aux_lem_31604 F ι s k J z u g γ M U V m hk hs h_step_35628 h_step_22207
    (fun j hj => ⟨(hu j hj).1, (hu j hj).2.2.1, (hu j hj).2.2.2⟩) hM h_step_19980
    fun j => ⟨(h_step_21153 j).2.1, (h_step_21153 j).2.2.1, (h_step_21153 j).2.2.2.1, (h_step_21153 j).2.2.2.2.2.2.2⟩
  obtain ⟨p, hp, σ, hunit, hkp, h_step_12634⟩ :=
      hB F (auxDef_3217 ι s) (auxDef_6829 κ s) s (auxDef_5527 k) (2 * J) h_step_10088 h_step_46564
    (by omega) (by omega) h_step_16030 (auxDef_10818 z U V) (mvpolyDef_63 ρ u m) (auxDef_12958 u s) g (auxDef_6204 τ)
    (fun j => γ j / 2) (M * ∏ j, m j) aux_sym_2965 aux_sym_8119 hst hM' h_step_36249
  rw [map_mul] at hunit
  refine ⟨p, hp, σ, isUnit_of_mul_isUnit_left hunit, lt_of_le_of_lt h_step_54400 hkp, ?_⟩
  rw [of_ring_hom_lem_77, mvpoly_of_ring_hom_lem_8] at h_step_12634
  refine aux_lem_17051 aux_lem_25575 aux_lem_9055
      (aux_lem_24976 aux_lem_9055 aux_lem_28312) aux_lem_18723 aux_lem_28312 aux_lem_4861
    aux_lem_10393 p ι κ n s k (auxDef_5527 k) (fun l => σ (z l))
        (fun i => MvPolynomial.map σ (ρ i)) u g τ γ (fun j => σ (U j))
    (fun j => σ (V j)) (fun j => σ (m j)) hn h_step_3084 ?_ (fun j hj => (hu j hj).1) h_step_12634
  have aux_sym_8200 : IsUnit (∏ j, σ (m j)) := by
    rw [← map_prod]
    exact isUnit_of_mul_isUnit_right hunit
  exact of_prod_lem_3 _ aux_sym_8200

end aux_sym_5167.aux_sym_10058.AuxNs21

end

end
