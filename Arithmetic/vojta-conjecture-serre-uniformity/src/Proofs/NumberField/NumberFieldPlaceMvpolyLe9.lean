import Proofs.General.AuxLemmas580
import Proofs.NumberField.NumberFieldMvpolyFinrank37
import Proofs.MvPolynomial.MvpolyNnrealCardLe2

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
  0 < J ∧ 0 < Real.log q ∧ (aux_sym_1369 k : ℝ) * (Q' + 1) * Real.log q ≤ auxDef_12700 k * J ∧ Real.log q ≤ auxDef_6706 k * J ∧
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
      w (((q : 𝓞 F) ^ (aux_sym_6111 n k q J + aux_sym_10904 q (z (u j)) + 1) - c j * z (u j) : 𝓞 F) : F) ≤ aux_sym_91 F * w (z (u j) : F)) →
  (∀ l : auxDef_1121 ι Unit s, auxDef_12334 n k q J τ z u l * Real.log q ≤ auxDef_10361 n k τ u l * (auxDef_12700 k * J) ∧
    Q' * (aux_sym_2211 (auxDef_10073 n k q J z u c l) - auxDef_12334 n k q J τ z u l * Real.log q) ≤ auxDef_12700 k * J) ∧
  (aux_sym_1369 k : ℝ) * (Q' + 1) * Real.log q ≤ auxDef_12700 k * J := by
  intro F _ _ ι _ n s k _ hn hnk _ Q' J z u τ q c aux_sym_5952 hz h_step_43223 hq aux_sym_5010 hc
  have hk : 1 ≤ k := le_trans hn hnk
  obtain ⟨h_step_35628, -, h_step_2030, h_step_55422, hQq, h_step_37700⟩ := aux_lem_27792 he F k Q' q J hk aux_sym_5952 hq aux_sym_5010
  have hz' : ∀ l, aux_sym_2211 (z l) ≤ τ l * J ∧ 0 ≤ τ l ∧ τ l ≤ 1 / 4 :=
    fun l => ⟨(hz l).1, aux_le_lem_70 h_step_35628 (hz l).1, (hz l).2⟩
  have h_step_27837 := aux_lem_24061 F ι n s k hn hnk Q' J z u τ q c h_step_35628 hq h_step_55422 hz'
  have h_step_11222 := aux_lem_24082 aux_lem_23513 F ι n s k hn hnk Q' J z u τ q c h_step_35628 hq h_step_55422 hQq hz' (fun j => (h_step_43223 j j.2).1)
  have h_step_30424 := aux_lem_4401 aux_lem_23513 F ι n s k hn hnk Q' J z u τ q c h_step_35628 hq h_step_55422 hQq h_step_37700 hz' (fun j => h_step_43223 j j.2)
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
  obtain ⟨hι', hκ', -, -, hs', h_step_35688⟩ := AuxStruct14.card_le_lem_276 (φ := Unit) h_step_23635 h_step_21035 (by simp only [Fintype.card_unit]; omega) hn hna hsa hak
  classical
  obtain ⟨-, hmono, aux_sym_1561, -, -⟩ := aux_sym_6226 e₀ F
  obtain ⟨-, -, -, -, -, h_step_3248, aux_sym_6640⟩ :=
    aux_sym_5167.E.AuxNs5223.aux_sym_7774 ι κ Unit n s k hι hκ (by simp only [Fintype.card_unit]; omega) hn hnk hs
  have h_step_50523 : B (aux_sym_1369 k) + 1 ≤ E.aux_sym_3576 B k := by
    unfold E.aux_sym_3576 aux_sym_1369
    have hA1 : 1 ≤ 10 ^ 4 * k ^ 8 := Nat.one_le_iff_ne_zero.2 (by positivity)
    calc B (1000 * k ^ 8) + 1 ≤ 10 ^ 4 * k ^ 8 * (B (1000 * k ^ 8) + 1) := Nat.le_mul_of_pos_left _ hA1
      _ ≤ (10 ^ 4 * k ^ 8 * (B (1000 * k ^ 8) + 1)) ^ 2 := Nat.le_self_pow (by norm_num) _
  have h_step_15765 : (0 : ℝ) < J :=
    lt_of_lt_of_le (by exact_mod_cast (Nat.succ_pos _).trans_le h_step_50523) ((aux_sym_1561 _).trans aux_sym_5952)
  have aux_sym_9897 : (1 : ℝ) ≤ auxDef_12700 k := by exact_mod_cast (show 1 ≤ auxDef_12700 k by unfold auxDef_12700; omega)
  have hJ' : aux_sym_217 e₀ (B (aux_sym_1369 k)) F ≤ auxDef_12700 k * J :=
    ((hmono _ _ (Nat.le_of_succ_le h_step_50523)).trans aux_sym_5952).trans (le_mul_of_one_le_left h_step_15765.le aux_sym_9897)
  obtain ⟨h_step_31128, hτ', aux_sym_7039, h_step_42814, h_step_36249⟩ := aux_sym_7519 F ι n s k hι hn hnk hs J z u g τ γ M h_step_15765 hz
    (fun j hj => ⟨(hu j hj).1, (hu j hj).2.2.1, (hu j hj).2.2.2⟩) aux_sym_7333 h_step_19980
  obtain ⟨q, hq, aux_sym_5010, aux_sym_3246⟩ := hA F (auxDef_1121 ι Unit s) (auxDef_12142 κ Unit s) s (aux_sym_1369 k) (auxDef_12700 k * J) hι' hκ' hs' h_step_35688 hJ'
    (auxDef_11943 s) (fun j => z (u j)) g (auxDef_10361 n k τ u) (auxDef_6641 k γ) (aux_decl_868 s z u M) hτ'
    (fun j hj => ⟨(aux_sym_7039 j hj).1, (aux_sym_7039 j hj).2.2.1, (aux_sym_7039 j hj).2.2.2.1, (aux_sym_7039 j hj).2.2.2.2.1, (aux_sym_7039 j hj).2.2.2.2.2.1⟩)
    h_step_42814 h_step_36249
  have hDiv := aux_lem_5473 hR
  let c : ℕ → 𝓞 F := fun j => if h : z (u j) ≠ 0 then
    Classical.choose (hDiv F ((q : 𝓞 F) ^ (aux_sym_6111 n k q J + aux_sym_10904 q (z (u j)) + 1)) (z (u j)) h) else 0
  have hc : ∀ j < s, ∀ w : InfinitePlace F,
      w (((q : 𝓞 F) ^ (aux_sym_6111 n k q J + aux_sym_10904 q (z (u j)) + 1) - c j * z (u j) : 𝓞 F) : F) ≤ aux_sym_91 F * w (z (u j) : F) := by
    intro j hj w
    have h := (aux_sym_7039 j hj).2.1
    simp only [c, ne_eq, h, not_false_eq_true, ↓reduceDIte]
    exact Classical.choose_spec (hDiv F _ _ h) w
  have h_step_16030 : aux_sym_217 e₀ ((10 ^ 4 * k ^ 8 * (B (aux_sym_1369 k) + 1)) ^ 2) F ≤ J := aux_sym_5952
  obtain ⟨hadm, -⟩ := aux_sym_5794 he F ι n s k hι hn hnk hs (B (aux_sym_1369 k)) J z u τ q c h_step_16030 hz
    (fun j hj => ⟨(aux_sym_7039 j hj).2.1, (hu j hj).2.1⟩) hq aux_sym_5010 hc
  have h_step_47604 : ∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4 := fun l => ⟨h_step_31128 l, (hz l).2⟩
  obtain ⟨hrel, h_step_10562⟩ := aux_sym_9300 F ι κ n s k hι hκ hn hnk hs (E.aux_sym_3576 B k) (B (aux_sym_1369 k)) J z ρ u τ q c h_step_15765 h_step_50523 h_step_47604 hρ hq
  obtain ⟨p, hp, σ, hpq, hunit, hkp, h_step_12634⟩ := aux_sym_3246 (auxDef_10073 n k q J z u c) (auxDef_12334 n k q J τ z u)
    (auxDef_2074 n k τ (auxDef_7055 n k τ ρ) ρ u) hadm hrel h_step_10562
  obtain ⟨aux_sym_7971, h_step_22354⟩ := aux_lem_23086 p q ((Nat.coprime_primes hq hp.out).2 (Ne.symm hpq))
  let z' : auxDef_1121 ι Unit s → AuxNs265 p := fun l => (↑aux_sym_7971⁻¹ : AuxNs265 p) ^ auxDef_12334 n k q J τ z u l * σ (auxDef_10073 n k q J z u c l)
  have hz' : ∀ l, ((q : ℕ) : AuxNs265 p) ^ auxDef_12334 n k q J τ z u l * z' l = σ (auxDef_10073 n k q J z u c l) := by
    intro l
    simp only [z']
    rw [← h_step_22354, ← mul_assoc, ← mul_pow, Units.mul_inv, one_pow, one_mul]
  have aux_sym_5060 := aux_lem_3953 F ι κ n s k τ ρ u (AuxNs265 p) σ h_step_47604 (fun i => (hρ i).1.1)
  have hK2 : mvpolyPrimeDef_17 p n s (aux_sym_1369 k) z' (auxDef_2074 n k τ (auxDef_7055 n k τ ρ) (fun i => MvPolynomial.map σ (ρ i)) u)
      (auxDef_11943 s) g (auxDef_10361 n k τ u) (auxDef_6641 k γ) := by
    have e : (fun i => MvPolynomial.map σ (auxDef_2074 (s := s) n k τ (auxDef_7055 n k τ ρ) ρ u i)) =
        auxDef_2074 n k τ (auxDef_7055 n k τ ρ) (fun i => MvPolynomial.map σ (ρ i)) u := funext aux_sym_5060.1
    rw [← e]
    exact h_step_12634 z' hz'
  have hmt : ((q : ℕ) : AuxNs265 p) ^ aux_sym_6111 n k q J * z' aux_sym_6521 = 1 := (hz' aux_sym_6521).trans (map_one σ)
  have h_step_2971 := aux_sym_9364 ι κ n s k hι hκ hn hnk hs τ γ u g p (fun i => MvPolynomial.map σ (ρ i)) (auxDef_7055 n k τ ρ) h_step_47604
    (fun j hj => ⟨(hu j hj).1, (hu j hj).2.2.1, (aux_sym_7039 j hj).2.2.2.2.2.2⟩) aux_sym_5060.2 _ z' hmt hK2
  have aux_sym_2202 : (fun l => (((q : ℕ) : AuxNs265 p) ^ aux_sym_6111 n k q J) ^ aux_sym_10288 n k τ l * z' (Sum.inl l)) = fun l => σ (z l) := by
    funext l
    rw [← pow_mul]
    exact hz' (Sum.inl l)
  rw [aux_sym_2202] at h_step_2971
  refine ⟨p, hp, σ, ?_, h_step_3248.trans hkp, h_step_2971⟩
  have e : σ (aux_decl_868 s z u M) = σ M * σ (∏ j : Fin s, z (u j)) := by rw [aux_decl_868, map_mul]
  rw [e] at hunit
  exact isUnit_of_mul_isUnit_left hunit

end aux_sym_5167.aux_sym_10058.AuxNs21
