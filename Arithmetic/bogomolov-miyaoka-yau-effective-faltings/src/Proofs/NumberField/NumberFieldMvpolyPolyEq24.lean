module
public import Proofs.MvPolynomial.MvpolyDetDerivLe
public import Proofs.MvPolynomial.MvpolyPolyMatrix9
public import Proofs.Finset.FinsetSumProdEq

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs5494
open aux_sym_4157 NumberField Height MvPolynomial Module aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs1934
open aux_sym_5167.V.aux_sym_7037.AuxNs3435
open aux_sym_5167.AuxNs890.aux_sym_7242 (aux_sym_10705 aux_sym_6400 aux_lem_585 aeval_eq_lem_158)

namespace AuxNs4973

theorem aeval_eval_of_mvpoly_lem_8 {σ F : Type} [Field F] (w : σ → F) (y : F) (P : MvPolynomial (Option σ) ℤ) :
    (optionEquivLeft ℤ σ P).eval₂ (aeval w).toRingHom y = aeval (fun o => o.elim y w) P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [optionEquivLeft_C, Polynomial.eval₂_C]
    simp
  | add p q hp hq => rw [map_add, Polynomial.eval₂_add, hp, hq, map_add]
  | mul_X p o hp =>
    rw [map_mul, Polynomial.eval₂_mul, hp, map_mul]
    congr 1
    cases o <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some]

theorem aeval_ne_zero_lem_27 {K τ : Type} [Field K] [CharZero K] {y : τ → K} (hy : AlgebraicIndependent ℚ y)
    {c : MvPolynomial τ ℤ} (hc : c ≠ 0) : aeval y c ≠ 0 := by
  rw [← MvPolynomial.aeval_map_algebraMap ℚ]
  intro h
  apply hc
  have h₀ : MvPolynomial.map (algebraMap ℤ ℚ) c = 0 := hy (h.trans (map_zero _).symm)
  exact MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int (h₀.trans (map_zero _).symm)

theorem aux_le_lem_2545 {a : ℕ} {G G' : ℕ → ℕ} (hS : AuxNs57 a G G') {g M n : ℕ} (hn : n ≤ a) (hM : M + 1 ≤ a) :
    (M + 1) * G^[4] g * (n + 1) ≤ G' g := by
  have hG := hS.1
  have a1 : 4 * ((M + 1) * G^[4] g + (M + 1) + G^[4] g + 1) ≤ G^[5] g :=
    hG.aux_le_lem_5683 (by omega) (Nat.le_add_left _ _)
  have h_step_17768 : (M + 1) * G^[4] g ≤ G^[5] g := by omega
  have h5 : n + 1 ≤ a + G^[5] g := by have := hG.aux_le_lem_9459 5 g; omega
  have a2 : 4 * ((M + 1) * G^[4] g * (n + 1) + (M + 1) * G^[4] g + (n + 1) + 1) ≤ G^[6] g :=
    hG.aux_le_lem_5683 (h_step_17768.trans (Nat.le_add_left _ _)) h5
  have a2' : (M + 1) * G^[4] g * (n + 1) ≤ G^[6] g := by omega
  exact a2'.trans (hS.le (by norm_num) le_rfl)

end AuxNs4973

open AuxNs4973 in
theorem aux_lem_22675 : AuxNs5494.AuxNs4973 := by
  intro a G G' hS g P T f hT hP hf hind F _ _ z hz
  classical
  have hG := hS.1
  set r : Fin P.n → P.K := fun i => f i.succ / f 0 with h_step_19755
  have law := hG.field P.K P.n (P.x ∘ T) hT.1 hT.2.1
  have am := hG.aux_sym_5779 ⟨P.K, Fin P.n, P.x ∘ T, hT.1.1⟩
  have hle : ∀ i, i ≤ 99 → G^[i] g ≤ G' g := fun i hi => hS.le hi le_rfl
  have hgi : ∀ i, g ≤ G^[i] g := fun i => hG.aux_sym_582 i g
  have h_step_47354 : g ≤ G g := by simpa using hgi 1
  have hmem : ∀ i, i ≤ 99 → ∀ x, aux_sym_9536 (G^[i] g) (P.x ∘ T) x → x ∈ z.A :=
    fun i hi x hx => hz _ (aux_sym_10705 (hle i hi) hx)
  have h_step_6343 : aux_sym_9536 (G g) (P.x ∘ T) (f 0)⁻¹ := (am g (f 0) (f 0) (hf 0) (hf 0)).2.2.2.1
  have hr : ∀ l, aux_sym_9536 (G^[2] g) (P.x ∘ T) (r l) := fun l => by
    have := (am (G g) (f l.succ) (f 0)⁻¹ (aux_sym_10705 h_step_47354 (hf l.succ)) h_step_6343).2.1
    simpa [h_step_19755, div_eq_mul_inv] using this
  have hbasis : IsTranscendenceBasis ℚ r :=
    hind.isTranscendenceBasis_of_trdeg_le_of_finite hT.1.cardinalMk_eq_trdeg.symm.le
  have halg : ∀ x : P.K, IsAlgebraic (Algebra.adjoin ℚ (Set.range r)) x := fun x => by
    haveI := hbasis.isAlgebraic
    exact Algebra.IsAlgebraic.isAlgebraic x
  have hcard : Fintype.card (Fin P.n) ≤ (a + 2) ^ 2 := by
    rw [Fintype.card_fin]
    have := hT.2.1
    exact (by omega : P.n ≤ a + 2).trans (Nat.le_self_pow (by norm_num) _)
  have h_step_7558 : z.val 0 = 0 := by rw [aux_sym_6400 z z.A.zero_mem]; exact map_zero z.φ
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 Module.finrank_pos
  set w : Fin P.n → F := z.val ∘ r with h_step_21501
  have h_step_40667 : ∀ b, logHeight₁ (z.val (P.x b)) ≤ G^[4] g * (finrank ℚ F + ∑ l, logHeight₁ (w l)) := by
    intro b
    have hxb : aux_sym_9536 (G^[3] g) r (P.x b) :=
      law.base (G^[2] g) (Fin P.n) r (P.x b) hind hr (aux_sym_10705 (hgi 2) (hP.2.2.1 b)) (halg _)
    obtain ⟨H, h_step_8519, h_step_53716, h_step_29811⟩ := hxb
    set R := optionEquivLeft ℤ (Fin P.n) H with h_step_40938
    have hRb : AuxNs4315 (G^[3] g) R := of_mvpoly_option_lem_19 h_step_53716
    have h_step_12408 : R ≠ 0 := fun h => h_step_8519 ((optionEquivLeft ℤ (Fin P.n)).injective (h.trans (map_zero _).symm))
    obtain ⟨k, hk⟩ : ∃ k, R.coeff k ≠ 0 := by
      by_contra aux_sym_3246
      push_neg at aux_sym_3246
      exact h_step_12408 (Polynomial.ext fun k => by simp [aux_sym_3246 k])
    have hq : AuxNs6360 (G^[3] g) r (aeval r (R.coeff k)) := by
      have aux_sym_3753 : aux_sym_388 (G^[3] g) (1 : MvPolynomial (Fin P.n) ℤ) := by
        have := mvpoly_lem_66 (σ := Fin P.n) (g := G^[3] g) (m := 1) (by simpa using Nat.one_le_two_pow)
        simpa using this
      exact ⟨R.coeff k, 1, hRb.2 k, aux_sym_3753, by simp, by simp⟩
    have h_step_54585 : aux_sym_9536 (G^[4] g) (P.x ∘ T) (aeval r (R.coeff k)) :=
      law.quot (G^[3] g) (Fin P.n) r _ hcard (fun l => aux_sym_10705 (hG.aux_le_lem_5421 (by norm_num) le_rfl)
        (hr l)) hq
    have hc0 := aeval_ne_zero_lem_27 hind hk
    have hcz := hG.aux_lem_253 hT.1.1 (hle 5 (by norm_num)) hz h_step_54585 hc0
    have h_step_11615 : ∀ l, r l ∈ z.A := fun l => hmem 2 (by norm_num) _ (hr l)
    obtain ⟨-, h_step_8070⟩ := aeval_eq_lem_158 z r h_step_11615 (R.coeff k)
    have h_step_36023 : ∃ k, aeval w (R.coeff k) ≠ 0 := by
      refine ⟨k, ?_⟩
      intro h0
      have : z.val (aeval r (R.coeff k)) = 0 := by rw [h_step_8070]; exact h0
      rw [this, zero_mul] at hcz
      exact zero_ne_one hcz
    have h_step_30685 : ∀ o : Option (Fin P.n), o.elim (P.x b) r ∈ z.A := by
      rintro (_ | l)
      · exact hmem 0 (by norm_num) _ (hP.2.2.1 b)
      · exact h_step_11615 l
    have h_step_55675 : (fun o : Option (Fin P.n) => z.val (o.elim (P.x b) r)) = fun o => o.elim (z.val (P.x b)) w := by
      funext o
      cases o <;> rfl
    have aux_sym_5102 : R.eval₂ (aeval w).toRingHom (z.val (P.x b)) = 0 := by
      rw [aeval_eval_of_mvpoly_lem_8, ← h_step_55675]
      obtain ⟨-, aux_sym_6589⟩ := aeval_eq_lem_158 z (fun o : Option (Fin P.n) => o.elim (P.x b) r) h_step_30685 H
      rw [← aux_sym_6589, h_step_29811, h_step_7558]
    have h := hG.root (G^[3] g) F (Fin P.n) w (z.val (P.x b)) R hRb h_step_36023 aux_sym_5102
    have aux_sym_4670 : (0 : ℝ) ≤ G^[4] g := Nat.cast_nonneg _
    simp only [aux_sym_4157.ht, ← Finset.sum_div] at h
    have h2 := mul_le_mul_of_nonneg_right h hd.le
    rw [div_mul_cancel₀ _ hd.ne'] at h2
    calc logHeight₁ (z.val (P.x b)) ≤ G (G^[3] g) * (1 + (∑ l, logHeight₁ (w l)) / finrank ℚ F) * finrank ℚ F := h2
      _ = G^[4] g * (finrank ℚ F + ∑ l, logHeight₁ (w l)) := by
        rw [show G (G^[3] g) = G^[4] g from rfl]
        field_simp
  have hw : ∀ l, logHeight₁ (w l) ≤ logHeight (z.val ∘ f) := fun l => by
    by_cases h0 : f 0 = 0
    · have : w l = 0 := by simp [h_step_21501, h_step_19755, h0, h_step_7558]
      rw [this, logHeight₁_zero]
      exact logHeight_nonneg _
    · have aux_sym_706 := hG.aux_lem_253 hT.1.1 (hle 1 (by norm_num)) hz (hf 0) h0
      have hfA : ∀ i, f i ∈ z.A := fun i => hmem 0 (by norm_num) _ (hf i)
      have h_step_55331 : (f 0)⁻¹ ∈ z.A := hmem 1 (by norm_num) _ h_step_6343
      have hq : w l = z.val (f l.succ) / z.val (f 0) := by
        simp only [h_step_21501, h_step_19755, Function.comp_apply, div_eq_mul_inv]
        rw [aux_lem_585 z (hfA l.succ) h_step_55331, eq_inv_of_mul_eq_one_right aux_sym_706]
      rw [hq, logHeight₁_div_eq_logHeight]
      have he : ![z.val (f l.succ), z.val (f 0)] = (z.val ∘ f) ∘ ![l.succ, 0] := by
        funext k
        fin_cases k <;> rfl
      rw [he]
      exact logHeight_comp_le _ _
  have hsum : ∑ l, logHeight₁ (w l) ≤ P.n * logHeight (z.val ∘ f) := by
    calc ∑ l, logHeight₁ (w l) ≤ ∑ _l : Fin P.n, logHeight (z.val ∘ f) := Finset.sum_le_sum fun l _ => hw l
      _ = P.n * logHeight (z.val ∘ f) := by simp
  set aux_sym_9083 := logHeight (z.val ∘ f)
  set d : ℝ := (finrank ℚ F : ℝ)
  have h_step_13707 : 0 ≤ aux_sym_9083 := logHeight_nonneg _
  have aux_sym_4670 : (0 : ℝ) ≤ G^[4] g := Nat.cast_nonneg _
  have aux_sym_3753 : ∀ b, logHeight₁ (z.val (P.x b)) ≤ G^[4] g * (d + P.n * aux_sym_9083) := fun b =>
    (h_step_40667 b).trans (mul_le_mul_of_nonneg_left (by linarith) aux_sym_4670)
  have h_step_25190 : logHeight (z.val ∘ P.x) ≤ (P.M + 1) * (G^[4] g * (d + P.n * aux_sym_9083)) := by
    calc logHeight (z.val ∘ P.x) ≤ ∑ b, logHeight₁ (z.val (P.x b)) := aux_sym_5167.V.aux_sym_388.sum_le_lem_110 _
      _ ≤ ∑ _b : Fin (P.M + 1), G^[4] g * (d + P.n * aux_sym_9083) := Finset.sum_le_sum fun b _ => aux_sym_3753 b
      _ = (P.M + 1) * (G^[4] g * (d + P.n * aux_sym_9083)) := by simp
  have h_step_9951 := aux_le_lem_2545 hS hT.2.1 hT.2.2 (g := g)
  have hC : ((P.M : ℝ) + 1) * G^[4] g * (P.n + 1) ≤ G' g := by exact_mod_cast h_step_9951
  have aux_sym_1930 : (0 : ℝ) ≤ P.n := Nat.cast_nonneg _
  have aux_sym_7333 : (0 : ℝ) ≤ P.M + 1 := by positivity
  have h_step_39596 : 0 ≤ d + aux_sym_9083 := by linarith
  calc logHeight (z.val ∘ P.x) ≤ (P.M + 1) * (G^[4] g * (d + P.n * aux_sym_9083)) := h_step_25190
    _ ≤ ((P.M : ℝ) + 1) * G^[4] g * (P.n + 1) * (d + aux_sym_9083) := by
      have : d + P.n * aux_sym_9083 ≤ (P.n + 1) * (d + aux_sym_9083) := by nlinarith
      have := mul_le_mul_of_nonneg_left this (mul_nonneg aux_sym_7333 aux_sym_4670)
      nlinarith
    _ ≤ G' g * (d + aux_sym_9083) := mul_le_mul_of_nonneg_right hC h_step_39596

end aux_sym_5167.AuxNs5494
