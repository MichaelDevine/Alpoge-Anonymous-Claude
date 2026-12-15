module
public import Proofs.PolynomialRings.PolynomialRingsNs1842LogLe14
public import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySupp
public import Proofs.AbelianHeights.Bounded2ProdEq206

@[expose] public section

noncomputable section
namespace Arithmetic2.PolynomialRingsNs1842
open AbcStatement NumberField Height MvPolynomial Module Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs768
open Arithmetic2.V.EffectiveForm.CombinatoricsGraphNs518
open Arithmetic2.PolynomialRingsNs264.AbelianHeightsNs390 (artin_galois_prop_lem_3028 polynomial_rings_eq_lem_4206 artin_galois_mem_lem_24 polynomial_rings_mem_of_mvpoly_poly_lem_264)

namespace PolynomialRingsNs1688

theorem polynomial_rings_eq_of_mvpoly_poly_lem_666 {σ F : Type} [Field F] (w : σ → F) (y : F) (P : MvPolynomial (Option σ) ℤ) :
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

theorem polynomial_rings_ne_zero_of_mvpoly_poly_lem_90 {K τ : Type} [Field K] [CharZero K] {y : τ → K} (hy : AlgebraicIndependent ℚ y)
    {c : MvPolynomial τ ℤ} (hc : c ≠ 0) : aeval y c ≠ 0 := by
  rw [← MvPolynomial.aeval_map_algebraMap ℚ]
  intro h
  apply hc
  have h₀ : MvPolynomial.map (algebraMap ℤ ℚ) c = 0 := hy (h.trans (map_zero _).symm)
  exact MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int (h₀.trans (map_zero _).symm)

theorem abelian_heights_le_lem_322 {a : ℕ} {G G' : ℕ → ℕ} (hS : CoreArithmeticNs24 a G G') {g M n : ℕ} (hn : n ≤ a) (hM : M + 1 ≤ a) :
    (M + 1) * G^[4] g * (n + 1) ≤ G' g := by
  have hG := hS.1
  have a1 : 4 * ((M + 1) * G^[4] g + (M + 1) + G^[4] g + 1) ≤ G^[5] g :=
    hG.abelian_heights_le_lem_614 (by omega) (Nat.le_add_left _ _)
  have h_le_hyp_4932 : (M + 1) * G^[4] g ≤ G^[5] g := by omega
  have h5 : n + 1 ≤ a + G^[5] g := by have := hG.artin_galois_le_lem_3310 5 g; omega
  have a2 : 4 * ((M + 1) * G^[4] g * (n + 1) + (M + 1) * G^[4] g + (n + 1) + 1) ≤ G^[6] g :=
    hG.abelian_heights_le_lem_614 (h_le_hyp_4932.trans (Nat.le_add_left _ _)) h5
  have a2' : (M + 1) * G^[4] g * (n + 1) ≤ G^[6] g := by omega
  exact a2'.trans (hS.le (by norm_num) le_rfl)

end PolynomialRingsNs1688

open PolynomialRingsNs1688 in
theorem polynomial_rings_eq_lem_5046 : PolynomialRingsNs1842.PolynomialRingsNs1688 := by
  intro a G G' hS g P T f hT hP hf hind F _ _ z hz
  classical
  have hG := hS.1
  set r : Fin P.n → P.K := fun i => f i.succ / f 0 with h_step_hyp_22344
  have law := hG.field P.K P.n (P.x ∘ T) hT.1 hT.2.1
  have am := hG.core_arithmetic_eq_lem_13166 ⟨P.K, Fin P.n, P.x ∘ T, hT.1.1⟩
  have hle : ∀ i, i ≤ 99 → G^[i] g ≤ G' g := fun i hi => hS.le hi le_rfl
  have hgi : ∀ i, g ≤ G^[i] g := fun i => hG.core_arithmetic_le_lem_262 i g
  have h_le_hyp_13138 : g ≤ G g := by simpa using hgi 1
  have hmem : ∀ i, i ≤ 99 → ∀ x, AlgOfSize (G^[i] g) (P.x ∘ T) x → x ∈ z.A :=
    fun i hi x hx => hz _ (artin_galois_prop_lem_3028 (hle i hi) hx)
  have h_eq_hyp_1090 : AlgOfSize (G g) (P.x ∘ T) (f 0)⁻¹ := (am g (f 0) (f 0) (hf 0) (hf 0)).2.2.2.1
  have hr : ∀ l, AlgOfSize (G^[2] g) (P.x ∘ T) (r l) := fun l => by
    have := (am (G g) (f l.succ) (f 0)⁻¹ (artin_galois_prop_lem_3028 h_le_hyp_13138 (hf l.succ)) h_eq_hyp_1090).2.1
    simpa [h_step_hyp_22344, div_eq_mul_inv] using this
  have hbasis : IsTranscendenceBasis ℚ r :=
    hind.isTranscendenceBasis_of_trdeg_le_of_finite hT.1.cardinalMk_eq_trdeg.symm.le
  have halg : ∀ x : P.K, IsAlgebraic (Algebra.adjoin ℚ (Set.range r)) x := fun x => by
    haveI := hbasis.isAlgebraic
    exact Algebra.IsAlgebraic.isAlgebraic x
  have hcard : Fintype.card (Fin P.n) ≤ (a + 2) ^ 2 := by
    rw [Fintype.card_fin]
    have := hT.2.1
    exact (by omega : P.n ≤ a + 2).trans (Nat.le_self_pow (by norm_num) _)
  have h_step_hyp_8582 : z.val 0 = 0 := by rw [polynomial_rings_eq_lem_4206 z z.A.zero_mem]; exact map_zero z.φ
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 Module.finrank_pos
  set w : Fin P.n → F := z.val ∘ r with h_step_hyp_24272
  have h_step_hyp_46074 : ∀ b, logHeight₁ (z.val (P.x b)) ≤ G^[4] g * (finrank ℚ F + ∑ l, logHeight₁ (w l)) := by
    intro b
    have hxb : AlgOfSize (G^[3] g) r (P.x b) :=
      law.base (G^[2] g) (Fin P.n) r (P.x b) hind hr (artin_galois_prop_lem_3028 (hgi 2) (hP.2.2.1 b)) (halg _)
    obtain ⟨H, h_ne_zero_hyp_280, h_step_hyp_60686, h_mem_hyp_2294⟩ := hxb
    set R := optionEquivLeft ℤ (Fin P.n) H with h_eq_hyp_7114
    have hRb : PolynomialRingsNs1488 (G^[3] g) R := combinatorics_graph_prop_of_mvpoly_poly_lem_118 h_step_hyp_60686
    have h_step_hyp_14068 : R ≠ 0 := fun h => h_ne_zero_hyp_280 ((optionEquivLeft ℤ (Fin P.n)).injective (h.trans (map_zero _).symm))
    obtain ⟨k, hk⟩ : ∃ k, R.coeff k ≠ 0 := by
      by_contra core_arithmetic_eq_lem_7230
      push_neg at core_arithmetic_eq_lem_7230
      exact h_step_hyp_14068 (Polynomial.ext fun k => by simp [core_arithmetic_eq_lem_7230 k])
    have hq : QuotOfSize (G^[3] g) r (aeval r (R.coeff k)) := by
      have matrix_linear_le_lem_796 : Bounded2 (G^[3] g) (1 : MvPolynomial (Fin P.n) ℤ) := by
        have := mvpoly_poly_tot_deg_le_lem_60 (σ := Fin P.n) (g := G^[3] g) (m := 1) (by simpa using Nat.one_le_two_pow)
        simpa using this
      exact ⟨R.coeff k, 1, hRb.2 k, matrix_linear_le_lem_796, by simp, by simp⟩
    have h_step_hyp_61688 : AlgOfSize (G^[4] g) (P.x ∘ T) (aeval r (R.coeff k)) :=
      law.quot (G^[3] g) (Fin P.n) r _ hcard (fun l => artin_galois_prop_lem_3028 (hG.combinatorics_graph_le_lem_1586 (by norm_num) le_rfl)
        (hr l)) hq
    have hc0 := polynomial_rings_ne_zero_of_mvpoly_poly_lem_90 hind hk
    have hcz := hG.polynomial_rings_ne_zero_lem_4 hT.1.1 (hle 5 (by norm_num)) hz h_step_hyp_61688 hc0
    have h_le_hyp_3174 : ∀ l, r l ∈ z.A := fun l => hmem 2 (by norm_num) _ (hr l)
    obtain ⟨-, h_exp_le_hyp_16⟩ := polynomial_rings_mem_of_mvpoly_poly_lem_264 z r h_le_hyp_3174 (R.coeff k)
    have h_step_hyp_40776 : ∃ k, aeval w (R.coeff k) ≠ 0 := by
      refine ⟨k, ?_⟩
      intro h0
      have : z.val (aeval r (R.coeff k)) = 0 := by rw [h_exp_le_hyp_16]; exact h0
      rw [this, zero_mul] at hcz
      exact zero_ne_one hcz
    have h_step_hyp_34816 : ∀ o : Option (Fin P.n), o.elim (P.x b) r ∈ z.A := by
      rintro (_ | l)
      · exact hmem 0 (by norm_num) _ (hP.2.2.1 b)
      · exact h_le_hyp_3174 l
    have h_eq_hyp_9734 : (fun o : Option (Fin P.n) => z.val (o.elim (P.x b) r)) = fun o => o.elim (z.val (P.x b)) w := by
      funext o
      cases o <;> rfl
    have witt_subspace_prop_of_mvpoly_poly_lem_138 : R.eval₂ (aeval w).toRingHom (z.val (P.x b)) = 0 := by
      rw [polynomial_rings_eq_of_mvpoly_poly_lem_666, ← h_eq_hyp_9734]
      obtain ⟨-, core_arithmetic_eq_lem_15176⟩ := polynomial_rings_mem_of_mvpoly_poly_lem_264 z (fun o : Option (Fin P.n) => o.elim (P.x b) r) h_step_hyp_34816 H
      rw [← core_arithmetic_eq_lem_15176, h_mem_hyp_2294, h_step_hyp_8582]
    have h := hG.root (G^[3] g) F (Fin P.n) w (z.val (P.x b)) R hRb h_step_hyp_40776 witt_subspace_prop_of_mvpoly_poly_lem_138
    have val_fld_2790 : (0 : ℝ) ≤ G^[4] g := Nat.cast_nonneg _
    simp only [AbcStatement.ht, ← Finset.sum_div] at h
    have h2 := mul_le_mul_of_nonneg_right h hd.le
    rw [div_mul_cancel₀ _ hd.ne'] at h2
    calc logHeight₁ (z.val (P.x b)) ≤ G (G^[3] g) * (1 + (∑ l, logHeight₁ (w l)) / finrank ℚ F) * finrank ℚ F := h2
      _ = G^[4] g * (finrank ℚ F + ∑ l, logHeight₁ (w l)) := by
        rw [show G (G^[3] g) = G^[4] g from rfl]
        field_simp
  have hw : ∀ l, logHeight₁ (w l) ≤ logHeight (z.val ∘ f) := fun l => by
    by_cases h0 : f 0 = 0
    · have : w l = 0 := by simp [h_step_hyp_24272, h_step_hyp_22344, h0, h_step_hyp_8582]
      rw [this, logHeight₁_zero]
      exact logHeight_nonneg _
    · have core_arithmetic_eq_zero_lem_46 := hG.polynomial_rings_ne_zero_lem_4 hT.1.1 (hle 1 (by norm_num)) hz (hf 0) h0
      have hfA : ∀ i, f i ∈ z.A := fun i => hmem 0 (by norm_num) _ (hf i)
      have h_step_hyp_62490 : (f 0)⁻¹ ∈ z.A := hmem 1 (by norm_num) _ h_eq_hyp_1090
      have hq : w l = z.val (f l.succ) / z.val (f 0) := by
        simp only [h_step_hyp_24272, h_step_hyp_22344, Function.comp_apply, div_eq_mul_inv]
        rw [artin_galois_mem_lem_24 z (hfA l.succ) h_step_hyp_62490, eq_inv_of_mul_eq_one_right core_arithmetic_eq_zero_lem_46]
      rw [hq, logHeight₁_div_eq_logHeight]
      have he : ![z.val (f l.succ), z.val (f 0)] = (z.val ∘ f) ∘ ![l.succ, 0] := by
        funext k
        fin_cases k <;> rfl
      rw [he]
      exact logHeight_comp_le _ _
  have hsum : ∑ l, logHeight₁ (w l) ≤ P.n * logHeight (z.val ∘ f) := by
    calc ∑ l, logHeight₁ (w l) ≤ ∑ _l : Fin P.n, logHeight (z.val ∘ f) := Finset.sum_le_sum fun l _ => hw l
      _ = P.n * logHeight (z.val ∘ f) := by simp
  set IsDiffOnDiffNormMemPred := logHeight (z.val ∘ f)
  set d : ℝ := (finrank ℚ F : ℝ)
  have h_eq_hyp_2402 : 0 ≤ IsDiffOnDiffNormMemPred := logHeight_nonneg _
  have val_fld_2790 : (0 : ℝ) ≤ G^[4] g := Nat.cast_nonneg _
  have matrix_linear_le_lem_796 : ∀ b, logHeight₁ (z.val (P.x b)) ≤ G^[4] g * (d + P.n * IsDiffOnDiffNormMemPred) := fun b =>
    (h_step_hyp_46074 b).trans (mul_le_mul_of_nonneg_left (by linarith) val_fld_2790)
  have h_le_hyp_7034 : logHeight (z.val ∘ P.x) ≤ (P.M + 1) * (G^[4] g * (d + P.n * IsDiffOnDiffNormMemPred)) := by
    calc logHeight (z.val ∘ P.x) ≤ ∑ b, logHeight₁ (z.val (P.x b)) := Arithmetic2.V.Bounded2.log_height_sum_le_lem_16 _
      _ ≤ ∑ _b : Fin (P.M + 1), G^[4] g * (d + P.n * IsDiffOnDiffNormMemPred) := Finset.sum_le_sum fun b _ => matrix_linear_le_lem_796 b
      _ = (P.M + 1) * (G^[4] g * (d + P.n * IsDiffOnDiffNormMemPred)) := by simp
  have h_le_hyp_2696 := abelian_heights_le_lem_322 hS hT.2.1 hT.2.2 (g := g)
  have hC : ((P.M : ℝ) + 1) * G^[4] g * (P.n + 1) ≤ G' g := by exact_mod_cast h_le_hyp_2696
  have core_arithmetic_le_lem_1142 : (0 : ℝ) ≤ P.n := Nat.cast_nonneg _
  have prop_fld_1538 : (0 : ℝ) ≤ P.M + 1 := by positivity
  have h_le_hyp_11054 : 0 ≤ d + IsDiffOnDiffNormMemPred := by linarith
  calc logHeight (z.val ∘ P.x) ≤ (P.M + 1) * (G^[4] g * (d + P.n * IsDiffOnDiffNormMemPred)) := h_le_hyp_7034
    _ ≤ ((P.M : ℝ) + 1) * G^[4] g * (P.n + 1) * (d + IsDiffOnDiffNormMemPred) := by
      have : d + P.n * IsDiffOnDiffNormMemPred ≤ (P.n + 1) * (d + IsDiffOnDiffNormMemPred) := by nlinarith
      have := mul_le_mul_of_nonneg_left this (mul_nonneg prop_fld_1538 val_fld_2790)
      nlinarith
    _ ≤ G' g * (d + IsDiffOnDiffNormMemPred) := mul_le_mul_of_nonneg_right hC h_le_hyp_11054

end Arithmetic2.PolynomialRingsNs1842
