module
public import Proofs.PolynomialRings.FieldSized2

@[expose] public section

noncomputable section
namespace Arithmetic2.V.EffectiveForm.Field
open MvPolynomial Finset

namespace PolynomialRingsNs1752

theorem artin_galois_prop_lem_3028 {g g' : ℕ} {τ K : Type} [CommRing K] {y : τ → K} {x : K} (h : AlgOfSize g y x)
    (hg : g ≤ g') : AlgOfSize g' y x := by
  obtain ⟨H, coeff_ne_zero_of_val_lem, ⟨IsPolyCoeffNatDegLePred6, hsum⟩, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := h
  exact ⟨H, coeff_ne_zero_of_val_lem, ⟨IsPolyCoeffNatDegLePred6.trans hg, hsum.trans (Nat.pow_le_pow_right two_pos hg)⟩, matrix_linear_eq_of_mvpoly_poly_lem_12⟩

theorem card_supp_le_of_mvpoly_poly_lem_30 {ι R : Type} [Fintype ι] [CommSemiring R] (P : MvPolynomial ι R) (D : ℕ)
    (hP : P.totalDegree ≤ D) : P.support.card ≤ (D + 1) ^ Fintype.card ι := by
  classical
  have hle : ∀ d ∈ P.support, ∀ i, d i ≤ D := fun d hd i =>
    ((monomial_le_degreeOf i hd).trans (degreeOf_le_totalDegree P i)).trans hP
  calc P.support.card ≤ (univ : Finset (ι → Fin (D + 1))).card := by
        refine card_le_card_of_injOn (fun d i => (⟨min (d i) D, by omega⟩ : Fin (D + 1)))
          (fun _ _ => mem_coe.2 (mem_univ _)) ?_
        intro d hd d' hd' heq
        ext i
        have h := congrFun heq i
        simp only [Fin.mk.injEq] at h
        have h1 := hle d hd i
        have h2 := hle d' hd' i
        omega
    _ = (D + 1) ^ Fintype.card ι := by simp

variable {K F : Type} [Field K] [Field F] (z : CoreArithmeticNs62 K F)

theorem polynomial_rings_eq_lem_4206 {x : K} (h : x ∈ z.A) : z.val x = z.φ ⟨x, h⟩ := by
  simp only [CoreArithmeticNs62.val, h, ↓reduceDIte]

theorem artin_galois_mem_lem_22 {x x' : K} (h : x ∈ z.A) (h' : x' ∈ z.A) : z.val (x + x') = z.val x + z.val x' := by
  rw [polynomial_rings_eq_lem_4206 z h, polynomial_rings_eq_lem_4206 z h', polynomial_rings_eq_lem_4206 z (add_mem h h'), ← map_add]; rfl

theorem artin_galois_mem_lem_24 {x x' : K} (h : x ∈ z.A) (h' : x' ∈ z.A) : z.val (x * x') = z.val x * z.val x' := by
  rw [polynomial_rings_eq_lem_4206 z h, polynomial_rings_eq_lem_4206 z h', polynomial_rings_eq_lem_4206 z (mul_mem h h'), ← map_mul]; rfl

theorem artin_galois_eq_zero_lem_6 : z.val 0 = 0 := by
  rw [polynomial_rings_eq_lem_4206 z (zero_mem _), ← map_zero z.φ]; rfl

theorem tensor_liouville_eq_zero_lem_2 : z.val 1 = 1 := by
  rw [polynomial_rings_eq_lem_4206 z (one_mem _), ← map_one z.φ]; rfl

theorem artin_galois_eq_zero_lem_8 {x : K} (h : x ∈ z.A) (n : ℕ) : z.val (x ^ n) = z.val x ^ n := by
  rw [polynomial_rings_eq_lem_4206 z h, polynomial_rings_eq_lem_4206 z (pow_mem h n), ← map_pow]; rfl

theorem sum_mem_lem_4 {α : Type} (s : Finset α) (f : α → K) (h : ∀ i ∈ s, f i ∈ z.A) :
    z.val (∑ i ∈ s, f i) = ∑ i ∈ s, z.val (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [artin_galois_eq_zero_lem_6]
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha, artin_galois_mem_lem_22 z (h a (mem_insert_self a s))
      (sum_mem fun i hi => h i (mem_insert_of_mem hi)), ih fun i hi => h i (mem_insert_of_mem hi)]

theorem prod_mem_lem_162 {α : Type} (s : Finset α) (f : α → K) (h : ∀ i ∈ s, f i ∈ z.A) :
    z.val (∏ i ∈ s, f i) = ∏ i ∈ s, z.val (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tensor_liouville_eq_zero_lem_2]
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha, artin_galois_mem_lem_24 z (h a (mem_insert_self a s))
      (prod_mem fun i hi => h i (mem_insert_of_mem hi)), ih fun i hi => h i (mem_insert_of_mem hi)]

theorem sum_le_lem_1208 {α : Type} (w : AbsoluteValue F ℝ) (hw : IsNonarchimedean w) {M : ℝ} (hM : 0 ≤ M)
    (s : Finset α) (f : α → F) (h : ∀ i ∈ s, w (f i) ≤ M) : w (∑ i ∈ s, f i) ≤ M := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hM
  | insert a s ha ih =>
    rw [sum_insert ha]
    exact (hw _ _).trans (max_le (h a (mem_insert_self a s)) (ih fun i hi => h i (mem_insert_of_mem hi)))

theorem sum_le_lem_16 {x M : ℝ} (m : ℕ) (hM : 1 ≤ M) (h : 1 < x → x ^ (m + 1) ≤ M * x ^ m) : x ≤ M := by
  by_contra hx
  replace hx := not_le.1 hx
  have h1 : 1 < x := hM.trans_lt hx
  have hp : 0 < x ^ m := pow_pos (zero_lt_one.trans h1) m
  have := h h1
  rw [pow_succ'] at this
  nlinarith [mul_lt_mul_of_pos_right hx hp]

theorem sum_mem_lem_926 (w : AbsoluteValue F ℝ) (m : ℕ) (c : ℕ → F) (x : F)
    (h : x ^ (m + 1) + ∑ k ∈ range (m + 1), c k * x ^ k = 0) :
    w x ^ (m + 1) = w (∑ k ∈ range (m + 1), c k * x ^ k) := by
  rw [← map_pow, eq_neg_of_add_eq_zero_left h, w.map_neg]

theorem sum_le_lem_856 (w : AbsoluteValue F ℝ) (n : ℕ) (c : ℕ → F) (x : F)
    (h : x ^ n + ∑ k ∈ range n, c k * x ^ k = 0) : w x ≤ max 1 (∑ k ∈ range n, w (c k)) := by
  obtain _ | m := n
  · simp at h
  refine sum_le_lem_16 m (le_max_left _ _) fun h1 => ?_
  rw [sum_mem_lem_926 w m c x h]
  calc w (∑ k ∈ range (m + 1), c k * x ^ k) ≤ ∑ k ∈ range (m + 1), w (c k) * w x ^ m := by
        refine (w.sum_le _ _).trans (sum_le_sum fun k hk => ?_)
        rw [map_mul, map_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1.le (Nat.lt_succ_iff.1 (mem_range.1 hk)))
          (w.nonneg _)
    _ = (∑ k ∈ range (m + 1), w (c k)) * w x ^ m := by rw [sum_mul]
    _ ≤ max 1 (∑ k ∈ range (m + 1), w (c k)) * w x ^ m :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg (w.nonneg _) _)

theorem polynomial_rings_le_of_sum_lem_2 (w : AbsoluteValue F ℝ) (hw : IsNonarchimedean w) (n : ℕ) (c : ℕ → F) (x : F)
    (h : x ^ n + ∑ k ∈ range n, c k * x ^ k = 0) {M : ℝ} (hM : 1 ≤ M) (hc : ∀ k ∈ range n, w (c k) ≤ M) :
    w x ≤ M := by
  obtain _ | m := n
  · simp at h
  refine sum_le_lem_16 m hM fun h1 => ?_
  rw [sum_mem_lem_926 w m c x h]
  refine sum_le_lem_1208 w hw (by positivity) _ _ fun k hk => ?_
  rw [map_mul, map_pow]
  exact mul_le_mul (hc k hk) (pow_le_pow_right₀ h1.le (Nat.lt_succ_iff.1 (mem_range.1 hk)))
    (pow_nonneg (w.nonneg _) _) (zero_le_one.trans hM)

theorem polynomial_rings_le_lem_1000 {G G' : ℕ → ℕ} (hL : Lift G G') (g : ℕ) : (G g + 1) ^ (g + 1) ≤ G' g ∧ G g ≤ G' g := by
  obtain ⟨⟨-, deriv_coeff_nat_deg_le_lem_6⟩, core_arithmetic_le_of_exp_norm_lem⟩ := hL
  have coreArithmeticDef_2274 : ∀ b, b + 2 ≤ G b := fun b => (Nat.le_self_pow (by omega) (b + 2)).trans (deriv_coeff_nat_deg_le_lem_6 b)
  have h2 : G (G g) ≤ G' g := by
    have h_step_hyp_53004 : G^[99] g = G^[97] (G^[2] g) := Function.iterate_add_apply G 97 2 g
    have hle : id ≤ G^[97] := Function.id_le_iterate_of_id_le (fun b => (Nat.le_add_right b 2).trans (coreArithmeticDef_2274 b)) 97
    exact (hle (G^[2] g)).trans (h_step_hyp_53004 ▸ core_arithmetic_le_of_exp_norm_lem g)
  refine ⟨le_trans ?_ ((deriv_coeff_nat_deg_le_lem_6 (G g)).trans h2), le_trans ?_ h2⟩
  · calc (G g + 1) ^ (g + 1) ≤ (G g + 2) ^ (g + 1) := Nat.pow_le_pow_left (by omega) _
      _ ≤ (G g + 2) ^ (G g + 2) := Nat.pow_le_pow_right (by omega) (by have := coreArithmeticDef_2274 g; omega)
  · have := coreArithmeticDef_2274 (G g); omega

end PolynomialRingsNs1752

open PolynomialRingsNs1752 in
theorem coeff_eq_lem_964 : PolynomialRingsNs1752 := by
  classical
  intro G G' hL hS E g γ ι _ _ c y ρ hc hy hρ hint
  obtain ⟨W, h_step_hyp_18768, IsPolyCoeffNatDegLePred6, h_step_hyp_40776, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := hS.2.2.2.2.2.2.2.2.2.2.1 E g γ ι c y ρ hc hy hρ hint
  obtain ⟨deriv_coeff_nat_deg_le_lem_6, h_step_hyp_40434⟩ := polynomial_rings_le_lem_1000 hL g
  set n := W.natDegree with hn
  set b : ℕ → (ι →₀ ℕ) → E.K := fun k a => ((W.coeff k).coeff a : E.K) with hb
  set S : Finset E.K := (range n).biUnion fun k => (W.coeff k).support.image (b k) with h_step_hyp_43226
  set N : ℕ := ∑ k ∈ range n, (W.coeff k).support.card with h_step_hyp_57466
  have hN : N + 1 ≤ (G g + 1) ^ (g + 1) := by
    have hX : 1 ≤ (G g + 1) ^ g := Nat.one_le_pow _ _ (by omega)
    have h_abs_le_hyp_192 : N ≤ n * (G g + 1) ^ g := by
      refine (sum_le_sum fun k _ => (card_supp_le_of_mvpoly_poly_lem_30 _ _ (h_step_hyp_40776 k).1).trans
        (Nat.pow_le_pow_right (by omega) hy.2.1)).trans ?_
      rw [sum_const, card_range, smul_eq_mul]
    calc N + 1 ≤ n * (G g + 1) ^ g + (G g + 1) ^ g := add_le_add h_abs_le_hyp_192 hX
      _ ≤ G g * (G g + 1) ^ g + (G g + 1) ^ g := by gcongr
      _ = (G g + 1) ^ (g + 1) := by rw [pow_succ]; ring
  have h_mem_hyp_3954 : ∀ k ∈ range n, ∀ a ∈ (W.coeff k).support, b k a ∈ S := fun k hk a ha =>
    mem_biUnion.2 ⟨k, hk, mem_image_of_mem _ ha⟩
  refine ⟨S, ⟨(card_biUnion_le.trans (sum_le_sum fun k _ => card_image_le)).trans (by omega), fun x hx => ?_⟩,
    fun x hx => ?_, ?_⟩
  · obtain ⟨k, -, hx⟩ := mem_biUnion.1 hx
    obtain ⟨a, -, rfl⟩ := mem_image.1 hx
    exact artin_galois_prop_lem_3028 ((h_step_hyp_40776 k).2 a) h_step_hyp_40434
  · obtain ⟨k, -, hx⟩ := mem_biUnion.1 hx
    obtain ⟨a, -, rfl⟩ := mem_image.1 hx
    exact SetLike.coe_mem _
  intro F _ z hSA hyA h_le_hyp_9082 w μ hμ h_mem_hyp_2228 h_step_hyp_22000
  have hrel : ρ ^ n + ∑ k ∈ range n, (∑ a ∈ (W.coeff k).support, b k a * ∏ i, y i ^ a i) * ρ ^ k = 0 := by
    have h := matrix_linear_eq_of_mvpoly_poly_lem_12
    rw [Polynomial.eval₂_eq_sum_range, sum_range_succ, ← hn, h_step_hyp_18768.coeff_natDegree, map_one, one_mul,
      add_comm] at h
    rw [← h]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_def, eval₂_eq', hb]
    rfl
  have h_poly_eq_hyp_4 : ∀ a : ι →₀ ℕ, ∏ i, y i ^ a i ∈ z.A := fun a => prod_mem fun i _ => pow_mem (hyA i) _
  have h_mvpoly_poly_mem_hyp_4 : ∀ k ∈ range n, ∀ a ∈ (W.coeff k).support, b k a ∈ z.A := fun k hk a ha => hSA _ (h_mem_hyp_3954 k hk a ha)
  have h_step_hyp_61688 : ∀ k ∈ range n, (∑ a ∈ (W.coeff k).support, b k a * ∏ i, y i ^ a i) ∈ z.A := fun k hk =>
    sum_mem fun a ha => mul_mem (h_mvpoly_poly_mem_hyp_4 k hk a ha) (h_poly_eq_hyp_4 a)
  set cF : ℕ → F := fun k => ∑ a ∈ (W.coeff k).support, z.val (b k a) * ∏ i, z.val (y i) ^ a i with hcF
  have h_sum_eq_hyp_40 : z.val ρ ^ n + ∑ k ∈ range n, cF k * z.val ρ ^ k = 0 := by
    rw [← artin_galois_eq_zero_lem_6 z, ← hrel, artin_galois_mem_lem_22 z (pow_mem h_le_hyp_9082 n) (sum_mem fun k hk => mul_mem (h_step_hyp_61688 k hk) (pow_mem h_le_hyp_9082 k)),
      artin_galois_eq_zero_lem_8 z h_le_hyp_9082, sum_mem_lem_4 z _ _ fun k hk => mul_mem (h_step_hyp_61688 k hk) (pow_mem h_le_hyp_9082 k)]
    congr 1
    refine sum_congr rfl fun k hk => ?_
    rw [artin_galois_mem_lem_24 z (h_step_hyp_61688 k hk) (pow_mem h_le_hyp_9082 k), artin_galois_eq_zero_lem_8 z h_le_hyp_9082,
      sum_mem_lem_4 z _ _ fun a ha => mul_mem (h_mvpoly_poly_mem_hyp_4 k hk a ha) (h_poly_eq_hyp_4 a)]
    congr 1
    refine sum_congr rfl fun a ha => ?_
    rw [artin_galois_mem_lem_24 z (h_mvpoly_poly_mem_hyp_4 k hk a ha) (h_poly_eq_hyp_4 a), prod_mem_lem_162 z _ _ fun i _ => pow_mem (hyA i) _]
    congr 1
    exact prod_congr rfl fun i _ => (artin_galois_eq_zero_lem_8 z (hyA i) _).symm
  have h_abs_hyp_36 : ∀ k ∈ range n, ∀ a ∈ (W.coeff k).support,
      w (z.val (b k a) * ∏ i, z.val (y i) ^ a i) ≤ μ := by
    intro k hk a ha
    rw [map_mul, map_prod]
    calc w (z.val (b k a)) * ∏ i, w (z.val (y i) ^ a i) ≤ μ * 1 := by
          refine mul_le_mul (h_mem_hyp_2228 _ (h_mem_hyp_3954 k hk a ha)) (prod_le_one₀ (fun i _ => w.nonneg _) fun i _ => ?_)
            (prod_nonneg fun i _ => w.nonneg _) (zero_le_one.trans hμ)
          rw [map_pow]
          exact pow_le_one₀ (w.nonneg _) (h_step_hyp_22000 i)
      _ = μ := mul_one μ
  refine ⟨?_, fun hw => polynomial_rings_le_of_sum_lem_2 w hw n cF _ h_sum_eq_hyp_40 hμ fun k hk =>
    sum_le_lem_1208 w hw (zero_le_one.trans hμ) _ _ (h_abs_hyp_36 k hk)⟩
  have hsum : ∑ k ∈ range n, w (cF k) ≤ N * μ := by
    calc ∑ k ∈ range n, w (cF k) ≤ ∑ k ∈ range n, ((W.coeff k).support.card : ℝ) * μ := by
          refine sum_le_sum fun k hk => (w.sum_le _ _).trans ((sum_le_sum (h_abs_hyp_36 k hk)).trans ?_)
          rw [sum_const, nsmul_eq_mul]
      _ = N * μ := by rw [← sum_mul, h_step_hyp_57466]; push_cast; rfl
  have h_dvd_hyp_186 : ((N : ℝ) + 1) ≤ G' g := by exact_mod_cast hN.trans deriv_coeff_nat_deg_le_lem_6
  calc w (z.val ρ) ≤ max 1 (∑ k ∈ range n, w (cF k)) := sum_le_lem_856 w n cF _ h_sum_eq_hyp_40
    _ ≤ (N + 1) * μ := max_le (by nlinarith [N.cast_nonneg (α := ℝ)]) (by nlinarith)
    _ ≤ G' g * μ := mul_le_mul_of_nonneg_right h_dvd_hyp_186 (zero_le_one.trans hμ)

end Arithmetic2.V.EffectiveForm.Field
