import Proofs.PolynomialRings.PolynomialRingsNs1842AbelianHeightsLe
import Proofs.WittSubspace.WittSubspaceNs188AbsLe912

noncomputable section
namespace Arithmetic2.PolynomialRingsNs1842
open AbcStatement NumberField MvPolynomial Module Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.SharpForm Arithmetic2.PolynomialRingsNs264 Arithmetic2.DivisorialModels Real
open Arithmetic2.CompleteVarieties Height
open Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960 (ConvexMeasurePermNs)

namespace PolynomialRingsNs708

private theorem abs_le_lem_2432 (n : ℕ) : n < 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; omega

private theorem polynomial_rings_le_lem_1326 {L L' : ℕ} (h : L ≤ L') : size L ≤ size L' :=
  Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos h)

private theorem polynomial_rings_le_lem_1386 (x : ℕ) : tower 2 x = 2 ^ 2 ^ x := rfl

private theorem polynomial_rings_le_lem_488 (g : ℕ) : g + 1 ≤ depth g := by
  have h : g + 1 ≤ 10 ^ 24 * (g + 2) ^ 2 := by
    have h1 : g + 1 ≤ (g + 2) ^ 2 := by nlinarith
    exact h1.trans (Nat.le_mul_of_pos_left _ (by positivity))
  rw [depth, polynomial_rings_le_lem_1386]
  generalize 10 ^ 24 * (g + 2) ^ 2 = y at h
  exact h.trans ((abs_le_lem_2432 y).le.trans (abs_le_lem_2432 _).le)

private theorem polynomial_rings_le_lem_1852 (g : ℕ) : g ≤ size (depth g) := by
  have h := polynomial_rings_le_lem_488 g
  unfold size
  generalize depth g = D at h ⊢
  exact (by omega : g ≤ D).trans ((abs_le_lem_2432 D).le.trans (abs_le_lem_2432 _).le)

private theorem polynomial_rings_le_lem_438 (D c : ℕ) (hc : 1 ≤ c) : D + c ^ 3 ≤ 2 ^ (2 ^ 2 ^ (D + c ^ 2) + 1) := by
  have norm_le_lem_26 : c ≤ c ^ 2 := by nlinarith
  have h_step_hyp_3686 : D ≤ D * c := Nat.le_mul_of_pos_right _ hc
  have h0 : D + c ^ 3 ≤ (D + c ^ 2) * c := by nlinarith
  generalize hm : D + c ^ 2 = m at h0
  have h1 : D + c ^ 3 ≤ m * m := h0.trans (Nat.mul_le_mul_left _ (by omega))
  have h2 : m * m < 2 ^ (m + m) := by rw [pow_add]; exact Nat.mul_self_lt_mul_self (abs_le_lem_2432 m)
  have h3 : m + m ≤ 2 ^ 2 ^ m + 1 := by
    have a := abs_le_lem_2432 m
    have b : 2 ^ (m + 1) ≤ 2 ^ 2 ^ m := Nat.pow_le_pow_right two_pos a
    rw [pow_succ] at b
    omega
  exact h1.trans (h2.le.trans (Nat.pow_le_pow_right two_pos h3))

private theorem polynomial_rings_le_lem_1436 (g : ℕ) : depth g + sumDef_256 (g + 1) 3 ≤ count_2 g := by
  unfold count_2 polynomialRingsDef_732 sumDef_256 size
  exact polynomial_rings_le_lem_438 _ _ (by omega)

private theorem polynomial_rings_le_lem_1378 (g : ℕ) : 2 ^ (depth g + sumDef_256 (g + 1) 2) ≤ polynomialRingsDef_732 g := by
  unfold polynomialRingsDef_732 size
  exact (abs_le_lem_2432 _).le

private theorem polynomial_rings_le_lem_994 (g n : ℕ) (hn : n ≤ g + 1) : (size (depth g) + 2) ^ (n + 3) ≤ polynomialRingsDef_732 g := by
  unfold polynomialRingsDef_732 size sumDef_256
  generalize depth g = D
  generalize hc : 1000 * (g + 1 + 1) = c
  have hS : 1 ≤ 2 ^ D := Nat.one_le_two_pow
  have h_step_hyp_6958 : 2 ≤ 2 ^ 2 ^ D := by
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ 2 ^ D := Nat.pow_le_pow_right two_pos hS
  have hb : 2 ^ 2 ^ D + 2 ≤ 2 ^ (2 ^ D + 1) := by rw [pow_succ]; omega
  have norm_le_lem_26 : 2 * (g + 4) ≤ 2 ^ c ^ 2 := by
    have h1 : 2 * (g + 4) ≤ c := by omega
    have h2 : c ≤ c ^ 2 := by nlinarith
    exact h1.trans (h2.trans (abs_le_lem_2432 _).le)
  calc (2 ^ 2 ^ D + 2) ^ (n + 3) ≤ (2 ^ (2 ^ D + 1)) ^ (n + 3) := Nat.pow_le_pow_left hb _
    _ = 2 ^ ((2 ^ D + 1) * (n + 3)) := by rw [← pow_mul]
    _ ≤ 2 ^ 2 ^ (D + c ^ 2) := by
      apply Nat.pow_le_pow_right two_pos
      rw [pow_add]
      calc (2 ^ D + 1) * (n + 3) ≤ (2 * 2 ^ D) * (g + 4) := Nat.mul_le_mul (by omega) (by omega)
        _ = 2 ^ D * (2 * (g + 4)) := by ring
        _ ≤ 2 ^ D * 2 ^ c ^ 2 := Nat.mul_le_mul_left _ norm_le_lem_26

private theorem polynomial_rings_le_lem_310 (g n : ℕ) (hn : n ≤ g + 1) : n * (size (depth g) + 1) ≤ 2 ^ polynomialRingsDef_732 g := by
  have h := polynomial_rings_le_lem_994 g n hn
  generalize size (depth g) = s at h ⊢
  generalize polynomialRingsDef_732 g = β at h ⊢
  have h1 : n ≤ (s + 2) ^ n := (abs_le_lem_2432 n).le.trans (Nat.pow_le_pow_left (by omega) n)
  have h2 : s + 1 ≤ (s + 2) ^ 3 := (Nat.le_succ _).trans (Nat.le_self_pow (by norm_num) _)
  calc n * (s + 1) ≤ (s + 2) ^ n * (s + 2) ^ 3 := Nat.mul_le_mul h1 h2
    _ = (s + 2) ^ (n + 3) := (pow_add _ _ _).symm
    _ ≤ β := h
    _ ≤ 2 ^ β := (abs_le_lem_2432 β).le

private theorem mvpoly_poly_iff_lem_148 {σ : Type} {b : ℕ} {P : MvPolynomial σ ℤ} : ConvexMeasurePermNs 2 b P ↔ Bounded2 b P :=
  ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

private theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {σ : Type} {b b' : ℕ} (h : b ≤ b') {P : MvPolynomial σ ℤ} (hP : Bounded2 b P) :
    Bounded2 b' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem polynomial_rings_prop_lem_950 {σ K : Type} [CommRing K] {y : σ → K} {f : K} {b L : ℕ} (hb : b ≤ size L)
    (h : AlgOfSize b y f) : Sized2 2 L y f :=
  let ⟨H, hH, hB, core_arithmetic_eq_lem_15176⟩ := h
  ⟨H, hH, mvpoly_poly_iff_lem_148.2 (witt_subspace_prop_of_mvpoly_poly_lem_190 hb hB), core_arithmetic_eq_lem_15176⟩

private theorem polynomial_rings_prop_lem_1752 {F : Type} [Field F] (𝒢 : Germ F) {a L k : ℕ} (hs : 𝒢.s ≤ a) (h_lt_hyp_154 : a ≤ L)
    (h : ¬ 𝒢.SchemesCurvesNs180 a 2 L k) : Exceptional (size (L + sumDef_256 a k)) (𝒢.z.val ∘ 𝒢.T) := by
  unfold Germ.SchemesCurvesNs180 at h
  push_neg at h
  obtain ⟨H, hH, hS, core_arithmetic_eq_lem_15176⟩ := h hs h_lt_hyp_154 le_rfl
  exact ⟨H, hH, mvpoly_poly_iff_lem_148.1 hS, core_arithmetic_eq_lem_15176⟩

private theorem schemes_curves_eq_lem_2352 {F : Type} [Field F] [NumberField F] (w : Place F) : w.bound 1 = 1 := by
  have h : w.norm (((1 : ℕ+) : ℕ) : F) = 1 := by
    rw [PNat.one_coe, Nat.cast_one]
    have h0 : w.norm (1 : F) ≠ 0 := fun h0 => one_ne_zero ((WittSubspaceNs188.inf_place_abs_iff_lem w 1).1 h0)
    have h1 := WittSubspaceNs188.core_arithmetic_le_of_sum_lem_2 w 1 1
    rw [mul_one] at h1
    exact mul_left_cancel₀ h0 (h1.symm.trans (mul_one _).symm)
  simp only [Place.bound, h, inv_one, max_self]

private theorem tensor_liouville_eq_zero_lem_2 {K F : Type} [Field K] [Field F] (z : CoreArithmeticNs62 K F) : z.val 1 = 1 := by
  unfold CoreArithmeticNs62.val
  rw [dif_pos z.A.one_mem]
  exact map_one z.φ

private theorem matrix_det_eq_lem_16 (P : Pair) (u : Fin P.n → P.K) : abelianHeightsDef_608 (fun i => P.deriv_sum_eq_of_coeff_lem i) u = P.matrixDetDef_90 u := by
  unfold abelianHeightsDef_608 Pair.matrixDetDef_90
  rw [← Matrix.det_transpose]
  rfl

private theorem log_height_finrank_le_lem_36 {F : Type} [Field F] [NumberField F] (P : Pair) (z : CoreArithmeticNs62 P.K F) (b : Fin (P.M + 1)) :
    logHeight₁ (z.val (P.x b)) ≤ logHeight (z.val ∘ P.x) := by
  rw [logHeight₁_eq_logHeight]
  have h : ![z.val (P.x b), 1] = (z.val ∘ P.x) ∘ ![b, 0] := by
    ext k
    fin_cases k
    · rfl
    · simp [P.x_zero, tensor_liouville_eq_zero_lem_2]
  rw [h]
  exact logHeight_comp_le _ _

def convex_measure_eq_lem_128 (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (hT : IsTranscendenceBasis ℚ (P.x ∘ T)) (hD : CoreArithmeticNs3310.IsWittSubspaceEqPred632 P T)
    {F : Type} [Field F] (z : CoreArithmeticNs62 P.K F) (hloc : MatrixLinearNs768.MatrixLinearNs82 z) (h_eq_hyp_7502 : Subfield.closure (z.A : Set P.K) = ⊤)
    (hmem : ∀ b, P.x b ∈ z.A) : Germ F where
  K := P.K
  s := P.n
  T := P.x ∘ T
  basis := hT
  D i := P.deriv_sum_eq_of_coeff_lem i
  dual i j := by
    show P.deriv_sum_eq_of_coeff_lem i (P.x (T j)) = _
    rw [hD j i]
    by_cases hij : i = j
    · simp [hij]
    · simp [hij, Ne.symm hij]
  z := z
  isLocal := hloc
  mvpoly_poly_exists_lem_126 := h_eq_hyp_7502
  mem i := hmem (T i)

end PolynomialRingsNs708

open PolynomialRingsNs708 in
theorem polynomial_rings_eq_lem_564 : PolynomialRingsNs1842.PolynomialRingsNs708 := by
  intro _ hSR h_step_hyp_50318 hCe h_le_hyp_10214 e err h_le_hyp_14450 g P T h_step_hyp_39190 h_le_hyp_15198 h_step_hyp_15350 F _ _ y hy
  obtain ⟨z, h_mem_hyp_1534, hzx, hloc, h_eq_hyp_7502⟩ := h_le_hyp_10214 P.K F (Fin (P.M + 1)) P.x y P.adjoin_x hy
  let 𝒢 := convex_measure_eq_lem_128 P T h_step_hyp_39190.1 h_step_hyp_15350 z hloc h_eq_hyp_7502 h_mem_hyp_1534
  have zmodDef_48 : 𝒢.z.val ∘ 𝒢.T = y ∘ T := funext fun i => congrFun hzx (T i)
  have hn : P.n ≤ g + 1 := h_step_hyp_39190.2.1
  have h_mem_hyp_16 := polynomial_rings_le_lem_488 g
  have h_step_hyp_3686 : depth g ≤ count_2 g := (Nat.le_add_right _ _).trans (polynomial_rings_le_lem_1436 g)
  by_cases h_le_hyp_13582 : 𝒢.SchemesCurvesNs180 (g + 1) 2 (depth g) 3
  swap
  · left
    obtain ⟨H, hH, hB, core_arithmetic_eq_lem_15176⟩ := polynomial_rings_prop_lem_1752 𝒢 hn h_mem_hyp_16 h_le_hyp_13582
    refine ⟨H, hH, witt_subspace_prop_of_mvpoly_poly_lem_190 ?_ hB, zmodDef_48 ▸ core_arithmetic_eq_lem_15176⟩
    exact (polynomial_rings_le_lem_1326 ((polynomial_rings_le_lem_1436 g).trans (Nat.le_succ _))).trans (Nat.le_add_left _ _)
  by_cases h_step_hyp_14068 : 𝒢.SchemesCurvesNs180 (count_2 g) 2 (count_2 g) 0
  swap
  · left
    obtain ⟨H, hH, hB, core_arithmetic_eq_lem_15176⟩ := polynomial_rings_prop_lem_1752 𝒢 (hn.trans (h_mem_hyp_16.trans h_step_hyp_3686)) le_rfl h_step_hyp_14068
    exact ⟨H, hH, witt_subspace_prop_of_mvpoly_poly_lem_190 (Nat.le_add_left _ _) hB, zmodDef_48 ▸ core_arithmetic_eq_lem_15176⟩
  obtain ⟨hfin, hcard⟩ := hCe P.K (Fin P.n) (size (depth g)) (P.x ∘ T) h_le_hyp_15198.2.1
  rw [Fintype.card_fin] at hcard
  have h_card_le_hyp_198 := hcard.trans (Nat.pow_le_pow_right two_pos (polynomial_rings_le_lem_994 g P.n hn))
  have hreg : ∀ f, AlgOfSize (size (depth g)) (P.x ∘ T) f → 𝒢.MatrixLinearNs2330 2 (depth g) f := fun f hf =>
    hSR F (Fin (P.M + 1)) 𝒢 (g + 1) 2 (depth g) P.x h_le_hyp_13582
      (fun b => ⟨h_mem_hyp_1534 b, polynomial_rings_prop_lem_950 (polynomial_rings_le_lem_1852 g) (h_le_hyp_15198.2.2.1 b)⟩) P.adjoin_x f
      (polynomial_rings_prop_lem_950 le_rfl hf)
  rcases h_le_hyp_14450 F 𝒢 (g + 1) (g + 1) (depth g) (polynomialRingsDef_732 g) hfin.toFinset hn h_le_hyp_13582 (polynomial_rings_le_lem_1378 g)
    (by have h := Set.ncard_eq_toFinset_card _ hfin; rw [h] at h_card_le_hyp_198; exact h_card_le_hyp_198)
    (fun u hu => hreg u ((Set.Finite.mem_toFinset hfin).1 hu)) with h_step_hyp_10822 | h_step_hyp_39358
  · left
    obtain ⟨H, hH, hB, core_arithmetic_eq_lem_15176⟩ := h_step_hyp_10822
    exact ⟨H, hH, witt_subspace_prop_of_mvpoly_poly_lem_190 (Nat.le_add_right _ _) hB, zmodDef_48 ▸ core_arithmetic_eq_lem_15176⟩
  right
  refine ⟨z, hzx, ⟨fun f hf => (hreg f hf).1, ?_, ?_⟩⟩
  · intro A B hAB hO w hw
    have hAs : A ⊆ {f | AlgOfSize (size (depth g)) (P.x ∘ T) f} := fun x hx => hAB x (Or.inl hx)
    have hBs : B ⊆ {f | AlgOfSize (size (depth g)) (P.x ∘ T) f} := fun x hx => hAB x (Or.inr hx)
    letI := (hfin.subset hAs).fintype
    letI := (hfin.subset hBs).fintype
    have h_step_hyp_61688 : Fintype.card A ≤ 2 ^ polynomialRingsDef_732 g := by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
      exact (Set.ncard_le_ncard hAs hfin).trans h_card_le_hyp_198
    have h_eq_hyp_5226 : Fintype.card B ≤ 2 ^ polynomialRingsDef_732 g := by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
      exact (Set.ncard_le_ncard hBs hfin).trans h_card_le_hyp_198
    have h_step_hyp_51620 : Fintype.card A + Fintype.card B ≤ count_2 g := by
      have : count_2 g = 2 ^ polynomialRingsDef_732 g + 2 ^ polynomialRingsDef_732 g := by rw [count_2, pow_succ]; ring
      omega
    have h_step_hyp_27916 : ∀ x, AlgOfSize (size (depth g)) (P.x ∘ T) x → 𝒢.MatrixLinearNs2330 2 (count_2 g) x := fun x hx =>
      ⟨(hreg x hx).1, polynomial_rings_prop_lem_950 (polynomial_rings_le_lem_1326 h_step_hyp_3686) hx⟩
    obtain ⟨j, -, hj⟩ := h_step_hyp_50318 F A B 𝒢 (count_2 g) (count_2 g) (fun x => (x : P.K)) (fun x => (x : P.K)) h_step_hyp_14068 h_step_hyp_51620
      (fun i => h_step_hyp_27916 i.1 (hAs i.2)) (fun j => h_step_hyp_27916 j.1 (hBs j.2))
      (fun O h_card_eq_hyp_80 => let ⟨b, hb, h1⟩ := hO O h_card_eq_hyp_80; ⟨⟨b, hb⟩, h1⟩) w 1
      (fun i => (hw i.1 i.2).trans (schemes_curves_eq_lem_2352 w).ge)
    exact ⟨j.1, j.2, hj⟩
  · intro N' ℓ hℓ hw
    have hF := h_step_hyp_39358 N' ℓ hℓ fun w => by
      obtain ⟨u, ⟨hu, matrix_eq_zero_lem_168⟩, hle⟩ := hw w
      have hJ' : abelianHeightsDef_608 𝒢.D u = P.matrixDetDef_90 u := matrix_det_eq_lem_16 P u
      refine ⟨u, fun i => Finset.mem_coe.2 ((Set.Finite.mem_toFinset hfin).2 (hu i)), ?_, ?_⟩
      · rw [hJ']; exact matrix_eq_zero_lem_168
      · rw [hJ']; exact hle
    have key : (1 / 2 ^ polynomialRingsDef_732 g : ℝ) * ∑ i, logHeight₁ (𝒢.z.val (𝒢.T i)) ≤
        1 / ((size (depth g) : ℝ) + 1) * logHeight (z.val ∘ P.x) := by
      show (1 / 2 ^ polynomialRingsDef_732 g : ℝ) * ∑ i : Fin P.n, logHeight₁ (z.val (P.x (T i))) ≤ _
      have h_ne_zero_hyp_280 : 0 ≤ logHeight (z.val ∘ P.x) := logHeight_nonneg _
      have hsum : ∑ i : Fin P.n, logHeight₁ (z.val (P.x (T i))) ≤ P.n * logHeight (z.val ∘ P.x) := by
        calc _ ≤ ∑ _i : Fin P.n, logHeight (z.val ∘ P.x) := Finset.sum_le_sum fun i _ => log_height_finrank_le_lem_36 P z (T i)
          _ = P.n * logHeight (z.val ∘ P.x) := by simp
      have hnb : (P.n : ℝ) * ((size (depth g) : ℝ) + 1) ≤ 2 ^ polynomialRingsDef_732 g := by
        have h := Nat.cast_le (α := ℝ) |>.2 (polynomial_rings_le_lem_310 g P.n hn)
        rwa [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat] at h
      have h2 : (0 : ℝ) < 2 ^ polynomialRingsDef_732 g := by positivity
      have hs1 : (0 : ℝ) < (size (depth g) : ℝ) + 1 := by
        have := Nat.cast_nonneg (α := ℝ) (size (depth g))
        linarith
      calc (1 / 2 ^ polynomialRingsDef_732 g : ℝ) * ∑ i : Fin P.n, logHeight₁ (z.val (P.x (T i)))
          ≤ 1 / 2 ^ polynomialRingsDef_732 g * (P.n * logHeight (z.val ∘ P.x)) :=
            mul_le_mul_of_nonneg_left hsum (by positivity)
        _ ≤ 1 / ((size (depth g) : ℝ) + 1) * logHeight (z.val ∘ P.x) := by
          rw [one_div_mul_eq_div, one_div_mul_eq_div, div_le_div_iff₀ h2 hs1]
          calc (P.n : ℝ) * logHeight (z.val ∘ P.x) * ((size (depth g) : ℝ) + 1)
              = logHeight (z.val ∘ P.x) * ((P.n : ℝ) * ((size (depth g) : ℝ) + 1)) := by ring
            _ ≤ logHeight (z.val ∘ P.x) * 2 ^ polynomialRingsDef_732 g := mul_le_mul_of_nonneg_left hnb h_ne_zero_hyp_280
    exact hF.trans (add_le_add (add_le_add key le_rfl) le_rfl)

end Arithmetic2.PolynomialRingsNs1842
