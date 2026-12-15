import Mathlib
import Proofs.ArtinGalois.ArtinGaloisNs1714PolynomialRingsNs756
import Proofs.CoreArithmetic.MatrixLinearNs610AbsLe1250

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinGaloisNs1714

namespace ArtinGaloisNs1170

open MatrixLinearNs610 PolynomialRingsNs360 TensorLiouvilleNs66 MvPolynomial

noncomputable section

attribute [local instance] Classical.propDecidable

theorem ideal_exists_of_mvpoly_poly_lem_12 {n : ℕ} {q : Ideal (MvPolynomial (Fin n) ℂ)} (hq : q.IsPrime) (F : MvPolynomial (Fin n) ℂ)
    (h : ∀ y ∈ PolynomialRingsNs360.mvpolyPolyDef_1024 q, aeval y F = 0) : F ∈ q := by
  have : F ∈ vanishingIdeal ℂ (zeroLocus ℂ q) := h
  rwa [vanishingIdeal_zeroLocus_eq_radical, hq.radical] at this

theorem mvpoly_poly_ideal_exists_lem_26 {n : ℕ} {q : Ideal (MvPolynomial (Fin n) ℂ)} (hq : q.IsPrime) : ∃ y, y ∈ PolynomialRingsNs360.mvpolyPolyDef_1024 q := by
  by_contra h
  push Not at h
  exact hq.ne_top ((Ideal.eq_top_iff_one q).2 (ideal_exists_of_mvpoly_poly_lem_12 hq 1 fun y hy => absurd hy (h y)))

def ConvexMeasureNs736 (phi : IsMvpolyPolyIffPred12) (N : ℕ) : MvPolynomial (Fin 2) ℚ := if h : 1 ≤ N then (phi N h).choose else 0

theorem artin_galois_iff_of_tot_deg_lem (phi : IsMvpolyPolyIffPred12) {N : ℕ} (h : 1 ≤ N) : (ConvexMeasureNs736 phi N).totalDegree ≤ 2 * N ^ 4 ∧
    ∀ x y : ℂ, aeval ![x, y] (ConvexMeasureNs736 phi N) = 0 ↔ IsPolynomialRingsExistsPred266 N x y := by
  unfold ConvexMeasureNs736; rw [dif_pos h]; exact (phi N h).choose_spec

theorem mvpoly_poly_tot_deg_le_lem_220 (phi : IsMvpolyPolyIffPred12) (N : ℕ) : (ConvexMeasureNs736 phi N).totalDegree ≤ 2 * N ^ 4 := by
  by_cases h : 1 ≤ N
  · exact (artin_galois_iff_of_tot_deg_lem phi h).1
  · unfold ConvexMeasureNs736; rw [dif_neg h]; simp

def mvpolyPolyMvpolyDef_246 {n : ℕ} (i k : Fin n) (P : MvPolynomial (Fin 2) ℚ) : MvPolynomial (Fin n) ℂ :=
  map (algebraMap ℚ ℂ) (rename ![i, k] P)

theorem artin_galois_eq_of_mvpoly_poly_lem_258 {n : ℕ} (i k : Fin n) (P : MvPolynomial (Fin 2) ℚ) (y : Fin n → ℂ) :
    aeval y (mvpolyPolyMvpolyDef_246 i k P) = aeval ![y i, y k] P := by
  unfold mvpolyPolyMvpolyDef_246
  rw [aeval_map_algebraMap, aeval_rename]
  have : y ∘ ![i, k] = ![y i, y k] := by
    funext j
    fin_cases j <;> rfl
  rw [this]

theorem tot_deg_le_of_mvpoly_poly_lem_362 {n : ℕ} (i k : Fin n) (P : MvPolynomial (Fin 2) ℚ) :
    (mvpolyPolyMvpolyDef_246 i k P).totalDegree ≤ P.totalDegree := by
  unfold mvpolyPolyMvpolyDef_246
  refine le_trans (b := (rename ![i, k] P).totalDegree) ?_ (totalDegree_rename_le _ _)
  unfold totalDegree
  exact Finset.sup_mono (support_map_subset _ _)

theorem coeff_mem_of_mvpoly_poly_lem_38 {n : ℕ} (K : IntermediateField ℚ ℂ) (i k : Fin n) (P : MvPolynomial (Fin 2) ℚ) (m : Fin n →₀ ℕ) :
    (mvpolyPolyMvpolyDef_246 i k P).coeff m ∈ (K : Set ℂ) := by
  unfold mvpolyPolyMvpolyDef_246
  rw [coeff_map]
  exact K.algebraMap_mem _

def gen {n : ℕ} (K : Set ℂ) (δ : ℕ) (p q' : Ideal (MvPolynomial (Fin n) ℂ)) : MvPolynomial (Fin n) ℂ :=
  if h : ∃ F : MvPolynomial (Fin n) ℂ, (F ∈ p ∧ F.totalDegree ≤ δ ∧ ∀ m, F.coeff m ∈ K) ∧ F ∉ q' then h.choose
  else 0

theorem coeff_tot_deg_le_of_mvpoly_poly_lem_32 {n : ℕ} (K : Set ℂ) (δ : ℕ) (p q' : Ideal (MvPolynomial (Fin n) ℂ))
    (h : gen K δ p q' ∉ q') : gen K δ p q' ∈ p ∧ (gen K δ p q').totalDegree ≤ δ ∧ ∀ m, (gen K δ p q').coeff m ∈ K := by
  unfold gen at h ⊢
  by_cases hx : ∃ F : MvPolynomial (Fin n) ℂ, (F ∈ p ∧ F.totalDegree ≤ δ ∧ ∀ m, F.coeff m ∈ K) ∧ F ∉ q'
  · rw [dif_pos hx]; exact hx.choose_spec.1
  · rw [dif_neg hx] at h; exact absurd q'.zero_mem h

theorem sum_prod_eq_lem_152 {n : ℕ} (K : Set ℂ) (δ : ℕ) (p q' : Ideal (MvPolynomial (Fin n) ℂ))
    (hx : ∃ F : MvPolynomial (Fin n) ℂ, (F ∈ p ∧ F.totalDegree ≤ δ ∧ ∀ m, F.coeff m ∈ K) ∧ F ∉ q') :
    gen K δ p q' ∈ p ∧ gen K δ p q' ∉ q' := by
  unfold gen; rw [dif_pos hx]; exact ⟨hx.choose_spec.1.1, hx.choose_spec.2⟩

def artinGaloisDef_1596 (ν : ℕ → ℕ) (A D n e : ℕ) : ℕ := 4 * A * D * ν (e ^ ex n ^ (n + 1))
def artinGaloisDef_540 (ν : ℕ → ℕ) (A B D n e : ℕ) : ℕ := artinGaloisDef_1596 ν A D n e ^ (32 * ackermannBound B)

theorem torus_fourier_ne_zero_lem_4 (n : ℕ) : ex n ^ (n + 1) ≠ 0 := by
  apply pow_ne_zero
  have : n + 8 ≤ ex n := by unfold ex; exact core_arithmetic_le_lem_5336 3 (n + 8)
  omega

theorem mono_le_lem_76 {ν : ℕ → ℕ} (hν : Monotone ν) (A D n : ℕ) : Monotone (artinGaloisDef_1596 ν A D n) := fun a b hab => by
  unfold artinGaloisDef_1596; exact Nat.mul_le_mul_left _ (hν (Nat.pow_le_pow_left hab _))

theorem artin_galois_le_lem_2322 {ν : ℕ → ℕ} (hν : ∀ x, x ≤ ν x) {A D : ℕ} (hA : 1 ≤ A) (hD : 1 ≤ D) (n e : ℕ) :
    e ≤ artinGaloisDef_1596 ν A D n e := by
  unfold artinGaloisDef_1596
  have h1 : e ≤ e ^ ex n ^ (n + 1) := Nat.le_self_pow (torus_fourier_ne_zero_lem_4 n) e
  have h2 : 1 ≤ 4 * A * D := by
    have := Nat.mul_le_mul (Nat.mul_le_mul (show 1 ≤ 4 by norm_num) hA) hD
    simpa using this
  calc e ≤ ν (e ^ ex n ^ (n + 1)) := h1.trans (hν _)
    _ = 1 * ν (e ^ ex n ^ (n + 1)) := (one_mul _).symm
    _ ≤ 4 * A * D * ν (e ^ ex n ^ (n + 1)) := Nat.mul_le_mul_right _ h2

theorem sqrt_norm_sum_le_lem (n : ℕ) : (n + 1) ^ 2 ≤ 2 ^ (n + 10) := by
  have key : ∀ n : ℕ, (n + 5) ^ 2 ≤ 2 ^ (n + 5) := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [show n + 1 + 5 = (n + 5) + 1 by omega, pow_succ 2 (n + 5)]
      have h1 : (n + 5 + 1) ^ 2 ≤ 2 * (n + 5) ^ 2 := by ring_nf; nlinarith [sq_nonneg n]
      omega
  calc (n + 1) ^ 2 ≤ (n + 5) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    _ ≤ 2 ^ (n + 5) := key n
    _ ≤ 2 ^ (n + 10) := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem artin_galois_prop_of_mvpoly_poly_lem_256 {g : ℕ → ℕ} (hg : ∀ x, x ≤ g x) (δ : ℕ) : ∀ j, δ ≤ g^[j] δ
  | 0 => le_rfl
  | j + 1 => by rw [Function.iterate_succ_apply']; exact (artin_galois_prop_of_mvpoly_poly_lem_256 hg δ j).trans (hg _)

theorem artin_galois_prop_of_mvpoly_poly_lem_350 {n : ℕ} {K : Set ℂ} {e e' : ℕ} {q : Ideal (MvPolynomial (Fin n) ℂ)} (h : IsMvpolyPolyExistsPred94 K e q)
    (he : e ≤ e') : IsMvpolyPolyExistsPred94 K e' q := by
  unfold IsMvpolyPolyExistsPred94 at h ⊢
  intro S hS
  obtain ⟨G, hG, h0, hd, core_arithmetic_eq_lem_15176, hc⟩ := h S hS
  exact ⟨G, hG, h0, hd.trans he, core_arithmetic_eq_lem_15176, hc⟩

theorem artin_galois_eq_lem_2160 {X Y : ℝ} {x : ℂ} (h : ArtinGaloisNs2718 X x) (hXY : X ≤ Y) : ArtinGaloisNs2718 Y x := by
  unfold ArtinGaloisNs2718 at h ⊢
  obtain ⟨τ, a, b, c, e1, e2, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662⟩ := h
  exact ⟨τ, a, b, c, e1, e2, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662.trans hXY⟩

end

end ArtinGaloisNs1170

open MatrixLinearNs610 PolynomialRingsNs360 TensorLiouvilleNs66 MvPolynomial ArtinGaloisNs1170

attribute [local instance] Classical.propDecidable in
theorem matrix_linear_prop_lem_2282 : IsMvpolyPolyIdealExistsPred136 → IsMvpolyPolyIdealExistsPred44 → IsMvpolyPolyIffPred12 → IsMvpolyPolyIdealExistsPred32 → IsMvpolyPolyIdealLePred18 := by
  intro tree matrix_linear_le_lem_2040 phi matrix_linear_prop_of_submodule_bij_lem A B ν n δ D K p hyp hFG h_discr_nat_deg_le_hyp h_step_hyp_41138 h_eq_hyp_4572
  have hA : 1 ≤ A := hyp.one
  have hD : 1 ≤ D := by
    obtain ⟨r, t, K₀, -, hfd, hfr, -⟩ := hFG
    have := Module.finrank_pos (R := PolynomialRingsNs360.C.MatrixLinearNs972 t) (M := K₀)
    omega
  have hk : 1 ≤ ackermannBound B := Nat.succ_le_of_lt (by unfold ackermannBound; positivity)
  have h_step_hyp_33630 : ∀ e, e ≤ artinGaloisDef_1596 ν A D n e := artin_galois_le_lem_2322 hyp.le hA hD n
  have h_mem_hyp_500 : Monotone (artinGaloisDef_1596 ν A D n) := mono_le_lem_76 hyp.mono A D n
  have hfm : Monotone (artinGaloisDef_540 ν A B D n) := fun a b hab => Nat.pow_le_pow_left (h_mem_hyp_500 hab) _
  have hfl : ∀ x, x ≤ artinGaloisDef_540 ν A B D n x := fun x =>
    (h_step_hyp_33630 x).trans (Nat.le_self_pow (by omega) _)
  have hg : (fun e => artinGaloisDef_540 ν A B D n e ^ 2 ^ (n + 5)) = core_arithmetic_prop_lem_1306 ν A B D n := by
    funext e
    show (artinGaloisDef_1596 ν A D n e ^ (32 * ackermannBound B)) ^ 2 ^ (n + 5) = artinGaloisDef_1596 ν A D n e ^ (ackermannBound B * 2 ^ (n + 10))
    have hex : 32 * ackermannBound B * 2 ^ (n + 5) = ackermannBound B * 2 ^ (n + 10) := by
      rw [pow_add 2 n 10, pow_add 2 n 5]; ring
    rw [← pow_mul, hex]
  have h_exists_hyp_216 : ∀ x, x ≤ core_arithmetic_prop_lem_1306 ν A B D n x := fun x => by
    show x ≤ artinGaloisDef_1596 ν A D n x ^ (ackermannBound B * 2 ^ (n + 10))
    exact (h_step_hyp_33630 x).trans (Nat.le_self_pow (Nat.mul_pos (by omega) (by positivity)).ne' _)
  have hsep : ∀ e q', δ ≤ e → q'.IsPrime → IsMvpolyPolyExistsPred94 (K : Set ℂ) e q' →
      ∃ Fs : Finset (MvPolynomial (Fin n) ℂ), Fs.card ≤ artinGaloisDef_540 ν A B D n e ∧
        (∀ F ∈ Fs, ArtinGaloisNs2186 (K : Set ℂ) (artinGaloisDef_540 ν A B D n e) Finset.univ F ∧ F ∉ q') ∧
          ∀ q ∈ {q | OptimalWithin defect p q}, q' < q → ∃ F ∈ Fs, F ∈ q := by
    intro e q' he hq' IsPolyCoeffNatDegLePred6
    have h_le_hyp_8736 : 2 ≤ artinGaloisDef_1596 ν A D n e := (h_step_hyp_41138.trans he).trans (h_step_hyp_33630 e)
    have hW : artinGaloisDef_1596 ν A D n e ≤ artinGaloisDef_1596 ν A D n e ^ (2 * ackermannBound B) := Nat.le_self_pow (by omega) _
    set V := artinGaloisDef_1596 ν A D n e with h_step_hyp_56340
    set W := V ^ (2 * ackermannBound B) with h_eq_hyp_5796
    have hX : artinGaloisDef_1172 ν A B D n e = W := rfl
    have hfe : artinGaloisDef_540 ν A B D n e = V ^ (32 * ackermannBound B) := rfl
    have h_le_hyp_1454 : W ^ 16 ≤ artinGaloisDef_540 ν A B D n e := by
      rw [hfe, h_eq_hyp_5796, ← pow_mul]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    have h_eq_hyp_4844 : 2 ≤ W := h_le_hyp_8736.trans hW
    let T : Finset (MvPolynomial (Fin n) ℂ) :=
      (Finset.univ ×ˢ Finset.univ ×ˢ Finset.range (W + 1)).image
        (fun x : Fin n × Fin n × ℕ => mvpolyPolyMvpolyDef_246 x.1 x.2.1 (ConvexMeasureNs736 phi x.2.2))
    refine ⟨(insert (gen (K : Set ℂ) δ p q') T).filter (· ∉ q'), ?_, ?_, ?_⟩
    ·
      have hn : n ≤ W := h_discr_nat_deg_le_hyp.trans (he.trans ((h_step_hyp_33630 e).trans hW))
      calc ((insert (gen (K : Set ℂ) δ p q') T).filter (· ∉ q')).card
          ≤ (insert (gen (K : Set ℂ) δ p q') T).card := Finset.card_filter_le _ _
        _ ≤ T.card + 1 := Finset.card_insert_le _ _
        _ ≤ n * (n * (W + 1)) + 1 := by
          have h : T.card ≤ (Finset.univ ×ˢ Finset.univ ×ˢ Finset.range (W + 1)).card := Finset.card_image_le
          simp only [Finset.card_product, Finset.card_univ, Fintype.card_fin, Finset.card_range] at h
          omega
        _ ≤ W * (W * (W + 1)) + 1 := by gcongr
        _ ≤ W ^ 16 := by
          have h3 : W * (W * (W + 1)) + 1 ≤ W ^ 4 := by
            have a1 : 2 * W ^ 3 ≤ W * W ^ 3 := Nat.mul_le_mul_right _ h_eq_hyp_4844
            have a2 : 2 * W ^ 2 ≤ W * W ^ 2 := Nat.mul_le_mul_right _ h_eq_hyp_4844
            have a3 : 2 * W ≤ W * W := Nat.mul_le_mul_right _ h_eq_hyp_4844
            have e1 : W * W ^ 3 = W ^ 4 := by ring
            have e2 : W * W ^ 2 = W ^ 3 := by ring
            have matrix_linear_eq_lem_9940 : W * (W * (W + 1)) = W ^ 3 + W * W := by ring
            have matrix_linear_eq_lem_662 : W * W = W ^ 2 := by ring
            rw [matrix_linear_eq_lem_9940]; rw [e1] at a1; rw [e2] at a2; rw [matrix_linear_eq_lem_662] at a3 ⊢
            omega
          exact h3.trans (Nat.pow_le_pow_right (by omega) (by norm_num))
        _ ≤ artinGaloisDef_540 ν A B D n e := h_le_hyp_1454
    · intro F hF
      rw [Finset.mem_filter] at hF
      obtain ⟨hF, hnq⟩ := hF
      have coeff_ne_zero_of_val_lem : F ≠ 0 := fun h0 => hnq (h0 ▸ q'.zero_mem)
      rcases Finset.mem_insert.1 hF with rfl | hT
      · obtain ⟨-, hd, hc⟩ := coeff_tot_deg_le_of_mvpoly_poly_lem_32 (K : Set ℂ) δ p q' hnq
        refine ⟨⟨coeff_ne_zero_of_val_lem, hd.trans (he.trans (hfl e)), Finset.subset_univ _, hc⟩, hnq⟩
      · obtain ⟨⟨i, k', N⟩, hmem, rfl⟩ := Finset.mem_image.1 hT
        have hN : N ≤ W := by
          simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_range, true_and] at hmem
          omega
        refine ⟨⟨coeff_ne_zero_of_val_lem, ?_, Finset.subset_univ _, coeff_mem_of_mvpoly_poly_lem_38 K i k' _⟩, hnq⟩
        calc (mvpolyPolyMvpolyDef_246 i k' (ConvexMeasureNs736 phi N)).totalDegree ≤ 2 * N ^ 4 := (tot_deg_le_of_mvpoly_poly_lem_362 _ _ _).trans (mvpoly_poly_tot_deg_le_lem_220 phi N)
          _ ≤ 2 * W ^ 4 := by gcongr
          _ ≤ W ^ 16 := by
            have h5 : 2 * W ^ 4 ≤ W ^ 5 := by
              rw [pow_succ, mul_comm 2]; exact Nat.mul_le_mul_left _ h_eq_hyp_4844
            exact h5.trans (Nat.pow_le_pow_right (by omega) (by norm_num))
          _ ≤ artinGaloisDef_540 ν A B D n e := h_le_hyp_1454
    · intro q hq hlt
      have h_step_hyp_56282 : OptimalWithin defect p q := hq
      unfold OptimalWithin at h_step_hyp_56282
      obtain ⟨hqp, hpq, h_step_hyp_51478⟩ := h_step_hyp_56282
      by_cases hpq' : p ≤ q'
      · have hd := h_step_hyp_51478 q' hq' hpq' hlt
        obtain ⟨i, k', N, hN, core_arithmetic_eq_lem_7230, hnot⟩ :=
          matrix_linear_le_lem_2040 A B ν n e D K q' q hyp hFG (h_step_hyp_41138.trans he) hq' hqp hlt.le IsPolyCoeffNatDegLePred6 hd
        have hN1 : 1 ≤ N := by
          by_contra h0
          obtain ⟨y, hy⟩ := mvpoly_poly_ideal_exists_lem_26 hqp
          obtain ⟨τ, τ', h1, -, -⟩ := core_arithmetic_eq_lem_7230 y hy
          have h2 : (0 : ℝ) < (τ' : ℂ).im := τ'.2
          rw [h1, show N = 0 by omega] at h2
          simp at h2
        have hspec := (artin_galois_iff_of_tot_deg_lem phi hN1).2
        refine ⟨mvpolyPolyMvpolyDef_246 i k' (ConvexMeasureNs736 phi N), ?_, ?_⟩
        · rw [Finset.mem_filter]
          refine ⟨Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨(i, k', N), ?_, rfl⟩), ?_⟩
          · simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_range, true_and]
            rw [← hX]; omega
          · intro hmem
            apply hnot
            intro y hy
            rw [← hspec, ← artin_galois_eq_of_mvpoly_poly_lem_258]
            exact hy _ hmem
        · exact ideal_exists_of_mvpoly_poly_lem_12 hqp _ fun y hy => by rw [artin_galois_eq_of_mvpoly_poly_lem_258, hspec]; exact core_arithmetic_eq_lem_7230 y hy
      · have hx : ∃ F : MvPolynomial (Fin n) ℂ,
            (F ∈ p ∧ F.totalDegree ≤ δ ∧ ∀ m, F.coeff m ∈ (K : Set ℂ)) ∧ F ∉ q' := by
          by_contra coeff_ne_zero_of_val_lem
          push Not at coeff_ne_zero_of_val_lem
          apply hpq'
          unfold IsMvpolyPolyAbsExistsPred30 at h_eq_hyp_4572
          rw [h_eq_hyp_4572]
          exact (Ideal.radical_mono (Ideal.span_le.2 fun F hF => coeff_ne_zero_of_val_lem F hF)).trans hq'.radical.le
        obtain ⟨hg1, hg2⟩ := sum_prod_eq_lem_152 (K : Set ℂ) δ p q' hx
        exact ⟨gen (K : Set ℂ) δ p q', Finset.mem_filter.2 ⟨Finset.mem_insert_self _ _, hg2⟩, hpq hg1⟩
  obtain ⟨hfin, hcard, IsPolyCoeffNatDegLePred6⟩ := tree n δ K (artinGaloisDef_540 ν A B D n) {q | OptimalWithin defect p q} h_discr_nat_deg_le_hyp h_step_hyp_41138 hfm hfl
    (fun q hq => by have h_step_hyp_56282 : OptimalWithin defect p q := hq; unfold OptimalWithin at h_step_hyp_56282; exact h_step_hyp_56282.1) hsep
  rw [hg] at hcard IsPolyCoeffNatDegLePred6
  set u := (core_arithmetic_prop_lem_1306 ν A B D n)^[n + 1] δ with hu
  have h_le_hyp_8266 : δ ≤ u := artin_galois_prop_of_mvpoly_poly_lem_256 h_exists_hyp_216 δ (n + 1)
  have hu1 : 1 ≤ u := by omega
  have hω : (core_arithmetic_prop_lem_1306 ν A B D n)^[n + 2] δ = core_arithmetic_prop_lem_1306 ν A B D n u := Function.iterate_succ_apply' _ _ _
  have h_le_hyp_6386 : 1 ≤ artinGaloisDef_1596 ν A D n u := hu1.trans (h_step_hyp_33630 u)
  have h_eq_hyp_2426 : core_arithmetic_prop_lem_1306 ν A B D n u = artinGaloisDef_1596 ν A D n u ^ (ackermannBound B * 2 ^ (n + 10)) := rfl
  have hb1 : u ^ (n + 1) ^ 2 ≤ core_arithmetic_prop_lem_1306 ν A B D n u := by
    rw [h_eq_hyp_2426]
    calc u ^ (n + 1) ^ 2 ≤ artinGaloisDef_1596 ν A D n u ^ (n + 1) ^ 2 := Nat.pow_le_pow_left (h_step_hyp_33630 u) _
      _ ≤ artinGaloisDef_1596 ν A D n u ^ (ackermannBound B * 2 ^ (n + 10)) := Nat.pow_le_pow_right h_le_hyp_6386
          ((sqrt_norm_sum_le_lem n).trans (Nat.le_mul_of_pos_left _ (by omega)))
  have hb2 : (2 * A * D * u) ^ ackermannBound B ≤ core_arithmetic_prop_lem_1306 ν A B D n u := by
    rw [h_eq_hyp_2426]
    have h1 : 2 * A * D * u ≤ artinGaloisDef_1596 ν A D n u := by
      unfold artinGaloisDef_1596
      have hu' : u ≤ ν (u ^ ex n ^ (n + 1)) := (Nat.le_self_pow (torus_fourier_ne_zero_lem_4 n) u).trans (hyp.le _)
      exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by norm_num))) hu'
    calc (2 * A * D * u) ^ ackermannBound B ≤ artinGaloisDef_1596 ν A D n u ^ ackermannBound B := Nat.pow_le_pow_left h1 _
      _ ≤ artinGaloisDef_1596 ν A D n u ^ (ackermannBound B * 2 ^ (n + 10)) := Nat.pow_le_pow_right h_le_hyp_6386
          (Nat.le_mul_of_pos_right _ (by positivity))
  rw [hω]
  unfold FewOptimal
  refine ⟨hfin, hcard.trans hb1, fun q hq => ?_⟩
  have h_step_hyp_56282 : OptimalWithin defect p q := hq
  have hqp : q.IsPrime := by unfold OptimalWithin at h_step_hyp_56282; exact h_step_hyp_56282.1
  have h_diff_hyp_96 := IsPolyCoeffNatDegLePred6 q h_step_hyp_56282
  obtain ⟨abs_eq_lem_1044, absDef_164⟩ := matrix_linear_prop_of_submodule_bij_lem A B n u D K q hA hyp.abc hFG hu1 hqp h_diff_hyp_96
  exact ⟨artin_galois_prop_of_mvpoly_poly_lem_350 h_diff_hyp_96 ((h_exists_hyp_216 u)), fun i c hc hx => artin_galois_eq_lem_2160 (abs_eq_lem_1044 i c hc hx) (by exact_mod_cast hb2),
    fun i k N h1 h2 => (absDef_164 i k N h1 h2).trans hb2⟩

end ArtinGaloisNs1714
