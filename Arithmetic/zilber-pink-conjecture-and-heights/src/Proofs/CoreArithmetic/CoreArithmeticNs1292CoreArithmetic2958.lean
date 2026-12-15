import Mathlib
import Proofs.CoreArithmetic.CoreArithmeticNs1292CoreArithmetic2896

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace MatrixLinearNs610.K.CoreArithmeticNs1292

open Metric Set Module

variable {X V : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ X] in
theorem core_arithmetic_prop_lem_2958 {C : CoreArithmeticNs812 X} {α α' : ℕ} {ξ : X → X →L[ℝ] X} (h : MatrixLinearNs2216 C α ξ) (hα : α ≤ α') :
    MatrixLinearNs2216 C α' ξ := by
  obtain ⟨ρ, h1, h2⟩ := h.matrix_linear_prop_lem_1924
  exact ⟨h.smooth, h.bij, fun g hg e => .mono hα (h.frame g hg e), ⟨ρ, .mono hα h1, h2⟩, h.sep⟩

theorem core_arithmetic_prop_of_finrank_compact_lem (h1 : CoreArithmeticNs124) (h_step_hyp_34306 : DiffDerivBijStruct) (h2b : DerivBijStruct) (h_step_hyp_60864 : CoreArithmeticStruct48) (h_step_hyp_50878 : ContStruct10) (h5 : PolynomialRingsNs556) (C : CoreArithmeticNs812 X)
    (M α K : ℕ) (b : ℕ → ℕ) (ξ : X → X →L[ℝ] X) (c : X → ℂ) (F' : X → V) (E : Finset X)
    (hM : 10 ≤ M) (hX : finrank ℝ X ≤ M) (hα2 : 2 ≤ α) (hα : α ≤ 3 * M ^ 2) (hb : Monotone b)
    (h_step_hyp_35992 : IsFinrankLePred52 C b) (hN : MatrixLinearNs2216 C α ξ) (hFI : PolynomialRingsNs1144 C α ξ K c) (hF : IsCoreArithmeticEqPred2632 C α F')
    (hdim : finrank ℝ V + 1 = finrank ℝ X) (MatrixLinearNs650 : Set X) (hKc : IsCompact MatrixLinearNs650) (hKU : MatrixLinearNs650 ⊆ C.U)
    (h_mem_hyp_3330 : ∀ x ∈ C.U, F' x = 0 → x ∈ MatrixLinearNs650)
    (hinj : ∀ x ∈ C.U, ∀ ζ, fderiv ℝ F' x ζ = 0 → fderiv ℝ c x ζ = 0 → ζ = 0)
    (hE : ∀ x ∈ E, x ∈ C.U ∧ F' x = 0 ∧ Function.Surjective (fderiv ℝ F' x)) :
    ∃ (n : ℕ) (a a' : Fin n → ℝ) (σ : Fin n → ℝ → X), n ≤ b (M ^ 9) ∧
      (∀ x ∈ E, ∃ j, ∃ t ∈ Ioo (a j) (a' j), σ j t = x) ∧
      ∀ j, ContinuousOn (σ j) (Icc (a j) (a' j)) ∧
        (∀ t ∈ Icc (a j) (a' j), σ j t ∈ C.U ∧ F' (σ j t) = 0) ∧
        ∃ (κ' h_step_hyp_61990 : ℝ → ℂ) (Φ Φ' : ℝ → ℝ), ∀ t ∈ Ioo (a j) (a' j),
          HasDerivAt (fun s => c (σ j s)) (κ' t) t ∧ HasDerivAt κ' (h_step_hyp_61990 t) t ∧ κ' t ≠ 0 ∧
          HasDerivAt Φ (Φ' t) t ∧ |(h_step_hyp_61990 t / κ' t).im| ≤ Φ' t ∧ |Φ t| ≤ α * K + 3 := by
  classical
  obtain ⟨μ, A, k, g, hk, h_finrank_hyp_26, hμ, hA, hg, h_step_hyp_20834⟩ := hFI.ex
  have hS := hN.smooth
  obtain ⟨t, ht, h_step_hyp_16722⟩ := ((h1 X C).2.2.1 V (α + α) (fun x => (fderiv ℝ F' x).comp (ξ x))
    (fun e => deriv_eq_lem_330 h1 hN hF e)).2 hdim
  obtain ⟨N, h_step_hyp_57466⟩ : ∃ N, N = M ^ 3 := ⟨_, rfl⟩
  have h_le_hyp_15236 : 2 * α ≤ N := by rw [h_step_hyp_57466]; nlinarith
  have h_le_hyp_700 : IsCoreArithmeticEqPred2632 C (6 * N) t := core_arithmetic_prop_lem_1040 ht (by
    calc finrank ℝ X * (α + α) ≤ M * (3 * M ^ 2 + 3 * M ^ 2) := by gcongr
      _ = 6 * N := by rw [h_step_hyp_57466]; ring)
  set T : X → X := fun x => ξ x (t x) with hT
  have val_fld_2864 : ∀ x, fderiv ℝ F' x (T x) = 0 := fun x => (h_step_hyp_16722 x).1
  have h_ne_zero_hyp_1558 : ∀ x ∈ E, T x ≠ 0 := by
    intro x hx h0
    obtain ⟨hU, -, hs⟩ := hE x hx
    have : t x ≠ 0 := (h_step_hyp_16722 x).2.1 (hs.comp (hN.bij x hU).2)
    exact this ((hN.bij x hU).1 (by rw [map_zero]; exact h0))
  have h_le_hyp_1160 : ∀ x ∈ E, A x (T x) ≠ 0 := fun x hx h0 =>
    h_ne_zero_hyp_1558 x hx (hinj x (hE x hx).1 _ (val_fld_2864 x) (by rw [(hμ x (hE x hx).1).2, h0, mul_zero]))
  obtain ⟨u, hu, h_mem_hyp_1296⟩ := deriv_exists_lem_8 h1 hN T E fun x hx => ⟨(hE x hx).1, h_ne_zero_hyp_1558 x hx⟩
  obtain ⟨l, -, -, hl⟩ := artin_galois_exists_lem_6 E (fun x => (A x (T x)).re) (fun x => -(A x (T x)).im)
    (fun x hx => by
      by_contra hc
      push Not at hc
      exact h_le_hyp_1160 x hx (Complex.ext hc.1 (by simpa using hc.2))) 1 one_pos
  set w : ℂ := 1 + l * Complex.I with hw
  have hw0 : w ≠ 0 := fun h => by simpa [hw] using congrArg Complex.re h
  set a : X → ℂ := fun x => w * A x (T x) with ha
  have h_mem_hyp_4078 : ∀ x ∈ E, (a x).re ≠ 0 := fun x hx => by
    have := hl x hx
    simpa [ha, hw, sub_eq_add_neg] using this
  have h_supp_mem_hyp_66 : IsCoreArithmeticEqPred2632 C (7 * N) a := by
    have e1 : IsCoreArithmeticEqPred2632 C (α + 6 * N) (fun x => A x (T x)) :=
      (h1 X C).2.2.2.2.2.1 ℂ α (6 * N) (fun x => (A x).comp (ξ x)) t hA h_le_hyp_700
    exact core_arithmetic_prop_lem_1040 ((h1 X C).2.2.2.2.2.2 0 _ (fun _ => w) _ (fun l => .const _) e1) (by omega)
  set LinearRecurrenceNs14 : X → ℝ := fun x => fderiv ℝ u x (T x) with h_step_hyp_36800
  set CombinatoricsGraphNs884 : X → ℂ := fun x => fderiv ℝ a x (T x) with h_eq_hyp_8248
  set Dg : Fin k → X → ℝ := fun i x => fderiv ℝ (g i) x (T x) with h_eq_hyp_986
  have hR := (h1 X C).2.2.2.2.1
  have hC := (h1 X C).2.2.2.1
  have h_step_hyp_30464 : MatrixLinearNs2040 C (8 * N) LinearRecurrenceNs14 := .mono (by omega) ((hR _ _).1 (deriv_eq_lem_30 h1 hN (deriv_eq_lem_876 h1 hu) h_le_hyp_700))
  have h_step_hyp_20892 : ∀ i, MatrixLinearNs2040 C (8 * N) (Dg i) := fun i =>
    .mono (by omega) ((hR _ _).1 (deriv_eq_lem_30 h1 hN (deriv_eq_lem_876 h1 (hg i).1) h_le_hyp_700))
  have h_step_hyp_46988 : IsCoreArithmeticEqPred2632 C (14 * N) CombinatoricsGraphNs884 := core_arithmetic_prop_lem_1040 (deriv_eq_lem_30 h1 hN h_supp_mem_hyp_66 h_le_hyp_700) (by omega)
  obtain ⟨polynomial_rings_lt_lem_106, matrix_linear_eq_lem_2406⟩ := (hC _ _).1 h_supp_mem_hyp_66
  obtain ⟨core_arithmetic_eq_lem_3242, has_deriv_eq_lem_62⟩ := (hC _ _).1 h_step_hyp_46988
  obtain ⟨MatrixLinearNs1492, h_ne_zero_hyp_2002⟩ := hKc.exists_bound_of_continuousOn (f := u)
    ((((h1 X C).1 hS ℝ 1 u (deriv_eq_lem_876 h1 hu)).continuousOn).mono hKU)
  set ψ : X → ℝ := fun x => (a x).re * (CombinatoricsGraphNs884 x).im + (-1) * ((a x).im * (CombinatoricsGraphNs884 x).re) with hψ
  set χ : X → ℝ := fun x => ((a x).re * (a x).re + (a x).im * (a x).im) * LinearRecurrenceNs14 x with hχ
  have hns : ∀ x, (a x).re ≠ 0 → (a x).re * (a x).re + (a x).im * (a x).im ≠ 0 := fun x hx => by
    have := mul_self_pos.2 hx
    have := mul_self_nonneg (a x).im
    linarith
  obtain ⟨η, h_lt_hyp_1032, h_le_hyp_6070, hη⟩ := artin_galois_exists_lem_6 (E ×ˢ (Finset.univ : Finset (Option (Fin k))))
    (fun y => y.2.elim (ψ y.1) fun i => Dg i y.1) (fun y => y.2.elim (-χ y.1) fun _ => -LinearRecurrenceNs14 y.1)
    (fun y hy => by
      have hy1 := (Finset.mem_product.1 hy).1
      right
      rcases y with ⟨x, _ | i⟩
      · exact neg_ne_zero.2 (mul_ne_zero (hns x (h_mem_hyp_4078 x hy1)) (h_mem_hyp_1296 x hy1))
      · exact neg_ne_zero.2 (h_mem_hyp_1296 x hy1))
    (1 / (2 * (|MatrixLinearNs1492| + 1) * (k + 1))) (by positivity)
  have h_abs_hyp_136 : 2 * η * |MatrixLinearNs1492| * (k + 1) ≤ 1 := by
    rw [lt_div_iff₀ (by positivity)] at h_le_hyp_6070
    have : (0 : ℝ) ≤ η * (k + 1) := by positivity
    nlinarith
  set P : X → ℝ := fun x => LinearRecurrenceNs14 x * (a x).re * (ψ x + (-η) * χ x) * ∏ i, (Dg i x + (-η) * LinearRecurrenceNs14 x) with hP
  have h_eq_hyp_7050 : MatrixLinearNs2040 C (M ^ 7) P := by
    have p1 : MatrixLinearNs2040 C (22 * N) ψ := .mono (by omega) (core_arithmetic_eq_lem_8774 (.mul polynomial_rings_lt_lem_106 has_deriv_eq_lem_62) (.mul matrix_linear_eq_lem_2406 core_arithmetic_eq_lem_3242) (-1))
    have p2 : MatrixLinearNs2040 C (22 * N) χ := .mono (by omega) (.mul (.add (.mul polynomial_rings_lt_lem_106 polynomial_rings_lt_lem_106) (.mul matrix_linear_eq_lem_2406 matrix_linear_eq_lem_2406)) h_step_hyp_30464)
    refine .mono ?_ (.mul (.mul (.mul h_step_hyp_30464 polynomial_rings_lt_lem_106) (core_arithmetic_eq_lem_8774 p1 p2 (-η)))
      (prod_eq_lem_200 fun i => core_arithmetic_eq_lem_8774 (h_step_hyp_20892 i) h_step_hyp_30464 (-η)))
    have h_le_hyp_11280 : 100 ≤ M ^ 2 := by nlinarith
    calc 8 * N + 7 * N + 22 * N + k * (8 * N) = (37 + 8 * k) * N := by ring
      _ ≤ (M ^ 2 * M ^ 2) * N := Nat.mul_le_mul_right _ (by nlinarith)
      _ = M ^ 7 := by rw [h_step_hyp_57466]; ring
  have h_ne_zero_hyp_1314 : ∀ x ∈ E, P x ≠ 0 := fun x hx => by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (h_mem_hyp_1296 x hx) (h_mem_hyp_4078 x hx)) ?_)
      (Finset.prod_ne_zero_iff.2 fun i _ => ?_)
    · have := hη (x, none) (Finset.mem_product.2 ⟨hx, Finset.mem_univ _⟩)
      simp only [Option.elim] at this
      intro h; apply this; linarith
    · have := hη (x, some i) (Finset.mem_product.2 ⟨hx, Finset.mem_univ _⟩)
      simp only [Option.elim] at this
      intro h; apply this; linarith
  have h_le_hyp_2344 : 3 * M ^ 2 + 3 ≤ M ^ 7 := by
    have : M ^ 7 = M ^ 5 * M ^ 2 := by ring
    have h5 : 10 ≤ M ^ 5 := le_trans hM (Nat.le_self_pow (by norm_num) M)
    nlinarith
  have h_le_hyp_6180 : 10 * M ^ 7 ≤ M ^ 8 := by rw [pow_succ' M 7]; exact Nat.mul_le_mul_right _ hM
  have h_exp_hyp_140 : 10 * M ^ 8 ≤ M ^ 9 := by rw [pow_succ' M 8]; exact Nat.mul_le_mul_right _ hM
  have hN2 : MatrixLinearNs2216 (C.core_arithmetic_eq_lem_236 P) (M ^ 8) ξ :=
    core_arithmetic_prop_lem_2958 ((h_step_hyp_60864 X X C α ξ hα2 hN).1 _ P h_eq_hyp_7050).1 (by omega)
  have h_step_hyp_10310 : MatrixLinearNs2450 (C.core_arithmetic_eq_lem_236 P) (M ^ 8) (b (M ^ 8 + M ^ 7 + 3)) :=
    (h_step_hyp_34306 X X (C.core_arithmetic_eq_lem_236 P) (C.core_arithmetic_eq_lem_236 P) _).2.2.1 hN2.smooth ((h2b X C b _ hS).2.1 P h_eq_hyp_7050 h_step_hyp_35992) (M ^ 8)
      (le_trans hX (Nat.le_self_pow (by norm_num) M))
  have hfd : ∀ x ∈ C.U, ∀ ζ, fderiv ℝ (fun y => (F' y, u y)) x ζ = (fderiv ℝ F' x ζ, fderiv ℝ u x ζ) := by
    intro x hx ζ
    rw [(diff_prop_lem_26 h1 hS hF hx).fderiv_prodMk (diff_prop_lem_26 h1 hS (deriv_eq_lem_876 h1 hu) hx)]; rfl
  have hPx : ∀ x, P x ≠ 0 → LinearRecurrenceNs14 x ≠ 0 ∧ (a x).re ≠ 0 ∧ ψ x + (-η) * χ x ≠ 0 ∧
      ∀ i, Dg i x + (-η) * LinearRecurrenceNs14 x ≠ 0 := fun x hx =>
    ⟨left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hx)),
      right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hx)),
      right_ne_zero_of_mul (left_ne_zero_of_mul hx),
      fun i => Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul hx) i (Finset.mem_univ _)⟩
  have h_step_hyp_52250 : IsCoreArithmeticPropPred18 (C.core_arithmetic_eq_lem_236 P).U (fun x => (F' x, u x)) := by
    refine ⟨hN2.smooth.1, ((h1 X C).1 hS _ α _ (core_arithmetic_eq_lem_16082 hF
      (core_arithmetic_prop_lem_1040 (deriv_eq_lem_876 h1 hu) (by omega)))).mono fun x hx => hx.1, fun x hx => ?_⟩
    have hD := (hPx x hx.2).1
    have matrix_linear_exists_lem_1318 : t x ≠ 0 := fun h => hD (by simp [h_step_hyp_36800, hT, h])
    have hs : Function.Surjective (fderiv ℝ F' x) :=
      Function.Surjective.of_comp (g := ξ x) ((h_step_hyp_16722 x).2.2 matrix_linear_exists_lem_1318)
    have hsur : Function.Surjective (fderiv ℝ (fun y => (F' y, u y)) x) := by
      rintro ⟨v, r⟩
      obtain ⟨ζ, hζ⟩ := hs v
      refine ⟨ζ + ((r - fderiv ℝ u x ζ) / LinearRecurrenceNs14 x) • T x, ?_⟩
      rw [hfd x hx.1, map_add, map_add, map_smul, map_smul, val_fld_2864, hζ, smul_zero, add_zero]
      congr 1
      show fderiv ℝ u x ζ + (r - fderiv ℝ u x ζ) / LinearRecurrenceNs14 x * LinearRecurrenceNs14 x = r
      field_simp
      ring
    refine ⟨?_, hsur⟩
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (fderiv ℝ (fun y => (F' y, u y)) x).toLinearMap)
      (by rw [finrank_prod, finrank_self, hdim])).2 hsur
  obtain ⟨n, a0, a1, σ, hn, hσ, hcov⟩ := h5 X V (C.core_arithmetic_eq_lem_236 P) (M ^ 8) _ ξ F' u E hN2 h_step_hyp_10310
    (fun l => core_arithmetic_prop_lem_552 P (.mono (by omega) (hF l))) h_step_hyp_52250 fun x hx =>
      ⟨⟨(hE x hx).1, h_ne_zero_hyp_1314 x hx⟩, (hE x hx).2.1⟩
  refine ⟨n, a0, a1, σ, hn.trans (hb (by omega)), hcov, fun j => ?_⟩
  have matrix_linear_exists_lem_288 : ∀ s ∈ Icc (a0 j) (a1 j), σ j s ∈ C.U ∧ P (σ j s) ≠ 0 ∧ F' (σ j s) = 0 ∧ u (σ j s) = s := by
    intro s hs
    obtain ⟨e1, e2⟩ := (hσ j).2 s hs
    exact ⟨e1.1, e1.2, by simpa using congrArg Prod.fst e2, by simpa using congrArg Prod.snd e2⟩
  refine ⟨(hσ j).1, fun s hs => ⟨(matrix_linear_exists_lem_288 s hs).1, (matrix_linear_exists_lem_288 s hs).2.2.1⟩, ?_⟩
  set ζ : ℝ → X := fun s => (LinearRecurrenceNs14 (σ j s))⁻¹ • T (σ j s) with hζ
  have diff_deriv_eq_lem_12 : ∀ s ∈ Ioo (a0 j) (a1 j), HasDerivAt (σ j) (ζ s) s := by
    intro s hs
    obtain ⟨z, matrix_linear_eq_lem_13028, hz2⟩ := (h_step_hyp_50878 X _ _ _ h_step_hyp_52250).2.1 _ _ _ _ _ (hσ j) s hs
    obtain ⟨e1, e2, -, -⟩ := matrix_linear_exists_lem_288 s (Ioo_subset_Icc_self hs)
    have : z = ζ s := (h_step_hyp_52250.2.2 _ ⟨e1, e2⟩).1 (by
      rw [hz2, hfd _ e1, hζ]
      simp only [map_smul, val_fld_2864, smul_zero]
      congr 1
      exact (inv_mul_cancel₀ (hPx _ e2).1).symm)
    exact this ▸ matrix_linear_eq_lem_13028
  obtain ⟨h_step_hyp_61990, Φ, Φ', h_step_hyp_19100⟩ := core_arithmetic_exists_of_has_deriv_abs_lem (a0 j) (a1 j) K |MatrixLinearNs1492| η k (fun s => μ (σ j s))
    (fun s => fderiv ℝ μ (σ j s) (ζ s)) (fun s => a (σ j s)) (fun s => fderiv ℝ a (σ j s) (ζ s))
    (fun s => LinearRecurrenceNs14 (σ j s)) (fun s => fderiv ℝ LinearRecurrenceNs14 (σ j s) (ζ s)) w⁻¹ (fun i s => g i (σ j s))
    (fun i s => fderiv ℝ (g i) (σ j s) (ζ s)) h_lt_hyp_1032.le (inv_ne_zero hw0) h_abs_hyp_136 fun s hs => by
      obtain ⟨e1, e2, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662⟩ := matrix_linear_exists_lem_288 s (Ioo_subset_Icc_self hs)
      obtain ⟨p1, p2, core_arithmetic_ne_zero_lem_70, matrix_linear_le_lem_512⟩ := hPx _ e2
      refine ⟨(h_finrank_hyp_26.differentiableAt (hS.1.mem_nhds e1)).hasFDerivAt.comp_hasDerivAt s (diff_deriv_eq_lem_12 s hs),
        (diff_prop_lem_26 h1 hS h_supp_mem_hyp_66 e1).hasFDerivAt.comp_hasDerivAt s (diff_deriv_eq_lem_12 s hs),
        (diff_prop_lem_26 h1 hS (deriv_eq_lem_876 h1 h_step_hyp_30464) e1).hasFDerivAt.comp_hasDerivAt s (diff_deriv_eq_lem_12 s hs),
        (hμ _ e1).1, p2, p1, h_step_hyp_20834 _ e1 _, ?_, ?_, fun i => ⟨(diff_prop_lem_26 h1 hS (deriv_eq_lem_876 h1 (hg i).1)
          e1).hasFDerivAt.comp_hasDerivAt s (diff_deriv_eq_lem_12 s hs), ?_, (hg i).2 _ e1⟩⟩
      · intro h
        apply core_arithmetic_ne_zero_lem_70
        have hn := hns _ p2
        have e : fderiv ℝ a (σ j s) (ζ s) = (LinearRecurrenceNs14 (σ j s))⁻¹ • CombinatoricsGraphNs884 (σ j s) := map_smul _ _ _
        simp only [e, Complex.div_im, Complex.normSq_apply, Complex.smul_im, Complex.smul_re,
          smul_eq_mul] at h
        simp only [hψ, hχ]
        rw [← h]
        generalize (a (σ j s)).re * (a (σ j s)).re + (a (σ j s)).im * (a (σ j s)).im = n0 at hn ⊢
        field_simp
        ring
      · have := h_ne_zero_hyp_2002 _ (h_mem_hyp_3330 _ e1 matrix_linear_eq_lem_9940)
        rw [matrix_linear_eq_lem_662, Real.norm_eq_abs] at this
        exact this.trans (le_abs_self _)
      · intro h
        apply matrix_linear_le_lem_512 i
        have e : fderiv ℝ (g i) (σ j s) (ζ s) = (LinearRecurrenceNs14 (σ j s))⁻¹ * Dg i (σ j s) := map_smul _ _ _
        simp only [e] at h
        rw [← h]
        field_simp
        ring
  refine ⟨fun s => w⁻¹ * μ (σ j s) * a (σ j s) / (LinearRecurrenceNs14 (σ j s) : ℂ), h_step_hyp_61990, Φ, Φ', fun s hs => ?_⟩
  obtain ⟨witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334, core_arithmetic_exists_lem_1208, polynomial_rings_eq_lem_2634⟩ := h_step_hyp_19100 s hs
  obtain ⟨e1, e2, -, -⟩ := matrix_linear_exists_lem_288 s (Ioo_subset_Icc_self hs)
  refine ⟨?_, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334, core_arithmetic_exists_lem_1208, polynomial_rings_eq_lem_2634.trans ?_⟩
  · have hc : DifferentiableAt ℝ c (σ j s) :=
      (hFI.diff.differentiableOn one_ne_zero).differentiableAt (hS.1.mem_nhds e1)
    refine (hc.hasFDerivAt.comp_hasDerivAt s (diff_deriv_eq_lem_12 s hs)).congr_deriv ?_
    rw [(hμ _ e1).2, hζ]
    have hq : (LinearRecurrenceNs14 (σ j s) : ℂ) ≠ 0 := by exact_mod_cast (hPx _ e2).1
    simp only [map_smul, ha, Complex.real_smul, Complex.ofReal_inv]
    field_simp
  · have : (k : ℝ) ≤ α := by exact_mod_cast hk
    have := mul_le_mul_of_nonneg_right this (Nat.cast_nonneg (α := ℝ) K)
    linarith

end MatrixLinearNs610.K.CoreArithmeticNs1292
