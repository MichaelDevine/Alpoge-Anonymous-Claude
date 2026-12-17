import Mathlib
import Proofs.Calculus.ComplexDerivContinuous2

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AuxNs1566.K.AuxNs2291

open Metric Set Module

variable {X V : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ X] in
theorem aux_lem_25196 {C : AuxStruct76 X} {α α' : ℕ} {ξ : X → X →L[ℝ] X} (h : aux_sym_8530 C α ξ) (hα : α ≤ α') :
    aux_sym_8530 C α' ξ := by
  obtain ⟨ρ, h1, h2⟩ := h.aux_sym_8427
  exact ⟨h.smooth, h.bij, fun g hg e => .mono hα (h.frame g hg e), ⟨ρ, .mono hα h1, h2⟩, h.sep⟩

theorem aux_sym_5318 (h1 : AuxNs249) (h_step_30231 : normDef_35) (h2b : complexDerivNormDef_6) (h_step_53852 : normDef_3) (h_step_45048 : auxDef_14145) (h5 : aux_sym_2402) (C : AuxStruct76 X)
    (M α K : ℕ) (b : ℕ → ℕ) (ξ : X → X →L[ℝ] X) (c : X → ℂ) (F' : X → V) (E : Finset X)
    (hM : 10 ≤ M) (hX : finrank ℝ X ≤ M) (hα2 : 2 ≤ α) (hα : α ≤ 3 * M ^ 2) (hb : Monotone b)
    (h_step_31753 : aux_sym_8569 C b) (hN : aux_sym_8530 C α ξ) (hFI : aux_sym_5238 C α ξ K c) (hF : normDef_36 C α F')
    (hdim : finrank ℝ V + 1 = finrank ℝ X) (aux_sym_2312 : Set X) (hKc : IsCompact aux_sym_2312) (hKU : aux_sym_2312 ⊆ C.U)
    (h_step_43403 : ∀ x ∈ C.U, F' x = 0 → x ∈ aux_sym_2312)
    (hinj : ∀ x ∈ C.U, ∀ ζ, fderiv ℝ F' x ζ = 0 → fderiv ℝ c x ζ = 0 → ζ = 0)
    (hE : ∀ x ∈ E, x ∈ C.U ∧ F' x = 0 ∧ Function.Surjective (fderiv ℝ F' x)) :
    ∃ (n : ℕ) (a a' : Fin n → ℝ) (σ : Fin n → ℝ → X), n ≤ b (M ^ 9) ∧
      (∀ x ∈ E, ∃ j, ∃ t ∈ Ioo (a j) (a' j), σ j t = x) ∧
      ∀ j, ContinuousOn (σ j) (Icc (a j) (a' j)) ∧
        (∀ t ∈ Icc (a j) (a' j), σ j t ∈ C.U ∧ F' (σ j t) = 0) ∧
        ∃ (κ' h_step_54886 : ℝ → ℂ) (Φ Φ' : ℝ → ℝ), ∀ t ∈ Ioo (a j) (a' j),
          HasDerivAt (fun s => c (σ j s)) (κ' t) t ∧ HasDerivAt κ' (h_step_54886 t) t ∧ κ' t ≠ 0 ∧
          HasDerivAt Φ (Φ' t) t ∧ |(h_step_54886 t / κ' t).im| ≤ Φ' t ∧ |Φ t| ≤ α * K + 3 := by
  classical
  obtain ⟨μ, A, k, g, hk, h_step_29192, hμ, hA, hg, h_step_18435⟩ := hFI.ex
  have hS := hN.smooth
  obtain ⟨t, ht, h_step_14728⟩ := ((h1 X C).2.2.1 V (α + α) (fun x => (fderiv ℝ F' x).comp (ξ x))
    (fun e => deriv_lem_10 h1 hN hF e)).2 hdim
  obtain ⟨N, h_step_50861⟩ : ∃ N, N = M ^ 3 := ⟨_, rfl⟩
  have h_step_55383 : 2 * α ≤ N := by rw [h_step_50861]; nlinarith
  have h_step_2560 : normDef_36 C (6 * N) t := of_norm_lem_11 ht (by
    calc finrank ℝ X * (α + α) ≤ M * (3 * M ^ 2 + 3 * M ^ 2) := by gcongr
      _ = 6 * N := by rw [h_step_50861]; ring)
  set T : X → X := fun x => ξ x (t x) with hT
  have aux_sym_4786 : ∀ x, fderiv ℝ F' x (T x) = 0 := fun x => (h_step_14728 x).1
  have h_step_42701 : ∀ x ∈ E, T x ≠ 0 := by
    intro x hx h0
    obtain ⟨hU, -, hs⟩ := hE x hx
    have : t x ≠ 0 := (h_step_14728 x).2.1 (hs.comp (hN.bij x hU).2)
    exact this ((hN.bij x hU).1 (by rw [map_zero]; exact h0))
  have h_step_4202 : ∀ x ∈ E, A x (T x) ≠ 0 := fun x hx h0 =>
    h_step_42701 x hx (hinj x (hE x hx).1 _ (aux_sym_4786 x) (by rw [(hμ x (hE x hx).1).2, h0, mul_zero]))
  obtain ⟨u, hu, h_step_15817⟩ := deriv_ne_zero_of_finset_lem h1 hN T E fun x hx => ⟨(hE x hx).1, h_step_42701 x hx⟩
  obtain ⟨l, -, -, hl⟩ := aux_lem_117 E (fun x => (A x (T x)).re) (fun x => -(A x (T x)).im)
    (fun x hx => by
      by_contra hc
      push Not at hc
      exact h_step_4202 x hx (Complex.ext hc.1 (by simpa using hc.2))) 1 one_pos
  set w : ℂ := 1 + l * Complex.I with hw
  have hw0 : w ≠ 0 := fun h => by simpa [hw] using congrArg Complex.re h
  set a : X → ℂ := fun x => w * A x (T x) with ha
  have h_step_52434 : ∀ x ∈ E, (a x).re ≠ 0 := fun x hx => by
    have := hl x hx
    simpa [ha, hw, sub_eq_add_neg] using this
  have h_step_42067 : normDef_36 C (7 * N) a := by
    have e1 : normDef_36 C (α + 6 * N) (fun x => A x (T x)) :=
      (h1 X C).2.2.2.2.2.1 ℂ α (6 * N) (fun x => (A x).comp (ξ x)) t hA h_step_2560
    exact of_norm_lem_11 ((h1 X C).2.2.2.2.2.2 0 _ (fun _ => w) _ (fun l => .const _) e1) (by omega)
  set aux_sym_574 : X → ℝ := fun x => fderiv ℝ u x (T x) with h_step_32482
  set aux_sym_9090 : X → ℂ := fun x => fderiv ℝ a x (T x) with h_step_47264
  set Dg : Fin k → X → ℝ := fun i x => fderiv ℝ (g i) x (T x) with h_step_5815
  have hR := (h1 X C).2.2.2.2.1
  have hC := (h1 X C).2.2.2.1
  have h_step_26883 : aux_sym_7951 C (8 * N) aux_sym_574 := .mono (by omega) ((hR _ _).1 (deriv_lem h1 hN (aux_sym_10963 h1 hu) h_step_2560))
  have h_step_18483 : ∀ i, aux_sym_7951 C (8 * N) (Dg i) := fun i =>
    .mono (by omega) ((hR _ _).1 (deriv_lem h1 hN (aux_sym_10963 h1 (hg i).1) h_step_2560))
  have h_step_41515 : normDef_36 C (14 * N) aux_sym_9090 := of_norm_lem_11 (deriv_lem h1 hN h_step_42067 h_step_2560) (by omega)
  obtain ⟨aux_sym_4153, aux_sym_2090⟩ := (hC _ _).1 h_step_42067
  obtain ⟨aux_sym_1538, aux_sym_5488⟩ := (hC _ _).1 h_step_41515
  obtain ⟨aux_sym_5777, h_step_53770⟩ := hKc.exists_bound_of_continuousOn (f := u)
    ((((h1 X C).1 hS ℝ 1 u (aux_sym_10963 h1 hu)).continuousOn).mono hKU)
  set ψ : X → ℝ := fun x => (a x).re * (aux_sym_9090 x).im + (-1) * ((a x).im * (aux_sym_9090 x).re) with hψ
  set χ : X → ℝ := fun x => ((a x).re * (a x).re + (a x).im * (a x).im) * aux_sym_574 x with hχ
  have hns : ∀ x, (a x).re ≠ 0 → (a x).re * (a x).re + (a x).im * (a x).im ≠ 0 := fun x hx => by
    have := mul_self_pos.2 hx
    have := mul_self_nonneg (a x).im
    linarith
  obtain ⟨η, h_step_25833, h_step_21851, hη⟩ := aux_lem_117 (E ×ˢ (Finset.univ : Finset (Option (Fin k))))
    (fun y => y.2.elim (ψ y.1) fun i => Dg i y.1) (fun y => y.2.elim (-χ y.1) fun _ => -aux_sym_574 y.1)
    (fun y hy => by
      have hy1 := (Finset.mem_product.1 hy).1
      right
      rcases y with ⟨x, _ | i⟩
      · exact neg_ne_zero.2 (mul_ne_zero (hns x (h_step_52434 x hy1)) (h_step_15817 x hy1))
      · exact neg_ne_zero.2 (h_step_15817 x hy1))
    (1 / (2 * (|aux_sym_5777| + 1) * (k + 1))) (by positivity)
  have h_step_46245 : 2 * η * |aux_sym_5777| * (k + 1) ≤ 1 := by
    rw [lt_div_iff₀ (by positivity)] at h_step_21851
    have : (0 : ℝ) ≤ η * (k + 1) := by positivity
    nlinarith
  set P : X → ℝ := fun x => aux_sym_574 x * (a x).re * (ψ x + (-η) * χ x) * ∏ i, (Dg i x + (-η) * aux_sym_574 x) with hP
  have h_step_40482 : aux_sym_7951 C (M ^ 7) P := by
    have p1 : aux_sym_7951 C (22 * N) ψ := .mono (by omega) (aux_lem_11402 (.mul aux_sym_4153 aux_sym_5488) (.mul aux_sym_2090 aux_sym_1538) (-1))
    have p2 : aux_sym_7951 C (22 * N) χ := .mono (by omega) (.mul (.add (.mul aux_sym_4153 aux_sym_4153) (.mul aux_sym_2090 aux_sym_2090)) h_step_26883)
    refine .mono ?_ (.mul (.mul (.mul h_step_26883 aux_sym_4153) (aux_lem_11402 p1 p2 (-η)))
      (prod_lem_47 fun i => aux_lem_11402 (h_step_18483 i) h_step_26883 (-η)))
    have h_step_40367 : 100 ≤ M ^ 2 := by nlinarith
    calc 8 * N + 7 * N + 22 * N + k * (8 * N) = (37 + 8 * k) * N := by ring
      _ ≤ (M ^ 2 * M ^ 2) * N := Nat.mul_le_mul_right _ (by nlinarith)
      _ = M ^ 7 := by rw [h_step_50861]; ring
  have h_step_36498 : ∀ x ∈ E, P x ≠ 0 := fun x hx => by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (h_step_15817 x hx) (h_step_52434 x hx)) ?_)
      (Finset.prod_ne_zero_iff.2 fun i _ => ?_)
    · have := hη (x, none) (Finset.mem_product.2 ⟨hx, Finset.mem_univ _⟩)
      simp only [Option.elim] at this
      intro h; apply this; linarith
    · have := hη (x, some i) (Finset.mem_product.2 ⟨hx, Finset.mem_univ _⟩)
      simp only [Option.elim] at this
      intro h; apply this; linarith
  have h_step_8633 : 3 * M ^ 2 + 3 ≤ M ^ 7 := by
    have : M ^ 7 = M ^ 5 * M ^ 2 := by ring
    have h5 : 10 ≤ M ^ 5 := le_trans hM (Nat.le_self_pow (by norm_num) M)
    nlinarith
  have h_step_22220 : 10 * M ^ 7 ≤ M ^ 8 := by rw [pow_succ' M 7]; exact Nat.mul_le_mul_right _ hM
  have h_step_43791 : 10 * M ^ 8 ≤ M ^ 9 := by rw [pow_succ' M 8]; exact Nat.mul_le_mul_right _ hM
  have hN2 : aux_sym_8530 (C.aux_decl_367 P) (M ^ 8) ξ :=
    aux_lem_25196 ((h_step_53852 X X C α ξ hα2 hN).1 _ P h_step_40482).1 (by omega)
  have h_step_9070 : AuxNs5826 (C.aux_decl_367 P) (M ^ 8) (b (M ^ 8 + M ^ 7 + 3)) :=
    (h_step_30231 X X (C.aux_decl_367 P) (C.aux_decl_367 P) _).2.2.1 hN2.smooth ((h2b X C b _ hS).2.1 P h_step_40482 h_step_31753) (M ^ 8)
      (le_trans hX (Nat.le_self_pow (by norm_num) M))
  have hfd : ∀ x ∈ C.U, ∀ ζ, fderiv ℝ (fun y => (F' y, u y)) x ζ = (fderiv ℝ F' x ζ, fderiv ℝ u x ζ) := by
    intro x hx ζ
    rw [(deriv_lem_12 h1 hS hF hx).fderiv_prodMk (deriv_lem_12 h1 hS (aux_sym_10963 h1 hu) hx)]; rfl
  have hPx : ∀ x, P x ≠ 0 → aux_sym_574 x ≠ 0 ∧ (a x).re ≠ 0 ∧ ψ x + (-η) * χ x ≠ 0 ∧
      ∀ i, Dg i x + (-η) * aux_sym_574 x ≠ 0 := fun x hx =>
    ⟨left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hx)),
      right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hx)),
      right_ne_zero_of_mul (left_ne_zero_of_mul hx),
      fun i => Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul hx) i (Finset.mem_univ _)⟩
  have h_step_46249 : derivNormDef (C.aux_decl_367 P).U (fun x => (F' x, u x)) := by
    refine ⟨hN2.smooth.1, ((h1 X C).1 hS _ α _ (of_norm_lem_26 hF
      (of_norm_lem_11 (aux_sym_10963 h1 hu) (by omega)))).mono fun x hx => hx.1, fun x hx => ?_⟩
    have hD := (hPx x hx.2).1
    have aux_sym_9449 : t x ≠ 0 := fun h => hD (by simp [h_step_32482, hT, h])
    have hs : Function.Surjective (fderiv ℝ F' x) :=
      Function.Surjective.of_comp (g := ξ x) ((h_step_14728 x).2.2 aux_sym_9449)
    have hsur : Function.Surjective (fderiv ℝ (fun y => (F' y, u y)) x) := by
      rintro ⟨v, r⟩
      obtain ⟨ζ, hζ⟩ := hs v
      refine ⟨ζ + ((r - fderiv ℝ u x ζ) / aux_sym_574 x) • T x, ?_⟩
      rw [hfd x hx.1, map_add, map_add, map_smul, map_smul, aux_sym_4786, hζ, smul_zero, add_zero]
      congr 1
      show fderiv ℝ u x ζ + (r - fderiv ℝ u x ζ) / aux_sym_574 x * aux_sym_574 x = r
      field_simp
      ring
    refine ⟨?_, hsur⟩
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (fderiv ℝ (fun y => (F' y, u y)) x).toLinearMap)
      (by rw [finrank_prod, finrank_self, hdim])).2 hsur
  obtain ⟨n, a0, a1, σ, hn, hσ, hcov⟩ := h5 X V (C.aux_decl_367 P) (M ^ 8) _ ξ F' u E hN2 h_step_9070
    (fun l => aux_lem_4540 P (.mono (by omega) (hF l))) h_step_46249 fun x hx =>
      ⟨⟨(hE x hx).1, h_step_36498 x hx⟩, (hE x hx).2.1⟩
  refine ⟨n, a0, a1, σ, hn.trans (hb (by omega)), hcov, fun j => ?_⟩
  have aux_sym_2202 : ∀ s ∈ Icc (a0 j) (a1 j), σ j s ∈ C.U ∧ P (σ j s) ≠ 0 ∧ F' (σ j s) = 0 ∧ u (σ j s) = s := by
    intro s hs
    obtain ⟨e1, e2⟩ := (hσ j).2 s hs
    exact ⟨e1.1, e1.2, by simpa using congrArg Prod.fst e2, by simpa using congrArg Prod.snd e2⟩
  refine ⟨(hσ j).1, fun s hs => ⟨(aux_sym_2202 s hs).1, (aux_sym_2202 s hs).2.2.1⟩, ?_⟩
  set ζ : ℝ → X := fun s => (aux_sym_574 (σ j s))⁻¹ • T (σ j s) with hζ
  have aux_sym_2511 : ∀ s ∈ Ioo (a0 j) (a1 j), HasDerivAt (σ j) (ζ s) s := by
    intro s hs
    obtain ⟨z, aux_sym_10234, hz2⟩ := (h_step_45048 X _ _ _ h_step_46249).2.1 _ _ _ _ _ (hσ j) s hs
    obtain ⟨e1, e2, -, -⟩ := aux_sym_2202 s (Ioo_subset_Icc_self hs)
    have : z = ζ s := (h_step_46249.2.2 _ ⟨e1, e2⟩).1 (by
      rw [hz2, hfd _ e1, hζ]
      simp only [map_smul, aux_sym_4786, smul_zero]
      congr 1
      exact (inv_mul_cancel₀ (hPx _ e2).1).symm)
    exact this ▸ aux_sym_10234
  obtain ⟨h_step_54886, Φ, Φ', h_step_16894⟩ := aux_sym_5627 (a0 j) (a1 j) K |aux_sym_5777| η k (fun s => μ (σ j s))
    (fun s => fderiv ℝ μ (σ j s) (ζ s)) (fun s => a (σ j s)) (fun s => fderiv ℝ a (σ j s) (ζ s))
    (fun s => aux_sym_574 (σ j s)) (fun s => fderiv ℝ aux_sym_574 (σ j s) (ζ s)) w⁻¹ (fun i s => g i (σ j s))
    (fun i s => fderiv ℝ (g i) (σ j s) (ζ s)) h_step_25833.le (inv_ne_zero hw0) h_step_46245 fun s hs => by
      obtain ⟨e1, e2, aux_sym_7858, aux_sym_755⟩ := aux_sym_2202 s (Ioo_subset_Icc_self hs)
      obtain ⟨p1, p2, aux_sym_838, aux_sym_2364⟩ := hPx _ e2
      refine ⟨(h_step_29192.differentiableAt (hS.1.mem_nhds e1)).hasFDerivAt.comp_hasDerivAt s (aux_sym_2511 s hs),
        (deriv_lem_12 h1 hS h_step_42067 e1).hasFDerivAt.comp_hasDerivAt s (aux_sym_2511 s hs),
        (deriv_lem_12 h1 hS (aux_sym_10963 h1 h_step_26883) e1).hasFDerivAt.comp_hasDerivAt s (aux_sym_2511 s hs),
        (hμ _ e1).1, p2, p1, h_step_18435 _ e1 _, ?_, ?_, fun i => ⟨(deriv_lem_12 h1 hS (aux_sym_10963 h1 (hg i).1)
          e1).hasFDerivAt.comp_hasDerivAt s (aux_sym_2511 s hs), ?_, (hg i).2 _ e1⟩⟩
      · intro h
        apply aux_sym_838
        have hn := hns _ p2
        have e : fderiv ℝ a (σ j s) (ζ s) = (aux_sym_574 (σ j s))⁻¹ • aux_sym_9090 (σ j s) := map_smul _ _ _
        simp only [e, Complex.div_im, Complex.normSq_apply, Complex.smul_im, Complex.smul_re,
          smul_eq_mul] at h
        simp only [hψ, hχ]
        rw [← h]
        generalize (a (σ j s)).re * (a (σ j s)).re + (a (σ j s)).im * (a (σ j s)).im = n0 at hn ⊢
        field_simp
        ring
      · have := h_step_53770 _ (h_step_43403 _ e1 aux_sym_7858)
        rw [aux_sym_755, Real.norm_eq_abs] at this
        exact this.trans (le_abs_self _)
      · intro h
        apply aux_sym_2364 i
        have e : fderiv ℝ (g i) (σ j s) (ζ s) = (aux_sym_574 (σ j s))⁻¹ * Dg i (σ j s) := map_smul _ _ _
        simp only [e] at h
        rw [← h]
        field_simp
        ring
  refine ⟨fun s => w⁻¹ * μ (σ j s) * a (σ j s) / (aux_sym_574 (σ j s) : ℂ), h_step_54886, Φ, Φ', fun s hs => ?_⟩
  obtain ⟨aux_sym_1323, aux_sym_1492, aux_sym_4257, aux_sym_9620, aux_sym_4065⟩ := h_step_16894 s hs
  obtain ⟨e1, e2, -, -⟩ := aux_sym_2202 s (Ioo_subset_Icc_self hs)
  refine ⟨?_, aux_sym_1323, aux_sym_1492, aux_sym_4257, aux_sym_9620, aux_sym_4065.trans ?_⟩
  · have hc : DifferentiableAt ℝ c (σ j s) :=
      (hFI.diff.differentiableOn one_ne_zero).differentiableAt (hS.1.mem_nhds e1)
    refine (hc.hasFDerivAt.comp_hasDerivAt s (aux_sym_2511 s hs)).congr_deriv ?_
    rw [(hμ _ e1).2, hζ]
    have hq : (aux_sym_574 (σ j s) : ℂ) ≠ 0 := by exact_mod_cast (hPx _ e2).1
    simp only [map_smul, ha, Complex.real_smul, Complex.ofReal_inv]
    field_simp
  · have : (k : ℝ) ≤ α := by exact_mod_cast hk
    have := mul_le_mul_of_nonneg_right this (Nat.cast_nonneg (α := ℝ) K)
    linarith

end AuxNs1566.K.AuxNs2291
