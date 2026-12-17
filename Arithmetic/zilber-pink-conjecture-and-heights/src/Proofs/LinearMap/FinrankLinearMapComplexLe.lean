import Mathlib
import Proofs.LinearMap.FinrankLinearMapComplex

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AuxNs1566.K.AuxNs2291

open Metric Set Module

variable {X V : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

theorem aux_sym_1678 (h1 : AuxNs249) (h_step_30231 : normDef_35) (h2b : complexDerivNormDef_6) (h_step_53852 : normDef_3) (h_step_45048 : auxDef_14145) (h_step_2250 : AuxNs864) (h5 : aux_sym_2402)
    (aux_sym_10106 : aux_sym_10357) (C : AuxStruct76 X) (M α K : ℕ) (b : ℕ → ℕ) (ξ : X → X →L[ℝ] X) (c : X → ℂ) (F : X → V)
    (Z : Finset X) (hM : 10 ≤ M) (hX : finrank ℝ X ≤ M) (hα2 : 2 ≤ α) (hα : α ≤ 3 * M ^ 2)
    (hb : Monotone b) (h_step_31753 : aux_sym_8569 C b) (hN : aux_sym_8530 C α ξ) (hFI : aux_sym_5238 C α ξ K c) (hF : normDef_36 C α F)
    (hdim : finrank ℝ V + 2 = finrank ℝ X) (hH : derivNormDef C.U (fun x => (F x, c x)))
    (aux_sym_5944 : ∀ x ∈ Z, x ∈ C.U ∧ (F x, c x) = 0) :
    (Z.card : ℝ) ≤ 2 * (16 * ((α : ℝ) * K + 3) + 4) * b (M ^ 9) := by
  classical
  have hS := hN.smooth
  obtain ⟨ρ, hρ, h_step_22640, h_step_43467⟩ := hN.aux_sym_8427
  set R₀ : ℝ := ∑ x ∈ Z, ρ x with hR₀
  have h_step_24193 : ∀ x ∈ Z, ρ x ≤ R₀ := fun x hx =>
    Finset.single_le_sum (f := ρ) (fun y hy => h_step_22640 y (aux_sym_5944 y hy).1) hx
  set aux_sym_2312 : Set X := {x | x ∈ C.U ∧ ρ x ≤ R₀ + 1} with hKc
  have hKU : aux_sym_2312 ⊆ C.U := fun x hx => hx.1
  obtain ⟨ε, hε, h_step_6366⟩ := (h_step_45048 X _ _ _ hH).2.2 aux_sym_2312 (h_step_43467 _) hKU
  obtain ⟨B, hB⟩ := (h_step_43467 (R₀ + 1)).exists_bound_of_continuousOn (f := c)
    (hFI.diff.continuousOn.mono hKU)
  have hcd : ∀ x ∈ C.U, DifferentiableAt ℝ c x := fun x hx =>
    (hFI.diff.differentiableOn one_ne_zero).differentiableAt (hS.1.mem_nhds hx)
  have hfd : ∀ x ∈ C.U, ∀ ζ, fderiv ℝ (fun y => (F y, c y)) x ζ = (fderiv ℝ F x ζ, fderiv ℝ c x ζ) := by
    intro x hx ζ
    rw [(deriv_lem_12 h1 hS hF hx).fderiv_prodMk (hcd x hx)]; rfl
  set W : ℝ := 16 * ((α : ℝ) * K + 3) + 4 with hW
  have h_step_30850 : 0 ≤ W := by positivity
  have key : ∀ G : ℕ, (G : ℝ) * Z.card ≤ b (M ^ 9) * (W * (2 * G + 16 * |B| / ε + 8)) := by
    intro G
    set d : Fin G → V × ℂ := fun g => (0, Complex.exp (((g : ℝ) / G : ℝ) * Complex.I)) with hd
    obtain ⟨R, -, h_step_2433, hex⟩ := h_step_2250 X _ C.U _ ρ R₀ (Z × Fin G) (fun i => i.1.1) (fun i => d i.2) hH
      ((h1 X C).1 hS ℝ α ρ (aux_sym_10963 h1 hρ)) h_step_43467 fun i => ⟨(aux_sym_5944 _ i.1.2).1, h_step_24193 _ i.1.2, fun h =>
        Complex.exp_ne_zero _ (congrArg Prod.snd h)⟩
    choose τ σ hτ hL h0 h_step_49983 ζ hζ1 h_step_23313 using hex
    have hL' : ∀ i, Lift C.U (fun x => (F x, c x)) 0 (d i.2) 0 (τ i) (σ i) := fun i => by
      have := hL i
      simp only [(aux_sym_5944 _ i.1.2).2] at this
      exact this
    set e : Z × Fin G → X := fun i => σ i (τ i) with he
    have heU : ∀ i, e i ∈ C.U ∧ (F (e i), c (e i)) = τ i • d i.2 := fun i => by
      simpa using (hL' i).2 (τ i) ⟨(hτ i).le, le_rfl⟩
    have heF : ∀ i, F (e i) = 0 := fun i => by simpa [hd] using congrArg Prod.fst (heU i).2
    have h_step_10424 : ∀ i, e i ∈ aux_sym_2312 := fun i => ⟨(heU i).1, by rw [h_step_49983 i]; exact h_step_2433.le⟩
    have h_step_1489 : normDef_36 C α (fun x => ρ x - R) :=
      aux_sym_10963 h1 (.congr (fun x _ => by ring) (.add hρ (.mono (Nat.zero_le _) (.const (-R)))))
    have h_step_35511 : ∀ x ∈ C.U, ∀ z, fderiv ℝ (fun y => (F y, ρ y - R)) x z =
        (fderiv ℝ F x z, fderiv ℝ ρ x z) := by
      intro x hx z
      rw [(deriv_lem_12 h1 hS hF hx).fderiv_prodMk (deriv_lem_12 h1 hS h_step_1489 hx), fderiv_sub_const]; rfl
    obtain ⟨n, a, a', s, hn, hcov, h_step_38998⟩ := aux_sym_5318 h1 h_step_30231 h2b h_step_53852 h_step_45048 h5 C M α K b ξ c
      (fun x => (F x, ρ x - R)) (Finset.univ.image e) hM hX hα2 hα hb h_step_31753 hN hFI (of_norm_lem_26 hF h_step_1489)
      (by rw [finrank_prod, finrank_self]; omega) aux_sym_2312 (h_step_43467 _) hKU
      (fun x hx h => ⟨hx, by have := congrArg Prod.snd h; simp only [Prod.snd_zero] at this; linarith⟩)
      (fun x hx z aux_sym_10234 hz2 => (hH.2.2 x hx).1 (by
        rw [h_step_35511 x hx] at aux_sym_10234
        rw [hfd x hx, map_zero, hz2, show fderiv ℝ F x z = 0 from congrArg Prod.fst aux_sym_10234]; rfl))
      (fun x hx => by
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
        refine ⟨(heU i).1, by rw [heF i, h_step_49983 i, sub_self]; rfl, ?_⟩
        rintro ⟨v, r⟩
        obtain ⟨z, hz⟩ := (hH.2.2 _ (heU i).1).2 (v, 0)
        rw [hfd _ (heU i).1] at hz
        have aux_sym_5336 : fderiv ℝ F (e i) (ζ i) = 0 := by
          have := hζ1 i
          rw [hfd _ (heU i).1] at this
          exact congrArg Prod.fst this
        have aux_sym_5555 : fderiv ℝ ρ (e i) (ζ i) ≠ 0 := h_step_23313 i
        refine ⟨z + ((r - fderiv ℝ ρ (e i) z) / fderiv ℝ ρ (e i) (ζ i)) • ζ i, ?_⟩
        rw [h_step_35511 _ (heU i).1, map_add, map_add, map_smul, map_smul, aux_sym_5336, smul_zero, add_zero,
          show fderiv ℝ F (e i) z = v from congrArg Prod.fst hz, smul_eq_mul]
        congr 1
        field_simp
        ring)
    choose aux_sym_4775 tt h_step_36891 hst using fun i => hcov (e i) (Finset.mem_image_of_mem e (Finset.mem_univ i))
    have hsep : ∀ (p p' : Z) (g : Fin G) (s' : V × ℂ → X),
        ContinuousOn s' (ball (F (e (p, g)), c (e (p, g))) ε) →
        s' (F (e (p, g)), c (e (p, g))) = e (p, g) →
        (∀ v ∈ ball (F (e (p, g)), c (e (p, g))) ε, s' v ∈ C.U ∧ (F (s' v), c (s' v)) = v) →
        (F (e (p', g)), c (e (p', g))) ∈ ball (F (e (p, g)), c (e (p, g))) ε →
        e (p', g) = s' (F (e (p', g)), c (e (p', g))) → p = p' := by
      intro p p' g s' aux_sym_1323 aux_sym_1492 aux_sym_4257 aux_sym_9620 aux_sym_4065
      have := aux_decl_321 h_step_45048 hH (hτ (p, g)).le (hτ (p', g)).le (hL' (p, g)) (hL' (p', g)) s' aux_sym_1323 aux_sym_1492 aux_sym_4257 aux_sym_9620 aux_sym_4065
      rw [h0, h0] at this
      exact Subtype.ext this
    set E : Fin n → Fin G → Finset ℝ := fun j g =>
      (Finset.univ.filter fun p : Z => aux_sym_4775 (p, g) = j).image fun p => tt (p, g) with hE
    have h_step_7437 : ∀ j g, ∀ t ∈ E j g, ∃ p : Z, tt (p, g) = t ∧ t ∈ Ioo (a j) (a' j) ∧ s j t = e (p, g) := by
      intro j g t ht
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 ht
      obtain rfl := (Finset.mem_filter.1 hp).2
      exact ⟨p, rfl, h_step_36891 _, hst _⟩
    have hcard : ∀ g, ∑ j, (E j g).card = Z.card := by
      intro g
      have : ∀ j, (E j g).card = (Finset.univ.filter fun p : Z => aux_sym_4775 (p, g) = j).card := by
        intro j
        refine Finset.card_image_of_injOn fun p hp p' hp' hpp => ?_
        have e1 := (Finset.mem_filter.1 hp).2
        have e2 := (Finset.mem_filter.1 hp').2
        have aux_sym_7858 : e (p', g) = e (p, g) := by
          rw [← hst (p, g), ← hst (p', g), e1, e2]; exact congrArg _ hpp.symm
        obtain ⟨s', aux_sym_1323, aux_sym_1492, aux_sym_4257⟩ := h_step_6366 _ (h_step_10424 (p, g))
        exact hsep p p' g s' aux_sym_1323 aux_sym_1492 aux_sym_4257 (by rw [aux_sym_7858]; exact mem_ball_self hε) (by rw [aux_sym_7858]; exact aux_sym_1492.symm)
      simp only [this]
      rw [← Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)]
      simp
    have aux_sym_3753 : ∀ j, (∑ g, ((E j g).card : ℝ)) ≤ W * (2 * G + 16 * |B| / ε + 8) := by
      intro j
      obtain ⟨hc, hp, κ', h_step_54886, Φ, Φ', hk⟩ := h_step_38998 j
      have hF0 : ∀ t ∈ Icc (a j) (a' j), F (s j t) = 0 := fun t ht => congrArg Prod.fst (hp t ht).2
      refine aux_sym_10106 (a j) (a' j) _ |B| ε G (fun t => c (s j t)) κ' h_step_54886 Φ Φ' (E j) hε (by positivity)
        (abs_nonneg _) (fun t ht => ?_) (fun g t ht => ?_) (fun g t ht t' ht' hlt => ?_)
      · obtain ⟨aux_sym_5336, aux_sym_5555, aux_sym_3657, aux_sym_9236, aux_sym_4183, aux_sym_7150⟩ := hk t ht
        obtain ⟨u1, aux_sym_8753⟩ := hp t (Ioo_subset_Icc_self ht)
        refine ⟨aux_sym_5336, aux_sym_5555, aux_sym_3657, aux_sym_9236, aux_sym_4183, aux_sym_7150, le_trans (hB _ ⟨u1, ?_⟩) (le_abs_self _)⟩
        have := congrArg Prod.snd aux_sym_8753
        simp only [Prod.snd_zero] at this
        linarith
      · obtain ⟨p, -, u1, aux_sym_8753⟩ := h_step_7437 j g t ht
        refine ⟨u1, ?_⟩
        have aux_sym_10939 : c (e (p, g)) = τ (p, g) • Complex.exp (((g : ℝ) / G : ℝ) * Complex.I) :=
          congrArg Prod.snd (heU (p, g)).2
        show (c (s j t) * _).im = 0
        rw [aux_sym_8753, aux_sym_10939, Complex.real_smul, mul_assoc, ← Complex.exp_add, neg_mul, add_neg_cancel]
        simp
      · by_contra hcon
        push Not at hcon
        obtain ⟨p, v0, v1, v2⟩ := h_step_7437 j g t ht
        obtain ⟨p', aux_sym_6643, aux_sym_3055, aux_sym_2416⟩ := h_step_7437 j g t' ht'
        have hsub : Icc t t' ⊆ Icc (a j) (a' j) := Icc_subset_Icc v1.1.le aux_sym_3055.2.le
        obtain ⟨s', aux_sym_1323, aux_sym_1492, aux_sym_4257⟩ := h_step_6366 _ (h_step_10424 (p, g))
        have hball : ∀ x ∈ Icc t t', (F (s j x), c (s j x)) ∈ ball (F (e (p, g)), c (e (p, g))) ε := by
          intro x hx
          rw [mem_ball, Prod.dist_eq, hF0 x (hsub hx), heF, dist_self, ← v2, dist_eq_norm]
          exact max_lt hε (hcon x hx)
        have hcont : ContinuousOn (fun x => (F (s j x), c (s j x))) (Icc t t') :=
          hH.2.1.continuousOn.comp (hc.mono hsub) fun x hx => (hp x (hsub hx)).1
        have := (h_step_45048 X _ _ _ hH).1 t t' (s j) (fun x => s' (F (s j x), c (s j x))) (hc.mono hsub)
          (aux_sym_1323.comp hcont hball)
          (fun x hx => ⟨(hp x (hsub hx)).1, (aux_sym_4257 _ (hball x hx)).1, (aux_sym_4257 _ (hball x hx)).2.symm⟩)
          ⟨t, ⟨le_rfl, hlt.le⟩, by show s j t = s' _; rw [v2]; exact aux_sym_1492.symm⟩ t' ⟨hlt.le, le_rfl⟩
        have hpp := hsep p p' g s' aux_sym_1323 aux_sym_1492 aux_sym_4257 (by rw [← aux_sym_2416]; exact hball t' ⟨hlt.le, le_rfl⟩)
          (by rw [← aux_sym_2416]; exact this)
        rw [← v0, ← aux_sym_6643, hpp] at hlt
        exact lt_irrefl _ hlt
    calc (G : ℝ) * Z.card = ∑ g : Fin G, ∑ j, ((E j g).card : ℝ) := by
          simp only [← Nat.cast_sum, hcard]; simp
      _ = ∑ j, ∑ g : Fin G, ((E j g).card : ℝ) := Finset.sum_comm
      _ ≤ ∑ _j : Fin n, W * (2 * G + 16 * |B| / ε + 8) := Finset.sum_le_sum fun j _ => aux_sym_3753 j
      _ = n * (W * (2 * G + 16 * |B| / ε + 8)) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (by positivity)
  by_contra hcon
  push Not at hcon
  obtain ⟨G, hG⟩ := exists_nat_gt (b (M ^ 9) * (W * (16 * |B| / ε + 8)) / (Z.card - 2 * W * b (M ^ 9)))
  rw [div_lt_iff₀ (by linarith)] at hG
  have := key G
  linarith

end AuxNs1566.K.AuxNs2291

namespace AuxNs1566.K

open Module AuxNs2291

theorem aux_lem_24876 (h1 : AuxNs249) (h_step_30231 : normDef_35) (h2b : complexDerivNormDef_6) (h_step_53852 : normDef_3) (h_step_45048 : auxDef_14145) (h_step_2250 : AuxNs864) (h5 : aux_sym_2402)
    (aux_sym_10106 : aux_sym_10357) : aux_sym_3205 := by
  intro X V _ _ _ _ _ _ C M K b ξ c F Z hM hK hX hb h_step_31753 hN hFI hF aux_sym_5944
  rcases Z.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp
  have hS := hN.smooth
  have hdim : finrank ℝ (V × ℂ) = finrank ℝ X :=
    (LinearEquiv.ofBijective (fderiv ℝ (fun y => (F y, c y)) x₀).toLinearMap
      (aux_sym_5944 x₀ hx₀).2.2).finrank_eq.symm
  obtain ⟨μ, A, k, g, -, -, hμ, hA, -, -⟩ := hFI.ex
  obtain ⟨J, aux_sym_5952, h_step_29992⟩ := ((h1 X C).2.2.1 (V × ℂ) (M + M)
    (fun x => ((fderiv ℝ F x).prod (A x)).comp (ξ x))
    (fun e => of_norm_lem_26 (deriv_lem_10 h1 hN hF e) (of_norm_lem_11 (hA e) (by omega)))).1 hdim
  have hJ2 : aux_sym_7951 C (2 * M ^ 2) J := .mono (by nlinarith) aux_sym_5952
  have hiff : ∀ x ∈ C.U, J x ≠ 0 ↔ Function.Bijective (fderiv ℝ (fun y => (F y, c y)) x) := by
    intro x hx
    have hcd : DifferentiableAt ℝ c x :=
      (hFI.diff.differentiableOn one_ne_zero).differentiableAt (hS.1.mem_nhds hx)
    have e : ⇑(fderiv ℝ (fun y => (F y, c y)) x) =
        (Equiv.prodCongr (Equiv.refl V) (Equiv.mulLeft₀ (μ x) (hμ x hx).1)) ∘
          ((fderiv ℝ F x).prod (A x)) := by
      funext z
      rw [(deriv_lem_12 h1 hS hF hx).fderiv_prodMk hcd]
      exact Prod.ext rfl ((hμ x hx).2 z)
    rw [h_step_29992 x, e, Equiv.comp_bijective]
    exact Function.Bijective.of_comp_iff (⇑((fderiv ℝ F x).prod (A x))) (hN.bij x hx)
  obtain ⟨hN1, h_step_9281⟩ := (h_step_53852 X X C M ξ (by omega) hN).1 _ J hJ2
  have h_step_40367 : 100 ≤ M ^ 2 := by nlinarith
  have h_step_24407 : 10 * M ≤ M ^ 2 := by nlinarith
  have h_step_7688 := aux_sym_1678 h1 h_step_30231 h2b h_step_53852 h_step_45048 h_step_2250 h5 aux_sym_10106 (C.aux_decl_367 J) M (M + 2 * M ^ 2 + 2) K
    (fun m => b (m + 2 * M ^ 2 + 3)) ξ c F Z hM hX (by omega) (by omega)
    (fun _ _ h => hb (by omega)) ((h2b X C b _ hS).2.1 J hJ2 h_step_31753) hN1 (h_step_9281 K c hFI)
    (fun l => aux_lem_4540 J (.mono (by omega) (hF l)))
    (by rw [← hdim, finrank_prod, Complex.finrank_real_complex])
    ⟨hN1.smooth.1, (((h1 X C).1 hS V M F hF).prodMk hFI.diff).mono fun x hx => hx.1,
      fun x hx => (hiff x hx.1).1 hx.2⟩
    fun x hx => ⟨⟨(aux_sym_5944 x hx).1, (hiff x (aux_sym_5944 x hx).1).2 (aux_sym_5944 x hx).2.2⟩, (aux_sym_5944 x hx).2.1⟩
  have aux_sym_1276 : Z.card ≤ 2 * (16 * ((M + 2 * M ^ 2 + 2) * K + 3) + 4) * b (M ^ 9 + 2 * M ^ 2 + 3) := by
    exact_mod_cast h_step_7688
  have h_step_256 : M ^ 2 ≤ M ^ 9 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h_step_42554 : 10 * M ^ 9 ≤ M ^ 10 := by rw [pow_succ' M 9]; exact Nat.mul_le_mul_right _ hM
  refine aux_sym_1276.trans (Nat.mul_le_mul ?_ (hb (by omega)))
  have aux_sym_755 : M ^ 4 = M ^ 2 * M ^ 2 := by ring
  have aux_sym_1323 : (M + 2 * M ^ 2 + 2) * K ≤ 3 * M ^ 2 * K := Nat.mul_le_mul_right _ (by omega)
  have aux_sym_1492 : 100 * (M ^ 2 * K) ≤ K * M ^ 4 := by rw [aux_sym_755]; nlinarith [Nat.zero_le (M ^ 2 * K)]
  have aux_sym_4257 : 100 ≤ M ^ 2 * K := by nlinarith
  nlinarith

end AuxNs1566.K
