import Proofs.MvPolynomial.MvpolyComplexDist2
import Proofs.MvPolynomial.MvpolyMatrixComplex85
import Proofs.Complex.ComplexLe4
import Proofs.Matrix.MatrixEventuallyFilterLe
import Proofs.MvPolynomial.MvpolyMatrixSubmoduleLe13
import Proofs.MvPolynomial.MvpolyMatrixSubmoduleLt3

set_option autoImplicit false
noncomputable section
namespace AuxNs5875.C
open aux_sym_6671 AuxNs1671 AuxNs1671.AuxNs6218 MvPolynomial Filter Topology aux_sym_4729 aux_sym_4729.AuxNs475
open aux_sym_9078 (aux_sym_3628)
open aux_sym_9078.aux_sym_5475 (sym aux_sym_1184 aux_sym_6959 aux_eq_lem_13595 complex_analytic_lem_51 aux_eq_lem_6860 aux_eq_lem_10538)
open aux_sym_3620.AuxNs931 (aux_lem_31096 aux_lem_26670 aux_lem_32003 aux_lem_12079)
open AuxNs893.C.AuxNs539 (aux_decl_297 analytic_lem complex_analytic_lem_115 aux_lem_13387)
open aux_sym_6671.N.AuxNs1064 (aux_lem_27236 aux_sym_5811)
variable {g r M n Z b : ℕ} {B : AuxNs6218 g} {κ : Type} {θ : aux_sym_3583 B.D.n ℝ → κ → ℂ} {𝔉 : aux_sym_3583 B.D.n ℝ → Prop}

theorem aux_lem_1614 : aux_sym_995 fun 𝔉 c => auxDef_232 r M B θ 𝔉 n c where
  un ι _ 𝔉 c k h hk e ι' L β _ Y T v f Q e0 e1 c1 y hf hQ hT hc := by
    obtain ⟨i, T', u, w, x⟩ := aux_sym_2832.N.aux_sym_6291 (fun _ : ι => (c : ℝ)) (fun i p => 𝔉 i p.2) (fun p m => (hT p m).2.1)
      ((mul_le_mul_of_nonneg_right (by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; exact_mod_cast Nat.mul_le_mul_right c hk)
        (Real.rpow_nonneg (zero_le_one.trans y) _)).trans_lt hc)
    obtain ⟨p, m, p', m', k⟩ := h i e ι' L β Y T' v f Q e0 e1 c1 y hf hQ (fun p m => ⟨(hT p (u m)).1, w p m, (hT p (u m)).2.2⟩) x
    exact ⟨p, u m, p', u m', k⟩
  up _ _ _ _ h u l e ι' L β _ Y T v f Q e0 e1 c1 y hf hQ hT hc := h e ι' L β Y T v f Q e0 e1 c1 y hf hQ
    (fun p m => ⟨(hT p m).1, u _ (hT p m).2.1, (hT p m).2.2⟩)
    ((mul_le_mul_of_nonneg_right (Nat.cast_le.2 l) (Real.rpow_nonneg (zero_le_one.trans y) _)).trans_lt hc)

theorem aux_lem_15772 [Fintype κ] (aux_sym_4323 : AuxNs3786.auxDef_8018) (coe : AuxNs893.C.AuxNs2224) (aux_sym_5636 : AuxNs893.C.AuxNs1463) (aux_sym_725 : aux_sym_9078.aux_sym_5475.aux_sym_8014) (aux_sym_8130 : cardListDef_3) (aux_sym_1573 : aux_sym_3620.aux_sym_8606 (g + 1) M b)
    (h1 : b ≤ Z) (h2 : g + r ≤ Z) (h3 : n ≤ Z) (aux_sym_7419 : aux_sym_6058 Z) (ce : aux_sym_9224 B.D θ Z 𝔉) : auxDef_232 r M B θ 𝔉 n (A 22 Z) := by
  classical
  intro e ι aux_sym_10140 β _ Y S v f Q he en h_step_16895 hY hf hQ hS hc
  have h_step_3116 := aux_sym_3620.aux_sym_10360.aux_lem_21743
  obtain ⟨a, aux_sym_7132, w, u, aux_sym_3055, aux_sym_2416, aux_sym_9490⟩ := ce
  obtain ⟨I, _, _, L₀, τ, z, s, c1, c2, aux_sym_10146, aux_sym_10046, aux_sym_4544, aux_sym_6327, aux_sym_6317, aux_sym_4986⟩ := aux_sym_8130 g r a M b (A 1 Z) aux_sym_1573 (AuxNs4961.aux_sym_151 h1) (AuxNs4961.ad (j := 0) aux_sym_7419 h2 aux_sym_7132)
  rw [AuxNs4961.aux_eq_lem_6854] at c1 c2 aux_sym_10146 aux_sym_6317 aux_sym_4986
  obtain ⟨L, l1, aux_sym_1247, aux_sym_2187, aux_sym_3490, aux_sym_10256⟩ := aux_sym_9490 I L₀ z _ _ (AuxNs4961.aux_sym_151 le_rfl) aux_sym_10146 c2
  rw [AuxNs4961.aux_eq_lem_6854] at aux_sym_1247 aux_sym_2187 aux_sym_3490 aux_sym_10256
  have aux_sym_3389 : A (9 + 1) Z ≤ A 16 Z := AuxNs4961.aux_le_lem_8047 (by decide)
  have aux_sym_8407 : 16 ≤ A 16 Z := AuxNs4961.aux_sym_2745 aux_sym_7419 (by decide)
  have aux_sym_6691 : 2 * (n * (A 16 Z + A 16 Z)) ≤ A 19 Z := AuxNs4961.aux_sym_255 aux_sym_7419 (AuxNs4961.aux_sym_2745 aux_sym_7419 (by decide)) (AuxNs4961.aux_sym_255 aux_sym_7419 (AuxNs4961.aux_sym_151 h3) (AuxNs4961.ad aux_sym_7419 le_rfl le_rfl))
  have aux_sym_5404 : n + A 16 Z ≤ A 19 Z := AuxNs4961.ad aux_sym_7419 (AuxNs4961.aux_sym_151 h3) (AuxNs4961.aux_le_lem_8047 (by decide))
  have aux_sym_9087 : AuxNs6402.aux_sym_8248 (Fintype.card ι + (20 + 7) + 11) (A 19 Z) ≤ A 22 Z := by
    rw [← aux_sym_3620.aux_eq_lem_5002, AuxNs4961.aux_eq_lem_3028 (j := 21)]
    exact (AuxNs5875.aux_le_lem_5141 _ _).trans (ack_le_ack (by decide) (AuxNs4961.ad aux_sym_7419 (AuxNs4961.aux_le_lem_8047 (by decide))
      (le_trans (by omega) (AuxNs4961.ad aux_sym_7419 (AuxNs4961.aux_sym_151 h3) (AuxNs4961.aux_sym_2745 aux_sym_7419 (show 38 ≤ _ by decide))))))
  obtain ⟨K, hK⟩ := aux_sym_3620.aux_sym_10360.aux_lem_10676 I L _ _ aux_sym_8407 (by decide) aux_sym_1247 aux_sym_2187
  obtain ⟨F, f1, f2⟩ := aux_sym_3620.C.mvpoly_complex_eq_zero_lem_10 (Set.range f)
  obtain ⟨F', aux_sym_1323, aux_sym_1492⟩ := aux_sym_3620.C.mvpoly_complex_eq_zero_lem_10 (Set.range Q)
  have aux_sym_4960 : ∀ t, sym (aux_sym_1184 (τ t)) = τ t := fun t => aux_eq_lem_13595 (aux_sym_4544 t).1.1
  choose k aux_sym_3657 aux_sym_9236 using fun n' : F => show ∃ k ≤ n, n'.1.IsHomogeneous k by
    obtain ⟨j, hj⟩ := f1 n'.2
    exact hj ▸ (hf j).1
  have aux_sym_5495 : ∀ x ∈ aux_sym_8115 a, ∀ T (P : F), eval (aux_sym_2838 (aux_sym_2832.co M) θ ((T, w x) : B.P r)) P.1 = 0 ↔
      eval (fun i => aux_sym_2832.co M T i.1 * u x i.2) P.1 = 0 := fun x m T P => by
    obtain ⟨c, c0, q⟩ := (aux_sym_2416 x m).2.2.2.1
    rw [show aux_sym_2838 (aux_sym_2832.co M) θ ((T, w x) : B.P r) = fun i => c * (aux_sym_2832.co M T i.1 * u x i.2) from funext fun i => by
      rw [aux_sym_2838, q]; exact mul_left_comm _ _ _, aux_sym_3620.C.aux_lem_5346 (aux_sym_9236 P), mul_eq_zero_iff_left (pow_ne_zero _ c0)]
  choose! tt ht using fun p hp => show ∃ t, ((τ t, w (z t)) : B.P r) = p from
    let ⟨x, m, q⟩ := aux_sym_3055 _ (hS p hp).2.1
    let ⟨t, t1, t2⟩ := aux_sym_6327 _ (hS p hp).1 x m
    ⟨t, Prod.ext t1 ((congrArg w t2).trans q)⟩
  have a1 : ∀ ξ, AnalyticAt ℂ (fun ξ : aux_sym_6959 (g + r) ⊕ Fin a → ℂ => ξ ∘ Sum.inl) ξ := fun ξ =>
    analyticAt_pi_iff.2 fun i => analyticAt_pi_iff.1 analyticAt_id _
  have a2 : ∀ ξ, AnalyticAt ℂ (fun ξ : aux_sym_6959 (g + r) ⊕ Fin a → ℂ => ξ ∘ Sum.inr) ξ := fun ξ =>
    analyticAt_pi_iff.2 fun i => analyticAt_pi_iff.1 analyticAt_id _
  have a3 : ∀ ξ : aux_sym_6959 (g + r) ⊕ Fin a → ℂ, ξ ∘ Sum.inr ∈ aux_sym_8115 a → AnalyticAt ℂ
      (fun ξ : aux_sym_6959 (g + r) ⊕ Fin a → ℂ => aux_decl_368 ((sym (ξ ∘ .inl), w (ξ ∘ .inr)) : B.P r)) ξ := fun ξ m => analyticAt_pi_iff.2 (by
    rintro (i | i)
    exacts [complex_analytic_lem_51 (a1 ξ) _ _, ((aux_sym_2416 _ m).2.1 i).comp_of_eq (a2 ξ) rfl])
  obtain ⟨_, m1, _, aux_sym_1112, d, ζ, g1, g2, aux_sym_8244, aux_sym_10718, aux_sym_1654, aux_sym_4651, aux_sym_421⟩ := aux_decl_297 (N := F ⊕ F') (B := aux_sym_6959 (g + r) ⊕ Fin a)
    (ψ := Sum.elim (fun P p => eval (fun i => aux_sym_2832.co M (sym (p.2 ∘ .inl)) i.1 * u (p.2 ∘ .inr) i.2) P.1)
      fun P p => eval (Sum.elim p.1 (aux_decl_368 ((sym (p.2 ∘ .inl), w (p.2 ∘ .inr)) : B.P r))) P.1)
    aux_sym_3620.C.aux_lem_31006 AuxNs6402.A.aux_lem_12351 h_step_3116 aux_sym_4323 K (L := L) (y := fun t => Sum.elim (aux_sym_1184 (τ t)) (z t)) (continuous_pi (by
      rintro (i | i)
      exacts [((aux_lem_12079 h_step_3116 (aux_sym_6317 _ _) aux_sym_10146.aux_sym_9531).1 0).continuous, (continuous_apply i).comp aux_sym_10146.aux_sym_5420.continuous]))
    (fun t t' h => aux_sym_10046 (Prod.ext ((aux_sym_4960 t).symm.trans ((congrArg sym (funext fun i => congrFun h (.inl i))).trans (aux_sym_4960 t')))
      (funext fun i => congrFun h (.inr i)))) (by
      rintro (P | P) d t
      · exact (AnalyticOnNhd.eval_mvPolynomial P.1 _ trivial).comp (analyticAt_pi_iff.2 fun i =>
          ((analytic_lem coe aux_sym_5636 M ((aux_sym_4960 t).symm ▸ (aux_sym_4544 t).1) i.1).comp_of_eq ((a1 _).comp analyticAt_snd) rfl).mul
            (((aux_sym_2416 _ (aux_sym_10146.aux_sym_3409 t)).2.2.1 i.2).comp_of_eq ((a2 _).comp analyticAt_snd) rfl))
      · refine (AnalyticOnNhd.eval_mvPolynomial P.1 _ trivial).comp (analyticAt_pi_iff.2 ?_)
        rintro (i | i)
        exacts [analyticAt_pi_iff.1 analyticAt_fst i, analyticAt_pi_iff.1
          ((a3 (Sum.elim (aux_sym_1184 (τ t)) (z t)) (aux_sym_10146.aux_sym_3409 t)).comp_of_eq analyticAt_snd rfl) i])
    (Sum.elim (fun i t => s t * aux_sym_2832.co M (τ t) i.1 * u (z t) i.2) fun i t => aux_decl_368 ((τ t, w (z t)) : B.P r) i)
    (Sum.elim (fun P => rename (.inr ∘ .inl) P.1) fun P => rename (Sum.map id .inr) P.1) (D := A 16 Z + A 16 Z) (by
      rintro (i | i | i)
      exacts [aux_lem_32003 (aux_lem_31096 (aux_lem_26670 l1 (aux_sym_4986 i.1)) aux_sym_3389) (aux_sym_3490 i.2), aux_lem_31096 (aux_lem_26670 l1 (aux_sym_6317 i.1 i.2)) (by omega), aux_lem_31096 (aux_sym_10256 i) le_self_add]) (by
      rintro (P | P) <;> refine (totalDegree_rename_le _ _).trans ?_
      · exact (aux_sym_9236 P).totalDegree_le.trans (aux_sym_3657 P)
      · obtain ⟨j, hj⟩ := aux_sym_1323 P.2
        exact hj ▸ hQ j) (by
      rintro (P | P) d t <;> simp only [Sum.elim_inl, Sum.elim_inr, eval_rename, Sum.elim_comp_inl, Sum.elim_comp_inr, aux_sym_4960]
      · exact (congrArg (eval · P.1 = 0) (funext fun i => mul_assoc _ _ _)).to_iff.trans
          ((congrArg (· = 0) (aux_sym_3620.C.aux_lem_5346 (aux_sym_9236 P) _ _)).to_iff.trans (mul_eq_zero_iff_left (pow_ne_zero _ (aux_sym_4544 t).2)))
      · exact (congrArg (eval · P.1 = 0) (funext fun o => by cases o <;> rfl)).to_iff)
    (by omega) aux_sym_6691 (hK _ .inr _ (le_of_add_le_right aux_sym_5404) (by rw [Fintype.card_sum]; omega)) hY (S.image tt)
    (fun t => v (τ t, w (z t))) (Finset.forall_mem_image.2 fun p hp => ⟨by
      rintro (P | P) <;> simp only [Sum.elim_inl, Sum.elim_inr, Sum.elim_comp_inl, Sum.elim_comp_inr, aux_sym_4960]
      · obtain ⟨j, hj⟩ := f1 P.2
        rw [← aux_sym_5495 _ (aux_sym_10146.aux_sym_3409 _), ht p hp]
        exact hj ▸ (hS p hp).2.2.1 j
      · obtain ⟨j, hj⟩ := aux_sym_1323 P.2
        rw [ht p hp]
        exact hj ▸ (hS p hp).2.2.2.1 j, (ht p hp).symm ▸ (hS p hp).2.2.2.2⟩) (by
      rw [Finset.card_image_of_injOn fun p hp q hq h => (ht p hp).symm.trans
        ((congrArg (fun t => ((τ t, w (z t)) : B.P r)) h).trans (ht q hq))]
      exact (mul_le_mul (Nat.cast_le.2 aux_sym_9087) (Real.rpow_le_rpow_of_exponent_le hY (one_div_le_one_div_of_le (Nat.cast_pos.2 he)
        (Nat.cast_le.2 (by omega)))) (Real.rpow_nonneg (zero_le_one.trans hY) _) (Nat.cast_nonneg _)).trans_lt hc)
  obtain ⟨⟨p, hp, rfl⟩, p', hp', rfl⟩ := And.intro (Finset.mem_image.1 m1) (Finset.mem_image.1 aux_sym_1112)
  choose H H0 hH using aux_sym_421
  have z0 : ζ 0 ∘ .inr ∈ aux_sym_8115 a := aux_sym_8244 ▸ aux_sym_10146.aux_sym_3409 _
  have s0 : sym (ζ 0 ∘ .inl) = τ (tt p) := aux_sym_8244 ▸ aux_sym_4960 _
  have op : IsOpen (aux_sym_8115 a) := by
    rw [aux_sym_8115, Set.setOf_forall]
    exact isOpen_iInter_of_finite fun j => (isOpen_lt (by fun_prop) continuous_const).and (isOpen_lt continuous_const (by fun_prop))
  obtain ⟨ρ, r1, r2⟩ := aux_lem_27236 ((((a3 _ z0).comp g2).eventually_analyticAt.and g1.eventually_analyticAt).and
    (((((a2 _).comp g2).continuousAt.eventually ((op.eventually_mem z0).and (eventually_nhdsWithin_iff.1 (aux_sym_2416 _ z0).2.2.2.2))).and
      (((complex_analytic_lem_115 _).comp ((a1 _).comp g2)).continuousAt.eventually_mem ((aux_sym_725 g).1.mem_nhds ((aux_lem_13387 (aux_eq_lem_10538 _)).2
        (Set.mem_of_eq_of_mem s0 (aux_sym_4544 _).1))))).and (aux_sym_4651.and (eventually_all.2 fun e => eventually_all.2 (hH e)))))
  have o := aux_sym_5811 fun t ht => (r1 t ht).1.1
  rw [← aux_sym_8244] at aux_sym_1654
  refine ⟨p, hp, p', hp', fun t => (sym (ζ (ρ * t) ∘ .inl), w (ζ (ρ * t) ∘ .inr)), fun t => d (ρ * t),
    ⟨⟨fun i => o (.inl i), fun t ht => (aux_lem_13387 (aux_eq_lem_10538 _)).1 (r1 t ht).2.1.2⟩, fun i => o (.inr i),
      fun t ht => (aux_sym_2416 _ (r1 t ht).2.1.1.1).1, by_contra fun q => aux_sym_1654 (r2 (fun s => ζ s = ζ 0) fun t ht => ?_)⟩,
    aux_sym_5811 (f := d) fun t ht => (r1 t ht).1.2, ?_, ?_, fun j => ⟨H (j 0) (j 1), H0 _ _, fun t ht => ?_⟩, fun t ht =>
      ⟨fun k => f2 _ (fun P => (aux_sym_5495 _ (r1 t ht).2.1.1.1 _ P).2 ((r1 t ht).2.2.1 (.inl P))) _ ⟨k, rfl⟩,
        fun l => aux_sym_1492 _ (fun P => (r1 t ht).2.2.1 (.inr P)) _ ⟨l, rfl⟩⟩⟩
  · have := of_not_not fun m => q ⟨t, ht, m⟩
    simp only [mul_zero, Prod.mk.injEq] at this
    exact funext (Sum.rec (congrFun (aux_eq_lem_6860 this.1)) (congrFun (of_not_not fun m => (r1 t ht).2.1.1.2 m this.2)))
  · show ((sym (ζ (ρ * 0) ∘ .inl), w (ζ (ρ * 0) ∘ .inr)) : B.P r) = p
    rw [mul_zero, s0, aux_sym_8244]
    exact ht p hp
  · show d (ρ * 0) = _
    rw [mul_zero, aux_sym_10718, ht p' hp']
  · refine (congrArg (eval · _) (funext fun i => ?_)).trans ((r1 t ht).2.2.2 (j 0) (j 1))
    fin_cases i <;> rfl

theorem aux_lem_11665 (H : aux_sym_9386.aux_sym_10496) (ho : AuxStruct23.complexContinuousNormDef_2) (ce : auxDef_8050) (aux_sym_10449 : auxDef_2474) (li : auxDef_2454) (aux_sym_4440 : auxDef_9806) (aux_sym_4565 : auxDef_13956) (un : auxDef_6783) (no : auxDef_10920) (aux_sym_6407 : AuxNs475.auxDef_13518)
    (sg : auxDef_11804) (ac : AuxNs3530.auxDef_3169) (aux_sym_4323 : AuxNs3786.auxDef_8018) (coe : AuxNs893.C.AuxNs2224) (aux_sym_5636 : AuxNs893.C.AuxNs1463) (aux_sym_725 : aux_sym_9078.aux_sym_5475.aux_sym_8014)
    (aux_sym_1573 : ∀ g M, AuxNs893.AuxNs34 5 g M → aux_sym_3620.aux_sym_8606 g M (aux_sym_3620.E 20 M)) (F S) : auxDef_11170 F S := fun aux_sym_8130 G ge aux_sym_9570 g M lv r B R aux_sym_8806 sd => by
  have l : AuxNs34 M R := ⟨lv.1, lv.aux_lem_104 three_pos (le_trans (by omega) (aux_sym_3620.aux_le_lem_6896 6 _)), (aux_sym_3620.aux_le_lem_6896 95 M).trans aux_sym_8806.1⟩
  obtain ⟨K, ζ, z, b₀, aux_sym_3389, i⟩ := aux_sym_9570 B.D M R sd l
  have u := J.aux_le_lem_12 G.toAuxStruct114
  have aux_sym_10729 : aux_sym_6058 (F R) := sd.1.trans (u R)
  have fa : ∀ {j} x, j ≤ 9 → A j x ≤ F x := fun x h => (AuxNs4961.aux_le_lem_8047 h).trans (G.le x)
  have aux_sym_6272 : ∀ x, ack 7 x ≤ F x := fun x => le_trans (ack_le_ack (by decide) le_rfl) (G.aux_sym_1305 x)
  obtain ⟨b, hb⟩ : ∃ b, b = A 3 (F R) := ⟨_, rfl⟩
  have aux_sym_8407 : F R ≤ b := hb ▸ AuxNs4961.aux_sym_151 le_rfl
  have aux_sym_6691 : b ≤ F (F R) := hb ▸ fa _ (by decide)
  have aux_sym_2533 : R ≤ F^[5] R := AuxNs5875.aux_le_lem_8743 G.toAuxStruct114 (m := 0) (by decide) R
  have aux_sym_8581 : aux_sym_6058 (F^[5] R) := sd.1.trans aux_sym_2533
  have := AuxNs334 H ho aux_sym_10449 aux_sym_4565 un no aux_sym_6407 aux_sym_4440 l.1 l.2.1 ((S.C B.D).base M l.1 l.2.1).1
    (li 1 ![ζ] _ aux_sym_10729 (le_trans (by decide) aux_sym_10729) fun i => by rwa [Subsingleton.elim i 0]) (ge B.D R b sd aux_sym_8407).1 ce sg
    (ac B.D _ K M 1 _ _ b i (hb ▸ AuxNs3530.aux_lem_23026 3 aux_sym_3389)) (aux_lem_1614 (r := r) (M := M) (n := R)) (Z := F^[5] R)
    ((AuxNs3530.aux_le_lem_6640 (aux_sym_10729.trans aux_sym_8407) aux_sym_8407).trans ((aux_sym_6272 _).trans (G.mono ((aux_sym_6272 _).trans (G.mono ((fa _ (by decide)).trans (G.mono aux_sym_6691)))))))
    fun _ => aux_lem_15772 aux_sym_4323 coe aux_sym_5636 aux_sym_725 aux_sym_8130 (aux_sym_1573 _ M lv.aux_decl_289) (((aux_sym_3620.aux_le_lem_9176 (by norm_num) M).trans aux_sym_8806.1).trans aux_sym_2533) (aux_sym_8806.2.trans aux_sym_2533) aux_sym_2533 aux_sym_8581
  refine aux_lem_1614.up _ _ _ _ this (fun y ⟨P, p1, p2⟩ => ⟨P, AuxNs3530.aux_lem_1353 p1 ((u R).trans aux_sym_8407), AuxNs3530.aux_lem_9548 p2 (one_div_le_one_div_of_le
    (Nat.cast_pos.2 (lt_of_lt_of_le (by decide) sd.1)) (Nat.cast_le.2 ((u R).trans aux_sym_8407)))⟩) ?_
  exact (AuxNs4961.aux_sym_255 aux_sym_8581 (AuxNs4961.aux_sym_151 le_rfl) (AuxNs4961.aux_sym_255 aux_sym_8581 (AuxNs4961.aux_sym_151 le_rfl) (AuxNs4961.aux_sym_255 aux_sym_8581 (AuxNs4961.aux_sym_151 le_rfl) le_rfl))).trans ((AuxNs4961.aux_le_lem_8047 (k := 9 * 3) (by decide)).trans
    ((AuxNs5875.aux_le_lem_3118 G.toAuxStruct114 3 _).trans ((Function.iterate_add_apply F 3 5 R).ge.trans (AuxNs5875.aux_le_lem_8743 G.toAuxStruct114 (by decide) R))))
end AuxNs5875.C
