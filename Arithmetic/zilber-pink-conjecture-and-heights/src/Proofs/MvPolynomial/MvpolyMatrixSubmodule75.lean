import Proofs.MvPolynomial.MvpolyMatrixSubgroup18
set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_7288
open Matrix Complex Filter Topology Metric aux_sym_9078 aux_sym_9078.aux_sym_6091
open aux_sym_9078.aux_sym_5475 (aux_sym_8611 complexDef_360 sym aux_sym_1184 aux_sym_7103 auxDef_2809 aux_sym_10930 aux_sym_2041 auxDef_13176 AuxNs473 aux_sym_953 aux_sym_5466 MvpolySubgroupComplexStruct6 AuxNs14)
open MvPolynomial (eval)
open aux_sym_9078.aux_sym_10572
open aux_sym_2832.aux_sym_7288.aux_sym_7279 (aux_decl_967 SubmoduleSubmonoidComplexStruct auxDef_993)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem continuous_lem_149 {G : ℕ} : Continuous (aux_sym_1184 : aux_sym_3628 G → complexDef_360 G) := continuous_pi fun p => continuous_id.matrix_elem p.1.1 p.1.2

set_option maxHeartbeats 1000000 in
theorem aux_lem_27464 (l1 : AuxNs382) (aux_sym_1247 : AuxNs459) (aux_sym_10256 : aux_sym_3740) (aux_sym_4350 : aux_sym_5475.aux_sym_2033) (aux_sym_725 : aux_sym_5475.aux_sym_8014) (h_step_14905 : aux_sym_5475.complexAnalyticDef_5) (aux_sym_3338 : complexDef_123) (aux_sym_5150 : aux_sym_5475.auxDef_7665) (ht : auxDef_4982)
    (aux_sym_9236 : aux_sym_5475.aux_sym_10644) (mon : aux_sym_5475.auxDef_11167) (aux_sym_4147 : aux_sym_5475.subgroupComplexDef_7) (aux_sym_2347 : aux_sym_2883) (ch : aux_sym_8136) (aux_sym_10044 : complexDef_431) (aux_sym_1112 : auxDef_12460) (aux_sym_9946 : auxDef_13014) (aux_sym_3185 : auxDef_11251)
    (aux_sym_629 : auxDef_5463) (aux_sym_7003 : mvpolySubgroupSubmonoidDef) (h_step_48867 : mvpolySubgroupComplexDef_2) (aux_sym_10007 : auxDef_993) : mvpolySubmonoidOptionDef := by
  intro g r c₀ d _
  obtain ⟨c₁, aux_sym_7003⟩ := aux_sym_7003
  obtain ⟨c₂, g2⟩ := aux_sym_2365 l1 aux_sym_1247 aux_sym_1112 aux_sym_9946 aux_sym_3185 g r
  obtain ⟨c₃, aux_sym_8244⟩ := aux_sym_2365 l1 aux_sym_1247 aux_sym_1112 aux_sym_9946 aux_sym_3185 (g + g) (r + r)
  obtain ⟨c₄, aux_sym_10007⟩ := aux_sym_10007 (g + g) (r + r) c₀
  obtain ⟨C, hC, aux_sym_6869⟩ := aux_le_lem_2460 aux_sym_1247 aux_sym_2347 (g + r)
  obtain ⟨c, hc⟩ := aux_le_lem_5252 c₀ c₁ (c₂ + c₃ + 1) c₄ C
  refine ⟨c, fun X e _ h S Γ ρ hX hz aux_sym_3836 => ?_⟩
  have hX' : (2 : ℝ) ≤ X := by exact_mod_cast hX
  obtain ⟨⟨π, hF⟩, ⟨π₂, hπ₂, hF₂⟩, h_step_16576⟩ := complex_lem_81 aux_sym_3836 aux_sym_1247 aux_sym_10256 aux_sym_4350 aux_sym_725 h_step_14905 aux_sym_3338 aux_sym_5150 ht aux_sym_9236 mon aux_sym_4147 aux_sym_1112 aux_sym_9946 aux_sym_629 h_step_48867
  have hW : (1 : ℝ) ≤ X ^ c₁ := one_le_pow₀ (by linarith)
  obtain ⟨lam, aux_sym_6910⟩ : ∃ lam : ℝ, lam = X * X ^ c₁ := ⟨_, rfl⟩
  have aux_sym_10764 := fun p (hp : p ∈ S) => mem_of_norm_exp_lem aux_sym_3836 aux_sym_9946 aux_sym_629 hp hW
  obtain ⟨s, y, n, β, aux_sym_5201, T, A, b, o, σ, a, k, P0, h_step_45986, h_step_16836, h_step_6258, hc0, hR, h_step_16590, h_step_39849, aux_sym_8683, hgen, hk, hch, hE⟩ :=
    aux_sym_7003 _ _ d e X h S Γ (aux_sym_2184 (g := g + g) (r := r + r) (lam + 1)) Γ.subtype hX' aux_sym_3836.size hz aux_sym_3836.aux_sym_5928 aux_sym_3836.conn aux_sym_3836.fld_984
      ⟨fun _ _ => analyticAt_id.add analyticAt_const, fun p hp h2 => show sym _ ∈ aux_sym_5808 _ by
        rw [aux_eq_lem_6991, aux_sym_6910]; exact aux_lem_25358 (aux_sym_3836.aux_sym_7739 p hp).1 (aux_lem_7791 (aux_sym_10764 p hp h2).1), fun γ p hp => by
        show _ = aux_sym_1184 (aux_sym_47 γ.1.1 (sym (aux_sym_2184 (g := g + g) (r := r + r) (lam + 1) p.2.1)))
        rw [aux_eq_lem_6991, up, (aux_eq_lem_2325 aux_sym_1247 aux_sym_1112 aux_sym_9946 (aux_lem_23150 aux_sym_3836 aux_sym_629 γ) (aux_sym_3836.aux_sym_7739 p hp).1).2.2 _ (of_complex_lem_378 _)]
        rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = _ := ⟨_, rfl⟩
  replace hc := hc X Y hX' hY
  rw [← aux_sym_6910] at aux_sym_10764 hY
  have aux_sym_7933 : 0 ≤ lam := by rw [aux_sym_6910]; positivity
  clear aux_sym_6910
  generalize (X : ℝ) ^ c₁ = W at *
  have v0 : 0 ≤ (X + W) ^ c₀ := by positivity
  obtain ⟨V₀, hV⟩ : ∃ V₀ : ℝ, V₀ = (X + W) ^ c₀ + lam + 1 := ⟨_, rfl⟩
  rw [← hV] at hY
  push_cast at hY
  have v2 : 0 ≤ c₂ * V₀ := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have v3 : 0 ≤ c₃ * V₀ := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have aux_sym_3129 : 0 ≤ Y ^ c₄ := pow_nonneg (by linarith) _
  have aux_sym_6691 : 2 ≤ Real.exp V₀ := by linarith [Real.add_one_le_exp V₀]
  have aux_sym_3452 : |lam + 1| ≤ Real.exp V₀ := by rw [abs_of_nonneg (by linarith)]; linarith [Real.add_one_le_exp V₀]
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = Real.exp (W + 2 * X + 2) := ⟨_, rfl⟩
  have aux_sym_5336 : 1 ≤ K := hK ▸ Real.one_le_exp (by linarith)
  have aux_sym_5270 : 0 ≤ K := by linarith
  have aux_sym_5555 : 1 ≤ K * K := one_le_mul_of_one_le_of_one_le aux_sym_5336 aux_sym_5336
  have h_step_17002 : 1 ≤ K * K * (K * K) := one_le_mul_of_one_le_of_one_le aux_sym_5555 aux_sym_5555
  have aux_sym_6175 : Real.exp W ≤ K := hK ▸ Real.exp_le_exp.2 (by linarith)
  have fin : C * Real.exp V₀ ^ c₂ * (K * K * (K * K)) ≤ 2 ^ X ^ c := by
    refine le_trans ?_ (aux_lem_14521 (t := C + c₂ * V₀ + 4 * (W + 2 * X + 2)) (by push_cast; linarith))
    rw [Real.exp_add, Real.exp_add, Real.exp_nat_mul, hK, ← Real.exp_add, ← Real.exp_add]
    gcongr
    · linarith [Real.add_one_le_exp C]
    · linarith
  let F : Bool → complexDef_360 (aux_sym_4202 g r) → complexDef_360 (g + r) := fun j v => aux_decl_508 (aux_sym_9982 j) (aux_sym_2184 (g := g + g) (r := r + r) (lam + 1) v)
  have sF : ∀ j v, sym (F j v) = up (lam + 1) (aux_sym_2646 j v) := fun j v => by
    simp only [F]; rw [aux_eq_lem_1417, aux_eq_lem_6991, aux_eq_lem_9682]; rfl
  have cF : ∀ j v, F j v = aux_sym_1184 (up (lam + 1) (aux_sym_2646 j v)) := fun j v => by rw [← sF, ((aux_sym_4350 _).2.1 _).1]
  have aux_sym_624 : ∀ j v, AnalyticAt ℂ (F j) v := fun j v => (complex_analytic_lem_134 _ _).comp (analyticAt_id.add analyticAt_const)
  have mF : ∀ p ∈ S, ‖p.1‖ ≤ Real.exp W → ∀ j, up (lam + 1) (aux_sym_2646 j p.2.1) ∈ aux_sym_5808 (g + r) := fun p hp h2 j =>
    aux_lem_25358 (aux_sym_9624 aux_sym_3836 aux_sym_629 hp j) (aux_lem_7791 ((aux_sym_10764 p hp h2).2 j))
  have aux_sym_8653 : ∀ p ∈ S, ∀ (γ : Γ) j, up (lam + 1) (aux_sym_2646 j (auxDef_2809 γ.1 p.2.1)) = aux_sym_47 (ρ j γ).1 (up (lam + 1) (aux_sym_2646 j p.2.1)) :=
    fun p hp γ j => by
      rw [aux_eq_lem_6409 aux_sym_3836 h_step_14905 aux_sym_629 γ hp, up, up, (aux_eq_lem_2325 aux_sym_1247 aux_sym_1112 aux_sym_9946 ((aux_sym_3836.grp γ).2.2 j) (aux_sym_9624 aux_sym_3836 aux_sym_629 hp j)).2.2 _ (of_complex_lem_378 _)]
  have h_step_13205 : ∀ i, ∀ u ∈ AuxNs14, (aux_sym_7026 s y u, β i u) ∈ S := fun i => (P0.aux_sym_1028 i).2
  have hM := fun i j => aux_sym_10044 (g + r) (aux_sym_5201 i) (fun u => F j (β i u).1) (ρ j (T i))
    (fun u hu => (aux_sym_624 j _).comp (complex_lem_293 (P0.aux_sym_1028 i).1 u hu))
    (fun u hu => show sym _ ∈ aux_sym_5808 _ by rw [sF]; exact mF _ (h_step_13205 i u hu) (h_step_45986 u hu) j) (P0.aux_sym_5201 i).1 (aux_lem_16054 aux_sym_3836 j _)
    fun u hu => by
      rw [(P0.aux_sym_5201 i).2.2 u hu, auxDef_2809, sF, cF]
      exact congrArg aux_sym_1184 (aux_sym_8653 _ (h_step_13205 i u hu) (T i) j)
  obtain ⟨h₀, n₀⟩ := h_step_39849 0 (mem_ball_self h_step_6258.1)
  have r₀ := aux_sym_8683 0 1 one_pos zero_le_one
  rw [Nat.cast_zero, zero_div, Nat.cast_one, Real.log_one, add_zero] at r₀
  choose α hα h_step_54163 using (aux_sym_3836.aux_sym_4329 W (by linarith) _ h₀ r₀).2
  replace h_step_54163 : ∀ j, aux_sym_5701 (Real.exp V₀) (aux_sym_8744 (aux_sym_47 (α j).1 (aux_sym_2646 j (σ 0).1))) := fun j =>
    aux_lem_804 (h_step_54163 j) (Real.exp_le_exp.2 (by linarith))
  have m₀ : ∀ j, aux_sym_2646 j (σ 0).1 ∈ aux_sym_10858 g r := aux_sym_9624 aux_sym_3836 aux_sym_629 h₀
  have s₀ : ∀ j, up (lam + 1) (aux_sym_2646 j (σ 0).1) ∈ aux_sym_5808 (g + r) := mF _ h₀ n₀
  have f₀ := fun j => g2 _ (m₀ j) lam _ (α j) (hα j) aux_sym_6691 aux_sym_3452 ((aux_sym_10764 _ h₀ n₀).2 j) (h_step_54163 j)
  have h_step_16094 : ∀ i j (κ : aux_sym_5458 (g + r)), Eqv (K * K * (K * K)) (up (lam + 1) (aux_sym_2646 j (σ 0).1))
      (aux_sym_47 κ.1 (up (lam + 1) (aux_sym_2646 i (σ 0).1))) → aux_sym_5701 (2 ^ X ^ c) (α j * κ * (α i)⁻¹).1 := fun i j κ a =>
    aux_lem_804 (aux_sym_6869 _ (s₀ i) _ (s₀ j) _ _ κ _ _ h_step_17002 (f₀ i) (f₀ j) a) fin
  have h_step_13270 : ∀ i j, up (lam + 1) (aux_sym_2646 j (β i I).1) ∈ aux_sym_5808 (g + r) := fun i => mF _ (h_step_13205 i I aux_mem_lem_199) (h_step_45986 I aux_mem_lem_199)
  have e1 : ∀ i j, Eqv K (up (lam + 1) (aux_sym_2646 j (σ 0).1)) (up (lam + 1) (aux_sym_2646 j (β i I).1)) := fun i j => by
    have := hE i _ (aux_decl_508 (aux_sym_9982 j)) (fun v _ => complex_analytic_lem_134 _ v) (aux_lem_1065 (aux_injective_lem_331 j))
    rw [h_step_16590] at this
    refine aux_lem_18997 ?_ (s₀ j) (h_step_13270 i j) aux_sym_6175
    rw [← sF, ← sF]; exact this
  have aux_sym_4428 : ∀ i, (aux_sym_5201 i : ℝ) ^ 2 + 4 ≤ K := fun i =>
    hK ▸ (exp_le_lem_339 0 (aux_sym_5201 i) _ (by push_cast; linarith) (by linarith [(P0.aux_sym_5201 i).2.1])).2
  have e2 : ∀ i j b, complexTendstoNhdsDef (fun u => aux_sym_2646 j (β i u).1) b → up (lam + 1) b ∈ aux_sym_5808 (g + r) ∧
      Eqv (K * K) (up (lam + 1) (aux_sym_2646 j (σ 0).1)) (up (lam + 1) b) := fun i j b hb => by
    obtain ⟨a1, a2⟩ := tendsto_nhds_mem_of_complex_lem lam hb fun u hu => (aux_sym_10764 _ (h_step_13205 i u hu) (h_step_45986 u hu)).2 j
    have := (hM i j).2.2.2.2.2 (aux_sym_1184 (up (lam + 1) b)) ⟨show sym _ ∈ aux_sym_5808 _ by rwa [aux_eq_lem_13595 a1.1], by
      simpa only [cF] using a2⟩
    rw [sF, aux_eq_lem_13595 a1.1] at this
    exact ⟨a1, aux_lem_4045 (e1 i j) (aux_lem_18997 this (h_step_13270 i j) a1
      (le_trans (by nlinarith [sq_nonneg ((aux_sym_5201 i : ℝ) - 2)]) (aux_sym_4428 i))) aux_sym_5270 aux_sym_5270⟩
  obtain ⟨δ, hδ, -, h_step_48822⟩ := (aux_sym_629 g r g r).2.1 _ _ (hα false) (hα true)
  have aux_sym_8429 : ∀ p ∈ S, aux_sym_47 δ.1 (sym p.2.1) = aux_sym_2836 (aux_sym_47 (α false).1 (aux_sym_2646 false p.2.1)) (aux_sym_47 (α true).1 (aux_sym_2646 true p.2.1)) :=
    fun p hp => by rw [← h_step_48822 _ (aux_sym_9624 aux_sym_3836 aux_sym_629 hp false) _ (aux_sym_9624 aux_sym_3836 aux_sym_629 hp true), ← (aux_sym_3836.aux_sym_7739 p hp).2]
  have sh : ∀ t, aux_decl_967 (lam + 1) (a.β t) = sym (σ t).1 := fun t => by rw [h_step_16590, aux_decl_967, aux_eq_lem_6991, aux_eq_lem_180]
  obtain ⟨_, ⟨p, hp, rfl⟩, N, N', n1, aux_sym_6544, aux_sym_1186, aux_sym_9071, aux_sym_9878⟩ := aux_sym_10007 Γ Γ.subtype π₂ ((fun p => sym p.2.1) '' S) A a (lam + 1) Y δ
    ⟨by linarith, aux_sym_3452.trans (Real.exp_le_exp.2 (by linarith)), by rintro _ ⟨p, hp, rfl⟩; exact (aux_sym_3836.aux_sym_7739 p hp).1,
      fun γ => ⟨aux_lem_23150 aux_sym_3836 aux_sym_629 γ, hπ₂ γ⟩,
      by rintro γ _ ⟨p, hp, rfl⟩; exact ⟨_, aux_sym_3836.aux_sym_5928.aux_sym_940 γ.1 γ.2 p hp, aux_sym_7254 aux_sym_3836 h_step_14905 γ hp⟩, hF₂, by
        rintro U hU _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ x hx
        obtain ⟨n, c, γ, H⟩ := h_step_16576 p hp q hq
        rw [H x (hU x hx).1]
        exact sum_mem fun i _ => Submodule.smul_mem _ _
          (Submodule.subset_span ⟨_, U.sub_mem ((hU x hx).2 (γ i)) hx, rfl⟩),
      hgen, ⟨h_step_6258, hc0, le_trans (Real.exp_le_exp.2 (by linarith)) hR⟩, ⟨k, by linarith, hch⟩, fun m Q hQ hm hlt => by
        obtain ⟨hξ, -⟩ := h_step_39849 ((m : ℂ) / Q) (by
          rw [mem_ball_zero_iff, norm_div, Complex.norm_natCast, Complex.norm_natCast]; exact hlt)
        have hl : 0 ≤ Real.log Q := Real.log_natCast_nonneg Q
        obtain ⟨N, a1, a2⟩ := (aux_sym_3836.aux_sym_4329 _ (by linarith) _ hξ (aux_sym_8683 m Q hQ hm)).1
        rw [sh]
        exact ⟨⟨_, hξ, rfl⟩, N, a1, a2.trans (pow_le_pow_left₀ (by linarith) (by linarith) _)⟩⟩ hδ (by
      have a1 := (aux_eq_lem_2325 aux_sym_1247 aux_sym_1112 aux_sym_9946 hδ (aux_sym_3836.aux_sym_7739 _ h₀).1).1
      have a2 := aux_sym_8244 _ (aux_sym_3836.aux_sym_7739 _ h₀).1 lam _ δ hδ aux_sym_6691 aux_sym_3452 (aux_sym_10764 _ h₀ n₀).1 (by
        rw [aux_sym_8429 _ h₀] at a1 ⊢
        rw [((aux_sym_629 g r g r).1 _ _).2.2 a1]
        exact of_complex_lem_539 (Real.exp_pos _).le (h_step_54163 false) (h_step_54163 true))
      show aux_sym_5701 _ (aux_sym_822 (sym (auxDef_2809 δ (a.β 0))))
      rw [aux_eq_lem_10794 aux_sym_4350 δ _ (h_step_6258.2.2 (by rw [hc0]; exact mem_ball_self h_step_6258.1)), h_step_16590, aux_eq_lem_6991]
      refine aux_lem_804 a2 ?_
      rw [← Real.exp_nat_mul]
      exact Real.exp_le_exp.2 (by linarith))
  refine ⟨s, y, n, β, aux_sym_5201, T, π, A, α, ⟨P0.ind, P0.pos, P0.ne, P0.card, P0.aux_sym_1028, P0.all, P0.aux_sym_7575, P0.aux_sym_5201,
    fun i j => ⟨(hM i j).1, (hM i j).2.1⟩, fun i j => ⟨fun ⟨B, hB⟩ => ?_, fun h1 => ?_⟩⟩, hF, hgen,
    fun j => ⟨hα j, fun γ hγ => ?_⟩, fun i κ b hκ h1 h2 => h_step_16094 _ _ κ ?_, _, ⟨p, hp, rfl⟩, ?_, ?_, ?_⟩
  · have key := (hM i j).2.2.1 ((hM i j).2.2.2.1 ⟨max B (Real.exp V₀) ^ c₂,
      (hB.and_eventually (eventually_gt_atTop 0)).mono fun t ⟨⟨γ, hγ, a1⟩, ht⟩ => ⟨γ, ?_⟩⟩)
    · obtain ⟨b, aux_sym_8407, aux_sym_5404⟩ := key
      refine ⟨aux_decl_967 (lam + 1) b, aux_mem_lem_1515 (aux_mem_lem_1075 aux_sym_8407) (of_complex_lem_378 _), ?_⟩
      refine (((continuous_lem_28.add continuous_const).tendsto b).comp aux_sym_5404).congr fun t => ?_
      show sym (F j _) + _ = _
      rw [sF, aux_eq_lem_180]
    · have hu : (t : ℂ) * I ∈ AuxNs14 := by simpa [AuxNs14] using ht
      show aux_sym_5701 _ (aux_sym_822 (sym (auxDef_2809 γ (F j (β i (t * I)).1))))
      rw [aux_eq_lem_10794 aux_sym_4350 γ _ (show sym _ ∈  aux_sym_5808 _ by rw [sF]; exact mF _ (h_step_13205 i _ hu) (h_step_45986 _ hu) j), sF]
      exact g2 _ (aux_sym_9624 aux_sym_3836 aux_sym_629 (h_step_13205 i _ hu) j) lam _ γ hγ (le_max_of_le_right aux_sym_6691) (le_max_of_le_right aux_sym_3452)
        ((aux_sym_10764 _ (h_step_13205 i _ hu) (h_step_45986 _ hu)).2 j) (aux_lem_804 a1 (le_max_left _ _))
  · have aux_sym_8803 : ∀ v : complexDef_360 (aux_sym_4202 g r), sym (aux_decl_508 (aux_sym_9982 j ∘ Fin.castAdd r) v) = aux_sym_358 (aux_sym_2646 j v) := fun v => aux_eq_lem_1417 _ v
    obtain ⟨b, aux_sym_8407, aux_sym_5404⟩ := (aux_sym_10044 g (aux_sym_5201 i) (fun u => aux_decl_508 (aux_sym_9982 j ∘ Fin.castAdd r) (β i u).1) 1
      (fun u hu => (complex_analytic_lem_134 _ _).comp (complex_lem_293 (P0.aux_sym_1028 i).1 u hu))
      (fun u hu => show sym _ ∈ aux_sym_5808 _ by rw [aux_sym_8803]; exact (aux_sym_9624 aux_sym_3836 aux_sym_629 (h_step_13205 i u hu) j).2) (P0.aux_sym_5201 i).1
      (fun _ _ => by simp) fun u hu => by
        have a1 := congrArg aux_sym_358 (aux_eq_lem_6409 aux_sym_3836 h_step_14905 aux_sym_629 (T i) (h_step_13205 i u hu) j)
        rw [(aux_eq_lem_2325 aux_sym_1247 aux_sym_1112 aux_sym_9946 ((aux_sym_3836.grp _).2.2 j) (aux_sym_9624 aux_sym_3836 aux_sym_629 (h_step_13205 i u hu) j)).2.1, h1] at a1
        rw [(P0.aux_sym_5201 i).2.2 u hu, auxDef_2809, aux_sym_8803]
        exact congrArg aux_sym_1184 a1).2.2.1 rfl
    exact ⟨sym b, aux_sym_8407, ((continuous_lem_28.tendsto b).comp aux_sym_5404).congr fun t => aux_sym_8803 _⟩
  · have a1 : Eqv (K * K * (K * K)) (up (lam + 1) (aux_sym_2646 j (σ 0).1)) (aux_sym_47 (ρ j γ).1 (up (lam + 1) (aux_sym_2646 j (σ 0).1))) := by
      rcases hγ with hγ | ⟨i, rfl⟩
      · obtain ⟨aux_sym_9003, aux_sym_6212⟩ := ((ch _ k a h_step_6258).1 _ (hch γ hγ)).2.2 _ (aux_decl_508 (aux_sym_9982 j)) (fun v _ => complex_analytic_lem_134 _ v)
          (aux_lem_1065 (aux_injective_lem_331 j))
        have a2 : Eqv (2 ^ k) (sym (aux_decl_508 (aux_sym_9982 j) (a.β a.c))) (sym (aux_decl_508 (aux_sym_9982 j) (auxDef_2809 γ.1 (a.β a.c)))) :=
          ((ch _ k _ aux_sym_9003).1 _ aux_sym_6212).2.1
        rw [aux_eq_lem_1417, aux_eq_lem_1417, aux_eq_lem_10794 aux_sym_4350 _ _ (h_step_6258.2.2 (mem_ball_self h_step_6258.1)), hc0, h_step_16590, aux_eq_lem_6991, aux_eq_lem_9682] at a2
        have a3 : aux_sym_47 γ.1.1 (up (g := g + g) (r := r + r) (lam + 1) (sym (σ 0).1)) =
            up (g := g + g) (r := r + r) (lam + 1) (sym (auxDef_2809 γ.1 (σ 0).1)) := by
          rw [aux_sym_7254 aux_sym_3836 h_step_14905 γ h₀]
          exact (aux_eq_lem_2325 aux_sym_1247 aux_sym_1112 aux_sym_9946 (aux_lem_23150 aux_sym_3836 aux_sym_629 γ) (aux_sym_3836.aux_sym_7739 _ h₀).1).2.2 _ (of_complex_lem_378 _)
        rw [a3, aux_eq_lem_9682] at a2
        have aux_sym_6438 := (exp_le_lem_339 k 0 (W + 2 * X + 2) (by linarith) (by push_cast; linarith)).1
        have aux_sym_6135 : (0 : ℝ) ≤ 2 ^ k := by positivity
        refine aux_lem_18997 (κ := 2 ^ k) ?_ (s₀ j) (aux_eq_lem_14648 aux_sym_1247 _ (s₀ j)).1 (by nlinarith)
        rw [← aux_sym_8653 _ h₀ γ j]; exact a2
      · have a2 := (hM i j).2.2.2.2.1
        rw [sF] at a2
        exact aux_lem_4045 (aux_lem_4045 (e1 i j) (aux_lem_18997 a2 (h_step_13270 i j) (aux_eq_lem_14648 aux_sym_1247 _ (h_step_13270 i j)).1 (aux_sym_4428 i)) aux_sym_5270 aux_sym_5270)
          (aux_lem_6981 aux_sym_2347 (aux_lem_18997 (aux_lem_5075 (e1 i j)) (h_step_13270 i j) (s₀ j) (by nlinarith)) (h_step_13270 i j) (s₀ j) aux_sym_5555 _)
          (by linarith) (by linarith)
    refine ⟨h_step_16094 j j _ a1, h_step_16094 j j _ (aux_lem_5075 ?_)⟩
    have a2 := aux_lem_6981 aux_sym_2347 a1 (s₀ j) (aux_eq_lem_14648 aux_sym_1247 _ (s₀ j)).1 h_step_17002 (ρ j γ)⁻¹
    rwa [(aux_eq_lem_14648 aux_sym_1247 _ (s₀ j)).2] at a2
  · obtain ⟨a1, a2⟩ := e2 i false b h1
    obtain ⟨-, a3⟩ := e2 i true _ h2
    rw [show up (lam + 1) (aux_sym_47 κ.1 b) = aux_sym_47 κ.1 (up (lam + 1) b) from
      ((aux_eq_lem_2325 aux_sym_1247 aux_sym_1112 aux_sym_9946 hκ h1.1).2.2 _ (of_complex_lem_378 _)).symm] at a3
    exact aux_lem_4045 a3 (aux_lem_6981 aux_sym_2347 (aux_lem_5075 a2) a1 (s₀ false) aux_sym_5555 κ) (by linarith) (by linarith)
  · have : N ≤ X ^ c := by exact_mod_cast (show (N : ℝ) ≤ X ^ c by linarith)
    obtain ⟨γ, a1, a2⟩ := aux_sym_1186
    simp only [← (aux_sym_3836.aux_sym_7739 p hp).2]
    exact ⟨γ, a1, a2.trans (Submodule.span_mono fun _ ⟨a3, B, aux_sym_6438, aux_sym_6135⟩ =>
      ⟨a3, B, fun i j => (aux_sym_6438 i j).trans (Nat.cast_le.2 this), aux_sym_6135⟩)⟩
  · have : N' ≤ 2 ^ X ^ c := by exact_mod_cast aux_sym_6544.trans (aux_lem_14521 (n := X ^ c) (by push_cast; linarith))
    simp only [← aux_sym_8429 p hp]
    exact le_trans aux_sym_9071 (Submodule.span_mono fun _ ⟨a3, B, aux_sym_6438, aux_sym_6135⟩ =>
      ⟨a3, B, fun i j => (aux_sym_6438 i j).trans (Nat.cast_le.2 this), aux_sym_6135⟩)
  · rintro _ ⟨q, hq, rfl⟩
    simp only [← (aux_sym_3836.aux_sym_7739 p hp).2, ← (aux_sym_3836.aux_sym_7739 q hq).2]
    exact aux_sym_9878 _ ⟨q, hq, rfl⟩

end aux_sym_2832.aux_sym_7288
