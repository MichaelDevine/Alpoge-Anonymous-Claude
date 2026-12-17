import Proofs.IntermediateField.IntermediateFieldValuationMvpolyEqZero5
import Proofs.Scheme.SchemeMvpolyMatrixMem
set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_7288.aux_sym_2249
open Matrix Complex aux_sym_9078 Filter Topology Metric
open aux_sym_9078.aux_sym_5475 (complexDef_360 sym aux_sym_953 AuxNs473 MvpolySubgroupComplexStruct6 AuxNs14 aux_sym_5466 auxDef_2809)
open aux_sym_9078.aux_sym_3096 (aux_decl_700 aux_sym_4464 AuxNs187 val aux_sym_1037 AuxNs400 AuxNs163 aux_sym_305 aux_sym_4240 aux_sym_4958)
open aux_sym_9078.aux_sym_6091 (AuxStruct24 aux_sym_251 aux_sym_10798 finsetCardDef_52 aux_sym_4569 aux_sym_5701 AuxNs32 mvpolyComplexDef_27 mvpolyOptionDef aux_sym_4323 subgroupFinsetCardDef AuxNs364 aux_sym_7026 aux_sym_907 aux_sym_81 aux_sym_9484 complexTendstoNhdsDef_5 aux_sym_83 eq_of_complex_lem_1012 aux_mem_lem_694)
variable {g r M m n : ℕ}
open aux_sym_9078.aux_sym_6091.R (aux_iff_lem_1464 tendsto_nhds_exists_lem_4 tendsto_nhds_lem_211 aux_decl_1015 eventually_filter_mem_lem_5)

theorem mem_of_compact_lem (l : aux_sym_3875) {K : Set (aux_sym_3628 (g + r))} (h : K ⊆ aux_sym_10858 g r) (hK : IsCompact K) : ∃ B, ∀ T ∈ K, aux_sym_5701 B (aux_sym_8744 T) := by
  have c1 : ∀ a j, Continuous fun T : aux_sym_3628 (g + r) => aux_sym_1179 T a j := by
    rintro (a | a) j
    exacts [continuous_apply_apply a j, continuous_const]
  have c2 : Continuous (aux_sym_7649 (g := g) (r := r)) := continuous_matrix (by
    rintro a (j | j)
    · exact c1 a j
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) j
      · simp only [aux_sym_7649, fromCols_apply_inr, of_apply, Fin.addCases_left]; exact (c1 _ _).star
      · simp only [aux_sym_7649, fromCols_apply_inr, of_apply, Fin.addCases_right]; exact continuous_const)
  have aux_sym_10146 : ContinuousOn (aux_sym_8744 (g := g) (r := r)) K := fun T hT => ((c2.continuousAt.mul continuousAt_const).mul
    (ContinuousAt.comp (f := aux_sym_7649) (continuousAt_matrix_inv _ (by
      rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ (l.aux_sym_8447 g r T (h hT)).1)) c2.continuousAt)).continuousWithinAt
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (E := aux_sym_6975 (g + r) → aux_sym_6975 (g + r) → ℂ) (f := fun T => aux_sym_8744 T) aux_sym_10146
  exact ⟨B, fun T hT i j => ((norm_le_pi_norm (aux_sym_8744 T i) j).trans
    (norm_le_pi_norm (G := fun _ => aux_sym_6975 (g + r) → ℂ) (aux_sym_8744 T) i)).trans (hB T hT)⟩
theorem of_complex_eventually_lem_11 (aux_sym_1699 : AuxStruct184) (l : aux_sym_3875) {𝒯 : Finset (Finset (aux_sym_6119 g M))} (aux_sym_9404 : DetComplexDerivStruct g r M 𝒯) (hq : ∀ U, U ∈ 𝒯 ↔ finsetCardDef_52 U)
    {U : Finset (aux_sym_3063 g r M)} (hU : finsetDef_90 U) {c₀ : aux_sym_6119 g M} {β : ℂ → aux_sym_3628 (g + r)} {B : ℝ}
    (h : ∀ᶠ t : ℝ in atTop, β (t * I) ∈ aux_sym_10858 g r ∧ (∀ c, ‖F.aux_sym_138 (aux_sym_2832.co M) (none, c₀) (β (t * I)) c‖ ≤ B) ∧
      ∃ x : ℂ, ‖x‖ ≤ B ∧ x * ∏ c ∈ U, F.aux_sym_138 (aux_sym_2832.co M) (none, c₀) (β (t * I)) c = 1) : complexFrequentlyFilterDef β := by
  obtain ⟨K, aux_sym_5336, aux_sym_5555, aux_sym_3657⟩ := aux_sym_9404.proper (closedBall 0 B ∩ {x | 1 ≤ B * ‖∏ c ∈ U, x c‖})
    ((isCompact_closedBall _ _).inter_right (isClosed_le continuous_const (by fun_prop))) fun x hx => by
      have : ∀ c ∈ U, x c ≠ 0 := Finset.prod_ne_zero_iff.1 fun e => by
        have := hx.2
        rw [Set.mem_setOf_eq, e, norm_zero, mul_zero] at this
        linarith
      obtain ⟨⟨U₀, u1, aux_sym_8753⟩, aux_sym_10939⟩ := hU
      exact ⟨⟨U₀, (hq _).2 u1, Finset.prod_ne_zero_iff.2 fun c hc => this _ (aux_sym_8753 c hc)⟩,
        fun o => (aux_sym_10939 o).imp fun c hc => this _ hc⟩
  obtain ⟨B', hB⟩ := mem_of_compact_lem l aux_sym_5336 aux_sym_5555
  refine ⟨B', (h.mono fun t ⟨h1, h2, x, h3, h4⟩ => ?_).frequently⟩
  have e : (aux_sym_2832.co M (β (t * I)) (none, c₀))⁻¹ • aux_sym_2832.co M (β (t * I)) = F.aux_sym_138 (aux_sym_2832.co M) (none, c₀) (β (t * I)) :=
    funext fun c => (div_eq_inv_mul _ _).symm
  obtain ⟨γ, g1, T', g2, aux_sym_8244⟩ := aux_sym_3657 _ h1 (aux_sym_2832.co M (β (t * I)) (none, c₀))⁻¹ (by
    rw [e]
    exact ⟨mem_closedBall_zero_iff.2
      ((pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans h3)).2 h2), by
      rw [Set.mem_setOf_eq, ← norm_one (α := ℂ), ← h4, norm_mul]
      exact mul_le_mul_of_nonneg_right h3 (norm_nonneg _)⟩)
  refine ⟨γ⁻¹, aux_lem_7420 l (aux_sym_9218 l g1), ?_⟩
  rw [aux_sym_8244, aux_sym_3653 aux_sym_1699 l (aux_sym_9218 l g1) (aux_sym_5336 g2)]
  exact hB _ g2
theorem tendsto_nhds_of_complex_lem_20 (aux_sym_8407 : aux_sym_10729) {β : ℂ → aux_sym_3628 (g + r)} {b : aux_sym_3628 (g + r)} (h : complexTendstoNhdsDef β b) (y : aux_sym_6975 (g + r) → ℚ) :
    Tendsto (fun t : ℝ => aux_sym_376 (β (t * I)) y) atTop (𝓝 (aux_sym_376 b y)) :=
  (((aux_sym_8407 g r).1 _ h.1).2.2.1 y).continuousAt.tendsto.comp h.2
theorem ne_zero_of_tendsto_eventually_lem (aux_sym_8407 : aux_sym_10729) {𝒯 : Finset (Finset (aux_sym_6119 g M))} (aux_sym_9404 : DetComplexDerivStruct g r M 𝒯) {c₀ : aux_sym_6119 g M} {β : ℂ → aux_sym_3628 (g + r)}
    {b : aux_sym_3628 (g + r)} (hb : complexTendstoNhdsDef β b) {x : ℝ → aux_sym_3063 g r M → ℂ} {a : aux_sym_3063 g r M → ℂ}
    (hx : ∀ c, Tendsto (fun t => x t c) atTop (𝓝 (a c))) (h : ∀ᶠ t : ℝ in atTop, aux_sym_2832.co M (β (t * I)) (none, c₀) ≠ 0 ∧
      ∀ c, x t c = F.aux_sym_138 (aux_sym_2832.co M) (none, c₀) (β (t * I)) c) :
    aux_sym_2832.co M b (none, c₀) ≠ 0 ∧ ∀ c, aux_sym_2832.co M b c = aux_sym_2832.co M b (none, c₀) * a c := by
  have h1 : ∀ c, aux_sym_2832.co M b c = aux_sym_2832.co M b (none, c₀) * a c := fun c =>
    tendsto_nhds_unique_of_eventuallyEq (tendsto_nhds_of_complex_lem_20 aux_sym_8407 hb _) ((tendsto_nhds_of_complex_lem_20 aux_sym_8407 hb _).mul (hx c)) (h.mono fun t ht => by
      change aux_sym_2832.co M _ c = aux_sym_2832.co M _ (none, c₀) * x t c
      rw [ht.2, F.aux_sym_138, mul_div_cancel₀ _ ht.1])
  refine ⟨fun h0 => ?_, h1⟩
  obtain ⟨c, hc⟩ := (aux_sym_9404.off _ hb.1).2 none
  exact hc (by rw [h1, h0, zero_mul])
theorem eq_of_finset_lem_349 (aux_sym_1699 : AuxStruct184) (l : aux_sym_3875) (h_step_504 : 64 ∣ M) {𝒯 : Finset (Finset (aux_sym_6119 g M))} (aux_sym_9404 : DetComplexDerivStruct g r M 𝒯) {T T' : aux_sym_3628 (g + r)}
    (h : T ∈ aux_sym_10858 g r) (h' : T' ∈ aux_sym_10858 g r) (e : aux_sym_5591 (aux_sym_2832.co M T) (aux_sym_2832.co M T')) : ∃ κ, AuxStruct23 M κ ∧ T' = aux_sym_47 κ.1 T := by
  obtain ⟨γ, hγ, e⟩ := aux_sym_9404.sep _ h _ h' e
  have d : 32 ∣ 2 * M := Dvd.dvd.mul_left (Dvd.dvd.trans (by norm_num) h_step_504) 2
  rcases (aux_sym_9404.aux_sym_6874 γ hγ).1 with c | ⟨rfl, c⟩
  · exact ⟨γ, ⟨hγ, AuxNs6879.aux_sym_2711.aux_sym_339 c d⟩, e⟩
  let ε : aux_sym_5458 (g + 0) := ⟨-1, SymplecticGroup.neg_mem (one_mem _)⟩
  have q : aux_sym_345 ε.1 = -1 := by ext i j; simp [ε, aux_sym_345, one_apply]
  have a : ∀ x, aux_sym_47 ε.1 x = x := fun x => by rw [(aux_sym_1699.f.fld_1768 _).1, q]; exact ((aux_sym_1699.f.fld_1768 _).2.2.1 x).2
  have i : AuxNs3229 ε := fun j => j.elim0
  refine ⟨γ * ε, ⟨mul_mem hγ ((aux_sym_9404.mem ε).2 ⟨i, fun x _ => ⟨1, one_ne_zero, by rw [a, one_smul]⟩⟩), ?_⟩,
    by rw [aux_sym_10662 aux_sym_1699 l i (aux_sym_9218 l hγ) h, a, e]⟩
  have : aux_sym_8626 (γ * ε).1 = -aux_sym_8626 γ.1 := by rw [Submonoid.coe_mul, show ε.1 = -1 from rfl, mul_neg, mul_one]; rfl
  rw [this]
  exact AuxNs6879.aux_iff_lem_1224.2 (by rw [map_neg, AuxNs6879.aux_iff_lem_1224.1 (AuxNs6879.aux_sym_2711.aux_sym_339 c d), map_neg, neg_neg])

section
variable {𝕃 : Type} [Field 𝕃] [CharZero 𝕃] {I : aux_sym_6957 g r M m} {c₀ : aux_sym_6119 g M} {T : Fin (n + 1) → 𝕃} {ξ : Fin m → 𝕃}
  {c Y : ℕ} {aux_sym_3377 : MvPolynomial (Fin (n + 1)) ℤ} {𝒮 : Set (TM g r n m)} {Γ : Subgroup (aux_sym_5458 (aux_sym_4202 g r))}
  {ρ : Bool → Γ →* aux_sym_5458 (g + r)} {C' X Z N : ℕ} {t : aux_sym_7292 g r M} {S : Fin m → ℂ} {ev : aux_sym_4464 T →+* ℂ} {s : ℝ} {y : Fin n → ℂ}
  {β : ℂ → AuxNs473 (aux_sym_4202 g r) (Fin m)}
theorem aux_lem_20542 (D : AuxStruct54 I C' t S X Z T ξ ev N) (C : aux_sym_4159 I c₀ T ξ c Y aux_sym_3377 𝒮 Γ ρ) (B : AuxNs364 𝒮 s y β) (i : Fin m) :
    aux_sym_9484 s y fun u => (β u).2 i :=
  aux_iff_lem_1464.2 ⟨fun u hu => analyticAt_pi_iff.1 (analyticAt_snd.comp (B.1 u hu)) i, fun u hu => (mvpoly_aeval_eq_lem_109 D C (B.2 u hu)).2.1 i⟩
theorem aux_lem_23270 (aux_sym_8407 : aux_sym_10729) (pu : aux_sym_9078.aux_sym_6091.complexDef_549) {𝒯 : Finset (Finset (aux_sym_6119 g M))} (aux_sym_9404 : DetComplexDerivStruct g r M 𝒯) (D : AuxStruct54 I C' t S X Z T ξ ev N)
    (C : aux_sym_4159 I c₀ T ξ c Y aux_sym_3377 𝒮 Γ ρ) (B : AuxNs364 𝒮 s y β) : ∃ a : Fin m → ℂ,
    (∀ i, Tendsto (fun x : ℝ => (β (x * Complex.I)).2 i) atTop (𝓝 (a i))) ∧ ∀ j b, complexTendstoNhdsDef (fun u => aux_sym_2646 j (β u).1) b →
      aux_sym_2832.co M b (none, c₀) ≠ 0 ∧ ∀ k, aux_sym_2832.co M b k = aux_sym_2832.co M b (none, c₀) * a (cond j (I.u' k) (I.u k)) := by
  choose a ha using fun j => tendsto_nhds_exists_lem_4 pu (aux_lem_20542 D C B j)
  exact ⟨a, ha, fun j b hb => ne_zero_of_tendsto_eventually_lem aux_sym_8407 aux_sym_9404 hb (fun k => ha _)
    ((aux_decl_1015.eventually eventually_filter_mem_lem_5).mono fun x hx => (aux_ne_zero_lem_509 C j (B.2 _ hx)).2)⟩
end

theorem aux_sym_7653 (aux_sym_1699 : AuxStruct184) (l : aux_sym_3875) (aux_sym_8407 : aux_sym_10729) (hM : aux_sym_7922) (pu : aux_sym_9078.aux_sym_6091.complexDef_549) : auxDef_8420 := by
  intro g r M m n lw 𝕃 _ _ _ I c₀ C' t S X Z T ξ ev N c Y aux_sym_3377 𝒮 Γ ρ s y k β aux_sym_5201 R D C P i
  refine ⟨aux_lem_20542 D C (P.aux_sym_1028 i), fun ⟨q, hq, hz⟩ => ?_⟩
  obtain ⟨c', 𝒯, aux_sym_1573, hT⟩ := lw.2.1 g (.inl rfl)
  have aux_sym_9404 := hM g r M c' 𝒯 aux_sym_1573
  obtain ⟨a, ha, lc⟩ := aux_lem_23270 aux_sym_8407 pu aux_sym_9404 D C (P.aux_sym_1028 i)
  have z0 : a I.z = 0 := tendsto_nhds_unique (ha _) (tendsto_nhds_lem_211 hz hq)
  have pt : ∀ᶠ x : ℝ in atTop, (aux_sym_7026 s y (x * Complex.I), β i (x * Complex.I)) ∈ 𝒮 :=
    (aux_decl_1015.eventually eventually_filter_mem_lem_5).mono fun x hx => (P.aux_sym_1028 i).2 _ hx
  have ty : ∀ᶠ x : ℝ in atTop, Is I C' X (β i (x * Complex.I)).2 t := pt.mono fun x hx => (mvpoly_aeval_eq_lem_109 D C hx).1
  rcases t with ⟨U, c₁⟩ | ⟨Z₀, o, c₁⟩
  · have aux_sym_2926 : ∀ᶠ x : ℝ in atTop, ∀ j, ‖(β i (x * Complex.I)).2 j‖ ≤ ‖a‖ + 1 :=
      (((tendsto_pi_nhds.2 ha).norm).eventually_le_const (lt_add_one ‖a‖)).mono fun x hx j =>
        (norm_le_pi_norm _ j).trans hx
    have ex : ∀ j, ∃ b, complexTendstoNhdsDef (fun u => aux_sym_2646 j (β i u).1) b := fun j => (P.lim i j).1 (of_complex_eventually_lem_11 aux_sym_1699 l aux_sym_9404 hT D.ty.1 (c₀ := c₀)
      (((pt.and ty).and aux_sym_2926).mono fun x ⟨⟨p, q⟩, w⟩ => by
        obtain ⟨p1, -, aux_sym_838⟩ := aux_ne_zero_lem_509 C j p
        refine ⟨p1, fun c => (congrArg norm (aux_sym_838 c)).symm.trans_le (w _), _, w (cond j I.χ' I.χ),
          (congrArg _ (Finset.prod_congr rfl fun c _ => (aux_sym_838 c).symm)).trans ?_⟩
        cases j
        exacts [q.2.1, q.2.2.1]))
    obtain ⟨b, hb⟩ := ex false
    obtain ⟨b', hb'⟩ := ex true
    obtain ⟨e1, e2⟩ := lc _ b hb
    obtain ⟨f1, f2⟩ := lc _ b' hb'
    have aux_sym_7858 : ∀ c, a (I.u c) = a (I.u' c) := fun c => by
      have := tendsto_nhds_unique_of_eventuallyEq ((ha (I.u c)).sub (ha (I.u' c))) ((ha I.z).mul (ha (I.ρ c)))
        (ty.mono fun x hx => hx.2.2.2.2 c)
      rwa [z0, zero_mul, sub_eq_zero] at this
    obtain ⟨κ, aux_sym_5336, aux_sym_5555⟩ := eq_of_finset_lem_349 aux_sym_1699 l lw.1 aux_sym_9404 hb.1 hb'.1 ⟨_, div_ne_zero f1 e1, funext fun c => by
      rw [Pi.smul_apply, smul_eq_mul, e2 c, f2 c, cond_false, cond_true, aux_sym_7858, ← mul_assoc, div_mul_cancel₀ _ e1]⟩
    exact ⟨κ, aux_sym_5336, b, hb, aux_sym_5555 ▸ hb'⟩
  · refine ⟨1, fun h1 => ?_⟩
    obtain ⟨b, hb, tb⟩ := (P.lim i true).2 h1
    obtain ⟨-, aux_sym_9003, -, -, -, -, -, -, ⟨b₀, hb₀⟩, -⟩ := D.ty
    obtain ⟨U, u1, aux_sym_8753⟩ := aux_sym_1573.base.aux_sym_4076 b hb
    obtain ⟨c, aux_sym_10939, u4⟩ := ((hT U).1 u1).2 b₀
    have e0 : a (I.u (none, c)) = 0 := by
      by_cases aux_sym_5944 : (none, c) ∈ Z₀
      · exact tendsto_nhds_unique_of_eventuallyEq (ha _) tendsto_const_nhds (ty.mono fun x hx => hx.2.2.2.2.2.1 _ aux_sym_5944)
      have := tendsto_nhds_unique_of_eventuallyEq ((ha (I.u (none, c))).pow (o (none, c₁)))
        (((ha I.z).pow (o (none, c))).mul (ha (I.ρ (none, c)))) (ty.mono fun x hx => (hx.2.2.2.2.2.2.1 _ aux_sym_5944).1)
      rwa [z0, zero_pow ((hb₀ c u4).resolve_left aux_sym_5944).ne', zero_mul, pow_eq_zero_iff aux_sym_9003.ne'] at this
    have aux_sym_1545 : ∀ c, Tendsto (fun x : ℝ => aux_sym_9136 M (aux_sym_358 (aux_sym_2646 true (β i (x * Complex.I)).1)) c) atTop (𝓝 (aux_sym_9136 M b c)) := fun c =>
      ((aux_sym_1573.base.aux_sym_5811 c).continuousOn b hb).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨tb, pt.mono fun x hx => (aux_ne_zero_lem_509 C true hx).1.2⟩)
    have := tendsto_nhds_unique_of_eventuallyEq (aux_sym_1545 c) ((aux_sym_1545 c₀).mul (ha (I.u (none, c)))) ((pt.and ty).mono fun x hx => by
      obtain ⟨p1, p2, aux_sym_838⟩ := aux_ne_zero_lem_509 C true hx.1
      have e := fun c => (((aux_sym_8407 g r).1 _ p1).2.2.2 M (none, c)).2
      change aux_sym_9136 M _ c = aux_sym_9136 M _ c₀ * _
      rw [← hx.2.2.2.2.2.1, show (β i (x * Complex.I)).2 (I.u' (none, c)) = _ from aux_sym_838 _, ← e c, ← e c₀, F.aux_sym_138,
        mul_div_cancel₀ _ p2])
    rw [e0, mul_zero] at this
    exact Finset.prod_ne_zero_iff.1 aux_sym_8753 c aux_sym_10939 this
end aux_sym_2832.aux_sym_7288.aux_sym_2249
