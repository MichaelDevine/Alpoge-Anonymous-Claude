import Proofs.MvPolynomial.MvpolyMatrixSubmoduleDefs4
import Proofs.Convex.ConvexMvpolyMatrix9
import Proofs.MvPolynomial.MvpolyPolyComplex9
import Proofs.MvPolynomial.MvpolyMatrixComplex7
import Proofs.MvPolynomial.MvpolyMatrixComplex44
import Proofs.MvPolynomial.MvpolyPolyPowerSeries2
import Proofs.MvPolynomial.MvpolyMatrixSubgroupMem
import Proofs.MvPolynomial.MvpolyMatrixComplex54

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4730.aux_sym_5800
open Matrix Complex aux_sym_6671.AuxStruct54 aux_sym_6671.H Filter Topology Metric
open MvPolynomial (eval)
open aux_sym_9078.aux_sym_6091 (aux_sym_5701 AuxNs1675 complexNormDef_29 aux_sym_1389 aux_sym_7136 AuxNs6603 AuxNs32 mvpolyComplexDef_27 aux_sym_7026 AuxNs457 aux_sym_907 auxDef_8998 aux_sym_4569 aux_decl_165 aux_sym_8690 aux_sym_8070 AuxNs1120 aux_sym_6607 aux_iff_lem_1861 lt_of_complex_lem_31 of_complex_norm_lem_30 complex_lem_244 eq_of_complex_lem_21 mem_of_complex_lem_128 aux_mem_lem_199)
open aux_sym_9078.aux_sym_5475 (AuxNs14)
open aux_sym_6671.aux_sym_298 (AuxStruct92 aux_sym_953 AuxNs473 MvpolySubgroupComplexStruct6 aux_sym_5466 auxDef_2809 aux_sym_5458 complexDef_360)

def auxDef_7888 {g : AuxStruct92} {d e : Type} (S : Set (aux_sym_953 g d e)) : Prop := ∀ p ∈ S, p.2.1 ∈ g.X
theorem of_mvpoly_subgroup_lem {g : AuxStruct92} {d e : Type} [Fintype d] [Fintype e] {h : MvPolynomial d ℂ} {S : Set (aux_sym_953 g d e)} {Γ : Subgroup (aux_sym_5458 g)}
    (hc : MvpolySubgroupComplexStruct6 h S Γ) : auxDef_7888 S := fun p hp => (hc.mem p hp).2 1 Γ.one_mem
theorem aux_sym_10084 : aux_sym_298.mvpolySubgroupComplexDef_12 := aux_sym_298.H.aux_lem_19336 aux_sym_298.aux_sym_4079
theorem aux_sym_7749 : aux_sym_298.mvpolySubgroupComplexDef_14 := aux_sym_298.H.aux_lem_27338 aux_sym_298.aux_sym_4079 aux_sym_10084
theorem complex_lem_336 {g : AuxStruct92} (γ : aux_sym_5458 g) : AnalyticOnNhd ℂ (auxDef_2809 γ) g.X := fun v h => ((aux_sym_298.aux_sym_4079 g v).2 γ h).1
theorem aux_mem_lem_260 {g : AuxStruct92} (γ : aux_sym_5458 g) {v : complexDef_360 g} (h : v ∈ g.X) : auxDef_2809 γ v ∈ g.X := (((aux_sym_298.aux_sym_4079 g v).2 γ h).2.2.2 1).1
theorem aux_eq_lem_4135 {g : AuxStruct92} (γ δ : aux_sym_5458 g) {v : complexDef_360 g} (h : v ∈ g.X) : auxDef_2809 (γ * δ) v = auxDef_2809 γ (auxDef_2809 δ v) :=
  (((aux_sym_298.aux_sym_4079 g v).2 δ h).2.2.2 γ).2
theorem aux_eq_lem_7910 {g : AuxStruct92} (v : complexDef_360 g) : auxDef_2809 1 v = v := (aux_sym_298.aux_sym_4079 g v).1
def mvpolySubgroupComplexDef_8 : Prop := ∀ (g : AuxStruct92) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (aux_sym_953 g d e))
  (Γ : Subgroup (aux_sym_5458 g)), MvpolySubgroupComplexStruct6 h S Γ → ∀ (Y : Type) [TopologicalSpace Y] (D : Set Y) (f : Y → d → ℂ)
  (β β' : Y → AuxNs473 g e), IsPreconnected D → ContinuousOn f D → ContinuousOn β D → ContinuousOn β' D →
    (∀ u ∈ D, (f u, β u) ∈ S ∧ (f u, β' u) ∈ S) → ∀ u0 ∈ D, β u0 = β' u0 → Set.EqOn β β' D
def auxDef_13956 : Prop := ∀ (g : AuxStruct92) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (aux_sym_953 g d e))
  (Γ : Subgroup (aux_sym_5458 g)), MvpolySubgroupComplexStruct6 h S Γ → ∀ (c : ℂ) (R : ℝ) (f : ℂ → d → ℂ), 0 < R → AnalyticOnNhd ℂ f (ball c R) →
    (∀ u ∈ ball c R, eval (f u) h ≠ 0) → ∀ q, (f c, q) ∈ S →
      ∃ β : ℂ → AuxNs473 g e, AnalyticOnNhd ℂ β (ball c R) ∧ β c = q ∧ ∀ u ∈ ball c R, (f u, β u) ∈ S
def complexDef_271 : Prop := ∀ (g : AuxStruct92) (d e : Type) [Fintype d] [Fintype e] (h D : MvPolynomial d ℂ) (S : Set (aux_sym_953 g d e))
  (Γ : Subgroup (aux_sym_5458 g)) (b o : d → ℂ), MvpolySubgroupComplexStruct6 h S Γ → auxDef_7888 S → IsPreconnected S → (∀ o, eval o D ≠ 0 → AuxNs6603 h b o) →
  eval o D ≠ 0 → ∀ q q', (b, q) ∈ S → (b, q') ∈ S → JoinedIn (aux_sym_7136 S b o Set.univ) (0, q) (0, q')
def mvpolySubgroupComplexDef : Prop := ∀ (g : AuxStruct92) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (aux_sym_953 g d e))
  (Γ : Subgroup (aux_sym_5458 g)) (b o : d → ℂ), MvpolySubgroupComplexStruct6 h S Γ → auxDef_7888 S → (aux_sym_1389 h b o).Finite → (aux_sym_1389 h b o).Nonempty →
  ∃ σ : ℂ × AuxNs473 g e → ℂ → AuxNs473 g e, let P := aux_sym_1389 h b o
    let el : ℂ × AuxNs473 g e → aux_sym_10005 g := fun p => ⟨p.1, infDist p.1 P, fun t => (σ p t).1⟩
    let r : ℂ × AuxNs473 g e → ℂ × AuxNs473 g e → Prop := fun p q => AuxNs1120 P p.1 q.1 ∧ σ p q.1 = q.2
    (∀ p ∈ aux_sym_7136 S b o Set.univ, r p p ∧ (∀ t ∈ ball p.1 (infDist p.1 P), (b + t • o, σ p t) ∈ S) ∧
      (∀ q, r p q → r q p ∧ AuxStruct17 (el p) (el q) ∧ ∀ γ ∈ Γ, r (p.1, aux_sym_5466 γ p.2) (q.1, aux_sym_5466 γ q.2)) ∧
      ∀ γ ∈ Γ, AuxStruct17 (el (p.1, aux_sym_5466 γ p.2)) ((el p).aux_sym_192 γ)) ∧
    ∀ A p q, JoinedIn (aux_sym_7136 S b o A) p q →
      Relation.ReflTransGen (fun x y => r x y ∧ x ∈ aux_sym_7136 S b o A ∧ y ∈ aux_sym_7136 S b o A) p q
def mvpolySubgroupSubmonoidDef_2 : Prop := ∃ C : ℕ, ∀ (g : AuxStruct92) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (aux_sym_953 g d e)) (Γ : Subgroup (aux_sym_5458 g)) (b o : d → ℂ) (ρ Y : ℝ), MvpolySubgroupComplexStruct6 h S Γ → auxDef_7888 S → (aux_sym_1389 h b o).Finite →
  (aux_sym_1389 h b o).Nonempty → complexNormDef_29 (aux_sym_1389 h b o) ρ → 1 ≤ Y → ((aux_sym_1389 h b o).ncard : ℝ) ≤ Y → Real.exp (-Y) ≤ ρ →
  subgroupFinsetCardDef Y S Γ → (∃ q, (b, q) ∈ S) →
  (∀ q q', (b, q) ∈ S → (b, q') ∈ S → JoinedIn (aux_sym_7136 S b o Set.univ) (0, q) (0, q')) →
  ∃ (a : aux_sym_10005 g) (k : ℕ), a.aux_decl_7 ∧ a.c = 0 ∧ ρ ≤ a.R ∧ (k : ℝ) ≤ C * Y ^ 3 ∧
    (∀ t ∈ ball (0 : ℂ) a.R, ∃ ξ, (b + t • o, (a.β t, ξ)) ∈ S) ∧
    Submonoid.closure {γ : Γ | AuxNs1675 AuxStruct17 k a (a.aux_sym_192 γ.1)} = ⊤ ∧
    ∀ q, (b, q) ∈ S → ∃ γ ∈ Γ, ∃ a', AuxNs1675 AuxStruct17 k a a' ∧ a'.β a'.c = auxDef_2809 γ q.1

theorem aux_lem_361 : mvpolySubgroupComplexDef_8 := by
  intro g d e _ _ h S Γ hc Y _ D f β β' hD hf hβ hβ' hm u0 hu0 h0 u hu
  have key := hD.induction₂ (fun x y => β x = β' x ↔ β y = β' y) (fun x hx => ?_)
    (fun x y z _ _ _ h1 h2 => h1.trans h2) (fun x y _ _ h1 => h1.symm) hu0 hu
  · exact key.1 h0
  by_cases hx0 : β x = β' x
  · obtain ⟨W, hW, hinj⟩ := hc.inj _ (hm x hx).1
    have h1 : ∀ᶠ y in 𝓝[D] x, (f y, β y) ∈ W := ((hf x hx).prodMk (hβ x hx)) hW
    have h2 : ∀ᶠ y in 𝓝[D] x, (f y, β' y) ∈ W := ((hf x hx).prodMk (hβ' x hx)) (by rw [hx0] at hW; exact hW)
    filter_upwards [h1, h2, self_mem_nhdsWithin] with y a1 a2 hy
    have := hinj ⟨(hm y hy).1, a1⟩ ⟨(hm y hy).2, a2⟩ rfl
    exact ⟨fun _ => congrArg Prod.snd this, fun _ => hx0⟩
  · have h1 : ∀ᶠ y in 𝓝[D] x, β y - β' y ≠ 0 :=
      ((hβ x hx).sub (hβ' x hx)).eventually_ne (sub_ne_zero.2 hx0)
    filter_upwards [h1] with y hy
    exact ⟨fun a => absurd a hx0, fun a => absurd a (sub_ne_zero.1 hy)⟩

theorem lift : auxDef_13956 := by
  intro g d e _ _ h S Γ hc c R f hR hf aux_sym_8036 q hq
  have hI : ∀ u ∈ AuxNs14, u + I ≠ 0 := by
    intro u hu h0
    have := congrArg Complex.im h0
    have hu' : 0 < u.im := hu
    simp at this
    linarith
  have hφ : ∀ u ∈ AuxNs14, c + R * ((u - I) / (u + I)) ∈ ball c R := by
    intro u hu
    have hu' : 0 < u.im := hu
    have h1 : ‖u - I‖ < ‖u + I‖ := by
      rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm]
      simp [Complex.normSq_apply]
      nlinarith
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_div, Complex.norm_real,
      Real.norm_of_nonneg hR.le]
    have h2 : ‖u - I‖ / ‖u + I‖ < 1 := (div_lt_one (norm_pos_iff.2 (hI u hu))).2 h1
    nlinarith
  have h_step_12408 : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  have hden : ∀ t ∈ ball c R, (R : ℂ) - (t - c) ≠ 0 := by
    intro t ht h0
    rw [mem_ball, dist_eq_norm, ← sub_eq_zero.1 h0, Complex.norm_real, Real.norm_of_nonneg hR.le] at ht
    exact lt_irrefl _ ht
  have hψ : ∀ t ∈ ball c R, I * ((R + (t - c)) / (R - (t - c))) ∈ AuxNs14 := by
    intro t ht
    have hd := hden t ht
    rw [mem_ball, dist_eq_norm] at ht
    generalize t - c = s at ht hd
    have h1 : s.re * s.re + s.im * s.im < R * R := by
      have := (sq_lt_sq₀ (norm_nonneg _) hR.le).2 ht
      rw [Complex.sq_norm, Complex.normSq_apply] at this
      nlinarith
    show 0 < (I * ((R + s) / (R - s))).im
    have h2 : 0 < normSq (R - s) := normSq_pos.2 hd
    rw [I_mul_im, div_re, ← add_div]
    refine div_pos ?_ h2
    simp
    nlinarith
  have hinv : ∀ t ∈ ball c R, c + R * ((I * ((R + (t - c)) / (R - (t - c))) - I) /
      (I * ((R + (t - c)) / (R - (t - c))) + I)) = t := by
    intro t ht
    have hd := hden t ht
    have h2 := hI _ (hψ t ht)
    rw [← eq_sub_iff_add_eq', ← mul_div_assoc, div_eq_iff h2]
    field_simp
    ring
  have h_step_11902 : I ∈ AuxNs14 := by show 0 < I.im; simp
  obtain ⟨β, hβ, h_step_45916, h_step_13205⟩ := aux_sym_7749 g d e h S Γ hc (fun u => f (c + R * ((u - I) / (u + I))))
    (fun u hu => (hf _ (hφ u hu)).comp_of_eq (f := fun u => c + R * ((u - I) / (u + I)))
      (analyticAt_const.add (analyticAt_const.mul ((analyticAt_id.sub analyticAt_const).div
        (analyticAt_id.add analyticAt_const) (hI u hu)))) rfl)
    (fun u hu => aux_sym_8036 _ (hφ u hu)) I h_step_11902 q (by simpa using hq)
  refine ⟨fun t => β (I * ((R + (t - c)) / (R - (t - c)))), fun t ht => ?_, by simpa [h_step_12408] using h_step_45916,
    fun t ht => ?_⟩
  · exact (hβ _ (hψ t ht)).comp_of_eq (f := fun t => I * ((R + (t - c)) / (R - (t - c))))
      (analyticAt_const.mul ((analyticAt_const.add (analyticAt_id.sub analyticAt_const)).div
        (analyticAt_const.sub (analyticAt_id.sub analyticAt_const)) (hden t ht))) rfl
  · have := h_step_13205 _ (hψ t ht)
    simp only [hinv t ht] at this
    exact this

theorem complex_analytic_lem_118 {g : AuxStruct92} {e E : Type} [Fintype e] [NormedAddCommGroup E] [NormedSpace ℂ E] (γ : aux_sym_5458 g)
    {σ : E → AuxNs473 g e} {x : E} (hσ : AnalyticAt ℂ σ x) (hx : (σ x).1 ∈ g.X) :
    AnalyticAt ℂ (fun y => aux_sym_5466 γ (σ y)) x :=
  ((complex_lem_336 γ _ hx).comp_of_eq (f := fun y => (σ y).1) (analyticAt_fst.comp hσ) rfl).prod
    (analyticAt_snd.comp hσ)

theorem complex_dist_eq_of_mvpoly_lem {g : AuxStruct92} {d e : Type} [Fintype d] [Fintype e] {h : MvPolynomial d ℂ}
    {S : Set (aux_sym_953 g d e)} {Γ : Subgroup (aux_sym_5458 g)} (hc : MvpolySubgroupComplexStruct6 h S Γ) (hH : auxDef_7888 S) {b : d → ℂ} (hb : eval b h ≠ 0) :
    ∃ r > 0, ∀ p ∈ S, p.1 ∈ ball b r → ∃ σ : (d → ℂ) → AuxNs473 g e, AnalyticOnNhd ℂ σ (ball b r) ∧
      (∀ x ∈ ball b r, (x, σ x) ∈ S) ∧ σ p.1 = p.2 := by
  obtain ⟨r, hr, 𝓑, -, h1, h2⟩ := hc.loc b hb
  refine ⟨r, hr, fun p hp hpb => ?_⟩
  obtain ⟨γ, hγ, σ, hσ, e1⟩ := h2 p hp hpb
  exact ⟨fun x => aux_sym_5466 γ (σ x), fun x hx => complex_analytic_lem_118 γ ((h1 σ hσ).1 x hx) (hH _ ((h1 σ hσ).2 x hx)),
    fun x hx => hc.aux_sym_940 γ hγ _ ((h1 σ hσ).2 x hx), e1.symm⟩

theorem move : aux_sym_9078.aux_sym_6091.auxDef_899 := aux_sym_9078.aux_sym_6091.aux_lem_19480 aux_sym_9078.aux_sym_6091.aux_lem_14467 aux_sym_9078.aux_sym_6091.aux_lem_7829

theorem aux_sym_10578 : complexDef_271 := by
  have h_step_25615 := aux_sym_9078.aux_sym_6091.aux_lem_7093 aux_sym_9078.aux_sym_5475.aux_lem_17883 aux_sym_9078.aux_sym_6091.aux_lem_13563 aux_sym_9078.aux_sym_6091.aux_lem_24002 move
  have h_step_23970 := aux_sym_9078.aux_sym_6091.aux_lem_4029
  have h_step_14660 := aux_sym_9078.aux_sym_6091.aux_lem_8184 aux_sym_9078.aux_sym_6091.aux_lem_14467 aux_sym_9078.aux_sym_6091.aux_lem_13563
  intro g d e _ _ h D S Γ b o hc hH hS hD ho q q' hq hq'
  have aux_sym_3836 : aux_sym_8690 h S := ⟨fun p hp => (hc.mem p hp).1, aux_sym_10084 g d e h S Γ hc⟩
  have hb : eval b h ≠ 0 := aux_sym_3836.1 (b, q) hq
  have hD0 : D ≠ 0 := by rintro rfl; simp at ho
  have sec : ∀ p ∈ S, ∃ r > 0, ∃ σ : (d → ℂ) → AuxNs473 g e, ContinuousOn σ (ball p.1 r) ∧
      (∀ x ∈ ball p.1 r, (x, σ x) ∈ S) ∧ σ p.1 = p.2 ∧ Tendsto (fun x => (x, σ x)) (𝓝 p.1) (𝓝[S] p) ∧
      ∀ᶠ p' in 𝓝[S] p, σ p'.1 = p'.2 := by
    intro p hp
    obtain ⟨r, hr, H⟩ := complex_dist_eq_of_mvpoly_lem hc hH (aux_sym_3836.1 p hp)
    obtain ⟨σ, h1, h2, h3⟩ := H p hp (mem_ball_self hr)
    have ht : Tendsto (fun x => (x, σ x)) (𝓝 p.1) (𝓝[S] p) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, by filter_upwards [ball_mem_nhds _ hr] using h2⟩
      have := (continuousAt_id.prodMk (h1 _ (mem_ball_self hr)).continuousAt).tendsto
      simpa [h3] using this
    refine ⟨r, hr, σ, h1.continuousOn, h2, h3, ht, ?_⟩
    obtain ⟨W, hW, hinj⟩ := hc.inj p hp
    have hW' : S ∩ W ∈ 𝓝[S] p := inter_mem_nhdsWithin S hW
    have h5 : Tendsto Prod.fst (𝓝[S] p) (𝓝 p.1) := continuousAt_fst.tendsto.mono_left nhdsWithin_le_nhds
    filter_upwards [hW', (ht.comp h5) hW'] with p' a1 a2
    exact congrArg Prod.snd (hinj a2 a1 rfl)
  let aux_sym_10736 : aux_sym_953 g d e → AuxNs473 g e → Prop := fun p aux_sym_1323 =>
    ∀ᶠ p' in 𝓝[S] p, JoinedIn (aux_sym_7136 S b (p'.1 - b) Set.univ) (1, p'.2) (0, aux_sym_1323)
  have A1 : ∀ p ∈ S, ∃ aux_sym_1323, aux_sym_10736 p aux_sym_1323 := by
    intro p hp
    obtain ⟨r, hr, σ, h1, h2, -, -, h5⟩ := sec p hp
    obtain ⟨aux_sym_1323, aux_sym_10106⟩ := h_step_14660 d _ h S b p.1 r σ aux_sym_3836 hb hr h1 h2
    refine ⟨aux_sym_1323, ?_⟩
    filter_upwards [h5, (continuousAt_fst.tendsto.mono_left nhdsWithin_le_nhds).eventually aux_sym_10106] with p' a1 a2
    rwa [a1] at a2
  have aux_sym_8971 : ∀ p ∈ S, ∀ aux_sym_1323 aux_sym_1492, aux_sym_10736 p aux_sym_1323 → aux_sym_10736 p aux_sym_1492 → JoinedIn (aux_sym_7136 S b o Set.univ) (0, aux_sym_1323) (0, aux_sym_1492) := by
    intro p hp aux_sym_1323 aux_sym_1492 a1 a2
    obtain ⟨r, hr, σ, -, -, -, h4, -⟩ := sec p hp
    obtain ⟨x, hx, hx'⟩ := mem_closure_iff_nhds.1 ((h_step_23970 d D b b 1 hD0).2 p.1) _ (h4.eventually (a1.and a2))
    exact h_step_25615 d _ h D S b aux_sym_1323 aux_sym_1492 aux_sym_3836 hb hD _ _ hx' ho (hx.1.symm.trans hx.2)
  have aux_sym_705 : ∀ q, (b, q) ∈ S → aux_sym_10736 (b, q) q := by
    intro q hq
    obtain ⟨r, hr, σ, h1, h2, h3, -, h5⟩ := sec _ hq
    filter_upwards [h5, (continuousAt_fst.tendsto.mono_left nhdsWithin_le_nhds).eventually (ball_mem_nhds _ hr)]
      with p' a1 a2
    have hs : ∀ t : aux_decl_165, b + ((t : ℝ) : ℂ) • (p'.1 - b) ∈ ball b r := fun t =>
      (convex_ball b r).add_smul_sub_mem (mem_ball_self hr) a2 t.2
    refine JoinedIn.symm ⟨⟨⟨fun t => (((t : ℝ) : ℂ), σ (b + ((t : ℝ) : ℂ) • (p'.1 - b))), ?_⟩, ?_, ?_⟩,
      fun t => ⟨trivial, h2 _ (hs t)⟩⟩
    · exact Continuous.prodMk (by fun_prop) (h1.comp_continuous (by fun_prop) hs)
    · simpa using h3
    · simpa using a1
  refine hS.induction₂ (fun p p' => ∀ aux_sym_1323 aux_sym_1492, aux_sym_10736 p aux_sym_1323 → aux_sym_10736 p' aux_sym_1492 → JoinedIn (aux_sym_7136 S b o Set.univ) (0, aux_sym_1323) (0, aux_sym_1492))
    (fun x hx => ?_) (fun x y z _ hy _ h1 h2 aux_sym_1323 aux_sym_1492 a1 a2 => ?_) (fun x y _ _ h1 aux_sym_1323 aux_sym_1492 a1 a2 => (h1 _ _ a2 a1).symm)
    hq hq' q q' (aux_sym_705 q hq) (aux_sym_705 q' hq')
  · obtain ⟨q0, h0⟩ := A1 x hx
    filter_upwards [eventually_eventually_nhdsWithin.2 h0, self_mem_nhdsWithin] with y a0 hy aux_sym_1323 aux_sym_1492 a1 a2
    exact (aux_sym_8971 x hx _ _ a1 h0).trans (aux_sym_8971 y hy _ _ a0 a2)
  · obtain ⟨q0, h0⟩ := A1 y hy
    exact (h1 _ _ a1 h0).trans (h2 _ _ h0 a2)

theorem aux_sym_6794 : mvpolySubgroupComplexDef := by
  intro g d e _ _ h S Γ b o hc hH hP hn
  have hnot : ∀ p ∈ aux_sym_7136 S b o Set.univ, p.1 ∉ aux_sym_1389 h b o := fun p hp h0 => (hc.mem _ hp.2).1 h0
  have hR : ∀ p ∈ aux_sym_7136 S b o Set.univ, 0 < infDist p.1 (aux_sym_1389 h b o) := fun p hp => lt_of_complex_lem_31 hP hn (hnot p hp)
  have hf : Continuous fun t : ℂ => b + t • o := by fun_prop
  have ex : ∀ p ∈ aux_sym_7136 S b o Set.univ, ∃ β : ℂ → AuxNs473 g e, AnalyticOnNhd ℂ β (ball p.1 (infDist p.1 (aux_sym_1389 h b o))) ∧
      β p.1 = p.2 ∧ ∀ u ∈ ball p.1 (infDist p.1 (aux_sym_1389 h b o)), (b + u • o, β u) ∈ S := fun p hp =>
    lift g d e h S Γ hc p.1 _ (fun t => b + t • o) (hR p hp)
      (fun t _ => analyticAt_const.add (analyticAt_id.smul analyticAt_const))
      (fun u hu h0 => ball_infDist_subset_compl hu h0) p.2 hp.2
  choose! σ h1 h2 h3 using ex
  refine ⟨σ, ?_⟩
  intro P el r
  have aux_sym_816 : ∀ p ∈ aux_sym_7136 S b o Set.univ, ∀ q, r p q → q ∈ aux_sym_7136 S b o Set.univ := fun p hp q hr =>
    ⟨trivial, hr.2 ▸ h3 p hp _ (hr.1.aux_lem_556 hP hn)⟩
  have agree : ∀ p ∈ aux_sym_7136 S b o Set.univ, ∀ q, r p q →
      Set.EqOn (σ p) (σ q) (ball p.1 (infDist p.1 P) ∩ ball q.1 (infDist q.1 P)) := fun p hp q hr =>
    have hq := aux_sym_816 p hp q hr
    aux_lem_361 g d e h S Γ hc ℂ _ (fun t => b + t • o) _ _ ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
      hf.continuousOn ((h1 p hp).continuousOn.mono Set.inter_subset_left)
      ((h1 q hq).continuousOn.mono Set.inter_subset_right) (fun u hu => ⟨h3 p hp u hu.1, h3 q hq u hu.2⟩) q.1
      ⟨hr.1.aux_lem_556 hP hn, mem_ball_self (hR q hq)⟩ (hr.2.trans (h2 q hq).symm)
  have aux_sym_4960 : ∀ p ∈ aux_sym_7136 S b o Set.univ, ∀ q, r p q → r q p := fun p hp q hr =>
    ⟨hr.1.symm _ _, (agree p hp q hr ⟨mem_ball_self (hR p hp), (hr.1.symm _ _).aux_lem_556 hP hn⟩).symm.trans (h2 p hp)⟩
  have st : ∀ p ∈ aux_sym_7136 S b o Set.univ, ∀ γ ∈ Γ, (p.1, aux_sym_5466 γ p.2) ∈ aux_sym_7136 S b o Set.univ := fun p hp γ hγ =>
    ⟨trivial, hc.aux_sym_940 γ hγ _ hp.2⟩
  have aux_sym_5420 : ∀ p ∈ aux_sym_7136 S b o Set.univ, ∀ γ : aux_sym_5458 g,
      AnalyticOnNhd ℂ (fun t => aux_sym_5466 γ (σ p t)) (ball p.1 (infDist p.1 P)) := fun p hp γ t ht =>
    complex_analytic_lem_118 γ (h1 p hp t ht) (hH _ (h3 p hp t ht))
  have inv : ∀ p ∈ aux_sym_7136 S b o Set.univ, ∀ γ ∈ Γ,
      Set.EqOn (σ (p.1, aux_sym_5466 γ p.2)) (fun t => aux_sym_5466 γ (σ p t)) (ball p.1 (infDist p.1 P)) := fun p hp γ hγ =>
    aux_lem_361 g d e h S Γ hc ℂ _ (fun t => b + t • o) _ _ (convex_ball _ _).isPreconnected hf.continuousOn
      (h1 _ (st p hp γ hγ)).continuousOn (aux_sym_5420 p hp γ).continuousOn
      (fun u hu => ⟨h3 _ (st p hp γ hγ) u hu, hc.aux_sym_940 γ hγ _ (h3 p hp u hu)⟩) p.1 (mem_ball_self (hR p hp))
      ((h2 _ (st p hp γ hγ)).trans (congrArg (aux_sym_5466 γ) (h2 p hp).symm))
  have ok : ∀ p ∈ aux_sym_7136 S b o Set.univ, (el p).aux_decl_7 := fun p hp =>
    ⟨hR p hp, fun t ht => analyticAt_fst.comp (h1 p hp t ht), fun t ht => hH _ (h3 p hp t ht)⟩
  refine ⟨fun p hp => ⟨⟨of_complex_norm_lem_30 hP hn (hnot p hp) ?_, h2 p hp⟩, h3 p hp, fun q hr => ⟨aux_sym_4960 p hp q hr,
    ⟨ok p hp, ok q (aux_sym_816 p hp q hr), hr.1.2.2, ?_, fun t ht => congrArg Prod.fst (agree p hp q hr ht)⟩,
    fun γ hγ => ⟨hr.1, (inv p hp γ hγ (hr.1.aux_lem_556 hP hn)).trans (congrArg (aux_sym_5466 γ) hr.2)⟩⟩,
    fun γ hγ => ⟨ok _ (st p hp γ hγ), ⟨hR p hp, fun t ht => analyticAt_fst.comp (aux_sym_5420 p hp γ t ht),
      fun t ht => hH _ (hc.aux_sym_940 γ hγ _ (h3 p hp t ht))⟩, ?_, ?_,
      fun t ht => congrArg Prod.fst (inv p hp γ hγ ht.1)⟩⟩, ?_⟩
  · rw [sub_self, norm_zero]; exact div_nonneg infDist_nonneg (by norm_num)
  · have := (lipschitz_infDist_pt P).dist_le_mul p.1 q.1
    rwa [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul] at this
  · show ‖p.1 - p.1‖ ≤ min (infDist p.1 P) (infDist p.1 P) / 10
    rw [sub_self, norm_zero, min_self]; exact div_nonneg infDist_nonneg (by norm_num)
  · show |infDist p.1 P - infDist p.1 P| ≤ ‖p.1 - p.1‖
    simp
  rintro A p q ⟨c, aux_sym_7610⟩
  have hu : ∀ t, c t ∈ aux_sym_7136 S b o Set.univ := fun t => ⟨trivial, (aux_sym_7610 t).2⟩
  have := PreconnectedSpace.induction₂' (fun s t : aux_decl_165 =>
    Relation.ReflTransGen (fun x y => r x y ∧ x ∈ aux_sym_7136 S b o A ∧ y ∈ aux_sym_7136 S b o A) (c s) (c t)) (fun s => ?_)
    ⟨fun _ _ _ a1 a2 => a1.trans a2⟩ 0 1
  · rwa [c.source, c.target] at this
  have c1 : Continuous fun t => (c t).1 := by fun_prop
  have a1 : ∀ᶠ t in 𝓝 s, ‖(c s).1 - (c t).1‖ < infDist (c s).1 P / 11 :=
    (continuous_const.sub c1).norm.continuousAt.eventually_lt continuousAt_const
      (by rw [Pi.sub_apply, sub_self, norm_zero]; exact div_pos (hR _ (hu s)) (by norm_num))
  obtain ⟨W, hW, hinj⟩ := hc.inj _ (hu s).2
  have c2 : Continuous fun t => (b + (c t).1 • o, (c t).2) := by fun_prop
  have aux_sym_10146 : ContinuousAt (fun t => (b + (c t).1 • o, σ (c s) (c t).1)) s :=
    (hf.comp c1).continuousAt.prodMk
      (ContinuousAt.comp (f := fun t => (c t).1) (h1 _ (hu s) _ (mem_ball_self (hR _ (hu s)))).continuousAt
        c1.continuousAt)
  have a2 : ∀ᶠ t in 𝓝 s, (b + (c t).1 • o, (c t).2) ∈ W := c2.continuousAt.eventually_mem hW
  have a3 : ∀ᶠ t in 𝓝 s, (b + (c t).1 • o, σ (c s) (c t).1) ∈ W :=
    aux_sym_10146.eventually_mem (by rw [h2 _ (hu s)]; exact hW)
  filter_upwards [a1, a2, a3] with t aux_sym_8407 aux_sym_6691 aux_sym_5404
  have aux_sym_9255 := of_complex_norm_lem_30 hP hn (hnot _ (hu s)) aux_sym_8407.le
  have hr : r (c s) (c t) :=
    ⟨aux_sym_9255, congrArg Prod.snd (hinj ⟨h3 _ (hu s) _ (aux_sym_9255.aux_lem_556 hP hn), aux_sym_5404⟩ ⟨(hu t).2, aux_sym_6691⟩ rfl)⟩
  exact ⟨.single ⟨hr, aux_sym_7610 s, aux_sym_7610 t⟩, .single ⟨aux_sym_4960 _ (hu s) _ hr, aux_sym_7610 t, aux_sym_7610 s⟩⟩

theorem aux_eq_lem_15395 {g : AuxStruct92} {e : Type} {q : AuxNs473 g e} : aux_sym_5466 1 q = q := by
  rw [aux_sym_5466, aux_eq_lem_7910]
theorem aux_eq_lem_12607 {g : AuxStruct92} {e : Type} {q : AuxNs473 g e} (hq : q.1 ∈ g.X) (γ δ : aux_sym_5458 g) :
    aux_sym_5466 (γ * δ) q = aux_sym_5466 γ (aux_sym_5466 δ q) := by
  rw [aux_sym_5466, aux_sym_5466, aux_sym_5466, aux_eq_lem_4135 γ δ hq]

@[reducible] def mvpolySubgroupComplexDef_7 {g : AuxStruct92} {d e : Type} [Fintype d] [Fintype e] {h : MvPolynomial d ℂ}
    {S : Set (aux_sym_953 g d e)} {Γ : Subgroup (aux_sym_5458 g)} (hc : MvpolySubgroupComplexStruct6 h S Γ) (hH : auxDef_7888 S) (b o : d → ℂ) :
    MulAction Γ (aux_sym_7136 S b o Set.univ) where
  smul γ x := ⟨(x.1.1, aux_sym_5466 γ.1 x.1.2), trivial, hc.aux_sym_940 γ.1 γ.2 _ x.2.2⟩
  one_smul x := Subtype.ext (show (x.1.1, aux_sym_5466 1 x.1.2) = x.1 by rw [aux_eq_lem_15395])
  mul_smul γ δ x := Subtype.ext (show (x.1.1, aux_sym_5466 (γ.1 * δ.1) x.1.2) = (x.1.1, aux_sym_5466 γ.1 (aux_sym_5466 δ.1 x.1.2)) by
    rw [aux_eq_lem_12607 (q := x.1.2) (hH _ x.2.2)])

theorem aux_lem_356 : mvpolySubgroupSubmonoidDef_2 := by
  classical
  obtain ⟨C, two⟩ := aux_sym_9078.aux_sym_6091.aux_lem_24511 aux_sym_9078.aux_sym_6091.aux_lem_28013 aux_sym_9078.aux_sym_6091.aux_lem_21951
  have aux_sym_10448 := aux_sym_9078.aux_sym_6091.aux_lem_30337 aux_sym_9078.aux_sym_6091.aux_lem_28013
  refine ⟨6 * C + 10, fun g d e _ _ h S Γ b o ρ Y hc hH hP hn hsep hY h_step_55190 hρ h_step_9405 ⟨q₀, hq₀⟩ hj => ?_⟩
  have aux_sym_3836 : aux_sym_8690 h S := ⟨fun p hp => (hc.mem p hp).1, aux_sym_10084 g d e h S Γ hc⟩
  obtain ⟨σ, H1, H2⟩ := aux_sym_6794 g d e h S Γ b o hc hH hP hn
  have fib : ∀ q, ((0 : ℂ), q) ∈ aux_sym_7136 S b o Set.univ ↔ (b, q) ∈ S := fun q => by simp [aux_sym_7136]
  let act := mvpolySubgroupComplexDef_7 hc hH b o
  let el : aux_sym_7136 S b o Set.univ → aux_sym_10005 g := fun p => ⟨p.1.1, infDist p.1.1 (aux_sym_1389 h b o), fun t => (σ p.1 t).1⟩
  let r : aux_sym_7136 S b o Set.univ → aux_sym_7136 S b o Set.univ → Prop := fun p q =>
    AuxNs1120 (aux_sym_1389 h b o) p.1.1 q.1.1 ∧ σ p.1 q.1.1 = q.1.2
  have lift : ∀ (k : ℕ) (x : aux_sym_7136 S b o Set.univ) s, AuxNs1675 (AuxNs1120 (aux_sym_1389 h b o)) k x.1.1 s →
      ∃ y : aux_sym_7136 S b o Set.univ, y.1.1 = s ∧ AuxNs1675 r k x y := by
    intro k x
    induction k with
    | zero => exact fun s hs => ⟨x, aux_sym_6607.1 hs, aux_sym_6607.2 rfl⟩
    | succ k ih =>
      intro s hs
      obtain ⟨s', a1, a2⟩ := aux_iff_lem_1861.1 hs
      obtain ⟨y, rfl, a3⟩ := ih s' a1
      exact ⟨⟨(s, σ y.1 s), trivial, (H1 _ y.2).2.1 s (a2.aux_lem_556 hP hn)⟩, rfl, aux_iff_lem_1861.2 ⟨y, a3, a2, rfl⟩⟩
  obtain ⟨T₀, aux_sym_9572, -, aux_sym_9278⟩ := h_step_9405 b
  obtain ⟨T, hT, hT'⟩ : ∃ T : Finset (aux_sym_7136 S b o Set.univ), (T.card : ℝ) ≤ Y ∧
      ∀ x : aux_sym_7136 S b o Set.univ, x.1.1 = 0 → x.1.2 ∈ T₀ → x ∈ T := by
    refine ⟨(T₀.image fun q => ((0 : ℂ), q)).subtype _, le_trans (Nat.cast_le.2 ?_) aux_sym_9572, fun x a1 a2 =>
      Finset.mem_subtype.2 (Finset.mem_image.2 ⟨_, a2, Prod.ext a1.symm rfl⟩)⟩
    rw [Finset.card_subtype]
    exact (Finset.card_filter_le _ _).trans Finset.card_image_le
  obtain ⟨k₀, hk₀, hk₁⟩ : ∃ k₀ : ℕ, C * Y ^ 2 ≤ k₀ ∧ k₀ ≤ C * Y ^ 2 + 1 :=
    ⟨_, Nat.le_ceil _, (Nat.ceil_lt_add_one (by positivity)).le⟩
  let f₀ : aux_sym_7136 S b o Set.univ := ⟨(0, q₀), (fib _).2 hq₀⟩
  have key := aux_sym_10448 Γ (aux_sym_7136 S b o Set.univ) r {x | x.1.1 = 0} {x | x.1.1 ∈ aux_sym_8070 (aux_sym_1389 h b o) ρ} T k₀ f₀
    (fun x => (H1 _ x.2).1) (fun x y a => ((H1 _ x.2).2.2.1 _ a).1)
    (fun γ x y a => ((H1 _ x.2).2.2.1 _ a).2.2 γ.1 γ.2) (fun γ f hf => hf)
    (fun x hx => lift _ x 0 (two _ ρ Y _ _ hP hn hsep hY h_step_55190 hρ hx hk₀)) ?_ ?_ rfl
  rotate_left
  · rintro ⟨⟨t, q⟩, hq⟩ (rfl : t = 0) ⟨⟨t', q'⟩, hq'⟩ (rfl : t' = 0)
    have a1 := H2 _ _ _ (move d _ h S b o o ρ q q' aux_sym_3836 hP hsep (fun s _ t ht h0 => ?_)
      (hj q q' ((fib _).1 hq) ((fib _).1 hq')))
    · generalize ((0 : ℂ), q') = y at a1 hq'
      induction a1 with
      | refl => exact .refl
      | tail _ a2 ih => exact (ih ⟨trivial, a2.2.1.2⟩).tail ⟨a2.1, a2.2.1.1, a2.2.2.1⟩
    · rw [← add_smul, sub_add_cancel, one_smul] at h0
      have := ht.2 t h0
      rw [sub_self, norm_zero] at this
      linarith [hsep.1]
  · rintro ⟨⟨t, q⟩, hq⟩ (rfl : t = 0)
    obtain ⟨γ, hγ, a⟩ := aux_sym_9278 q ((fib _).1 hq)
    exact ⟨⟨γ, hγ⟩, hT' _ rfl a⟩
  have hK : (((2 * T.card + 1) * (2 * k₀ + 1) : ℕ) : ℝ) + 1 ≤ (6 * C + 10) * Y ^ 3 := by
    have a2 : 1 ≤ Y ^ 2 := one_le_pow₀ hY
    have a3 : 1 ≤ Y ^ 3 := one_le_pow₀ hY
    push_cast
    calc _ ≤ (3 * Y) * ((2 * C + 3) * Y ^ 2) + Y ^ 3 := by gcongr <;> linarith
      _ = _ := by ring
  generalize (2 * T.card + 1) * (2 * k₀ + 1) = K at key hK
  obtain ⟨aux_sym_10825, G2⟩ := key
  have adj : ∀ x y, r x y → AuxStruct17 (el x) (el y) := fun x y a => ((H1 _ x.2).2.2.1 _ a).2.1
  have last : ∀ k (γ : Γ) x, AuxNs1675 r k f₀ (γ • x) → AuxNs1675 AuxStruct17 (k + 1) (el f₀) ((el x).aux_sym_192 γ.1) :=
    fun k γ x a => aux_iff_lem_1861.2 ⟨_, a.map el adj, (H1 _ x.2).2.2.2 γ.1 γ.2⟩
  refine ⟨el f₀, K + 1, (adj _ _ (H1 _ f₀.2).1).1, rfl, ?_, ?_,
    fun t ht => ⟨_, (H1 _ f₀.2).2.1 t ht⟩, ?_, fun q hq => ?_⟩
  · exact (le_infDist hn).2 fun p hp => by rw [dist_comm]; simpa [f₀] using (hsep.2.2.1 p hp).1
  · push_cast; exact hK
  · exact eq_top_iff.2 (aux_sym_10825.symm.le.trans (Submonoid.closure_mono fun γ hγ => last _ γ f₀ hγ))
  · obtain ⟨γ, a⟩ := G2 ⟨(0, q), (fib _).2 hq⟩ rfl
    exact ⟨γ.1, γ.2, _, last _ γ _ a, congrArg (fun x : AuxNs473 g e => auxDef_2809 γ.1 x.1) (H1 _ ((fib _).2 hq)).1.2⟩

theorem aux_sym_6766 : mvpolySubgroupSubmonoidDef_4 := aux_lem_356.imp fun _ H g d e _ _ h Δ S Γ b o ρ Y hc hS h1 h2 a1 a2 a3 aux_sym_6438 aux_sym_6135 aux_sym_1912 a7 aux_sym_10581 =>
  H g d e h S Γ b o ρ Y hc (of_mvpoly_subgroup_lem hc) a1 a2 a3 aux_sym_6438 aux_sym_6135 aux_sym_1912 a7 aux_sym_10581 (aux_sym_10578 g d e h Δ S Γ b o hc (of_mvpoly_subgroup_lem hc) hS h1 h2)

variable {g : AuxStruct92}
theorem aux_eq_lem_9531 {e : Type} (γ δ : aux_sym_5458 g) (q : AuxNs473 g e) (hq : q.1 ∈ g.X) : aux_sym_5466 (γ * δ) q = aux_sym_5466 γ (aux_sym_5466 δ q) := aux_eq_lem_12607 hq γ δ
theorem aux_eq_lem_6990 {e : Type} (γ : aux_sym_5458 g) (q : AuxNs473 g e) (hq : q.1 ∈ g.X) : aux_sym_5466 γ⁻¹ (aux_sym_5466 γ q) = q := by
  rw [← aux_eq_lem_9531 _ _ _ hq, inv_mul_cancel, aux_eq_lem_15395]
theorem complex_lem_293 {e : Type} [Fintype e] {β : ℂ → AuxNs473 g e} {D : Set ℂ} (h : AnalyticOnNhd ℂ β D) :
    AnalyticOnNhd ℂ (fun u => (β u).1) D := fun u hu => analyticAt_fst.comp (h u hu)

theorem aux_sym_1028 : aux_sym_5368 := by
  classical
  intro g d e _ _ h S Γ X r y hS hO aux_sym_8036
  have hH := of_mvpoly_subgroup_lem hS
  have hact : ∀ β, AuxNs364 S r y β → ∀ γ ∈ Γ, AuxNs364 S r y fun u => aux_sym_5466 γ (β u) := fun β hβ γ hγ =>
    ⟨((complex_lem_336 γ).comp (complex_lem_293 hβ.1) fun u hu => hH _ (hβ.2 u hu)).prod
      fun u hu => analyticAt_snd.comp (hβ.1 u hu), fun u hu => hS.aux_sym_940 γ hγ _ (hβ.2 u hu)⟩
  have heq : ∀ β β', AuxNs364 S r y β → AuxNs364 S r y β' → ∀ u ∈ AuxNs14, β u = β' u → Set.EqOn β β' AuxNs14 :=
    fun β β' h1 h2 => aux_lem_361 g _ e h S Γ hS ℂ AuxNs14 (aux_sym_7026 r y) β β' (convex_halfSpace_im_gt 0).isPreconnected
      (complex_lem_244 r y AuxNs14).continuousOn h1.1.continuousOn h2.1.continuousOn fun u hu => ⟨h1.2 u hu, h2.2 u hu⟩
  refine ⟨fun u hu q hq => ?_, fun β hβ => ⟨fun β' hβ' γ hγ e0 => heq _ _ hβ' (hact β hβ γ hγ) I aux_mem_lem_199 e0, ?_⟩⟩
  · obtain ⟨β, h1, h2, h3⟩ := aux_sym_7749 g _ e h S Γ hS _ (complex_lem_244 r y AuxNs14) aux_sym_8036 u hu q hq
    exact ⟨β, ⟨h1, h3⟩, h2⟩
  obtain ⟨T, hT, -, aux_sym_3246⟩ := hO (aux_sym_7026 r y I)
  have h1 : ∀ j : ℕ, ∃ γ ∈ Γ, aux_sym_5466 γ (β (I + j)) ∈ T := fun j =>
    aux_sym_3246 _ (by rw [← eq_of_complex_lem_21 r y I j]; exact hβ.2 _ (mem_of_complex_lem_128 _ aux_mem_lem_199 j))
  choose γ hγ hm using h1
  have key : ∀ j m : ℕ, aux_sym_5466 (γ j) (β (I + j)) = aux_sym_5466 (γ (j + m)) (β (I + (j + m : ℕ))) →
      ∀ u ∈ AuxNs14, β (u + m) = aux_sym_5466 ((γ (j + m))⁻¹ * γ j) (β u) := by
    intro j m e0
    refine heq (fun u => β (u + m)) _ ⟨hβ.1.comp (analyticOnNhd_id.add analyticOnNhd_const) fun u hu => mem_of_complex_lem_128 u hu m,
      fun u hu => by rw [← eq_of_complex_lem_21 r y u m]; exact hβ.2 _ (mem_of_complex_lem_128 u hu m)⟩
      (hact β hβ _ (Γ.mul_mem (Γ.inv_mem (hγ _)) (hγ _))) (I + j) (mem_of_complex_lem_128 _ aux_mem_lem_199 j) ?_
    rw [aux_eq_lem_9531 _ _ _ (hH _ (hβ.2 _ (mem_of_complex_lem_128 _ aux_mem_lem_199 j))), e0, aux_eq_lem_6990 _ _ (hH _ (hβ.2 _ (mem_of_complex_lem_128 _ aux_mem_lem_199 _))),
      Nat.cast_add, add_assoc]
  have fin : ∀ j k : ℕ, j < k → k < T.card + 1 → aux_sym_5466 (γ j) (β (I + j)) = aux_sym_5466 (γ k) (β (I + k)) →
      ∃ m : ℕ, ∃ T ∈ Γ, 0 < m ∧ (m : ℝ) ≤ X ∧ ∀ u ∈ AuxNs14, β (u + m) = aux_sym_5466 T (β u) := by
    intro j k hjk hk e0
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hjk.le
    exact ⟨m, _, Γ.mul_mem (Γ.inv_mem (hγ _)) (hγ _), by omega,
      le_trans (Nat.cast_le.2 (by omega)) hT, key j m e0⟩
  obtain ⟨j, hj, k, hk, hjk, e0⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.range (T.card + 1)) (t := T) (by simp) (f := fun j : ℕ => aux_sym_5466 (γ j) (β (I + j))) fun j _ => hm j
  rcases lt_or_gt_of_ne hjk with h1 | h1
  · exact fin j k h1 (Finset.mem_range.1 hk) e0
  · exact fin k j h1 (Finset.mem_range.1 hj) e0.symm

end aux_sym_6671.aux_sym_4730.aux_sym_5800
