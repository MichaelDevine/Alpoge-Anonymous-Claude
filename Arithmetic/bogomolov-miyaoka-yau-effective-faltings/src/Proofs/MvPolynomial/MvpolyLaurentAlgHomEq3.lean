import Proofs.MvPolynomial.MvpolyPolyLaurent5

noncomputable section

open Set Filter Topology Metric
open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.AuxNs3697.AuxNs4165
open AuxNs3968 (AuxStruct209)
open AuxNs5282 (shift)

variable {g k : ℕ}

private theorem aux_eq_lem_5201 {R : Type} [CommRing R] (C : AuxStruct209 R g) (k : ℕ) : shift C k 0 = C.f k := by
  simp [AuxNs5282.shift]

private theorem eq_of_laurent_subalgebra_lem_4 {A : Subalgebra ℂ ℂ⸨X⸩} (c : ℂ) (y : A) : ((c • y : A) : ℂ⸨X⸩) = c • (y : ℂ⸨X⸩) := by
  have hc : algebraMap ℂ ℂ⸨X⸩ c = HahnSeries.C c := by simp [HahnSeries.algebraMap_apply']
  rw [Algebra.smul_def, Subalgebra.coe_mul, Subalgebra.coe_algebraMap, hc, HahnSeries.C_mul_eq_smul]

private theorem sum_eq_lem_552 (pl : aux_decl_999) {C : AuxStruct209 ℂ g} (hC : C.AuxNs91) {p : ℕ → ℂ} (hp : aux_decl_954 C p)
    (a : Fin k → ℂ) : aux_sym_42 p (shift C k a) = p k + ∑ j, a j * p j := by
  obtain ⟨⟨χ, hχ⟩, aux_sym_1515, -⟩ := (pl ℂ g C hC).2 p hp
  have mem : ∀ j, C.f j ∈ C.ring := fun j => Algebra.subset_adjoin ⟨j, rfl⟩
  have h : shift C k a = ((⟨C.f k, mem k⟩ + ∑ j, a j • (⟨C.f j, mem j⟩ : C.ring) : C.ring) : ℂ⸨X⸩) := by
    simp only [AuxNs5282.shift, Subalgebra.coe_add, AddSubmonoidClass.coe_finsetSum, eq_of_laurent_subalgebra_lem_4]
  rw [h, ← hχ, map_add, map_sum]
  simp only [map_smul, smul_eq_mul]
  simp only [hχ, aux_sym_1515]

private theorem ne_of_complex_lem_12 (pl : aux_decl_999) (sp : AuxNs2341) {C : AuxStruct209 ℂ g} (hC : C.AuxNs91)
    (hk : 2 * g + 2 ≤ k) {p q : ℕ → ℂ} (hp : aux_decl_954 C p) (hq : aux_decl_954 C q) (hpq : p ≠ q) :
    ∃ j : Fin k, p j ≠ q j := by
  by_contra! h
  obtain ⟨⟨χ, hχ⟩, hvp, -⟩ := (pl ℂ g C hC).2 p hp
  obtain ⟨⟨χ', hχ'⟩, h_step_508, -⟩ := (pl ℂ g C hC).2 q hq
  have h_step_39052 : χ = χ' := (sp g k C hC hk).1 χ χ' fun j y hy => by rw [hχ, hχ', hy, hvp, h_step_508, h j]
  refine hpq (funext fun j => ?_)
  have mem : C.f j ∈ C.ring := Algebra.subset_adjoin ⟨j, rfl⟩
  rw [← hvp, ← h_step_508, ← hχ ⟨_, mem⟩, ← hχ' ⟨_, mem⟩, h_step_39052]

private theorem complex_dist_exists_lem {ι : Type} [Fintype ι] {f : ι → ℂ → ℂ}
    (hf : ∀ i, MeromorphicAt (f i) 0) :
    ∃ N : ℕ, ∃ ρ > (0 : ℝ), ∀ i, AnalyticOnNhd ℂ (fun s => s ^ N * f i s) (ball 0 ρ) := by
  choose m hm using hf
  have h : ∀ i, AnalyticAt ℂ (fun s => s ^ (∑ i, m i) * f i s) 0 := fun i => by
    have hle : m i ≤ ∑ i, m i := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have := (analyticAt_id.pow (∑ i, m i - m i)).mul (hm i)
    convert this using 1
    funext s
    simp only [Pi.mul_apply, Pi.pow_apply, id, sub_zero, smul_eq_mul]
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
  obtain ⟨ρ, hρ, hball⟩ :=
    Metric.eventually_nhds_iff_ball.1 (Filter.eventually_all.2 fun i => (h i).eventually_analyticAt)
  exact ⟨_, ρ, hρ, fun i s hs => hball s hs i⟩

private theorem complex_eventually_ne_zero_of_dist_lem_2 {f : ℂ → ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hf : AnalyticOnNhd ℂ f (ball 0 ρ))
    {s₀ : ℂ} (hs₀ : s₀ ∈ ball (0 : ℂ) ρ) (h : f s₀ ≠ 0) : ∀ᶠ s in 𝓝[≠] (0 : ℂ), f s ≠ 0 := by
  by_contra hno
  exact h (hf.eqOn_zero_of_preconnected_of_frequently_eq_zero (convex_ball 0 ρ).isPreconnected (mem_ball_self hρ)
    ((not_eventually.1 hno).mono fun s hs => not_not.1 hs) hs₀)

private def subalgebraComplexDerivDef (r : ℝ) : Subalgebra ℂ (ℂ → ℂ) where
  carrier := {F | DifferentiableOn ℂ F (ball 0 r)}
  mul_mem' h h' := DifferentiableOn.mul h h'
  add_mem' h h' := DifferentiableOn.add h h'
  algebraMap_mem' c := differentiableOn_const c

theorem aux_lem_26833 : auxDef_9198 := by
  classical
  intro e aux_sym_3724 sp aux_sym_1573 cd g n k d M r z w hg hr hk hd hM hMs hb hzw hap
  have hk₀ : 0 < k := by omega
  have hgk : 2 * g ≤ k := by omega
  have h_step_34258 : 2 * g + 2 ≤ k := by omega
  obtain ⟨N, ρ₀, h_step_8417, hN⟩ := complex_dist_exists_lem (f := Sum.elim z w)
    (Sum.rec (fun i => (hzw i).1) fun i => (hzw i).2)
  have hρ : 0 < min ρ₀ r := lt_min h_step_8417 hr
  have hρr : ball (0 : ℂ) (min ρ₀ r) ⊆ ball 0 r := ball_subset_ball (min_le_right _ _)
  have h_step_28765 : ball (0 : ℂ) (min ρ₀ r) ⊆ ball 0 ρ₀ := ball_subset_ball (min_le_left _ _)
  have h_step_42453 : ∀ {ε : ℝ}, 0 < ε → ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ∈ ball (0 : ℂ) ε ∧ s ≠ 0 := fun hε =>
    (eventually_nhdsWithin_of_eventually_nhds (ball_mem_nhds (0 : ℂ) hε)).and self_mem_nhdsWithin
  obtain ⟨s₀, ⟨hA, hW⟩, hs₀, h_step_1265⟩ := (hap.and (h_step_42453 hρ)).exists
  have h_step_13576 := hρr hs₀
  have h_step_47763 := (hMs 0 (mem_ball_self hr)).2
  have hV := (hMs s₀ h_step_13576).2
  obtain ⟨Q₁, hQ₁, h₁⟩ := aux_sym_1573 g n k d (M 0) 0 h_step_47763 hk hd
  obtain ⟨Q₂, hQ₂, h₂⟩ := cd g n k d M hg h_step_34258 hd h_step_47763
  obtain ⟨Q₃, h_step_43372, h₃⟩ := aux_sym_1573 g n k d (M s₀) 0 hV hk hd
  let L : Fin n → Fin n → MvPolynomial (Fin k) ℂ := fun i j =>
    MvPolynomial.C ((z i s₀ - z j s₀) * (aux_sym_42 ((M s₀).val i) (shift (M s₀).toAuxStruct209 (k + 1) 0) -
        aux_sym_42 ((M s₀).val j) (shift (M s₀).toAuxStruct209 (k + 1) 0)) -
      (w i s₀ - w j s₀) * ((M s₀).val i k - (M s₀).val j k)) -
    MvPolynomial.C (w i s₀ - w j s₀) * ∑ l : Fin k, MvPolynomial.C ((M s₀).val i l - (M s₀).val j l) * MvPolynomial.X l
  have hL : ∀ i j a, MvPolynomial.eval a (L i j) =
      (z i s₀ - z j s₀) * (aux_sym_42 ((M s₀).val i) (shift (M s₀).toAuxStruct209 (k + 1) 0) -
        aux_sym_42 ((M s₀).val j) (shift (M s₀).toAuxStruct209 (k + 1) 0)) -
      (w i s₀ - w j s₀) * ((M s₀).val i k - (M s₀).val j k) -
      (w i s₀ - w j s₀) * ∑ l : Fin k, ((M s₀).val i l - (M s₀).val j l) * a l := by
    intro i j a
    simp [L]
  have h_step_39855 : ∀ i j, i ≠ j → L i j ≠ 0 := by
    intro i j hij h0
    obtain ⟨l, hl⟩ := ne_of_complex_lem_12 e.points sp hV.1 h_step_34258 (hV.2 i) (hV.2 j) fun h => hij (hA.2 h)
    have e0 := hL i j 0
    have e1 := hL i j (Pi.single l 1)
    have aux_sym_8264 : ∑ l' : Fin k, ((M s₀).val i l' - (M s₀).val j l') * (0 : Fin k → ℂ) l' = 0 := by simp
    have aux_sym_5830 : ∑ l' : Fin k, ((M s₀).val i l' - (M s₀).val j l') * (Pi.single l 1 : Fin k → ℂ) l' =
        (M s₀).val i l - (M s₀).val j l := by
      simp [Pi.single_apply]
    rw [h0, map_zero, aux_sym_8264] at e0
    rw [h0, map_zero, aux_sym_5830] at e1
    have h : (w i s₀ - w j s₀) * ((M s₀).val i l - (M s₀).val j l) = 0 := by linear_combination e1 - e0
    rcases mul_eq_zero.1 h with h | h
    · exact hij (hW (sub_eq_zero.1 h))
    · exact hl (sub_eq_zero.1 h)
  have hQ : Q₁ * Q₂ * Q₃ * ∏ i, ∏ j ∈ Finset.univ.erase i, L i j ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hQ₁ hQ₂) h_step_43372) (Finset.prod_ne_zero_iff.2 fun i _ =>
      Finset.prod_ne_zero_iff.2 fun j hj => h_step_39855 i j (Finset.ne_of_mem_erase hj).symm)
  obtain ⟨a, ha⟩ : ∃ a, MvPolynomial.eval a (Q₁ * Q₂ * Q₃ * ∏ i, ∏ j ∈ Finset.univ.erase i, L i j) ≠ 0 := by
    by_contra! h
    exact hQ (MvPolynomial.funext fun a => by rw [h a, map_zero])
  simp only [map_mul, map_prod, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at ha
  obtain ⟨⟨⟨ha₁, ha₂⟩, ha₃⟩, h_step_4123⟩ := ha
  let M' : ℂ → aux_sym_126 ℂ g n := fun s => if s ∈ ball (0 : ℂ) r then M s else M 0
  have hMM' : ∀ s ∈ ball (0 : ℂ) r, M' s = M s := fun s hs => by simp only [M', hs, ↓reduceIte]
  have h_step_48515 : ∀ s, (M' s).AuxNs91 ∧ (M' s).aux_sym_7455 = (M 0).aux_sym_7455 := by
    intro s
    by_cases hs : s ∈ ball (0 : ℂ) r
    · rw [hMM' s hs]
      exact ⟨(hMs s hs).2, (hMs s hs).1⟩
    · have h : M' s = M 0 := by simp only [M', hs, ↓reduceIte]
      rw [h]
      exact ⟨h_step_47763, rfl⟩
  have h_step_35270 : ∀ q, (fun s => (M' s).aux_sym_201 q) ∈ subalgebraComplexDerivDef r := fun q =>
    (hM q).congr fun s hs => by rw [hMM' s hs]
  obtain ⟨u, θ, τ, hu₁, hu₂, aux_sym_2202, hu⟩ := aux_sym_3724 g n k d ℂ (subalgebraComplexDerivDef r) (M 0).aux_sym_7455 M' (fun _ => a) (fun _ => 0) hk₀ hgk hd
    h_step_48515 h_step_35270 (fun j => differentiableOn_const (a j)) fun _ => differentiableOn_const 0
  have han : ∀ F ∈ subalgebraComplexDerivDef r, AnalyticOnNhd ℂ F (ball 0 r) := fun F hF => DifferentiableOn.analyticOnNhd hF isOpen_ball
  have h_step_16954 : ∀ s ∈ ball (0 : ℂ) r, complexDef_658 (M s) a 0 (u s) := fun s hs => by
    have h := ((hu s).1 (u s)).2 rfl
    rwa [hMM' s hs] at h
  have h_step_23048 : (0 : ℂ) ∈ ball (0 : ℂ) r := mem_ball_self hr
  have hu0 : AnalyticAt ℂ u 0 :=
    ((analyticAt_pi_iff.2 fun i => han _ (hu₁ i) 0 h_step_23048).prod (analyticAt_pi_iff.2 fun i => han _ (hu₂ i) 0 h_step_23048)).prod
      (analyticAt_pi_iff.2 fun i => (han _ (aux_sym_2202 i).1 0 h_step_23048).prod (han _ (aux_sym_2202 i).2 0 h_step_23048))
  have aux_sym_9871 : AuxNs5282.aux_decl_738 (fun s => (M s).toAuxStruct209) a (fun s => (u s).1) :=
    ⟨r, hr, fun j t => hM (Sum.inl (j, t)), fun s hs => ⟨(hMs s hs).1, (hMs s hs).2.1, fun φ f hφ hf =>
      (h_step_16954 s hs).1 φ f hφ (hf.trans (aux_eq_lem_5201 _ _).symm)⟩⟩
  obtain ⟨hgen, hnorm, -⟩ := h₁ a (u 0) ha₁ (h_step_16954 0 h_step_23048)
  have hθ : ∀ᶠ s in 𝓝[≠] (0 : ℂ), θ.1 s ≠ 0 :=
    complex_eventually_ne_zero_of_dist_lem_2 hr (han _ θ.2) h_step_13576 ((hu s₀).2.1.2 ((h₃ a (u s₀) ha₃ (h_step_16954 s₀ h_step_13576)).2.2 hA))
  have aux_sym_6395 : ∀ i j, i ≠ j → ∀ᶠ s in 𝓝[≠] (0 : ℂ),
      (z i s - z j s) * (((u s).2 i).2 - ((u s).2 j).2) ≠ (w i s - w j s) * (((u s).2 i).1 - ((u s).2 j).1) := by
    intro i j hij
    have hG : AnalyticOnNhd ℂ (fun s => (s ^ N * z i s - s ^ N * z j s) * (((u s).2 i).2 - ((u s).2 j).2) -
        (s ^ N * w i s - s ^ N * w j s) * (((u s).2 i).1 - ((u s).2 j).1)) (ball 0 (min ρ₀ r)) := by
      intro s hs
      have hz : ∀ i, AnalyticAt ℂ (fun s => s ^ N * z i s) s := fun i => hN (Sum.inl i) s (h_step_28765 hs)
      have hw : ∀ i, AnalyticAt ℂ (fun s => s ^ N * w i s) s := fun i => hN (Sum.inr i) s (h_step_28765 hs)
      have hT := fun i => han _ (aux_sym_2202 i).1 s (hρr hs)
      have hY := fun i => han _ (aux_sym_2202 i).2 s (hρr hs)
      exact (((hz i).sub (hz j)).mul ((hY i).sub (hY j))).sub (((hw i).sub (hw j)).mul ((hT i).sub (hT j)))
    have hD : (z i s₀ - z j s₀) * (((u s₀).2 i).2 - ((u s₀).2 j).2) -
        (w i s₀ - w j s₀) * (((u s₀).2 i).1 - ((u s₀).2 j).1) = MvPolynomial.eval a (L i j) := by
      rw [hL, (h_step_16954 s₀ h_step_13576).2 i, (h_step_16954 s₀ h_step_13576).2 j, sum_eq_lem_552 e.points hV.1 (hV.2 i),
        sum_eq_lem_552 e.points hV.1 (hV.2 j)]
      have hs : ∑ l : Fin k, ((M s₀).val i l - (M s₀).val j l) * a l =
          ∑ l : Fin k, a l * (M s₀).val i l - ∑ l : Fin k, a l * (M s₀).val j l := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun l _ => by ring
      rw [hs]
      ring
    have hG₀ : (s₀ ^ N * z i s₀ - s₀ ^ N * z j s₀) * (((u s₀).2 i).2 - ((u s₀).2 j).2) -
        (s₀ ^ N * w i s₀ - s₀ ^ N * w j s₀) * (((u s₀).2 i).1 - ((u s₀).2 j).1) ≠ 0 := by
      have aux_sym_8036 := mul_ne_zero (pow_ne_zero N h_step_1265) (hD ▸ h_step_4123 i (Finset.mem_univ _) j
        (Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ _⟩))
      convert aux_sym_8036 using 1
      ring
    exact (complex_eventually_ne_zero_of_dist_lem_2 hρ hG hs₀ hG₀).mono fun s hs h => hs (by linear_combination s ^ N * h)
  have hdet' : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∀ i j, i ≠ j →
      (z i s - z j s) * (((u s).2 i).2 - ((u s).2 j).2) ≠ (w i s - w j s) * (((u s).2 i).1 - ((u s).2 j).1) :=
    Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => by
      by_cases hij : i = j
      · exact Filter.Eventually.of_forall fun _ h => absurd hij h
      · exact (aux_sym_6395 i j hij).mono fun _ hs _ => hs
  refine ⟨a, u, hu0, hgen, fun hc => hb (h₂ a u ha₂ aux_sym_9871 (h_step_16954 0 h_step_23048) hc), hnorm, ?_⟩
  filter_upwards [h_step_42453 hr, hθ, hdet'] with s hs hθs hds
  exact ⟨h_step_16954 s hs.1, (hu s).2.1.1 hθs, hds⟩

end aux_sym_5167.aux_sym_7962.AuxNs3697.AuxNs4165
