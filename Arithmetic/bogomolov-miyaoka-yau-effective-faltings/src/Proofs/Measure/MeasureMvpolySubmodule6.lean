import Proofs.Measure.MeasureMvpolyLinIndep

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace aux_sym_5167.aux_sym_7962.aux_sym_116
open AuxNs5459 (AuxStruct22 aux_sym_1914)

variable {X : Type} [TopologicalSpace X]

private lemma aux_lem_19057 {m : ℕ} (U : aux_sym_2191 X m) : U.AuxNs151 id 1 := by
  refine ⟨fun x _ => ?_, fun x _ => by simp⟩
  have h : IsEvenlyCovered (id : X → X) x Unit :=
    ⟨inferInstance, univ, mem_univ x, isOpen_univ, isOpen_univ,
      ((Homeomorph.Set.univ X).trans (Homeomorph.prodUnique X Unit).symm).trans
        ((Homeomorph.Set.univ X).symm.prodCongr (Homeomorph.refl Unit)), fun y => rfl⟩
  exact h.to_isEvenlyCovered_preimage

private lemma aux_lem_30244 (hl : AuxNs263) (h_step_36678 : continuousDef_21) {m d : ℕ} {U : aux_sym_2191 X m} {y : X → AuxStruct22 (d + 2)}
    {κ : X → ℝ} (hU : U.mvpolyEvalDef_9) (hy : U.continuousDef_25 y) (hκ : U.AuxNs3658 y κ) (v : ℤ × ℤ × ℤ) :
    U.AuxNs627 (U.aux_sym_113 y κ v) := by
  obtain ⟨-, -, -, -, -, -, hα, -, -⟩ := hl.aux_sym_11016 m X U hU
  have hψ := (h_step_36678 m d X U y hU hy).1
  obtain ⟨c, hc⟩ := hκ.free
  have h_step_31574 : ∀ B, U.AuxNs670 B → U.AuxNs627 B := fun B hB => Submodule.subset_span hB
  have h_step_23183 : U.AuxNs627 κ := by
    have : κ = (κ + (c : ℝ) • U.α) - (c : ℝ) • U.α := by abel
    rw [this]
    exact Submodule.sub_mem _ (h_step_31574 _ hc) (Submodule.smul_mem _ _ (h_step_31574 _ hα))
  exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ (h_step_31574 _ hα))
    (Submodule.smul_mem _ _ (h_step_31574 _ hψ))) (Submodule.smul_mem _ _ h_step_23183)

private lemma complex_norm_eq_of_continuous_lem_2 (hl : AuxNs263) {m : ℕ} {U V : aux_sym_2191 X m} {J : X → ℂ} (hU : U.auxDef_10289)
    (hUV : U.auxDef_8378 V J) {φ : X → ℝ} (hφ : ContinuousOn φ U.Ω) {h : X → ℂ} (hh : h ∈ V.aux_decl_379 (φ - V.α)) :
    ∃ σ : Fin (m + 1) → X → ℂ, (∀ i, σ i ∈ U.aux_decl_379 φ) ∧ ∀ x ∈ V.Ω, aux_sym_273 σ x = ‖h x‖ ^ 2 * (1 + aux_sym_1914 (V.p x)) := by
  obtain ⟨h_step_52819, aux_sym_6647, C, hC⟩ := hh
  have h_step_36865 : ∀ x, 0 ≤ aux_sym_1914 (V.p x) := fun x => Finset.sum_nonneg fun j _ => by positivity
  have aux_sym_4200 : ∀ x, Real.exp (V.α x) = 1 + aux_sym_1914 (V.p x) := fun x => by
    unfold aux_sym_2191.α
    rw [Real.exp_log]
    linarith [h_step_36865 x]
  have h_step_7688 : ∀ x ∈ V.Ω, ‖h x‖ ^ 2 * (1 + aux_sym_1914 (V.p x)) ≤ C * Real.exp (φ x) := by
    intro x hx
    have h1 := hC x hx
    rw [← aux_sym_4200, show φ x = (φ - V.α) x + V.α x by simp, Real.exp_add, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
  have h_step_40667 : ∀ i : Fin m, V.aux_sym_8435 fun x => V.p x i := by
    intro i O σ' hσ'
    refine ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin m => ℂ) i).differentiable.differentiableOn).congr
      fun ξ hξ => ?_
    simp [(hσ'.2.2 ξ hξ).2]
  let f : Fin (m + 1) → X → ℂ := Fin.cons h (fun i x => h x * V.p x i)
  have aux_sym_706 : f 0 = h := rfl
  have aux_sym_6822 : ∀ i : Fin m, f i.succ = fun x => h x * V.p x i := fun i => rfl
  have hfb : ∀ i, ∀ x ∈ V.Ω, ‖f i x‖ ^ 2 ≤ ‖h x‖ ^ 2 * (1 + aux_sym_1914 (V.p x)) := by
    intro i x hx
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [aux_sym_706]
      nlinarith [h_step_36865 x, sq_nonneg ‖h x‖]
    · rw [aux_sym_6822, norm_mul, mul_pow]
      have hj : ‖V.p x j‖ ^ 2 ≤ aux_sym_1914 (V.p x) :=
        Finset.single_le_sum (f := fun j => ‖V.p x j‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ j)
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h_step_47110 : ∀ i, f i ∈ V.aux_decl_379 φ := by
    intro i
    refine ⟨?_, ?_, C, fun x hx => (hfb i x hx).trans (h_step_7688 x hx)⟩
    · refine Fin.cases h_step_52819 (fun j => ?_) i
      rw [aux_sym_6822]
      intro O σ' hσ'
      exact (h_step_52819 O σ' hσ').mul (h_step_40667 j O σ' hσ')
    · intro x hx
      refine Fin.cases (aux_sym_6647 x hx) (fun j => ?_) i
      simp [aux_sym_6822, aux_sym_6647 x hx]
  have aux_sym_9549 := fun i => (((hl.change m X U V J hU hUV).2.2.2 X id 1 (aux_lem_19057 U)).2.2.2.2 φ hφ).2.1 (f i)
    (h_step_47110 i)
  choose σ hσ h_step_32003 using aux_sym_9549
  refine ⟨σ, fun i => hσ i, fun x hx => ?_⟩
  have h_step_28580 : ∀ i, σ i x = f i x := fun i => h_step_32003 i hx
  simp only [aux_sym_273, aux_sym_1914, h_step_28580, Fin.sum_univ_succ, aux_sym_706, aux_sym_6822, norm_mul, mul_pow]
  rw [← Finset.mul_sum]
  ring

private lemma ne_zero_of_complex_lem_67 (hl : AuxNs263) {m : ℕ} {V T : aux_sym_2191 X m} {J : X → ℂ} (hV : V.auxDef_10289)
    (h_step_43910 : V.auxDef_8378 T J) {h : X → ℂ} (hh : V.aux_sym_8435 h) (hx : ∃ x ∈ V.Ω, h x ≠ 0) : ∃ x ∈ T.Ω, h x ≠ 0 := by
  obtain ⟨-, -, -, -, -, hcont, aux_sym_8526, -⟩ := hl.aux_sym_8886 m X V hV.1
  obtain ⟨k, hk, h_step_38237, -⟩ := h_step_43910.2.2.1
  obtain ⟨x₀, hx₀⟩ := h_step_43910.2.1
  rw [h_step_38237] at hx₀ ⊢
  obtain ⟨h_step_19223, h_step_20800⟩ := hx₀
  have h_step_39047 := (aux_sym_8526 hV.2.isPreconnected h hh hx).1 h_step_19223
  have h_step_48542 : ContinuousWithinAt k V.Ω x₀ := hcont k hk.1 x₀ h_step_19223
  have hmem : k ⁻¹' {0}ᶜ ∈ 𝓝[V.Ω] x₀ :=
    h_step_48542.preimage_mem_nhdsWithin (isOpen_compl_singleton.mem_nhds h_step_20800)
  obtain ⟨t, ht, aux_sym_1270⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hmem
  obtain ⟨y, aux_sym_5826, hyV, hy⟩ := mem_closure_iff_nhds.1 h_step_39047 t ht
  exact ⟨y, ⟨hyV, aux_sym_1270 ⟨aux_sym_5826, hyV⟩⟩, hy⟩

private lemma ne_zero_of_complex_norm_lem_5 {m l : ℕ} {T : aux_sym_2191 X m} {h q : X → ℂ} (hh : T.aux_sym_8435 h) (hq : T.aux_sym_8435 q)
    (aux_sym_2439 : ∀ x ∈ T.Ω, q x ≠ 0) {ψ : X → ℝ} {K : ℝ}
    (hb : ∀ x ∈ T.Ω, ‖h x‖ ^ 2 ≤ K * (‖q x‖ ^ 2) ^ l * Real.exp (ψ x)) (hx : ∃ x ∈ T.Ω, h x ≠ 0) :
    ∃ g ∈ T.aux_decl_379 ψ, g ≠ 0 := by
  classical
  obtain ⟨x₀, hx₀, h_step_10425⟩ := hx
  refine ⟨fun x => if x ∈ T.Ω then h x * (q x)⁻¹ ^ l else 0, ⟨?_, ?_, K, ?_⟩, ?_⟩
  · intro O σ hσ
    have hd : DifferentiableOn ℂ (fun ξ => h (σ ξ) * (q (σ ξ))⁻¹ ^ l) O :=
      (hh O σ hσ).mul (((hq O σ hσ).inv fun ξ hξ => aux_sym_2439 _ (hσ.2.2 ξ hξ).1).pow l)
    refine hd.congr fun ξ hξ => ?_
    simp [Function.comp, (hσ.2.2 ξ hξ).1]
  · intro x hx
    simp [hx]
  · intro x h_step_14262
    have hQ : 0 < (‖q x‖ ^ 2) ^ l := pow_pos (pow_pos (norm_pos_iff.2 (aux_sym_2439 x h_step_14262)) 2) l
    have e : ‖h x * (q x)⁻¹ ^ l‖ ^ 2 = ‖h x‖ ^ 2 / (‖q x‖ ^ 2) ^ l := by
      rw [norm_mul, norm_pow, norm_inv, div_eq_mul_inv]
      ring
    simp only [h_step_14262, ite_true]
    rw [e, div_le_iff₀ hQ]
    calc ‖h x‖ ^ 2 ≤ K * (‖q x‖ ^ 2) ^ l * Real.exp (ψ x) := hb x h_step_14262
      _ = K * Real.exp (ψ x) * (‖q x‖ ^ 2) ^ l := by ring
  · intro h0
    have := congrFun h0 x₀
    simp [hx₀, h_step_10425, aux_sym_2439 x₀ hx₀] at this

private lemma exp_log_le_lem_4 {l c : ℕ} (hl : 0 < l) {a s u w q t C C₂ : ℝ} (ha : 0 ≤ a) (hs : 0 ≤ s) (hu : 0 ≤ u)
    (hw : 0 ≤ w) (hq : 0 ≤ q) (ht : 0 ≤ t)
    (h₁ : (a * (1 + s)) ^ (l : ℝ)⁻¹ * Real.exp (c * Real.log (1 + u)) ≤ C * w)
    (h₂ : w * (1 + u) ≤ C₂ * (q * (1 + t))) :
    a ≤ (max C 0 * max C₂ 0) ^ l * q ^ l *
      Real.exp (l * (Real.log (1 + t) - (c + 1 : ℝ) * Real.log (1 + u)) - Real.log (1 + s)) := by
  have hA : 0 ≤ a * (1 + s) := mul_nonneg ha (by linarith)
  have h_step_44778 : Real.exp (Real.log (1 + u)) = 1 + u := Real.exp_log (by linarith)
  have h1s : Real.exp (Real.log (1 + s)) = 1 + s := Real.exp_log (by linarith)
  have h1t : Real.exp (Real.log (1 + t)) = 1 + t := Real.exp_log (by linarith)
  have hC : 0 ≤ max C 0 := le_max_right _ _
  have hC₂ : 0 ≤ max C₂ 0 := le_max_right _ _
  have hR : 0 ≤ (a * (1 + s)) ^ (l : ℝ)⁻¹ := Real.rpow_nonneg hA _
  have h3 : (a * (1 + s)) ^ (l : ℝ)⁻¹ * Real.exp ((c + 1 : ℝ) * Real.log (1 + u)) ≤
      max C 0 * max C₂ 0 * (q * (1 + t)) := by
    have e : Real.exp ((c + 1 : ℝ) * Real.log (1 + u)) = Real.exp (c * Real.log (1 + u)) * (1 + u) := by
      rw [add_mul, one_mul, Real.exp_add, h_step_44778]
    rw [e, ← mul_assoc]
    calc (a * (1 + s)) ^ (l : ℝ)⁻¹ * Real.exp (c * Real.log (1 + u)) * (1 + u)
        ≤ (max C 0 * w) * (1 + u) :=
          mul_le_mul_of_nonneg_right (h₁.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hw))
            (by linarith)
      _ = max C 0 * (w * (1 + u)) := by ring
      _ ≤ max C 0 * (max C₂ 0 * (q * (1 + t))) :=
          mul_le_mul_of_nonneg_left
            (h₂.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg hq (by linarith)))) hC
      _ = max C 0 * max C₂ 0 * (q * (1 + t)) := by ring
  have h4 := pow_le_pow_left₀ (mul_nonneg hR (Real.exp_pos _).le) h3 l
  rw [mul_pow, Real.rpow_inv_natCast_pow hA (by omega), ← Real.exp_nat_mul] at h4
  have hE : 0 < Real.exp (l * ((c + 1 : ℝ) * Real.log (1 + u))) * (1 + s) :=
    mul_pos (Real.exp_pos _) (by linarith)
  have aux_sym_3783 : Real.exp (l * (Real.log (1 + t) - (c + 1 : ℝ) * Real.log (1 + u)) - Real.log (1 + s)) =
      (1 + t) ^ l / (Real.exp (l * ((c + 1 : ℝ) * Real.log (1 + u))) * (1 + s)) := by
    rw [show (l : ℝ) * (Real.log (1 + t) - (c + 1 : ℝ) * Real.log (1 + u)) - Real.log (1 + s) =
        l * Real.log (1 + t) - (l * ((c + 1 : ℝ) * Real.log (1 + u)) + Real.log (1 + s)) by ring,
      Real.exp_sub, Real.exp_add, h1s, Real.exp_nat_mul, h1t]
  rw [aux_sym_3783, ← mul_div_assoc, le_div_iff₀ hE]
  calc a * (Real.exp (l * ((c + 1 : ℝ) * Real.log (1 + u))) * (1 + s))
      = a * (1 + s) * Real.exp (l * ((c + 1 : ℝ) * Real.log (1 + u))) := by ring
    _ ≤ (max C 0 * max C₂ 0 * (q * (1 + t))) ^ l := h4
    _ = (max C 0 * max C₂ 0) ^ l * q ^ l * (1 + t) ^ l := by
      rw [mul_pow (max C 0 * max C₂ 0), mul_pow q, ← mul_assoc]

private lemma aux_eq_lem_8722 (hl : AuxNs263) {n : ℕ} {V W : aux_sym_2191 X (n + 1)} (hV : V.mvpolyEvalDef_9) (hW : W.mvpolyEvalDef_9)
    (hp : W.p = V.p) (h_step_54887 : W.Ω ⊆ V.Ω) (aux_sym_8036 : V.Ω.Nonempty) (aux_sym_8921 : W.aux_sym_377 = V.aux_sym_377) {φ : X → ℝ}
    (hφ : V.AuxNs627 φ) : W.aux_sym_8850 φ = V.aux_sym_8850 φ := by
  have hpos : 1 ≤ V.aux_sym_377 := by
    obtain ⟨x, hx⟩ := aux_sym_8036
    have hcard := (hl.aux_sym_8886 (n + 1) X V hV).2.1 (V.p x) (hV.2.1 x hx)
    have hfin : (V.aux_sym_124 (V.p x)).Finite := hV.2.2.2 _
    have hmem : x ∈ V.aux_sym_124 (V.p x) := ⟨hx, rfl⟩
    rw [← hcard]
    exact Nat.one_le_iff_ne_zero.mpr ((Set.ncard_pos hfin).mpr ⟨x, hmem⟩).ne'
  have aux_sym_398 : ∀ᶠ L in aux_sym_51 n, (W.aux_sym_215 L).aux_sym_327 φ = (V.aux_sym_215 L).aux_sym_327 φ := by
    filter_upwards [(hl.line n).2.2.2.2.2 X V hV, (hl.line n).2.2.2.2.2 X W hW] with L h_step_47016 aux_sym_7648
    obtain ⟨h_step_35719, h_step_42747, -, -, -, h_step_10771, -, -⟩ := h_step_47016
    obtain ⟨h_step_41414, h_step_42267, -⟩ := aux_sym_7648
    obtain ⟨a, c, hac⟩ := ((hl.degree X (V.aux_sym_215 L) h_step_35719).2.2.2.2 φ (h_step_10771 φ hφ)).1
    refine (hl.degree X (W.aux_sym_215 L) h_step_41414).1 φ _ ⟨a, c, fun s hs hsa => ?_⟩
    have hsub : (W.aux_sym_215 L).aux_sym_124 s ⊆ (V.aux_sym_215 L).aux_sym_124 s := by
      rintro x ⟨⟨hxW, hxL⟩, hxs⟩
      refine ⟨⟨h_step_54887 hxW, ?_⟩, ?_⟩
      · rw [hp] at hxL; exact hxL
      · simp only [aux_sym_2191.aux_sym_215, Set.mem_preimage, Set.mem_singleton_iff] at hxs ⊢
        rw [← hp]; exact hxs
    have h_step_34603 := (hl.aux_sym_8886 1 X (W.aux_sym_215 L) h_step_41414).2.1 s hs
    have hne' : ((W.aux_sym_215 L).aux_sym_124 s).Nonempty := by
      apply Set.nonempty_of_ncard_ne_zero
      rw [h_step_34603, h_step_42267, aux_sym_8921]; omega
    obtain ⟨z, hz⟩ := hne'
    have hzV := hsub hz
    have h_step_7101 : MvPolynomial.eval s (V.aux_sym_215 L).Δ ≠ 0 := by
      have h1 := h_step_35719.2.1 z hzV.1
      have h2 : (V.aux_sym_215 L).p z = s := hzV.2
      rwa [h2] at h1
    have h_step_33802 := (hl.aux_sym_8886 1 X (V.aux_sym_215 L) h_step_35719).2.1 s h_step_7101
    have heq : (W.aux_sym_215 L).aux_sym_124 s = (V.aux_sym_215 L).aux_sym_124 s :=
      Set.eq_of_subset_of_ncard_le hsub (by rw [h_step_34603, h_step_33802, h_step_42267, h_step_42747, aux_sym_8921]) (h_step_35719.2.2.2 s)
    rw [heq]
    exact hac s h_step_7101 hsa
  unfold aux_sym_2191.aux_sym_8850
  congr 1
  ext b
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hb
    filter_upwards [hb, aux_sym_398] with L h1 h2
    rw [← h2]; exact h1
  · intro hb
    filter_upwards [hb, aux_sym_398] with L h1 h2
    rw [h2]; exact h1

theorem aux_lem_19552 : auxDef_11977 := by
  intro hl h_step_1821 _ hvc h_step_6366 aux_sym_8090 aux_sym_398 h_step_13865 h_step_36678 n d X _ U y κ hD
  obtain ⟨h_step_14318, -, hy, -, hcan⟩ := hD
  have hUs := h_step_14318.1
  obtain ⟨c₀, hex⟩ := hcan.exact
  refine ⟨c₀ + 1, fun v V' l h_step_17229 hbelow => ?_⟩
  obtain ⟨⟨J', hUV'⟩, h', hh', h_step_10660⟩ := hbelow
  have h_step_50466 := aux_lem_30244 hl h_step_36678 hUs hy hcan v
  obtain ⟨-, -, -, -, -, -, h_step_4069, -, htc⟩ := hl.aux_sym_11016 (n + 1) X U hUs
  have h_step_47493 : ∀ {W : aux_sym_2191 X (n + 1)} {B}, W.AuxNs670 B → W.AuxNs627 B := fun hB => Submodule.subset_span hB
  have h_step_29455 : U.AuxNs627 ((l : ℝ) • U.aux_sym_113 y κ v) := Submodule.smul_mem _ _ h_step_50466
  obtain ⟨h_step_15974, h_step_18505, h_step_14447, -⟩ := hl.change (n + 1) X U V' J' h_step_14318 hUV'
  obtain ⟨σ, hσ, h_step_28580⟩ := complex_norm_eq_of_continuous_lem_2 hl h_step_14318 hUV' (htc _ h_step_29455).1 hh'
  obtain ⟨C, hC⟩ := hex v l (n + 2) σ h_step_17229 hσ
  have hφ₀ : U.AuxNs627 (U.aux_sym_113 y κ v + (c₀ : ℝ) • U.α) :=
    Submodule.add_mem _ h_step_50466 (Submodule.smul_mem _ _ (h_step_47493 h_step_4069))
  obtain ⟨r, W, hW, h_step_39649⟩ := (aux_sym_398 (n + 1) X U _ hUs hφ₀).2
  have hdom : ∀ x ∈ U.Ω, aux_sym_273 σ x ^ (l : ℝ)⁻¹ * Real.exp (c₀ * U.α x) ≤ C * aux_sym_273 W x := by
    intro x hx
    obtain ⟨f, hf, hfb, hfx⟩ := hC x hx
    exact hfx.trans (h_step_39649 f C hf (fun z hz => by simpa using hfb z hz) x hx)
  have h_step_40195 : ∀ x ∉ V'.Ω, h' x = 0 := hh'.2.1
  obtain ⟨x₁, hx₁⟩ := Function.ne_iff.1 h_step_10660
  have h_step_6854 : x₁ ∈ V'.Ω := by
    by_contra hx
    exact hx₁ (h_step_40195 x₁ hx)
  obtain ⟨k', -, h_step_39622, -⟩ := hUV'.2.2.1
  have h_step_38181 : V'.Ω ⊆ U.Ω := fun x hx => by rw [h_step_39622] at hx; exact hx.1
  have h_step_30850 : W ≠ 0 := by
    rintro rfl
    have h1 := hdom x₁ (h_step_38181 h_step_6854)
    have h_step_27875 : aux_sym_273 (0 : Fin r → X → ℂ) x₁ = 0 := by simp [aux_sym_273, aux_sym_1914]
    rw [h_step_27875, mul_zero, h_step_28580 x₁ h_step_6854] at h1
    have hpos : 0 < ‖h' x₁‖ ^ 2 * (1 + aux_sym_1914 (V'.p x₁)) := by
      have : 0 ≤ aux_sym_1914 (V'.p x₁) := Finset.sum_nonneg fun i _ => by positivity
      have : 0 < ‖h' x₁‖ := norm_pos_iff.2 hx₁
      positivity
    have := mul_pos (Real.rpow_pos_of_pos hpos (l : ℝ)⁻¹) (Real.exp_pos (c₀ * U.α x₁))
    linarith
  obtain ⟨V, hM, C₂, h_step_5185, h_step_7481, hMb⟩ := h_step_13865 (n + 1) r X U _ W h_step_14318 hφ₀ hW h_step_30850
  have h_step_54924 : U.aux_sym_113 y κ v + (c₀ : ℝ) • U.α + U.α = U.aux_sym_113 y κ (v + (((c₀ + 1 : ℕ) : ℤ), 0, 0)) := by
    funext x
    simp only [aux_sym_2191.aux_sym_113, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Prod.fst_add, Prod.snd_add, add_zero]
    push_cast
    ring
  rw [h_step_54924] at h_step_5185
  refine ⟨V, h_step_5185, ?_⟩
  obtain ⟨⟨J, hUV⟩, -⟩ := h_step_5185
  obtain ⟨h_step_2033, h_step_43005, -, -⟩ := hl.change (n + 1) X U V J h_step_14318 hUV
  obtain ⟨T, I, I', h_step_18917, h_step_43910, h_step_18017⟩ := h_step_1821 (n + 1) X U V V' J J' h_step_14318 hUV hUV'
  obtain ⟨h_step_52567, h_step_45525, h_step_22845, -⟩ := hl.change (n + 1) X V T I h_step_2033 h_step_43910
  obtain ⟨-, -, h_step_28549, -⟩ := hl.change (n + 1) X V' T I' h_step_15974 h_step_18017
  obtain ⟨T₂, I₂, -, h_step_48465, h_step_44183, -⟩ := h_step_1821 (n + 1) X V' T T I' I' h_step_15974 h_step_18017 h_step_18017
  obtain ⟨h_step_39507, -, -, -⟩ := hl.change (n + 1) X T T₂ I₂ h_step_52567 h_step_44183
  have hsub : ∀ {A B : aux_sym_2191 X (n + 1)} {K : X → ℂ}, A.auxDef_8378 B K → B.Ω ⊆ A.Ω := by
    intro A B K hAB x hx
    obtain ⟨k, -, hk, -⟩ := hAB.2.2.1
    rw [hk] at hx
    exact hx.1
  have h_step_40988 : T₂.Ω ⊆ T.Ω := hsub h_step_44183
  have h_step_24441 : T.Ω ⊆ V.Ω := hsub h_step_43910
  have h_step_9648 : T.Ω ⊆ V'.Ω := hsub h_step_18017
  have hVU : V.Ω ⊆ U.Ω := hsub hUV
  set c : ℕ := c₀ + 1 with hc
  set φ : X → ℝ := V.α - (c : ℝ) • U.α with hφ
  have h_step_47508 : V.AuxNs670 V.α := by
    obtain ⟨-, -, -, -, -, -, h, -, -⟩ := hl.aux_sym_11016 (n + 1) X V h_step_2033.1
    exact h
  have h_step_39044 : T.AuxNs627 φ := Submodule.sub_mem _ (h_step_47493 (h_step_45525 _ h_step_47508))
    (Submodule.smul_mem _ _ (h_step_47493 (h_step_45525 _ (h_step_43005 _ h_step_4069))))
  have h_step_36187 : T.AuxNs670 U.α := h_step_45525 _ (h_step_43005 _ h_step_4069)
  have h_step_21491 : T₂.α = V'.α := by
    funext x
    simp only [aux_sym_2191.α, h_step_48465]
  have h_step_17892 : V'.AuxNs3221 h' := by
    have h_step_52332 : V'.AuxNs627 ((l : ℝ) • U.aux_sym_113 y κ v - V'.α) :=
      Submodule.sub_mem _ (h_step_14447 _ h_step_29455) (h_step_47493 (by
        obtain ⟨-, -, -, -, -, -, h, -, -⟩ := hl.aux_sym_11016 (n + 1) X V' h_step_15974.1
        exact h))
    exact ((hl.fld_1041 (n + 1) X V' h_step_15974.1).2 _ h_step_52332).2.2.1 h' (Or.inr hh')
  have h_step_27352 : T.AuxNs3221 h' := h_step_18017.2.2.2.1 h' h_step_17892
  have h_step_4781 : T₂.AuxNs3221 h' := h_step_44183.2.2.2.1 h' h_step_27352
  have h_step_14416 : T₂.AuxNs3221 hM := h_step_44183.2.2.2.1 _ (h_step_43910.2.2.2.1 _ (hUV.2.2.2.1 _ h_step_7481))
  obtain ⟨x₂, hx₂, h_step_31700⟩ := ne_zero_of_complex_lem_67 hl h_step_15974 h_step_18017 h_step_17892.1 ⟨x₁, h_step_6854, hx₁⟩
  obtain ⟨x₃, hx₃, h_step_37685⟩ := ne_zero_of_complex_lem_67 hl h_step_52567 h_step_44183 h_step_27352.1 ⟨x₂, hx₂, h_step_31700⟩
  have hbound : ∀ x ∈ T₂.Ω, ‖h' x‖ ^ 2 ≤ (max C 0 * max C₂ 0) ^ l * (‖hM x‖ ^ 2) ^ l *
      Real.exp (((l : ℝ) • φ - T₂.α) x) := by
    intro x hx
    have h_step_14262 := h_step_40988 hx
    have hxV := h_step_24441 h_step_14262
    have h_step_4201 := h_step_9648 h_step_14262
    have hxU := hVU hxV
    have h1 := hdom x hxU
    rw [h_step_28580 x h_step_4201] at h1
    have h2 := (hMb x hxV).2
    have hn : ∀ {k : ℕ} (z : Fin k → ℂ), 0 ≤ aux_sym_1914 z := fun z => Finset.sum_nonneg fun i _ => by positivity
    have h_step_48525 : (‖h' x‖ ^ 2 * (1 + aux_sym_1914 (V'.p x))) ^ (l : ℝ)⁻¹ * Real.exp (c₀ * Real.log (1 + aux_sym_1914 (U.p x))) ≤
        C * aux_sym_273 W x := h1
    have key := exp_log_le_lem_4 (c := c₀) (a := ‖h' x‖ ^ 2) (s := aux_sym_1914 (V'.p x)) (u := aux_sym_1914 (U.p x)) (w := aux_sym_273 W x)
      (q := ‖hM x‖ ^ 2) (t := aux_sym_1914 (V.p x)) h_step_17229 (sq_nonneg _) (hn _) (hn _) (hn _) (sq_nonneg _) (hn _) h_step_48525 h2
    convert key using 3
    simp only [hφ, h_step_21491, hc, aux_sym_2191.α, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    ring
  obtain ⟨g, hg, hg0⟩ := ne_zero_of_complex_norm_lem_5 h_step_4781.1 h_step_14416.1
    (fun x hx => ((hMb x (h_step_24441 (h_step_40988 hx))).1)) hbound ⟨x₃, hx₃, h_step_37685⟩
  have h_step_45928 : T.AuxNs1162 T₂ ((l : ℝ) • φ) := ⟨⟨I₂, h_step_44183⟩, g, hg, hg0⟩
  have h_step_51346 : (0 : ℝ) < l := by exact_mod_cast h_step_17229
  have h_step_18637 := aux_sym_8090 n X T T₂ φ U.α l (c : ℝ) h_step_52567 h_step_39044 h_step_36187 h_step_51346 h_step_45928
  have hφc : φ + (c : ℝ) • U.α = V.α := by simp [hφ]
  rw [hφc] at h_step_18637
  have hα' : V'.AuxNs627 V'.α := h_step_47493 (by
    obtain ⟨-, -, -, -, -, -, h, -, -⟩ := hl.aux_sym_11016 (n + 1) X V' h_step_15974.1
    exact h)
  have h_step_38889 : T₂.aux_sym_377 = V'.aux_sym_377 := by
    have e1 := (h_step_6366 n X T₂ h_step_39507).2.1
    have e2 := (h_step_6366 n X V' h_step_15974).2.1
    have aux_sym_7858 := (hvc n X T T₂ I₂ V'.α h_step_52567 h_step_44183 (h_step_28549 _ hα')).1
    have aux_sym_755 := (hvc n X V' T I' V'.α h_step_15974 h_step_18017 hα').1
    rw [h_step_21491] at e1
    exact_mod_cast e1.symm.trans (aux_sym_7858.trans (aux_sym_755.trans e2))
  have h_step_10762 : T₂.aux_sym_8850 U.α = V'.aux_sym_8850 U.α :=
    aux_eq_lem_8722 hl h_step_15974.1 h_step_39507.1 h_step_48465 (h_step_40988.trans h_step_9648) hUV'.2.1 h_step_38889 (h_step_47493 (h_step_18505 _ h_step_4069))
  have aux_sym_6595 := (hvc n X V T I V.α h_step_2033 h_step_43910 (h_step_47493 h_step_47508)).1
  have aux_sym_8197 := (h_step_6366 n X V h_step_2033).2.1
  rw [h_step_38889, h_step_10762, aux_sym_6595, aux_sym_8197] at h_step_18637
  exact h_step_18637

end aux_sym_5167.aux_sym_7962.aux_sym_116
