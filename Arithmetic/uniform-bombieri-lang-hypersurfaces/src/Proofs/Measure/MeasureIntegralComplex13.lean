import Proofs.Derivation.DerivationSubalgebraComplex
import Proofs.Galois.GaloisMvpolyRingHom2

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace aux_sym_5167.aux_sym_7962.Cone
open AuxNs5459 (aux_sym_1914)

private lemma aux_lem_19057 {X : Type} [TopologicalSpace X] {n : ℕ} (U : aux_sym_2191 X n) : U.AuxNs151 id 1 := by
  refine ⟨fun x _ => ?_, fun x _ => by simp⟩
  have : Subsingleton (id ⁻¹' {x} : Set X) := ⟨fun a b => Subtype.ext (a.2.trans b.2.symm)⟩
  refine ⟨inferInstance, univ, mem_univ x, isOpen_univ, isOpen_univ, ?_, ?_⟩
  · exact
    { toFun := fun e => (⟨e.1, mem_univ _⟩, ⟨x, rfl⟩)
      invFun := fun z => ⟨z.1.1, mem_univ _⟩
      left_inv := fun _ => rfl
      right_inv := fun z => Prod.ext rfl (Subsingleton.elim _ _)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  · intro _
    rfl

private lemma of_complex_lem_250 {X : Type} [TopologicalSpace X] {n : ℕ} (U : aux_sym_2191 X n) (c : ℂ) :
    U.AuxNs3221 fun _ => c := by
  refine ⟨fun O σ _ => differentiableOn_const c, 0, ‖c‖, fun x _ => ?_⟩
  simp

private lemma le_of_complex_lem_101 {X ι : Type} [Fintype ι] (W : ι → X → ℂ) (x : X) : 0 ≤ aux_sym_5167.aux_sym_7962.aux_sym_273 W x := by
  simp only [aux_sym_5167.aux_sym_7962.aux_sym_273, aux_sym_1914]
  positivity

private lemma le_of_ennreal_nnreal_lem_6 {X : Type} {n : ℕ} (U : aux_sym_2191 X n) {K : ℝ≥0∞} (hK : K ≠ ⊤) {g g' : X → ℝ≥0∞}
    (hg : ∀ x ∈ U.Ω, g x ≤ K * g' x) : U.aux_sym_127 g ≤ K * U.aux_sym_127 g' := by
  unfold aux_sym_2191.aux_sym_127
  calc ∫⁻ ξ, ∑' x : U.aux_sym_124 ξ, g x ≤ ∫⁻ ξ, K * ∑' x : U.aux_sym_124 ξ, g' x := by
        refine lintegral_mono fun ξ => ?_
        rw [← ENNReal.tsum_mul_left]
        exact ENNReal.tsum_le_tsum fun x => hg x x.2.1
    _ = K * ∫⁻ ξ, ∑' x : U.aux_sym_124 ξ, g' x := lintegral_const_mul' _ _ hK

private lemma aux_le_lem_3570 {k m : ℕ} (hk : 0 < k) {C₁ C h_step_22675 s P : ℝ} (hC₁ : 1 ≤ C₁) (hC : 1 ≤ C)
    {aux_sym_4831 hx fx : ℂ} (hs : 0 ≤ s) (hP : 0 ≤ P) (hN : ‖hx‖ ^ 2 * (1 + P) ≤ C * (1 + s))
    (hf : ‖fx‖ ^ 2 ≤ C₁ * Real.exp (k * h_step_22675)) :
    ‖aux_sym_4831 * hx ^ m‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-(h_step_22675 + m * Real.log (1 + s)))) ≤
      ENNReal.ofReal (C₁ ^ (k : ℝ)⁻¹ * C ^ m) *
        (‖aux_sym_4831‖ₑ ^ 2 * (ENNReal.ofReal (‖fx‖ ^ 2) ^ (-(k : ℝ)⁻¹) * ENNReal.ofReal ((1 + P) ^ m)⁻¹)) := by
  have hK : 0 < C₁ ^ (k : ℝ)⁻¹ * C ^ m := by positivity
  have aux_sym_1431 : ∀ z : ℂ, ENNReal.ofReal (‖z‖ ^ 2) = ‖z‖ₑ ^ 2 := fun z => by
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  by_cases aux_sym_706 : fx = 0
  · by_cases hF0 : aux_sym_4831 = 0
    · simp [hF0]
    have htop : ENNReal.ofReal (‖fx‖ ^ 2) ^ (-(k : ℝ)⁻¹) = ⊤ := by
      rw [aux_sym_706, norm_zero]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, ENNReal.ofReal_zero]
      exact ENNReal.zero_rpow_of_neg (by simp [hk])
    rw [htop, ENNReal.top_mul (by simp; positivity),
      ENNReal.mul_top (by simp [hF0]), ENNReal.mul_top (by simp [hK])]
    exact le_top
  have ha : 0 < ‖fx‖ ^ 2 := pow_pos (norm_pos_iff.2 aux_sym_706) 2
  have hs1 : 0 < 1 + s := by linarith
  have hP1 : 0 < 1 + P := by linarith
  have e1 : ‖aux_sym_4831 * hx ^ m‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-(h_step_22675 + m * Real.log (1 + s)))) =
      ENNReal.ofReal (‖aux_sym_4831 * hx ^ m‖ ^ 2 * Real.exp (-(h_step_22675 + m * Real.log (1 + s)))) := by
    rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ ‖aux_sym_4831 * hx ^ m‖ ^ 2), aux_sym_1431]
  have e2 : ENNReal.ofReal (C₁ ^ (k : ℝ)⁻¹ * C ^ m) *
        (‖aux_sym_4831‖ₑ ^ 2 * (ENNReal.ofReal (‖fx‖ ^ 2) ^ (-(k : ℝ)⁻¹) * ENNReal.ofReal ((1 + P) ^ m)⁻¹)) =
      ENNReal.ofReal (C₁ ^ (k : ℝ)⁻¹ * C ^ m *
        (‖aux_sym_4831‖ ^ 2 * ((‖fx‖ ^ 2) ^ (-(k : ℝ)⁻¹) * ((1 + P) ^ m)⁻¹))) := by
    rw [ENNReal.ofReal_mul hK.le, ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ ‖aux_sym_4831‖ ^ 2),
      ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (‖fx‖ ^ 2) ^ (-(k : ℝ)⁻¹)),
      ← ENNReal.ofReal_rpow_of_pos ha, aux_sym_1431 aux_sym_4831]
  rw [e1, e2]
  refine ENNReal.ofReal_le_ofReal ?_
  have hA : (‖hx‖ ^ 2) ^ m * ((1 + s) ^ m)⁻¹ ≤ C ^ m * ((1 + P) ^ m)⁻¹ := by
    rw [← div_eq_mul_inv, ← div_eq_mul_inv, ← div_pow, ← div_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ m
    rw [div_le_div_iff₀ hs1 hP1]
    exact hN
  have hB : Real.exp (-h_step_22675) ≤ C₁ ^ (k : ℝ)⁻¹ * (‖fx‖ ^ 2) ^ (-(k : ℝ)⁻¹) := by
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    have h1 : (‖fx‖ ^ 2) ^ (k : ℝ)⁻¹ ≤ C₁ ^ (k : ℝ)⁻¹ * Real.exp h_step_22675 := by
      calc (‖fx‖ ^ 2) ^ (k : ℝ)⁻¹ ≤ (C₁ * Real.exp (k * h_step_22675)) ^ (k : ℝ)⁻¹ :=
            Real.rpow_le_rpow ha.le hf (by positivity)
        _ = C₁ ^ (k : ℝ)⁻¹ * Real.exp h_step_22675 := by
          rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul]
          congr 2
          field_simp
    have h2 : 0 < (‖fx‖ ^ 2) ^ (k : ℝ)⁻¹ := Real.rpow_pos_of_pos ha _
    rw [Real.rpow_neg ha.le, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ h2, inv_mul_le_iff₀ (Real.exp_pos _)]
    linarith [h1, mul_comm (Real.exp h_step_22675) (C₁ ^ (k : ℝ)⁻¹)]
  have hL : ‖aux_sym_4831 * hx ^ m‖ ^ 2 * Real.exp (-(h_step_22675 + m * Real.log (1 + s))) =
      ‖aux_sym_4831‖ ^ 2 * (Real.exp (-h_step_22675) * ((‖hx‖ ^ 2) ^ m * ((1 + s) ^ m)⁻¹)) := by
    rw [neg_add, Real.exp_add, ← Real.log_pow, Real.exp_neg (Real.log _), Real.exp_log (by positivity),
      norm_mul, norm_pow]
    ring
  rw [hL]
  calc ‖aux_sym_4831‖ ^ 2 * (Real.exp (-h_step_22675) * ((‖hx‖ ^ 2) ^ m * ((1 + s) ^ m)⁻¹)) ≤
        ‖aux_sym_4831‖ ^ 2 * ((C₁ ^ (k : ℝ)⁻¹ * (‖fx‖ ^ 2) ^ (-(k : ℝ)⁻¹)) * (C ^ m * ((1 + P) ^ m)⁻¹)) := by
        gcongr
    _ = _ := by ring

theorem aux_lem_4381 : auxDef_9368 := by
  intro h n r X _ U y b Λ hU hy hind hΛ h_step_26297
  set W : Fin (r + 1) → X → ℂ := Fin.cons (fun _ => (1 : ℂ)) y with hW
  have h_step_13028 : ∀ i, U.AuxNs3221 (W i) := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [W] using of_complex_lem_250 U 1
    · simpa [W] using hy j
  have h_step_45479 : U.Indep (W ∘ (Fin.succ ∘ b)) (W 0) := by
    have e1 : W ∘ (Fin.succ ∘ b) = y ∘ b := by funext i; simp [W]
    have e2 : W 0 = 1 := by funext x; simp [W]
    rw [e1, e2]
    exact hind
  have h_step_22832 : ∀ x, aux_sym_5167.aux_sym_7962.aux_sym_273 W x = 1 + aux_sym_5167.aux_sym_7962.aux_sym_273 y x := by
    intro x
    simp [aux_sym_5167.aux_sym_7962.aux_sym_273, aux_sym_1914, W, Fin.sum_univ_succ]
  obtain ⟨V, J, hh, C, h_step_49534, h_step_8225, h_step_37297⟩ :=
    h.aux_sym_8186.aux_sym_3263 n X U (Fin (r + 1)) W 0 (Fin.succ ∘ b) hU h_step_13028 h_step_45479
  obtain ⟨-, -, -, hcov⟩ := h.aux_sym_8186.change n X U V J hU h_step_49534
  obtain ⟨h_step_36604, ⟨x₁, hx₁⟩, ⟨h', h_step_17892, h_step_46993, -⟩, h_step_8883, -, aux_sym_5952, -⟩ := h_step_49534
  obtain ⟨-, h_step_50921, -, -, hadj⟩ := hcov X id 1 (aux_lem_19057 U)
  obtain ⟨-, -, -, -, -, hcont, h_step_39047, -⟩ := h.aux_sym_8186.aux_sym_8886 n X U hU.1
  obtain ⟨k, hk, f, ⟨h_step_29315, h_step_50096, C₁, hfC⟩, aux_sym_706⟩ := h_step_26297
  have hf' : ∀ x ∈ U.Ω, ‖f x‖ ^ 2 ≤ max C₁ 1 * Real.exp (k * Λ x) := fun x hx =>
    (hfC x hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  have hfne : ∃ x ∈ U.Ω, f x ≠ 0 := by
    by_contra aux_sym_8036
    simp only [not_exists, not_and, not_not] at aux_sym_8036
    refine aux_sym_706 (funext fun x => ?_)
    by_cases hx : x ∈ U.Ω
    exacts [aux_sym_8036 x hx, h_step_50096 x hx]
  have h_step_44283 : x₁ ∈ U.Ω ∧ h' x₁ ≠ 0 := by rw [h_step_46993] at hx₁; exact hx₁
  obtain ⟨x₀, h_step_6926, h_step_52171⟩ : ∃ x₀, x₀ ∈ {x ∈ U.Ω | f x ≠ 0} ∧ h' x₀ ≠ 0 := by
    have aux_sym_446 := (h_step_39047 hU.2.isPreconnected f h_step_29315 hfne).1 h_step_44283.1
    have := mem_closure_iff_nhdsWithin_neBot.1 aux_sym_446
    have aux_sym_398 : ∀ᶠ x in 𝓝[{x ∈ U.Ω | f x ≠ 0}] x₁, h' x ≠ 0 :=
      nhdsWithin_mono _ (sep_subset _ _)
        (Filter.Tendsto.eventually_ne (hcont h' h_step_17892.1 x₁ h_step_44283.1) h_step_44283.2)
    obtain ⟨x₀, hx₀, h_step_13169⟩ := (aux_sym_398.and self_mem_nhdsWithin).exists
    exact ⟨x₀, h_step_13169, hx₀⟩
  have h_step_19223 : x₀ ∈ V.Ω := by rw [h_step_46993]; exact ⟨h_step_6926.1, h_step_52171⟩
  obtain ⟨C₂, hC₂⟩ := h.point n
  have h_step_34648 : ∀ x, aux_sym_5167.aux_sym_7962.aux_sym_273 (fun _ : Unit => f) x = ‖f x‖ ^ 2 := by
    intro x
    simp [aux_sym_5167.aux_sym_7962.aux_sym_273, aux_sym_1914]
  obtain ⟨F, ⟨h_step_27624, h_step_41672, h_step_48354⟩, aux_sym_2568, -, -⟩ :=
    hC₂ X V Unit (fun _ => f) (k : ℝ)⁻¹ h_step_36604 (fun _ => h_step_50921 f h_step_29315) (by positivity) x₀ h_step_19223
      (by rw [h_step_34648]; exact pow_pos (norm_pos_iff.2 h_step_6926.2) 2)
  set φ : X → ℝ := Λ + (n + 1 : ℝ) • fun x => Real.log (1 + aux_sym_5167.aux_sym_7962.aux_sym_273 y x) with hφ
  have hyc : ∀ i, ContinuousOn (y i) U.Ω := fun i => hcont _ (hy i).1
  have hφc : ContinuousOn φ U.Ω := by
    have hs : ContinuousOn (fun x => aux_sym_5167.aux_sym_7962.aux_sym_273 y x) U.Ω := by
      simp only [aux_sym_5167.aux_sym_7962.aux_sym_273, aux_sym_1914]
      exact continuousOn_finsetSum _ fun i _ => ((hyc i).norm).pow 2
    refine hΛ.add (ContinuousOn.const_smul ?_ _)
    refine (continuousOn_const.add hs).log fun x _ => ?_
    exact (by linarith [le_of_complex_lem_101 y x] : (0 : ℝ) < 1 + aux_sym_5167.aux_sym_7962.aux_sym_273 y x).ne'
  set G : X → ℂ := fun x => F x * hh x ^ (n + 1) with hG
  have h_step_4583 : G ∈ V.aux_decl_76 φ := by
    refine ⟨fun O σ hs => (h_step_27624 O σ hs).mul (((h_step_8883 hh h_step_8225).1 O σ hs).pow (n + 1)),
      fun x hx => by simp [G, h_step_41672 x hx], ?_⟩
    refine lt_of_le_of_lt (le_of_ennreal_nnreal_lem_6 V ENNReal.ofReal_ne_top (K := ENNReal.ofReal
      (max C₁ 1 ^ (k : ℝ)⁻¹ * max C 1 ^ (n + 1))) fun x hx => ?_)
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h_step_48354)
    obtain ⟨-, -, hN⟩ := h_step_37297 x hx
    have hxU : x ∈ U.Ω := by rw [h_step_46993] at hx; exact hx.1
    have hs0 := le_of_complex_lem_101 y x
    have hN' : ‖hh x‖ ^ 2 * (1 + aux_sym_1914 (V.p x)) ≤ max C 1 * (1 + aux_sym_5167.aux_sym_7962.aux_sym_273 y x) := by
      rw [h_step_22832] at hN
      exact hN.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith))
    have key := aux_le_lem_3570 (m := n + 1) (aux_sym_4831 := F x) hk (le_max_right C₁ 1) (le_max_right C 1) hs0
      (by simp only [aux_sym_1914]; positivity) hN' (hf' x hxU)
    simp only [aux_sym_2191.aux_decl_192, h_step_34648]
    convert key using 4
    simp [φ]
  obtain ⟨g, hg, h_step_47354⟩ := (hadj φ hφc).1 G h_step_4583
  refine ⟨g, hg, fun hg0 => ?_⟩
  have := h_step_47354 x₀ h_step_19223
  rw [hg0] at this
  simp only [Pi.zero_apply, id, G, aux_sym_2568, one_mul] at this
  exact mul_ne_zero (pow_ne_zero _ ((h_step_37297 x₀ h_step_19223).1)) (aux_sym_5952 x₀ h_step_19223) this.symm

end aux_sym_5167.aux_sym_7962.Cone
