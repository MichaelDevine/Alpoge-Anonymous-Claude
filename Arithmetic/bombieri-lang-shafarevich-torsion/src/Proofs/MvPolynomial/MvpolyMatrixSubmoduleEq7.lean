import Proofs.Matrix.MatrixLinearMapRingHom5
import Proofs.MvPolynomial.MvpolyMatrixComplex5
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace aux_sym_9078.aux_sym_6091
open Matrix Complex Filter Topology Metric
open aux_sym_9078.aux_sym_5475 (aux_sym_8611 complexDef_360 sym aux_sym_1184 aux_sym_7103 auxDef_2809 aux_sym_10930 aux_sym_2041 auxDef_13176 AuxNs473 aux_sym_953 aux_sym_5466 MvpolySubgroupComplexStruct6 AuxNs14 aux_sym_10288 AuxNs285)
open MvPolynomial (eval)
open aux_sym_9078.aux_sym_6091.G
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

theorem aux_eq_lem_14188 (aux_sym_1247 : AuxNs459) (δ γ : aux_sym_5458 g) {τ : aux_sym_3628 g} (h : τ ∈ aux_sym_5808 g) : aux_sym_47 (δ * γ).1 τ = aux_sym_47 δ.1 (aux_sym_47 γ.1 τ) := by
  obtain ⟨a1, a2, -, aux_sym_6438⟩ := aux_sym_1247 g
  rw [a1, a1, a1, ← ((aux_sym_6438 _ (a2 γ).1).2 τ h).2.2 _ (a2 δ).1]
  exact congrArg (complexDef_601 · τ) (aux_eq_lem_3513 (R := ℚ) δ γ)

theorem aux_eq_lem_16373 (aux_sym_1247 : AuxNs459) (τ : aux_sym_3628 g) : aux_sym_47 (1 : aux_sym_5458 g).1 τ = τ := by
  obtain ⟨a1, -, a3, -⟩ := aux_sym_1247 g
  rw [a1]
  exact (congrArg (complexDef_601 · τ) (aux_eq_lem_1694 (R := ℚ))).trans (a3 τ).1

theorem aux_iff_lem_1146 {γ : aux_sym_5458 g} {𝔩 h_step_24355 : Lie g} (h : aux_sym_8668 (aux_sym_345 γ.1) 𝔩 h_step_24355) (A : AuxNs196 g ℚ) : auxDef_13176 ℚ γ⁻¹ A ∈ 𝔩 ↔ A ∈ h_step_24355 := by
  have := h (auxDef_13176 ℚ γ⁻¹ A)
  rw [show aux_sym_345 γ.1 = aux_sym_2041 ℚ γ from rfl, aux_eq_lem_2959] at this
  rw [this]
  exact iff_of_eq (congrArg (· ∈ h_step_24355) (aux_eq_lem_9726 γ A))

theorem aux_exists_lem_244 (aux_sym_1247 : AuxNs459) (aux_sym_6849 : aux_sym_11004) (α : aux_sym_5458 g) {τ : aux_sym_3628 g} {𝔥 : Lie g} (h : auxDef_4041 𝔥 τ) :
    ∃ h_step_36266, aux_sym_8668 (aux_sym_345 α.1) 𝔥 h_step_36266 ∧ auxDef_4041 h_step_36266 (aux_sym_47 α.1 τ) ∧ ∀ N, AuxNs313 (𝔥 : Set (AuxNs196 g ℚ)) N → AuxNs313 (h_step_36266 : Set (AuxNs196 g ℚ)) N := by
  obtain ⟨aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := aux_sym_6849 g _ ((aux_sym_1247 g).2.1 α).1
  obtain ⟨h_step_36266, hc⟩ := aux_sym_8407 𝔥
  obtain ⟨-, aux_sym_9087, aux_sym_7089⟩ := aux_sym_5404 _ _ hc
  rw [(aux_sym_1247 g).1]
  refine ⟨h_step_36266, hc, ⟨(aux_sym_7089 τ h.1.1).2.2.1 h.1, fun A hA B hB => ?_⟩, aux_sym_9087 α rfl⟩
  rw [← aux_iff_lem_1146 (aux_sym_6691 τ h.1.1).1, aux_eq_lem_9542, aux_eq_lem_8543, aux_eq_lem_8543]
  exact h.2 _ ((aux_iff_lem_1146 hc A).2 hA) _ ((aux_iff_lem_1146 hc B).2 hB)

theorem aux_lem_23352 (aux_sym_1247 : AuxNs459) (aux_sym_6849 : aux_sym_11004) (α : aux_sym_5458 g) {τ : aux_sym_3628 g} {Y : ℝ} (h : aux_sym_270 τ Y) : aux_sym_270 (aux_sym_47 α.1 τ) Y := by
  obtain ⟨𝔫, N, h1, h2, h3, h4, h5⟩ := h
  obtain ⟨aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := aux_sym_6849 g _ ((aux_sym_1247 g).2.1 α).1
  obtain ⟨h_step_31483, hc⟩ := aux_sym_8407 𝔫
  obtain ⟨-, aux_sym_9087, aux_sym_7089⟩ := aux_sym_5404 _ _ hc
  rw [(aux_sym_1247 g).1]
  refine ⟨h_step_31483, N, fun h => h1 (eq_bot_iff.2 fun A hA => ?_), (aux_sym_7089 τ h2.1.1).2.1 h2,
    fun A hA => (aux_iff_lem_1146 (aux_sym_6691 τ h2.1.1).1 A).1 (h3 ((aux_iff_lem_1146 hc A).2 hA)), aux_sym_9087 α rfl N h4, h5⟩
  have aux_sym_10106 := (aux_iff_lem_1146 hc (auxDef_13176 ℚ α A)).1 (by rwa [aux_eq_lem_3584])
  rw [h, LieSubalgebra.mem_bot] at aux_sym_10106
  rw [LieSubalgebra.mem_bot, ← aux_eq_lem_3584 α A, aux_sym_10106]
  simp [auxDef_13176]

theorem aux_mem_lem_2307 (P Q : aux_decl_822 g ℤ) {Λ Λ' : Set (aux_decl_822 g ℤ)} (h : ∀ y ∈ Λ, P * y * Q ∈ Λ') :
    ∀ y ∈ submoduleDef_133 Λ, aux_sym_7674 P * y * aux_sym_7674 Q ∈ submoduleDef_133 Λ' := fun y hy => by
  refine Submodule.span_le (p := (submoduleDef_133 Λ').comap ((LinearMap.mulRight ℝ (aux_sym_7674 Q)).comp (LinearMap.mulLeft ℝ (aux_sym_7674 P))))
    |>.2 ?_ hy
  rintro _ ⟨z, hz, rfl⟩
  exact Submodule.subset_span ⟨_, h z hz, by rw [aux_eq_lem_1406, aux_eq_lem_1406]; rfl⟩

theorem aux_eq_lem_2954 {G : Type} [Group G] (α : aux_sym_5458 g) (ρ : G →* aux_sym_5458 g) (γ : G) : auxDef_6215 α ρ γ = α * ρ γ * α⁻¹ := rfl

theorem aux_eq_lem_15926 (aux_sym_1247 : AuxNs459) (α δ : aux_sym_5458 g) {τ : aux_sym_3628 g} (h : τ ∈ aux_sym_5808 g) :
    aux_sym_47 (α * δ * α⁻¹).1 (aux_sym_47 α.1 τ) = aux_sym_47 α.1 (aux_sym_47 δ.1 τ) := by
  rw [← aux_eq_lem_14188 aux_sym_1247 _ _ h, ← aux_eq_lem_14188 aux_sym_1247 _ _ h, inv_mul_cancel_right]

theorem aux_lem_7812 (aux_sym_1247 : AuxNs459) {G : Type} [Group G] {ρ : Bool → G →* aux_sym_5458 g} {𝒯 : Set (Bool → aux_sym_3628 g)} (h : AuxStruct302 ρ 𝒯)
    (α : Bool → aux_sym_5458 g) : AuxStruct302 (fun j => auxDef_6215 (α j) (ρ j)) (aux_sym_192 α '' 𝒯) where
  mem := by
    rintro _ ⟨τ, hτ, rfl⟩ j
    exact (aux_eq_lem_16387 aux_sym_1247 _ (h.mem τ hτ j)).1
  aux_sym_472 := by
    rintro γ _ ⟨τ, hτ, rfl⟩
    exact ⟨_, h.aux_sym_472 γ τ hτ, funext fun j => (aux_eq_lem_15926 aux_sym_1247 _ _ (h.mem τ hτ j)).symm⟩
  conn := h.conn.image _ (continuousOn_pi.2 fun j => by
    simp only [aux_sym_192, (aux_sym_1247 g).1]
    exact ContinuousOn.comp (f := fun τ : Bool → aux_sym_3628 g => τ j) ((aux_sym_1247 g).2.2.2 _ ((aux_sym_1247 g).2.1 (α j)).1).1
      (continuous_apply j).continuousOn fun τ hτ => h.mem τ hτ j)
  four := fun j γ => by
    have e : (α j * ρ j γ * (α j)⁻¹).1 - 1 = (α j).1 * ((ρ j γ).1 - 1) * ((α j)⁻¹).1 := by
      rw [mul_sub, sub_mul, mul_one, aux_eq_lem_12303]
      rfl
    have : aux_sym_4569 4 ((α j * ρ j γ * (α j)⁻¹).1 - 1) := e ▸ of_matrix_lem_129 (of_matrix_lem_354 _ (h.four j γ)) _
    exact this
  key := by
    rintro i j Λ hΛ _ ⟨τ, hτ, rfl⟩ _ ⟨τ', hτ', rfl⟩ y hy
    have h1 := h.key i j {z | auxDef_6169 (α j) * z * auxDef_6169 (α i)⁻¹ ∈ Λ} (fun γ z hz => by
      have := hΛ γ _ hz
      simp only [aux_eq_lem_2954, _root_.mul_inv_rev, inv_inv, aux_eq_lem_740, mul_assoc] at this
      rw [← mul_assoc (auxDef_6169 (α j)⁻¹), aux_eq_lem_2144, one_mul, ← mul_assoc (auxDef_6169 (α i)⁻¹), aux_eq_lem_2144, one_mul] at this
      simpa only [Set.mem_setOf_eq, mul_assoc] using this) τ hτ τ' hτ' _
      (aux_mem_lem_2307 (auxDef_6169 (α j)⁻¹) (auxDef_6169 (α i)) (fun z hz => by
        simp only [Set.mem_setOf_eq, mul_assoc]
        rwa [aux_eq_lem_13210, mul_one, ← mul_assoc, aux_eq_lem_13210, one_mul]) y hy)
    have h2 := aux_mem_lem_2307 (auxDef_6169 (α j)) (auxDef_6169 (α i)⁻¹) (Λ' := Λ) (fun z hz => hz) _ h1
    rw [← aux_lem_6357] at h2
    simp only [mul_assoc] at h2
    rw [aux_eq_lem_10481, mul_one, ← mul_assoc, aux_eq_lem_10481, one_mul] at h2
    simpa only [aux_sym_192, (aux_eq_lem_16387 aux_sym_1247 _ (h.mem τ hτ _)).2, (aux_eq_lem_16387 aux_sym_1247 _ (h.mem τ' hτ' _)).2, aux_eq_lem_9542] using h2
  split := fun j => by
    obtain ⟨Z, h1, h2⟩ := h.split j
    refine ⟨auxDef_13176 ℝ (α j) Z, fun γ => by rw [aux_eq_lem_2954, aux_sym_2938, aux_sym_2938, aux_eq_lem_3584, h1], ?_⟩
    rintro U hU _ ⟨τ, hτ, rfl⟩ a ha
    have h3 : auxDef_13176 ℝ (α j) _ ∈ U := h2 (U.comap ((LinearMap.mulRight ℝ (aux_sym_2041 ℝ (α j)⁻¹)).comp
      (LinearMap.mulLeft ℝ (aux_sym_2041 ℝ (α j))))) (fun γ x hx => by
        have := hU γ (auxDef_13176 ℝ (α j) x) hx
        rw [aux_eq_lem_2954, aux_sym_2938, aux_sym_2938, aux_eq_lem_3584] at this
        exact this) τ hτ (auxDef_13176 ℝ (α j)⁻¹ a) (by
        show auxDef_13176 ℝ (α j) _ ∈ U
        rwa [aux_eq_lem_9726])
    simpa only [aux_sym_192, (aux_eq_lem_16387 aux_sym_1247 _ (h.mem τ hτ _)).2, aux_eq_lem_9542, aux_eq_lem_8543, aux_eq_lem_9726] using h3

theorem eq_of_complex_lem_318 (f : complexDef_360 g → complexDef_360 g) (a : aux_sym_10005 g) (t : ℂ) : (a.map f).β t = f (a.β t) := rfl
theorem aux_eq_lem_11827 (α : Bool → aux_sym_5458 g) (τ : Bool → aux_sym_3628 g) (j : Bool) : aux_sym_192 α τ j = aux_sym_47 (α j).1 (τ j) := rfl

theorem of_dist_lem_6 {a : aux_sym_10005 g} {f₁ f₂ f₃ f₄ : complexDef_360 g → complexDef_360 g} (h : ((a.map f₁).map f₂).aux_decl_7)
    (he : ∀ t ∈ ball a.c a.R, f₂ (f₁ (a.β t)) = f₄ (f₃ (a.β t))) : AuxStruct17 ((a.map f₁).map f₂) ((a.map f₃).map f₄) :=
  of_dist_lem_4 h rfl rfl he

theorem aux_sym_3577 : auxDef_2115 := by
  intro aux_sym_4350 aux_sym_725 aux_sym_1247 aux_sym_6849 aux_sym_4865 aux_sym_2347 _ _ g
  refine ⟨fun c₀ G _ ρ 𝒯 A a τ₀ Y α h => ?_, fun α τ hτ => ⟨fun Y h => ?_, fun 𝔥 h =>
    (aux_exists_lem_244 aux_sym_1247 aux_sym_6849 α h).imp fun _ h => ⟨h.1, h.2.1⟩⟩⟩
  swap
  · have := aux_lem_23352 aux_sym_1247 aux_sym_6849 α⁻¹ h
    rwa [← aux_eq_lem_14188 aux_sym_1247 _ _ hτ, inv_mul_cancel, aux_eq_lem_16373 aux_sym_1247] at this
  obtain ⟨C, -, hE⟩ := aux_sym_2347 g
  obtain ⟨aux_sym_8407, aux_sym_6691, aux_sym_5404, aux_sym_9087, aux_sym_7089⟩ := h.base
  have h2 := h.two
  have han : ∀ δ : aux_sym_5458 g, AnalyticOnNhd ℂ (auxDef_2809 δ) (aux_sym_7103 g) := fun δ => ((aux_sym_725 g).2.2 δ).1
  have hmp : ∀ δ : aux_sym_5458 g, Set.MapsTo (auxDef_2809 δ) (aux_sym_7103 g) (aux_sym_7103 g) := fun δ v aux_sym_6589 => ((aux_sym_4350 g).2.2.2 δ v aux_sym_6589).2.1
  have hsy : ∀ τ ∈ 𝒯, ∀ t, τ false = sym (a.β t) → aux_sym_192 α τ false = sym ((a.map (auxDef_2809 (α false))).β t) :=
    fun τ hτ v aux_sym_6589 => by rw [eq_of_complex_lem_318, auxDef_2809, ← aux_sym_6589, (aux_sym_4350 g).1 _ (aux_eq_lem_16387 aux_sym_1247 _ (h.aux_sym_425.mem τ hτ _)).1, aux_eq_lem_11827]
  refine ⟨by linarith, aux_lem_7812 aux_sym_1247 h.aux_sym_425 α, h.gen, ⟨of_complex_lem_528 aux_sym_8407 (han _) (hmp _), aux_sym_6691,
    (Real.exp_le_exp.2 (by linarith)).trans aux_sym_5404, ⟨_, aux_sym_9087, rfl⟩, hsy _ aux_sym_9087 _ aux_sym_7089⟩, ?_, fun γ hγ j => ?_,
    fun m Q hQ hm hR => ?_⟩
  · obtain ⟨k, hk, hs⟩ := h.ch
    refine ⟨k + 1, by push_cast; linarith, fun γ hγ => ?_⟩
    refine (aux_sym_4865 _ _ AuxStruct17 (AuxStruct17 (g := g)) k 1 _ _ _).2.1 (of_complex_lem_943 (hs γ hγ) (han _) (hmp _))
      ((aux_sym_4865 _ _ AuxStruct17 (AuxStruct17 (g := g)) 0 0 _ _ a).2.2.2.1.1
        (of_dist_lem_6 (of_complex_lem_528 (of_complex_lem_528 aux_sym_8407 (han _) (hmp _)) (han _) (hmp _)) fun t ht => ?_))
    rw [← ((aux_sym_4350 g).2.2.2 _ _ (aux_sym_8407.2.2 ht)).2.2.2, ← ((aux_sym_4350 g).2.2.2 _ _ (aux_sym_8407.2.2 ht)).2.2.2, aux_eq_lem_2954,
      inv_mul_cancel_right]
  · have m1 := h.aux_sym_425.mem _ aux_sym_9087 j
    have aux_sym_1112 := (aux_eq_lem_16387 aux_sym_1247 (ρ j γ) m1).1
    have e1 : 1 ≤ Real.exp Y := Real.one_le_exp (by linarith)
    have e2 : Real.exp Y ≤ Real.exp (Y + 1) := Real.exp_le_exp.2 (by linarith)
    have h3 := (((hE _ m1).2.2.2 _ aux_sym_1112).2 _ e1 (h.eq γ hγ j)).2.1 _ e2
    have h4 := (((hE _ m1).2.2.2 _ aux_sym_1112).2 _ (e1.trans e2) h3).2.2.2.1 (α j)
    rwa [aux_eq_lem_11827, aux_eq_lem_2954, aux_eq_lem_15926 aux_sym_1247 _ _ m1]
  · obtain ⟨τ, hτ, h3, 𝔥, N, h4, h5, aux_sym_10106⟩ := h.aux_sym_6827 m Q hQ hm hR
    obtain ⟨h_step_36266, -, h7, h_step_21241⟩ := aux_exists_lem_244 aux_sym_1247 aux_sym_6849 (α false) h4
    have := Real.log_natCast_nonneg Q
    exact ⟨_, ⟨τ, hτ, rfl⟩, hsy τ hτ _ h3, h_step_36266, N, by rwa [aux_eq_lem_11827], h_step_21241 N h5,
      aux_sym_10106.trans (pow_le_pow_left₀ (by linarith) (by linarith) _)⟩

end aux_sym_9078.aux_sym_6091
