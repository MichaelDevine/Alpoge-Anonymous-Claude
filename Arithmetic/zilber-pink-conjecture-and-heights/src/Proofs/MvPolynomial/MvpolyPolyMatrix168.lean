import Proofs.Scheme.SchemeNumberFieldMvpoly9
import Proofs.Matrix.MatrixComplexFilterDefs2

section
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace aux_sym_2832.aux_sym_5475
open Matrix Complex Filter Topology Metric aux_sym_9078 aux_sym_9078.aux_sym_5475
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
open AuxNs893 (AuxNs873 auxDef_7922)

def auxDef_4621 (aux_sym_6518 : ℕ) : Prop := ∀ g, AuxNs873 aux_sym_6518 g fun M => ∀ r (c₀ : aux_sym_3063 g r M), ∃ L, 0 < L ∧ M ∣ L ∧ ∃ 𝒞 : Set (AuxStruct68 g r M L c₀), 𝒞.Finite ∧
  ∀ v ∈ aux_sym_7695 g r, co M (sym v) c₀ ≠ 0 → ∃ X ∈ 𝒞, v ∈ X.U.Ω

end aux_sym_2832.aux_sym_5475
end
end

section
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace aux_sym_2832.aux_sym_5475
open Matrix Complex Filter Topology Metric aux_sym_9078 aux_sym_9078.aux_sym_5475
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
open AuxNs893 (AuxNs873 auxDef_7922)

theorem aux_lem_16584 {aux_sym_6518 : ℕ} :
    auxDef_13305 aux_sym_6518 → aux_sym_2832.aux_sym_10729 → aux_sym_7922 → complexDef_634 → auxDef_63 → complexDerivOptionDef → subalgebraComplexDerivDef_3 → auxDef_802 → aux_sym_6474 → detComplexDerivDef_10 → complexDef_612 → auxDef_9550 → auxDef_4621 aux_sym_6518 := by
  intro good _ aux_sym_9404 aux_sym_5948 aux_sym_4537 aux_sym_2578 h_step_2372 h_step_2821 aux_sym_10673 h_step_32721 aux_sym_3622 aux_sym_1794 g
  classical
  have h_step_21305 := fun M h1 h2 => good g M ⟨h1, h2⟩
  refine fun M ⟨hM, hd⟩ r c₀ => ⟨M * M, Nat.mul_pos hM hM, dvd_mul_right _ _, ?_⟩
  obtain ⟨c, 𝒯, hG⟩ := h_step_21305 M hM hd
  obtain ⟨c', h_step_53088, hG'⟩ := h_step_21305 (M * M) (Nat.mul_pos hM hM) (hd.mul_right M)
  have h_step_50112 : 2 ∣ M := (show 2 ∣ 4 by norm_num).trans hG.aux_sym_5190.2.1
  let up : aux_sym_3063 g r M → aux_sym_3063 g r (M * M) := fun k => (k.1, fun i => ⟨k.2 i * M, Nat.mul_lt_mul_of_pos_right (k.2 i).2 hM⟩)
  have aux_sym_10764 : ∀ T k, co (M * M) T (up k) = co M T k := fun T k => by
    have : ∀ n : ℕ, ((n * M : ℕ) : ℚ) / ((M * M : ℕ) : ℚ) = (n : ℚ) / M := fun n => by
      rw [Nat.cast_mul, Nat.cast_mul, mul_div_mul_right _ _ (Nat.cast_ne_zero.2 hM.ne')]
    simp only [co, up, this]
  obtain ⟨-, -, 𝓗, hH, -, -, aux_sym_8282, hpure⟩ := aux_sym_4537 g r
  let Ok : Finset (aux_sym_3063 g r (M * M)) × (aux_sym_6959 (g + r) → aux_sym_3063 g r M) × aux_sym_6119 g M × (Fin g → aux_sym_6119 g M) × (Fin r → aux_sym_6119 g M) →
      complexDef_360 (g + r) → Prop := fun i v => (aux_sym_6058 h_step_53088 i.1 ∧ up c₀ ∈ i.1 ∧ up (none, i.2.2.1) ∈ i.1) ∧
    sym v ∈ complexFinsetProdDef_5 (aux_sym_10858 g r) (co (M * M)) i.1 ∧ (aux_sym_3730 M i.2.2.1 i.2.2.2.1 i.2.2.2.2 v).det ≠ 0 ∧
      Function.Injective (fderiv ℂ (fun y p => F.aux_sym_138 (co M) c₀ (sym y) (i.2.1 p)) v)
  have key : ∀ i : {i // ∃ v, Ok i v}, ∃ X : AuxStruct68 g r M (M * M) c₀, ∀ v, Ok i.1 v → v ∈ X.U.Ω := by
    rintro ⟨⟨𝒰, f, θ, y, k⟩, v1, ⟨h_step_34892, hc₀, hθ⟩, hv1⟩
    obtain ⟨U, h_step_50177, hU, aux_sym_5944⟩ := (aux_sym_2578 g r _ c' h_step_53088 hG').2 𝒰 h_step_34892 _ hc₀
    obtain ⟨𝓜, aux_sym_3024, hinv, h_step_6903, hM'⟩ := h_step_2372 g r _ c' h_step_53088 hG' 𝒰 h_step_34892 _ hc₀ U h_step_50177 hU
    obtain ⟨hΓ, h_step_54887, hx⟩ := h_step_50177
    have hO : ∀ v, v ∈ U.Ω ↔ sym v ∈ complexFinsetProdDef_5 (aux_sym_10858 g r) (co (M * M)) 𝒰 := fun v => by rw [h_step_54887]; rfl
    have hxr : ∀ v j, U.x v (some (up j)) = F.aux_sym_138 (co M) c₀ (sym v) j := fun v j => by
      rw [hx]
      simp only [aux_sym_8103, Option.elim, F.aux_sym_138, aux_sym_10764]
    have aux_sym_8036 : ∀ v ∈ U.Ω, ∀ j, up j ∈ 𝒰 → co M (sym v) j ≠ 0 := fun v aux_sym_6589 j hj =>
      aux_sym_10764 _ _ ▸ Finset.prod_ne_zero_iff.1 ((hO v).1 aux_sym_6589).2 _ hj
    have h_step_54337 : ∀ v ∈ U.Ω, aux_sym_9136 M (aux_sym_358 (sym v)) θ ≠ 0 := fun v aux_sym_6589 => aux_eq_lem_8891 M _ θ ▸ aux_sym_8036 v aux_sym_6589 _ hθ
    obtain ⟨P, hP⟩ := aux_sym_5944 ⟨v1, (hO _).2 hv1.1⟩
    have h_step_455 := hM' P (fun p => up (f p)) hP ⟨v1, (hO _).2 hv1.1, by simpa only [hxr] using hv1.2.2⟩
    have h_step_20762 := hinv _ hθ
    simp only [aux_sym_10764] at h_step_20762
    obtain ⟨h_step_25479, -, n, hn, hw⟩ := aux_sym_10673 g r M _ c' h_step_53088 hG' hM h_step_50112 (by rw [sq]) θ y k
    obtain ⟨δ, hδ, h_step_19398, aux_sym_6035, hC⟩ := h_step_32721 _ _ U _ 𝓜 h_step_455 (aux_sym_3730 M θ y k) (fun v => (co M (sym v) (none, θ))⁻¹ ^ (2 * n)) n hn
      (fun a b => by
        refine Fin.addCases (fun b => ?_) (fun i => ?_) b
        · refine Fin.addCases (fun j => ?_) (fun j => ?_) a
          · have h1 := aux_sym_3024 _ ((hH _).1 (hpure _ ((aux_sym_5948 g fun i => ((y b i : ℕ) : ℚ) / M).2 j)))
            have h2 : ∀ v : complexDef_360 (g + r), sym (aux_sym_1184 (aux_sym_358 (sym v))) = aux_sym_358 (sym v) := fun v =>
              aux_eq_lem_13595 (by rw [aux_sym_358, transpose_submatrix, aux_eq_lem_10538])
            simp only [h2, Rat.cast_div, Rat.cast_natCast] at h1
            simp only [aux_sym_3730, of_apply, Fin.addCases_left, ← aux_eq_lem_8891, div_eq_mul_inv (aux_sym_10000 _ _ _)]
            exact 𝓜.mul_mem h1 h_step_20762
          · simp only [aux_sym_3730, of_apply, Fin.addCases_left, Fin.addCases_right]
            exact mem_of_complex_lem_184 _
        · simp only [aux_sym_3730, of_apply, Fin.addCases_right]
          exact h_step_455.aux_sym_1508 _ (𝓜.mul_mem (aux_sym_3024 _ ((hH _).1 (aux_sym_8282 M _))) h_step_20762) _)
      (𝓜.pow_mem h_step_20762 _) (fun γ hγ => by
        obtain ⟨ε, hε, hl⟩ := h_step_25479 γ (hΓ ▸ hγ)
        refine ⟨ε, hε, fun v aux_sym_6589 => ⟨hl v (hU.mem v aux_sym_6589) (h_step_54337 v aux_sym_6589), ?_⟩⟩
        have h5 := hw γ (hΓ ▸ hγ) v (hU.mem v aux_sym_6589)
        have aux_sym_10106 := U.aux_sym_8917 γ hγ v aux_sym_6589
        have h7 := h_step_54337 v aux_sym_6589
        simp only [aux_eq_lem_8891]
        rw [inv_pow, inv_pow, h5]
        field_simp)
    have h_step_6258 : ∀ v, Ok (𝒰, f, θ, y, k) v → v ∈ U.Ω ∧ δ v ≠ 0 := fun v h =>
      ⟨(hO _).2 h.2.1, aux_sym_6035 v ((hO _).2 h.2.1) h.2.2.1 (pow_ne_zero _ (inv_ne_zero (aux_sym_8036 v ((hO _).2 h.2.1) _ hθ)))
        (by simpa only [hxr] using h.2.2.2)⟩
    obtain ⟨h1, h2⟩ := h_step_6258 v1 ⟨⟨h_step_34892, hc₀, hθ⟩, hv1⟩
    obtain ⟨C, hCf, h_step_19205, h_step_41414, h_step_48981, h_step_38903⟩ := hC v1 h1 h2
    obtain ⟨n', U', C', ι, e1, e2, aux_sym_7858, aux_sym_755, aux_sym_6595, aux_sym_8197, h_step_33036, aux_sym_8291⟩ := aux_sym_3622 _ _ U v1 C δ (h_step_455.aux_sym_5420 δ hδ) h_step_41414
      (hCf ▸ (h_step_455.alg δ hδ h_step_19398).mono C.sub) fun γ hγ v aux_sym_6589 => ⟨h_step_19398 γ hγ v (C.sub aux_sym_6589), (h_step_38903 γ hγ).1 v aux_sym_6589⟩
    have hsub : U'.Ω ⊆ U.Ω := e2 ▸ C.sub
    have hnorm : ∀ v, ‖U.x v‖ ≤ ‖U'.x v‖ := fun v =>
      (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => h_step_33036 v j ▸ norm_le_pi_norm _ _
    have hcon : IsPreconnected U'.Ω := by rw [e2, h_step_41414]; exact (h_step_6903 δ hδ).2
    have aux_sym_3246 : C'.W = U'.Ω := aux_sym_7858.trans e2.symm
    obtain ⟨P', hP'⟩ := aux_sym_1794 _ _ U' C'.f hcon ⟨v1, C'.sub C'.mem, C'.aux_sym_7565 v1 C'.mem⟩ (aux_sym_3246 ▸ C'.aux_sym_9447)
    refine ⟨⟨n', U', v1, C', P', fun j => ι (some (up j)), ⟨e1 ▸ hU.aux_sym_5410, fun v aux_sym_6589 => hU.mem v (hsub aux_sym_6589), ?_,
      fun v aux_sym_6589 v' hv' h => e1 ▸ hU.sep v (hsub aux_sym_6589) v' (hsub hv') (funext fun j => by rw [← h_step_33036, ← h_step_33036, h]), hcon⟩,
      ⟨⟨aux_sym_3246, aux_sym_755.trans h_step_19205⟩, fun γ hγ => ?_, fun i j β hβ => ?_, fun a i j => (aux_sym_8291 a i j).imp fun _ h v _ => h v⟩, hP',
      e1.trans hΓ, fun v aux_sym_6589 => ⟨aux_sym_8036 v (hsub aux_sym_6589) _ hc₀, fun j => (h_step_33036 v _).trans (hxr v j)⟩,
      fun p => ⟨f p, by rw [aux_sym_8197, hCf]; rfl⟩⟩, fun v h => ?_⟩
    · obtain ⟨K, hK⟩ := hU.aux_sym_6938
      refine ⟨|K|, fun v aux_sym_6589 i j => (hK v (hsub aux_sym_6589) i j).trans ?_⟩
      have := norm_nonneg (U.x v)
      exact mul_le_mul (le_abs_self _) (Real.log_le_log (by positivity) (by linarith [hnorm v]))
        (Real.log_nonneg (by linarith)) (abs_nonneg _)
    · rw [aux_sym_6595]
      exact (h_step_38903 γ (e1 ▸ hγ)).2.imp fun ε h => ⟨h.1, fun v aux_sym_6589 => h.2 v (hsub aux_sym_6589)⟩
    · rw [aux_sym_6595]
      exact (h_step_6903 _ (h_step_48981 i j)).1 β ⟨hβ.1, fun u hu => hsub (hβ.2.1 hu),
        hβ.2.2.imp fun K hK u hu => (hnorm _).trans (hK u hu)⟩
    · show v ∈ U'.Ω
      rw [e2, h_step_41414]
      exact h_step_6258 v h
  choose X hX using key
  refine ⟨Set.range X, Set.finite_range X, fun v aux_sym_6589 h0 => ?_⟩
  obtain ⟨𝒰, h_step_34892, h𝒰⟩ := finset_iff_of_complex_lem ((aux_sym_9404 g r _ c' h_step_53088 hG').off _ aux_sym_6589)
  obtain ⟨f, hf⟩ := (aux_sym_2578 g r M c 𝒯 hG).1 c₀ v aux_sym_6589 h0
  choose k hk using ((aux_sym_9404 g r M c 𝒯 hG).off _ aux_sym_6589).2
  have h2 : sym (aux_sym_1184 (aux_sym_358 (sym v))) = aux_sym_358 (sym v) := aux_eq_lem_13595 aux_sym_6589.2.1
  obtain ⟨y, hy⟩ := (h_step_2821 g M hM h_step_50112).1 (aux_sym_1184 (aux_sym_358 (sym v))) (by show sym _ ∈ aux_sym_5808 g; rw [h2]; exact aux_sym_6589.2)
  rw [h2] at hy
  have h_step_6258 : Ok (𝒰, f, k none, y, fun i => k (some ⟨(i, i), le_rfl⟩)) v :=
    ⟨⟨h_step_34892, (h𝒰 _).2 (by rwa [aux_sym_10764]), (h𝒰 _).2 (by rw [aux_sym_10764]; exact hk none)⟩,
      ⟨aux_sym_6589, Finset.prod_ne_zero_iff.2 fun j hj => (h𝒰 j).1 hj⟩,
      (aux_sym_10673 g r M _ c' h_step_53088 hG' hM h_step_50112 (by rw [sq]) _ y _).2.1 v aux_sym_6589 (aux_eq_lem_8891 M _ _ ▸ hk none) (fun i => hk _) hy, hf⟩
  exact ⟨_, ⟨⟨_, v, h_step_6258⟩, rfl⟩, hX _ v h_step_6258⟩

end aux_sym_2832.aux_sym_5475
end
end

section
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace aux_sym_2832.aux_sym_5475
open Matrix Complex Filter Topology Metric aux_sym_9078 aux_sym_9078.aux_sym_5475
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
open AuxNs893 (AuxNs873 auxDef_7922)

theorem aux_lem_19134 {aux_sym_6518 : ℕ} :
    aux_sym_10678 → aux_sym_5841 → complexDef_286 → complexDef_340 → complexDerivDef_4 → aux_sym_10289 → aux_sym_9078.aux_sym_5475.aux_sym_10729 → complexDef_538 → complexSumDef_40 → auxDef_2417 → complexDef_459 → auxDef_4621 aux_sym_6518 → auxDef_11421 → complexDistDef_5 aux_sym_6518 := by
  intro n1 aux_sym_9878 aux_sym_4083 aux_sym_10570 aux_sym_4656 aux_sym_9923 aux_sym_8407 aux_sym_6995 aux_sym_8371 h_step_19404 germ atlas fin g
  classical
  have h_step_21305 := fun M h1 h2 => atlas g M ⟨h1, h2⟩
  refine fun M ⟨hM, hd⟩ r T c₀ ⟨aux_sym_5811, hs⟩ ⟨t1, aux_sym_799, aux_sym_8036⟩ h0 => ?_
  obtain ⟨L, -, -, 𝒞, -, hcov⟩ := h_step_21305 M hM hd r c₀
  have hz : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hsym : ∀ t ∈ ball (0 : ℂ) 1, sym (aux_sym_1184 (T t)) = T t := fun t ht => aux_eq_lem_13595 (hs t ht).1
  set α : ℂ → complexDef_360 (g + r) := fun t => aux_sym_1184 (T t) with hα
  have h_step_14397 : ∀ t ∈ ball (0 : ℂ) 1, sym (α t) ∈ aux_sym_10858 g r := fun t ht => by rw [hsym t ht]; exact hs t ht
  have han : AnalyticOnNhd ℂ α (ball 0 1) := fun t ht =>
    analyticAt_pi_iff.2 fun p => (aux_sym_5811 p.1).analyticOnNhd isOpen_ball t ht
  obtain ⟨Y, -, hY⟩ := hcov (α 0) (h_step_14397 0 hz) (by rw [hsym 0 hz]; exact h0 0 hz)
  let C : AuxNs4271 Y.U (α 0) := { Y.C with mem := Y.full.all.1 ▸ hY }
  have hF : aux_sym_142 Y.U C := ⟨Y.full.all, Y.full.sign, Y.full.aux_sym_939, Y.full.aux_sym_1184⟩
  obtain ⟨s, t, ρ, a, hP, hind⟩ := aux_sym_9878 _ _ Y.U α C (han 0 hz) fun h => by
    have := han.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const (convex_ball _ _).isPreconnected hz h aux_sym_799
    exact aux_sym_8036 (by rw [← hsym _ aux_sym_799, ← hsym _ hz]; exact congrArg sym this)
  obtain ⟨R⟩ := aux_sym_4083 _ _ s t Y.U _ C α ρ a hP
  obtain ⟨X⟩ := aux_sym_10570 _ _ s t Y.U _ C α ρ a hP R
  obtain ⟨hcan, aux_sym_6395, aux_sym_3753, h_step_16265, h_step_20501⟩ := aux_sym_9923 _ _ s t Y.U _ C α ρ a X
  have aux_sym_10106 := aux_sym_4656 _ _ s t Y.U _ C α ρ a hP X
  obtain ⟨aux_sym_8753, hu2, hsum, h_step_8297, hmem⟩ := aux_sym_8407 _ _ X.c a X.Δ X.D X.aux_sym_8474 hcan aux_sym_6395 aux_sym_3753 h_step_16265
  have hw0 : a aux_sym_8753 ∈ X.D := X.aux_sym_8474.maps hu2
  have hD : ∀ᶠ w in 𝓝 (a aux_sym_8753), w ∈ X.D := X.aux_sym_8474.fld_1737.mem_nhds hw0
  have hΔ : ∀ᶠ u in 𝓝 aux_sym_8753, u ∈ X.Δ := X.aux_sym_8474.isOpen.mem_nhds hu2
  have hG : C.G = C.aux_sym_5986 := funext fun v => by simp [AuxNs4271.G, hF.all.2]
  have hc : (fun w => 1 * X.aux_sym_7426 w * (C.aux_sym_5986 (X.s w))⁻¹) = X.c := funext fun w => by
    rw [Matrix.one_mul, ← hG]; rfl
  have hg0 : matrixDef_329 ℂ X.aux_sym_7426 {a aux_sym_8753} := fun i j w hw => by
    rw [Set.mem_singleton_iff.1 hw]; exact X.aux_sym_8735 i j _ hw0
  have aux_sym_6589 : ∀ i : t, ev (sym (α aux_sym_8753)) (aux_sym_165 X.c (.inr i) (a aux_sym_8753)) = 0 := fun i => by
    have hz := (aux_sym_10106 _ hw0).2.2 (Pi.single (.inr i) 1) (fun k => by simp)
    rw [h_step_20501 _ hw0 _ hz.2, ← (X.val aux_sym_8753 hu2).1]
    exact aux_sym_6995 _ _ X.aux_sym_7426 X.σ _ _ hg0 (X.complex_fld_6 _ hw0) (hD.mono fun w hw => (aux_sym_10106 w hw).2.1) (X.aux_sym_1312 _ hw0).2.1 hz.1
  obtain ⟨E, hE, aux_sym_398⟩ := aux_sym_8371 _ s t (sym (α aux_sym_8753)) (fun i => aux_sym_165 X.c i (a aux_sym_8753))
    (fun i => deriv (fun t => a t i) aux_sym_8753) aux_sym_6589 hsum (X.aux_sym_8472 aux_sym_8753 hu2)
  have hdn : AuxNs534 X.c (a aux_sym_8753) := by
    rintro ψ hψ ⟨D', hD', P, hP0, hP1⟩ aux_sym_5181
    obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1 (hψ.eventually_analyticAt.and hD')
    have aux_sym_7163 := (X.aux_sym_8474.aux_sym_5420 aux_sym_8753 hu2).continuousAt.tendsto
    have h1 : ∀ᶠ u in 𝓝 aux_sym_8753, DifferentiableAt ℂ (fun u => ψ (a u)) u ∧ fderiv ℂ (fun u => ψ (a u)) u = 0 := by
      filter_upwards [hΔ, aux_sym_7163.eventually aux_sym_5181, aux_sym_7163.eventually hψ.eventually_analyticAt] with u hu hk h_step_23711
      have hau := (X.aux_sym_8474.aux_sym_5420 u hu).differentiableAt
      refine ⟨h_step_23711.differentiableAt.comp u hau, ?_⟩
      rw [fderiv_fun_comp u h_step_23711.differentiableAt hau]
      ext1
      refine hk (fderiv ℂ a u 1) ?_
      rw [← deriv_eq_lem_19 (fun i j => (hcan i j _ (X.aux_sym_8474.maps hu)).differentiableAt) hau,
        eq_of_nhds_lem_7 (Filter.mem_of_superset (X.aux_sym_8474.isOpen.mem_nhds hu) aux_sym_3753), eq_zero_of_matrix_lem_41]
    obtain ⟨η, hη, h2⟩ := Metric.eventually_nhds_iff_ball.1 h1
    have h3 : ∀ᶠ u in 𝓝 aux_sym_8753, ψ (a u) - ψ (a aux_sym_8753) = 0 := Filter.mem_of_superset (ball_mem_nhds _ hη) fun u hu =>
      sub_eq_zero.2 (isOpen_ball.is_const_of_fderiv_eq_zero (𝕜 := ℂ) (convex_ball _ _).isPreconnected
        (fun y hy => (h2 y hy).1.differentiableWithinAt) (fun y hy => (h2 y hy).2) hu (mem_ball_self hη))
    have h4 := (n1 _).1 (ball (a aux_sym_8753) ε) (fun w => ψ w - ψ (a aux_sym_8753)) a aux_sym_8753 isOpen_ball (convex_ball _ _).isPreconnected
      (fun w hw => (hb w hw).1.sub analyticAt_const)
      ⟨P.comp (Polynomial.X + Polynomial.C (MvPolynomial.C (ψ (a aux_sym_8753)))),
        Polynomial.comp_X_add_C_ne_zero_iff.2 hP0, fun w hw => by
          simpa [aux_sym_7206, Polynomial.map_comp, Polynomial.eval_comp] using hP1 w (hb w hw).2⟩
      (X.aux_sym_8474.ind aux_sym_8753 hu2) ((aux_sym_7163.eventually (ball_mem_nhds _ hε)).and h3)
    exact Filter.mem_of_superset (ball_mem_nhds _ hε) fun w hw => sub_eq_zero.1 (h4 w hw)
  have aux_sym_9899 := fin g r _ _ Y.U _ C X.Q X.D (a aux_sym_8753) X.s X.aux_sym_7426 1 Y.mu hF
    ⟨⟨X.aux_sym_8474.fld_1737, X.aux_sym_8474.conv, hw0⟩, ⟨X.aux_sym_6307, X.aux_sym_8735⟩, fun w hw => ⟨⟨(X.aux_sym_2835 w hw).1, C.sub (X.aux_sym_1312 w hw).1, fun j => by
      have := (X.aux_sym_2835 w hw).2 j
      rw [← (aux_sym_10106 w hw).1] at this
      exact this⟩, (X.aux_sym_1312 w hw).2.1⟩, by rw [Matrix.one_mul, X.aux_sym_5600 aux_sym_8753 hu2, ← hG]; exact (X.val aux_sym_8753 hu2).2.2⟩
  simp only [hc] at aux_sym_9899
  obtain ⟨S, Γ, 𝔩, 𝔫, -, hn, h_step_6366, h_step_23904⟩ := aux_sym_9899 hdn h_step_8297 hmem
  rw [X.aux_sym_5600 aux_sym_8753 hu2] at h_step_23904
  have hB : ∀ u ∈ X.Δ, sym (α u) ∈ (fun p : aux_sym_953 (g + r) (s ⊕ t) (aux_sym_8611 (g + r) × aux_sym_8611 (g + r)) => sym p.2.1) '' S :=
    fun u hu => ⟨_, h_step_6366 _ (X.aux_sym_8474.maps hu), congrArg sym (X.aux_sym_5600 u hu)⟩
  obtain ⟨h_step_28412, hsub, -⟩ := hn.aux_sym_9307 _ (hB aux_sym_8753 hu2)
  have g1 := (germ g r 𝔩 (sym (α aux_sym_8753))).2 α (ball 0 ρ) (convex_ball _ _).isPreconnected hP.complex_dist_fld_2
    (fun u hu => Y.mu.mem _ (C.sub (hP.mem hu))) aux_sym_8753 (X.sub hu2) (hΔ.mono fun u hu => hsub (hB u hu))
  have g2 := (germ g r 𝔩 (sym (α aux_sym_8753))).2 α (ball 0 1) (convex_ball _ _).isPreconnected han h_step_14397 0 hz
    (Filter.mem_of_superset (ball_mem_nhds _ hP.pos) g1)
  obtain ⟨aux_sym_5336, aux_sym_5555, aux_sym_3657⟩ := (h_step_19404 g r 𝔩 _ h_step_28412).2.1 _ (g2 0 hz)
  rw [hsym 0 hz] at aux_sym_5336 aux_sym_5555 aux_sym_3657
  refine ⟨𝔩, aux_sym_5336, fun u hu => by rw [aux_sym_5555, ← hsym u hu]; exact g2 u hu, fun a' b ha hb => ?_⟩
  choose f hf using Y.cf
  have h_step_5858 : mvpolyComplexEventuallyDef_8 0 fun u (i : s) => Sum.elim (α u) (fun p => F.aux_sym_138 (co M) c₀ (T u) (f p)) i.1 := fun P hP' => by
    refine hind P ?_
    filter_upwards [hP', ball_mem_nhds _ hP.pos, ball_mem_nhds (0 : ℂ) one_pos] with u h1 h2 h3
    have : (fun p => Y.U.x (α u) (C.f p)) = fun p => F.aux_sym_138 (co M) c₀ (T u) (f p) := funext fun p => by
      rw [show C.f p = Y.ι (f p) from hf p, (Y.rat _ (C.sub (hP.mem h2))).2, hsym u h3]
    rw [this]
    exact h1
  have h1 := card_le_of_complex_dist_lem s _ h_step_5858 (s.filter fun i => i.isLeft) (Finset.filter_subset _ _) a' _ ha (by
    rintro (p | p) hp
    · exact ⟨p.1, fun u _ => rfl⟩
    · simp at hp)
  have h2 := card_le_of_complex_dist_lem s _ h_step_5858 (s.filter fun i => ¬ i.isLeft) (Finset.filter_subset _ _) b _ hb (by
    rintro (p | p) hp
    · simp at hp
    · exact ⟨f p, fun u _ => rfl⟩)
  have h4 := Finset.card_filter_add_card_filter_not (s := s) fun i => i.isLeft
  have h5 := h_step_23904 E aux_sym_398
  rw [Fintype.card_coe] at hE
  omega

end aux_sym_2832.aux_sym_5475
end
end

section
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace aux_sym_2832.aux_sym_5475
open Matrix Complex Filter Topology Metric aux_sym_9078 aux_sym_9078.aux_sym_5475
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
open AuxNs893 (AuxNs873 auxDef_7922)

theorem aux_lem_11188 {aux_sym_6518 : ℕ} :
    auxDef_13305 aux_sym_6518 → finrankComplexIInfDef → aux_sym_7922 → aux_sym_5538 → complexAnalyticDef_5 → mvpolyIdealComplexDef_47 → complexDerivOptionDef → auxDef_692 → mvpolyIdealSubgroupDef → mvpolyComplexDef_3 → auxDef_2834 → complexSumDef_44 aux_sym_6518 := by
  intro good h_step_37193 aux_sym_9404 cl aux_sym_4079 aux_sym_2362 aux_sym_2578 root aux_sym_6376 h_step_54559 least g
  have h_step_21305 := fun M h1 h2 => good g M ⟨h1, h2⟩
  refine fun M ⟨hM, hd⟩ r W hW => ?_
  obtain ⟨c, 𝒯, hG⟩ := h_step_21305 M hM hd
  have hB := aux_sym_9404 g r M c 𝒯 hG
  have hWs : ∀ T ∈ W, T ∈ aux_sym_10858 g r := fun T h => by
    obtain ⟨_, -, rfl⟩ := hW.1
    exact h.1
  obtain ⟨T1, aux_sym_9572⟩ := hW.2.1
  obtain ⟨𝒰, h_step_34892, h𝒰⟩ := finset_iff_of_complex_lem (hB.off T1 (hWs _ aux_sym_9572))
  obtain ⟨c₀, hc₀⟩ := h_step_34892.2 none
  obtain ⟨U, ⟨hΓ, h_step_54887, hx⟩, hU, -⟩ := (aux_sym_2578 g r M c 𝒯 hG).2 𝒰 h_step_34892 _ hc₀
  obtain ⟨hhom, hprime⟩ := aux_sym_2362 _ _ (aux_sym_10858 g r) (co M) 𝒰 _ hc₀
  obtain ⟨𝔭, -, h_step_13091⟩ := (h_step_37193 g r).2.1
  obtain ⟨P, hP, aux_sym_5944, hiff⟩ := hprime (fun x hx0 hrel => by
    have := (cl g r M c 𝒯 hG 𝔭 T1 (h_step_13091 T1 (hWs _ aux_sym_9572)).1).2.2.2 x (of_complex_finset_lem h_step_34892 hx0)
    rw [(h_step_13091 T1 (hWs _ aux_sym_9572)).2.1] at this
    exact this hrel) W hW ⟨T1, aux_sym_9572, hWs _ aux_sym_9572, Finset.prod_ne_zero_iff.2 fun k hk => (h𝒰 k).1 hk⟩
  have h_step_48792 : ∀ T ∈ complexFinsetProdDef_5 (aux_sym_10858 g r) (co M) 𝒰, aux_sym_1184 T ∈ U.Ω ∧ U.x (aux_sym_1184 T) = aux_sym_8103 (co M) (none, c₀) 𝒰 T := fun T h => by
    rw [h_step_54887, hx, Set.mem_preimage]
    simp only [aux_eq_lem_13595 h.1.1]
    exact ⟨h, trivial⟩
  obtain ⟨n, i, Q, S, Γ, hle, hcov, hconn, hS, h_step_19489⟩ := aux_sym_6376 _ _ U P hP fun z hz => by
    obtain ⟨T, hT, rfl⟩ := aux_sym_5944 hz
    exact ⟨_, (h_step_48792 T hT).1, (h_step_48792 T hT).2⟩
  have h_step_17338 : ∀ p ∈ S, p.2.1 ∈ U.Ω := fun p hp => (hS p hp).1.2.1
  have hO : ∀ p ∈ S, sym p.2.1 ∈ complexFinsetProdDef_5 (aux_sym_10858 g r) (co M) 𝒰 := fun p hp => by
    have := h_step_17338 p hp
    rwa [h_step_54887] at this
  have hxp : ∀ v, U.x v = aux_sym_8103 (co M) (none, c₀) 𝒰 (sym v) := fun v => by rw [hx]
  obtain ⟨𝔩, 𝔫, hn⟩ := h_step_54559 g r _ _ Q.h S Γ ⟨hcov, hconn, fun γ hγ => (hU.aux_sym_5410 γ (hle hγ)).1,
    fun p hp => hU.mem _ (h_step_17338 p hp), fun β hβ => hU.lift (root _ _ _ _ U Q S β (fun p hp => (hS p hp).1) hβ).1⟩
  obtain ⟨Φ, hΦ, h_step_6692⟩ := hhom (MvPolynomial.rename i Q.h)
  simp only [MvPolynomial.eval_rename] at h_step_6692
  have h_step_41714 : ∀ p ∈ S, sym p.2.1 ∈ W := fun p hp => (hiff _ (hO p hp)).1 (hxp _ ▸ (hS p hp).2.1)
  refine ⟨(fun p => sym p.2.1) '' S, Φ, 𝔩, ?_, hΦ, ?_, fun T hT h0 => ?_,
    fun T hT => ⟨(hn.aux_sym_9307 T hT).1, (hn.aux_sym_9307 T hT).2.1, least g r _ Γ 𝔩 𝔫 hn T hT⟩, fun A hA => ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact h_step_41714 p hp
  · obtain ⟨p, hp⟩ := hconn.nonempty
    exact ⟨_, h_step_41714 p hp, (h_step_6692 _ (hO p hp).1).2 ⟨hO p hp, by rw [← hxp, (hS p hp).2.2]; exact (hcov.mem p hp).1⟩⟩
  · obtain ⟨h3, h4⟩ := (h_step_6692 _ (hWs T hT)).1 h0
    obtain ⟨p, hp, hpx⟩ := h_step_19489 _ ((hiff _ h3).2 hT) h4
    obtain ⟨γ, hγ, hh⟩ := hU.sep _ (h_step_17338 p hp) _ (h_step_48792 T h3).1 (hpx.trans (h_step_48792 T h3).2.symm)
    refine ⟨γ, hΓ ▸ hγ, _, ⟨p, hp, rfl⟩, ?_⟩
    rw [← ((aux_sym_4079 _ _).2 γ (U.aux_sym_8917 γ hγ _ (h_step_17338 p hp))).2.1, ← hh, aux_eq_lem_13595 (hWs T hT).1]
  · obtain ⟨k, t, γ, h1, h2⟩ := hn.span A hA
    exact ⟨k, t, γ, fun j => ⟨hΓ ▸ hle (h1 j), (hn.aux_sym_940 _ (h1 j)).2.1⟩, h2⟩

end aux_sym_2832.aux_sym_5475
end
end

section
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace aux_sym_2832.aux_sym_5475
open Matrix Complex Filter Topology Metric aux_sym_9078 aux_sym_9078.aux_sym_5475
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
open AuxNs893 (AuxNs873 auxDef_7922)

theorem aux_lem_23208 {aux_sym_6518 : ℕ} (r : AuxNs5479) (e : Ext) (go : auxDef_13305 aux_sym_6518) : complexDistDef_5 aux_sym_6518 ∧ complexSumDef_44 aux_sym_6518 :=
  have aux_sym_5724 : complexDef_17 := r.aux_sym_5724
  have aux_sym_2683 : mvpolyIdealComplexDef_47 := r.aux_sym_2683
  have aux_sym_8470 : auxDef_63 := r.aux_sym_8470 e.aux_sym_9446 e.fld_704
  have aux_sym_1198 : convexComplexDef := r.aux_sym_1198
  have aux_sym_8203 : complexDerivOptionDef := r.aux_sym_8203 e.hL2 e.fld_164 e.fld_558 e.aux_sym_8447 e.fld_1691 e.fld_2553 e.aux_sym_9596 e.aux_sym_7773 aux_sym_1198 aux_sym_2683 aux_sym_8470
  have aux_sym_2663 : auxDef_692 := r.aux_sym_2663
  have aux_sym_4320 : mvpolySubgroupComplexDef_21 := r.aux_sym_4320 e.fld_2553 e.fld_1353
  have aux_sym_796 : auxDef_4220 := r.aux_sym_796 e.fld_2787
  have aux_sym_6172 : mvpolySubgroupComplexDef_11 := r.aux_sym_6172 e.fld_2553 e.fld_2787 aux_sym_4320 aux_sym_796
  have aux_sym_8486 : complexDerivDef_11 := r.aux_sym_8486 e.fld_844 e.aux_sym_9013 e.aux_sym_10307 e.fld_2248 e.aux_sym_2568 e.aux_sym_4641 e.aux_sym_9959 aux_sym_2663 aux_sym_6172
  have aux_sym_6820 : complexOptionDef_9 := r.aux_sym_6820
  have aux_sym_8222 : auxDef_9550 := r.aux_sym_8222 e.aux_sym_2373 e.aux_sym_10307 e.aux_sym_4641
  have aux_sym_10447 : complexDef_390 := aux_lem_17930 e.aux_sym_9596 e.aux_sym_6804 aux_sym_5724 aux_sym_2683 aux_sym_8470 aux_sym_8203 aux_sym_8486 aux_sym_6820 aux_sym_8222
  have aux_sym_5839 : auxDef_3621 := r.aux_sym_5839 e.aux_sym_8118 e.aux_sym_3777
  have aux_sym_5517 : complexDef_459 := r.aux_sym_5517 e.aux_sym_9446 e.aux_sym_9118 e.aux_sym_8447 aux_sym_5839
  have aux_sym_1007 : normDef_12 := r.aux_sym_1007 e.fld_1932 e.hJ2 e.fld_2553
  have aux_sym_2942 : complexNormDef_22 := r.aux_sym_2942 e.hJ1 e.hJ2 e.aux_sym_9446 e.fld_696
  have aux_sym_4455 : auxDef_10099 := r.aux_sym_4455 e.fld_558 aux_sym_2942
  have aux_sym_609 : subalgebraComplexDerivDef_3 := r.aux_sym_609 e.fld_704 aux_sym_1198 aux_sym_8470 aux_sym_1007 aux_sym_4455 aux_sym_8486
  have aux_sym_8273 : auxDef_802 := r.aux_sym_8273 e.aux_sym_5275 e.aux_sym_4777 e.aux_sym_682 e.aux_sym_7013
  have aux_sym_6324 : aux_sym_6474 := r.aux_sym_6324 e.hL2 e.fld_164 e.fld_558 e.fld_2553 e.fld_2855 e.fld_704 e.aux_sym_9596 aux_sym_8470 aux_sym_8273
  have h_step_5972 : detComplexDerivDef_10 := aux_lem_6087 e.fld_2553 e.fld_2855 e.aux_sym_6804
  have aux_sym_10100 : complexDef_612 := r.aux_sym_10100 e.aux_sym_6804 aux_sym_6820
  have h_step_38610 := aux_lem_16584 go e.fld_704 e.aux_sym_9596 e.aux_sym_721 aux_sym_8470 aux_sym_8203 aux_sym_609 aux_sym_8273 aux_sym_6324 h_step_5972 aux_sym_10100 aux_sym_8222
  have aux_sym_1953 : mvpolyComplexDef_6 := r.aux_sym_1953
  have aux_sym_8532 : aux_sym_10866 := r.aux_sym_8532 e.aux_sym_8118 e.hJ1 e.aux_sym_9446 e.aux_sym_10873
  have hHT : aux_sym_6091 := r.hHT e.aux_sym_9446
  have aux_sym_9441 : mvpolySubmoduleSubgroupDef := r.aux_sym_9441 aux_sym_8532 hHT e.aux_sym_2065
  have aux_sym_10134 : auxDef_1119 := r.aux_sym_10134 e.fld_150 aux_sym_8532 hHT e.fld_903 aux_sym_9441
  have aux_sym_9619 : mvpolySubgroupComplexDef_19 := r.aux_sym_9619 e.hJ1 e.aux_sym_9446 e.aux_sym_6234 e.aux_sym_5044 e.fld_1314
  have aux_sym_9736 : auxDef_11598 := r.aux_sym_9736
  have aux_sym_1221 : mvpolyComplexDef_17 := r.aux_sym_1221 e.hL2 e.fld_164 e.fld_558 e.fld_2553 aux_sym_2942 aux_sym_5839 aux_sym_9736
  have aux_sym_1885 : auxDef_380 := r.aux_sym_1885 aux_sym_8532 hHT
  have aux_sym_8274 : aux_sym_10454 := r.aux_sym_8274 e.aux_sym_9118
  have aux_sym_10652 : aux_sym_8373 := r.aux_sym_10652 e.aux_sym_8118 e.aux_sym_3777 e.aux_sym_9446 e.fld_351 e.aux_sym_2065 aux_sym_8274
  have aux_sym_8201 : auxDef_8634 := r.aux_sym_8201 hHT aux_sym_1885 aux_sym_10652
  have aux_sym_6679 : aux_sym_3376 := r.aux_sym_6679
  have aux_sym_5546 : submoduleLinearMapDef_7 := r.aux_sym_5546
  have aux_sym_3257 : auxDef_5882 := r.aux_sym_3257 e.hJ1 aux_sym_2942
  have aux_sym_802 : mvpolySubgroupComplexDef_22 := r.aux_sym_802 e.aux_sym_9870 e.aux_sym_9118 e.hK2 aux_sym_4320
  have aux_sym_2352 : aux_sym_6415 := r.aux_sym_2352 e.aux_sym_8118
  have aux_sym_950 : linearMapDef_88 := r.aux_sym_950 aux_sym_8532 hHT aux_sym_10652
  have aux_sym_8156 : auxDef_11283 := r.aux_sym_8156 e.aux_sym_8118 e.hJ1 e.aux_sym_9446 e.aux_sym_10873 aux_sym_802 aux_sym_2352 aux_sym_8274 aux_sym_950
  have aux_sym_8237 : aux_sym_9716 := r.aux_sym_8237
  have hD0 : aux_sym_1531 := r.hD0 aux_sym_8237 aux_sym_8201 aux_sym_5546 aux_sym_3257 aux_sym_8156
  have aux_sym_1991 : submoduleDef_74 := r.aux_sym_1991 aux_sym_8274 aux_sym_10134
  have aux_sym_6200 : aux_sym_4170 := r.aux_sym_6200 aux_sym_8201 aux_sym_6679 aux_sym_5546 aux_sym_3257 aux_sym_8156 hD0 aux_sym_1991
  have aux_sym_4534 : complexDerivDef_32 := r.aux_sym_4534 e.fld_696
  have aux_sym_1117 : linearMapDef_68 := r.aux_sym_1117 e.hJ1 aux_sym_10134 aux_sym_950
  have aux_sym_8933 : auxDef_12978 := r.aux_sym_8933 e.aux_sym_8118 e.hJ1 e.aux_sym_9446 aux_sym_2942 aux_sym_802 aux_sym_4534 aux_sym_8274 aux_sym_10134 aux_sym_1117
  have aux_sym_4620 : aux_sym_10278 := r.aux_sym_4620 aux_sym_8201 aux_sym_10134 aux_sym_6679 aux_sym_3257 aux_sym_8933
  have aux_sym_3451 : submoduleSumDef_3 := r.aux_sym_3451 aux_sym_8237
  have aux_sym_9051 : auxDef_13858 := r.aux_sym_9051 aux_sym_8237 aux_sym_3451
  have aux_sym_1695 : auxDef_5261 := r.aux_sym_1695 e.aux_sym_1008 e.fld_164 aux_sym_8237 aux_sym_9051
  have h_step_24776 : mvpolyComplexDef_3 := aux_lem_11098 e.hL2 e.aux_sym_9280 e.aux_sym_1008 e.fld_164 e.fld_558 e.aux_sym_8447 e.fld_664 e.fld_2166 e.fld_2553 e.fld_2564 e.fld_1314 aux_sym_10134 aux_sym_9619 aux_sym_1221 aux_sym_6200 aux_sym_4620 aux_sym_1695
  have aux_sym_3397 : auxDef_10392 := r.aux_sym_3397 e.hL2 e.aux_sym_9456 e.aux_sym_9280 e.fld e.fld_164 e.fld_558
  have aux_sym_9342 : mvpolyMatrixDetDef_18 := r.aux_sym_9342 e.aux_sym_8118 e.aux_sym_6804 e.aux_sym_9118 aux_sym_6172
  have aux_sym_2546 : subgroupComplexDef_9 := r.aux_sym_2546 e.aux_sym_7299 e.aux_sym_3885 e.fld_164
  have aux_sym_4190 : submoduleComplexEventuallyDef := r.aux_sym_4190 e.aux_sym_8118 e.aux_sym_3777 e.aux_sym_1008
  have aux_sym_4192 : auxDef_11408 := r.aux_sym_4192 e.aux_sym_9303 e.aux_sym_3885
  have aux_sym_7697 : complexDef_16 := r.aux_sym_7697 e.aux_sym_7299 e.aux_sym_3885
  have aux_sym_4587 : auxDef_12923 := r.aux_sym_4587 e.aux_sym_1008 e.aux_sym_8447 e.fld_2166 aux_sym_4192 aux_sym_7697
  have aux_sym_3565 : auxDef_6280 := r.aux_sym_3565 e.aux_sym_1008 e.fld_164 e.aux_sym_8447 e.fld_664 aux_sym_4587
  have h_step_55378 : auxDef_11421 := aux_lem_1766 e.aux_sym_8118 e.fld_2248 e.fld_753 e.aux_sym_4104 e.fld_1162 aux_sym_1953 aux_sym_2663 h_step_24776 aux_sym_3397 aux_sym_9342 aux_sym_2546 aux_sym_4190 aux_sym_3565
  have aux_sym_3832 := aux_lem_19134 e.hN1 e.aux_sym_5204 e.fld_737 e.fld_1511 e.fld_1242 e.aux_sym_8366 e.fld_2708 e.aux_sym_3225 e.aux_sym_7324 e.fld_256 aux_sym_5517 h_step_38610 h_step_55378
  have h_step_42449 : mvpolyIdealSubgroupDef := aux_lem_19376 e.fld_844 e.aux_sym_9013 e.fld_2248 e.fld_753 e.aux_sym_9118 e.aux_sym_2568 e.aux_sym_9959 e.aux_sym_6735
  have aux_sym_790 : auxDef_2834 := r.aux_sym_790 e.hL2 e.aux_sym_7299 e.aux_sym_9280 e.aux_sym_1008 e.fld_164 e.aux_sym_8447 e.fld_664 e.fld_2166
  have aux_sym_5454 := aux_lem_11188 go e.fld_1691 e.aux_sym_9596 e.aux_sym_7773 e.fld_2553 aux_sym_2683 aux_sym_8203 aux_sym_2663 h_step_42449 h_step_24776 aux_sym_790
  ⟨aux_sym_3832, aux_sym_5454⟩

end aux_sym_2832.aux_sym_5475
end
end

