import Mathlib
import Proofs.Matrix.MatrixDetLinearMap13
import Proofs.MvPolynomial.MvpolyMatrixIdeal20
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace aux_sym_9078.aux_sym_5475
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem AuxNs1017.congr {E d : Type} {D : Set E} {a : E → d → ℂ} {φ ψ : E → ℂ} (h : AuxNs1017 D a φ)
    (hD : ∀ w ∈ D, φ w = ψ w) : AuxNs1017 D a ψ := h.imp fun _ hP => ⟨hP.1, fun w hw => hD w hw ▸ hP.2 w hw⟩

theorem AuxNs1017.aux_decl_284 {E d : Type} {D D' : Set E} {a : E → d → ℂ} {φ : E → ℂ} (h : AuxNs1017 D a φ) (hD : D' ⊆ D) :
    AuxNs1017 D' a φ := h.imp fun _ hP => ⟨hP.1, fun w hw => hP.2 w (hD hw)⟩

theorem aux_lem_23286 : auxDef_1366 := by
  intro a2 _ n0 aux_sym_5948 aux_sym_520 aux_sym_3185 aux_sym_8362 g M 𝒯 hL c₀ T hT U ⟨hΓ, h_step_54887, hx⟩ f
  obtain ⟨𝓗, hH, aux_sym_8282, aux_sym_2511⟩ := aux_sym_520 g
  have h_step_7003 : ∀ c, (fun v => aux_sym_9136 M (sym v) c) ∈ 𝓗 := fun c => (hH _).2 (aux_sym_5948 g _).1
  set θ : complexDef_360 g → ℂ := fun v => aux_sym_9136 M (sym v) c₀ with hθ
  have hmem : ∀ v, v ∈ U.Ω ↔ v ∈ aux_sym_7103 g ∧ θ v ≠ 0 ∧ aux_sym_4076 M T (sym v) ≠ 0 := fun v => by rw [h_step_54887]; rfl
  have h_step_38512 : ∀ k, θ ^ k ∈ 𝓗 := fun k => 𝓗.pow_mem (h_step_7003 c₀) k
  let 𝓜 : Subalgebra ℂ (complexDef_360 g → ℂ) :=
    { carrier := {φ | ∃ (k : ℕ) (F : complexDef_360 g → ℂ), F ∈ 𝓗 ∧ ∀ v ∈ U.Ω, φ v * θ v ^ k = F v}
      mul_mem' := by
        rintro φ ψ ⟨k, F, hF, h⟩ ⟨k', F', hF', h'⟩
        refine ⟨k + k', F * F', 𝓗.mul_mem hF hF', fun v aux_sym_6589 => ?_⟩
        simp only [Pi.mul_apply, ← h v aux_sym_6589, ← h' v aux_sym_6589]
        ring
      add_mem' := by
        rintro φ ψ ⟨k, F, hF, h⟩ ⟨k', F', hF', h'⟩
        refine ⟨k + k', F * θ ^ k' + F' * θ ^ k, 𝓗.add_mem (𝓗.mul_mem hF (h_step_38512 _)) (𝓗.mul_mem hF' (h_step_38512 _)),
          fun v aux_sym_6589 => ?_⟩
        simp only [Pi.mul_apply, Pi.add_apply, Pi.pow_apply, ← h v aux_sym_6589, ← h' v aux_sym_6589]
        ring
      algebraMap_mem' := fun c => ⟨0, _, 𝓗.algebraMap_mem c, fun v _ => by simp⟩ }
  have h_step_41834 : ∀ F ∈ 𝓗, ∀ v ∈ U.Ω, AnalyticAt ℂ F v := fun F hF v aux_sym_6589 => ((hH F).1 hF).1 v ((hmem v).1 aux_sym_6589).1
  have han : ∀ φ ∈ 𝓜, AnalyticOnNhd ℂ φ U.Ω := by
    rintro φ ⟨k, F, hF, h⟩ v aux_sym_6589
    refine ((h_step_41834 F hF v aux_sym_6589).div (h_step_41834 _ (h_step_38512 k) v aux_sym_6589) (pow_ne_zero k ((hmem v).1 aux_sym_6589).2.1)).congr ?_
    filter_upwards [U.isOpen.mem_nhds aux_sym_6589] with y hy
    rw [Pi.div_apply, ← h y hy, Pi.pow_apply, mul_div_cancel_right₀ _ (pow_ne_zero k ((hmem y).1 hy).2.1)]
  have hx' : (fun v p => U.x v (some (f p))) = fun v p => aux_sym_177 M c₀ (sym v) (f p) := by rw [hx]; rfl
  have h4 : ∀ b u, ComplexNormStruct2 M b u → AuxNs1017 U.Ω (fun v p => U.x v (some (f p))) fun v => u (sym v) / θ v ^ b :=
    fun b u hu => hx' ▸ (aux_sym_3185 g M 𝒯 hL b u c₀ f hu).aux_decl_284 fun v aux_sym_6589 => ⟨((hmem v).1 aux_sym_6589).1, ((hmem v).1 aux_sym_6589).2.1⟩
  obtain ⟨-, -, h_step_35653, hiv, -⟩ := n0 _ _ U.Ω fun v p => U.x v (some (f p))
  have hnone : AuxNs1017 U.Ω (fun v p => U.x v (some (f p))) fun v => θ v ^ 4 ^ g / aux_sym_4076 M T (sym v) := by
    refine (hiv _ (h4 _ _ (aux_sym_8362 g M 𝒯 hL T hT 0 1 ((hH _).1 𝓗.one_mem) fun _ _ _ _ _ _ _ => by simp))
      fun v aux_sym_6589 => ?_).congr fun v _ => by simp
    simpa using ⟨((hmem v).1 aux_sym_6589).2.2, ((hmem v).1 aux_sym_6589).2.1⟩
  refine ⟨𝓜, ⟨han, ?_, fun p => ⟨⟨0, _, aux_sym_8282 p, fun v _ => by simp⟩, 1, _, h_step_7003 (f p), fun v aux_sym_6589 => ?_⟩, ?_, ?_⟩,
    fun F hF => ⟨0, F, (hH F).2 hF, fun v _ => by simp⟩, 1, 1, 𝓗.one_mem, fun v aux_sym_6589 => ?_⟩
  · intro φ hφ z
    obtain ⟨k, F, hF, h⟩ := id hφ
    refine ⟨k + k, _, 𝓗.sub_mem (𝓗.mul_mem (aux_sym_2511 F hF z) (h_step_38512 k)) (𝓗.mul_mem hF (aux_sym_2511 _ (h_step_38512 k) z)), fun v aux_sym_6589 => ?_⟩
    have h1 : F =ᶠ[𝓝 v] φ * θ ^ k := Filter.mem_of_superset (U.isOpen.mem_nhds aux_sym_6589) fun y hy => (h y hy).symm
    simp only [Pi.sub_apply, Pi.mul_apply]
    rw [h1.fderiv_eq, fderiv_mul (han φ hφ v aux_sym_6589).differentiableAt (h_step_41834 _ (h_step_38512 k) v aux_sym_6589).differentiableAt, ← h v aux_sym_6589]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, Pi.pow_apply]
    ring
  · rw [hx, pow_one]
    exact div_mul_cancel₀ _ ((hmem v).1 aux_sym_6589).2.1
  · rintro φ ⟨k, F, hF, h⟩ hinv
    have h5 := aux_sym_8362 g M 𝒯 hL T hT (k + 1) (θ * F) ((hH _).1 (𝓗.mul_mem (h_step_7003 c₀) hF)) fun γ hγ v aux_sym_6589 s hs hχ => by
      have h1 : θ (auxDef_2809 γ v) = s * θ v := congrFun hs c₀
      by_cases h0 : θ v = 0
      · simp [h1, h0]
      · have hv' : v ∈ U.Ω := (hmem v).2 ⟨aux_sym_6589, h0, hχ⟩
        simp only [Pi.mul_apply]
        rw [← h v hv', ← h _ (U.aux_sym_940 γ (hΓ ▸ hγ) v hv').1, hinv γ (hΓ ▸ hγ) v hv', h1]
        ring
    refine (h_step_35653 _ _ (h4 _ _ h5) hnone).2.congr fun v aux_sym_6589 => ?_
    obtain ⟨-, h1, h2⟩ := (hmem v).1 aux_sym_6589
    simp only [aux_eq_lem_569, Pi.mul_apply, ← h v aux_sym_6589]
    field_simp
    ring
  · rintro (_ | c)
    · exact hnone.congr fun v _ => by rw [hx]; rfl
    · refine (h4 1 _ ((a2 g M 𝒯 hL).2.2.2.2.2.2.2 1 (MvPolynomial.X c) (MvPolynomial.isHomogeneous_X ℂ c))).congr
        fun v _ => ?_
      rw [hx, MvPolynomial.eval_X, pow_one]
      rfl
  · rw [pow_one]
    exact inv_mul_cancel₀ ((hmem v).1 aux_sym_6589).2.1

theorem mvpoly_aeval_eq_of_poly_lem_2 {d κ : Type} (F : κ → Polynomial (MvPolynomial d ℂ)) (R : MvPolynomial κ ℂ) (w : d → ℂ) (y : ℂ) :
    aux_sym_7206 (MvPolynomial.aeval F R) w y = MvPolynomial.eval (fun k => aux_sym_7206 (F k) w y) R := by
  unfold aux_sym_7206
  induction R using MvPolynomial.induction_on with
  | C a => simp [Polynomial.algebraMap_apply]
  | add p q hp hq => simp only [map_add, Polynomial.map_add, Polynomial.eval_add, hp, hq]
  | mul_X p k hp =>
    simp only [map_mul, Polynomial.map_mul, Polynomial.eval_mul, hp, MvPolynomial.aeval_X, MvPolynomial.eval_X]

theorem aux_lem_20053 : auxDef_9747 := by
  intro a2 a7 full g M 𝒯 hL b u c₀ f hu
  by_cases aux_sym_8036 : ∃ v, v ∈ aux_sym_7103 g
  swap
  · exact ⟨1, one_ne_zero, fun v aux_sym_6589 => absurd ⟨v, aux_sym_6589.1⟩ aux_sym_8036⟩
  obtain ⟨v0, aux_sym_10642⟩ := aux_sym_8036
  obtain ⟨𝔩, h_step_28412, hws, h_step_23904⟩ := full g _ aux_sym_10642
  have h_step_7003 : ∀ c, ComplexNormStruct2 M 1 fun τ : aux_sym_3628 g => aux_sym_9136 M τ c := fun c => by
    simpa using (a2 g M 𝒯 hL).2.2.2.2.2.2.2 1 (MvPolynomial.X c) (MvPolynomial.isHomogeneous_X ℂ c)
  let b' : Option (Option (aux_sym_6959 g)) → ℕ := fun k => k.elim 1 fun k => k.elim b fun _ => 1
  let u' : Option (Option (aux_sym_6959 g)) → aux_sym_3628 g → ℂ :=
    fun k => k.elim (fun τ => aux_sym_9136 M τ c₀) fun k => k.elim u fun p τ => aux_sym_9136 M τ (f p)
  obtain ⟨e⟩ : Nonempty (Fin (aux_sym_5355 𝔩 (sym v0) + 1 + 1) ↪ Option (Option (aux_sym_6959 g))) :=
    Function.Embedding.nonempty_of_card_le (by simp only [Fintype.card_fin, Fintype.card_option]; omega)
  obtain ⟨R, hR, h_step_17180⟩ := (a7 g M 𝒯 hL 𝔩 _ h_step_28412 _ b' u' (by
    rintro (_ | _ | p)
    exacts [h_step_7003 _, hu, h_step_7003 _])).2 (MvPolynomial.X ∘ e)
  rw [hws, ← MvPolynomial.rename_eq_aeval] at h_step_17180
  have hR' : MvPolynomial.rename e R * MvPolynomial.X none ≠ 0 := mul_ne_zero
    (fun h => hR (MvPolynomial.rename_injective e e.injective (by rw [h, map_zero]))) (MvPolynomial.X_ne_zero _)
  obtain ⟨y, hy⟩ : ∃ y, MvPolynomial.eval y (MvPolynomial.rename e R * MvPolynomial.X none) ≠ 0 := by
    by_contra h
    exact hR' (MvPolynomial.funext fun y => (not_not.1 (not_exists.1 h y)).trans (map_zero _).symm)
  rw [map_mul, MvPolynomial.eval_X, mul_ne_zero_iff] at hy
  obtain ⟨hy, ht⟩ := hy
  let F : Option (Option (aux_sym_6959 g)) → Polynomial (MvPolynomial (aux_sym_6959 g) ℂ) := fun k =>
    k.elim (Polynomial.C (MvPolynomial.C (y none))) fun k =>
      k.elim (Polynomial.C (MvPolynomial.C (y none ^ b)) * Polynomial.X) fun p =>
        Polynomial.C (MvPolynomial.C (y none) * MvPolynomial.X p)
  refine ⟨MvPolynomial.aeval F (MvPolynomial.rename e R), fun h => hy ?_, fun v aux_sym_6589 => ?_⟩
  · have := mvpoly_aeval_eq_of_poly_lem_2 F (MvPolynomial.rename e R) (fun p => y (some (some p)) / y none) (y (some none) / y none ^ b)
    rw [h] at this
    have h2 : (fun k => aux_sym_7206 (F k) (fun p => y (some (some p)) / y none) (y (some none) / y none ^ b)) = y := by
      funext k
      rcases k with _ | _ | p <;> simp [F, aux_sym_7206] <;> field_simp
    rw [h2] at this
    rw [← this]
    simp [aux_sym_7206]
  · rw [mvpoly_aeval_eq_of_poly_lem_2]
    have h0 := aux_sym_6589.2
    refine h_step_17180 _ ⟨y none / aux_sym_9136 M (sym v) c₀, div_ne_zero ht h0, sym v, aux_sym_6589.1, ?_⟩
    rintro (_ | _ | p) <;> simp [F, aux_sym_7206, b', u', aux_sym_177, div_pow] <;> field_simp

theorem aux_lem_31080 : auxDef_7386 := by
  intro fill f2 g m _ U n P i h S Γ hP hind halg hΓ hcov ⟨p0, hp0⟩ hS z hz h0
  obtain ⟨hnorm, h_step_32633⟩ := f2 m n P i hP hind halg
  have hloc : ∀ aux_sym_6643, MvPolynomial.eval aux_sym_6643 h ≠ 0 → ∃ r > 0, ∃ 𝓑 : Set ((Fin n → ℂ) → m → ℂ), 𝓑.Finite ∧
      (∀ φ ∈ 𝓑, AnalyticOnNhd ℂ φ (ball aux_sym_6643 r) ∧
        ∀ w ∈ ball aux_sym_6643 r, φ w ∈ (fun p : aux_sym_953 g (Fin n) Empty => U.x p.2.1) '' S ∧ φ w ∘ i = w) ∧
      ∀ y ∈ (fun p : aux_sym_953 g (Fin n) Empty => U.x p.2.1) '' S, y ∘ i ∈ ball aux_sym_6643 r → ∃ φ ∈ 𝓑, φ (y ∘ i) = y := by
    intro aux_sym_6643 hw0
    obtain ⟨r, hr, 𝓑, hfin, hB, hc⟩ := hcov.loc aux_sym_6643 hw0
    refine ⟨r, hr, (fun σ w => U.x (σ w).1) '' 𝓑, hfin.image _, ?_, ?_⟩
    · rintro _ ⟨σ, hσ, rfl⟩
      obtain ⟨h1, h2⟩ := hB σ hσ
      exact ⟨fun w hw => AnalyticAt.comp (f := fun y => (σ y).1) (U.aux_sym_5420 _ (hS _ (h2 w hw)).1)
        (analyticAt_fst.comp (h1 w hw)), fun w hw => ⟨⟨_, h2 w hw, rfl⟩, (hS _ (h2 w hw)).2.2⟩⟩
    · rintro _ ⟨p, hp, rfl⟩ hy
      simp only [(hS p hp).2.2] at hy ⊢
      obtain ⟨γ, hγ, σ, hσ, h1⟩ := hc p hp hy
      refine ⟨_, ⟨σ, hσ, rfl⟩, ?_⟩
      rw [h1]
      exact (U.aux_sym_940 γ (hΓ hγ) _ (hS _ ((hB σ hσ).2 _ hy)).1).2.symm
  set A := (fun p : aux_sym_953 g (Fin n) Empty => U.x p.2.1) '' S with hA
  have h_step_7981 : ∀ y ∈ A, y ∈ MvPolynomial.zeroLocus ℂ P := by
    rintro _ ⟨p, hp, rfl⟩
    exact (hS p hp).2.1
  have hci : Continuous fun y : m → ℂ => y ∘ i := continuous_pi fun k => continuous_apply (i k)
  refine fill m P (MvPolynomial.rename i h) n A hP (le_antisymm (fun f hf => ?_) fun f hf y hy => h_step_7981 y hy f hf)
    h_step_32633 (fun x hx hh => ?_) (fun x hx hh => ?_) z hz (by rwa [MvPolynomial.eval_rename])
  · by_contra hf'
    obtain ⟨R, hR, h_step_12408⟩ := hnorm f hf'
    obtain ⟨r, hr, 𝓑, -, hB, hc⟩ := hloc p0.1 (hcov.mem p0 hp0).1
    obtain ⟨φ, hφ, -⟩ := hc _ ⟨p0, hp0, rfl⟩ (by simp only [(hS p0 hp0).2.2]; exact mem_ball_self hr)
    have := (AnalyticOnNhd.eval_mvPolynomial R).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ (Set.mem_univ p0.1) (Filter.mem_of_superset (ball_mem_nhds _ hr) fun w hw => by
        obtain ⟨h1, h2⟩ := (hB φ hφ).2 w hw
        have := h_step_12408 _ (h_step_7981 _ h1) (hf _ h1)
        rwa [h2] at this)
    exact hR (MvPolynomial.funext fun w => by simpa using this (Set.mem_univ w))
  · rw [MvPolynomial.eval_rename] at hh
    obtain ⟨r, hr, 𝓑, hfin, hB, hc⟩ := hloc _ hh
    by_contra hxA
    have h1 : ∀ᶠ y in 𝓝 x, ∀ φ ∈ 𝓑, φ (y ∘ i) - y ≠ 0 := (eventually_all_finite hfin).2 fun φ hφ =>
      ((ContinuousAt.comp (f := fun y : m → ℂ => y ∘ i) ((hB φ hφ).1 _ (mem_ball_self hr)).continuousAt
        hci.continuousAt).sub continuousAt_id).eventually_ne fun h2 =>
          hxA (by
            have h3 : φ (x ∘ i) = x := sub_eq_zero.1 h2
            exact h3 ▸ ((hB φ hφ).2 _ (mem_ball_self hr)).1)
    obtain ⟨y, hy, h2, h3⟩ := ((mem_closure_iff_frequently.1 hx).and_eventually
      (h1.and (hci.continuousAt.eventually (ball_mem_nhds _ hr)))).exists
    obtain ⟨φ, hφ, h4⟩ := hc y hy h3
    exact h2 φ hφ (sub_eq_zero.2 h4)
  · rw [MvPolynomial.eval_rename] at hh
    obtain ⟨r, hr, 𝓑, -, hB, hc⟩ := hloc _ hh
    obtain ⟨φ, hφ, h1⟩ := hc x hx (mem_ball_self hr)
    have hb : ∀ w ∈ ball (0 : Fin n → ℂ) r, x ∘ i + w ∈ ball (x ∘ i) r := fun w hw => by simpa using hw
    have hd : ∀ w ∈ ball (0 : Fin n → ℂ) r, DifferentiableAt ℂ (fun w => φ (x ∘ i + w)) w := fun w hw =>
      ((hB φ hφ).1 _ (hb w hw)).differentiableAt.comp w (by fun_prop)
    refine ⟨fun w => φ (x ∘ i + w), r, hr, by simpa using h1, fun w hw => (hd w hw).differentiableWithinAt, ?_,
      fun w hw => ((hB φ hφ).2 _ (hb w hw)).1⟩
    have h2 : ∀ a k, fderiv ℂ (fun w => φ (x ∘ i + w)) 0 a (i k) = a k := fun a k => by
      have h3 := hasFDerivAt_pi'.1 (hd 0 (mem_ball_self hr)).hasFDerivAt (i k)
      have h4 : HasFDerivAt (fun w : Fin n → ℂ => φ (x ∘ i + w) (i k))
          (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) k) 0 :=
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) k).hasFDerivAt.const_add (x (i k))).congr_of_eventuallyEq
          (Filter.mem_of_superset (ball_mem_nhds _ hr) fun w hw => congrFun ((hB φ hφ).2 _ (hb w hw)).2 k)
      exact congrArg (fun L => L a) (h3.unique h4)
    intro a a' aux_sym_9233
    funext k
    rw [← h2 a k, aux_sym_9233, h2]

end aux_sym_9078.aux_sym_5475
