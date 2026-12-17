import Proofs.General.AuxLemmas941

noncomputable section

open Metric Set Topology

namespace aux_sym_5167.aux_sym_7962.aux_sym_279
open AuxNs5459 (AuxStruct22 aux_sym_1914)

section Points
variable {k K : Type} [Field k] [Field K] [Algebra k K] [Algebra k ℂ]

private def algHomSubalgebraComplexDef_3 {A R : Subalgebra k K} (h : A ≤ R) (φ : aux_sym_7939 R) : aux_sym_7939 A :=
  (show R →ₐ[k] ℂ from φ).comp (Subalgebra.inclusion h)

private lemma eq_of_subalgebra_lem_4 {A R : Subalgebra k K} (h : A ≤ R) (φ : aux_sym_7939 R) {s : K} (hs : s ∈ A) :
    (algHomSubalgebraComplexDef_3 h φ).val s = φ.val s := by
  simp only [aux_sym_7939.val, dite_eq_left hs, dite_eq_left (h hs)]
  rfl

private lemma aux_eq_lem_1755 {R : Subalgebra k K} (φ : aux_sym_7939 R) {s t : K} (hs : s ∈ R) (ht : t ∈ R) :
    φ.val (s * t) = φ.val s * φ.val t := by
  simp only [aux_sym_7939.val, dite_eq_left hs, dite_eq_left ht, dite_eq_left (R.mul_mem hs ht)]
  exact map_mul (show R →ₐ[k] ℂ from φ) ⟨s, hs⟩ ⟨t, ht⟩

private lemma aux_lem_319 {R : Subalgebra k K} (φ : aux_sym_7939 R) : φ.val (1 : K) = 1 := by
  simp only [aux_sym_7939.val, dite_eq_left R.one_mem]
  exact map_one (show R →ₐ[k] ℂ from φ)

end Points

variable {k K : Type} [Field k] [Field K] [Algebra k K] [Algebra k ℂ] {n d c : ℕ} {y : Fin (d + 2) → K}

private lemma mvpoly_dist_ne_zero_of_subalgebra_lem (connected : convexMeasureMvpolyDef) (space : mvpolySubalgebraComplexDef_3) (inverse : subalgebraComplexDef_2)
    (finite : continuousCompactDistDef) (extend : mvpolySubalgebraComplexDef_5) (projection : AuxNs318) (A : AuxStruct20 k y n)
    (R : Subalgebra k K) (U : aux_sym_2191 (aux_sym_7939 R) n) (aux_sym_5823 : A.auxDef_9412 c) (aux_sym_1605 : A.AuxNs1035 R)
    (aux_sym_2615 : DerivationStruct U A.auxDef_261 A.D) (b : Fin A.N) (B : ℝ) :
    ∃ (V : aux_sym_2191 (aux_sym_7939 R) n) (N : ℕ) (T : Fin N → AuxNs444 (aux_sym_7939 R) n), (∀ γ, (T γ).V = V) ∧
      (∀ γ, (∃ ζ ∈ (T γ).aux_sym_94, (T γ).ι ζ ∈ U.Ω) → (T γ).AuxNs6217 U ∧ A.AuxNs2932 b (T γ)) ∧
      (∃ γ, ∃ ζ ∈ (T γ).aux_sym_94, (T γ).ι ζ ∈ U.Ω) ∧
      (∀ x ∈ V.Ω, MvPolynomial.eval (V.p x) V.Δ ≠ 0) ∧
      ∀ x ∈ U.Ω, x ∈ V.Ω → (∀ i, ‖x.val (A.w i / A.σ b)‖ ≤ B) →
        ∃ γ, V.p x ∈ ball (T γ).c (T γ).r ∧ (T γ).ι (V.p x) = x := by
  have h_step_10155 : A.ring b ≤ R := Algebra.adjoin_le (by
    rintro _ ⟨i, rfl⟩
    show A.w i / A.σ b ∈ R
    rw [div_eq_mul_inv]
    exact R.mul_mem (aux_sym_1605.1 i) (aux_sym_1605.2.2 b).1)
  have : IsFractionRing (A.ring b) K := (aux_sym_5823.2 b).2.2.1
  have hFG : (A.ring b).FG := Subalgebra.fg_def.2 ⟨_, Set.finite_range _, rfl⟩
  have aux_sym_8993 : IsTranscendenceBasis k (A.z b) := (aux_sym_5823.2 b).2.1
  have h_step_19002 : ∀ i, A.z b i ∈ A.ring b := fun i => ((A.aux_sym_7565 b).2.mem i).1
  have hloc := inverse k K n (d + 2) y (A.ring b) (A.z b) (A.a b) hFG (A.aux_sym_7565 b) aux_sym_8993
  have : Nonempty (aux_sym_7939 R) := ⟨aux_sym_2615.aux_sym_645.2.nonempty.some⟩
  obtain ⟨H, e, hH, aux_sym_7728, he⟩ := extend k K n (A.ring b) R (A.z b) h_step_10155 aux_sym_2615.fg h_step_19002 aux_sym_8993
  obtain ⟨V, J, hch, h_step_38991, h_step_37990, h_step_30129⟩ := (projection k K n R U A.auxDef_261 (A.z b) A.D aux_sym_2615
    (fun i => h_step_10155 (h_step_19002 i)) (aux_sym_5823.2 b).1 (aux_sym_1605.2.2 b).2.2.1).2 H hH
  obtain ⟨x₀, hx₀⟩ := hch.2.1
  obtain ⟨h_step_13798, -⟩ := space k K (Fin A.M) (A.ring b) (fun i => A.w i / A.σ b) rfl
  set h_step_36782 := algHomSubalgebraComplexDef_3 h_step_10155 x₀
  set Q : Set (aux_sym_7939 (A.ring b)) :=
    aux_sym_7939.aux_sym_317 (fun i => A.w i / A.σ b) ⁻¹' univ.pi (fun _ => closedBall 0 B) ∪ {h_step_36782} with h_step_49587
  have hQ : IsCompact Q :=
    (h_step_13798.isCompact_preimage (isCompact_univ_pi fun _ => isCompact_closedBall 0 B)).union isCompact_singleton
  obtain ⟨M, cc, r, Φ, hΦ, h_step_36728⟩ := finite n _ (aux_sym_7939.aux_sym_317 (A.z b)) Q hloc hQ
  have h_step_14838 : ∀ φ ∈ V.Ω, φ ∈ U.Ω ∧ MvPolynomial.eval (φ.aux_sym_317 (A.z b)) V.Δ ≠ 0 := fun φ hφ => by
    rw [h_step_38991] at hφ
    exact hφ
  have aux_sym_9549 : ∀ ψ : aux_sym_7939 (A.ring b), MvPolynomial.eval (ψ.aux_sym_317 (A.z b)) H ≠ 0 →
      ∀ s ∈ A.ring b, (e ψ).val s = ψ.val s := fun ψ h => (he ψ h (e ψ)).1 rfl
  have aux_sym_7047 : ∀ ψ : aux_sym_7939 (A.ring b), MvPolynomial.eval (ψ.aux_sym_317 (A.z b)) H ≠ 0 →
      (e ψ).aux_sym_317 (A.z b) = ψ.aux_sym_317 (A.z b) := fun ψ h => funext fun i => aux_sym_9549 ψ h _ (h_step_19002 i)
  have hres : ∀ φ : aux_sym_7939 R, (algHomSubalgebraComplexDef_3 h_step_10155 φ).aux_sym_317 (A.z b) = φ.aux_sym_317 (A.z b) := fun φ =>
    funext fun i => eq_of_subalgebra_lem_4 h_step_10155 φ (h_step_19002 i)
  have huniq : ∀ φ ∈ V.Ω, e (algHomSubalgebraComplexDef_3 h_step_10155 φ) = φ := by
    intro φ hφ
    have h : MvPolynomial.eval ((algHomSubalgebraComplexDef_3 h_step_10155 φ).aux_sym_317 (A.z b)) H ≠ 0 := by
      rw [hres]
      exact h_step_37990 _ (h_step_14838 φ hφ).2
    exact ((he _ h φ).2 fun s hs => (eq_of_subalgebra_lem_4 h_step_10155 φ hs).symm).symm
  let T : Fin M → AuxNs444 (aux_sym_7939 R) n := fun γ => ⟨V, J, cc γ, r γ, e ∘ Φ γ⟩
  have h_step_25791 : ∀ γ, ∀ ζ ∈ (T γ).aux_sym_94, (Φ γ ζ).aux_sym_317 (A.z b) = ζ := fun γ ζ hζ =>
    (hΦ γ).2.2 ζ (ball_subset_closedBall hζ.1)
  have h_step_34536 : ∀ γ, ∀ ζ ∈ (T γ).aux_sym_94, MvPolynomial.eval ((Φ γ ζ).aux_sym_317 (A.z b)) H ≠ 0 := fun γ ζ hζ => by
    rw [h_step_25791 γ ζ hζ]
    exact h_step_37990 ζ hζ.2
  have h_step_45868 : ∀ γ, ∀ ζ ∈ (T γ).aux_sym_94, ((T γ).ι ζ).aux_sym_317 (A.z b) = ζ := fun γ ζ hζ => by
    show (e (Φ γ ζ)).aux_sym_317 (A.z b) = ζ
    rw [aux_sym_7047 _ (h_step_34536 γ ζ hζ), h_step_25791 γ ζ hζ]
  have hcont : ∀ γ, ContinuousOn (T γ).ι (T γ).aux_sym_94 := fun γ =>
    aux_sym_7728.comp ((hΦ γ).2.1.mono fun ζ hζ => ball_subset_closedBall hζ.1) fun ζ hζ => h_step_34536 γ ζ hζ
  have hopen : ∀ γ, IsOpen (T γ).aux_sym_94 := fun γ =>
    isOpen_ball.inter (isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const)
  have hpre : ∀ γ, IsPreconnected (T γ).aux_sym_94 := fun γ =>
    (connected n (ball (cc γ) (2 * r γ)) V.Δ isOpen_ball hch.1.1).2.2 (convex_ball _ _)
  have hdom : ∀ x ∈ V.Ω, ∀ γ, x.aux_sym_317 (A.z b) ∈ ball (cc γ) (r γ) → x.aux_sym_317 (A.z b) ∈ (T γ).aux_sym_94 :=
    fun x hx γ h => ⟨ball_subset_ball (by linarith [(hΦ γ).1]) h, (h_step_14838 x hx).2⟩
  refine ⟨V, M, T, fun _ => rfl, ?_, ?_, hch.1.2.1, ?_⟩
  · rintro γ ⟨h_step_10285, h_step_48321, hU⟩
    have hsub : (T γ).ι '' (T γ).aux_sym_94 ⊆ U.Ω :=
      ((hpre γ).image _ (hcont γ)).subset_isClopen aux_sym_2615.aux_sym_9227 ⟨_, ⟨h_step_10285, h_step_48321, rfl⟩, hU⟩
    refine ⟨⟨hch, (hΦ γ).1, hopen γ, hcont γ, fun ζ hζ => ?_⟩,
      ⟨h_step_30129, Φ γ, (hΦ γ).2.1, (hΦ γ).2.2, fun ζ hζ s hs => aux_sym_9549 _ (h_step_34536 γ ζ hζ) s hs⟩⟩
    have hV : (T γ).ι ζ ∈ V.Ω := by
      rw [h_step_38991]
      exact ⟨hsub ⟨ζ, hζ, rfl⟩, by rw [h_step_45868 γ ζ hζ]; exact hζ.2⟩
    exact ⟨hV, by rw [(h_step_30129 _ hV).1, h_step_45868 γ ζ hζ]⟩
  · obtain ⟨γ, hγ, h_step_7781⟩ := h_step_36728 h_step_36782 (Or.inr rfl)
    rw [hres] at hγ h_step_7781
    refine ⟨γ, _, hdom x₀ hx₀ γ hγ, ?_⟩
    show e (Φ γ (x₀.aux_sym_317 (A.z b))) ∈ U.Ω
    rw [h_step_7781, huniq x₀ hx₀]
    exact (h_step_14838 x₀ hx₀).1
  · intro x hx hxV hB
    have hψ : algHomSubalgebraComplexDef_3 h_step_10155 x ∈ Q := Or.inl fun i _ => by
      rw [mem_closedBall, dist_zero_right]
      show ‖(algHomSubalgebraComplexDef_3 h_step_10155 x).val (A.w i / A.σ b)‖ ≤ B
      rw [eq_of_subalgebra_lem_4 h_step_10155 x (Algebra.subset_adjoin ⟨i, rfl⟩)]
      exact hB i
    obtain ⟨γ, hγ, h_step_7781⟩ := h_step_36728 _ hψ
    rw [hres] at hγ h_step_7781
    rw [(h_step_30129 x hxV).1]
    refine ⟨γ, hγ, ?_⟩
    show e (Φ γ (x.aux_sym_317 (A.z b))) = x
    rw [h_step_7781, huniq x hxV]

theorem aux_lem_17163 : auxDef_10746 := by
  intro connected _ space inverse finite extend projection k K _ _ _ _ n d c y A R U _ _ _ aux_sym_5823 aux_sym_1605 aux_sym_2615
  have hbound : ∀ i, ∃ C : ℝ, ∀ φ : aux_sym_7939 R, ‖φ.val (A.w i)‖ ^ 2 ≤ C * aux_sym_1914 (φ.aux_sym_317 A.σ) := fun i =>
    aux_sym_2615.aux_sym_5639 (Fin A.N) A.σ (A.w i) (fun b' => aux_sym_1605.1 (A.s b')) (aux_sym_1605.1 i) (A.dom i).2
  choose C hC using hbound
  choose V N T hV h_step_52168 h_step_47818 hΔ hcov using fun b =>
    mvpoly_dist_ne_zero_of_subalgebra_lem connected space inverse finite extend projection A R U aux_sym_5823 aux_sym_1605 aux_sym_2615 b
      (Real.sqrt ((∑ i, |C i|) * A.N))
  classical
  let ι := {p : Σ b, Fin (N b) // ∃ ζ ∈ (T p.1 p.2).aux_sym_94, (T p.1 p.2).ι ζ ∈ U.Ω}
  let f := Fintype.equivFin ι
  refine ⟨Fintype.card ι, fun γ => (f.symm γ).1.1, fun γ => T (f.symm γ).1.1 (f.symm γ).1.2,
    ⟨fun γ => (h_step_52168 _ _ (f.symm γ).2).1, ?_⟩, fun γ => (h_step_52168 _ _ (f.symm γ).2).2⟩
  intro x hx aux_sym_3246
  have hxV : ∀ b, x ∈ (V b).Ω := by
    intro b
    obtain ⟨γ, hγ⟩ := h_step_47818 b
    have h := aux_sym_3246 (f ⟨⟨b, γ⟩, hγ⟩)
    rw [hV, Equiv.symm_apply_apply] at h
    exact h
  have : Nonempty (Fin A.N) := by
    obtain ⟨b, -⟩ := aux_sym_5823.1 ⊤ fun _ => trivial
    exact ⟨b⟩
  obtain ⟨b, -, hb⟩ :=
    Finset.exists_max_image Finset.univ (fun b => ‖x.val (A.σ b)‖) Finset.univ_nonempty
  have h_step_16227 : A.σ b ∈ R := aux_sym_1605.1 (A.s b)
  have h_step_20038 : A.σ b ≠ 0 := A.ne b
  have hσ : x.val (A.σ b) ≠ 0 := by
    intro h0
    have h1 := aux_eq_lem_1755 x h_step_16227 (aux_sym_1605.2.2 b).1
    rw [mul_inv_cancel₀ h_step_20038, aux_lem_319, h0, zero_mul] at h1
    exact one_ne_zero h1
  have hs : 0 < ‖x.val (A.σ b)‖ := norm_pos_iff.2 hσ
  have h_step_28292 : ∀ i, ‖x.val (A.w i / A.σ b)‖ ≤ Real.sqrt ((∑ i, |C i|) * A.N) := by
    intro i
    have hmul : x.val (A.w i / A.σ b) * x.val (A.σ b) = x.val (A.w i) := by
      have h_step_25227 : A.w i / A.σ b ∈ R := by
        rw [div_eq_mul_inv]
        exact R.mul_mem (aux_sym_1605.1 i) (aux_sym_1605.2.2 b).1
      rw [← aux_eq_lem_1755 x h_step_25227 h_step_16227,
        div_mul_cancel₀ _ h_step_20038]
    have h_step_36865 : aux_sym_1914 (x.aux_sym_317 A.σ) ≤ A.N * ‖x.val (A.σ b)‖ ^ 2 := by
      calc aux_sym_1914 (x.aux_sym_317 A.σ) = ∑ b', ‖x.val (A.σ b')‖ ^ 2 := rfl
        _ ≤ ∑ _b' : Fin A.N, ‖x.val (A.σ b)‖ ^ 2 :=
          Finset.sum_le_sum fun b' _ => pow_le_pow_left₀ (norm_nonneg _) (hb b' (Finset.mem_univ _)) 2
        _ = A.N * ‖x.val (A.σ b)‖ ^ 2 := by simp
    have h_step_38903 : |C i| ≤ ∑ j, |C j| := Finset.single_le_sum (fun j _ => abs_nonneg (C j)) (Finset.mem_univ i)
    have hwi : ‖x.val (A.w i)‖ ^ 2 ≤ (∑ j, |C j|) * A.N * ‖x.val (A.σ b)‖ ^ 2 :=
      calc ‖x.val (A.w i)‖ ^ 2 ≤ C i * aux_sym_1914 (x.aux_sym_317 A.σ) := hC i x
        _ ≤ |C i| * aux_sym_1914 (x.aux_sym_317 A.σ) := mul_le_mul_of_nonneg_right (le_abs_self _) (by unfold aux_sym_1914; positivity)
        _ ≤ |C i| * (A.N * ‖x.val (A.σ b)‖ ^ 2) := mul_le_mul_of_nonneg_left h_step_36865 (abs_nonneg _)
        _ ≤ (∑ j, |C j|) * (A.N * ‖x.val (A.σ b)‖ ^ 2) := mul_le_mul_of_nonneg_right h_step_38903 (by positivity)
        _ = (∑ j, |C j|) * A.N * ‖x.val (A.σ b)‖ ^ 2 := by ring
    apply Real.le_sqrt_of_sq_le
    rw [← hmul, norm_mul, mul_pow] at hwi
    exact le_of_mul_le_mul_right hwi (by positivity)
  obtain ⟨γ, h_step_3152, h_step_2655⟩ := hcov b x hx (hxV b) h_step_28292
  have hk : ∃ ζ ∈ (T b γ).aux_sym_94, (T b γ).ι ζ ∈ U.Ω := by
    refine ⟨(V b).p x, ⟨ball_subset_ball ?_ h_step_3152, ?_⟩, by rw [h_step_2655]; exact hx⟩
    · linarith [pos_of_mem_ball h_step_3152]
    · rw [hV]
      exact hΔ b x (hxV b)
  let p : ι := ⟨⟨b, γ⟩, hk⟩
  refine ⟨f p, ?_⟩
  show (T (f.symm (f p)).1.1 (f.symm (f p)).1.2).V.p x ∈
      ball (T (f.symm (f p)).1.1 (f.symm (f p)).1.2).c (T (f.symm (f p)).1.1 (f.symm (f p)).1.2).r ∧
    (T (f.symm (f p)).1.1 (f.symm (f p)).1.2).ι ((T (f.symm (f p)).1.1 (f.symm (f p)).1.2).V.p x) = x
  rw [Equiv.symm_apply_apply, hV]
  exact ⟨h_step_3152, h_step_2655⟩

end aux_sym_5167.aux_sym_7962.aux_sym_279
