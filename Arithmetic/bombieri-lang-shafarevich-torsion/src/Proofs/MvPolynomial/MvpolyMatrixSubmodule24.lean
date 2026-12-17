import Proofs.MvPolynomial.MvpolyMatrixDet28
import Proofs.MvPolynomial.MvpolyMatrixSubmoduleEq10

noncomputable section

open MvPolynomial Filter Topology Metric UniformSpace
open Matrix hiding vec
open scoped InnerProductSpace
open aux_sym_4033 aux_sym_4033.aux_sym_8701

namespace aux_sym_7646.aux_sym_8701
open AuxNs6189

theorem aux_lem_31196 : AuxStruct87 → matrixLinearMapComplexDef_27 → auxDef_13213 := by
  intro w tg n N d a J _ θ ha hθ
  have of := w.aux_sym_1772
  have hg := w.C1
  have aux_sym_6786 := w.aux_sym_6164
  have aux_sym_2124 := w.aux_sym_9640
  have tg := fun k => tg n N d a J θ ha hθ k
  obtain ⟨m, 𝒢, Z, Y, ε, Γ, π, Ω, K, h⟩ := hθ
  have h := fun {k : ℕ} {U : Set (E k)} {G} (F : aux_sym_7646.aux_decl_738 n d a 0 U G) t (ht : t ∈ U) => h (G t) (by
    obtain ⟨Z', ε', p⟩ := w.aux_sym_9015 n N _ d a 0 J _ _ F t ht
    obtain ⟨e, γ, -, c⟩ := F.canonical
    obtain ⟨Γ', q, -⟩ := w.aux_sym_6754 n N d a e J _ Z' ε' (γ t) ha p (c t ht)
    exact ⟨Z', ε', Γ', p, q⟩)
  have pj : ∀ {k : ℕ} {U : Set (E k)} {G}, aux_sym_7646.aux_decl_738 n d a 0 U G → ∀ t ∈ U, AuxNs244 d (G t) (Z (G t)) (ε (G t)) :=
    fun F t ht => (h F t ht).1
  have up := fun {k : ℕ} {U : Set (E k)} {G} (F : aux_sym_7646.aux_decl_738 n d a 0 U G) t (ht : t ∈ U) =>
    (w.aux_sym_10278 n a _ _ _ _ _ (h F t ht).2.1).2.2.2.2.1
  have key : ∀ {k : ℕ} {U : Set (E k)} {G}, aux_sym_7646.aux_decl_738 n d a 0 U G → ∀ t ∈ U, ∀ v, ∃ μ, auxDef_6963 d (G t) (aux_sym_2737 d G t v) (ε (G t)) μ ∧
      auxDef_9328 (μ ∘ π (G t)) ∧ ∃ β : Fin (K (G t)).aux_sym_332 → Completion (K (G t)).S, (K (G t)).P.AuxNs564 β ∧
        ‖aux_sym_5344 d θ G t v‖ = (√((K (G t)).aux_sym_332 : ℝ))⁻¹ * ‖aux_sym_317 (auxDef_10385 β ((K (G t)).aux_sym_1211 (μ ∘ π (G t))))‖ := fun {k U G} F t ht v => by
    obtain ⟨μ, hμ⟩ := (aux_sym_2124.2 n N k d a 0 J U G (fun t => Z (G t)) (fun t => ε (G t)) F (pj F) t ht v).1
    obtain ⟨β, ι, f, e⟩ := (h F t ht).2.2 _ rfl
    refine ⟨μ, hμ, (up F t ht μ).1 ((aux_sym_2124.1 n N d J _ _ _ _ (pj F t ht)).2.2 μ hμ).1, β, f, ?_⟩
    rw [aux_sym_5344, e _ μ hμ, norm_smul, ι.norm_map, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  refine ⟨4 / ((n : ℝ) + 1) ^ 2, by positivity, fun k U G F v w s hs => ?_, fun k U G F y hy p v => ?_,
    fun k U G G' g F F' g1 g2 y hy v => ?_, ?_⟩
  · obtain ⟨r, O, θ', 𝓗, o, H, e⟩ := tg k U G F s hs
    exact ((continuousAt_const.mul (((hg _ n r O θ' 𝓗 H).2 s o).1 v w)).congr
      (eventually_of_mem (H.isOpen.mem_nhds o) fun t ht => (e t ht v w).symm)).continuousWithinAt
  · obtain ⟨r, O, θ', 𝓗, o, H, e⟩ := tg k U G F y hy
    have e1 : ∀ t ∈ O, aux_sym_10069 d θ G t = (r : ℝ)⁻¹ ^ k * matrixDetComplexDef_69 fun i => aux_sym_317 (θ' t (Pi.single i 1)) := fun t ht => aux_sym_1573 fun i j => e t ht _ _
    have aux_sym_5420 : AnalyticAt ℂ (fun s : ℂ => y + s • v) 0 := analyticAt_const.add (analyticAt_id.smul analyticAt_const)
    have e2 : deriv (fun s : ℂ => y + s • v) 0 = v := (((hasDerivAt_id (0 : ℂ)).smul_const v).const_add y).deriv.trans (one_smul _ _)
    have aux_sym_7858 : y + (0 : ℂ) • v = y := by rw [zero_smul, add_zero]
    rw [e1 y o] at p
    have p1 := (mul_pos_iff.1 p).resolve_right fun u => u.1.not_ge (by positivity)
    have := aux_sym_6786 _ n r O θ' 𝓗 H k (fun s : ℂ => y + s • v) (fun i _ => Pi.single i 1) 0 aux_sym_5420
    simp only [e2, aux_sym_7858] at this
    rw [aux_sym_1914 (e y o v v)]
    refine aux_decl_213 ((this o (fun _ => analyticAt_const) p1.2).2 ?_) p1.1
      ((aux_sym_5420.continuousAt.eventually (H.isOpen.mem_nhds (show y + (0 : ℂ) • v ∈ O by rwa [aux_sym_7858]))).mono fun t ht => e1 _ ht)
    rw [pi_eq_sum_univ' v, map_sum]
    exact Submodule.sum_mem _ fun i _ => by
      rw [map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · obtain ⟨μ, v1, -, β, f, e⟩ := key F y hy v
    obtain ⟨μ', v1', k', β', f', e'⟩ := key F' y hy v
    obtain ⟨Φ, μ₀, aux_sym_8407, aux_sym_6691, aux_sym_5404, aux_sym_9087⟩ := w.AuxNs3741 n N k d a 0 J U G (fun t => Z (G t)) (fun t => ε (G t)) F (pj F) G' g y v _ _ μ μ'
      F' g1 g2 hy (pj F' y hy) v1 v1'
    have aux_sym_3836 := (h F y hy).2.1
    have h_step_34110 := (h F' y hy).2.1
    obtain ⟨Ψ, hΨ⟩ := w.aux_sym_6529 n a _ _ _ _ _ aux_sym_3836 _ _ _ _ _ Φ h_step_34110 ((w.aux_sym_9815 n a _ _ _ _ Φ h_step_34110.aux_sym_3187 aux_sym_3836.aux_sym_3187).1 aux_sym_8407)
    obtain ⟨l1, aux_sym_1247, aux_sym_2187⟩ := w.aux_sym_7188 n a _ _ _ _ _ aux_sym_3836 _ _ _ _ _ Φ Ψ h_step_34110 hΨ
    have aux_sym_2187 := aux_sym_2187 μ μ₀ aux_sym_5404
    have aux_sym_9087 : auxDef_2403 (μ₀ ∘ π (G' y) - μ' ∘ π (G' y)) := (up F' y hy (μ₀ - μ')).2.1 aux_sym_9087
    obtain ⟨c1, c2⟩ := w.AuxNs2517 n _ 𝒢 _ (K (G y)) _ (K (G' y)) Ψ (l1 aux_sym_8407) (aux_sym_1247 aux_sym_6691)
    rw [e, e', c2 _ _ β β' f f' _ _ aux_sym_2187, (of n _ 𝒢 _ (K (G' y)) _ β' f' _ _
      (fun x => (aux_sym_2187 x).elim fun _ u => u.elim fun W u => ⟨_, W, u.2⟩) k').2.1 aux_sym_9087]
    exact congrArg (fun r : ℕ => (√(r : ℝ))⁻¹ * _) c1.symm
  · obtain ⟨B, e, aux_sym_9577, hB⟩ := w.AuxNs2377 n N d
    refine ⟨n * B, e, 2, fun k U G F y hy v R ρ aux_sym_6736 aux_sym_9724 h1 h2 => ?_⟩
    have aux_sym_7579 : 0 ≤ R := zero_le_one.trans aux_sym_6736
    rcases aux_sym_9724.eq_or_lt with rfl | h_step_16186
    · rw [zero_pow two_ne_zero, mul_zero]
      positivity
    obtain ⟨μ, v1, aux_sym_5336, β, f, e⟩ := key F y hy v
    rw [← le_div_iff₀ (by positivity), e, mul_assoc, mul_div_assoc]
    refine aux_sym_638 (Nat.cast_nonneg _) (by positivity) ((of n _ 𝒢 _ (K (G y)) _ β f _ _ aux_sym_5336 aux_sym_5336).2.2 _ (by positivity) fun x u => ?_)
    rw [(h F y hy).2.1.g]
    exact hB J _ _ _ _ μ R ρ (pj F y hy) v1 aux_sym_6736 h_step_16186 h1 h2 _ u

end aux_sym_7646.aux_sym_8701
