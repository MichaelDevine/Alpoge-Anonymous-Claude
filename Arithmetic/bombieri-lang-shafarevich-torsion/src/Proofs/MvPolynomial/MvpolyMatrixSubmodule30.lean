import Proofs.MvPolynomial.MvpolyMatrixDet55

open Filter Topology Metric
open scoped InnerProductSpace

namespace aux_sym_4033.aux_sym_8701

theorem aux_lem_13198 : aux_decl_493 → complexContinuousDistDef → complexDef_9 := by
  intro sl aux_sym_9766 n d r c θ m Φ η t₀ t R aux_sym_3724 aux_sym_6762 ht aux_sym_6589
  obtain ⟨V, hV⟩ : ∃ V : ℂ → aux_sym_7951 n, ∀ s ξ, complexDerivCoeffDef Φ ξ s → V s = ξ := ⟨fun s => Classical.epsilon (complexDerivCoeffDef Φ · s), fun s ξ h =>
    MvPolynomial.ext _ _ fun α => (Classical.epsilon_spec (p := (complexDerivCoeffDef Φ · s)) ⟨ξ, h⟩ α).unique (h α)⟩
  have g : ∀ s ∈ ball t₀ R, aux_decl_578 d Φ s := fun s u => ⟨fun α => (aux_sym_3724 α).analyticAt (isOpen_ball.mem_nhds u),
    mem_of_superset (isOpen_ball.mem_nhds u) fun x v => (aux_sym_6762 x v).1⟩
  have k : ∀ s ∈ ball t₀ R, aux_decl_578 d V s ∧ complexDerivCoeffDef Φ (V s) s := fun s u => by
    obtain ⟨ξ, a, b⟩ := ((sl n d).2.2.2 Φ s (g s u)).2.1
    have e : ∀ᶠ x in 𝓝 s, ξ x = V x := b.mono fun x h => (hV x _ h).symm
    refine ⟨⟨fun α => (a.1 α).congr (e.mono fun x h => congrArg (fun F : aux_sym_7951 n => F.coeff α) h), (a.2.and e).mono fun x h => ?_⟩, ?_⟩
    · rw [← h.2]
      exact h.1
    · rw [← e.self_of_nhds]
      exact b.self_of_nhds
  have q : ∀ v : EuclideanSpace ℂ (Fin r × Fin r), (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 := fun v => inner_self_eq_norm_sq (𝕜 := ℂ) v
  have q' : ∀ v : EuclideanSpace ℂ (Fin r × Fin r), matrixDetComplexDef_69 (fun _ : Fin 1 => v) = ‖v‖ ^ 2 := fun v => by
    rw [matrixDetComplexDef_69, Matrix.det_unique]
    exact q v
  rw [← hV t η aux_sym_6589]
  refine aux_sym_9766 (fun s => ‖θ (Φ s) (V s)‖ ^ 2) t₀ R c m.pos (fun s u => ContinuousAt.continuousWithinAt ?_) (fun s u p => ?_) t ht
  · have a := ((sl n d).2.2.2 V s (k s u).1).1
    have := (Complex.continuous_re.tendsto _).comp (m.cont ℂ (𝓝 s) Φ V V _ _ _ (aux_sym_6762 s u).2 ((sl n d).2.2.2 Φ s (g s u)).1 a a)
    simp only [Function.comp_def, q] at this
    exact this
  · have := (m.support 1 Φ (fun _ => V) (V s) s (g s u) (aux_sym_6762 s u).2 (fun _ => (k s u).1) (k s u).2 (p.trans_eq (q' _).symm)).2
      (Submodule.subset_span ⟨0, rfl⟩)
    simp only [q'] at this
    exact this

end aux_sym_4033.aux_sym_8701
