import Mathlib
import Proofs.Derivation.DerivationMvpolyPolyLe5
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace aux_sym_2832.aux_sym_5475
open Matrix Complex Filter Topology Metric aux_sym_9078 aux_sym_9078.aux_sym_5475
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem aux_lem_18297 : auxDef_6168 := by
  intro aux_sym_1247 aux_sym_6849 aux_sym_7937 h_step_37193 h_step_38166 h_step_19404 h_step_16648 aux_sym_3864 good aux_sym_9404 _ germ tan least atlas fin aux_sym_2375 h_step_13237 h_step_680 aux_sym_8562 aux_sym_3463 aux_sym_5769 h_step_12958 aux_sym_2958 g
  classical
  obtain ⟨M₀, aux_sym_7333, h_step_21305⟩ := atlas g
  obtain ⟨M₁, hM1, h_step_38568⟩ := good g
  refine ⟨M₀ * M₁, Nat.mul_pos aux_sym_7333 hM1, fun M hM hd r => ?_⟩
  obtain ⟨c, 𝒯, hG⟩ := h_step_38568 M hM ((dvd_mul_left _ _).trans hd)
  have hB := aux_sym_9404 g r M c 𝒯 hG
  choose L _ _ 𝒞 hfin hcov using h_step_21305 M hM ((dvd_mul_right _ _).trans hd) r
  suffices key : ∀ c₀ (X : AuxStruct68 g r M (L c₀) c₀), ∃ 𝒥 : AuxNs536 g r M, 𝒥.aux_sym_5475 ∧ 𝒥.Ω = sym '' X.U.Ω by
    choose 𝒥 h1 h2 using key
    refine ⟨⋃ c₀, 𝒥 c₀ '' 𝒞 c₀, Set.finite_iUnion fun c₀ => (hfin c₀).image _, ?_, fun T hT => ?_⟩
    · rintro _ ⟨_, ⟨c₀, rfl⟩, X, -, rfl⟩
      exact h1 _ _
    · obtain ⟨k, hk⟩ := (hB.off T hT).2 none
      obtain ⟨X, hX, aux_sym_6589⟩ := hcov (none, k) (aux_sym_1184 T) (by show sym _ ∈ aux_sym_10858 g r; rwa [aux_eq_lem_13595 hT.1])
        (by rwa [aux_eq_lem_13595 hT.1])
      exact ⟨_, Set.mem_iUnion.2 ⟨_, X, hX, rfl⟩, h2 _ _ ▸ ⟨_, aux_sym_6589, aux_eq_lem_13595 hT.1⟩⟩
  intro c₀ X
  have hW : ∀ u ∈ X.U.Ω, u ∈ X.C.W := fun u hu => X.full.all.1 ▸ hu
  obtain ⟨𝒢, h𝒢⟩ := (isNoetherianRing_iff_ideal_fg _).1 inferInstance X.P
  choose R hR h_step_12408 using X.C.aux_sym_9447
  choose β hβ using X.full.aux_sym_1184
  obtain ⟨k₀, aux_sym_6640, aux_sym_969, aux_sym_9068⟩ := aux_lem_31150
    ((⋃ P ∈ 𝒢, Set.range fun m => P.coeff m) ∪ Set.range fun x : Fin X.n × ℕ × _ => ((R x.1).coeff x.2.1).coeff x.2.2)
    ((𝒢.countable_toSet.biUnion fun _ _ => Set.countable_range _).union (Set.countable_range _))
  have ho : ∀ P ∈ 𝒢, Over k₀ P := fun P hP m => aux_sym_9068 (Or.inl (Set.mem_biUnion hP ⟨m, rfl⟩))
  let e := Fintype.equivFin (Fin X.n ⊕ (aux_sym_8611 (g + r) × aux_sym_8611 (g + r)) ⊕ Unit)
  let Φ : complexDef_360 (g + r) → Fin X.n ⊕ (aux_sym_8611 (g + r) × aux_sym_8611 (g + r)) ⊕ Unit → ℂ := fun v =>
    Sum.elim (X.U.x v) (Sum.elim (fun q => X.C.aux_sym_5986 v q.1 q.2) fun _ => (X.C.aux_sym_5986 v).det⁻¹)
  have hΦ : ∀ v ∈ X.U.Ω, ∀ q, AnalyticAt ℂ (fun u => Φ u q) v := by
    rintro v aux_sym_6589 (j | q | _)
    exacts [analyticAt_pi_iff.1 (X.U.aux_sym_5420 v aux_sym_6589) j, X.C.complex_fld_14 _ _ v aux_sym_6589,
      (det_analytic_of_matrix_lem fun i j => X.C.complex_fld_14 i j v aux_sym_6589).inv (X.C.ne _ (hW v aux_sym_6589)).2]
  let 𝒥 : AuxNs536 g r M := ⟨_, c₀, sym '' X.U.Ω, fun T => Φ (aux_sym_1184 T) ∘ e.symm, k₀, ⟨aux_sym_6640, aux_sym_969⟩, by
    rintro _ ⟨v, aux_sym_6589, rfl⟩
    have hc : AnalyticAt ℂ (fun T : Fin (g + r) → Fin (g + r) → ℂ => aux_sym_1184 (of T)) (sym v) :=
      analyticAt_pi_iff.2 fun p => ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) p.1.2).comp
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => Fin (g + r) → ℂ) p.1.1)).analyticAt _
    refine ⟨X.mu.mem v aux_sym_6589, (X.rat v aux_sym_6589).1, ?_, fun T => Φ (aux_sym_1184 (of T)) ∘ e.symm, analyticAt_pi_iff.2 fun q =>
      AnalyticAt.comp_of_eq (g := fun u => Φ u (e.symm q)) (hΦ v aux_sym_6589 _) hc (aux_eq_lem_569 v), Eventually.of_forall fun _ => rfl⟩
    have h1 : ∀ᶠ T : aux_sym_3628 (g + r) in 𝓝 (sym v), aux_sym_1184 T ∈ X.U.Ω :=
      hc.continuousAt.eventually (X.U.isOpen.mem_nhds (by show aux_sym_1184 (sym v) ∈ _; rwa [aux_eq_lem_569]))
    exact eventually_nhdsWithin_iff.2 (h1.mono fun T h hT => ⟨_, h, aux_eq_lem_13595 hT.1⟩)⟩
  refine ⟨𝒥, fun z ξ D K hK hk hz hrel hind => ?_, rfl⟩
  let ν : Fin X.n ⊕ (aux_sym_8611 (g + r) × aux_sym_8611 (g + r)) ⊕ Unit → AuxNs119 (g + r) ⊕ aux_sym_3063 g r M ⊕ Fin 𝒥.n := fun q => .inr (.inr (e q))
  have hη : ∀ v q, 𝒥.η (sym v) (ν q) = Φ v q := fun v q => by
    show Φ (aux_sym_1184 (sym v)) (e.symm (e q)) = _
    rw [aux_eq_lem_569, e.symm_apply_apply]
  have hdir : ∀ v ∈ X.U.Ω, ∀ Δ q, aux_decl_308 𝒥.η (sym v) Δ (ν q) = fderiv ℂ (fun u => Φ u q) v (aux_sym_1184 Δ) := fun v aux_sym_6589 Δ q => by
    rw [← aux_eq_lem_1735 (hΦ v aux_sym_6589 q).differentiableAt]
    show deriv (fun t : ℂ => Φ (aux_sym_1184 (sym v + t • Δ)) (e.symm (e q))) 0 = _
    rw [e.symm_apply_apply]
  have rel : ∀ P₁ P₂ : MvPolynomial (_ ⊕ _) ℤ, (∀ v ∈ X.U.Ω, ∀ Δ,
      MvPolynomial.aeval (Sum.elim (𝒥.η (sym v)) (aux_decl_308 𝒥.η (sym v) Δ)) P₁ =
        MvPolynomial.aeval (Sum.elim (𝒥.η (sym v)) (aux_decl_308 𝒥.η (sym v) Δ)) P₂) → ∀ j,
      MvPolynomial.aeval (Sum.elim ξ fun k => D j (ξ k)) P₁ = MvPolynomial.aeval (Sum.elim ξ fun k => D j (ξ k)) P₂ :=
    fun P₁ P₂ h j => by
      have := hrel (MvPolynomial.map (algebraMap ℤ ℂ) (P₁ - P₂))
        (fun m => by rw [MvPolynomial.coeff_map]; exact intCast_mem _ _) (by
          rintro _ ⟨v, aux_sym_6589, rfl⟩ Δ -
          rw [MvPolynomial.eval_map, ← MvPolynomial.aeval_def, map_sub, h v aux_sym_6589 Δ, sub_self]) j
      rwa [MvPolynomial.eval_map, ← MvPolynomial.aeval_def, map_sub, sub_eq_zero] at this
  obtain ⟨v, aux_sym_6589, hxv⟩ : (fun j => ξ (ν (.inl j))) ∈ X.U.x '' X.U.Ω := by
    rw [← X.aux_sym_1794.2, ← h𝒢, MvPolynomial.zeroLocus_span]
    intro P hP
    have := hrel (MvPolynomial.rename (fun j => Sum.inl (ν (.inl j))) P) (of_mvpoly_subfield_lem_7 (ho P hP) fun i j h => by
      simpa [ν] using h) (by
        rintro _ ⟨u, hu, rfl⟩ Δ -
        rw [MvPolynomial.eval_rename]
        have h1 : X.U.x u ∈ MvPolynomial.zeroLocus ℂ X.P := X.aux_sym_1794.2 ▸ ⟨u, hu, rfl⟩
        have h2 := h1 P (h𝒢 ▸ Ideal.subset_span hP)
        rw [show X.U.x u = fun j => 𝒥.η (sym u) (ν (.inl j)) from funext fun j => (hη u (.inl j)).symm] at h2
        exact h2) ⟨0, hz⟩
    rw [MvPolynomial.eval_rename] at this
    exact this
  have hx : ∀ j, ξ (ν (.inl j)) = X.U.x v j := fun j => (congrFun hxv j).symm
  have r2 : ∀ k, ξ (.inr (.inl k)) = X.U.x v (X.ι k) := fun k => by
    have := rel (MvPolynomial.X (.inl (.inr (.inl k)))) (MvPolynomial.X (.inl (ν (.inl (X.ι k))))) (fun u hu Δ => by
      simp only [MvPolynomial.aeval_X, Sum.elim_inl, hη]
      exact ((X.rat u hu).2 k).symm) ⟨0, hz⟩
    simpa only [MvPolynomial.aeval_X, Sum.elim_inl, hx] using this
  let y : AuxNs196 (g + r) ℂ := of fun i j => ξ (ν (.inr (.inl (i, j))))
  have aux_sym_1252 : y.det ≠ 0 := by
    have hd : ∀ F : _ ⊕ _ → ℂ, MvPolynomial.aeval F (of fun i j => (MvPolynomial.X (.inl (ν (.inr (.inl (i, j))))) :
        MvPolynomial (_ ⊕ (AuxNs119 (g + r) ⊕ aux_sym_3063 g r M ⊕ Fin 𝒥.n)) ℤ)).det =
        (of fun i j => F (.inl (ν (.inr (.inl (i, j)))))).det := fun F => by
      rw [AlgHom.map_det]
      congr 1
      ext i j
      simp
    have := rel ((of fun i j => MvPolynomial.X (.inl (ν (.inr (.inl (i, j)))))).det *
      MvPolynomial.X (.inl (ν (.inr (.inr ()))))) 1 (fun u hu Δ => by
        simp only [map_mul, map_one, hd, MvPolynomial.aeval_X, Sum.elim_inl, hη]
        exact mul_inv_cancel₀ (X.C.ne _ (hW u hu)).2) ⟨0, hz⟩
    simp only [map_mul, map_one, hd, Sum.elim_inl] at this
    exact left_ne_zero_of_mul_eq_one this
  have aux_sym_8663 : y.toBlocks₁₂ = sym (fun p => ξ (.inl p.1)) * y.toBlocks₂₂ := by
    ext i j
    have := rel (MvPolynomial.X (.inl (ν (.inr (.inl (.inl i, .inr j))))))
      (∑ k, MvPolynomial.X (.inl (.inl (aux_sym_204 i k).1)) * MvPolynomial.X (.inl (ν (.inr (.inl (.inr k, .inr j))))))
      (fun u hu Δ => by
        simp only [map_sum, map_mul, MvPolynomial.aeval_X, Sum.elim_inl, hη]
        refine (congrFun (congrFun (X.C.flag u hu) i) j).trans
          (Matrix.mul_apply.trans (Finset.sum_congr rfl fun k _ => ?_))
        rw [aux_eq_lem_12467, ← congrFun (aux_eq_lem_569 u) (aux_sym_204 i k)]
        rfl) ⟨0, hz⟩
    simp only [map_sum, map_mul, MvPolynomial.aeval_X, Sum.elim_inl] at this
    simp only [Matrix.mul_apply, aux_eq_lem_12467]
    exact this
  have aux_sym_1726 : ∀ j, y.map (D j) = y * ∑ k, D j (X.U.x v (X.C.f k)) • X.C.B k v := fun j => by
    ext a b
    have := rel (MvPolynomial.X (.inr (ν (.inr (.inl (a, b))))))
      (∑ l, MvPolynomial.X (.inl (ν (.inr (.inl (a, l))))) *
        ∑ k, MvPolynomial.X (.inr (ν (.inl (X.C.f k)))) * MvPolynomial.X (.inl (ν (.inl (β k l b)))))
      (fun u hu Δ => by
        simp only [map_sum, map_mul, MvPolynomial.aeval_X, Sum.elim_inl, Sum.elim_inr, hη, hdir u hu]
        have h1 := congrFun (congrFun (X.C.conn u (hW u hu) (aux_sym_1184 Δ)) a) b
        simp only [X.full.all.2, Pi.one_apply, inv_one, one_smul, Matrix.mul_apply, Matrix.sum_apply,
          Matrix.smul_apply, smul_eq_mul, hβ _ _ _ u hu] at h1
        exact h1) j
    simp only [map_sum, map_mul, MvPolynomial.aeval_X, Sum.elim_inl, Sum.elim_inr, hx] at this
    simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, hβ _ _ _ v aux_sym_6589]
    exact this
  obtain ⟨K', hK', aux_sym_446, -⟩ := aux_sym_3864.2 z D
  obtain rfl : K' = K := Subfield.ext fun t => (hK' t).trans (hK t).symm
  simp only [r2] at hind ⊢
  exact ⟨_, ⟨v, aux_sym_6589, rfl⟩, funext fun k => ((X.rat v aux_sym_6589).2 k).symm,
    le_of_derivation_mvpoly_lem aux_sym_1247 aux_sym_6849 aux_sym_7937 h_step_37193 h_step_38166 h_step_19404 h_step_16648 germ tan least fin aux_sym_2375 h_step_13237 h_step_680 aux_sym_8562 aux_sym_3463 aux_sym_5769 h_step_12958 aux_sym_2958 X
      (fun γ hγ => ((hB.mem γ).1 hγ).1) aux_sym_446 𝒢.finite_toSet (fun P hP m => hk (ho P hP m)) h𝒢
      (fun j => ⟨R j, hR j, fun n m => hk (aux_sym_9068 (Or.inr ⟨(j, n, m), rfl⟩)), fun u hu => h_step_12408 j u (hW u hu)⟩) D hK
      (fun p => ξ (.inl p)) aux_sym_6589 aux_sym_1252 aux_sym_8663 aux_sym_1726 hind⟩

end aux_sym_2832.aux_sym_5475
