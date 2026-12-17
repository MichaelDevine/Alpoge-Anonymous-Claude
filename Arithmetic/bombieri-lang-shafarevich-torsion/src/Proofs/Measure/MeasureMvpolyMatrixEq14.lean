import Proofs.Measure.MeasurableMeasureIntegral13
import Proofs.Submodule.SubmoduleLinearMapComplexEq2
set_option autoImplicit false

noncomputable section
open MvPolynomial Topology MeasureTheory UniformSpace
open Filter hiding map
open Matrix hiding vec
open scoped ContDiff ComplexOrder InnerProductSpace
open aux_sym_4033 aux_sym_4033.aux_sym_8701
namespace aux_sym_7646.aux_sym_8701
theorem aux_sym_8725.aux_sym_2765 {A : Type} [AddCommGroup A] [Module ℂ A] {k : ℕ} (θ : A →ₗ[ℂ] Matrix (Fin k) (Fin k) ℂ)
    (ι : EuclideanSpace ℂ (Fin k) →ₗᵢ[ℂ] complexDef_525) (x : Fin k → ℂ) (j : ℕ) : ∃ ϑ : MultilinearMap ℂ (fun _ : Fin j => A) complexDef_525,
      ∀ ξ, ϑ ξ = ι (ev ((List.ofFn fun i => θ (ξ i)).prod *ᵥ x)) :=
  ⟨(ι.toLinearMap ∘ₗ (WithLp.linearEquiv 2 ℂ (Fin k → ℂ)).symm.toLinearMap ∘ₗ
    (Matrix.toLin' (R := ℂ)).toLinearMap.flip x).compMultilinearMap
      ((MultilinearMap.mkPiAlgebraFin ℂ j _).compLinearMap fun _ => θ), fun _ => rfl⟩

theorem aux_sym_8725.aux_sym_205 {n r j : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {G : AuxNs3443 n V} {Z : AuxNs6851 n} (K : AuxNs400 G Z)
    (b : Fin r → Completion K.S) (μ : Fin j → Z.M → E n →L[ℝ] E n) (Ω : Z.M → ℂ) {f : Fin j → Matrix (Fin r) (Fin r) ℂ}
    (h : ∀ i, f i = auxDef_10385 b (K.aux_sym_1211 (μ i))) : (List.ofFn f).prod *ᵥ co b (K.top Ω) = K.aux_sym_205 b (List.ofFn μ) Ω := by
  rw [AuxNs400.aux_sym_205, List.map_ofFn, funext h]
  rfl

theorem aux_lem_25431 : AuxStruct47 → auxDef_6473 → detRingHomComplexDef → auxDef_2184 := by
  intro o t1 aux_sym_1112 σ J J'
  have om := o.aux_sym_3143
  have aux_sym_6762 := o.aux_sym_1772
  have aux_sym_2124 := o.aux_sym_9640
  obtain ⟨m, ⟨Γ⟩⟩ := o.aux_sym_10825 (σ.r * σ.n)
  have h1 : ∀ G : J' → aux_sym_7951 σ.N', ∃ (Z : AuxNs6851 (σ.r * σ.n)) (ε : Z.M → aux_sym_5046 σ.N'),
      (∃ (Z' : AuxNs6851 (σ.r * σ.n)) (ε' : Z'.M → aux_sym_5046 σ.N'), AuxNs244 σ.d' G Z' ε') → AuxNs244 σ.d' G Z ε := fun G => by
    by_cases h : ∃ (Z' : AuxNs6851 (σ.r * σ.n)) (ε' : Z'.M → aux_sym_5046 σ.N'), AuxNs244 σ.d' G Z' ε'
    · exact h.imp fun _ h => h.imp fun _ h _ => h
    · exact ⟨@AuxNs6851.mk _ Empty _ _ _ (ChartedSpace.empty _ _) (fun x => x.elim) (fun x => x.elim) (fun x => x.elim) fun x => x.elim,
        fun _ => 0, fun q => (h q).elim⟩
  choose Z ε aux_sym_5944 using h1
  have K := fun G => (om _ _ Γ (Z G)).1.some
  choose b hb using fun G => ((om _ _ Γ (Z G)).2 (K G)).2
  have ι := fun r => (AuxNs4929.aux_sym_369 (Fin r × Fin r)).some
  have ι' := fun r => (AuxNs4929.aux_sym_369 (Fin r)).some
  have h2 : ∀ G, ∃ θ : (J' → aux_sym_7951 σ.N') →ₗ[ℂ] Matrix (Fin (K G).aux_sym_332) (Fin (K G).aux_sym_332) ℂ, AuxNs244 σ.d' G (Z G) (ε G) →
      ∀ ξ μ, auxDef_6963 σ.d' G ξ (ε G) μ → θ ξ = auxDef_10385 (b G) ((K G).aux_sym_1211 μ) := fun G => by
    by_cases h : AuxNs244 σ.d' G (Z G) (ε G)
    swap
    · exact ⟨0, fun q => (h q).elim⟩
    have v := fun ξ => (aux_sym_2124.1 _ _ _ J' G ξ _ _ h).2
    have f := fun ξ μ aux_sym_444 μ' p q => aux_sym_6762 _ _ Γ _ (K G) _ _ (hb G) μ μ' ((v ξ).2 μ p).1 ((v aux_sym_444).2 μ' q).1
    refine (AuxNs4929.aux_eq_lem_16258 (fun ξ μ => auxDef_6963 σ.d' G ξ (ε G) μ) _ (v 0).1
      (fun a ξ μ aux_sym_444 μ' p q => ⟨_, ((v ξ).2 μ p).2.2 a aux_sym_444 μ' q, ?_⟩) fun μ μ' p q => ?_).imp fun _ h _ => h
    · rw [((f _ _ _ _ p q).1 a).2, map_add, map_smul]
    · exact (f _ _ _ _ p q).2.1 (((v 0).2 μ p).2.1 μ' q)
  choose θ hθ using h2
  have h3 : ∀ G' (P : AuxNs4935 σ ℂ), ∃ (Ω : (Z G').M → ℂ) (e : Fin σ.r → (Z G').M → aux_sym_5046 σ.N)
      (γ : Fin σ.r → (Z G').M → aux_sym_5046 (σ.r * σ.n)), AuxNs244 σ.d' G' (Z G') (ε G') → ∀ G : J → aux_sym_7951 σ.N, AuxStruct46 G G' P →
        ringHomComplexEvalDef_3 G' P (ε G') Ω ∧ ringHomComplexEvalDef G' P (ε G') 1 e ∧ ∀ i, nhdsDef_4 (e i) (γ i) := fun G' P => by
    by_cases h : AuxNs244 σ.d' G' (Z G') (ε G') ∧ ∃ G : J → aux_sym_7951 σ.N, AuxStruct46 G G' P
    · obtain ⟨pj, G, hP⟩ := h
      obtain ⟨Ω, h_step_54887⟩ := (t1 σ J J' G G' P _ _ hP pj).1
      obtain ⟨⟨e, he⟩, hl⟩ := aux_sym_1112 σ J J' G G' P _ _ hP pj 1 (by simp)
      choose γ hγ using fun i => o.AuxNs4015 _ _ _ (e i) ((hl e he).1 i)
      exact ⟨Ω, e, γ, fun _ _ _ => ⟨h_step_54887, he, hγ⟩⟩
    · exact ⟨0, 0, 0, fun pj G hP => (h ⟨pj, G, hP⟩).elim⟩
  choose Ω e γ h3 using h3
  choose ϑ aux_sym_4395 using fun G' => aux_sym_8725.aux_sym_2765 (θ G') (ι' _)
  refine ⟨⟨m, Γ, Z, ε, K, Ω, e, γ, fun G' => ((√((K G').aux_sym_332 : ℝ) : ℝ) : ℂ)⁻¹ • ((ι _).toLinearMap ∘ₗ aux_sym_317 ∘ₗ θ G'),
    fun G' P => ϑ G' (co (b G') ((K G').top (Ω G' P)))⟩, fun G' h => ⟨aux_sym_5944 G' h, ?_, fun G P => h3 G' P (aux_sym_5944 G' h) G⟩⟩
  rintro _ rfl
  refine ⟨b G', ι _, ι' _, hb G', fun ξ μ v => ?_, fun P j ξ μ v => (aux_sym_4395 G' _ j ξ).trans ?_⟩
  · exact congrArg (fun M => ((√((K G').aux_sym_332 : ℝ) : ℝ) : ℂ)⁻¹ • ι _ (aux_sym_317 M)) (hθ G' (aux_sym_5944 G' h) ξ μ v)
  · exact congrArg (fun u => ι' (K G').aux_sym_332 (ev u)) (aux_sym_8725.aux_sym_205 (K G') (b G') μ (Ω G' P) fun i => hθ G' (aux_sym_5944 G' h) _ _ (v i))

end aux_sym_7646.aux_sym_8701
