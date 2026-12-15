import Proofs.ConvexMeasure.ProjectiveVarietiesWittSubspaceExists
import Proofs.TensorLiouville.PolynomialRingsNs1678ArtinGaloisEq
set_option autoImplicit false

noncomputable section
open MvPolynomial Topology MeasureTheory UniformSpace
open Filter hiding map
open Matrix hiding vec
open scoped ContDiff ComplexOrder InnerProductSpace
open SmoothHypersurfaces SmoothHypersurfaces.CoreArithmeticNs3214
namespace ProjectiveVarieties.CoreArithmeticNs3214
theorem TensorLiouvilleNs172.artin_galois_le_lem_818 {A : Type} [AddCommGroup A] [Module ℂ A] {k : ℕ} (θ : A →ₗ[ℂ] Matrix (Fin k) (Fin k) ℂ)
    (ι : EuclideanSpace ℂ (Fin k) →ₗᵢ[ℂ] ComplexAnalyticStruct16) (x : Fin k → ℂ) (j : ℕ) : ∃ ϑ : MultilinearMap ℂ (fun _ : Fin j => A) ComplexAnalyticStruct16,
      ∀ ξ, ϑ ξ = ι (ev ((List.ofFn fun i => θ (ξ i)).prod *ᵥ x)) :=
  ⟨(ι.toLinearMap ∘ₗ (WithLp.linearEquiv 2 ℂ (Fin k → ℂ)).symm.toLinearMap ∘ₗ
    (Matrix.toLin' (R := ℂ)).toLinearMap.flip x).compMultilinearMap
      ((MultilinearMap.mkPiAlgebraFin ℂ j _).compLinearMap fun _ => θ), fun _ => rfl⟩

theorem TensorLiouvilleNs172.IsSubmoduleIffPred {n r j : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {G : ConvexMeasureNs1070 n V} {Z : MatrixLinearNs2890 n} (K : ArtinGaloisNs80 G Z)
    (b : Fin r → Completion K.S) (μ : Fin j → Z.M → E n →L[ℝ] E n) (Ω : Z.M → ℂ) {f : Fin j → Matrix (Fin r) (Fin r) ℂ}
    (h : ∀ i, f i = matrixLinearDef_1188 b (K.sumDef_80 (μ i))) : (List.ofFn f).prod *ᵥ co b (K.top Ω) = K.IsSubmoduleIffPred b (List.ofFn μ) Ω := by
  rw [ArtinGaloisNs80.IsSubmoduleIffPred, List.map_ofFn, funext h]
  rfl

theorem tensor_liouville_eq_lem_742 : MatrixLinearStruct34 → IsMatrixExistsPred110 → IsDetExistsPred8 → IsConvexMeasureExistsPred20 := by
  intro o t1 log_sum_prod_exists_lem σ J J'
  have om := o.IsMvpolyPolyIdealExistsPred44
  have polynomial_rings_eq_lem_4466 := o.ConvexMeasureNs388
  have polynomial_rings_eq_lem_1228 := o.MatrixLinearNs2568
  obtain ⟨m, ⟨Γ⟩⟩ := o.CoreArithmeticNs3954 (σ.r * σ.n)
  have h1 : ∀ G : J' → MatrixLinearNs2040 σ.N', ∃ (Z : MatrixLinearNs2890 (σ.r * σ.n)) (ε : Z.M → CoreArithmeticNs1920 σ.N'),
      (∃ (Z' : MatrixLinearNs2890 (σ.r * σ.n)) (ε' : Z'.M → CoreArithmeticNs1920 σ.N'), MatrixLinearNs80 σ.d' G Z' ε') → MatrixLinearNs80 σ.d' G Z ε := fun G => by
    by_cases h : ∃ (Z' : MatrixLinearNs2890 (σ.r * σ.n)) (ε' : Z'.M → CoreArithmeticNs1920 σ.N'), MatrixLinearNs80 σ.d' G Z' ε'
    · exact h.imp fun _ h => h.imp fun _ h _ => h
    · exact ⟨@MatrixLinearNs2890.mk _ Empty _ _ _ (ChartedSpace.empty _ _) (fun x => x.elim) (fun x => x.elim) (fun x => x.elim) fun x => x.elim,
        fun _ => 0, fun q => (h q).elim⟩
  choose Z ε IsConvexMeasureExistsPred82 using h1
  have K := fun G => (om _ _ Γ (Z G)).1.some
  choose b hb using fun G => ((om _ _ Γ (Z G)).2 (K G)).2
  have ι := fun r => (PolynomialRingsNs1678.prime_spectrum_ideal_norm_ideal_le_lem_2 (Fin r × Fin r)).some
  have ι' := fun r => (PolynomialRingsNs1678.prime_spectrum_ideal_norm_ideal_le_lem_2 (Fin r)).some
  have h2 : ∀ G, ∃ θ : (J' → MatrixLinearNs2040 σ.N') →ₗ[ℂ] Matrix (Fin (K G).artinGaloisDef_56) (Fin (K G).artinGaloisDef_56) ℂ, MatrixLinearNs80 σ.d' G (Z G) (ε G) →
      ∀ ξ μ, IsTensorLiouvilleExistsPred34 σ.d' G ξ (ε G) μ → θ ξ = matrixLinearDef_1188 (b G) ((K G).sumDef_80 μ) := fun G => by
    by_cases h : MatrixLinearNs80 σ.d' G (Z G) (ε G)
    swap
    · exact ⟨0, fun q => (h q).elim⟩
    have v := fun ξ => (polynomial_rings_eq_lem_1228.1 _ _ _ J' G ξ _ _ h).2
    have f := fun ξ μ val_fld_48 μ' p q => polynomial_rings_eq_lem_4466 _ _ Γ _ (K G) _ _ (hb G) μ μ' ((v ξ).2 μ p).1 ((v val_fld_48).2 μ' q).1
    refine (PolynomialRingsNs1678.artin_galois_eq_lem_10342 (fun ξ μ => IsTensorLiouvilleExistsPred34 σ.d' G ξ (ε G) μ) _ (v 0).1
      (fun a ξ μ val_fld_48 μ' p q => ⟨_, ((v ξ).2 μ p).2.2 a val_fld_48 μ' q, ?_⟩) fun μ μ' p q => ?_).imp fun _ h _ => h
    · rw [((f _ _ _ _ p q).1 a).2, map_add, map_smul]
    · exact (f _ _ _ _ p q).2.1 (((v 0).2 μ p).2.1 μ' q)
  choose θ hθ using h2
  have h3 : ∀ G' (P : ConvexMeasureNs1584 σ ℂ), ∃ (Ω : (Z G').M → ℂ) (e : Fin σ.r → (Z G').M → CoreArithmeticNs1920 σ.N)
      (γ : Fin σ.r → (Z G').M → CoreArithmeticNs1920 (σ.r * σ.n)), MatrixLinearNs80 σ.d' G' (Z G') (ε G') → ∀ G : J → MatrixLinearNs2040 σ.N, ConvexMeasureStruct14 G G' P →
        IsConvexMeasureEqPred172 G' P (ε G') Ω ∧ IsConvexMeasurePropPred14 G' P (ε G') 1 e ∧ ∀ i, IsMatrixLinearExistsPred230 (e i) (γ i) := fun G' P => by
    by_cases h : MatrixLinearNs80 σ.d' G' (Z G') (ε G') ∧ ∃ G : J → MatrixLinearNs2040 σ.N, ConvexMeasureStruct14 G G' P
    · obtain ⟨pj, G, hP⟩ := h
      obtain ⟨Ω, h_step_hyp_61992⟩ := (t1 σ J J' G G' P _ _ hP pj).1
      obtain ⟨⟨e, he⟩, hl⟩ := log_sum_prod_exists_lem σ J J' G G' P _ _ hP pj 1 (by simp)
      choose γ hγ using fun i => o.CoreArithmeticNs2360 _ _ _ (e i) ((hl e he).1 i)
      exact ⟨Ω, e, γ, fun _ _ _ => ⟨h_step_hyp_61992, he, hγ⟩⟩
    · exact ⟨0, 0, 0, fun pj G hP => (h ⟨pj, G, hP⟩).elim⟩
  choose Ω e γ h3 using h3
  choose ϑ val_fld_2606 using fun G' => TensorLiouvilleNs172.artin_galois_le_lem_818 (θ G') (ι' _)
  refine ⟨⟨m, Γ, Z, ε, K, Ω, e, γ, fun G' => ((√((K G').artinGaloisDef_56 : ℝ) : ℝ) : ℂ)⁻¹ • ((ι _).toLinearMap ∘ₗ suppCoeffDef ∘ₗ θ G'),
    fun G' P => ϑ G' (co (b G') ((K G').top (Ω G' P)))⟩, fun G' h => ⟨IsConvexMeasureExistsPred82 G' h, ?_, fun G P => h3 G' P (IsConvexMeasureExistsPred82 G' h) G⟩⟩
  rintro _ rfl
  refine ⟨b G', ι _, ι' _, hb G', fun ξ μ v => ?_, fun P j ξ μ v => (val_fld_2606 G' _ j ξ).trans ?_⟩
  · exact congrArg (fun M => ((√((K G').artinGaloisDef_56 : ℝ) : ℝ) : ℂ)⁻¹ • ι _ (suppCoeffDef M)) (hθ G' (IsConvexMeasureExistsPred82 G' h) ξ μ v)
  · exact congrArg (fun u => ι' (K G').artinGaloisDef_56 (ev u)) (TensorLiouvilleNs172.IsSubmoduleIffPred (K G') (b G') μ (Ω G' P) fun i => hθ G' (IsConvexMeasureExistsPred82 G' h) _ _ (v i))

end ProjectiveVarieties.CoreArithmeticNs3214
