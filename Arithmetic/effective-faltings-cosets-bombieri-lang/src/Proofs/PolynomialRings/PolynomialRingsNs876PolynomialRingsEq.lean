module
public import Proofs.ArtinGalois.ArtinGaloisNs2250MvpolyPolyEq
public import Proofs.PolynomialRings.LogCotangentMvpolyPolyTot

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.PolynomialRingsNs876

theorem polynomial_rings_eq_lem_4090 {F Ω : Type} [Field F] [Field Ω] [IsAlgClosed Ω] [Algebra F Ω]
    (K₀ : IntermediateField F Ω) (τ : K₀ ≃ₐ[F] K₀) : ∃ σ : Ω ≃ₐ[F] Ω, ∀ x : K₀, σ x = τ x := by
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis K₀ Ω
  let A := Algebra.adjoin K₀ (Set.range ((↑) : t → Ω))
  have : IsAlgClosure A Ω := ⟨inferInstance, ht.isAlgebraic⟩
  let e : A ≃+* A := ht.1.aevalEquiv.symm.toRingEquiv.trans
    ((MvPolynomial.mapEquiv t τ.toRingEquiv).trans ht.1.aevalEquiv.toRingEquiv)
  have he : ∀ l : K₀, e (algebraMap K₀ A l) = algebraMap K₀ A (τ l) := by
    intro l
    simp [e, MvPolynomial.algebraMap_eq]
    rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]
  let Φ : Ω ≃+* Ω := IsAlgClosure.equivOfEquiv Ω Ω e
  have hΦ : ∀ l : K₀, Φ (l : Ω) = (τ l : Ω) := by
    intro l
    have h1 := IsAlgClosure.equivOfEquiv_algebraMap Ω Ω e (algebraMap K₀ A l)
    rw [he] at h1
    simpa using h1
  refine ⟨AlgEquiv.ofRingEquiv (f := Φ) fun c => ?_, hΦ⟩
  have h2 := hΦ (algebraMap F K₀ c)
  rw [AlgEquiv.commutes] at h2
  simpa using h2

theorem combinatorics_graph_eq_lem_32 {S : MatrixLinearNs708} {K L : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
    [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L] (f : K →ₐ[S.E] L) (c : S.G.CoreArithmeticNs62 S.E) :
    S.G.map S.homogeneous (f.restrictScalars S.k) (S.const K c) = S.const L c := by
  unfold MatrixLinearNs708.const
  have e : (f.restrictScalars S.k).comp (IsScalarTower.toAlgHom S.k S.E K) = IsScalarTower.toAlgHom S.k S.E L :=
    AlgHom.ext fun t => f.commutes t
  rw [S.G.matrix_eq_lem_46, e]

theorem polynomial_rings_eq_lem_4514 {S : MatrixLinearNs708} {Ω : Type} [Field Ω] [IsAlgClosed Ω] [Algebra S.k Ω] [Algebra S.E Ω]
    [IsScalarTower S.k S.E Ω] (P : S.G.CoreArithmeticNs62 Ω) {s : S.G.CoreArithmeticNs62 S.E} (hs : s ∈ S.artinGaloisDef_1462 P) :
    ∃ σ : Ω ≃ₐ[S.E] Ω, S.G.map S.homogeneous ((σ : Ω →ₐ[S.E] Ω).restrictScalars S.k) P = P + S.const Ω s := by
  obtain ⟨K₀, P₀, hgen, hP⟩ := MatrixLinearNs708.ArtinGaloisNs1294.core_arithmetic_exists_lem_110 S P
  have hl : S.abelianHeightsDef_224 P = S.abelianHeightsDef_224 P₀ := by
    rw [← hP]
    exact MatrixLinearNs708.ArtinGaloisNs1294.matrix_linear_eq_lem_944 S K₀.val P₀
  have hs₀ : s ∈ S.artinGaloisDef_1462 P₀ := by
    unfold MatrixLinearNs708.artinGaloisDef_1462
    rw [← hl]
    exact hs
  obtain ⟨τ, hτ⟩ := MatrixLinearNs708.ArtinGaloisNs2250.CoreArithmeticNs18.core_arithmetic_prop_lem_1742 S hgen
  set t := τ (.ofAdd ⟨s, hs₀⟩) with ht
  obtain ⟨σ, hσ⟩ := polynomial_rings_eq_lem_4090 K₀ t
  refine ⟨σ, ?_⟩
  have hcomp : (σ : Ω →ₐ[S.E] Ω).comp K₀.val = K₀.val.comp (t : K₀ →ₐ[S.E] K₀) :=
    AlgHom.ext fun x => hσ x
  have hc : ((σ : Ω →ₐ[S.E] Ω).restrictScalars S.k).comp (K₀.val.restrictScalars S.k) =
      (K₀.val.restrictScalars S.k).comp ((t : K₀ →ₐ[S.E] K₀).restrictScalars S.k) :=
    AlgHom.ext fun x => congrArg (fun g : K₀ →ₐ[S.E] Ω => g x) hcomp
  rw [← hP, S.G.matrix_eq_lem_46, hc, ← S.G.matrix_eq_lem_46, hτ, map_add, combinatorics_graph_eq_lem_32]

end Corollaries.LogCotangent.PolynomialRingsNs876
