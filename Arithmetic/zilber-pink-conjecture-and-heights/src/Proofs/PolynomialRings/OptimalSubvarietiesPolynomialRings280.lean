import Proofs.CoreArithmetic.OptimalSubvarieties

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties
open Matrix Complex MatrixLinearNs2372 Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial Sum

variable {M : ℕ}
abbrev polynomialRingsDef_280 (𝒥 : MatrixLinearNs166 g r M) := EuclideanPlaneR2 (g + r) ⊕ tensorLiouvilleDef_74 g r M ⊕ Fin 𝒥.n
abbrev PolynomialRingsPointsNs (G ω : ℕ) := Bool × Option (Fin ω) × EuclideanPlaneR2 G
abbrev ContainsSpecialLinear (𝒥 : MatrixLinearNs166 g r M) (n ω : ℕ) := (polynomialRingsDef_280 𝒥 ⊕ PolynomialRingsPointsNs (g + r) ω) ⊕ (Fin n × polynomialRingsDef_280 𝒥) ⊕ Fin ω ⊕ (Fin n × tensorLiouvilleDef_74 g r M)
def matrix_linear_prop_of_mvpoly_poly_lem_16 {𝒥 : MatrixLinearNs166 g r M} {n ω : ℕ} (x : ContainsSpecialLinear 𝒥 n ω → ℂ) (ε : Bool) : ArtinGaloisNs1088 (g + r) := Matrix.of fun i j =>
  x (inl (inr (ε, none, (i, j)))) + ∑ s, x (inr (inr (inl s))) * x (inl (inr (ε, some s, (i, j))))
structure Germ {𝔲 : Sub r} (D : TensorLiouvilleNs16 g r M 𝔲) (𝔮 : Lie (g + r)) (p : ArtinGaloisNs1088 (g + r)) (K : Subfield ℂ) (𝒥 : MatrixLinearNs166 g r M)
    (z ω : ℕ) {u : ℕ} (S : Fin u → MatrixLinearNs1734 r ℚ) (T : ArtinGaloisNs1088 (g + r)) (x : ContainsSpecialLinear 𝒥 (z + u) ω → ℂ) : Prop where
  adm : ConvexMeasureNs1540 𝔮 T
  mem : T ∈ 𝒥.Ω
  loc : T ∈ D.core_arithmetic_eq_lem_236 F.AlgebraicNumbers p
  val : ∀ k, x (inl (inl k)) = 𝒥.η T k
  rel : T * matrix_linear_prop_of_mvpoly_poly_lem_16 x true = matrix_linear_prop_of_mvpoly_poly_lem_16 x false
  det : (matrix_linear_prop_of_mvpoly_poly_lem_16 x true).det ≠ 0
  tan : ∀ P, Over K P → eval (fun k => x (inl k)) P = 0 → ∀ j,
    ∑ k, eval (fun k => x (inl k)) (pderiv k P) * Sum.elim (fun k => x (inr (inl (j, k)))) (fun _ => 0) k = 0
  matrix_det_ne_zero_of_mvpoly_poly_lem_10 : ∀ j, ∃ Δ : ArtinGaloisNs1088 (g + r), Δ.IsSymm ∧ ∀ k, x (inr (inl (j, k))) = derivDef_6 𝒥.η T Δ k
  artin_galois_exists_lem_268 : ∀ i k, x (inr (inl (Fin.natAdd z i, inr (inl k)))) =
    ((matrix_linear_eq_lem_11738 (S i) k - matrix_linear_eq_lem_11738 (S i) 𝒥.c₀ : ℚ) : ℂ) * x (inl (inl (inr (inl k))))
  inv : ∀ j j', ∑ k, x (inr (inr (inr (j, k)))) * x (inr (inl (j', inr (inl k)))) = if j = j' then 1 else 0
  min : ∀ 𝒳 : Set (Set (ArtinGaloisNs1088 (g + r))), 𝒳.Countable → (∀ X ∈ 𝒳, ∃ 𝔩 T, ArtinGaloisNs1668 𝔩 T ∧ X = submoduleAbsDef 𝔩 T) →
    (∀ T' ∈ absDef_574 g r, co M T' 𝒥.c₀ ≠ 0 →
      (∀ f, MatrixLinearNs1980 K f → f (F.linear_recurrence_le_lem (co M) 𝒥.c₀ T) = 0 → f (F.linear_recurrence_le_lem (co M) 𝒥.c₀ T') = 0) → T' ∈ ⋃₀ 𝒳) →
    ∃ X ∈ 𝒳, T ∈ X ∧ ∀ 𝔩, ArtinGaloisNs1668 𝔩 T → X ⊆ submoduleAbsDef 𝔩 T → ω ≤ finrankDef_12 (𝔩 ⊓ tensorLiouvilleDef_70 𝔲 T) T

theorem matrix_has_deriv_deriv_eq_lem (mvpoly_poly_eq_lem_1986 : WittSubspaceNs1172) (𝒥 : MatrixLinearNs166 g r M) {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {B : E → diffDerivDef_2 (g + r)} {w : E}
    (hB : AnalyticAt ℂ B w) (h : ∀ᶠ s in 𝓝 w, Matrix.of (B s) ∈ 𝒥.Ω) (k : polynomialRingsDef_280 𝒥) :
    AnalyticAt ℂ (fun s => 𝒥.η (Matrix.of (B s)) k) w ∧ ∀ y, HasDerivAt (fun t : ℂ => 𝒥.η (Matrix.of (B (w + t • y))) k)
      (derivDef_6 𝒥.η (Matrix.of (B w)) (Matrix.of (fderiv ℂ B w y)) k) 0 := by
  obtain ⟨m1, log_sum_prod_exists_lem, -, ψ, a1, a2⟩ := 𝒥.op _ h.self_of_nhds
  have hm := h.mono fun s hs => (𝒥.op _ hs).1
  obtain ⟨Ψ, p1, p2⟩ : ∃ Ψ : diffDerivDef_2 (g + r) → ℂ, AnalyticAt ℂ Ψ (B w) ∧
      ∀ᶠ T' : ArtinGaloisNs1088 (g + r) in 𝓝[absDef_574 g r] (Matrix.of (B w)), 𝒥.η T' k = Ψ T' := by
    rcases k with k | k | k
    · exact ⟨fun T' => T' k.1 k.2, analyticAt_pi_iff.1 (analyticAt_pi_iff.1
        (analyticAt_id : AnalyticAt ℂ (fun (T' : diffDerivDef_2 (g + r)) i j => T' i j) (B w)) k.1) k.2,
        Eventually.of_forall fun _ => rfl⟩
    · exact ⟨_, matrix_eq_lem_1788 mvpoly_poly_eq_lem_1986 m1 log_sum_prod_exists_lem k, Eventually.of_forall fun _ => rfl⟩
    · exact ⟨fun T' => ψ T' k, analyticAt_pi_iff.1 a1 k, a2.mono fun T' e => congrFun e k⟩
  have t : Tendsto (fun s => Matrix.of (B s)) (𝓝 w) (𝓝[absDef_574 g r] (Matrix.of (B w))) :=
    tendsto_nhdsWithin_iff.2 ⟨hB.continuousAt, hm⟩
  have e : (fun s => 𝒥.η (Matrix.of (B s)) k) =ᶠ[𝓝 w] Ψ ∘ B := t.eventually p2
  have matrix_linear_eq_lem_6810 := (p1.comp hB).congr e.symm
  refine ⟨matrix_linear_eq_lem_6810, fun y => ?_⟩
  have e2 : (fun t : ℂ => 𝒥.η (Matrix.of (B w) + t • Matrix.of (fderiv ℂ B w y)) k) =ᶠ[𝓝 0]
      fun t => Ψ (B w + t • fderiv ℂ B w y) :=
    (tendsto_eq_lem_534 m1 (matrix_deriv_prop_of_diff_lem hB.differentiableAt (hm.mono fun _ a => a.1) y)).eventually p2
  rw [derivDef_6, e2.deriv_eq, (has_deriv_deriv_eq_of_diff_lem_14 p1.differentiableAt _).deriv]
  have := has_deriv_deriv_eq_of_diff_lem_14 matrix_linear_eq_lem_6810.differentiableAt y
  rwa [e.fderiv_eq, fderiv_comp w p1.differentiableAt hB.differentiableAt] at this

theorem polynomial_rings_exists_lem_456 (G : PolynomialRingsStruct232) (l : coreArithmeticDef_1042) {𝔲 : Sub r} (hu : ∀ S ∈ 𝔲, S.IsSymm) {γ : IsMultiplicativeSpectrumPoint (g + r)} (hγ : MatrixLinearNs1276 γ)
    {T : ArtinGaloisNs1088 (g + r)} (hT : T ∈ absDef_574 g r) : (∃ 𝔩 T', ArtinGaloisNs1668 𝔩 T' ∧ arithmeticAction γ.1 '' submoduleAbsDef (tensorLiouvilleDef_70 𝔲 T) T = submoduleAbsDef 𝔩 T') ∧
    (T ∈ arithmeticAction γ.1 '' submoduleAbsDef (tensorLiouvilleDef_70 𝔲 T) T → arithmeticAction γ.1 '' submoduleAbsDef (tensorLiouvilleDef_70 𝔲 T) T ⊆ submoduleAbsDef (tensorLiouvilleDef_70 𝔲 T) T) := by
  have A := (((l.val_fld_3830 g r).2.2 T hT).2.2.2.2.2 𝔲 hu).1
  obtain ⟨t1, t2, matrix_linear_le_lem_2088, matrix_linear_lt_lem_352⟩ := (matrix_linear_dvd_lem_14 G l hγ (tensor_liouville_prop_lem_220 G l hγ 𝔲 hT)).2.2 T hT
  refine ⟨⟨_, _, t1 (A.matrix_linear_prop_lem_2132 l), matrix_linear_le_lem_2088⟩, fun h => ?_⟩
  rw [matrix_linear_le_lem_2088] at h ⊢
  have A' := (t2 A).artin_galois_iff_lem_678.1 h
  rw [← (t2 A).closed_eq_lem_28 A']
  refine ((l.val_fld_546 g r _ T (A'.matrix_linear_prop_lem_2132 l)).2.2.2.1 _ (A.matrix_linear_prop_lem_2132 l)).2.2.2.1.2 ?_
  rw [(t2 A).submodule_mem_lem_382 l A', matrix_linear_lt_lem_352]
  exact finrank_submodule_le_lem_6 (le_inf (sup_le (A'.matrix_linear_le_lem_1848 l) le_sup_right) le_rfl) T

def IsMvpolyPolyAnalyticEventuallyPred : Prop := ∀ {g r M : ℕ} {c : ℝ} {𝒯 : Finset (Finset (MatrixLinearNs1568 g M))}, CoreArithmeticNs3170 g M c 𝒯 →
  ∀ {𝔲 : Sub r} {D : TensorLiouvilleNs16 g r M 𝔲}, D.Spec → ∀ {𝔮 : Lie (g + r)}, subsetEqualIndicator g 𝔲 ≤ 𝔮 → ∀ {𝒮 : Set (MatrixLinearNs166 g r M)},
    (∀ T ∈ absDef_574 g r, ∃ 𝒥 ∈ 𝒮, T ∈ 𝒥.Ω) → ∀ {u : ℕ} {S : Fin u → MatrixLinearNs1734 r ℚ}, (∀ i, S i ∈ 𝔲) →
    (∀ a : Fin u → ℂ, ∑ i, a i • matrixMatrixDef_14 (submoduleMatrixMatrixDef_2 (S i)) = 0 → ∀ i, a i = 0) → ∀ {p : ArtinGaloisNs1088 (g + r)}, ConvexMeasureNs1540 𝔮 p →
      ∃ 𝒥 ∈ 𝒮, ∃ ω ∈ Set.Iic (finrankDef_12 𝔮 p), ∃ T x, Germ D 𝔮 p 𝒥.k₀ 𝒥 (D.mvpolyPolyIdealDef_142 p) ω S T x
end OptimalSubvarieties
