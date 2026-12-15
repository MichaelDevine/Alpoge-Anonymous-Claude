module

public import Proofs.ArtinGalois.ArtinGaloisNs1824ArtinGalois720
public import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2

@[expose] public section

noncomputable section
open scoped NumberField

namespace ArtinDedekindLSeries.ArtinGaloisNs66.ArtinGaloisNs344
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ}

def absDef_246 (G : CoreArithmeticNs3528 b c) (t : 𝓞 L) (y : ∀ k : ℕ, convexMeasureDef_696 D (G.CoreArithmeticNs3984 k)) : ℕ → 𝓞 L
  | 0 => t
  | j + 1 => core_arithmetic_iff_lem_206 b (zmodDef_370 b (G.CoreArithmeticNs3984 (G.n - (j + 1)))
      (core_arithmetic_iff_lem_206 b (y (G.n - (j + 1))) + G.π (G.n - (j + 1)) * absDef_246 G t y j))

theorem artin_galois_eq_lem_7004 (G : CoreArithmeticNs3528 b c) (top : towerBound → 𝓞 L) (ω : towerBound) (j : ℕ) :
    G.absDef_412 top j ω = absDef_246 G (top ω) (fun k => G.X k ω) j := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [CoreArithmeticNs3528.absDef_412, absDef_246, ih]

theorem artin_galois_eq_lem_2524 (G : CoreArithmeticNs3528 b c) (t : 𝓞 L) {y y' : ∀ k : ℕ, convexMeasureDef_696 D (G.CoreArithmeticNs3984 k)} {j : ℕ} (hj : j ≤ G.n)
    (h : ∀ m, G.n - j ≤ m → m < G.n → y m = y' m) : absDef_246 G t y j = absDef_246 G t y' j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have h' : ∀ m, G.n - j ≤ m → m < G.n → y m = y' m := fun m h1 h2 => h m (by omega) h2
    simp only [absDef_246, ih (by omega) h', h (G.n - (j + 1)) le_rfl (by omega)]

theorem artin_galois_eq_lem_178 (G : CoreArithmeticNs3528 b c) (t : 𝓞 L) (y : ∀ k : ℕ, convexMeasureDef_696 D (G.CoreArithmeticNs3984 k)) {k : ℕ} (hk : k < G.n) :
    absDef_246 G t y (G.n - k) = core_arithmetic_iff_lem_206 b (zmodDef_370 b (G.CoreArithmeticNs3984 k) (core_arithmetic_iff_lem_206 b (y k) + G.π k * absDef_246 G t y (G.n - (k + 1)))) := by
  obtain ⟨j, hj⟩ : ∃ j, G.n - k = j + 1 := ⟨G.n - k - 1, by omega⟩
  have hk' : k = G.n - (j + 1) := by omega
  have hj' : G.n - (k + 1) = j := by omega
  rw [hj, hj']
  subst hk'
  rfl

theorem artin_galois_eq_lem_1828 (G : CoreArithmeticNs3528 b c) (t : 𝓞 L) (y : ∀ k : ℕ, convexMeasureDef_696 D (G.CoreArithmeticNs3984 k)) {k : ℕ} (hk : k < G.n) :
    zmodDef_370 b (G.CoreArithmeticNs3984 k) (absDef_246 G t y (G.n - k)) = y k + zmodDef_370 b (G.CoreArithmeticNs3984 k) (G.π k * absDef_246 G t y (G.n - (k + 1))) := by
  rw [artin_galois_eq_lem_178 G t y hk, zmod_eq_lem_198, combinatorics_graph_eq_lem_3650, zmod_eq_lem_198]

def IsArtinGaloisLtPred70 (G : CoreArithmeticNs3528 b c) (x : (k : Fin G.n) → convexMeasureDef_696 D (G.CoreArithmeticNs3984 k)) : ∀ k : ℕ, convexMeasureDef_696 D (G.CoreArithmeticNs3984 k) :=
  fun k => if h : k < G.n then x ⟨k, h⟩ else 0

def val_exists_lem (G : CoreArithmeticNs3528 b c) (t : 𝓞 L) (x : (k : Fin G.n) → convexMeasureDef_696 D (G.CoreArithmeticNs3984 k)) : (k : Fin G.n) → convexMeasureDef_696 D (G.CoreArithmeticNs3984 k) :=
  fun k => zmodDef_370 b (G.CoreArithmeticNs3984 k) (absDef_246 G t (IsArtinGaloisLtPred70 G x) (G.n - k))

theorem inj_eq_lem_242 (G : CoreArithmeticNs3528 b c) (t : 𝓞 L) : Function.Injective (val_exists_lem G t) := by
  intro x x' hx
  have key : ∀ k : Fin G.n, absDef_246 G t (IsArtinGaloisLtPred70 G x) (G.n - k) = absDef_246 G t (IsArtinGaloisLtPred70 G x') (G.n - k) := by
    intro k
    have e := congrFun hx k
    simp only [val_exists_lem, artin_galois_eq_lem_178 G t _ k.2, zmod_eq_lem_198] at e ⊢
    rw [e]
  have artin_galois_eq_lem_4406 : ∀ k : Fin G.n,
      absDef_246 G t (IsArtinGaloisLtPred70 G x) (G.n - (k + 1)) = absDef_246 G t (IsArtinGaloisLtPred70 G x') (G.n - (k + 1)) := by
    intro k
    by_cases hk : (k : ℕ) + 1 < G.n
    · exact key ⟨k + 1, hk⟩
    · have h0 : G.n - (k + 1) = 0 := by omega
      rw [h0]
      rfl
  funext k
  have e := congrFun hx k
  simp only [val_exists_lem] at e
  rw [artin_galois_eq_lem_1828 G t (IsArtinGaloisLtPred70 G x) k.2, artin_galois_eq_lem_1828 G t (IsArtinGaloisLtPred70 G x') k.2, artin_galois_eq_lem_4406 k] at e
  have e' := add_right_cancel e
  simpa [IsArtinGaloisLtPred70, k.2] using e'

end ArtinDedekindLSeries.ArtinGaloisNs66.ArtinGaloisNs344

namespace ArtinDedekindLSeries.ArtinGaloisNs66.ArtinGaloisNs2826
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative ArtinDedekindLSeries.ArtinGaloisNs66 ArtinDedekindLSeries.ArtinGaloisNs66.ArtinGaloisNs1824

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_eq_lem_3222 (w : CombinatoricsGraphNs232 L) (G : CoreArithmeticNs3528 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) w.artinGaloisDef_1328)
    (ComplexAnalyticNs166 : towerBound → convexMeasureDef_696 w.D (((G.q₀ : ℕ) ^ (2 * G.e * G.n) * G.R' : ℕ))) (h_supp_mem_hyp_58 : ComplexAnalyticNs166 = G.R ∨ ∃ j < G.N, ComplexAnalyticNs166 = G.CoreArithmeticNs286 j)
    (c' : ℤ) : MatrixLinearNs1134 fun o (k : Fin G.n) => zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (G.CoreArithmeticNs3984 k) (G.small (zmodDef_248 w c' ComplexAnalyticNs166) k o) := by
  classical
  let E : towerBound → ((k : Fin G.n) → convexMeasureDef_696 w.D (G.CoreArithmeticNs3984 k)) := fun ω k => G.X k ω
  have hU : PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs1134 (PlacedTensorLiouville.MatrixLinearNs370.mvpoly_poly_eq_lem_28 E (fun ω => (G.Z ω, G.R ω, fun j : Fin G.N => (G.CoreArithmeticNs286 j ω, G.MatrixLinearNs332 j ω)))) := G.deriv_norm_eventually_lem
  obtain ⟨hE, -, hI⟩ := PlacedTensorLiouville.MatrixLinearNs370.convex_measure_iff_lem_102.1 hU
  have h_step_hyp_26658 : PlacedTensorLiouville.MatrixLinearNs370.Indep E ComplexAnalyticNs166 := by
    refine PlacedTensorLiouville.MatrixLinearNs370.Indep.mono hI (PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 E) ?_
    intro ω ω' h
    rcases h_supp_mem_hyp_58 with rfl | ⟨j, hj, rfl⟩
    · exact congrArg (fun t => t.2.1) h
    · exact congrArg (fun t => (t.2.2 ⟨j, hj⟩).1) h
  let e : convexMeasureDef_696 w.D ((G.q₀ : ℕ) ^ (2 * G.e * G.n) * G.R') →
      ((k : Fin G.n) → convexMeasureDef_696 w.D (G.CoreArithmeticNs3984 k)) ≃ ((k : Fin G.n) → convexMeasureDef_696 w.D (G.CoreArithmeticNs3984 k)) := fun z =>
    Equiv.ofBijective (ArtinGaloisNs344.val_exists_lem G ((c' : 𝓞 L) * core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) z))
      (ArtinGaloisNs344.inj_eq_lem_242 G _).bijective_of_finite
  have h_coeff_eq_hyp_48 := (PlacedTensorLiouville.MatrixLinearNs370.Indep.wittSubspaceDef_454 hE h_step_hyp_26658 e).1
  convert h_coeff_eq_hyp_48 using 1
  funext o k
  show zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (G.CoreArithmeticNs3984 k) (G.small (zmodDef_248 w c' ComplexAnalyticNs166) k o) =
    ArtinGaloisNs344.val_exists_lem G ((c' : 𝓞 L) * core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (ComplexAnalyticNs166 o)) (E o) k
  simp only [ArtinGaloisNs344.val_exists_lem, CoreArithmeticNs3528.small, ArtinGaloisNs344.artin_galois_eq_lem_7004]
  congr 1
  exact ArtinGaloisNs344.artin_galois_eq_lem_2524 G _ (by omega) (fun m _ hm => by simp [ArtinGaloisNs344.IsArtinGaloisLtPred70, hm, E])

end ArtinDedekindLSeries.ArtinGaloisNs66.ArtinGaloisNs2826
