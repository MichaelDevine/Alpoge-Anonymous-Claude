import Proofs.SchemesCurves.AbelianHeightsNs338SchemesCurves1304
import Proofs.CoreArithmetic.AbelianHeightsNs338CoreArithmeticStruct298
import Proofs.CombinatoricsGraph.TorusFourierNs22CombinatoricsGraphEq
import Proofs.ArtinGalois.TorusFourierNs22ArtinGaloisLe

section

section
open ExplicitBounds.PolynomialRingsNs24 ExplicitBounds.TorusFourierNs22
open Matrix Module
noncomputable section
namespace ExplicitBounds.AbelianVariety.AbelianHeightsNs338

variable {K M L : artinGaloisDef_1604} [NumberField K] [NumberField M] [NumberField L] {A : SchemesCurvesPointsNs K}
    {e : artinGaloisDef_782 →+* ℂ}
  {ε : ℚ → artinGaloisDef_782} {g l : ℕ} {X : MatrixLinearStruct148 M e ε (Fin g)}
    {π : WittSubspaceStruct296 (Fin g) →+ SchemesCurvesStruct92 A} {n ι : Type} [Fintype n]
  [DecidableEq n] [Fintype ι] {W : Matrix n n ℂ} {φ : ι → WittSubspaceStruct296 n →ₗ[ℚ] WittSubspaceStruct296 (Fin g)}

structure ArtinGaloisNs3006 (X : MatrixLinearStruct148 M e ε (Fin g))
    (π : WittSubspaceStruct296 (Fin g) →+ SchemesCurvesStruct92 A) (W : Matrix n n ℂ)
    (φ : ι → WittSubspaceStruct296 n →ₗ[ℚ] WittSubspaceStruct296 (Fin g)) (l : ℕ) : Prop where
  abs_lt_lem_418 : ArtinGaloisNs292 A X π
  sg : ComplexAnalyticNs12 W
  iso : CombinatoricsGraphNs302 W X.Ω φ l
  combinatorics_graph_eq_lem_462 : ∀ x : ι → WittSubspaceStruct296 (Fin g), ∃ a, ∀ i, φ i a = x i
  low : ∀ a, (∀ i, π (φ i a) = 0) → a ∈ submoduleMatrixPrimeDef n
  up : ∀ a ∈ submoduleMatrixPrimeDef n, ∀ i, π (l • φ i a) = 0

def IsArtinGaloisPropPred144 (ε : ℚ → artinGaloisDef_782) (π : WittSubspaceStruct296 (Fin g) →+ SchemesCurvesStruct92 A) (φ : ι →
    WittSubspaceStruct296 n →ₗ[ℚ] WittSubspaceStruct296 (Fin g)) (γ : primeDef_158 K) :
    Prop :=
  IsMatrixLinearEqZeroPred2 A ε γ ∧ ∃ c : ℕ, c ≠ 0 ∧
    ∀ (N : ℕ) (U : WittSubspaceStruct296 (Fin g) →ₗ[ℚ] WittSubspaceStruct296 (Fin g)), c ∣ N →
    (∀ a, π (N • a) = 0 → γ • π a = π (U a) ∧
      ∀ b, π (N • b) = 0 → γ.1 (ε (wittSubspaceDef_194 a b)) = ε (wittSubspaceDef_194 (U a) (U b))) →
    ∃ U' : WittSubspaceStruct296 n →ₗ[ℚ] WittSubspaceStruct296 n, (∀ i a, φ i (U' a) = U (φ i a)) ∧
      ∀ a, 8 • a ∈ submoduleMatrixPrimeDef n → U' a - a ∈ submoduleMatrixPrimeDef n

def IsPrimeLtPred12 {C : Type} [AddCommGroup C] (w : primeDef_158 K → C → C) (m : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (i : artinGaloisDef_782 →+* PadicAlgCl p) (γ : primeDef_158 K), m < p →
    IsPrimePropPred8 i 1 γ.1 →
    ∀ (N : ℕ) y, ¬ p ∣ N → N • y = 0 → w γ y = y

end ExplicitBounds.AbelianVariety.AbelianHeightsNs338

end

end

section
open ExplicitBounds.PolynomialRingsNs24 ExplicitBounds.TorusFourierNs22
open Matrix Module
noncomputable section
namespace ExplicitBounds.AbelianVariety.AbelianHeightsNs338

variable {K M : artinGaloisDef_1604} {A B C : SchemesCurvesPointsNs K} {e : artinGaloisDef_782 →+* ℂ} {ε : ℚ →
    artinGaloisDef_782} {g : ℕ} {π : WittSubspaceStruct296 (Fin g) →+ SchemesCurvesStruct92 A}
variable {l : ℕ}

theorem prod_eq_of_matrix_lem_4 {n n' ι : Type} [Fintype n] [DecidableEq n] [Fintype n']
    [DecidableEq n'] [Fintype ι]
    {Ω : Matrix n n ℂ} {Ω' : Matrix n' n' ℂ} {φ : ι → WittSubspaceStruct296 n →ₗ[ℚ] WittSubspaceStruct296 n'} {N : ℕ}
      (h : CombinatoricsGraphNs302 Ω Ω' φ N)
    (h_step_hyp_61992 : ComplexAnalyticNs12 Ω) (h_step_hyp_31450 : ComplexAnalyticNs12 Ω') :
      ∃ T : ι → MatrixStruct42 n → MatrixStruct42 n', (∀ i a, T i (wittSubspaceDef_998 a) = wittSubspaceDef_998 (φ i a)) ∧
      ∀ F, ComplexAnalyticNs112 Ω' 1 F → ComplexAnalyticNs112 Ω 1 (fun a => ∏ i, F (T i a)) ∧ ∀ w,
        (∀ i, complex_analytic_prop_lem_48 1 (wittSubspaceDef_998 (φ i w)) F = F) →
        complex_analytic_prop_lem_48 1 (wittSubspaceDef_998 w) (fun a => ∏ i, F (T i a)) = fun a => ∏ i, F (T i a) := by
  choose T hT using fun i => combinatorics_graph_eq_lem_2042 (φ i)
  choose A hA using h.lin
  have s : ∀ x y, ∑ i, wittSubspaceDef_82 (T i x) (T i y) = wittSubspaceDef_82 x y :=
    fun x y => core_arithmetic_exists_lem_1378.induction_on₂
    (p := fun x y => ∑ i, wittSubspaceDef_82 (T i x) (T i y) = wittSubspaceDef_82 x y)
    (isClosed_eq (by unfold wittSubspaceDef_82; fun_prop) (by
      unfold wittSubspaceDef_82; fun_prop)) (fun a b => by
      simp only [hT, core_arithmetic_eq_lem_8998]
      exact_mod_cast h.sum a b) x y
  refine ⟨fun i => T i, hT, fun u hu => ⟨ComplexAnalyticNs112.sum_prod_mem_of_mvpoly_poly_lem h_step_hyp_61992 (l := fun _ => 1) (fun _ =>
    h_step_hyp_31450)
    (fun _ => hu) (fun i => (T i).toLinearMap) A (fun i x => core_arithmetic_exists_lem_1378.induction_on
      (p := fun x => matrixDef_640 Ω' (T i x) = A i *ᵥ matrixDef_640 Ω x) x
      (isClosed_eq (by unfold matrixDef_640 matrixDef_856; fun_prop) (by
        unfold matrixDef_640 matrixDef_856; fun_prop)) fun a => by
        rw [hT, hA]) (by simpa using s), fun w hw => funext fun x => ?_⟩⟩
  rw [complex_analytic_prop_lem_48, ← s, Complex.ofReal_sum, Finset.mul_sum,
    show ∀ f : ι → ℂ, wittSubspaceDef_304 (∑ i, f i) = ∏ i, wittSubspaceDef_304 (f i) from fun f => by
      rw [wittSubspaceDef_304, Finset.mul_sum, Complex.exp_sum]; rfl, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  beta_reduce
  rw [map_add, hT]
  exact congrFun (hw i) _

end ExplicitBounds.AbelianVariety.AbelianHeightsNs338

end

end

section
open ExplicitBounds.PolynomialRingsNs24 ExplicitBounds.TorusFourierNs22
open Matrix Module
noncomputable section
namespace ExplicitBounds.AbelianVariety.AbelianHeightsNs338

variable {K M L : artinGaloisDef_1604} [NumberField K] [NumberField M] [NumberField L] {A : SchemesCurvesPointsNs K}
    {e : artinGaloisDef_782 →+* ℂ}
  {ε : ℚ → artinGaloisDef_782} {g l : ℕ} {X : MatrixLinearStruct148 M e ε (Fin g)}
    {π : WittSubspaceStruct296 (Fin g) →+ SchemesCurvesStruct92 A} {n ι : Type} [Fintype n]
  [DecidableEq n] [Fintype ι] {W : Matrix n n ℂ} {φ : ι → WittSubspaceStruct296 n →ₗ[ℚ] WittSubspaceStruct296 (Fin g)}

theorem ArtinGaloisNs3006.artin_galois_exists_lem_450 (z : ArtinGaloisNs3006 X π W φ l) :
    ∃ c θ, MatrixStruct30 e W c ε θ ∧ ∀ γ : primeDef_158 K, IsArtinGaloisPropPred144 ε π φ γ → ∀ N : ℕ, N ≠ 0 →
      ∃ U, IsWittSubspacePropPred48 ε θ γ.1 N U ∧
      ∀ a, N • a ∈ submoduleMatrixPrimeDef _ → ∀ i, γ • π (φ i a) = π (φ i (U a)) := by
  classical
  have h := z.abs_lt_lem_418
  have s := z.sg
  have iso := z.iso
  obtain ⟨d₀, G, y2⟩ :
    ∃ (d : ℂ) (G : WittSubspaceStruct296 n → artinGaloisDef_782), ∀ a, matrixDef_518 W (wittSubspaceDef_998 a) = d * e (G a) :=
    let ⟨_, _, d, _, _, k⟩ := iso.sum_exists_lem_238 s X.finrankDef_12
    ⟨d, _, k⟩
  obtain ⟨β, hβ⟩ := combinatorics_graph_ne_zero_lem_124 ⟨s, X.finrankDef_12.ex, y2⟩ 0
  have mvpoly_poly_eq_lem_1986 := matrix_linear_mem_lem_1900 two_ne_zero β
  generalize wittSubspaceDef_624 β = b at mvpoly_poly_eq_lem_1986 hβ
  have matrixLinearDef_936 : G b ≠ 0 := fun z => hβ (by simp [combinatoricsGraphDef_570, z])
  obtain ⟨c, θ, finrankDef_12, h_le_hyp_7984⟩ : ∃ c θ, MatrixStruct30 e W c ε θ ∧ θ b = 1 :=
    ⟨d₀ * e (G b), fun a => G a / G b,
    ⟨s, X.finrankDef_12.ex, fun a => by rw [y2, mul_assoc, ← map_mul, mul_div_cancel₀ _ matrixLinearDef_936]⟩, div_self matrixLinearDef_936⟩
  have c0 := left_ne_zero_of_mul (combinatorics_graph_ne_zero_lem_124 finrankDef_12 0).choose_spec
  have t' : ArtinGaloisNs1016 2 ε θ := ArtinGaloisNs1016.matrix_linear_prop_of_mvpoly_poly_lem e.injective (RingHom.id _) c0 (by
    convert schemes_curves_eq_lem_1198 s two_ne_zero using 2
    exacts [finrankDef_12.ex _, (finrankDef_12.mvpolyPolyDef_720 _).symm])
  obtain ⟨R, r₁, r₂⟩ := prod_eq_of_matrix_lem_4 iso s X.finrankDef_12.sg
  refine ⟨c, θ, finrankDef_12, fun γ ⟨f, k, linear_recurrence_eq_lem_476, hk⟩ N MatrixLinearNs996 => ?_⟩
  have : Countable artinGaloisDef_782 := Cardinal.mk_le_aleph0_iff.1 (by
    have : Algebra.IsAlgebraic ℚ artinGaloisDef_782 := AlgebraicClosure.isAlgebraic ℚ
    exact (Algebra.IsAlgebraic.cardinalMk_le_max ℚ artinGaloisDef_782).trans (by simp))
  obtain ⟨σ, hσ⟩ := polynomial_rings_eq_lem_1550 e (e.comp (γ.1 : artinGaloisDef_782 →+* artinGaloisDef_782))
  replace hσ : ∀ x, σ (e x) = e (γ.1 x) := hσ
  obtain ⟨F, f₁, f₂, f₃⟩ := h.matrix_linear_prop_lem_606 f
  have convexMeasureDef_642 := iso.ne
  obtain ⟨J, matrix_eq_zero_lem_168⟩ : ∃ J, J = 16 * l * N := ⟨_, rfl⟩
  obtain ⟨U, d, hU⟩ := f₃ (k * (l * J)) (by rw [matrix_eq_zero_lem_168]; positivity)
  obtain ⟨U', pu, fx⟩ := hk _ U (dvd_mul_right _ _) fun a m => ⟨(hU a m).1, (hU a m).2.2⟩
  have lv : ∀ a, J • a ∈ submoduleMatrixPrimeDef _ → ∀ i, π ((k * (l * J)) • φ i a) = 0 := fun a m i => by
    rw [mul_smul, map_nsmul, mul_smul, ← map_nsmul (φ i),
      show π (l • φ i _) = 0 from z.up _ m i, smul_zero]
  have ul : ∀ a ∈ submoduleMatrixPrimeDef _, U' a ∈ submoduleMatrixPrimeDef _ :=
    fun a m => by simpa using add_mem (fx a (nsmul_mem m 8)) m
  have sum_eq_lem_1098 := sum_prod_mem_lem_112 t' (Finset.univ : Finset ι)
  have sg : ∀ a, J • a ∈ submoduleMatrixPrimeDef _ → ∀ a', J • a' ∈ submoduleMatrixPrimeDef _ →
    γ.1 (ε (wittSubspaceDef_194 a a')) = ε (wittSubspaceDef_194 (U' a) (U' a')) :=
    fun a m a' m' => by
      rw [← iso.sum, ← iso.sum (U' a), sum_eq_lem_1098, sum_eq_lem_1098, map_prod]
      exact Finset.prod_congr rfl fun i _ => by
        rw [pu, pu, (hU _ (lv a m i)).2.2 _ (lv a' m' i)]
  obtain ⟨V', hV⟩ := combinatorics_graph_eq_lem_2042 U'
  have m0 : 16 * l ≠ 0 := by positivity
  have := NeZero.mk m0
  have matrix_linear_iff_lem_120 : ∀ x, ∃ a ∈ submoduleMatrixPrimeDef n, wittSubspaceDef_998 a = wittSubspaceDef_170 x := fun x =>
    (complex_analytic_exists_lem_112 (core_arithmetic_prop_lem_2208 x)).imp fun a k =>
      ⟨complex_analytic_iff_lem_10.2 ⟨x, k⟩, k⟩
  have artinGaloisDef_1498 : 16 * l ∣ J := matrix_eq_zero_lem_168 ▸ dvd_mul_right _ _
  obtain ⟨d', hd⟩ := complex_analytic_prop_of_matrix_lem (σ := σ) (m := 16 * l) s s ⟨8 * l, by
    ring⟩ (r₂ _ X.finrankDef_12.sg.complex_analytic_prop_lem_72).1
    (r₂ F f₁).1 (by
      obtain ⟨β, k⟩ := combinatorics_graph_ne_zero_lem_124 X.finrankDef_12 0
      obtain ⟨a, ha⟩ := z.combinatorics_graph_eq_lem_462 fun _ => wittSubspaceDef_624 β
      refine Function.ne_iff.2 ⟨wittSubspaceDef_998 a, Finset.prod_ne_zero_iff.2 fun i _ => ?_⟩
      rw [r₁, ha, X.finrankDef_12.mvpolyPolyDef_720]
      intro o
      refine k ?_
      rw [combinatoricsGraphDef_570, map_mul, mul_left_comm, zero_add, o, mul_zero])
    (fun x => by
      obtain ⟨a, m, q⟩ := matrix_linear_iff_lem_120 x
      rw [← q, ← combinatorics_graph_eq_lem_2096]
      refine (r₂ _ X.finrankDef_12.sg.complex_analytic_prop_lem_72).2 _ fun i => ?_
      obtain ⟨y, p⟩ := complex_analytic_iff_lem_10.1 (nsmul_mem (iso.den i a m) 8)
      rw [map_nsmul, show 16 * l = 2 * (8 * l) by
        ring, mul_smul, combinatorics_graph_eq_lem_2096, mul_smul, p]
      exact combinatorics_graph_eq_lem_6366 X.finrankDef_12.sg y)
    (fun x => by
      obtain ⟨a, m, q⟩ := matrix_linear_iff_lem_120 x
      rw [← q, ← combinatorics_graph_eq_lem_2096]
      refine (r₂ F f₁).2 _ fun i => ?_
      rw [map_nsmul, mul_smul]
      exact f₂ _ (z.up a m i))
    V'.toLinearMap (((submoduleMatrixPrimeDef _).comap (nsmulAddMonoidHom J)).map
      coreArithmeticDef_580.toAddMonoidHom)
    (c := ∏ _i : ι, σ X.c * d)
    (fun x => by
      obtain ⟨a, m, q⟩ := matrix_linear_iff_lem_120 x
      obtain ⟨a, rfl⟩ := matrix_linear_exists_lem_1340 two_ne_zero a
      obtain ⟨y, p⟩ :=
        complex_analytic_iff_lem_10.1 (fx a (complex_analytic_mem_lem_52 (by
          decide) m))
      refine ⟨y, ?_⟩
      rw [core_arithmetic_lt_lem_298, core_arithmetic_eq_zero_lem_986, ← p, ← q, Int.cast_ofNat,
        ← Nat.cast_ofNat (R := ℝ), ← combinatorics_graph_eq_lem_2096,
        ← core_arithmetic_eq_lem_4126, smul_sub, add_sub_cancel, ← map_nsmul]
      exact hV _)
    (fun x x' p => by
      obtain ⟨a, m, q⟩ := matrix_linear_iff_lem_120 x
      obtain ⟨a', m', q'⟩ := matrix_linear_iff_lem_120 x'
      obtain ⟨a, rfl⟩ := matrix_linear_exists_lem_1340 m0 a
      rw [← q, ← q', ← combinatorics_graph_eq_lem_2096] at p
      obtain rfl : U' a = a' := nsmul_right_injective m0
        ((map_nsmul U' _ _).symm.trans (inj_eq_lem_38 ((hV _).symm.trans p)))
      obtain ⟨y, o⟩ :=
        complex_analytic_iff_lem_10.1 (matrix_linear_mem_lem_728
        (a := a) fun w n => by
        obtain ⟨j, hj⟩ := complex_analytic_eq_lem_670 m' (ul w n)
        have u := congrArg (fun t => t * t) (sg a (complex_analytic_mem_lem_52 artinGaloisDef_1498 m) w
          (nsmul_mem n _))
        beta_reduce at u
        rw [← map_mul, ← t'.add, ← t'.add, hj, ← two_mul (j : ℚ), matrix_linear_eq_lem_7392 t',
          map_eq_one_iff _
          γ.1.injective] at u
        obtain ⟨i, hi⟩ := complex_analytic_eq_lem_766 (r := (wittSubspaceDef_194 a w : ℚ)) (by
          rw [← map_one e, ← u, finrankDef_12.ex]
          push_cast
          rw [two_mul])
        exact ⟨i, by exact_mod_cast hi⟩)
      exact ⟨y, by rw [← q, combinatorics_graph_eq_lem_2096, o]⟩)
    (by
      rintro _ ⟨a, m, rfl⟩
      change σ (∏ i, matrixDef_518 X.Ω (R i (wittSubspaceDef_998 a))) = _ * ∏ i, F (R i (V' (wittSubspaceDef_998 a)))
      rw [hV, map_prod, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => by
        rw [r₁, r₁, X.finrankDef_12.mvpolyPolyDef_720, map_mul, hσ, (hU _ (lv a m i)).2.1, pu, mul_assoc])
    (by
      rintro _ ⟨a, m, rfl⟩ _ ⟨a', m', rfl⟩
      change σ (wittSubspaceDef_304 (wittSubspaceDef_82 (wittSubspaceDef_998 a) (wittSubspaceDef_998 a'))) = wittSubspaceDef_304
        (wittSubspaceDef_82 (V' (wittSubspaceDef_998 a)) (V' (wittSubspaceDef_998 a')))
      rw [hV, hV, core_arithmetic_eq_lem_8998, core_arithmetic_eq_lem_8998, Complex.ofReal_ratCast,
        Complex.ofReal_ratCast, ← finrankDef_12.ex, ← finrankDef_12.ex,
        hσ, sg a m a' m'])
    (fun x => (matrix_linear_iff_lem_120 x).imp fun a k => ⟨nsmul_mem k.1 J, k.2⟩)
    fun β => ⟨wittSubspaceDef_624 β,
      complex_analytic_mem_lem_52 artinGaloisDef_1498 (matrix_linear_mem_lem_1900 m0 β),
      complex_analytic_eq_lem_890 β⟩
  have key : ∀ a, J • a ∈ submoduleMatrixPrimeDef _ → σ c * e (γ.1 (θ a)) = d' * c * e (θ (U' a)) :=
    fun a m => by
    have : σ (matrixDef_518 W (wittSubspaceDef_998 a)) = d' * matrixDef_518 W (V' (wittSubspaceDef_998 a)) :=
      hd _ ⟨a, m, rfl⟩
    rwa [hV, finrankDef_12.mvpolyPolyDef_720, finrankDef_12.mvpolyPolyDef_720, map_mul, hσ, ← mul_assoc] at this
  have linear_recurrence_eq_lem_476 := key b (complex_analytic_mem_lem_52 (Dvd.dvd.trans ⟨8 * l, by ring⟩ artinGaloisDef_1498) mvpoly_poly_eq_lem_1986)
  obtain ⟨w, abelianHeightsDef_260, complexAnalyticDef_38, complexAnalyticDef_128⟩ := matrix_linear_exists_lem_262 t' two_ne_zero fx mvpoly_poly_eq_lem_1986
  rw [complexAnalyticDef_38, t'.convex_measure_exists_lem_240 b w abelianHeightsDef_260, complexAnalyticDef_128, h_le_hyp_7984, one_mul, map_one, map_one, mul_one, mul_one] at linear_recurrence_eq_lem_476
  have up : ∀ {a : WittSubspaceStruct296 n}, N • a ∈ submoduleMatrixPrimeDef _ → J • a ∈ submoduleMatrixPrimeDef _ :=
    complex_analytic_mem_lem_52 (matrix_eq_zero_lem_168 ▸ dvd_mul_left _ _)
  refine ⟨U', ⟨ul, fun a m => ⟨e.injective (mul_left_cancel₀ ((_root_.map_ne_zero σ).2 c0) ?_),
    fun a' m' => sg a (up m) a' (up m')⟩⟩, fun a m i => (hU _ (lv a (up m) i)).1.trans
      (congrArg π (pu i a).symm)⟩
  rw [key a (up m), linear_recurrence_eq_lem_476]

end ExplicitBounds.AbelianVariety.AbelianHeightsNs338

end

end

section
open ExplicitBounds.PolynomialRingsNs24 ExplicitBounds.TorusFourierNs22
open Matrix Module
noncomputable section
namespace ExplicitBounds.AbelianVariety.AbelianHeightsNs338

variable {K M L : artinGaloisDef_1604} [NumberField K] [NumberField M] [NumberField L] {A : SchemesCurvesPointsNs K}
    {e : artinGaloisDef_782 →+* ℂ}
  {ε : ℚ → artinGaloisDef_782} {g l : ℕ} {X : MatrixLinearStruct148 M e ε (Fin g)}
    {π : WittSubspaceStruct296 (Fin g) →+ SchemesCurvesStruct92 A} {n ι : Type} [Fintype n]
  [DecidableEq n] [Fintype ι] {W : Matrix n n ℂ} {φ : ι → WittSubspaceStruct296 n →ₗ[ℚ] WittSubspaceStruct296 (Fin g)}
omit [NumberField K] [NumberField M]

theorem ArtinGaloisNs292.artin_galois_eq_lem_5934 (h : ArtinGaloisNs292 A X π) (convexMeasureDef_642 : l ≠ 0)
    (k : ∀ a ∈ submoduleMatrixPrimeDef _, π (l • a) = 0) :
    ArtinGaloisNs3006 X π X.Ω (fun _ : Unit => .id) l :=
  ⟨h, X.finrankDef_12.sg, ⟨fun _ => matrix_eq_lem_2136, by simp, convexMeasureDef_642, fun _ _ q => nsmul_mem q _⟩,
    fun x => ⟨x (), fun _ => rfl⟩, fun _ q => h.ker.1 (q ()), fun a q _ => k a q⟩

theorem ArtinGaloisNs292.artin_galois_eq_lem_5018 (h : ArtinGaloisNs292 A X π) (convexMeasureDef_642 : l ≠ 0)
    (k : ∀ a ∈ submoduleMatrixPrimeDef _, π (l • a) = 0) {γ : primeDef_158 K}
    (r : γ.1 (ε (1 / 8)) = ε (1 / 8)) (f : ∀ P : SchemesCurvesStruct92 A, (8 * l) • P = 0 → γ • P = P) :
    IsArtinGaloisPropPred144 ε π (fun _ : Unit => .id) γ := by
  refine ⟨⟨fun P q => f P (by rw [mul_comm, mul_smul, q, smul_zero]), r⟩, 8 * l, by positivity,
    fun N U ⟨d, hd⟩ u => ⟨U, fun _ _ => rfl, fun a q => h.ker.1 ?_⟩⟩
  have : (8 * l) • π a = 0 := by rw [← map_nsmul, mul_comm, mul_smul, k _ q]
  rw [AddMonoidHom.mem_ker, map_sub, ← (u a (by
    rw [map_nsmul, hd, mul_comm, mul_smul, this, smul_zero])).1, f _ this, sub_self]

end ExplicitBounds.AbelianVariety.AbelianHeightsNs338

end

end

section
open ExplicitBounds.WittSubspaceNs492 ExplicitBounds.PolynomialRingsNs24 ExplicitBounds.TorusFourierNs22
open Matrix Module
noncomputable section
namespace ExplicitBounds.AbelianVariety.AbelianHeightsNs338

variable {K M : artinGaloisDef_1604} {A : SchemesCurvesPointsNs K} {e : artinGaloisDef_782 →+* ℂ} {ε : ℚ →
    artinGaloisDef_782} {g : ℕ} {X : MatrixLinearStruct148 M e ε (Fin g)}
  {π : WittSubspaceStruct296 (Fin g) →+ SchemesCurvesStruct92 A} {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n']
    [DecidableEq n']

theorem artin_galois_exists_lem_952 {L : AddSubgroup (WittSubspaceStruct296 n)} (h : L ≤ submoduleMatrixPrimeDef n) {m : ℕ}
    (m0 : m ≠ 0)
    (k : ∀ a ∈ submoduleMatrixPrimeDef n, m • a ∈ L) : ∃ T l, CoreArithmeticNs314 L T l ∧
      ∃ i, ∀ a, T.symm (matrixLinearDef_700 (m := fun _ : Fin 8 => n) i a) ∈ submoduleMatrixPrimeDef _ → a ∈ L := by
  obtain ⟨A, s, a₁, a₂, e⟩ := matrix_exists_lem_214 m0
  let σ : Fin 4 ⊕ Fin 4 ≃ Fin 8 := finSumFinEquiv
  let p : WittSubspaceStruct296 (CoreArithmeticStruct298 n) →ₗ[ℚ] Fin 4 → WittSubspaceStruct296 n :=
    LinearMap.pi fun i => IsMatrixLinearEqPred254 (σ (.inl i))
  let q : WittSubspaceStruct296 (CoreArithmeticStruct298 n) →ₗ[ℚ] Fin 4 → WittSubspaceStruct296 n :=
    LinearMap.pi fun i => IsMatrixLinearEqPred254 (σ (.inr i))
  have all : ∀ {P : WittSubspaceStruct296 n → Prop} {a : WittSubspaceStruct296 (CoreArithmeticStruct298 n)}, (∀ i, P (p a i)) →
    (∀ i, P (q a i)) →
      ∀ i, P (IsMatrixLinearEqPred254 i a) := fun h₁ h₂ i => by
    obtain ⟨i | i, rfl⟩ := σ.surjective i
    exacts [h₁ i, h₂ i]
  have mvpoly_poly_ideal_mem_lem_34 : ∀ u v, ∃ a, p a = u ∧ q a = v := fun u v =>
    ⟨matrixLinearDef_798 fun i => Sum.elim u v (σ.symm i), funext fun i => congrArg (Sum.elim u v)
      (σ.symm_apply_apply (.inl i)), funext fun i => congrArg (Sum.elim u v)
      (σ.symm_apply_apply (.inr i))⟩
  have sp : ∀ a b, wittSubspaceDef_194 a b = matrixSumDef_14 (p a) (p b) + matrixSumDef_14 (q a) (q b) :=
    fun a b => by
    rw [sum_eq_lem_1352, ← σ.sum_comp, Fintype.sum_sum_type, sum_eq_lem_2536,
      sum_eq_lem_2536]
    rfl
  let r := q - matrixDef_22 A ∘ₗ p
  let L' : AddSubgroup (WittSubspaceStruct296 (CoreArithmeticStruct298 n)) :=
    { carrier := {a | (∀ i, p a i ∈ coreArithmeticDef_1518 L) ∧ ∀ i, r a i ∈ L}
      zero_mem' := by
        rw [Set.mem_ofPred_eq, map_zero, map_zero]
        exact ⟨fun _ => zero_mem _, fun _ => zero_mem _⟩
      add_mem' := fun x y => by
        rw [Set.mem_ofPred_eq, map_add, map_add]
        exact ⟨fun i => add_mem (x.1 i) (y.1 i), fun i => add_mem (x.2 i) (y.2 i)⟩
      neg_mem' := fun x => by
        rw [Set.mem_ofPred_eq, map_neg, map_neg]
        exact ⟨fun i => neg_mem (x.1 i), fun i => neg_mem (x.2 i)⟩ }
  have le : L ≤ coreArithmeticDef_1518 L :=
    fun a p b q => matrix_linear_eq_lem_7478 (h p) (h q)
  have low : ∀ a, (∀ i, IsMatrixLinearEqPred254 i a ∈ L) → a ∈ L' := fun a x =>
    ⟨fun i => le (x _), fun i => sub_mem (x _) (core_arithmetic_mem_of_matrix_lem_58 A (u := p a) (fun i => x _) i)⟩
  have up : ∀ a ∈ L', ∀ i, m • IsMatrixLinearEqPred254 i a ∈ submoduleMatrixPrimeDef n := fun a x =>
    all (P := fun y => m • y ∈ submoduleMatrixPrimeDef n) (fun i =>
      core_arithmetic_mem_lem_1278 k (x.1 i)) fun i =>
        core_arithmetic_mem_lem_1278 k (by
      have := add_mem (le (x.2 i)) (core_arithmetic_mem_of_matrix_lem_58 A x.1 i)
      exact sub_add_cancel (q a i) _ ▸ this)
  have st : MatrixLinearNs426 (M := ⊥) 1 m L' :=
    ⟨m0, fun a => (core_arithmetic_mem_of_matrix_lem_64 h m0 k a₁ a₂ e (p a) (q a)).trans
      ⟨fun x b y => sp a b ▸ x _ _ y.1 y.2, fun x u v y₁ y₂ => by
        obtain ⟨b, rfl, rfl⟩ := mvpoly_poly_ideal_mem_lem_34 u v
        exact sp a b ▸ x b ⟨y₁, y₂⟩⟩,
    fun a x => matrix_linear_iff_lem_476.2 fun i => map_nsmul (IsMatrixLinearEqPred254 i) m a ▸ up a x i,
      fun g a a' x y => by
      have := matrix_linear_iff_lem_476.1 (QuotientAddGroup.eq_iff_sub_mem.1 x)
      have := sub_mem y (low (m • (a - a')) fun i =>
        map_nsmul (IsMatrixLinearEqPred254 i) m (a - a') ▸ k _ (this i))
      rwa [smul_sub, sub_sub_cancel] at this⟩
  have : NumberField (⊥ : artinGaloisDef_1604) :=
    { to_finiteDimensional :=
      (inferInstance : FiniteDimensional ℚ (⊥ : IntermediateField ℚ artinGaloisDef_782)) }
  obtain ⟨T, t₁, t₂⟩ := st.matrix_linear_iff_lem_440
  refine ⟨T, m * m, ⟨t₁, mul_ne_zero m0 m0, fun a x => (t₂ a).1 (low _ x), fun a x i =>
    mul_smul m m (IsMatrixLinearEqPred254 i (T a)) ▸ k _ (up _ ((t₂ a).2 x) i), fun y y₁ y₂ a x => (t₂ _).1 ?_⟩,
    σ (.inr 0), fun a x => ?_⟩
  swap
  · have := ((t₂ _).2 x).2 0
    rw [T.apply_symm_apply] at this
    change IsMatrixLinearEqPred254 (n := fun _ : Fin 8 => n) _ _ - matrixDef_22 A (p _) 0 ∈ L at this
    rwa [show p _ = 0 from funext fun i => (matrix_linear_eq_lem_560 _ _ _).trans
      (Pi.single_eq_of_ne (σ.injective.ne Sum.inl_ne_inr) _), map_zero, matrix_linear_eq_lem_560,
        Pi.single_eq_same,
      Pi.zero_apply, sub_zero] at this
  rw [T.apply_symm_apply]
  have x' := (t₂ a).2 x
  refine ⟨fun i => y₂ _ (x'.1 i), fun i => ?_⟩
  convert y₁ _ (x'.2 i) using 1
  change _ - matrixDef_22 A _ i = y (_ - matrixDef_22 A _ i)
  rw [map_sub, sum_eq_of_matrix_lem_164, sum_eq_of_matrix_lem_164, map_sum]
  simp only [map_zsmul]
  rfl

theorem artin_galois_prop_of_matrix_lem_8 (q : n ≃ n') (W : Matrix n' n' ℂ) :
    IsMatrixPropPred48 W (W.submatrix q q) (combinatoricsGraphDef_394 q) :=
  ⟨(1 : Matrix n' n' ℂ).submatrix q (Equiv.refl _), fun a =>
    (combinatorics_graph_eq_of_matrix_lem_84 q W (wittSubspaceDef_998 a)).trans (by
    rw [submatrix_mulVec_equiv, one_mulVec]; rfl)⟩

end ExplicitBounds.AbelianVariety.AbelianHeightsNs338

end

end

end

section

open ExplicitBounds.AbelianVariety ExplicitBounds.PolynomialRingsNs24 ExplicitBounds.TorusFourierNs22
namespace ExplicitBounds.ArtinGaloisNs2628

open Matrix Module IntermediateField

variable {K M L : artinGaloisDef_1604} [NumberField K] [NumberField M] [NumberField L]

theorem artin_galois_iff_of_finrank_ncard_lem {C : Type} [AddCommGroup C] (w : primeDef_158 K →* AddMonoid.End C)
    {N c : ℕ}
    (hf : {y : C | N • y = 0}.Finite) (hc : {y : C | N • y = 0}.ncard ≤ c)
    (ho : ∃ S : Finset artinGaloisDef_782, ∀ γ : primeDef_158 K, (∀ z ∈ S, γ.1 z = z) → ∀ y, N • y = 0 →
      w γ y = y) :
    ∃ (L : artinGaloisDef_1604) (_ : NumberField L), K ≤ L ∧ finrank ℚ L ≤ c.factorial * finrank ℚ K ∧
      ∀ γ : primeDef_158 K, (∀ z ∈ L, γ.1 z = z) ↔ ∀ y, N • y = 0 → w γ y = y := by
  have : IsAlgClosure ℚ artinGaloisDef_782 := ⟨inferInstance, AlgebraicClosure.isAlgebraic ℚ⟩
  have : IsGalois ℚ artinGaloisDef_782 := IsAlgClosure.isGalois ℚ artinGaloisDef_782
  obtain ⟨G, -, h2, h3, h4⟩ := AbelianHeightsNs338.schemes_curves_iff_of_ncard_abs_lem w hf hc
  have h1 : IsPrimeExistsPred238 G := ho.imp fun S k γ q => (h4 γ).2 (k γ q)
  have h5 : finrank ℚ (fixedField (G.map (artinGaloisDef_102 K))) = G.index * finrank ℚ K := by
    rw [finrank_eq_fixingSubgroup_index, artin_galois_eq_lem_792 h1,
      Subgroup.index_map_of_injective _ (inj_prop_lem_184 K),
        artin_galois_eq_lem_1254, ← finrank_eq_fixingSubgroup_index]
  refine ⟨fixedField (G.map (artinGaloisDef_102 K)),
    @NumberField.mk _ _ inferInstance (.of_finrank_pos
    (h5 ▸ Nat.mul_pos h2.bot_lt finrank_pos)), fun z hz => (mem_fixedField_iff _ _).2 ?_,
    h5 ▸ Nat.mul_le_mul_right _ h3, fun γ => Iff.trans ?_ (h4 γ)⟩
  · rintro _ ⟨g, -, rfl⟩
    exact g.2 z hz
  refine (IntermediateField.mem_fixingSubgroup_iff _ (artinGaloisDef_102 K γ)).symm.trans ?_
  rw [artin_galois_eq_lem_792 h1,
    Subgroup.mem_map_iff_mem (inj_prop_lem_184 K)]

theorem artin_galois_mem_of_finrank_lem {ζ : artinGaloisDef_782} {N : ℕ} (hN : N ≠ 0) (hζ : ζ ^ N = 1) :
    ∃ (L : artinGaloisDef_1604) (_ : NumberField L), K ≤ L ∧ ζ ∈ L ∧ finrank ℚ L ≤ finrank ℚ K * N ∧
      ∀ γ : primeDef_158 K, γ.1 ζ = ζ → ∀ z ∈ L, γ.1 z = z := by
  have hi : IsIntegral ℚ ζ := .of_pow hN.bot_lt (hζ ▸ isIntegral_one)
  have := adjoin.finiteDimensional hi
  refine ⟨K ⊔ ℚ⟮ζ⟯, {}, le_sup_left, (le_sup_right : ℚ⟮ζ⟯ ≤ _) (mem_adjoin_simple_self ℚ ζ),
    (finrank_sup_le _ _).trans (Nat.mul_le_mul_left _ ?_), fun γ h z hz => ?_⟩
  · rw [adjoin.finrank hi]
    exact (Polynomial.natDegree_le_natDegree (minpoly.min ℚ ζ (Polynomial.monic_X_pow_sub_C 1 hN)
      (by simp [hζ]))).trans Polynomial.natDegree_X_pow_sub_C.le
  have : K ⊔ ℚ⟮ζ⟯ ≤ ((γ.1 : artinGaloisDef_782 →+* artinGaloisDef_782).eqLocusField
    (RingHom.id artinGaloisDef_782)).toIntermediateField
      fun q => SubfieldClass.ratCast_mem _ q := sup_le γ.2 (adjoin_simple_le_iff.2 h)
  exact this hz

variable {A : SchemesCurvesPointsNs K} {e : artinGaloisDef_782 →+* ℂ} {ε : ℚ →
    artinGaloisDef_782} {g l : ℕ} {X : MatrixLinearStruct148 M e ε (Fin g)}
  {π : WittSubspaceStruct296 (Fin g) →+ SchemesCurvesStruct92 A} {n ι : Type} [Fintype n] [DecidableEq n] [Fintype ι]
    {W : Matrix n n ℂ}
  {φ : ι → WittSubspaceStruct296 n →ₗ[ℚ] WittSubspaceStruct296 (Fin g)}

theorem prime_eq_zero_lem_62 (z : AbelianHeightsNs338.ArtinGaloisNs3006 X π W φ l) (le : K ≤ L)
    (f : ∀ γ : primeDef_158 L, AbelianHeightsNs338.IsArtinGaloisPropPred144 ε π φ (PolynomialRingsNs24.core_arithmetic_prop_of_inj_lem le γ)) :
    ∃ Y : MatrixLinearStruct148 L e ε n, Y.Ω = W ∧ ∀ (γ : primeDef_158 L) (p : ℕ), p.Prime →
      (∀ (N : ℕ) (P : SchemesCurvesStruct92 A), ¬ p ∣ N → N • P = 0 → PolynomialRingsNs24.core_arithmetic_prop_of_inj_lem le γ • P = P) → ∀ N,
        ¬ p ∣ N → IsArtinGaloisPropPred146 Y.Φ γ N := by
  classical
  obtain ⟨c, θ, finrankDef_12, law⟩ := z.artin_galois_exists_lem_450
  let w : primeDef_158 L →* AddMonoid.End (SchemesCurvesStruct92 A) :=
    (DistribMulAction.toAddMonoidEnd (primeDef_158 K) (SchemesCurvesStruct92 A)).comp (PolynomialRingsNs24.core_arithmetic_prop_of_inj_lem le)
  let ρ : ι → WittSubspaceStruct296 n →+ SchemesCurvesStruct92 A := fun i => π.comp (φ i).toAddMonoidHom
  have t : ∀ γ a, ∃ a', ∀ i, w γ (ρ i a) = ρ i a' := fun γ a => by
    obtain ⟨N, MatrixLinearNs996, hN⟩ := complex_analytic_ne_zero_lem_14 a
    obtain ⟨U, -, u⟩ := law _ (f γ) N MatrixLinearNs996
    exact ⟨U a, u a hN⟩
  have low : ∀ a, (∀ i, ρ i a = 0) → a ∈ submoduleMatrixPrimeDef n := z.low
  have up : ∀ a ∈ submoduleMatrixPrimeDef n, ∀ i, l • ρ i a = 0 :=
    fun a ha i => (map_nsmul π _ _).symm.trans (z.up a ha i)
  obtain ⟨Φ, hΦ⟩ := AbelianHeightsNs338.schemes_curves_eq_lem_2436 w ρ (submoduleMatrixPrimeDef n) low t fun γ a ha => by
    obtain ⟨U, v, u⟩ := law _ (f γ) 1 one_ne_zero
    exact ⟨U a, v.1 a ha, u a (by rwa [one_smul])⟩
  obtain ⟨k, d, hd, val_iff_lem_160⟩ := coprime_exists_lem_8 (r := 2) l z.iso.ne
  have fx : ∀ γ : primeDef_158 L, (∀ (j : ℕ) (P : SchemesCurvesStruct92 A), 2 ^ j • P = 0 →
    PolynomialRingsNs24.core_arithmetic_prop_of_inj_lem le γ • P = P) →
      ∀ j, IsArtinGaloisPropPred146 Φ γ (2 ^ j) := fun γ q j y hy => by
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    refine sub_eq_zero.1 (AbelianHeightsNs338.schemes_curves_eq_zero_of_coprime_lem (j := j) hd ?_ (by
      rw [smul_sub, ← map_nsmul, hy]; simp))
    rw [smul_sub, ← map_nsmul, ← QuotientAddGroup.mk_nsmul, sub_eq_zero]
    refine hΦ γ _ _ fun i => q (k + j) _ ?_
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at hy
    obtain ⟨s, hs⟩ := val_iff_lem_160
    have := up _ hy i
    rw [map_nsmul] at this
    rw [map_nsmul, smul_smul, pow_add, mul_right_comm, mul_comm _ d, hs, mul_comm l, mul_smul,
      mul_smul, this, smul_zero]
  have IsIntegralExistsPred : CoreArithmeticStruct440 ε θ Φ := by
    refine combinatorics_graph_prop_lem_1292 finrankDef_12 ⟨fun γ N MatrixLinearNs996 => ?_, fun N MatrixLinearNs996 => ?_⟩ ?_
    · obtain ⟨U, v, u⟩ := law _ (f γ) N MatrixLinearNs996
      exact ⟨U, v, fun a ha => hΦ γ _ _ (u a ha)⟩
    · choose S hS using fun x : CoreArithmeticStruct10 n N × ι =>
        schemes_curves_mem_lem_392 (ρ x.2 (wittSubspaceDef_624 x.1))
      refine ⟨Finset.univ.biUnion S, fun γ q y hy => ?_⟩
      obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
      rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at hy
      obtain ⟨b, hb⟩ := complex_analytic_mem_lem_92 MatrixLinearNs996 hy
      rw [QuotientAddGroup.eq_iff_sub_mem.2 hb]
      exact hΦ γ _ _ fun i => hS (b, i) (PolynomialRingsNs24.core_arithmetic_prop_of_inj_lem le γ) fun x hx =>
        q x (Finset.mem_biUnion.2 ⟨_, Finset.mem_univ _, hx⟩)
    · exact z.abs_lt_lem_418.schemes_curves_eq_zero_lem_86.imp fun m hm γ i => fx γ (hm _ i)
  refine ⟨⟨θ, Φ, W, c, IsIntegralExistsPred, finrankDef_12⟩, rfl, fun γ p pp u N nd y hy => ?_⟩
  obtain ⟨s, l', q, e₁⟩ := Nat.exists_eq_pow_mul_and_not_dvd z.iso.ne p pp.ne_one
  obtain ⟨x, v, e₂⟩ := Nat.isCoprime_iff_coprime.2 ((pp.coprime_iff_not_dvd.2 nd).pow_left s)
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
  have e₃ : (a : WittSubspaceStruct296 n ⧸ submoduleMatrixPrimeDef n) = x • (p ^ s • a : WittSubspaceStruct296 n) := by
    rw [QuotientAddGroup.mk_nsmul, ← add_zero (x • _), ← smul_zero v, ← hy, ← natCast_zsmul,
      ← natCast_zsmul, smul_smul, smul_smul, ← add_smul, e₂, one_smul]
  change Φ γ _ = _
  rw [e₃, map_zsmul]
  refine congrArg _ (hΦ γ _ _ fun j => u (l' * N) _
    (fun r => (pp.dvd_mul.1 r).elim q nd) ?_)
  have := up _ ((QuotientAddGroup.eq_zero_iff (N • a)).1 hy) j
  rw [map_nsmul, smul_smul] at this
  rw [map_nsmul, smul_smul, mul_comm, ← mul_assoc, ← e₁, this]

end ExplicitBounds.ArtinGaloisNs2628

end
