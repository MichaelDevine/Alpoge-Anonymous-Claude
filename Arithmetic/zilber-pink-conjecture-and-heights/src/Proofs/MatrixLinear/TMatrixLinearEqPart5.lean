import Proofs.MatrixLinear.TMatrixLinearNs2122
import Proofs.MatrixLinear.ArtinGaloisNs2432MatrixEq776
import Proofs.MatrixLinear.ConvexMeasureNs386MatrixMatrix278

set_option autoImplicit false
noncomputable section
namespace MixedShimura.T
open Matrix Complex PureShimura PureShimura.L PureShimura.MatrixLinearNs806 PureShimura.MatrixLinearNs806.MatrixLinearNs1610 PureShimura.MatrixLinearNs806.MatrixLinearNs812 OptimalSubvarieties.LT.CoreArithmeticNs2556 CoreArithmeticNs3622
open MatrixLinearNs2372 (AbelianHeightsNs14 ArtinGaloisNs1088 artinGaloisDef_1040 PolynomialRingsNs660 IsMultiplicativeSpectrumPoint absDef_314)
open OptimalSubvarieties (matrixLinearDef_806 zmodDef_96 artin_galois_mem_lem_1100 IsTensorLiouvilleExistsPred10 low absDef_574 tau_2)
open OptimalSubvarieties.ArtinGaloisNs2432 (matrix_abs_lt_lem_58 matrix_abs_lt_lem_12 matrix_abs_eq_zero_lem_8 matrix_linear_iff_lem_270 matrix_linear_iff_lem_36 matrix_linear_eq_lem_8598)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem matrix_linear_eq_zero_lem_456 {R : Type} [CommRing R] (A B : AbelianHeightsNs14 (g + r) R) : artin_galois_mem_lem_1100 (matrixLinearDef_806 A B) = mvpolyPolyIdealDef_138 g R (artin_galois_mem_lem_1100 A, artin_galois_mem_lem_1100 B) := matrix_linear_eq_lem_9928 fun u v => by
  have primeDef_258 : ∀ u, Sum.map (Fin.castAdd (r + r)) (Fin.castAdd (r + r)) (OptimalSubvarieties.matrix_linear_eq_lem_9940 g g u) = coreArithmeticDef_2812 g r g r
      (Sum.map (Sum.map (Fin.castAdd r) (Fin.castAdd r)) (Sum.map (Fin.castAdd r) (Fin.castAdd r)) u) := by
    rintro ((a | a) | (a | a)) <;> simp [OptimalSubvarieties.matrix_linear_eq_lem_9940, core_arithmetic_eq_lem_594, core_arithmetic_eq_lem_20332, core_arithmetic_eq_lem_5570, core_arithmetic_eq_lem_4994]
  rw [artin_galois_mem_lem_1100, submatrix_apply, primeDef_258, primeDef_258, core_arithmetic_eq_lem_15326]
  rcases u with u | u <;> rcases v with v | v <;> rfl
def matrixLinearDef_940 (R : Type) [CommRing R] : AbelianHeightsNs14 (g + r) R →ₗ[R] AbelianHeightsNs14 ((g + g) + (r + r)) R :=
  ⟨⟨matrixLinearDef_806 0, fun A B => by rw [matrix_abs_lt_lem_58, add_zero]⟩, fun c A => by rw [matrix_abs_eq_zero_lem_8, smul_zero]; rfl⟩
def matrixLinearDef_120 : AbelianHeightsNs14 (g + r) ℚ →ₗ⁅ℚ⁆ AbelianHeightsNs14 ((g + g) + (r + r)) ℚ where
  toLinearMap := matrixLinearDef_940 ℚ
  map_lie' {A B} := show matrixLinearDef_806 0 (A * B - B * A) = matrixLinearDef_806 0 A * matrixLinearDef_806 0 B - matrixLinearDef_806 0 B * matrixLinearDef_806 0 A by
    rw [core_arithmetic_eq_lem_15854, core_arithmetic_eq_lem_15854, matrix_abs_lt_lem_12, sub_self]
theorem matrix_eq_lem_2238 (A : AbelianHeightsNs14 (g + r) ℚ) : OptimalSubvarieties.toC (matrixLinearDef_120 A) = matrixLinearDef_806 0 (OptimalSubvarieties.toC A) :=
  (OptimalSubvarieties.ArtinGaloisNs2432.matrix_linear_eq_lem_4702 0 A).trans (congrArg (matrixLinearDef_806 · _) (Matrix.map_zero _ Rat.cast_zero))
theorem submodule_eq_lem_190 (𝔩 : MatrixLinearNs2372.Lie (g + r)) : OptimalSubvarieties.core_arithmetic_le_lem (𝔩.map matrixLinearDef_120) = (OptimalSubvarieties.core_arithmetic_le_lem 𝔩).map (matrixLinearDef_940 ℂ) := by
  rw [OptimalSubvarieties.core_arithmetic_le_lem, OptimalSubvarieties.core_arithmetic_le_lem, Submodule.map_span, Set.image_image]
  exact congrArg _ ((Set.image_image _ _ _).trans (Set.image_congr' matrix_eq_lem_2238))
theorem matrix_linear_eq_lem_3822 (𝔩 : MatrixLinearNs2372.Lie (g + r)) (s T : ArtinGaloisNs1088 (g + r)) : OptimalSubvarieties.finrankDef_12 (𝔩.map matrixLinearDef_120) (zmodDef_96 s T) = OptimalSubvarieties.finrankDef_12 𝔩 T := by
  let β : ArtinGaloisNs1088 (g + r) →ₗ[ℂ] ArtinGaloisNs1088 ((g + g) + (r + r)) := (reindexLinearEquiv ℂ ℂ (OptimalSubvarieties.convex_measure_eq_lem_4402 g r g r) (OptimalSubvarieties.convex_measure_eq_lem_4402 g r g r)).toLinearMap ∘ₗ
    ⟨⟨fun Δ => fromBlocks 0 0 0 Δ, fun _ _ => by simp [fromBlocks_add]⟩, fun _ _ => by simp [fromBlocks_smul]⟩
  have : OptimalSubvarieties.submodule_abs_mem_lem_20 (𝔩.map matrixLinearDef_120) (zmodDef_96 s T) = (OptimalSubvarieties.submodule_abs_mem_lem_20 𝔩 T).map β := by
    rw [OptimalSubvarieties.ArtinGaloisNs2432.submodule_eq_lem_174, OptimalSubvarieties.ArtinGaloisNs2432.submodule_eq_lem_174, submodule_eq_lem_190, ← Submodule.map_comp, ← Submodule.map_comp]
    exact congrArg (Submodule.map · _) (LinearMap.ext (OptimalSubvarieties.ArtinGaloisNs2432.matrix_linear_eq_lem_11166 s T))
  exact (congrArg (fun U : Submodule ℂ _ => Module.finrank ℂ U) this).trans (Submodule.equivMapOfInjective β
    (fun _ _ h => (fromBlocks_inj.1 ((reindex _ _).injective h)).2.2.2) _).finrank_eq.symm
theorem matrix_linear_eq_lem_4386 {A B : AbelianHeightsNs14 (g + r) ℚ} (a : IsTensorLiouvilleExistsPred10 A) (b : IsTensorLiouvilleExistsPred10 B) :
    PolynomialRingsNs660 (A * B - B * A) ∧ ∀ j, (A * B - B * A) *ᵥ low ℚ g j = (0 : ℚ) • low ℚ g j := ⟨matrix_linear_eq_lem_2094 a.1 b.1, fun j => by
  obtain ⟨-, c, a⟩ := a
  obtain ⟨-, d, b⟩ := b
  rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, a, b, mulVec_smul, mulVec_smul, a, b, smul_comm, sub_self, zero_smul]⟩
def matrixLinearDef_318 (g r : ℕ) : MatrixLinearNs2372.Lie (g + r) where
  carrier := {A | PolynomialRingsNs660 A ∧ ∀ j, A *ᵥ low ℚ g j = (0 : ℚ) • low ℚ g j}
  zero_mem' := ⟨(submoduleDef_240 _ ℚ).zero_mem, fun j => by rw [zero_mulVec, zero_smul]⟩
  add_mem' a b := ⟨(submoduleDef_240 _ ℚ).add_mem a.1 b.1, fun j => by rw [add_mulVec, a.2, b.2, zero_smul, add_zero]⟩
  smul_mem' c _ a := ⟨(submoduleDef_240 _ ℚ).smul_mem c a.1, fun j => by rw [smul_mulVec, a.2, zero_smul, smul_zero]⟩
  lie_mem' a b := matrix_linear_eq_lem_4386 ⟨a.1, 0, a.2⟩ ⟨b.1, 0, b.2⟩
theorem matrix_linear_iff_lem_634 {A : AbelianHeightsNs14 (g + r) ℚ} (a : A ∈ matrixLinearDef_318 g r) : IsTensorLiouvilleExistsPred10 (matrixLinearDef_120 A) :=
  ⟨matrix_linear_iff_lem_270.2 ⟨(submoduleDef_240 _ ℚ).zero_mem, a.1⟩, 0, (matrix_linear_iff_lem_36 0).2 ⟨(matrixLinearDef_318 g r).zero_mem.2, a.2⟩⟩
theorem matrix_linear_mem_lem_328 (B : CoreArithmeticNs3622 g) {x : B.P r} (m : x.1 ∈ absDef_574 g r) : B.IsMatrixLinearLePred x ∈ B.E.X ↔ x.2 ∈ B.D.X :=
  (B.card_prod_le_lem_40.2.1 _ _).trans (and_iff_right (B.sum_prod_eq_lem_184.2.2.2.2.1.1 m.2))
theorem coeff_iff_lem {B : CoreArithmeticNs3622 g} {𝔩 : MatrixLinearNs2372.Lie (g + r)} {a : IsPolynomialRingsEqPred490 B.E.n ℚ} :
    a ∈ Submodule.span ℚ {a : IsPolynomialRingsEqPred490 B.E.n ℚ | ∃ A ∈ 𝔩, artin_galois_mem_lem_1100 A = B.ρ fun i => a (B.e (.inl i))} ↔
      ∃ A ∈ 𝔩, artin_galois_mem_lem_1100 A = B.ρ fun i => a (B.e (.inl i)) := ⟨fun h => by
  induction h using Submodule.span_induction with
  | mem a h => exact h
  | zero => exact ⟨0, zero_mem _, (map_zero B.ρ).symm⟩
  | add a a' _ _ h h' =>
    obtain ⟨A, u, v⟩ := h
    obtain ⟨A', u', v'⟩ := h'
    exact ⟨A + A', add_mem u u', (congrArg₂ (· + ·) v v').trans (map_add B.ρ _ _).symm⟩
  | smul c a _ h =>
    obtain ⟨A, u, v⟩ := h
    exact ⟨c • A, 𝔩.smul_mem c u, (congrArg (c • ·) v).trans (map_smul B.ρ _ _).symm⟩, fun h => Submodule.subset_span h⟩

variable (l : OptimalSubvarieties.coreArithmeticDef_1042)
include l
theorem abs_iff_lem_136 {A : AbelianHeightsNs14 (g + r) ℚ} : A ∈ LieSubalgebra.lieSpan ℚ _ {A : AbelianHeightsNs14 (g + r) ℚ | IsTensorLiouvilleExistsPred10 A ∧ artin_galois_mem_lem_1100 A = 0} ↔ IsTensorLiouvilleExistsPred10 A ∧ artin_galois_mem_lem_1100 A = 0 := by
  obtain ⟨𝔭, h, -⟩ := (l.val_fld_3830 g r).2.1
  have q := (l.val_fld_388 g r).1 ℚ
  let W : MatrixLinearNs2372.Lie (g + r) :=
    { carrier := {A | IsTensorLiouvilleExistsPred10 A ∧ artin_galois_mem_lem_1100 A = 0}
      zero_mem' := ⟨(h _).1 (zero_mem _), rfl⟩
      add_mem' := fun a b => ⟨(h _).1 (add_mem ((h _).2 a.1) ((h _).2 b.1)), (congrArg₂ (· + ·) a.2 b.2).trans (add_zero _)⟩
      smul_mem' := fun c _ a => ⟨(h _).1 (𝔭.smul_mem c ((h _).2 a.1)), (congrArg (c • ·) a.2).trans (smul_zero _)⟩
      lie_mem' := fun {A B} a b => ⟨(h _).1 (𝔭.lie_mem ((h _).2 a.1) ((h _).2 b.1)), by
        obtain ⟨⟨s, c, t⟩, u⟩ := a
        obtain ⟨⟨s', c', t'⟩, -⟩ := b
        obtain ⟨a, v, S, z, -, rfl⟩ := ((l.val_fld_388 g r).2.1 ℚ A (-c)).1 ⟨s, fun j => by rw [neg_neg, t]⟩
        obtain ⟨a', v', S', z', -, rfl⟩ := ((l.val_fld_388 g r).2.1 ℚ B (-c')).1 ⟨s', fun j => by rw [neg_neg, t']⟩
        rw [(q _ 0 0 _ 0 _ 0 _ 0).2.2.1] at u
        rw [Ring.lie_def, (q _ _ 0 _ _ _ _ _ _).2.2.2.2 z z', (q _ 0 0 _ 0 _ 0 _ 0).2.2.1, u, mul_zero, zero_mul, sub_self]⟩ }
  exact ⟨fun m => (LieSubalgebra.lieSpan_le (K := W)).2 subset_rfl m, fun m => LieSubalgebra.subset_lieSpan m⟩
theorem matrix_linear_mem_lem_2246 {T : ArtinGaloisNs1088 (g + r)} (h : T ∈ absDef_574 g r) : OptimalSubvarieties.ArtinGaloisNs1668 (matrixLinearDef_318 g r) T ∧ ∀ T' ∈ absDef_574 g r, T' ∈ OptimalSubvarieties.submoduleAbsDef (matrixLinearDef_318 g r) T := by
  have a := fun T h => ((l.val_fld_3830 g r).2.2 T h).1
  refine ⟨(((l.val_fld_3830 g r).2.2 T h).2.2.2.1 (matrixLinearDef_318 g r) fun A a => ⟨a.1, 0, a.2⟩).2 fun A u => (LieSubalgebra.mem_normalizer_iff _ _).2
    fun B b => matrix_linear_eq_lem_4386 ((a T h).2.1 A u) ⟨b.1, 0, b.2⟩, fun T' h' => ⟨h', OptimalSubvarieties.ArtinGaloisNs2432.convex_measure_iff_lem_52.2 fun f => ?_⟩⟩
  have s := fun T h => ((a T h).2.1 _ (OptimalSubvarieties.ArtinGaloisNs2432.convex_measure_iff_lem_52.1 (a T h).2.2 f)).1
  have e : ∀ T ∈ absDef_574 g r, ∀ j, (OptimalSubvarieties.matrixLinearDef_1292 T).map f *ᵥ low ℚ g j = f (-I) • low ℚ g j := fun T hT j =>
    (OptimalSubvarieties.ArtinGaloisNs2432.convex_measure_iff_lem_120 _ _ j).2 fun y => by
      rw [Matrix.map_apply, (OptimalSubvarieties.ArtinGaloisNs2432.convex_measure_iff_lem_120 _ _ j).1 ((((l.val_fld_5166 g r T hT).2.1 _).2 rfl).2.2 j), apply_ite f, map_zero]
  rw [Matrix.map_sub f f.map_sub]
  exact ⟨(submoduleDef_240 _ ℚ).sub_mem (s _ h') (s _ h), fun j => by rw [sub_mulVec, e T h, e T' h', sub_self, zero_smul]⟩
theorem matrix_eq_lem_1542 {T : ArtinGaloisNs1088 (g + r)} (h : T ∈ absDef_574 g r) : artin_galois_mem_lem_1100 (OptimalSubvarieties.matrixLinearDef_1292 T) = (MatrixLinearNs2372.artinGaloisDef_132 (tau_2 T)).map ofReal := by
  rw [(l.val_fld_5166 g r T h).2.2.1]
  exact ((l.val_fld_388 g r).1 ℂ _ 0 0 _ 0 _ 0 _ 0).2.2.1

variable {B B' : CoreArithmeticNs3622 g} {B₂ : CoreArithmeticNs3622 (g + g)} {E₂ : PolynomialRingsNs280} {e : Fin B.D.n ⊕ Fin B'.D.n ≃ Fin B₂.D.n}
  {e₂ : Fin B.E.n ⊕ Fin B'.E.n ≃ Fin E₂.n} {b : Fin B.CoreArithmeticNs3580.n → AbelianHeightsNs14 g ℤ} {b' : Fin B'.CoreArithmeticNs3580.n → AbelianHeightsNs14 g ℤ} {b₂ : Fin B₂.CoreArithmeticNs3580.n → AbelianHeightsNs14 (g + g) ℤ}
  {Λ : Matrix (Fin B₂.E.n) (Fin E₂.n) ℤ} (h : MatrixLinearNs2280 e e₂ b b' b₂ Λ)
include h
theorem MatrixLinearNs2280.IsMatrixLinearLePred {x : B.P r} {x' : B'.P r} (m : x.1 ∈ absDef_574 g r) (m' : x'.1 ∈ absDef_574 g r) :
    B₂.IsMatrixLinearLePred (r := r + r) (zmodDef_96 x.1 x'.1, card_abs_prod_le_lem e x.2 x'.2) = Λ.map (Int.cast : ℤ → ℝ) *ᵥ tendstoDef_18 e₂ (B.IsMatrixLinearLePred x) (B'.IsMatrixLinearLePred x') := by
  have m₂ := (matrix_linear_iff_lem_672 _ _).2 ⟨m, m'⟩
  have c : MatrixLinearNs2372.artinGaloisDef_132 (tau_2 (zmodDef_96 x.1 x'.1)) = mvpolyPolyIdealDef_138 g ℝ (MatrixLinearNs2372.artinGaloisDef_132 (tau_2 x.1), MatrixLinearNs2372.artinGaloisDef_132 (tau_2 x'.1)) := Matrix.map_injective ofReal_injective (by
    dsimp only
    rw [← matrix_eq_lem_1542 l m₂, core_arithmetic_eq_lem_20520 l.val_fld_5166 _ _ m₂, matrix_linear_eq_zero_lem_456, matrix_eq_lem_1542 l m, matrix_eq_lem_1542 l m', supp_coeff_iff_of_mvpoly_poly_lem_6 _ ofReal_zero])
  rw [h.m₂.artinGaloisDef_132 (tau_2 _) m₂.2, h.m.artinGaloisDef_132 (tau_2 _) m.2, h.m'.artinGaloisDef_132 (tau_2 _) m'.2, ← Prod.smul_mk, map_smul] at c
  exact (h.iff.2 ⟨smul_right_injective _ two_ne_zero c, rfl⟩).symm
theorem MatrixLinearNs2280.matrix_linear_mem_lem_2454 {y} (m : y ∈ E₂.X) : Λ.map (Int.cast : ℤ → ℝ) *ᵥ y ∈ B₂.E.X := by
  obtain ⟨a, d, a', d', rfl⟩ := combinatorics_graph_eq_lem_462 (e₂ := e₂) y
  rw [core_arithmetic_iff_lem_788 h.p₂, core_arithmetic_iff_lem_788 B.card_prod_le_lem_40, core_arithmetic_iff_lem_788 B'.card_prod_le_lem_40] at m
  obtain ⟨τ, t, rfl⟩ := h.m.bij.2.2 m.1.1
  obtain ⟨τ', t', rfl⟩ := h.m'.bij.2.2 m.2.1
  obtain ⟨u, v, -⟩ := (l.val_fld_1226 g 0).2.1 τ t 0 0 isSymm_zero
  obtain ⟨u', v', -⟩ := (l.val_fld_1226 g 0).2.1 τ' t' 0 0 isSymm_zero
  rw [← v, ← v']
  exact h.IsMatrixLinearLePred l (x := (_, d)) (x' := (_, d')) u u' ▸ (matrix_linear_mem_lem_328 B₂ ((matrix_linear_iff_lem_672 _ _).2 ⟨u, u'⟩)).2 ((h.p.2.1 _ _).2 ⟨m.1.2, m.2.2⟩)
open Polynomial (C eval_add eval_mul eval_pow eval_C eval_X eval_ofNat) in
theorem MatrixLinearNs2280.den (G : OptimalSubvarieties.PolynomialRingsStruct232) (x : CoreArithmeticStruct38) (matrix_linear_le_lem_2338 : IsMatrixLinearExistsPred296) : ∃ c : ℕ, ∀ U N y, E₂.ArtinGaloisNs1668 U y → E₂.SchemesCurvesNs30 U N →
    ∃ N' ≤ (N + 2) ^ c, B₂.E.SchemesCurvesNs30 (U.map (Λ.map Int.cast).mulVecLin) N' := by
  obtain ⟨c, PP, hc, R⟩ := x.red E₂
  obtain ⟨a, ha⟩ := matrix_linear_le_lem_2338 B₂.E
  choose C1 h1 using fun P : matrixLinearDef_768 E₂.n => MatrixLinearNs160.abs_exists_lem_68 x.abs_exists_lem_68 P hc
  obtain ⟨A, hA⟩ := (Set.finite_range fun p : _ × _ => (Λ p.1 p.2).natAbs).bddAbove
  obtain ⟨k, hk⟩ := MatrixLinearNs1450.polynomialRingsDef_2 ((C E₂.n * (C A * (C (PP.sup C1) * .X ^ 2)) + 2) ^ a)
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat] at hk
  refine ⟨k, fun U N y o d => ?_⟩
  obtain ⟨γ, hγ, P, hP, q⟩ := R y o.1
  have t := (((x.lv E₂ 3).1 γ).1 hγ).1
  have o' := (WittSubspaceNs26.mvpoly_poly_eq_lem_4 x.lv x.complex_analytic_eq_lem_634 t o).1
  have s := MatrixLinearNs1450.mono (Y := PP.sup C1 * N ^ 2) (h1 P _ _ N q o' (WittSubspaceNs26.matrix_linear_eq_lem_7278 t d)).1 (by gcongr; exact Finset.le_sup hP)
  obtain ⟨N', nb, deriv_norm_integral_le_lem_2⟩ := (ha _ (E₂.n * (A * (PP.sup C1 * N ^ 2))) (Submodule.map_le_iff_le_comap.2 (MatrixLinearNs1450.propIndicator s fun w u v =>
    Submodule.subset_span ⟨⟨_, u, rfl⟩, Λ *ᵥ w, (WittSubspaceNs26.matrix_linear_eq_of_matrix_lem_974 _ _).symm, fun i => MatrixLinearNs1450.IsMvpolyPolyCardExistsPred10 (fun j => by
      rw [← Int.natCast_natAbs]; exact_mod_cast hA ⟨(i, j), rfl⟩) v⟩))).1 _
    (h.artin_galois_le_lem_2990.matrix_linear_prop_lem_2132 (fun w => by rw [matrix_iff_lem_74, h.matrix_linear_le_of_matrix_lem_2]) (h.matrix_linear_mem_lem_2454 l o'.1) o')
  obtain ⟨η, i, j⟩ := h.polynomial_rings_eq_lem_90 G.f.val_fld_574 G.f.val_fld_4024 x.lv (inv_mem hγ)
  refine ⟨N', nb.trans (hk _), ?_⟩
  convert WittSubspaceNs26.matrix_linear_eq_lem_7278 i deriv_norm_integral_le_lem_2 using 1
  rw [← Submodule.map_comp, ← Submodule.map_comp]
  refine congrArg (Submodule.map · _) (LinearMap.ext fun w => ?_)
  simp only [LinearMap.comp_apply, mulVecLin_apply, j]
  rw [mulVec_mulVec w (submoduleDef_162 γ⁻¹), show submoduleDef_162 γ⁻¹ * submoduleDef_162 γ = 1 from (matrix_linear_eq_lem_8980 γ).2, one_mulVec]
theorem MatrixLinearNs2280.mvpoly_poly_eq_lem (ρ' : B'.ρ = core_arithmetic_le_lem_14 ℚ b') (ρ₂ : B₂.ρ = core_arithmetic_le_lem_14 ℚ b₂) {x : B.P r} (hx : x ∈ B.X r) {k : B'.L r} {x'} (o : ArtinGaloisNs1668 k x')
    (z : k.1 ≤ matrixLinearDef_318 g r) : ∃ k₂ : B₂.L (r + r), let j := fun z : B'.P r => (zmodDef_96 x.1 z.1, card_abs_prod_le_lem e x.2 z.2)
      ArtinGaloisNs1668 k₂ (j x') ∧ submoduleAbsDef k₂ (j x') = j '' submoduleAbsDef k x' ∧ finrankDef_12 k₂ (j x') = finrankDef_12 k x' := by
  obtain ⟨β, hβ⟩ : ∃ β : Matrix (Fin B₂.E.n) (Fin B'.E.n) ℤ, ∀ (R : Type) [CommRing R] w,
      β.map (Int.cast : ℤ → R) *ᵥ w = Λ.map Int.cast *ᵥ tendstoDef_18 e₂ 0 w := ⟨Λ.submatrix id (e₂ ∘ .inr), fun R _ w => funext fun i => by
    simp [mulVec, dotProduct, ← e₂.sum_comp, core_arithmetic_eq_lem_24196]⟩
  have artin_galois_le_lem_2990 : MatrixLinearNs2122 B'.E B₂.E (β.map Int.cast) := ⟨fun v w q => by
    rw [matrix_iff_lem_74, mulVecLin_apply, mulVecLin_apply, hβ, hβ] at q
    exact ((core_arithmetic_iff_lem_662 _ _ _ _).1 (h.inj q)).2, fun v w => by rw [hβ, hβ, hβ, ← h.matrix_linear_le_of_matrix_lem_2, core_arithmetic_eq_lem_24304 h.p₂, mulVec_zero]⟩
  have IsMatrixLinearLePred76 : ∀ z : B'.P r, z.1 ∈ absDef_574 g r → B'.IsMatrixLinearLePred z ∈ B'.E.X → B₂.IsMatrixLinearLePred (r := r + r) (zmodDef_96 x.1 z.1, card_abs_prod_le_lem e x.2 z.2) ∈ B₂.E.X := fun z u v =>
    (matrix_linear_mem_lem_328 B₂ ((matrix_linear_iff_lem_672 _ _).2 ⟨hx.1, u⟩)).2 ((h.p.2.1 _ _).2 ⟨hx.2, (matrix_linear_mem_lem_328 B' u).1 v⟩)
  have matrix_linear_iff_lem_120 : ∀ w, ad B₂.E.L ℝ (B₂.IsMatrixLinearLePred (r := r + r) (zmodDef_96 x.1 x'.1, card_abs_prod_le_lem e x.2 x'.2)) *ᵥ (submoduleMatrixMatrixDef_2 (β.map Int.cast) *ᵥ w) =
      submoduleMatrixMatrixDef_2 (β.map Int.cast) *ᵥ (ad B'.E.L ℝ (B'.IsMatrixLinearLePred x') *ᵥ w) := fun w => by
    rw [matrix_iff_lem_74, hβ, hβ, h.IsMatrixLinearLePred l hx.1 o.1.1, ← h.matrix_linear_le_of_matrix_lem_2, core_arithmetic_eq_lem_24304 h.p₂, mulVec_zero]
  have m₂ := (matrix_linear_iff_lem_672 _ _).2 ⟨hx.1, o.1.1⟩
  have gb := @core_arithmetic_eq_lem_20520 g r g r l.val_fld_5166
  refine ⟨(k.1.map matrixLinearDef_120, k.2.map (β.map Int.cast).mulVecLin), ⟨⟨m₂, ?_, ?_⟩, artin_galois_le_lem_2990.matrix_linear_prop_lem_2132 matrix_linear_iff_lem_120 (IsMatrixLinearLePred76 _ o.1.1 o.2.1) o.2⟩,
    Set.Subset.antisymm ?_ ?_, congrArg₂ (· + ·) ((congrArg (OptimalSubvarieties.finrankDef_12 · _) (le_antisymm ?_ ?_)).trans (matrix_linear_eq_lem_3822 _ _ _))
      ((congrArg (B₂.E.finrankDef_12 · _) (le_antisymm ?_ ?_)).trans (artin_galois_le_lem_2990.finrankDef_12 matrix_linear_iff_lem_120 (IsMatrixLinearLePred76 _ o.1.1 o.2.1)))⟩
  · rintro _ ⟨A, a, rfl⟩
    exact matrix_linear_iff_lem_634 (z a)
  · rintro _ ⟨A, a, rfl⟩
    refine (submodule_eq_lem_190 _).ge ⟨_, o.1.2.2 A a, show matrixLinearDef_806 0 _ = OptimalSubvarieties.matrixLinearDef_1292 (zmodDef_96 _ _) * OptimalSubvarieties.toC (matrixLinearDef_120 A) - OptimalSubvarieties.toC (matrixLinearDef_120 A) * OptimalSubvarieties.matrixLinearDef_1292 (zmodDef_96 _ _) from ?_⟩
    rw [gb _ _ m₂, matrix_eq_lem_2238, core_arithmetic_eq_lem_15854, core_arithmetic_eq_lem_15854, matrix_abs_lt_lem_12, mul_zero, zero_mul, sub_self]
  · rintro ⟨Z, y⟩ ⟨⟨m, u⟩, v, w⟩
    obtain ⟨Y, a, c⟩ := (submodule_eq_lem_190 _).le u
    replace c : OptimalSubvarieties.matrixLinearDef_1292 Z = matrixLinearDef_806 (0 + OptimalSubvarieties.matrixLinearDef_1292 x.1) (Y + OptimalSubvarieties.matrixLinearDef_1292 x'.1) := by rw [← matrix_abs_lt_lem_58, ← gb _ _ m₂]; exact (eq_sub_iff_add_eq.1 c).symm
    obtain ⟨s, T, rfl⟩ := OptimalSubvarieties.ArtinGaloisNs2432.core_arithmetic_eq_lem_17920 l.val_fld_5166 m c
    obtain ⟨y, y', rfl⟩ := core_arithmetic_iff_lem_196 e y
    obtain ⟨c1, c2⟩ := matrix_linear_eq_lem_8598 ((gb _ _ m).symm.trans c)
    obtain ⟨m1, log_sum_prod_exists_lem⟩ := (matrix_linear_iff_lem_672 _ _).1 m
    obtain rfl : s = x.1 := OptimalSubvarieties.ConvexMeasureNs386.matrix_linear_eq_lem_5806 (l.val_fld_5166 g r _ m1).1 (l.val_fld_5166 g r _ hx.1).1 (c1.trans (zero_add _))
    obtain ⟨t, ht, measurableDef_2⟩ := (submodule_mem_lem_98 _).le w
    rw [matrix_iff_lem_74, mulVecLin_apply, hβ, h.IsMatrixLinearLePred l hx.1 o.1.1, ← supp_sum_mem_lem y, h.IsMatrixLinearLePred l (x := (x.1, y)) (x' := (T, y')) m1 log_sum_prod_exists_lem, ← mulVec_sub, core_arithmetic_eq_lem_4378] at measurableDef_2
    obtain ⟨d1, rfl⟩ := (core_arithmetic_iff_lem_662 _ _ _ _).1 (h.inj measurableDef_2)
    obtain rfl : y = x.2 := ((core_arithmetic_iff_lem_662 _ _ _ _).1 (sub_eq_zero.1 d1.symm)).2
    exact ⟨(T, y'), ⟨⟨log_sum_prod_exists_lem, by rwa [c2, add_sub_cancel_right]⟩, (matrix_linear_mem_lem_328 B' log_sum_prod_exists_lem).2 ((h.p.2.1 _ _).1 ((matrix_linear_mem_lem_328 B₂ m).1 v)).2, ht⟩, rfl⟩
  · rintro _ ⟨y, ⟨⟨m, u⟩, v, w⟩, rfl⟩
    have m' := (matrix_linear_iff_lem_672 _ _).2 ⟨hx.1, m⟩
    refine ⟨⟨m', (submodule_eq_lem_190 _).ge ⟨_, u, show matrixLinearDef_806 0 _ = OptimalSubvarieties.matrixLinearDef_1292 (zmodDef_96 _ _) - OptimalSubvarieties.matrixLinearDef_1292 (zmodDef_96 _ _) by rw [gb _ _ m', gb _ _ m₂, matrix_abs_lt_lem_12, sub_self]⟩⟩,
      IsMatrixLinearLePred76 y m v, (submodule_mem_lem_98 _).ge ⟨_, w, ?_⟩⟩
    rw [matrix_iff_lem_74, mulVecLin_apply, hβ, h.IsMatrixLinearLePred l hx.1 o.1.1, h.IsMatrixLinearLePred l hx.1 m, ← mulVec_sub, core_arithmetic_eq_lem_4378, sub_self]
  · rintro _ ⟨⟨A, a, rfl⟩, c⟩
    exact ⟨A, ⟨a, (abs_iff_lem_136 l).2 ⟨o.1.2.1 A a, congrArg Prod.snd (inj_eq_lem_122
      (((matrix_linear_eq_zero_lem_456 0 A).symm.trans ((abs_iff_lem_136 l).1 c).2).trans (map_zero _).symm))⟩⟩, rfl⟩
  · rintro _ ⟨A, ⟨a, c⟩, rfl⟩
    exact ⟨⟨A, a, rfl⟩, (abs_iff_lem_136 l).2 ⟨matrix_linear_iff_lem_634 (z a), (matrix_linear_eq_zero_lem_456 0 A).trans
      ((congrArg (fun C => mvpolyPolyIdealDef_138 g ℚ (0, C)) ((abs_iff_lem_136 l).1 c).2).trans (map_zero (mvpolyPolyIdealDef_138 g ℚ)))⟩⟩
  all_goals
    have matrix_linear_eventually_of_submodule_lem_4 : ∀ (w : IsPolynomialRingsEqPred490 B'.E.n ℚ) (A : AbelianHeightsNs14 (g + r) ℚ), (artin_galois_mem_lem_1100 (matrixLinearDef_120 A) = B₂.ρ fun i => (β.map Int.cast *ᵥ w) (B₂.e (.inl i))) ↔
        artin_galois_mem_lem_1100 A = B'.ρ fun i => w (B'.e (.inl i)) := fun w A => by
      obtain ⟨a, d, rfl⟩ := core_arithmetic_iff_lem_196 B'.e w
      obtain ⟨s, u, v⟩ := h.ex ℚ 0 0 a d
      rw [hβ, ← core_arithmetic_eq_zero_lem_992 (e := B.e), u, core_arithmetic_eq_lem_6668, core_arithmetic_eq_lem_6668, ρ', ρ₂, v, map_zero, show artin_galois_mem_lem_1100 (matrixLinearDef_120 A) = _ from matrix_linear_eq_zero_lem_456 0 A, inj_eq_lem_122.eq_iff,
        Prod.mk.injEq]
      exact and_iff_right rfl
  · rintro _ ⟨⟨w, a, rfl⟩, c⟩
    obtain ⟨_, ⟨A, u, rfl⟩, v⟩ := coeff_iff_lem.1 c
    exact ⟨w, ⟨a, coeff_iff_lem.2 ⟨A, u, (matrix_linear_eventually_of_submodule_lem_4 w A).1 v⟩⟩, rfl⟩
  · rintro _ ⟨w, ⟨a, c⟩, rfl⟩
    obtain ⟨A, u, v⟩ := coeff_iff_lem.1 c
    exact ⟨⟨w, a, rfl⟩, coeff_iff_lem.2 ⟨_, ⟨A, u, rfl⟩, (matrix_linear_eventually_of_submodule_lem_4 w A).2 v⟩⟩
omit h l

theorem IsCoreArithmeticEqPred2 (a : CoreArithmeticStruct268) (x : CoreArithmeticStruct38) (y : CoreArithmeticStruct132) (l1 : IsFinrankIffPred4) : MeasurableExpNormStruct := by
  intro g r B B' B₂ e E₂ e₂ p p₂
  obtain ⟨b, -, m⟩ := matrix_linear_exists_lem_520 B.sum_prod_eq_lem_184
  obtain ⟨b', ρ', m'⟩ := matrix_linear_exists_lem_520 B'.sum_prod_eq_lem_184
  obtain ⟨b₂, ρ₂, m₂⟩ := matrix_linear_exists_lem_520 B₂.sum_prod_eq_lem_184
  obtain ⟨Λ, h⟩ := matrix_linear_exists_lem_1076 p p₂ m m' m₂
  obtain ⟨c, hc⟩ := h.den a.l a.G x y.matrix_linear_le_lem_2338
  refine ⟨fun z hz k z' o => ?_, c, fun G => ⟨_, hc G, fun 𝔥 z z' => and_congr_right fun u => ?_⟩⟩
  · obtain ⟨n, w⟩ := matrix_linear_mem_lem_2246 a.l o.1.1
    obtain ⟨o', w', c1, c2⟩ := (((l1 g r B').2 k z').2 o).2.2.2 (matrixLinearDef_318 g r, ⊤) ⟨n, o.2.1, fun _ _ _ _ => trivial, fun _ _ => matrix_linear_mem_lem_2534⟩
    have s : submoduleAbsDef k z' ⊆ submoduleAbsDef (matrixLinearDef_318 g r, ⊤) z' := fun t u => ⟨w _ u.1.1, u.2.1, matrix_linear_mem_lem_2534⟩
    have := h.mvpoly_poly_eq_lem a.l ρ' ρ₂ hz o' inf_le_right
    rwa [w', Set.inter_eq_left.2 s, c1.antisymm (c2.1 s)] at this
  · obtain ⟨m1, log_sum_prod_exists_lem⟩ := (matrix_linear_iff_lem_672 _ _).1 u.1
    refine and_congr ((matrix_linear_mem_lem_328 B₂ u.1).trans ((p.2.1 _ _).trans ((p₂.2.1 _ _).trans (and_congr (matrix_linear_mem_lem_328 B m1) (matrix_linear_mem_lem_328 B' log_sum_prod_exists_lem))).symm))
      (and_congr h.artin_galois_le_lem_2990.core_arithmetic_prop_lem_12 ?_)
    rw [h.IsMatrixLinearLePred a.l m1 log_sum_prod_exists_lem, ← matrix_iff_lem_74]
    exact h.artin_galois_le_lem_2990.convex_measure_mem_lem_12
end MixedShimura.T
