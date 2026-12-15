import Proofs.CoreArithmetic.MixedShimuraBoundsCoreArithmeticExists
import Proofs.WittSubspace.MixedShimuraArtinGaloisDvd
import Proofs.MatrixLinear.MixedShimuraNormIntegralEq

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds
open MixedShimura PureShimura PureShimura.L MixedShimura.L MixedShimura.CoreArithmeticNs3622 MatrixLinearNs2372.F MixedShimura.TensorLiouvilleNs24 MvPolynomial Module Matrix
open MatrixLinearNs2372 (ConvexMeasureNs1122)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem matrix_linear_prop_lem_2552 (a : CoreArithmeticStruct268) (x₀ : CoreArithmeticStruct38) (convex_measure_eq_lem_2560 : IsAbsIffPred12) (poly_exists_lem_24 : IsComplexAnalyticExistsPred34) (l1 : IsFinrankIffPred4) (mvpolyPolySumDef_62 : IsFinrankLePred80) (sg : IsLogNcardNormLePred) (matrix_linear_eq_lem_9136 : IsComplexAnalyticLtPred4) {k : ℕ} (mvpolyPolyDef_182 : WittSubspaceNs918.IsArtinGaloisIffPred40 k)
    (rel : WittSubspaceNs918.IsWittSubspaceDvdPred6 k) (polynomial_rings_lt_lem_158 : WittSubspaceNs918.IsMvpolyPolyMatrixExistsPred34 k) (al : WittSubspaceNs918.IsMatrixLinearEqPred1630 k) {S : WittSubspaceNs1120} {g M : ℕ} (lv : ArtinGaloisNs298.ConvexMeasureSitesNs k g M) (h3 : 3 ∣ M) {b : MatrixLinearNs1568 g M} {E' E₂ : PolynomialRingsNs280} {e'}
    {h : MatrixLinearNs806.MatrixLinearStruct24 (E := E') e'} {e₂} (h₂ : MatrixLinearNs806.MatrixLinearStruct24 (E := E₂) e₂) {l : b.B.L b.r} {𝔮 val_fld_1926 val_fld_1400} {val_fld_376 : OptimalSubvarieties.TensorLiouvilleNs16 g b.r M val_fld_1400} {t c} (fb : CoreArithmeticNs1898 S b)
    (h_step_hyp_35278 : CoreArithmeticNs1898 S ⟨b.r, val_fld_1400, val_fld_376, b.B.up h⟩) {x₁} (n₁ : ArtinGaloisNs1668 l x₁) (q₁ : OptimalSubvarieties.ConvexMeasureNs1540 𝔮 x₁.1) (u : OptimalSubvarieties.subsetEqualIndicator g b.𝔲 ≤ l.1) (sc : Sc h e₂ l 𝔮 val_fld_1926 val_fld_1400 t c) :
    (∀ x, ArtinGaloisNs1668 l x → OptimalSubvarieties.ConvexMeasureNs1540 𝔮 x.1 → finrankDef_12 l x = finrankDef_12 l x₁ ∧ ∃ x', PolynomialRingsNs1906 l val_fld_1926 t x x') ∧ ∃ R : fb.coreArithmeticDef_62.MatrixLinearNs100 h_step_hyp_35278.coreArithmeticDef_62, R.lam + finrank ℚ b.𝔲 = finrankDef_12 l x₁ ∧
      ∀ p p', R.R p p' ↔ p ∈ b.B.X b.r ∧ p' ∈ (b.B.up h).X b.r ∧ ∃ x ∈ abelian_heights_le_lem_94 M {p}, ∃ x' ∈ abelian_heights_le_lem_94 (B := b.B.up h) M {p'},
        OptimalSubvarieties.ConvexMeasureNs1540 𝔮 x.1 ∧ PolynomialRingsNs1906 l val_fld_1926 t x x' := by
  replace al := al g M lv
  replace polynomial_rings_lt_lem_158 := polynomial_rings_lt_lem_158 g M lv
  replace mvpolyPolyDef_182 := mvpolyPolyDef_182 g M lv
  replace rel := rel g M lv
  have M0 := lv.1
  have s := sc.sl
  have bs := fun D => ((S.C D).base M M0 h3).1
  have L := (l1 g b.r b.B).2
  have u₁ := le_inf_iff.1 s.le.2.2.2
  have ex : ∀ x, ArtinGaloisNs1668 l x → OptimalSubvarieties.ConvexMeasureNs1540 𝔮 x.1 → ∃ x', PolynomialRingsNs1906 l val_fld_1926 t x x' := fun x n q =>
    let ⟨T', a1, a2, _⟩ := s.ex _ q
    let ⟨y', mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := sc.core_arithmetic_eq_lem_13896 _ n.2
    ⟨(T', y'), n, a1, a2, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩
  have polynomial_rings_eq_of_matrix_lem_166 : ∀ x, ArtinGaloisNs1668 l x → OptimalSubvarieties.ConvexMeasureNs1540 𝔮 x.1 → finrankDef_12 l x = finrankDef_12 l x₁ := fun x n q => by
    obtain ⟨x', w⟩ := ex x n q
    obtain ⟨x'', w'⟩ := ex x₁ n₁ q₁
    have e2 := (a.l.val_fld_3704 g b.r _ _ _ b.𝔲 _ _ _ s u q w.2.1 w.2.2.1).2.1
    have matrix_linear_eq_lem_662 := (a.l.val_fld_3704 g b.r _ _ _ b.𝔲 _ _ _ s u q₁ w'.2.1 w'.2.2.1).2.1
    have matrix_linear_eq_lem_8308 := q.submodule_mem_lem_382 a.l q₁
    have core_arithmetic_eq_lem_18972 := w.2.2.1.submodule_mem_lem_382 a.l w'.2.2.1
    obtain ⟨c1, c2, -⟩ := matrix_linear_mem_lem_70 (B := b.B) a convex_measure_eq_lem_2560 n.1
    obtain ⟨d1, d2, -⟩ := matrix_linear_mem_lem_70 (B := b.B) a convex_measure_eq_lem_2560 n₁.1
    have matrix_linear_eq_lem_12938 := finrank_le_lem_46 c1 d1.1
    have combinatoricsGraphDef_634 := finrank_le_lem_46 d1 c1.1
    have combinatoricsGraphDef_290 := finrank_le_lem_46 (matrix_linear_exists_lem_1524 a convex_measure_eq_lem_2560 n).1 n₁.2.1
    have polynomial_rings_prop_lem_1164 := finrank_le_lem_46 (matrix_linear_exists_lem_1524 a convex_measure_eq_lem_2560 n₁).1 n.2.1
    rw [MixedShimura.L.submodule_mem_lem_382 a n.1.2.1, MixedShimura.L.submodule_mem_lem_382 a n.1.2.1]; omega
  let b' : MatrixLinearNs1568 g M := ⟨b.r, val_fld_1400, val_fld_376, b.B.up h⟩
  let R := fun (p : b.B.P b.r) (p' : (b.B.up h).P b.r) => p ∈ b.B.X b.r ∧ p' ∈ (b.B.up h).X b.r ∧
    ∃ x ∈ abelian_heights_le_lem_94 M {p}, ∃ x' ∈ abelian_heights_le_lem_94 (B := b.B.up h) M {p'}, OptimalSubvarieties.ConvexMeasureNs1540 𝔮 x.1 ∧ PolynomialRingsNs1906 l val_fld_1926 t x x'
  have cl : Closed2 (b.B.X b.r ×ˢ (b.B.up h).X b.r) (IsMvpolyPolyCoeffExistsPred32 (fun x (i : _ × _) => b.θ S x.1 i.1 * b'.θ S x.2 i.2) AlgebraicNumbers) {p | R p.1 p.2} := by
    obtain ⟨𝔥, G, -, -, h_iff_hyp_74, absDef_436⟩ := sc.two
    have := rel h3 b.r _ _ b.𝒟 val_fld_376 b.B (b.B.up h) E₂ e₂ 𝔥 G _ _ _ _ _ _ AlgebraicNumbers h₂ (bs _) (bs _) le_rfl (fun y => matrix_linear_eq_lem_9136 _ _ M y M0 h3)
      (fun y => matrix_linear_eq_lem_9136 _ _ M y M0 h3) fun Y hY => by
        obtain ⟨T, T', e, a1, a2, a3⟩ := (h_iff_hyp_74 Y).1 hY
        refine ⟨T, T', e, fun Z z Z' z' => (h_iff_hyp_74 _).2 ⟨Z, Z', rfl, a1.artin_galois_iff_lem_678.1 (OptimalSubvarieties.submodule_exists_lem_20 (u.trans s.le.1) _ z),
          a2.artin_galois_iff_lem_678.1 (OptimalSubvarieties.submodule_exists_lem_20 u₁.1 _ z'), z'.1, ?_⟩⟩
        simpa using sub_mem (add_mem (OptimalSubvarieties.linear_recurrence_iff_lem_90 u₁.2 z'.2) a3.2) (OptimalSubvarieties.linear_recurrence_iff_lem_90 u z.2)
    simp only [absDef_436] at this
    convert this using 1
    exact Set.ext fun p => and_assoc.symm
  have h_mem_hyp_4370 := ((sg _ _ _ _ _ _ _ _ _ _ fb.model h_step_hyp_35278.model).2 AlgebraicNumbers _ fun p q => ⟨q.1, q.2.1⟩).1 cl
  have ad := fun (b : MatrixLinearNs1568 g M) x hx => ((l1 g b.r b.B).1 b.𝔲 b.𝒟.symm x hx).1
  have h_step_hyp_41640 : ∀ (b : MatrixLinearNs1568 g M) (φ : CoreArithmeticNs1898 S b), ∀ p ∈ b.B.X b.r, ∀ x ∈ abelian_heights_le_lem_94 M {p}, x ∈ b.B.X b.r ∧ φ.coreArithmeticDef_62.sd p + finrank ℚ b.𝔲 = finrankDef_12 (tensorLiouvilleDef_70 b.𝔲 x) x := by
    rintro b φ p hp _ ⟨γ, c, δ, d, p₀, e, rfl⟩
    rw [show p₀ = p from e]
    obtain ⟨t1, -, t2⟩ := artin_galois_mem_lem_78 poly_exists_lem_24 l1 b.𝒟.symm (OptimalSubvarieties.tensor_liouville_eq_lem_816 a.l c) (core_arithmetic_le_lem_6248 x₀.lv _ h3 d) hp
    exact ⟨t1, (al b.r b.𝔲 b.𝒟 h3 b.B _ _ _ (bs _) _ p (((l1 g b.r b.B).2 _ p).1 (ad b p hp)).1 le_sup_right).2.trans t2.symm⟩
  have polynomial_rings_eq_lem : ∀ p ∈ b.B.X b.r, ∀ p' ∈ (b.B.up h).X b.r, ∀ x ∈ abelian_heights_le_lem_94 M {p}, ∀ x' ∈ abelian_heights_le_lem_94 (B := b.B.up h) M {p'}, OptimalSubvarieties.ConvexMeasureNs1540 𝔮 x.1 → PolynomialRingsNs1906 l val_fld_1926 t x x' →
      h_step_hyp_35278.coreArithmeticDef_62.sd p' + finrankDef_12 (l ⊓ tensorLiouvilleDef_70 b.𝔲 x) x = fb.coreArithmeticDef_62.sd p + finrank ℚ b.𝔲 := fun p hp p' hp' x c x' d q w => by
    have core_arithmetic_le_lem_1694 := (mvpolyPolySumDef_62 g b.r b.B _ _ h l _ _ b.𝔲 _ _ x x' s u q w).1
    have y2 := (h_step_hyp_41640 b fb p hp x c).2
    have h_val_hyp_172 : h_step_hyp_35278.coreArithmeticDef_62.sd p' + finrank ℚ val_fld_1400 = finrankDef_12 (tensorLiouvilleDef_70 val_fld_1400 x') x' := (h_step_hyp_41640 b' h_step_hyp_35278 p' hp' x' d).2
    omega
  have IsSubmoduleAbsExistsPred58 : finrank ℚ b.𝔲 ≤ finrankDef_12 l x₁ := by
    obtain ⟨-, c1, c2, -⟩ := (l1 g b.r b.B).1 b.𝔲 b.𝒟.symm x₁ (((L l x₁).2 n₁).2.1 ((L l x₁).2 n₁).1)
    have := (((L l x₁).2 n₁).2.2.2 _ c1).2.2.1
    rwa [inf_eq_right.2 (show (OptimalSubvarieties.subsetEqualIndicator g b.𝔲, ⊥) ≤ l from ⟨u, bot_le⟩), c2] at this
  have mvpolyPolyMvpolyDef_106 : ∀ x z, OptimalSubvarieties.ConvexMeasureNs1540 𝔮 x.1 → z ∈ submoduleAbsDef l x → OptimalSubvarieties.ConvexMeasureNs1540 𝔮 z.1 := fun x z q m => q.artin_galois_iff_lem_678.1 (OptimalSubvarieties.submodule_exists_lem_20 s.le.1 _ m.1)
  refine ⟨fun x n q => ⟨polynomial_rings_eq_of_matrix_lem_166 x n q, ex x n q⟩,
    ⟨R, finrankDef_12 l x₁ - finrank ℚ b.𝔲, fun p p' r => ⟨r.1, r.2.1, ?_, ?_, ?_⟩, h_mem_hyp_4370⟩, Nat.sub_add_cancel IsSubmoduleAbsExistsPred58, fun _ _ => Iff.rfl⟩
  · intro c₀ c
    obtain ⟨t₁, -, t2, matrix_linear_le_lem_2088⟩ := artin_galois_mem_of_mvpoly_poly_lem_82 (S := fb.coreArithmeticDef_62) (S' := h_step_hyp_35278.coreArithmeticDef_62) (R := R) h_mem_hyp_4370
    have sep := (mvpolyPolyDef_182 b.r val_fld_1400 val_fld_376 h3 (b.B.up h) _ _ _ (bs _)).2
    choose! φ hφ using ex
    refine (a.G.f.val_fld_6430 _ (card_eq_lem_118 _)).2.1 _ ((Set.countable_range fun q : MatrixLinearNs2372.IsMultiplicativeSpectrumPoint (g + b.r) × matrixLinearDef_768 b.B.D.n =>
      b'.θ S (φ (matrix_linear_eq_lem_120 q.1 q.2 p)) c / b'.θ S (φ (matrix_linear_eq_lem_120 q.1 q.2 p)) c₀).mono ?_)
    rintro _ ⟨σ, hσ, rfl⟩
    have hq : ∀ z ∈ AlgebraicNumbers, σ z = z := fun z q => hσ z (le_sup_left (a := AlgebraicNumbers) q)
    obtain ⟨p₁, c1, -⟩ := h_step_hyp_35278.spec.galois_mem_lem_4 σ (hq _ (OptimalSubvarieties.artin_galois_iff_lem_484.2 h_step_hyp_35278.alg)) p' r.2.1
    obtain ⟨k, hk⟩ := Function.ne_iff.1 (fb.model.ne p r.1)
    have linear_recurrence_eq_lem_476 : σ (b.θ S p k) ≠ 0 := (map_ne_zero σ).2 hk
    obtain ⟨-, -, _, ⟨γ, -, δ, -, p₀, e, rfl⟩, x', d, q, w⟩ := matrix_linear_le_lem_2088 σ (fun z q => hq z (t2 q)) p p' p p₁ r ⟨r.1, r.1, b.θ S p k / σ (b.θ S p k),
      div_ne_zero hk linear_recurrence_eq_lem_476, funext fun i => by
        have : σ (b.θ S p i / b.θ S p k) = b.θ S p i / b.θ S p k := hσ _ (le_sup_right (a := AlgebraicNumbers) (Subfield.subset_closure ⟨k, i, rfl⟩))
        rw [map_div₀, div_eq_div_iff linear_recurrence_eq_lem_476 hk] at this
        show b.θ S p i = b.θ S p k / σ (b.θ S p k) * σ (b.θ S p i)
        rw [div_mul_eq_mul_div, eq_div_iff linear_recurrence_eq_lem_476, ← this, mul_comm]⟩ c1
    rw [show p₀ = p from e] at w q
    have w' := hφ _ w.1 q
    have coreArithmeticDef_942 : x' ∈ (b.B.up h).X b.r := ⟨w.2.1.1, w.2.2.2.1.1⟩
    obtain ⟨p₂, e₂', o, -⟩ := artin_galois_exists_lem_600 a (Set.singleton_subset_iff.2 c1.2.1) d
    rw [show p₂ = p₁ from e₂'] at o
    have nu := ((l1 g b.r (b.B.up h)).1 val_fld_1400 val_fld_376.symm x' coreArithmeticDef_942).2.1
    have matrix_linear_mem_lem_1776 := (sep x' coreArithmeticDef_942 p₁ c1.2.1).2 (matrix_linear_subset_lem_24 (Set.singleton_subset_iff.2 (((l1 g b.r _).2 _ _).2 nu).1) o)
    have h_mem_hyp_3980 := (a.l.val_fld_3704 g b.r _ _ _ b.𝔲 _ _ _ s u q w.2.1 w.2.2.1).2.2.le ⟨w'.2.1, w.2.2.1.artin_galois_iff_lem_678.2 w'.2.2.1⟩
    have e2 := (mvpolyPolySumDef_62 g b.r b.B _ _ h l _ _ b.𝔲 _ _ _ x' s u q w).2.2 _ w'
    have e1 := (matrix_linear_mem_lem_70 (B := b.B.up h) a convex_measure_eq_lem_2560 nu.1).2.2 _ h_mem_hyp_3980
    have matrix_linear_ne_zero_lem_38 := (sep x' coreArithmeticDef_942 _ ⟨w'.2.1.1, w'.2.2.2.1.1⟩).2 (artin_galois_mem_lem_1248 ⟨h_mem_hyp_3980, by
      have matrix_linear_eq_lem_4104 : matrix_det_eq_lem (b.B.up h) (OptimalSubvarieties.subsetEqualIndicator g val_fld_1400) ≤ ⊥ := fun c hc => b.B.sum_prod_eq_lem_184.1 (((LieSubalgebra.mem_bot _).1
        (matrix_linear_le_lem_1710 a (matrix_linear_le_lem_2196 ((matrix_linear_le_lem_330 a nu.1.2.1).1.trans schemes_curves_eq_lem_1568.le) hc))).trans (map_zero _).symm)
      have matrix_linear_eq_lem_9940 := sub_eq_zero.1 (submodule_eq_zero_lem_6.le (matrix_linear_iff_lem_238.2 matrix_linear_eq_lem_4104 e1.2))
      rw [show (b.B.up h).IsMatrixLinearLePred (φ _) = (b.B.up h).IsMatrixLinearLePred x' from congrArg₂ (MatrixLinearNs806.card_abs_prod_le_lem e') matrix_linear_eq_lem_9940 e2]
      exact ⟨nu.2.1, by simp⟩⟩)
    refine ⟨(γ, δ), (matrix_linear_eq_lem_12252 matrix_linear_ne_zero_lem_38 matrix_linear_mem_lem_1776 c c₀).trans ?_⟩
    rw [map_div₀]
    exact matrix_linear_eq_lem_12252 c1.2.2 ⟨1, one_ne_zero, (one_smul _ _).symm⟩ c c₀
  · obtain ⟨hp, hp', x, c, x', d, q, w⟩ := r
    have core_arithmetic_le_lem_1694 := polynomial_rings_eq_lem p hp p' hp' x c x' d q w
    have y2 := (((L l x).2 w.1).2.2.2 _ ((L _ x).1 (ad b x (h_step_hyp_41640 b fb p hp x c).1)).1).2.2.1
    have h_val_hyp_172 := polynomial_rings_eq_of_matrix_lem_166 x w.1 q
    exact (by omega : ∀ s s' k u m m', s' + k = s + u → k ≤ m → m = m' → u ≤ m' → s ≤ s' + (m' - u)) _ _ _ _ _ _ core_arithmetic_le_lem_1694 y2 h_val_hyp_172 IsSubmoduleAbsExistsPred58
  · obtain ⟨k, hk⟩ := Function.ne_iff.1 (h_step_hyp_35278.model.ne p' r.2.1)
    have := card_eq_lem_118 (b'.θ S p')
    obtain ⟨K, K1, K2, PolynomialRingsNs1298⟩ : ∃ K : Subfield ℂ, IsAlgClosed K ∧ OptimalSubvarieties.polynomialRingsDef_528 AlgebraicNumbers (b'.θ S p') ≤ K ∧ ∀ t ∈ K, IsAlgebraic (OptimalSubvarieties.polynomialRingsDef_528 AlgebraicNumbers (b'.θ S p')) t :=
      ⟨(algebraicClosure (OptimalSubvarieties.polynomialRingsDef_528 AlgebraicNumbers (b'.θ S p')) ℂ).toSubfield, (algebraicClosure.isAlgClosure _ ℂ).isAlgClosed,
        fun z q => mem_algebraicClosure_iff.2 (isAlgebraic_algebraMap (⟨z, q⟩ : OptimalSubvarieties.polynomialRingsDef_528 AlgebraicNumbers (b'.θ S p'))), fun _ q => mem_algebraicClosure_iff.1 q⟩
    have n0 := fb.model.ne p r.1
    have s0 := tensor_liouville_le_lem_194 (S := fb.coreArithmeticDef_62) (K := K) a.G r.1
    have h_step_hyp_31210 : AlgebraicNumbers ≤ K := le_sup_left.trans K2
    have h_step_hyp_21846 : ∀ w ∈ fb.coreArithmeticDef_62.artin_galois_eq_lem_88 K p, R w p' := fun w hw => by
      obtain ⟨𝓕, f1, f2⟩ := cl
      refine (Set.ext_iff.1 f2 (w, p')).2 ⟨⟨hw.1, r.2.1⟩, fun F hF => ?_⟩
      have z := ((Set.ext_iff.1 f2 (p, p')).1 r).2 F hF
      obtain ⟨j, P, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, rfl⟩ := f1 hF
      have ev : ∀ w, eval (b.θ S w) (bind₁ (fun i => MvPolynomial.X i.1 * C (linear_recurrence_le_lem (b'.θ S) k p' i.2)) P) =
          (b'.θ S p' k)⁻¹ ^ j * eval (fun i => b.θ S w i.1 * b'.θ S p' i.2) P := fun w => by
        rw [OptimalSubvarieties.matrix_linear_eq_lem_13820, ← OptimalSubvarieties.artin_galois_eq_zero_of_mvpoly_poly_lem_26 witt_subspace_eq_lem_336]
        congr 2; funext i; simp only [map_mul, eval_X, eval_C, linear_recurrence_le_lem, Pi.smul_apply, smul_eq_mul]; ring
      have := hw.2 _ ⟨1 * j, _, witt_subspace_eq_lem_336.aeval _ fun i => (isHomogeneous_X ℂ i.1).mul (isHomogeneous_C _ _),
        OptimalSubvarieties.artin_galois_prop_of_mvpoly_poly_lem_398 (fun m => h_step_hyp_31210 (core_arithmetic_exists_lem_182 m)) _ fun i => (OptimalSubvarieties.mvpoly_poly_mem_lem_214 K _).mul (OptimalSubvarieties.mvpoly_poly_eq_lem_490 (K2 (le_sup_right (a := AlgebraicNumbers)
          (Subfield.subset_closure ⟨k, i.2, rfl⟩)))), rfl⟩ ((ev p).trans (mul_eq_zero_of_right _ z))
      exact (mul_eq_zero.1 ((ev w).symm.trans this)).resolve_left (pow_ne_zero _ (inv_ne_zero hk))
    have h_eq_hyp_3396 := al b.r b.𝔲 b.𝒟 h3 b.B _ _ _ (bs _)
    have polynomial_rings_iff_lem_290 := (polynomial_rings_lt_lem_158 b.r b.𝔲 b.𝒟 h3 b.B _ _ _ (bs _)).2
    have statement_type_bridge : ∀ x z x', PolynomialRingsNs1906 l val_fld_1926 t x x' → PolynomialRingsNs1906 l val_fld_1926 t z x' → z ∈ submoduleAbsDef l x := fun x z x' c d =>
      ⟨⟨d.1.1.1, by simpa using sub_mem c.2.1.2 d.2.1.2⟩, d.1.2.1, by simpa using sub_mem c.2.2.2.1.2 d.2.2.2.1.2⟩
    obtain ⟨_, ⟨x', d, x, ⟨q, w⟩, rfl⟩, IsConvexMeasureExistsPred82⟩ := polynomial_rings_iff_lem_290 _ {Z | ∃ x' ∈ abelian_heights_le_lem_94 (B := b.B.up h) M {p'}, ∃ x, (OptimalSubvarieties.ConvexMeasureNs1540 𝔮 x.1 ∧ PolynomialRingsNs1906 l val_fld_1926 t x x') ∧ Z = abelian_heights_le_lem_94 M (submoduleAbsDef l x)} s0
      ((Set.countable_range fun q : MatrixLinearNs2372.IsMultiplicativeSpectrumPoint (g + b.r) × matrixLinearDef_768 b.B.E.n =>
        abelian_heights_le_lem_94 M {x | PolynomialRingsNs1906 l val_fld_1926 t x (matrix_linear_eq_lem_120 (B := b.B.up h) q.1 q.2 p')}).mono (by
          rintro _ ⟨_, ⟨γ, -, δ, -, p₀, e, rfl⟩, x, ⟨-, w⟩, rfl⟩
          rw [show p₀ = p' from e] at w
          exact ⟨(γ, δ), congrArg _ (Set.ext fun z => ⟨statement_type_bridge x z _ w, w.move l1⟩)⟩))
      (by rintro _ ⟨_, -, x, w, rfl⟩; exact (h_eq_hyp_3396 l x w.2.1 u).1.1) fun w hw => by
        obtain ⟨c1, -, x, c, x', d, q⟩ := h_step_hyp_21846 w hw
        obtain ⟨w₀, e, o, -⟩ := artin_galois_exists_lem_600 a (Set.singleton_subset_iff.2 c1) c
        rw [show w₀ = w from e] at o
        exact ⟨_, ⟨x', d, x, q, rfl⟩, matrix_linear_subset_lem_24 (Set.singleton_subset_iff.2 ((L l x).2 q.2.1).1) o⟩
    obtain ⟨z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, -, matrix_linear_mem_lem_616, polynomialRingsDef_754⟩ := absDef_2 a x₀.lv poly_exists_lem_24 l1 b.𝒟.symm h3 (fun l x u v => (h_eq_hyp_3396 l x u v).1.1) (polynomial_rings_prop_lem_686 a.G fb.coreArithmeticDef_62).empty polynomial_rings_iff_lem_290
      w.1 u r.1 s0 (OptimalSubvarieties.artin_galois_mem_lem_1320 _ _ r.1) IsConvexMeasureExistsPred82 (OptimalSubvarieties.abs_eq_lem_836 (OptimalSubvarieties.polynomial_rings_prop_lem_1004 h_step_hyp_31210 (tensor_liouville_eq_lem_194 (S := fb.coreArithmeticDef_62) a.G r.1)) (fb.spec.least p r.1).1.2)
    have core_arithmetic_le_lem_1694 := polynomial_rings_eq_lem p r.1 p' r.2.1 z matrix_linear_ne_zero_lem_38 x' d (mvpolyPolyMvpolyDef_106 _ _ q matrix_linear_mem_lem_1776) (w.move l1 matrix_linear_mem_lem_1776)
    have y2 := (h_eq_hyp_3396 _ z matrix_linear_mem_lem_616 (le_inf u le_sup_right)).2
    have h_val_hyp_172 := mono (S := fb.coreArithmeticDef_62) a.G polynomialRingsDef_754
    have IsWittSubspaceLtPred50 := (tensor_liouville_eq_lem_356 (S := fb.coreArithmeticDef_62) (K := K) a.G a.k r.1).trans (((a.k.hRK _ _ _ _ _ n0 n0).2.2.2 K K2).2 PolynomialRingsNs1298)
    exact (by omega : ∀ s s' k u d o e, s' + k = s + u → d + u = k → o ≤ d → o = e → s' + e ≤ s) _ _ _ _ _ _ _ core_arithmetic_le_lem_1694 y2 h_val_hyp_172 IsWittSubspaceLtPred50
end MixedShimuraBounds
