import Proofs.CoreArithmetic.MixedShimuraAbs2
import Proofs.ArtinGalois.MixedShimuraDerivExistsMvpoly
import Proofs.MatrixLinear.LMatrixLinearEq

set_option autoImplicit false
noncomputable section
namespace MixedShimura
open PureShimura PureShimura.L MixedShimura.L CoreArithmeticNs3622 MatrixLinearNs2372.F TensorLiouvilleNs24 MvPolynomial Module Matrix
open MatrixLinearNs2372 (ConvexMeasureNs1122)
open OptimalSubvarieties (ConvexMeasureNs412.mono ConvexMeasureNs412.core_arithmetic_eq_lem_264)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def norm_integral_eq_of_measurable_lem (D : PolynomialRingsNs280) (U W : MatrixLinearNs1520 D.n) : MatrixLinearNs1520 D.n where
  carrier := {a | ∀ x ∈ U, ad D.L ℚ a *ᵥ x ∈ W}
  add_mem' := fun a b x u => by rw [matrix_linear_eq_lem_7480, add_mulVec]; exact add_mem (a x u) (b x u)
  zero_mem' := fun x _ => by rw [sum_eq_zero_lem_176, zero_mulVec]; exact zero_mem _
  smul_mem' := fun c _ a x u => by rw [matrix_linear_eq_zero_lem_1314, smul_mulVec]; exact W.smul_mem c (a x u)
theorem matrix_linear_iff_lem_514 {D : PolynomialRingsNs280} {U W : MatrixLinearNs1520 D.n} {y : IsPolynomialRingsEqPred490 D.n ℝ} : y ∈ matrixLinearDef_666 (norm_integral_eq_of_measurable_lem D U W) ↔ ∀ x ∈ U, ad D.L ℝ y *ᵥ matrix_linear_prop_of_prime_lem_26 x ∈ matrixLinearDef_666 W := by
  simp only [matrix_linear_iff_lem_1258, submodule_mem_lem_92]
  exact ⟨fun h x u φ => h φ x u, fun h φ x u => h x u φ⟩
theorem matrix_linear_iff_lem_824 {D : PolynomialRingsNs280} {U W : MatrixLinearNs1520 D.n} (h : W ≤ U) : D.Sub (norm_integral_eq_of_measurable_lem D U W) := fun a u b v x w => by
  rw [matrix_linear_eq_lem_4996, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]; exact sub_mem (u _ (h (v x w))) (v _ (h (u x w)))
theorem matrix_linear_iff_lem_1186 {E E₂ : PolynomialRingsNs280} {f f' : Fin E.n → Fin E₂.n} (i : L.MatrixLinearNs1568 E₂ E f) (i' : L.MatrixLinearNs1568 E₂ E f') {U : MatrixLinearNs1520 E.n} (s : E.Sub U) (t : IsPolynomialRingsEqPred490 E.n ℤ) :
    ∃ G, E₂.Sub G ∧ ∀ z, z ∈ matrixLinearDef_666 G ↔ (∀ x ∈ U, ad E.L ℝ (z ∘ f) *ᵥ matrix_linear_prop_of_prime_lem_26 x ∈ matrixLinearDef_666 U) ∧ z ∘ f' - z ∘ f ∈ matrixLinearDef_666 U ∧
      ∀ a ∈ U, ad E.L ℚ a *ᵥ submoduleDef_248 t = 0 → MatrixLinearNs806.CoreArithmeticNs3214 E (z ∘ f') a := by
  let C := U ⊓ norm_integral_eq_of_measurable_lem E (Submodule.span ℚ {submoduleDef_248 t}) ⊥
  have hC : ∀ a, a ∈ C ↔ a ∈ U ∧ ad E.L ℚ a *ᵥ submoduleDef_248 t = 0 := fun a => and_congr_right fun _ =>
    ⟨fun h => h _ (Submodule.mem_span_singleton_self _), fun h x u => by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 u
      rw [mulVec_smul, h, smul_zero]; exact zero_mem _⟩
  refine ⟨matrixLinearDef_962 f (norm_integral_eq_of_measurable_lem E U U) ⊓ U.comap (LinearMap.funLeft ℚ ℚ f' - LinearMap.funLeft ℚ ℚ f) ⊓ matrixLinearDef_962 f' (norm_integral_eq_of_measurable_lem E C ⊥),
    fun a u b v => ⟨⟨i.core_arithmetic_prop_lem_12 (matrix_linear_iff_lem_824 le_rfl) a u.1.1 b v.1.1, ?_⟩, i'.core_arithmetic_prop_lem_12 (matrix_linear_iff_lem_824 bot_le) a u.2 b v.2⟩, fun z => ?_⟩
  · have u1 : a ∘ f' - a ∘ f ∈ U := u.1.2
    have v1 : b ∘ f' - b ∘ f ∈ U := v.1.2
    show (ad E₂.L ℚ a *ᵥ b) ∘ f' - (ad E₂.L ℚ a *ᵥ b) ∘ f ∈ U
    rw [i, i']
    convert add_mem (s _ u1 _ v1) (sub_mem (u.1.1 _ v1) (v.1.1 _ u1)) using 1
    show _ = _ + (ad E.L ℚ (a ∘ f) *ᵥ _ - ad E.L ℚ (b ∘ f) *ᵥ _)
    rw [matrix_eq_lem_1910 (b ∘ f)]
    simp only [matrix_linear_eq_lem_7996, sub_mulVec, mulVec_sub]; abel
  · rw [submodule_eq_lem_226, submodule_eq_lem_226, Submodule.mem_inf, Submodule.mem_inf, matrix_linear_iff_lem_1224, matrix_linear_iff_lem_1224, matrix_linear_iff_lem_514, matrix_linear_iff_lem_514, submodule_eq_zero_lem_6, and_assoc]
    refine and_congr_right fun _ => and_congr ?_ ⟨fun h a u v => h a ((hC a).2 ⟨u, v⟩), fun h a u => h a ((hC a).1 u).1 ((hC a).1 u).2⟩
    simp only [matrix_linear_iff_lem_1258]
    refine forall_congr' fun φ => Iff.of_eq (congrArg (· ∈ U) (funext fun k => ?_))
    simp [LinearMap.funLeft_apply]
theorem matrix_linear_eq_lem_12146 {g r : ℕ} {a b c d : MatrixLinearNs2372.ArtinGaloisNs1088 (g + r)} (h : OptimalSubvarieties.zmodDef_96 a b = OptimalSubvarieties.zmodDef_96 c d) : a = c ∧ b = d := by
  have := fromBlocks_inj.1 ((reindex _ _).injective h)
  exact ⟨this.1, this.2.2.2⟩
theorem matrix_linear_eq_lem_12252 {κ : Type} {x y z : κ → ℂ} (h : ConvexMeasureNs1122 x y) (h' : ConvexMeasureNs1122 x z) (i j : κ) : y i / y j = z i / z j := by
  obtain ⟨s, a, rfl⟩ := h
  obtain ⟨s', a', rfl⟩ := h'
  simp only [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ a, mul_div_mul_left _ _ a']
theorem card_eq_lem_118 {κ : Type} [Fintype κ] (x : κ → ℂ) : Countable (OptimalSubvarieties.polynomialRingsDef_528 AlgebraicNumbers x) := by
  rw [OptimalSubvarieties.polynomialRingsDef_528, ← Subfield.closure_eq AlgebraicNumbers, ← Subfield.closure_union, ← Cardinal.mk_le_aleph0_iff]
  refine (Subfield.cardinalMk_closure_le_max _).trans (max_le (Set.Countable.le_aleph0 (OptimalSubvarieties.artin_galois_eq_lem_2002.union ?_)) le_rfl)
  exact (Set.countable_range fun p : κ × κ => x p.2 / x p.1).mono (by rintro _ ⟨a, b, e⟩; exact ⟨(a, b), e.symm⟩)

theorem matrix_linear_prop_lem_2552 (a : CoreArithmeticStruct268) (x₀ : CoreArithmeticStruct38) (y₀ : CoreArithmeticStruct132) (convex_measure_eq_lem_2560 : IsAbsIffPred12) (poly_exists_lem_24 : IsComplexAnalyticExistsPred34) (l1 : IsFinrankIffPred4) (mvpolyPolySumDef_62 : IsFinrankLePred80) (sg : IsLogNcardNormLePred) (mvpolyPolyDef_182 : IsArtinGaloisIffPred40) (matrix_linear_eq_lem_9136 : IsComplexAnalyticLtPred4) (rel : IsWittSubspaceDvdPred6)
    (polynomial_rings_lt_lem_158 : IsMvpolyPolyMatrixExistsPred34) (al : IsMatrixLinearEqPred1630) : IsWittSubspaceExistsPred98 := by
  intro S g
  refine ConvexMeasureNs412.mono (ConvexMeasureNs412.core_arithmetic_eq_lem_264 (ConvexMeasureNs412.core_arithmetic_eq_lem_264 (al g) (polynomial_rings_lt_lem_158 g)) (ConvexMeasureNs412.core_arithmetic_eq_lem_264 (mvpolyPolyDef_182 g) (ConvexMeasureNs412.core_arithmetic_eq_lem_264 (rel g) (a.b.val_fld_5882 g)))) ?_
  rintro M M0 ⟨⟨al, polynomial_rings_lt_lem_158⟩, mvpolyPolyDef_182, rel, mu⟩ h3 f b l x₁ n₁ u
  have bs := fun D => ((S.C D).base M M0 h3).1
  have L := (l1 g b.r b.B).2
  obtain ⟨𝔭, p1, p2⟩ := (a.l.val_fld_3830 g b.r).2.1
  have artin_galois_le_lem_2152 : ∀ T, OptimalSubvarieties.ArtinGaloisNs1668 l.1 T ↔ OptimalSubvarieties.ConvexMeasureNs1540 (𝔭 ⊓ l.1.normalizer) T := fun T => ⟨fun h => (p2 T h.1).1.tensor_liouville_le_lem_206 a.l h, fun h =>
    (((a.l.val_fld_3830 g b.r).2.2 T h.1).2.2.2.1 _ n₁.1.2.1).2 ((h.matrix_linear_le_lem_1848 a.l).trans inf_le_right)⟩
  obtain ⟨val_fld_1926, val_fld_1400, -, s, -⟩ := a.l.val_fld_5846 g b.r _ l.1 b.𝔲 _ ((artin_galois_le_lem_2152 _).1 n₁.1) (le_inf (fun A h => (p1 A).2 (n₁.1.2.1 A h)) l.1.le_normalizer) inf_le_right u
  have u₁ := le_inf_iff.1 s.le.2.2.2
  obtain ⟨val_fld_376⟩ := mu b.r val_fld_1400 (OptimalSubvarieties.tensor_liouville_mem_lem_50 a.l u₁.2 n₁.1.2.1)
  obtain ⟨t₀, ht⟩ := y₀.polynomial_rings_eq_lem_3212 b.B.E
  obtain ⟨N, hN⟩ := (x₀.core_arithmetic_le_lem_6338 _ _ _ n₁.2).1
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := ((x₀.core_arithmetic_le_lem_6338 _ _ _ n₁.2).2.1 N).1 hN
  obtain ⟨E', e', h⟩ := y₀.pd b.B.CoreArithmeticNs3580 b.B.E
  obtain ⟨E₂, e₂, h₂⟩ := y₀.pd b.B.E E'
  have ex : ∀ x, ArtinGaloisNs1668 l x → ∃ x', PolynomialRingsNs1906 l val_fld_1926 (v *ᵥ t₀) x x' := fun x n =>
    let ⟨T', a1, a2, _⟩ := s.ex _ ((artin_galois_le_lem_2152 _).1 n.1)
    let ⟨y', mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := y₀.t1 _ t₀ _ _ N v ht n.2 core_arithmetic_eq_lem_15176
    ⟨(T', y'), n, a1, a2, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩
  have polynomial_rings_eq_of_matrix_lem_166 : ∀ x, ArtinGaloisNs1668 l x → finrankDef_12 l x = finrankDef_12 l x₁ := fun x n => by
    obtain ⟨x', w⟩ := ex x n
    obtain ⟨x'', w'⟩ := ex x₁ n₁
    have e2 := (a.l.val_fld_3704 g b.r _ _ _ b.𝔲 _ _ _ s u ((artin_galois_le_lem_2152 _).1 n.1) w.2.1 w.2.2.1).2.1
    have matrix_linear_eq_lem_662 := (a.l.val_fld_3704 g b.r _ _ _ b.𝔲 _ _ _ s u ((artin_galois_le_lem_2152 _).1 n₁.1) w'.2.1 w'.2.2.1).2.1
    have matrix_linear_eq_lem_8308 := ((artin_galois_le_lem_2152 _).1 n.1).submodule_mem_lem_382 a.l ((artin_galois_le_lem_2152 _).1 n₁.1)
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
    ∃ x ∈ abelian_heights_le_lem_94 M {p}, ∃ x' ∈ abelian_heights_le_lem_94 (B := b.B.up h) M {p'}, PolynomialRingsNs1906 l val_fld_1926 (v *ᵥ t₀) x x'
  have cl : Closed2 (b.B.X b.r ×ˢ (b.B.up h).X b.r) (IsMvpolyPolyCoeffExistsPred32 (fun x (i : _ × _) => b.θ S x.1 i.1 * b'.θ S x.2 i.2) AlgebraicNumbers) {p | R p.1 p.2} := by
    obtain ⟨𝔥, h_iff_hyp_74⟩ := (a.l.val_fld_366 g b.r g b.r).2.2.2 (𝔭 ⊓ l.1.normalizer) l.1 val_fld_1926 (fun A h => (p1 A).1 h.1) s.le.1 s.le.2.1 s.le.2.2.1
    obtain ⟨G, g1, g2⟩ := matrix_linear_iff_lem_1186 (f' := (e₂ ∘ .inr) ∘ (e' ∘ .inr)) (matrix_linear_eq_lem_8366 h₂)
      (fun K _ c d => by rw [← Function.comp_assoc, matrix_linear_eq_lem_1284 h₂, matrix_linear_eq_lem_1284 h]; rfl) n₁.2.2.1 (v *ᵥ t₀)
    have := rel h3 b.r _ _ b.𝒟 val_fld_376 b.B (b.B.up h) E₂ e₂ 𝔥 G _ _ _ _ _ _ AlgebraicNumbers h₂ (bs _) (bs _) le_rfl (fun y => matrix_linear_eq_lem_9136 _ _ M y M0 h3)
      (fun y => matrix_linear_eq_lem_9136 _ _ M y M0 h3) fun Y hY => by
        obtain ⟨T, T', e, a1, a2, a3⟩ := (h_iff_hyp_74 Y).1 hY
        refine ⟨T, T', e, fun Z z Z' z' => (h_iff_hyp_74 _).2 ⟨Z, Z', rfl, a1.artin_galois_iff_lem_678.1 (OptimalSubvarieties.submodule_exists_lem_20 (u.trans s.le.1) _ z),
          a2.artin_galois_iff_lem_678.1 (OptimalSubvarieties.submodule_exists_lem_20 u₁.1 _ z'), z'.1, ?_⟩⟩
        simpa using sub_mem (add_mem (OptimalSubvarieties.linear_recurrence_iff_lem_90 u₁.2 z'.2) a3.2) (OptimalSubvarieties.linear_recurrence_iff_lem_90 u z.2)
    have absDef_436 : ∀ z z', CoreArithmeticNs6 b.B (b.B.up h) e₂ 𝔥 G z z' ↔ PolynomialRingsNs1906 l val_fld_1926 (v *ᵥ t₀) z z' := fun z z' => by
      have witt_subspace_eq_lem_336 : MatrixLinearNs806.card_abs_prod_le_lem e₂ (b.B.IsMatrixLinearLePred z) ((b.B.up h).IsMatrixLinearLePred z') ∘ (e₂ ∘ .inl) = b.B.IsMatrixLinearLePred z := funext fun i => matrix_linear_eq_lem_8066 i
      have core_arithmetic_exists_lem_182 : MatrixLinearNs806.card_abs_prod_le_lem e₂ (b.B.IsMatrixLinearLePred z) ((b.B.up h).IsMatrixLinearLePred z') ∘ ((e₂ ∘ .inr) ∘ (e' ∘ .inr)) = z'.2 := funext fun i => (matrix_linear_exists_lem_1056 _).trans (matrix_linear_exists_lem_1056 i)
      have matrix_linear_ne_zero_lem_334 := g2 (MatrixLinearNs806.card_abs_prod_le_lem e₂ (b.B.IsMatrixLinearLePred z) ((b.B.up h).IsMatrixLinearLePred z'))
      rw [witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182] at matrix_linear_ne_zero_lem_334
      refine ⟨fun ⟨c1, c2, _, matrix_linear_eq_lem_12938⟩ => ?_, fun w => ⟨(h_iff_hyp_74 _).2 ⟨_, _, rfl, (artin_galois_le_lem_2152 _).1 w.1.1, w.2.2.1, w.2.1⟩,
        (h₂.2.1 _ _).2 ⟨w.1.2.1, matrix_linear_mem_lem_328 (B := b.B.up h) ⟨w.2.1.1, w.2.2.2.1.1⟩⟩, g1, matrix_linear_ne_zero_lem_334.2 ⟨w.1.2.2.2, w.2.2.2.1.2, w.2.2.2.2.2⟩⟩⟩
      obtain ⟨T, T', e, a1, a2, a3⟩ := (h_iff_hyp_74 _).1 c1
      obtain ⟨rfl, rfl⟩ := matrix_linear_eq_lem_12146 e
      obtain ⟨m1, log_sum_prod_exists_lem⟩ := (h₂.2.1 _ _).1 c2
      obtain ⟨d1, d2, d3⟩ := matrix_linear_ne_zero_lem_334.1 matrix_linear_eq_lem_12938
      exact ⟨⟨(artin_galois_le_lem_2152 _).2 a1, m1, n₁.2.2.1, d1⟩, a3, a2, ⟨((h.2.1 _ _).1 log_sum_prod_exists_lem).2, d2⟩, (core_arithmetic_eq_lem_15176.2 t₀).1, d3⟩
    simp only [absDef_436] at this
    convert this using 1
    exact Set.ext fun p => and_assoc.symm
  have h_mem_hyp_4370 := ((sg _ _ _ _ _ _ _ _ _ _ (f b).model (f b').model).2 AlgebraicNumbers _ fun p q => ⟨q.1, q.2.1⟩).1 cl
  have ad := fun (b : MatrixLinearNs1568 g M) x hx => ((l1 g b.r b.B).1 b.𝔲 b.𝒟.symm x hx).1
  have h_step_hyp_41640 : ∀ (b : MatrixLinearNs1568 g M), ∀ p ∈ b.B.X b.r, ∀ x ∈ abelian_heights_le_lem_94 M {p}, x ∈ b.B.X b.r ∧ (f b).coreArithmeticDef_62.sd p + finrank ℚ b.𝔲 = finrankDef_12 (tensorLiouvilleDef_70 b.𝔲 x) x := by
    rintro b p hp _ ⟨γ, c, δ, d, p₀, e, rfl⟩
    rw [show p₀ = p from e]
    obtain ⟨t1, -, t2⟩ := artin_galois_mem_lem_78 poly_exists_lem_24 l1 b.𝒟.symm (OptimalSubvarieties.tensor_liouville_eq_lem_816 a.l c) (core_arithmetic_le_lem_6248 x₀.lv _ h3 d) hp
    exact ⟨t1, (al b.r b.𝔲 b.𝒟 h3 b.B _ _ _ (bs _) _ p (((l1 g b.r b.B).2 _ p).1 (ad b p hp)).1 le_sup_right).2.trans t2.symm⟩
  have polynomial_rings_eq_lem : ∀ p ∈ b.B.X b.r, ∀ p' ∈ (b.B.up h).X b.r, ∀ x ∈ abelian_heights_le_lem_94 M {p}, ∀ x' ∈ abelian_heights_le_lem_94 (B := b.B.up h) M {p'}, PolynomialRingsNs1906 l val_fld_1926 (v *ᵥ t₀) x x' →
      (f b').coreArithmeticDef_62.sd p' + finrankDef_12 (l ⊓ tensorLiouvilleDef_70 b.𝔲 x) x = (f b).coreArithmeticDef_62.sd p + finrank ℚ b.𝔲 := fun p hp p' hp' x c x' d w => by
    have core_arithmetic_le_lem_1694 := (mvpolyPolySumDef_62 g b.r b.B _ _ h l _ _ b.𝔲 _ _ x x' s u ((artin_galois_le_lem_2152 _).1 w.1.1) w).1
    have y2 := (h_step_hyp_41640 b p hp x c).2
    have h_val_hyp_172 : (f b').coreArithmeticDef_62.sd p' + finrank ℚ val_fld_1400 = finrankDef_12 (tensorLiouvilleDef_70 val_fld_1400 x') x' := (h_step_hyp_41640 b' p' hp' x' d).2
    omega
  have IsSubmoduleAbsExistsPred58 : finrank ℚ b.𝔲 ≤ finrankDef_12 l x₁ := by
    obtain ⟨-, c1, c2, -⟩ := (l1 g b.r b.B).1 b.𝔲 b.𝒟.symm x₁ (((L l x₁).2 n₁).2.1 ((L l x₁).2 n₁).1)
    have := (((L l x₁).2 n₁).2.2.2 _ c1).2.2.1
    rwa [inf_eq_right.2 (show (OptimalSubvarieties.subsetEqualIndicator g b.𝔲, ⊥) ≤ l from ⟨u, bot_le⟩), c2] at this
  refine ⟨_, val_fld_1926, val_fld_1400, val_fld_376, _, E', e', h, s, fun x n => ⟨(artin_galois_le_lem_2152 _).1 n.1, polynomial_rings_eq_of_matrix_lem_166 x n, ex x n⟩,
    ⟨R, finrankDef_12 l x₁ - finrank ℚ b.𝔲, fun p p' r => ⟨r.1, r.2.1, ?_, ?_, ?_⟩, h_mem_hyp_4370⟩, Nat.sub_add_cancel IsSubmoduleAbsExistsPred58,
    fun p hp p' hp' => ⟨fun r => r.2.2, fun r => ⟨hp, hp', r⟩⟩⟩
  · intro c₀ c
    obtain ⟨t₁, -, t2, matrix_linear_le_lem_2088⟩ := artin_galois_mem_of_mvpoly_poly_lem_82 (S := (f b).coreArithmeticDef_62) (S' := (f b').coreArithmeticDef_62) (R := R) h_mem_hyp_4370
    have sep := (mvpolyPolyDef_182 b.r val_fld_1400 val_fld_376 h3 (b.B.up h) _ _ _ (bs _)).2
    choose! φ hφ using ex
    refine (a.G.f.val_fld_6430 _ (card_eq_lem_118 _)).2.1 _ ((Set.countable_range fun q : MatrixLinearNs2372.IsMultiplicativeSpectrumPoint (g + b.r) × matrixLinearDef_768 b.B.D.n =>
      b'.θ S (φ (matrix_linear_eq_lem_120 q.1 q.2 p)) c / b'.θ S (φ (matrix_linear_eq_lem_120 q.1 q.2 p)) c₀).mono ?_)
    rintro _ ⟨σ, hσ, rfl⟩
    have hq : ∀ z ∈ AlgebraicNumbers, σ z = z := fun z q => hσ z (le_sup_left (a := AlgebraicNumbers) q)
    obtain ⟨p₁, c1, -⟩ := (f b').spec.galois_mem_lem_4 σ (hq _ (OptimalSubvarieties.artin_galois_iff_lem_484.2 (f b').alg)) p' r.2.1
    obtain ⟨k, hk⟩ := Function.ne_iff.1 ((f b).model.ne p r.1)
    have linear_recurrence_eq_lem_476 : σ (b.θ S p k) ≠ 0 := (map_ne_zero σ).2 hk
    obtain ⟨-, -, _, ⟨γ, -, δ, -, p₀, e, rfl⟩, x', d, w⟩ := matrix_linear_le_lem_2088 σ (fun z q => hq z (t2 q)) p p' p p₁ r ⟨r.1, r.1, b.θ S p k / σ (b.θ S p k),
      div_ne_zero hk linear_recurrence_eq_lem_476, funext fun i => by
        have : σ (b.θ S p i / b.θ S p k) = b.θ S p i / b.θ S p k := hσ _ (le_sup_right (a := AlgebraicNumbers) (Subfield.subset_closure ⟨k, i, rfl⟩))
        rw [map_div₀, div_eq_div_iff linear_recurrence_eq_lem_476 hk] at this
        show b.θ S p i = b.θ S p k / σ (b.θ S p k) * σ (b.θ S p i)
        rw [div_mul_eq_mul_div, eq_div_iff linear_recurrence_eq_lem_476, ← this, mul_comm]⟩ c1
    rw [show p₀ = p from e] at w
    have w' := hφ _ w.1
    have coreArithmeticDef_942 : x' ∈ (b.B.up h).X b.r := ⟨w.2.1.1, w.2.2.2.1.1⟩
    obtain ⟨p₂, e₂', o, -⟩ := artin_galois_exists_lem_600 a (Set.singleton_subset_iff.2 c1.2.1) d
    rw [show p₂ = p₁ from e₂'] at o
    have nu := ((l1 g b.r (b.B.up h)).1 val_fld_1400 val_fld_376.symm x' coreArithmeticDef_942).2.1
    have matrix_linear_mem_lem_1776 := (sep x' coreArithmeticDef_942 p₁ c1.2.1).2 (matrix_linear_subset_lem_24 (Set.singleton_subset_iff.2 (((l1 g b.r _).2 _ _).2 nu).1) o)
    have h_mem_hyp_3980 := (a.l.val_fld_3704 g b.r _ _ _ b.𝔲 _ _ _ s u ((artin_galois_le_lem_2152 _).1 w.1.1) w.2.1 w.2.2.1).2.2.le ⟨w'.2.1, w.2.2.1.artin_galois_iff_lem_678.2 w'.2.2.1⟩
    have e2 := (mvpolyPolySumDef_62 g b.r b.B _ _ h l _ _ b.𝔲 _ _ _ x' s u ((artin_galois_le_lem_2152 _).1 w.1.1) w).2.2 _ w'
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
  · obtain ⟨hp, hp', x, c, x', d, w⟩ := r
    have core_arithmetic_le_lem_1694 := polynomial_rings_eq_lem p hp p' hp' x c x' d w
    have y2 := (((L l x).2 w.1).2.2.2 _ ((L _ x).1 (ad b x (h_step_hyp_41640 b p hp x c).1)).1).2.2.1
    have h_val_hyp_172 := polynomial_rings_eq_of_matrix_lem_166 x w.1
    exact (by omega : ∀ s s' k u m m', s' + k = s + u → k ≤ m → m = m' → u ≤ m' → s ≤ s' + (m' - u)) _ _ _ _ _ _ core_arithmetic_le_lem_1694 y2 h_val_hyp_172 IsSubmoduleAbsExistsPred58
  · obtain ⟨k, hk⟩ := Function.ne_iff.1 ((f b').model.ne p' r.2.1)
    have := card_eq_lem_118 (b'.θ S p')
    obtain ⟨K, K1, K2, PolynomialRingsNs1298⟩ : ∃ K : Subfield ℂ, IsAlgClosed K ∧ OptimalSubvarieties.polynomialRingsDef_528 AlgebraicNumbers (b'.θ S p') ≤ K ∧ ∀ t ∈ K, IsAlgebraic (OptimalSubvarieties.polynomialRingsDef_528 AlgebraicNumbers (b'.θ S p')) t :=
      ⟨(algebraicClosure (OptimalSubvarieties.polynomialRingsDef_528 AlgebraicNumbers (b'.θ S p')) ℂ).toSubfield, (algebraicClosure.isAlgClosure _ ℂ).isAlgClosed,
        fun z q => mem_algebraicClosure_iff.2 (isAlgebraic_algebraMap (⟨z, q⟩ : OptimalSubvarieties.polynomialRingsDef_528 AlgebraicNumbers (b'.θ S p'))), fun _ q => mem_algebraicClosure_iff.1 q⟩
    have n0 := (f b).model.ne p r.1
    have s0 := tensor_liouville_le_lem_194 (S := (f b).coreArithmeticDef_62) (K := K) a.G r.1
    have h_step_hyp_31210 : AlgebraicNumbers ≤ K := le_sup_left.trans K2
    have h_step_hyp_21846 : ∀ w ∈ (f b).coreArithmeticDef_62.artin_galois_eq_lem_88 K p, R w p' := fun w hw => by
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
    have statement_type_bridge : ∀ x z x', PolynomialRingsNs1906 l val_fld_1926 (v *ᵥ t₀) x x' → PolynomialRingsNs1906 l val_fld_1926 (v *ᵥ t₀) z x' → z ∈ submoduleAbsDef l x := fun x z x' c d =>
      ⟨⟨d.1.1.1, by simpa using sub_mem c.2.1.2 d.2.1.2⟩, d.1.2.1, by simpa using sub_mem c.2.2.2.1.2 d.2.2.2.1.2⟩
    obtain ⟨_, ⟨x', d, x, w, rfl⟩, IsConvexMeasureExistsPred82⟩ := polynomial_rings_iff_lem_290 _ {Z | ∃ x' ∈ abelian_heights_le_lem_94 (B := b.B.up h) M {p'}, ∃ x, PolynomialRingsNs1906 l val_fld_1926 (v *ᵥ t₀) x x' ∧ Z = abelian_heights_le_lem_94 M (submoduleAbsDef l x)} s0
      ((Set.countable_range fun q : MatrixLinearNs2372.IsMultiplicativeSpectrumPoint (g + b.r) × matrixLinearDef_768 b.B.E.n =>
        abelian_heights_le_lem_94 M {x | PolynomialRingsNs1906 l val_fld_1926 (v *ᵥ t₀) x (matrix_linear_eq_lem_120 (B := b.B.up h) q.1 q.2 p')}).mono (by
          rintro _ ⟨_, ⟨γ, -, δ, -, p₀, e, rfl⟩, x, w, rfl⟩
          rw [show p₀ = p' from e] at w
          exact ⟨(γ, δ), congrArg _ (Set.ext fun z => ⟨statement_type_bridge x z _ w, w.move l1⟩)⟩))
      (by rintro _ ⟨_, -, x, w, rfl⟩; exact (h_eq_hyp_3396 l x w.1 u).1.1) fun w hw => by
        obtain ⟨c1, -, x, c, x', d, q⟩ := h_step_hyp_21846 w hw
        obtain ⟨w₀, e, o, -⟩ := artin_galois_exists_lem_600 a (Set.singleton_subset_iff.2 c1) c
        rw [show w₀ = w from e] at o
        exact ⟨_, ⟨x', d, x, q, rfl⟩, matrix_linear_subset_lem_24 (Set.singleton_subset_iff.2 ((L l x).2 q.1).1) o⟩
    obtain ⟨z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, -, matrix_linear_mem_lem_616, polynomialRingsDef_754⟩ := absDef_2 a x₀.lv poly_exists_lem_24 l1 b.𝒟.symm h3 (fun l x u v => (h_eq_hyp_3396 l x u v).1.1) (polynomial_rings_prop_lem_686 a.G (f b).coreArithmeticDef_62).empty polynomial_rings_iff_lem_290
      w.1 u r.1 s0 (OptimalSubvarieties.artin_galois_mem_lem_1320 _ _ r.1) IsConvexMeasureExistsPred82 (OptimalSubvarieties.abs_eq_lem_836 (OptimalSubvarieties.polynomial_rings_prop_lem_1004 h_step_hyp_31210 (tensor_liouville_eq_lem_194 (S := (f b).coreArithmeticDef_62) a.G r.1)) ((f b).spec.least p r.1).1.2)
    have core_arithmetic_le_lem_1694 := polynomial_rings_eq_lem p r.1 p' r.2.1 z matrix_linear_ne_zero_lem_38 x' d (w.move l1 matrix_linear_mem_lem_1776)
    have y2 := (h_eq_hyp_3396 _ z matrix_linear_mem_lem_616 (le_inf u le_sup_right)).2
    have h_val_hyp_172 := mono (S := (f b).coreArithmeticDef_62) a.G polynomialRingsDef_754
    have IsWittSubspaceLtPred50 := (tensor_liouville_eq_lem_356 (S := (f b).coreArithmeticDef_62) (K := K) a.G a.k r.1).trans (((a.k.hRK _ _ _ _ _ n0 n0).2.2.2 K K2).2 PolynomialRingsNs1298)
    exact (by omega : ∀ s s' k u d o e, s' + k = s + u → d + u = k → o ≤ d → o = e → s' + e ≤ s) _ _ _ _ _ _ _ core_arithmetic_le_lem_1694 y2 h_val_hyp_172 IsWittSubspaceLtPred50
end MixedShimura
