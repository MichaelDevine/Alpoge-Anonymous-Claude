import Proofs.MatrixLinear.KMatrixLinearEqPart5
import Proofs.ArtinGalois.MatrixLinearNs2288MvpolyPolyCoeff
import Proofs.MatrixLinear.LTPrime224

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace PureShimura.ArtinGaloisNs3102.K
open Matrix Polynomial PureShimura.L
open Lie (matrix_linear_le_of_matrix_lem_2 MatrixLinearNs34)
open NormedSpace (exp)
open PureShimura.MatrixLinearNs806 PureShimura.MatrixLinearNs806.ArtinGaloisNs1886 PureShimura.Top.MatrixLinearNs2288 Module
variable {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {y : IsPolynomialRingsEqPred490 D.n ℝ}

theorem mvpoly_poly_exists_of_ideal_prime_lem (artinGaloisDef_260 : MatrixLinearNs2372.F.IsAbsExistsPred170) (h : y ∈ D.X) {k : Top.CoreArithmeticNs2402} (f : FiniteDimensional ℚ k) {S : Set (IsPolynomialRingsEqPred490 D.n ℝ)} (c : S.Countable)
    (m : ∀ σ x u, (∀ a ∈ k, σ a = a) → C.SchemesCurvesNs244 σ y x u → x ∈ S) : ∃ k', k ≤ k' ∧ C.ArtinGaloisNs846 k' y := by
  have hζ := (C.base 3 three_pos dvd_rfl).2
  have al : ∀ i j, IsAlgebraic ℚ (C.θ 3 y i / C.θ 3 y j) := fun i j => artin_galois_iff_lem_484.1 (ideal_mem_lem_20 ((artinGaloisDef_260 _ artin_galois_eq_lem_7014).2.1 _
      ((c.image fun x => C.θ 3 x i / C.θ 3 x j).mono (by
    rintro _ ⟨σ, s, rfl⟩
    obtain ⟨a1, a2⟩ := C.ex 3 σ three_pos dvd_rfl (s _ (artin_galois_iff_lem_484.2 hζ))
    obtain ⟨x, u, m₁, e⟩ := a1 _ h
    exact ⟨x, m σ x u (fun a b => s a (artin_galois_iff_lem_484.2 (IntermediateField.isAlgebraic_iff.1 (Algebra.IsAlgebraic.isAlgebraic
      (⟨a, b⟩ : k))))) m₁, (core_arithmetic_eq_lem_20128 (a2 _ _ _ m₁ e).2.2 i j).trans (map_div₀ σ _ _).symm⟩))))
  let s : Set ℂ := insert (C.ζ 3) (Set.range fun p : _ × _ => C.θ 3 y p.1 / C.θ 3 y p.2)
  have : Finite s := ((Set.finite_range _).insert _).to_subtype
  have := IntermediateField.finiteDimensional_adjoin (K := ℚ) (S := s) (by
    rintro _ (rfl | ⟨p, rfl⟩)
    exacts [hζ.isIntegral, (al _ _).isIntegral])
  have b : ∀ x ∈ s, x ∈ k ⊔ IntermediateField.adjoin ℚ s := fun x a => le_sup_right (a := k) (IntermediateField.subset_adjoin ℚ s a)
  exact ⟨_, le_sup_left, h, inferInstance, b _ (.inl rfl), fun i j => b _ (.inr ⟨(i, j), rfl⟩)⟩

theorem artin_galois_prop_lem_3082 (artinGaloisDef_260 : MatrixLinearNs2372.F.IsAbsExistsPred170) (linear_recurrence_eq_lem_228 : PolynomialRingsNs2176) (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) (val_fld_3346 : F.PolynomialRingsNs1912) (sp : IsMvpolyPolyExistsPred266) (m0 : MatrixLinearNs14) (k : K) (abs_exists_lem_148 : IsMatrixLinearExistsPred630) (matrix_linear_le_lem_368 : IsMatrixLinearEqPred1664) (pc : TensorLiouvilleNs122)
    (complex_analytic_eq_lem_166 : IsMatrixLinearExistsPred392) (matrixLinearDef_1292 : IsFinrankExistsPred54) (matrix_linear_lt_lem_352 : PolynomialRingsNs736) (fn : IsZetaLseriesExistsPred2) : IsInjExistsPred20 := by
  refine ⟨fun D U y t => ?_, fun D₁ D C₁ C α y₁ y matrix_linear_iff_lem_120 => ⟨fun σ u₁ u m₁ m => ?_, fun k₀ => ⟨fun i hk => mvpoly_poly_exists_of_ideal_prime_lem artinGaloisDef_260 matrix_linear_iff_lem_120.1.1.1 hk.2.1
    (card_le_of_mvpoly_poly_lem_20 (y := y)) fun σ x u₁ s m₁ => ?_, fun h e hk => mvpoly_poly_exists_of_ideal_prime_lem artinGaloisDef_260 matrix_linear_iff_lem_120.2.1 hk.2.1 (Set.countable_range
      fun β : Fin D.n → Fin D₁.n → ℚ => submoduleMatrixMatrixDef_2 (of β) *ᵥ y₁) fun σ x u s m => ?_⟩⟩⟩
  · obtain ⟨D₁, φ, inj, hom, la, z⟩ := artin_galois_eq_lem_9060 core_arithmetic_le_lem_6338 sp t.1 ((val_fld_3346 D U y).2 t).2.1
    have iq := LinearMap.ker_eq_bot.1 (matrix_linear_eq_zero_of_inj_lem_4 inj)
    have matrix_linear_le_of_matrix_lem_2 : ∀ x x', matrixMatrixDef_106 φ *ᵥ ad D₁.L ℚ x *ᵥ x' = ad D.L ℚ (matrixMatrixDef_106 φ *ᵥ x) *ᵥ matrixMatrixDef_106 φ *ᵥ x' := fun x x' => by
      rw [mulVec_mulVec, matrix_linear_eq_lem_1280 hom, mulVec_mulVec]
    have e : ∀ v, ad D.L ℝ y *ᵥ submoduleMatrixMatrixDef_2 (matrixMatrixDef_106 φ) *ᵥ v = submoduleMatrixMatrixDef_2 (matrixMatrixDef_106 φ) *ᵥ ad D₁.L ℝ D₁.y₀ *ᵥ v := fun v => by
      rw [matrix_linear_eq_lem_7996, Matrix.sub_mul, sub_eq_zero, ← matrix_linear_eq_lem_1280 hom] at z
      rw [submodule_matrix_iff_lem_26, mulVec_mulVec, z, mulVec_mulVec]
    obtain rfl := matrix_linear_eq_lem_5110 la
    refine ⟨D₁, matrixMatrixDef_106 φ, ⟨⟨⟨mem_connectedComponentIn D₁.mem, fun _ _ _ _ => trivial, fun _ _ => matrix_linear_mem_lem_2534⟩, fun V a b => ?_⟩, t.1.1,
      fun x _ => ⟨fun x' _ => matrix_linear_le_of_matrix_lem_2 x x', by rw [← matrix_eq_lem_1592, e]⟩⟩, iq, Submodule.map_top _⟩
    refine (Submodule.map_le_map_iff_of_injective iq _ _).1 (t.2 _ ?_ fun w ⟨c, d⟩ => ?_)
    · rintro _ ⟨x, c, rfl⟩ _ ⟨x', d, rfl⟩
      exact ⟨_, a x c x' d, matrix_linear_le_of_matrix_lem_2 x x'⟩
    rw [submodule_mem_lem_98] at c
    obtain ⟨v, -, rfl⟩ := c
    rw [← neg_mem_iff, ← matrix_linear_eq_lem_10982 t.1.1 d, mulVecLin_apply, e, e, submodule_mem_lem_98]
    exact ⟨_, b ⟨matrix_linear_mem_lem_2534, _, rfl⟩, rfl⟩
  · obtain ⟨E, e, P, combinatorics_graph_eq_lem_5482, tensorLiouvilleDef_126, co⟩ := pc _ _ C₁ C
    obtain ⟨G, g⟩ := (complex_analytic_eq_lem_166 D₁ D E e combinatorics_graph_eq_lem_5482).1 ⊤ α
    obtain ⟨d, A, -, d0, a, -⟩ := core_arithmetic_exists_lem_184 α α
    refine ⟨d * d, d • A, d • A, mul_pos d0 d0, ?_, ?_, fun N p i j => ?_⟩
    iterate 2 exact Matrix.ext fun i j => by simpa [mul_assoc, d0.ne'] using congrFun₂ a i j
    have q : ∀ x, submoduleDef_248 (A *ᵥ x) = (d : ℚ) • α *ᵥ submoduleDef_248 x := fun x => by rw [matrix_linear_eq_of_matrix_lem_974, a, smul_mulVec]
    obtain ⟨b, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := matrix_linear_prop_lem_760 linear_recurrence_eq_lem_228 core_arithmetic_le_lem_6338 m0 k matrix_linear_le_lem_368 co ((tensorLiouvilleDef_126 σ _ _ fun N => matrixLinearDef_486 e (u₁ N) (u N)).2 ⟨_, _, _, _, _, _, m₁, m, rfl, rfl,
      fun _ _ => artin_galois_eq_lem_6518⟩) ((((complex_analytic_eq_lem_166 D₁ D E e combinatorics_graph_eq_lem_5482).2.2 _ _ G g).2.2 _ _).2 matrix_linear_iff_lem_120) N p (card_abs_prod_le_lem e (d • Pi.single j 1) (A *ᵥ Pi.single j 1))
      ((g _).2 ⟨(d : ℚ) • submoduleDef_248 (Pi.single j 1), trivial, by
        rw [mulVec_smul, ← q]
        exact funext fun i => by obtain ⟨i | i, rfl⟩ := e.surjective i <;> simp [card_abs_prod_le_lem, submoduleDef_248]⟩)
    obtain ⟨x, -, hx⟩ := (g _).1 mvpoly_poly_eq_lem_1986
    obtain rfl : submoduleDef_248 (fun i => b (e (.inl i))) = x := funext fun i => (congrFun hx _).trans (by simp [card_abs_prod_le_lem])
    have c : ∑ l, A i l * b (e (.inl l)) = d * b (e (.inr i)) := Int.cast_injective (α := ℚ) ((congrFun (q _) i).trans (by
      simp [show (b (e (.inr i)) : ℚ) = _ from congrFun hx _, card_abs_prod_le_lem]))
    have d1 : (N : ℤ) ∣ (u N * A) i j - b (e (.inr i)) := by
      simpa [matrixLinearDef_486, card_abs_prod_le_lem, mulVec, dotProduct, ← e.sum_comp, Matrix.mul_apply, Pi.single_apply] using polynomial_rings_eq_lem_4406 (e (.inr i))
    have d2 : ∀ l, (N : ℤ) ∣ u₁ N l j * d - b (e (.inl l)) := fun l => by
      simpa [matrixLinearDef_486, card_abs_prod_le_lem, mulVec, dotProduct, ← e.sum_comp, Pi.single_apply] using polynomial_rings_eq_lem_4406 (e (.inl l))
    have d3 := dvd_sub (d1.mul_left d) (Finset.dvd_sum (s := .univ) fun l _ => (d2 l).mul_left (A i l))
    simp only [mul_sub, Finset.sum_sub_distrib, c, sub_sub_sub_cancel_right, ← mul_assoc, ← Finset.sum_mul] at d3
    rwa [Matrix.mul_smul, Matrix.smul_mul, Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply, nsmul_eq_mul, nsmul_eq_mul']
  · obtain ⟨u, m⟩ := (matrix_linear_lt_lem_352 D C k₀ y hk).2.1 σ s
    obtain ⟨U', β, mvpoly_poly_eq_lem_1986, -, polynomial_rings_eq_lem_4406, ⟨d, A, B, d0, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690, core_arithmetic_le_lem_4402⟩, -⟩ := matrixLinearDef_1292 D₁ D (matrixLinearDef_1564 C₁) (matrixLinearDef_1564 C) σ ⊤ _ _ x u₁ y y u (pc _ _ _ _) matrix_linear_iff_lem_120 m₁ m
    obtain rfl := Submodule.eq_top_of_finrank_eq (polynomial_rings_eq_lem_4406.trans (finrank_top ℚ _))
    obtain ⟨_, w₁, -⟩ := (m0 D₁ (matrixLinearDef_1564 C₁) σ _ x u₁ m₁).1
    obtain ⟨_, w, -⟩ := (m0 D (matrixLinearDef_1564 C) σ y y u m).1
    refine ⟨β, ((abs_exists_lem_148 D₁ D _ _ _ _ _ w₁ w).1 β ⟨d, A, B, d0, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690, fun N p i j => ?_⟩).1.trans
      ((LinearMap.finrank_range_of_inj (f := α.mulVecLin) i).trans (finrank_fin_fun ℚ)), mvpoly_poly_eq_lem_1986⟩
    have := core_arithmetic_le_lem_4402 N p (Pi.single j 1) trivial i
    rwa [mulVec_single_one] at this
  obtain ⟨u₁, m₁⟩ := (matrix_linear_lt_lem_352 D₁ C₁ k₀ y₁ hk).2.1 σ s
  obtain ⟨β, -, -, b⟩ := fn D₁ D C₁ C σ α _ _ x u₁ u h m₁ (e ▸ m :)
  exact ⟨β, b.symm⟩

theorem ideal_submodule_prop_of_abs_lem {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [FiniteDimensional ℂ 𝔤] [LieAlgebra.IsSemisimple ℂ 𝔤] (W : LieSubalgebra ℂ 𝔤)
    (h : ⊤ ≤ Submodule.span ℂ {v | ∃ ω : End ℂ 𝔤, (∀ x y : 𝔤, ω ⁅x, y⁆ = ⁅x, ω y⁆) ∧ ∃ x ∈ W, v = ω x}) :
    ∃ J : LieIdeal ℂ 𝔤, IsCompl W.toSubmodule (LieSubmodule.toSubmodule J) := by
  obtain ⟨J, a, b⟩ := exists_maximal_of_wellFoundedGT (fun J : LieIdeal ℂ 𝔤 => Disjoint W.toSubmodule (LieSubmodule.toSubmodule J))
    ⟨⊥, disjoint_bot_right⟩
  refine ⟨J, a, codisjoint_iff_le_sup.2 ?_⟩
  rw [← LieSubmodule.top_toSubmodule (L := 𝔤), ← LieAlgebra.IsSemisimple.sSup_atoms_eq_top, LieSubmodule.sSup_toSubmodule]
  refine sSup_le ?_
  rintro _ ⟨I, i, rfl⟩
  have s : ∀ ω : End ℂ 𝔤, (∀ x y : 𝔤, ω ⁅x, y⁆ = ⁅x, ω y⁆) → ∃ c : ℂ, ∀ x, ∀ y ∈ I, ⁅ω x, y⁆ = c • ⁅x, y⁆ := fun ω k => by
    have k' : ∀ x y : 𝔤, ω ⁅x, y⁆ = ⁅ω x, y⁆ := fun x y => by rw [← lie_skew, map_neg, k, lie_skew]
    have m : ∀ x ∈ I.toSubmodule, ω x ∈ I.toSubmodule := fun x m => by
      rw [← lie_eq_self_of_isAtom_of_nonabelian I i (LieAlgebra.IsSemisimple.non_abelian_of_isAtom I i),
        LieSubmodule.lieIdeal_oper_eq_linear_span] at m
      refine (Submodule.span_le (p := I.toSubmodule.comap ω)).2 ?_ m
      rintro _ ⟨u, v, rfl⟩
      exact Submodule.mem_comap.2 ((k' u v).symm ▸ I.lie_mem v.2)
    have : Nontrivial I.toSubmodule := (LieSubmodule.nontrivial_iff_ne_bot ℂ 𝔤 𝔤).2 i.1
    obtain ⟨c, v, v1, v2⟩ := (End.exists_eigenvalue (ω.restrict m)).imp fun _ => End.HasEigenvalue.exists_hasEigenvector
    have := (i.le_iff_eq (b := I ⊓ ⟨ω.eigenspace c, fun {x y} l => End.mem_eigenspace_iff.2 (by
      rw [k, End.mem_eigenspace_iff.1 l, lie_smul])⟩) fun z => v2 (Subtype.ext (z.le ⟨v.2, End.mem_eigenspace_iff.2
        (congrArg Subtype.val (End.mem_eigenspace_iff.1 v1))⟩))).1 inf_le_left
    exact ⟨c, fun x y l => (k' x y).symm.trans (End.mem_eigenspace_iff.1 (this.ge (I.lie_mem l)).2)⟩
  let K : LieIdeal ℂ 𝔤 := ⟨I.toSubmodule ⊓ (W.toSubmodule ⊔ LieSubmodule.toSubmodule J), fun {x y} l => ⟨I.lie_mem l.1,
    lie_skew x y ▸ (Submodule.span_le (p := Submodule.comap (-LieAlgebra.ad ℂ 𝔤 y)
      (W.toSubmodule ⊔ LieSubmodule.toSubmodule J))).2 (by
      rintro _ ⟨ω, k, u, m, rfl⟩
      obtain ⟨c, e⟩ := s ω k
      obtain ⟨p, p1, q, witt_subspace_eq_lem_336, rfl⟩ := Submodule.mem_sup.1 l.2
      change -⁅p + q, ω u⁆ ∈ W.toSubmodule ⊔ LieSubmodule.toSubmodule J
      rw [lie_skew, e u _ l.1, lie_add]
      exact Submodule.smul_mem _ _ (Submodule.add_mem_sup (W.lie_mem m p1) (J.lie_mem witt_subspace_eq_lem_336))) (h trivial)⟩⟩
  rcases i.le_iff.1 (show K ≤ I from fun _ => And.left) with z | z
  · refine le_sup_of_le_right (le_sup_right.trans (b (y := J ⊔ I) ?_ le_sup_left))
    simp only [LieSubmodule.sup_toSubmodule]
    exact a.disjoint_sup_right_of_disjoint_sup_left
      (disjoint_iff.2 (congrArg LieSubmodule.toSubmodule z)).symm
  exact fun x m => (z.ge m).2

theorem matrixLinearDef_1120 : IsMatrixInjExistsPred := fun D D' α h i f => by
  letI := LT.primeDef_224 D'.L ℂ
  letI := LT.la D'.L ℂ
  have := LT.matrix_linear_eq_lem_12496 D'.L ℂ D'.mem
  have hα : ∀ x y, coeff_deg_sum_mem_lem α *ᵥ ad D.L ℂ x *ᵥ y = ⁅coeff_deg_sum_mem_lem α *ᵥ x, coeff_deg_sum_mem_lem α *ᵥ y⁆ := fun x y =>
    (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ y) (artin_galois_eq_lem_9362 (Rat.castHom ℂ) h x)).trans (mulVec_mulVec _ _ _).symm)
  obtain ⟨γ, e⟩ := artin_galois_eq_lem_6632 i
  replace e : ∀ x, coeff_deg_sum_mem_lem γ *ᵥ coeff_deg_sum_mem_lem α *ᵥ x = x := fun x => by rw [mulVec_mulVec, ← matrix_eq_lem_2252, e, matrix_mem_lem_142, one_mulVec]
  obtain ⟨J, c⟩ := ideal_submodule_prop_of_abs_lem (𝔤 := IsPolynomialRingsEqPred490 D'.n ℂ) ⟨LinearMap.range (coeff_deg_sum_mem_lem α).mulVecLin, by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨_, hα x y⟩⟩ fun v _ => Submodule.span_le.2 (by
      rintro _ ⟨x, -, rfl⟩
      refine (Submodule.span_le (p := ((Submodule.span ℂ _).restrictScalars ℚ).comap ((Algebra.linearMap ℚ ℂ).compLeft _))).2 ?_ (f.2 trivial)
      rintro _ ⟨ω, a, _, ⟨z, rfl⟩, rfl⟩
      refine Submodule.subset_span ⟨(coeff_deg_sum_mem_lem ω).mulVecLin, fun x y => (mulVec_mulVec y (coeff_deg_sum_mem_lem ω) (ad D'.L ℂ x)).trans (.trans
        (congrArg (· *ᵥ y) ?_) (mulVec_mulVec y (ad D'.L ℂ x) (coeff_deg_sum_mem_lem ω)).symm), _, ⟨fun i => z i, rfl⟩, funext fun i => by
          simp [mulVec, dotProduct, -mulVec_mulVec]⟩
      refine (Commute.sum_right _ _ _ fun l _ => .smul_right (Matrix.ext fun s t => ?_) _).eq
      simpa [ad, Matrix.mul_apply, Matrix.sum_apply, Pi.single_apply] using
        congrArg (Rat.cast : ℚ → ℂ) (congrFun₂ (a (Pi.single l 1)) s t)) ((matrix_linear_mem_of_submodule_lem_112 (U := ⊤)).2 fun _ => trivial)
  obtain ⟨β, b⟩ : ∃ β : Matrix (Fin D.n) (Fin D'.n) ℂ, ∀ a, ∀ z ∈ J, β *ᵥ (coeff_deg_sum_mem_lem α *ᵥ a + z) = a :=
    ⟨LinearMap.toMatrix' (LinearMap.ofIsCompl c ((coeff_deg_sum_mem_lem γ).mulVecLin ∘ₗ Submodule.subtype _) 0), fun a z m =>
      (LinearMap.toMatrix'_mulVec _ _).trans ((map_add _ _ _).trans ((congrArg₂ _ (LinearMap.ofIsCompl_apply_left c ⟨_, a, rfl⟩)
        (LinearMap.ofIsCompl_apply_right c ⟨z, m⟩)).trans ((add_zero _).trans (e a))))⟩
  refine ⟨β, ext_iff_mulVec.2 fun a => by simpa using b a 0 J.zero_mem, fun x => ext_iff_mulVec.2 fun y => ?_⟩
  obtain ⟨_, ⟨a, rfl⟩, z, m, rfl⟩ := Submodule.mem_sup.1 (c.sup_eq_top.ge (Submodule.mem_top (x := x)))
  obtain ⟨_, ⟨a', rfl⟩, z', m', rfl⟩ := Submodule.mem_sup.1 (c.sup_eq_top.ge (Submodule.mem_top (x := y)))
  simp only [← mulVec_mulVec, mulVecLin_apply, b a z m, b a' z' m']
  exact (congrArg _ (show ⁅_ + z, _ + z'⁆ = _ by rw [add_lie, lie_add, add_assoc, hα])).trans
    (b _ _ (add_mem (J.lie_mem m') (lie_mem_left ℂ _ J _ _ m)))

end PureShimura.ArtinGaloisNs3102.K
