import Proofs.CoreArithmetic.DCoreArithmeticStruct316
import Proofs.ArtinGalois.CoreArithmeticNs1156ConvexMeasure464

set_option autoImplicit false
open MvPolynomial ProjectiveVarieties.D.CoreArithmeticNs1156

namespace ProjectiveVarieties.D

theorem polynomial_rings_eq_lem_6850 : CoreArithmeticStruct316 → IsMvpolyPolyAbsExistsPred6 := by
  classical
  intro _ μ ι K _ _ _ s a ψ Γ T ⟨⟨e, he⟩, d, tac_step_4⟩ fg E _ _ p x τ top mvpoly_poly_le_of_submodule_lem
  have matrix_linear_ne_zero_of_mvpoly_poly_lem_16 : ∀ (L : Type) [Field L] [CharZero L] (y : ι → L) γ P, eval γ (G a y P) = aeval (polynomial_rings_eq_lem_5700 a γ y) P := fun L _ _ => ev a
  obtain ⟨q, u, w, u0, abelianHeightsDef_260, complexAnalyticDef_38, artin_galois_mem_lem_526⟩ := mvpoly_poly_le_of_submodule_lem K (insert 2⁻¹ T) fg
  by_cases st : ∀ P, aeval x P = 0 → G a x P = 0
  swap
  · obtain ⟨P, p0, n⟩ := not_forall₂.1 st
    obtain ⟨β, n⟩ := ne_zero_iff.1 n
    refine ⟨(convexMeasureDef_464 a P).coeff β, u, fun i => w (.inl i), by rw [map_mul, ← co]; exact mul_ne_zero n u0, abelianHeightsDef_260,
      Set.finite_empty.subset fun v ⟨S, o, sl, y, m, h, _⟩ => h ?_⟩
    rw [map_mul, ← co, artin_galois_exists_lem_8 d (R := G a y P) fun γ k => (matrix_linear_ne_zero_of_mvpoly_poly_lem_16 K y _ P).trans (sl _ ((o.1 y m).1 γ k) P p0)]
    exact zero_mul _
  refine ⟨1, u, fun i => w (.inl i), by rwa [one_mul], abelianHeightsDef_260, (artin_galois_mem_lem_526.image (· ∘ Sum.inl)).subset fun v ⟨S, o, sl, y, m, h, core_arithmetic_eq_lem_15176⟩ =>
    ⟨fun i => aeval y (w i) / aeval y u, fun O t => ?_, (funext core_arithmetic_eq_lem_15176).symm⟩⟩
  rw [one_mul] at h
  obtain ⟨y', m', g'⟩ := o.2 O fun c k => t c (Finset.mem_insert_of_mem k)
  obtain ⟨l, hl⟩ := g'.2
  have convexMeasureDef_642 : aeval x (ψ l) ≠ 0 := fun z => by
    rw [sl y' m' _ z, map_zero] at hl
    exact zero_ne_one hl
  obtain ⟨q', u', w', a0, a1, -, a2⟩ := mvpoly_poly_le_of_submodule_lem E (insert 2⁻¹ ({aeval x (ψ l), (aeval x (ψ l))⁻¹} ∪ Finset.univ.image x))
    ⟨Finset.univ.image x, by rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, top]⟩
  have core_arithmetic_iff_lem_206 := fun i => low he top st (Set.forall_mem_range.2 fun b => ⟨w' (.inl b), u', a0, a1 b, fin he d a0 (a2.image (· (.inl b))) fun γ k n =>
    ⟨fun i => eval (Rat.cast ∘ γ) (G a x (w' i)) / eval (Rat.cast ∘ γ) (G a x u'), fun O t => by
      have wittSubspaceDef_382 : ∀ i, x i ∈ O := fun i => t _ (by simp)
      simp only [matrix_linear_ne_zero_of_mvpoly_poly_lem_16] at n ⊢
      refine ⟨_, fun P z => (matrix_linear_ne_zero_of_mvpoly_poly_lem_16 E x _ P).symm.trans ((congrArg _ (st P z)).trans (map_zero _)), n, tac_step_4 E O x (t _ (Finset.mem_insert_self _ _)) ⟨wittSubspaceDef_382, l, ?_⟩ γ k,
        fun i => (mul_div_cancel₀ _ n).symm⟩
      have mvpoly_poly_eq_lem_1986 := (O.valuation_le_one_iff _).2 (t (aeval x (ψ l))⁻¹ (by simp))
      rw [map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 convexMeasureDef_642))] at mvpoly_poly_eq_lem_1986
      exact ((O.valuation_le_one_iff _).2 (t _ (by simp))).antisymm mvpoly_poly_eq_lem_1986, rfl⟩⟩) u0 (complexAnalyticDef_38 i)
  obtain ⟨γ₀, e₀⟩ := (o.1 y' m').2 y m
  obtain ⟨γ, k, n⟩ := not_forall₂.1 (mt (artin_galois_exists_lem_8 d (R := G a y' u)) fun z => h (by rw [e₀, ← matrix_linear_ne_zero_of_mvpoly_poly_lem_16, z, map_zero]))
  rw [matrix_linear_ne_zero_of_mvpoly_poly_lem_16] at n
  have m₂ := (o.1 y' m').1 γ k
  refine ⟨_, sl _ m₂, n, tac_step_4 K O y' (t _ (Finset.mem_insert_self _ _)) g' γ k, fun i => ?_⟩
  obtain ⟨γ₁, e₁⟩ := (o.1 y m).2 _ m₂
  have := congrArg (eval γ₁) ((core_arithmetic_iff_lem_206 i).coreArithmeticDef_62 a (sl y m))
  rw [map_mul, map_mul, eval_C, eval_C, matrix_linear_ne_zero_of_mvpoly_poly_lem_16, matrix_linear_ne_zero_of_mvpoly_poly_lem_16, ← e₁] at this
  beta_reduce
  rw [← mul_div_assoc, eq_div_iff h, mul_comm, this, mul_comm]

end ProjectiveVarieties.D
