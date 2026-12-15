import Proofs.CoreArithmetic.ProjectiveVarietiesCoreArithmeticNs14
import Proofs.MatrixLinear.MatrixLinearNs792Hom

noncomputable section

open MvPolynomial SmoothHypersurfaces

namespace ProjectiveVarieties.MatrixLinearNs792
variable {E R : Type} [Field E] [Field R] [Algebra E R] {N : ℕ}

theorem polynomial_rings_eq_zero_lem_436 {n d : ℕ} {J : Type} [Fintype J] (o : CoreArithmeticNs14) {G : J → CombinatoricsGraphNs8 N E} {l : Fin N} {S : Fin n → Fin N} {x : Fin N → R} {D} (h : ∀ j, (G j).IsHomogeneous d)
    (P : IsWittSubspacePropPred52 G l S x D) : (∀ j, aeval x (G j) = 0) ∧ ArtinGaloisNs2186 (gen G) (algebraMap E R) x :=
  have z : ∀ j, aeval x (G j) = 0 := fun j => (P.generic.2 _ d (h j)).1 fun _ => ⟨0, by rw [pow_zero, one_mul]; exact Ideal.subset_span ⟨j, rfl⟩⟩
  ⟨z, ((o.gen N E J G).1 R _ x).1.2 ⟨P.generic.1, z⟩⟩

theorem det_eq_lem_278 [CharZero E] (fr : IsArtinGaloisLtPred80) (fb : IsArtinGaloisExistsPred524) {n d a b e e' : ℕ} {J : Type} [Fintype J] {G G' : J → CombinatoricsGraphNs8 N E} {l l' : Fin N}
    {S S' : Fin n → Fin N} {x x' : Fin N → R} {D D' γ γ'} (a0 : 0 < a) (matrix_linear_eq_lem_4104 : 0 < b) (h : ∀ j, (G j).IsHomogeneous d) (h' : ∀ j, (G' j).IsHomogeneous d)
    (P : IsWittSubspacePropPred52 G l S x D) (P' : IsWittSubspacePropPred52 G' l' S' x' D') (s : IdealStruct78 (N - (n + 1)) G) (c : WittSubspaceNs614 n a b e (gen G) γ)
    (c' : WittSubspaceNs614 n a b e' (gen G') γ') (j : R) (hj : ∀ O m g, UniformBounds.ArtinGaloisNs1958 D' O m g 1 → UniformBounds.ArtinGaloisNs1958 D O m (g * j ^ m) 1) : ∃ k₀, ∀ t ≥ k₀, ∀ f' : CombinatoricsGraphNs8 N E,
      f'.IsHomogeneous (b * t) → ∃ f : CombinatoricsGraphNs8 N E, f.IsHomogeneous (b * t) ∧
        aeval x f = aeval x' f' * (j ^ a * aeval x (artinGaloisDef_1432 γ l S) / aeval x' (artinGaloisDef_1432 γ' l' S')) ^ t := by
  obtain ⟨k₀, H⟩ := fb N n d E R J G l S x D h P a b e γ a0 matrix_linear_eq_lem_4104 s c
  refine ⟨k₀, fun t ht f' hf => ?_⟩
  obtain ⟨f, h1, h2⟩ := H t ht _ fun O hO => hj O _ _ ((fr N n d E R J G' l' S' x' D' h' P' a b e' γ' c').1 t f' O hf hO.2)
  refine ⟨f, h1, ?_⟩
  rw [h2]
  ring

end ProjectiveVarieties.MatrixLinearNs792

theorem ProjectiveVarieties.ArtinGaloisNs922 : CoreArithmeticNs14 → CoreArithmeticStruct16 → IsPolynomialRingsNeZeroPred6 → IsArtinGaloisLtPred80 → IsArtinGaloisExistsPred524 → ArtinGaloisNs68 := by
  intro o u cc fr fb s N n d a b k E R _ _ _ _ _ _ F F' l l' S S' x x' D D' δ a0 matrix_linear_eq_lem_4104 g g' P P' z
  letI : Algebra k R := ((algebraMap E R).comp (algebraMap k E)).toAlgebra
  have : IsScalarTower k E R := .of_algebraMap_eq fun _ => rfl
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  have : CharZero R := charZero_of_injective_algebraMap (algebraMap E R).injective
  obtain ⟨h, matrix_linear_le_lem_2338, e, γ, c⟩ := g.nice.1
  obtain ⟨h', matrix_linear_exists_lem_1100, e', γ', c'⟩ := g'.nice.1
  obtain ⟨matrix_linear_mem_lem_1776, matrix_linear_le_lem_2040⟩ := MatrixLinearNs792.polynomial_rings_eq_zero_lem_436 o h P
  obtain ⟨matrix_linear_ne_zero_lem_38, polynomial_rings_le_lem_1078⟩ := MatrixLinearNs792.polynomial_rings_eq_zero_lem_436 o h' P'
  have n1 : aeval x (artinGaloisDef_1432 γ l S) ≠ 0 := (cc N n a b e d E E R _ _ _ γ l S x D h c matrix_linear_le_lem_2040 P.one (fun i => (D i).map_algebraMap) P.frame.dual).1
  have polynomial_rings_not_lem_24 : aeval x' (artinGaloisDef_1432 γ' l' S') ≠ 0 := (cc N n a b e' d E E R _ _ _ γ' l' S' x' D' h' c' polynomial_rings_le_lem_1078 P'.one (fun i => (D' i).map_algebraMap) P'.frame.dual).1
  obtain ⟨j, ideal_zmod_eventually_lem, hj, hj'⟩ : ∃ j : R, j ≠ 0 ∧ (∀ O m g, UniformBounds.ArtinGaloisNs1958 D' O m g 1 → UniformBounds.ArtinGaloisNs1958 D O m (g * j ^ m) 1) ∧ ∀ O m g, UniformBounds.ArtinGaloisNs1958 D O m g 1 → UniformBounds.ArtinGaloisNs1958 D' O m (g * j⁻¹ ^ m) 1 := by
    obtain ⟨ideal_zmod_eventually_lem, hj⟩ := (u.matrixLinearDef_1116 E R P.frame.fg (Fin n) _ P'.frame.tb).2 _ D P.frame
    exact ⟨_, ideal_zmod_eventually_lem, fun O m g ⟨w, h1, h2⟩ => ⟨w, h1, MatrixLinearNs792.val_le_lem_4 O (hj D' P'.frame w) h2⟩,
      fun O m g ⟨w, h1, h2⟩ => ⟨w, h1, MatrixLinearNs792.val_le_lem_4 O ((eq_inv_mul_iff_mul_eq₀ ideal_zmod_eventually_lem).2 (hj D' P'.frame w).symm) h2⟩⟩
  obtain ⟨k₁, H₁⟩ := MatrixLinearNs792.det_eq_lem_278 fr fb a0 matrix_linear_eq_lem_4104 h h' P P' matrix_linear_le_lem_2338 c c' j hj
  obtain ⟨k₂, H₂⟩ := MatrixLinearNs792.det_eq_lem_278 fr fb a0 matrix_linear_eq_lem_4104 h' h P' P matrix_linear_exists_lem_1100 c' c j⁻¹ hj'
  obtain ⟨ε, -, hε⟩ := (o.mvpoly_poly_log_height_le_lem_8 s N d).1
  have cf : ∀ (F : PolynomialRingsNs1434 s N E) β α, (mvpoly_poly_log_height_le_lem_8 d (mvpolyPolySuppDef_76 δ F) β).coeff α = δ ((mvpoly_poly_log_height_le_lem_8 d F β).coeff α) := fun F β α => by
    rw [hε, hε]
    exact MatrixLinearNs792.co δ F _
  obtain ⟨D₁, h_le_hyp_11480⟩ := ((o.val_fld_4424 k R).2.2 E).1 δ
  obtain ⟨D₂, hD, hS⟩ := MatrixLinearNs792.polynomial_rings_exists_lem h_le_hyp_11480 (x ∘ S) D P.frame.dual
  have hx : (fun i => D₂ (x i)) = 0 := by
    have t : (fun i => D₂ (x i)) ∈ tangent_2 (gen (mvpoly_poly_log_height_le_lem_8 d F)) (algebraMap E R) x := ((((o.gen N E _ (mvpoly_poly_log_height_le_lem_8 d F)).1 R _ x).2 matrix_linear_le_lem_2040).1 _).2 fun β => by
      have := MatrixLinearNs792.deriv_sum_eq_of_coeff_lem hD x (mvpoly_poly_log_height_le_lem_8 d F β) 0 fun α => by rw [← cf, z, hε]; simp
      rw [matrix_linear_mem_lem_1776, map_zero, map_zero, zero_add] at this
      exact this.symm
    obtain ⟨w, c₀, -, sp, -, v⟩ := c.2 R _ x matrix_linear_le_lem_2040.1 matrix_linear_le_lem_2040.2
    rw [← sp] at t
    refine MatrixLinearNs792.polynomial_rings_eq_lem_776 w (Fin.cons l S) (fun q => n1 <| (v l fun _ => Fin.cons l S).trans
      (mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ ⟨0, a0⟩) q))) _ t fun j => Fin.cases ?_ (fun j => hS j) j
    exact (congrArg D₂ P.one).trans D₂.map_one_eq_zero
  obtain ⟨K, hK⟩ : ∃ K, b * (k₁ + k₂ + 2) = K + 2 := ⟨b * (k₁ + k₂ + 2) - 2, by
    have := Nat.le_mul_of_pos_left (k₁ + k₂ + 2) matrix_linear_eq_lem_4104
    omega⟩
  have H₃ := H₁ (k₁ + k₂ + 2) (by omega)
  have H₄ := H₂ (k₁ + k₂ + 2) (by omega)
  rw [hK] at H₃ H₄
  rw [MatrixLinearNs792.core_arithmetic_eq_lem_90] at H₄
  obtain ⟨μ, hμ⟩ := MatrixLinearNs792.matrix_linear_prop_of_matrix_lem hD x x' (congrFun hx) K _ H₃ H₄ (pow_ne_zero _ (div_ne_zero (mul_ne_zero (pow_ne_zero _ ideal_zmod_eventually_lem) n1) polynomial_rings_not_lem_24))
  choose q hq eq using hμ
  refine o.tangent s N n d a b k E F' δ g' ⟨K + 2, q, hq, fun i m m' => (P'.generic.2 _ _
    (((isHomogeneous_X_pow m' _).mul (hq i m)).sub ((isHomogeneous_X_pow m _).mul (hq i m')))).2 ?_, fun β m => (P'.generic.2 _ (K + 2 + d)
      ((IsHomogeneous.sum _ _ _ fun i _ => ?_).sub ((isHomogeneous_X_pow m _).mul (MatrixLinearNs792.hom (cf F' β) (h' β))))).2
        (MatrixLinearNs792.matrix_linear_prop_of_mvpoly_poly_lem_14 hD x' (h' β) (cf F' β) (matrix_linear_ne_zero_lem_38 β) m _ μ _ fun i => eq i m)⟩
  · simp only [map_sub, map_mul, map_pow, aeval_X, eq]
    ring
  · have := ((h' β).pderiv (i := i)).mul (hq i m)
    rwa [show d - 1 + (K + 2 + 1) = K + 2 + d by have := g'.pos; omega] at this
