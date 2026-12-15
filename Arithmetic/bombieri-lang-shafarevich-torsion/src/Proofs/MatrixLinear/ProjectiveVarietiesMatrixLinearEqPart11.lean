import Proofs.MatrixLinear.ProjectiveVarietiesDefsCombinatoricsGraphNs8
import Proofs.MatrixLinear.MatrixLinearNs1046Shift

set_option autoImplicit false
open MvPolynomial
namespace ProjectiveVarieties

theorem matrix_linear_eq_lem_6924 : IsIdealIffPred12 → IsDerivSumIffPred → IsIdealCoeffSumExistsPred → MatrixLinearNs724 → ConvexMeasureNs280 → CoreArithmeticNs18 := by
  intro artin_galois_le_lem_2234 gb fb cr idealSubmoduleDef N c k J _ _ _ G rk mvpolyPolySumDef_62 L _ φ x on
  classical
  obtain ⟨ι, κ, hΔ⟩ := rk L φ x on
  haveI : CharZero L := charZero_of_injective_ringHom φ.injective
  obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, -⟩ := (gb N k J G).2.2.2 L φ
  have polynomial_rings_eq_lem_3516 := ((gb N k (Fin c) (G ∘ ι)).2.2.2 L φ).1
  obtain ⟨s1, s2, -, witt_subspace_eq_lem_3180, -⟩ := artin_galois_le_lem_2234 N L (gen (complexAnalyticDef_134 φ G))
  obtain ⟨-, -, -, -, -, -, val_mem_lem_44⟩ := artin_galois_le_lem_2234 N k (gen G)
  have d : eval x (mvpolyPolyMvpolyDef (complexAnalyticDef_134 φ (G ∘ ι)) id κ) ≠ 0 := by
    rw [show mvpolyPolyMvpolyDef (complexAnalyticDef_134 φ (G ∘ ι)) id κ = mvpolyPolyMvpolyDef (complexAnalyticDef_134 φ G) ι κ from rfl, polynomial_rings_eq_lem_4406, eval_map]
    exact hΔ
  have matrix_linear_le_lem_2040 : ArtinGaloisNs2186 (gen (complexAnalyticDef_134 φ G)) (RingHom.id L) x := by
    rw [mvpoly_poly_eq_lem_1986]
    exact ((val_mem_lem_44 L φ).2.1 L (RingHom.id L) x).1.2 (by rwa [RingHom.id_comp])
  have val_fld_6358 : ∀ f ∈ IsAbsExistsPred10 (gen (complexAnalyticDef_134 φ G)), eval x f = 0 := fun f hf =>
    (eval₂_id f).symm.trans (((witt_subspace_eq_lem_3180 L (RingHom.id L) x).1.2 matrix_linear_le_lem_2040).2 f hf)
  have mem : ∀ l, complexAnalyticDef_134 φ G l ∈ IsAbsExistsPred10 (gen (complexAnalyticDef_134 φ G)) := fun l => s1 (Ideal.subset_span ⟨l, rfl⟩)
  have hW : ∀ j, ∀ f ∈ IsAbsExistsPred10 (gen (complexAnalyticDef_134 φ G)), ∑ i, pderiv i f * sum_eq_lem_1670 (complexAnalyticDef_134 φ (G ∘ ι)) κ j (X i) ∈ IsAbsExistsPred10 (gen (complexAnalyticDef_134 φ G)) := fun j => by
    have a : ∀ f ∈ gen (complexAnalyticDef_134 φ G), ∑ i, pderiv i f * sum_eq_lem_1670 (complexAnalyticDef_134 φ (G ∘ ι)) κ j (X i) ∈ IsAbsExistsPred10 (gen (complexAnalyticDef_134 φ G)) := fun f hf => by
      refine Submodule.span_induction
        (p := fun f _ => ∑ i, pderiv i f * sum_eq_lem_1670 (complexAnalyticDef_134 φ (G ∘ ι)) κ j (X i) ∈ IsAbsExistsPred10 (gen (complexAnalyticDef_134 φ G))) ?_ (by simp)
        (fun a b _ _ ha hb => ?_) (fun a b hb h => ?_) hf
      · rintro _ ⟨l, rfl⟩
        have e : sum_eq_lem_1670 (complexAnalyticDef_134 φ (G ∘ ι)) κ j (complexAnalyticDef_134 φ G l) =
            mvpolyPolyMvpolyDef (complexAnalyticDef_134 φ G) (Fin.cons l ι : Fin (c + 1) → J) (Fin.cons j κ : Fin (c + 1) → Fin N) :=
          congrArg Matrix.det (Matrix.ext fun a b => Fin.cases rfl (fun _ => rfl) a)
        rw [← (cr N c L _ κ j).1, e, polynomial_rings_eq_lem_4406, mvpoly_poly_eq_lem_1986]
        exact (val_mem_lem_44 L φ).1 (Ideal.mem_map_of_mem _ (mvpolyPolySumDef_62 _ _))
      · simp only [map_add, add_mul, Finset.sum_add_distrib]
        exact Ideal.add_mem _ ha hb
      · rw [smul_eq_mul, MatrixLinearNs1046.coeff_eq_lem_396]
        exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ h) (Ideal.mul_mem_right _ _ (s1 hb))
    intro f hf
    refine s2.le (show IsSaturated (IsAbsExistsPred10 (gen (complexAnalyticDef_134 φ G))) _ from fun l => ?_)
    obtain ⟨e, he⟩ := (show IsSaturated _ f from hf) l
    have := a _ he
    rw [MatrixLinearNs1046.coeff_eq_lem_396] at this
    exact ⟨e, (Ideal.add_mem_iff_left _ (Ideal.mul_mem_right _ _ hf)).1 this⟩
  obtain ⟨mvpolyPolyDef_950, core_arithmetic_eq_lem_9840⟩ := idealSubmoduleDef N c L (complexAnalyticDef_134 φ (G ∘ ι)) κ x (fun i => val_fld_6358 _ (mem (ι i))) d
  have le : gen (complexAnalyticDef_134 φ (G ∘ ι)) ≤ IsAbsExistsPred10 (gen (complexAnalyticDef_134 φ G)) := Ideal.span_le.2 (by
    rintro _ ⟨i, rfl⟩
    exact mem (ι i))
  have tensorKronecker : ∀ l, ∃ h, eval x h ≠ 0 ∧ h * complexAnalyticDef_134 φ G l ∈ gen (complexAnalyticDef_134 φ (G ∘ ι)) := fun l => core_arithmetic_eq_lem_9840 _ _ fun r => by
    obtain ⟨q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := mvpolyPolyDef_950 (complexAnalyticDef_134 φ G l) r
    have := MatrixLinearNs1046.matrix_linear_prop_of_matrix_lem κ x _ d (fun j i => sum_eq_lem_1670 (complexAnalyticDef_134 φ (G ∘ ι)) κ j (X i)) (fun j => (cr N c L _ κ j).2.2.1) _ val_fld_6358 hW r q witt_subspace_eq_lem_336
      ((Submodule.sub_mem_iff_right _ (Ideal.mem_sup_left (mem l))).1 (sup_le_sup_right le _ core_arithmetic_exists_lem_182))
    rwa [this, map_zero, sub_zero] at core_arithmetic_exists_lem_182
  choose h h1 h2 using tensorKronecker
  letI := φ.toAlgebra
  have deriv_norm_integral_le_lem_2 := fun π => (fb N k L (gen (G ∘ ι))).2.2 Unit J (fun j _ => G j) (fun _ => ∏ l, h l) π fun j => by
    rw [Fintype.sum_unique]
    show complexAnalyticDef_134 φ G j * ∏ l, h l ∈ (gen (G ∘ ι)).map (map φ)
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j), mul_comm, mul_assoc]
    exact polynomial_rings_eq_lem_3516.le (Ideal.mul_mem_left _ _ (h2 j))
  choose g g1 g2 using deriv_norm_integral_le_lem_2
  obtain ⟨π, hπ⟩ := MatrixLinearNs1046.ideal_prime_eq_zero_lem x (∏ l, h l) (by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun l _ => h1 l) (fun π => g π ()) fun π => g1 π ()
  refine ⟨ι, κ, g π (), fun j => ?_, ?_⟩
  · have := g2 π j
    rwa [Fintype.sum_unique, mul_comm] at this
  · rw [eval₂_mul]
    exact mul_ne_zero hπ hΔ

end ProjectiveVarieties
