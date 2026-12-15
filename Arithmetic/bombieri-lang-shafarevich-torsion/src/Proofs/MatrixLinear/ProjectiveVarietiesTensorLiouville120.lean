import Proofs.CoreArithmetic.ProjectiveVarietiesCoreArithmeticStruct194
import Proofs.TensorLiouville.SmoothHypersurfacesAbelianHeightsNs314

noncomputable section

open MvPolynomial SmoothHypersurfaces
open SmoothHypersurfaces.MatrixLinearNs2856 (AbelianHeightsNs314 matrix_det_eq_lem_248 artin_galois_eq_lem_7100 tensor_liouville_eq_lem_86)

namespace ProjectiveVarieties
namespace MatrixLinearNs2856
variable {k E : Type} [Field k] [Algebra k ℂ] [Field E] [Algebra k E] {s N n d p : ℕ}

theorem tensorLiouvilleDef_120 (tb : IsSubmoduleCoeffExistsPred) {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (F : PolynomialRingsNs1434 s N A) :
    complexAnalyticDef_134 f (mvpoly_poly_log_height_le_lem_8 d F) = mvpoly_poly_log_height_le_lem_8 d (map f F) := by
  obtain ⟨⟨e, -, he⟩, -⟩ := tb s N d
  exact _root_.funext fun β => MvPolynomial.ext _ _ fun α => (coeff_map _ _ _).trans (by rw [he, he, coeff_map])

theorem tot_deg_ne_zero_lem_2 (artin_galois_le_lem_2234 : IsCoeffEqPred10) (ib : IsCoeffNormSumExistsPred) {a₀ b₀ : ℕ} {c : ℝ} {θ : ConvexMeasureNs86 N (CoreArithmeticNs30 s N d)}
    (artinGaloisDef_1108 : ContSuppStruct n d a₀ b₀ c θ) (e : PolynomialRingsNs1714 s N (N - (n + 1)) d) (l : Fin e.t) (A : Subalgebra k E) [Algebra.FiniteType k A]
    (δ : Fin p → Derivation k E E) (δ' : Fin p → Derivation k A A) (hδ : ∀ i (a : A), (δ' i a : E) = δ i a) (G : PolynomialRingsNs1434 s N A)
    (hG : IsSuppSubsetPred d G) (lin_indep_exists_lem : IsMatrixLinearExistsPred82 n d a₀ b₀ (mvpoly_poly_log_height_le_lem_8 d G)) (G₀ : PolynomialRingsNs1434 s N E) (e0 : map (A.val : A →+* E) G = G₀)
    (h0 : mvpolyPolyMatrixDef_16 G₀ (e.φ l) ≠ 0) :
    AbelianHeightsNs314 A (IsSuppAbsLePred d θ δ' G) fun O w m => (∀ α, G₀.coeff α ∈ O) → O.valuation (mvpolyPolyMatrixDef_16 G₀ (e.φ l)) = 1 →
      ∃ α : Fin p → ConvexMeasureNs106 s N →₀ ℕ, O.valuation w ≤ O.valuation (Matrix.of fun b a => δ a (G₀.coeff (α b))).det ^ m := by
  classical
  obtain ⟨a, a', B, hB⟩ := ib s N n d a₀ b₀ p c θ e artinGaloisDef_1108
  replace hB := fun φ R => hB k A δ' G φ l R hG lin_indep_exists_lem
  replace hG : G.support ⊆ IsMatrixSumEqPred s N d := hG
  generalize IsMatrixSumEqPred s N d = S at hB hG
  have core_arithmetic_eq_lem_15176 : mvpolyPolyMatrixDef_16 G₀ (e.φ l) = (mvpolyPolyMatrixDef_16 G (e.φ l) : A) := e0 ▸ ((artin_galois_le_lem_2234 s N A G).2.2.2.2.2.1 E (A.val : A →+* E)).2.2.2.1 _
  have hc : ∀ α, G₀.coeff α = (G.coeff α : A) := fun α => e0 ▸ coeff_map _ _ _
  obtain ⟨u, u0, u1⟩ : ∃ u : Option S → A, u none = 1 ∧ ∀ α, u (some α) = G.coeff α :=
    ⟨fun o => o.elim 1 fun α => G.coeff α, rfl, fun _ => rfl⟩
  obtain ⟨μ, hμ⟩ : ∃ μ : (Fin p → S) → A, ∀ α, μ α = (Matrix.of fun i j => δ' i (G.coeff (α j).1)).det :=
    ⟨_, fun _ => rfl⟩
  refine ⟨Option S × (Fin p → S), inferInstance, fun x => u x.1 ^ a * μ x.2, mvpolyPolyMatrixDef_16 G (e.φ l) ^ a',
    ⟨pow_ne_zero _ fun h => h0 (by rw [core_arithmetic_eq_lem_15176, h]; rfl), max B 0, fun φ => ?_⟩, ?_⟩
  · obtain ⟨o, -, ho⟩ := Finset.exists_max_image Finset.univ (fun o => ‖φ (u o)‖) Finset.univ_nonempty
    have h1 := hB φ ‖φ (u o)‖ (by simpa [u0] using ho none (Finset.mem_univ _)) (fun α => by
      by_cases h : α ∈ S
      · have := ho (some ⟨α, h⟩) (Finset.mem_univ _)
        rw [u1] at this
        exact this
      · rw [notMem_support_iff.1 fun h' => h (hG h'), map_zero, norm_zero]
        exact norm_nonneg _)
    rw [mul_assoc] at h1
    refine h1.trans (mul_le_mul (le_max_left _ _) ?_ (by positivity) (le_max_right _ _))
    rw [Fintype.sum_prod_type]
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun o => ∑ α, ‖φ (u o ^ a * μ α)‖ ^ 2)
      (fun _ _ => by positivity) (Finset.mem_univ o))
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [← hμ, map_mul, map_pow, norm_mul, norm_pow]
    ring
  · rintro O w m ⟨o, α⟩ h hO h1
    refine ⟨fun b => α b, ?_⟩
    have e1 : (μ α : E) = (Matrix.of fun b a => δ a (G₀.coeff (α b))).det := by
      rw [hμ, ← Matrix.det_transpose (Matrix.of fun b a => δ a (G₀.coeff (α b)))]
      refine (matrix_det_eq_lem_248 (A.val : A →+* E) _).trans (congrArg Matrix.det ?_)
      ext i j
      exact (hδ _ _).trans (congrArg (δ i) (hc _).symm)
    have e2 : O.valuation (u o : E) ≤ 1 := (O.valuation_le_one_iff _).2 (by
      cases o with
      | none => rw [u0]; exact O.one_mem
      | some β => rw [u1, ← hc]; exact hO _)
    simp only [Subalgebra.coe_mul, Subalgebra.coe_pow, map_mul, map_pow] at h
    rw [← core_arithmetic_eq_lem_15176, h1, one_pow, one_pow, mul_one, e1] at h
    exact h.trans (pow_le_pow_left' (mul_le_of_le_one_left' (pow_le_one' e2 a)) m)

end MatrixLinearNs2856

theorem tensor_liouville_prop_lem_94 : CoreArithmeticStruct302 → IsPolynomialRingsEqPred1062 → SmoothHypersurfaces.PolynomialRingsStruct350 → SmoothHypersurfaces.CoreArithmeticNs50 → IsMvpolyPolySumNeZeroPred → IsPolynomialRingsEqPred304 → IsCoeffNormSumExistsPred → CombinatoricsGraphNs168 →
    SmoothHypersurfaces.MatrixDetValStruct2 → NormStruct10 → Core := by
  intro matrix_linear_eq_lem_7804 complexAnalyticDef_42 artin_galois_eq_lem_276 st core_arithmetic_eq_lem_16174 pi ib IsCoreArithmeticLtPred24 mvpoly_poly_le_of_submodule_lem matrix_linear_eq_lem_2540 s N n d a₀ b₀ c θ 𝒞 artinGaloisDef_1108 p k E J _ _ _ _ _ τ δ F h hp fg tb hδ hP inj
  classical
  have : CharZero k := (algebraMap k ℂ).charZero
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  have artin_galois_le_lem_2234 := matrix_linear_eq_lem_7804.matrixSumMatrixDef_20
  obtain ⟨e⟩ := complexAnalyticDef_42 s N (N - (n + 1)) d
  obtain ⟨hF, lin_indep_exists_lem, -⟩ := 𝒞.basic E F hP
  obtain ⟨h_step_hyp_52166, f₇, h₇⟩ := IsCoreArithmeticLtPred24 s N n d a₀ b₀ p c θ k E F artinGaloisDef_1108 lin_indep_exists_lem
  obtain ⟨h_step_hyp_63446, h_step_hyp_2624, h₈⟩ := 𝒞.inj p k E F δ hP fun v Y core_arithmetic_eq_lem_15176 => by
    have ap : ∀ x, (∑ a, v a • δ a : Derivation k E E) x = ∑ a, v a * δ a x := fun x => by
      have := map_sum (Derivation.coeFnAddMonoidHom : Derivation k E E →+ E → E) (fun a => v a • δ a) Finset.univ
      exact (congrFun this x).trans (Finset.sum_apply _ _ _)
    funext b
    have := ap (τ b)
    rw [inj _ Y core_arithmetic_eq_lem_15176] at this
    simpa [hδ] using this.symm
  obtain ⟨h_step_hyp_16158, h_step_hyp_30998, h₉⟩ := matrix_linear_eq_lem_7804.val_fld_5356 N n d a₀ b₀ E _ _ lin_indep_exists_lem
  choose T f hT' using fun j => matrix_linear_eq_lem_7804.val_fld_5356 N n d a₀ b₀ E _ _ (𝒞.basic E _ (𝒞.move E F (h j) hP)).2.1
  obtain ⟨q, A', ε, D, z, lc, polynomial_rings_iff_lem_290⟩ := mvpoly_poly_le_of_submodule_lem k E p τ h_step_hyp_52166 fg tb f₇
  have ex : ∀ (D : Derivation k E E) x, D x = ∑ a, D (τ a) * δ a x := fun D x =>
    (((artin_galois_eq_lem_276 k E).2.2 E).2 p τ δ tb hδ D x).trans (Finset.sum_congr rfl fun a _ => mul_comm _ _)
  choose g hg using fun ν => (lc ν).1.1
  obtain ⟨A, coreArithmeticDef_1330, fr, hT, δ', prop_fld_1140⟩ := st k E (Fin p) ((⋃ ν, (g ν : Set E)) ∪ (Set.range fun ν => (ε ν)⁻¹) ∪
    (Set.range fun x : Fin q × Fin p × Fin p => D x.1 x.2.1 (τ x.2.2)) ∪ Set.range τ ∪ F.coeffs ∪
    (Set.range fun x : J × Fin N × Fin N => (h x.1).val x.2.1 x.2.2) ∪
    (Set.range fun x : J × Fin N × Fin N => ((h x.1)⁻¹).val x.2.1 x.2.2) ∪ h_step_hyp_63446 ∪ h_step_hyp_16158 ∪ ⋃ j, T j) δ fg
    ((((((((((Set.finite_iUnion fun ν => (g ν).finite_toSet).union (Set.finite_range _)).union (Set.finite_range _)).union
      (Set.finite_range _)).union F.coeffs.finite_toSet).union (Set.finite_range _)).union (Set.finite_range _)).union
      h_step_hyp_2624).union h_step_hyp_30998).union (Set.finite_iUnion f))
  simp only [Set.union_subset_iff, Set.range_subset_iff, Set.iUnion_subset_iff] at hT
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨t1, t2⟩, matrix_linear_le_lem_2088⟩, matrix_linear_lt_lem_352⟩, matrix_linear_eq_lem_12402⟩, matrix_linear_prop_lem_1706⟩, matrix_linear_eq_lem_1684⟩, t8⟩, t9⟩, t10⟩ := hT
  have : Algebra.FiniteType k A := (Subalgebra.fg_iff_finiteType A).1 coreArithmeticDef_1330
  obtain ⟨F', IsArtinGaloisLtPred82⟩ := (mem_range_map_iff_coeffs_subset (f := (A.val : A →+* E)) (x := F)).2 fun x hx => ⟨⟨x, matrix_linear_eq_lem_12402 hx⟩, rfl⟩
  have hF' : IsSuppSubsetPred d F' := fun α hα => hF (by
    rwa [← IsArtinGaloisLtPred82, support_map_of_injective F' (f := (A.val : A →+* E)) Subtype.val_injective])
  have prop_fld_1548 : IsMatrixLinearExistsPred82 n d a₀ b₀ (mvpoly_poly_log_height_le_lem_8 d F') := h₉ A (A.val : A →+* E) _ Subtype.val_injective (fun x hx => ⟨⟨x, t9 hx⟩, rfl⟩)
    ((MatrixLinearNs2856.tensorLiouvilleDef_120 matrix_linear_eq_lem_7804.mvpoly_poly_log_height_le_lem_8 _ _).trans (congrArg _ IsArtinGaloisLtPred82))
  choose h' artin_galois_eq_lem_8148 using fun j => tensor_liouville_eq_lem_86 A (h j) (fun a b => matrix_linear_prop_lem_1706 (j, a, b)) fun a b => matrix_linear_eq_lem_1684 (j, a, b)
  have key : ∀ j : Fin q ⊕ {x : J × Fin e.t // mvpolyPolyMatrixDef_16 (matrixSumMatrixDef_20 (h x.1).val F) (e.φ x.2) ≠ 0}, AbelianHeightsNs314 A (IsSuppAbsLePred d θ δ' F') (j.elim
      (fun ν O w m => (∀ a ∈ A' ν, a ∈ O) → O.valuation (Matrix.of fun b i => D ν b (z ν i) / z ν i).det = 1 →
        O.valuation w ≤ O.valuation (Matrix.of fun b a => δ a (z ν b) / z ν b).det ^ m)
      fun x O w m => (∀ α, (matrixSumMatrixDef_20 (h x.1.1).val F).coeff α ∈ O) → O.valuation (mvpolyPolyMatrixDef_16 (matrixSumMatrixDef_20 (h x.1.1).val F) (e.φ x.1.2)) = 1 →
        ∃ α : Fin p → ConvexMeasureNs106 s N →₀ ℕ, O.valuation w ≤
          O.valuation (Matrix.of fun b a => δ a ((matrixSumMatrixDef_20 (h x.1.1).val F).coeff (α b))).det ^ m) := by
    rintro (ν | ⟨⟨j, l⟩, hx⟩)
    · obtain ⟨q', y, B, hy, hB⟩ := h₇ (A' ν) A (ε ν) (D ν) δ' (Matrix.of fun b a => ⟨_, matrix_linear_le_lem_2088 (ν, b, a)⟩) F' (lc ν).1
        (hg ν ▸ Algebra.adjoin_le (t1 ν)) (t2 ν) IsArtinGaloisLtPred82 fun b x => (ex _ _).trans
          (Finset.sum_congr rfl fun a _ => by rw [prop_fld_1140]; rfl)
      have core_arithmetic_exists_lem_920 : (Matrix.of fun b i => D ν b (z ν i) / z ν i).det =
          ((Matrix.of fun b a => (⟨_, matrix_linear_le_lem_2088 (ν, b, a)⟩ : A)).det : A) * (Matrix.of fun b a => δ a (z ν b) / z ν b).det := by
        rw [← Matrix.det_transpose (Matrix.of fun b a => δ a (z ν b) / z ν b)]
        refine Eq.trans ?_ (congrArg (· * _) (matrix_det_eq_lem_248 (A.val : A →+* E) _).symm)
        rw [← Matrix.det_mul]
        congr 1
        ext b i
        rw [Matrix.of_apply, ex, Matrix.mul_apply, Finset.sum_div]
        exact Finset.sum_congr rfl fun a _ => mul_div_assoc _ _ _
      have := artin_galois_eq_lem_7100 A (A' ν) _ _ _ (core_arithmetic_exists_lem_920 ▸ (lc ν).2.2) y B hy hB
      rw [← core_arithmetic_exists_lem_920] at this
      exact this
    · have em : map (A.val : A →+* E) (matrixSumMatrixDef_20 (h' j).val F') = matrixSumMatrixDef_20 (h j).val F := by
        rw [((artin_galois_le_lem_2234 s N A F').2.2.2.2.2.1 E _).1, artin_galois_eq_lem_8148, IsArtinGaloisLtPred82]
      have fj : IsMatrixLinearExistsPred82 n d a₀ b₀ (mvpoly_poly_log_height_le_lem_8 d (matrixSumMatrixDef_20 (h' j).val F')) := hT' j A (A.val : A →+* E) _ Subtype.val_injective
        (fun x hx => ⟨⟨x, t10 j hx⟩, rfl⟩) ((MatrixLinearNs2856.tensorLiouvilleDef_120 matrix_linear_eq_lem_7804.mvpoly_poly_log_height_le_lem_8 _ _).trans (congrArg _ em))
      have := MatrixLinearNs2856.tot_deg_ne_zero_lem_2 artin_galois_le_lem_2234 ib artinGaloisDef_1108 e l A δ δ' prop_fld_1140 (matrixSumMatrixDef_20 (h' j).val F') (((artin_galois_le_lem_2234 s N A F').2.2.2.1 d hF').1 _) fj _ em hx
      rw [pi s N n d a₀ b₀ p c θ k A δ' F' (h' j) artinGaloisDef_1108 hF' prop_fld_1548 fj] at this
      exact this
  choose κ val_fld_5940 a b hb hQ using key
  have := Fintype.ofFinite (Fin q ⊕ {x : J × Fin e.t // mvpolyPolyMatrixDef_16 (matrixSumMatrixDef_20 (h x.1).val F) (e.φ x.2) ≠ 0})
  have diff_on_diff_fld : ∀ i j, δ' i (⟨τ j, matrix_linear_lt_lem_352 j⟩ : A) = if i = j then 1 else 0 := fun i j => Subtype.ext (by
    rw [prop_fld_1140, hδ]
    split_ifs <;> rfl)
  obtain ⟨m, t, m0, t0, hs⟩ := matrix_linear_eq_lem_2540 k E _ p A (fun i => ⟨τ i, matrix_linear_lt_lem_352 i⟩) δ' (IsSuppAbsLePred d θ δ' F') κ a b hp coreArithmeticDef_1330 tb diff_on_diff_fld
    (fun i => ⟨δ i, prop_fld_1140 i⟩) (core_arithmetic_eq_lem_16174 s N n d a₀ b₀ p c θ k A _ δ' F' artinGaloisDef_1108 prop_fld_1548 diff_on_diff_fld (h₈ A F' δ' coreArithmeticDef_1330 t8 IsArtinGaloisLtPred82 prop_fld_1140)) hb
  refine ⟨m, t, m0, t0, fun O hO i => ?_⟩
  have sumZmodDef_10 : ((mvpoly_poly_eq_lem (fun i => (⟨τ i, matrix_linear_lt_lem_352 i⟩ : A)) i : A) : E) = mvpoly_poly_eq_lem τ i := Fin.cases rfl (fun _ => rfl) i
  have hq := fun j => (hs O hO i j).elim fun β hβ => hQ j O _ m β hβ
  rw [sumZmodDef_10] at hq
  refine ⟨?_, fun j tac_step_4 => ?_⟩
  · obtain ⟨ν, u, v⟩ := polynomial_rings_iff_lem_290 O hO
    exact ⟨z ν, hq (.inl ν) u v⟩
  · obtain ⟨u, l, v⟩ := (e.good E O _ (((artin_galois_le_lem_2234 s N E F).2.2.2.1 d hF).1 _)).1 tac_step_4
    exact hq (.inr ⟨(j, l), fun w => by simp [w] at v⟩) u v

end ProjectiveVarieties
