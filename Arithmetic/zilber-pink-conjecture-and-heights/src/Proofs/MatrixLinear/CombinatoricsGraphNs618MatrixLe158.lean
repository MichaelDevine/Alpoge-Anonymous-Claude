module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618Prime242
public import Proofs.CoreArithmetic.FieldIntegersMatrixLinear726
public import Proofs.ArtinGalois.FieldIdealZmod

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal Kronecker
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L) {κ κ' : Type} [Fintype κ]
  [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

variable {P : Nat.Primes}

theorem _root_.AnalyticZeroFree.Field.matrix_le_lem_158 {R : Type} [CommRing R] {M : CoreArithmeticNs170 R} {ι : Type} [Fintype ι] [DecidableEq ι]
    (c : R) (A : M.Sub ι) : A.map (c • (1 : Matrix ι ι R)) ≤ A := by
  rw [CoreArithmeticNs170.Sub.convex_measure_iff_lem, CoreArithmeticNs170.Sub.matrix_eq_lem_12]
  rintro _ ⟨x, hx, rfl⟩
  rw [convex_measure_eq_lem_5700, core_arithmetic_eq_lem_248]
  exact A.1.smul_mem c hx

theorem matrix_linear_eq_of_matrix_lem_272 (ι : 𝓞 L →+* PrimeZmodPrimeStruct P) (t : Matrix κ' κ (𝓞 L)) :
    t.map ι * matrixDef_320 h.ω ι κ = matrixDef_320 h.ω ι κ' * (matrixDef_8 h.ω t).map (Int.castRingHom (PrimeZmodPrimeStruct P)) := by
  ext k' ⟨i, c⟩
  have hx : ι (t k' i) * ι (h.ω c) = ∑ a, ι (h.ω a) * ((h.ω.repr (t k' i * h.ω c) a : ℤ) : PrimeZmodPrimeStruct P) := by
    rw [← map_mul]
    conv_lhs => rw [← h.ω.sum_repr (t k' i * h.ω c)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_zsmul, zsmul_eq_mul, mul_comm]
  simp only [Matrix.mul_apply, Matrix.map_apply, matrixDef_320, matrixDef_8, Fintype.sum_prod_type, mul_ite, mul_zero,
    ite_mul, zero_mul, eq_intCast]
  simpa [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.sum_ite_irrel] using hx

theorem matrix_eq_lem_2410 (ι : 𝓞 L →+* PrimeZmodPrimeStruct P) (a : 𝓞 L) :
    matrixDef_320 h.ω ι κ * (matrixDef_8 h.ω (a • (1 : Matrix κ κ (𝓞 L)))).map (Int.castRingHom (PrimeZmodPrimeStruct P)) =
      ι a • matrixDef_320 h.ω ι κ := by
  rw [← matrix_linear_eq_of_matrix_lem_272]
  have : (a • (1 : Matrix κ κ (𝓞 L))).map ι = ι a • (1 : Matrix κ κ (PrimeZmodPrimeStruct P)) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [this, Matrix.smul_mul, Matrix.one_mul]

theorem matrix_le_lem_98 (S : h.W.M.Sub κ) (a : 𝓞 L) :
    (h.A.red P (h.e κ S)).map ((matrixDef_8 h.ω (a • (1 : Matrix κ κ (𝓞 L)))).map (Int.castRingHom (PrimeZmodPrimeStruct P))) ≤
      h.A.red P (h.e κ S) := by
  refine le_trans (h.A.convex_measure_le_of_matrix_lem_34 P (matrixDef_8 h.ω (a • (1 : Matrix κ κ (𝓞 L)))) (h.e κ S)).1 ((h.A.red P).mono ?_)
  have e0 : matrixMatrixDef_262 ℚ (matrixDef_8 h.ω (a • (1 : Matrix κ κ (𝓞 L)))) = matrixDef_8 h.b (toF (a • (1 : Matrix κ κ (𝓞 L)))) :=
    (sum_eq_of_matrix_lem_196 h.ω h.b h.b_eq _).symm
  rw [e0, ← h.e_map]
  refine OrderHomClass.mono (h.e κ) ?_
  have : toF (𝔽 := L) (a • (1 : Matrix κ κ (𝓞 L))) = (a : L) • (1 : Matrix κ κ L) := by
    ext i j
    by_cases hij : i = j <;> simp [toF, hij]
  rw [this]
  exact matrix_le_lem_158 _ _

theorem matrix_le_lem_34 {X : (h.A.res P).M.Sub (κ × h.D)}
    (hX : ∀ a : 𝓞 L, X.map ((matrixDef_8 h.ω (a • (1 : Matrix κ κ (𝓞 L)))).map (Int.castRingHom (PrimeZmodPrimeStruct P))) ≤ X)
    (t : Matrix κ' κ (𝓞 L)) (a : 𝓞 L) :
    (X.map ((matrixDef_8 h.ω t).map (Int.castRingHom (PrimeZmodPrimeStruct P)))).map
        ((matrixDef_8 h.ω (a • (1 : Matrix κ' κ' (𝓞 L)))).map (Int.castRingHom (PrimeZmodPrimeStruct P))) ≤
      X.map ((matrixDef_8 h.ω t).map (Int.castRingHom (PrimeZmodPrimeStruct P))) := by
  have hc : (matrixDef_8 h.ω (a • (1 : Matrix κ' κ' (𝓞 L)))).map (Int.castRingHom (PrimeZmodPrimeStruct P)) *
      (matrixDef_8 h.ω t).map (Int.castRingHom (PrimeZmodPrimeStruct P)) =
      (matrixDef_8 h.ω t).map (Int.castRingHom (PrimeZmodPrimeStruct P)) *
        (matrixDef_8 h.ω (a • (1 : Matrix κ κ (𝓞 L)))).map (Int.castRingHom (PrimeZmodPrimeStruct P)) := by
    rw [← Matrix.map_mul, ← Matrix.map_mul, ← matrix_linear_prop_lem_2382, ← matrix_linear_prop_lem_2382, Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_smul, Matrix.mul_one]
  rw [CoreArithmeticNs170.Sub.matrix_eq_lem_46, hc, ← CoreArithmeticNs170.Sub.matrix_eq_lem_46]
  exact CoreArithmeticNs170.Sub.matrix_le_lem_6 _ (hX a)

open Classical in
theorem matrix_eq_lem_2556 (hP : CoreArithmeticNs3170 L P) (s : Finset (𝓞 L →+* PrimeZmodPrimeStruct P)) (hs : ∀ ι, ι ∈ s) :
    ∃ W : Matrix h.D s (PrimeZmodPrimeStruct P),
      (Matrix.of fun (ι : s) j => ι.1 (h.ω j)) * W = 1 ∧ W * (Matrix.of fun (ι : s) j => ι.1 (h.ω j)) = 1 := by
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  have hli : LinearIndependent (PrimeZmodPrimeStruct P) (fun ι : s => fun j => ι.1 (h.ω j)) :=
    (lin_indep_zmod_eq_of_discr_lem (L := L) (P : ℕ) hP h.ω).comp (fun ι : s => ι.1) Subtype.val_injective
  have hcard : Fintype.card s = Fintype.card h.D := by
    rw [← Nat.card_eq_fintype_card, Nat.card_congr (Equiv.subtypeUnivEquiv hs),
      finrank_card_eq_of_discr_lem (L := L) (P : ℕ) hP, Module.finrank_eq_card_basis h.b]
  let eqv : h.D ≃ s := Fintype.equivOfCardEq hcard.symm
  let tensorLiouvilleDef_40 : Matrix s s (PrimeZmodPrimeStruct P) := (Matrix.of fun (ι : s) j => ι.1 (h.ω j)).submatrix id eqv.symm
  have hVs : IsUnit tensorLiouvilleDef_40 := by
    rw [← Matrix.linearIndependent_rows_iff_isUnit]
    exact hli.map' (LinearEquiv.funCongrLeft (PrimeZmodPrimeStruct P) (PrimeZmodPrimeStruct P) eqv.symm).toLinearMap (LinearEquiv.ker _)
  have diff_det_eq_of_matrix_lem_6 : IsUnit tensorLiouvilleDef_40.det := (Matrix.isUnit_iff_isUnit_det tensorLiouvilleDef_40).mp hVs
  have hV : (Matrix.of fun (ι : s) j => ι.1 (h.ω j)) = tensorLiouvilleDef_40.submatrix id eqv := by
    ext ι j
    simp [tensorLiouvilleDef_40]
  refine ⟨tensorLiouvilleDef_40⁻¹.submatrix eqv id, ?_, ?_⟩
  · rw [hV, ← Matrix.submatrix_mul _ _ _ _ _ eqv.bijective, Matrix.mul_nonsing_inv _ diff_det_eq_of_matrix_lem_6, Matrix.submatrix_id_id]
  · rw [hV, ← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id, Matrix.nonsing_inv_mul _ diff_det_eq_of_matrix_lem_6,
      Matrix.submatrix_one_equiv]

theorem sum_mem_of_matrix_lem_14 (hP : CoreArithmeticNs3170 L P) (s : Finset (𝓞 L →+* PrimeZmodPrimeStruct P)) (hs : ∀ ι, ι ∈ s)
    (Y : (h.A.res P).M.Sub (κ' × h.D))
    (hY : ∀ a : 𝓞 L, Y.map ((matrixDef_8 h.ω (a • (1 : Matrix κ' κ' (𝓞 L)))).map (Int.castRingHom (PrimeZmodPrimeStruct P))) ≤ Y) :
    ∑ ι ∈ s, ConvexMeasureNs826.matrixLinearDef_900 (M := (h.A.res P).M) (Y.map (matrixDef_320 h.ω ι κ')) = ConvexMeasureNs826.matrixLinearDef_900 (M := (h.A.res P).M) Y := by
  classical
  obtain ⟨W, hVW, hWV⟩ := h.matrix_eq_lem_2556 hP s hs
  let h_matrix_hyp_44 : Matrix (κ' × s) (κ' × h.D) (PrimeZmodPrimeStruct P) :=
    (1 : Matrix κ' κ' (PrimeZmodPrimeStruct P)) ⊗ₖ (Matrix.of fun (ι : s) j => ι.1 (h.ω j))
  let IsExpNormExistsPred16 : Matrix (κ' × h.D) (κ' × s) (PrimeZmodPrimeStruct P) := (1 : Matrix κ' κ' (PrimeZmodPrimeStruct P)) ⊗ₖ W
  have h_step_hyp_21750 : IsExpNormExistsPred16 * h_matrix_hyp_44 = 1 := by
    simp only [IsExpNormExistsPred16, h_matrix_hyp_44]
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hWV, Matrix.one_kronecker_one]
  have artin_galois_le_lem_3434 : ∀ (p : κ' × s) q, h_matrix_hyp_44 p q = matrixDef_320 h.ω p.2.1 κ' p.1 q := by
    rintro ⟨k, ι⟩ ⟨k'', j⟩
    by_cases hk : k = k'' <;> simp [h_matrix_hyp_44, matrixDef_320, hk]
  have hlg : ConvexMeasureNs826.matrixLinearDef_900 (M := (h.A.res P).M) (Y.map h_matrix_hyp_44) = ConvexMeasureNs826.matrixLinearDef_900 (M := (h.A.res P).M) Y := by
    refine le_antisymm (ConvexMeasureNs826.matrix_le_lem_96 _ _) ?_
    calc ConvexMeasureNs826.matrixLinearDef_900 (M := (h.A.res P).M) Y = ConvexMeasureNs826.matrixLinearDef_900 (M := (h.A.res P).M) ((Y.map h_matrix_hyp_44).map IsExpNormExistsPred16) := by
          rw [CoreArithmeticNs170.Sub.matrix_eq_lem_46, h_step_hyp_21750, CoreArithmeticNs170.Sub.matrix_eq_lem]
      _ ≤ _ := ConvexMeasureNs826.matrix_le_lem_96 _ _
  have h_step_hyp_13398 : ∀ ι' ι : s, ∑ j, W j ι * ι'.1 (h.ω j) = if ι' = ι then 1 else 0 := by
    intro ι' ι
    have := congrFun (congrFun hVW ι') ι
    simpa [Matrix.mul_apply, Matrix.one_apply, mul_comm] using this
  have hpi : Y.map h_matrix_hyp_44 = CoreArithmeticNs170.Sub.coreArithmeticDef_34 fun ι : s => Y.map (matrixDef_320 h.ω ι.1 κ') := by
    apply CoreArithmeticNs170.Sub.ext
    intro y
    rw [CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6, CoreArithmeticNs170.Sub.matrix_linear_iff_lem_6]
    constructor
    · rintro ⟨x, hx, rfl⟩ ι
      rw [CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6]
      refine ⟨x, hx, ?_⟩
      funext k
      simp only [matrix_sum_iff_lem_12, artin_galois_le_lem_3434]
    · intro hy
      choose xs hxs hxy using fun ι : s => CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6.mp (hy ι)
      let R : h.D → Matrix (κ' × h.D) (κ' × h.D) (PrimeZmodPrimeStruct P) := fun j =>
        (matrixDef_8 h.ω (h.ω j • (1 : Matrix κ' κ' (𝓞 L)))).map (Int.castRingHom (PrimeZmodPrimeStruct P))
      refine ⟨∑ ι : s, ∑ j, W j ι • arithmeticAction _ (R j) (xs ι), ?_, ?_⟩
      · refine Submodule.sum_mem _ fun ι _ => Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
        exact CoreArithmeticNs170.Sub.convex_measure_iff_lem.mp (hY (h.ω j)) (CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6.mpr ⟨xs ι, hxs ι, rfl⟩)
      · have h_discr_finrank_eq_hyp_2 : ∀ j (p : κ' × s) q, (h_matrix_hyp_44 * R j) p q = p.2.1 (h.ω j) * matrixDef_320 h.ω p.2.1 κ' p.1 q := by
          intro j p q
          have := congrFun (congrFun (h.matrix_eq_lem_2410 (κ := κ') p.2.1 (h.ω j)) p.1) q
          rw [Matrix.smul_apply, smul_eq_mul] at this
          rw [← this, Matrix.mul_apply, Matrix.mul_apply]
          simp only [artin_galois_le_lem_3434, R]
        funext ⟨k, ι'⟩
        have hA : ∀ (ι : s) j, arithmeticAction _ h_matrix_hyp_44 (arithmeticAction _ (R j) (xs ι)) (k, ι') =
            ι'.1 (h.ω j) • arithmeticAction _ (matrixDef_320 h.ω ι'.1 κ') (xs ι) k := by
          intro ι j
          rw [core_arithmetic_eq_lem_6568, matrix_sum_iff_lem_12, matrix_sum_iff_lem_12, Finset.smul_sum]
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [h_discr_finrank_eq_hyp_2, mul_smul]
        simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, hA, smul_smul]
        simp only [← Finset.sum_smul, h_step_hyp_13398, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
          Finset.mem_univ, ite_true]
        exact congrFun (hxy ι') k
  rw [← hlg, hpi, ConvexMeasureNs826.card_sum_eq_lem_26]
  exact (Finset.sum_coe_sort s fun ι => ConvexMeasureNs826.matrixLinearDef_900 (M := (h.A.res P).M) (Y.map (matrixDef_320 h.ω ι κ'))).symm

theorem sum_mem_of_matrix_lem_4 (hP : CoreArithmeticNs3170 L P) (s : Finset (𝓞 L →+* PrimeZmodPrimeStruct P)) (hs : ∀ ι, ι ∈ s)
    (t : Matrix κ' κ (𝓞 L)) (S : h.W.M.Sub κ) :
    ∑ ι ∈ s, ConvexMeasureNs826.matrixLinearDef_900 (M := (h.A.res P).M) ((h.primeDef_242 ι S).map (t.map ι)) =
      ConvexMeasureNs826.matrixLinearDef_900 (M := (h.A.res P).M) ((h.A.red P (h.e κ S)).map ((matrixDef_8 h.ω t).map (Int.castRingHom (PrimeZmodPrimeStruct P)))) := by
  have hY := h.matrix_le_lem_34 (P := P) (h.matrix_le_lem_98 (P := P) S) t
  rw [← h.sum_mem_of_matrix_lem_14 hP s hs _ hY]
  refine Finset.sum_congr rfl fun ι _ => ?_
  unfold primeDef_242
  rw [CoreArithmeticNs170.Sub.matrix_eq_lem_46, CoreArithmeticNs170.Sub.matrix_eq_lem_46, matrix_linear_eq_of_matrix_lem_272]

theorem matrix_linear_prop_of_matrix_lem_126 (ι ι' : 𝓞 L →+* PrimeZmodPrimeStruct P) (hι : ∀ x, ι' x = ι x ^ (P : ℕ)) (t : Matrix κ' κ (𝓞 L))
    (S : h.W.M.Sub κ) :
    ConvexMeasureNs826.matrixLinearDef_900 (M := (h.A.res P).M) ((h.primeDef_242 ι' S).map (t.map ι')) =
      ConvexMeasureNs826.matrixLinearDef_900 (M := (h.A.res P).M) ((h.primeDef_242 ι S).map (t.map ι)) := by
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  have : ExpChar (PrimeZmodPrimeStruct P) (P : ℕ) := ExpChar.prime P.2
  have hfr : ∀ x : PrimeZmodPrimeStruct P, x ^ (P : ℕ) = frobenius (PrimeZmodPrimeStruct P) (P : ℕ) x := fun x => by rw [frobenius_def]
  have e1 : t.map ι' = (t.map ι).map (frobenius (PrimeZmodPrimeStruct P) (P : ℕ)) := by
    ext i j
    simp [hι, hfr]
  have e2 : matrixDef_320 h.ω ι' κ = (matrixDef_320 h.ω ι κ).map (frobenius (PrimeZmodPrimeStruct P) (P : ℕ)) := by
    ext k p
    simp only [matrixDef_320, Matrix.map_apply]
    split_ifs <;> simp [hι, hfr]
  have key : t.map ι' * matrixDef_320 h.ω ι' κ = (t.map ι * matrixDef_320 h.ω ι κ).map fun x => x ^ (P : ℕ) := by
    rw [e1, e2, ← Matrix.map_mul]
    congr 1
  unfold primeDef_242
  rw [CoreArithmeticNs170.Sub.matrix_eq_lem_46, CoreArithmeticNs170.Sub.matrix_eq_lem_46, key]
  exact h.frob P _ _

end Ext

end AnalyticZeroFree.Field
