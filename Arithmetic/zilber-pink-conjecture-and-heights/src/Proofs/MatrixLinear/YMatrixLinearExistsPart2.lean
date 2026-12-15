import Proofs.LinearRecurrence.CoreArithmeticNs2332ArtinGaloisLe
import Proofs.CoreArithmetic.YCoreArithmeticEqPart6

set_option autoImplicit false
noncomputable section
namespace PureShimura.CombinatoricsGraphNs1064.Y
open Matrix
open PureShimura.L (artinGaloisDef_1108 matrix_linear_eq_lem_8980 matrix_eq_lem_940)
theorem matrix_linear_exists_lem_316 (red : IsArtinGaloisExistsPred504) (IsProdLePred14 : F.IsAbsLtPred10) (cn : IsDiffAbsExistsPred) (h_step_hyp_5834 : IsTensorLiouvilleIffPred8) (bp : IsTensorLiouvilleExistsPred30) (D : PolynomialRingsNs280) (M : ℕ) (U : MatrixLinearNs1520 D.n) (y : IsPolynomialRingsEqPred490 D.n ℝ) (M0 : 0 < M)
    (h : D.ArtinGaloisNs1668 U y) : ∃ 𝒞 : Set D.MatrixLinearNs1498, 𝒞.Finite ∧ (∀ x ∈ D.submoduleAbsDef U y, ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, arithmeticAction γ '' D.submoduleAbsDef U y = D.submoduleAbsDef U y ∧
      ∃ a ∈ 𝒞, arithmeticAction γ x ∈ a.set) ∧ ∀ a ∈ 𝒞, a.K ⊆ D.submoduleAbsDef U y ∧ (∀ j, submoduleDef_248 (a.N j) ∈ U) ∧ ∃ k f, 0 < k ∧ D.ArtinGaloisNs1316 M k f ∧ AbelianHeightsNs112 a k f := by
  have artinGaloisDef_260 := L.core_arithmetic_mem_lem_478
  have lv := L.card_abs_eq_lem_4
  have complex_analytic_eq_lem_634 := L.matrix_linear_eq_lem_10740
  obtain ⟨c, PP, c0, red⟩ := red D
  have ia := fun γ : D.core_arithmetic_eq_of_matrix_lem_476 3 => (((lv D 3).1 γ.1).1 γ.2).1
  have ib := fun γ (g : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) => (((lv D 3).1 γ⁻¹).1 (inv_mem g)).1
  have q : ∀ γ : matrixLinearDef_768 D.n, (submoduleMatrixMatrixDef_2 (submoduleDef_162 γ)).mulVec = arithmeticAction γ := fun γ => by
    rw [show submoduleMatrixMatrixDef_2 (submoduleDef_162 γ) = artinGaloisDef_1108 ℝ γ by ext; simp [submoduleMatrixMatrixDef_2, submoduleDef_162]]; rfl
  have absDef_436 := fun γ : D.core_arithmetic_eq_of_matrix_lem_476 3 => complex_analytic_eq_lem_634 D D _ U y ((lv D 3).2 _ (ia γ)) h
  choose 𝒞 f1 f2 linear_recurrence_eq_lem_228 using fun p : matrixLinearDef_768 D.n × D.core_arithmetic_eq_of_matrix_lem_476 3 => bp D M p.1 c _ _ M0 c0 (absDef_436 p.2).1
  have : NeZero M := ⟨M0.ne'⟩
  obtain ⟨T, T1, MatrixLinearNs352, PolynomialRingsNs1402⟩ := Set.Finite.exists_subset_finite_image_eq
    (s := {p : matrixLinearDef_768 D.n × D.core_arithmetic_eq_of_matrix_lem_476 3 | p.1 ∈ PP ∧ (arithmeticAction p.2.1 '' D.submoduleAbsDef U y ∩ {x | D.PolynomialRingsNs6 p.1 c x}).Nonempty})
    (f := fun p => (p.1, arithmeticAction p.2.1 '' D.submoduleAbsDef U y, artinGaloisDef_1108 (ZMod M) p.2.1)) ((PP.finite_toSet.prod ((PP.finite_toSet.biUnion
      fun P _ => IsProdLePred14 D P c U y c0 h).prod Set.finite_univ)).subset (Set.image_subset_iff.2 fun p m =>
        ⟨m.1, Set.mem_biUnion m.1 ⟨⟨_, ia p.2, rfl⟩, m.2⟩, trivial⟩)) subset_rfl
  refine ⟨⋃ p ∈ T, coreArithmeticDef_292 artinGaloisDef_260 (ib _ p.2.2) '' 𝒞 p, MatrixLinearNs352.biUnion fun p _ => (f1 p).image _, fun x hx => ?_, fun a m => ?_⟩
  · obtain ⟨γ, g, P, hP, r⟩ := red x hx.1
    obtain ⟨p, hp, e⟩ := PolynomialRingsNs1402.ge ⟨(P, ⟨γ, g⟩), ⟨hP, _, ⟨x, hx, rfl⟩, r⟩, rfl⟩
    obtain ⟨rfl, e1, e2⟩ : p.1 = P ∧ arithmeticAction p.2.1 '' D.submoduleAbsDef U y = arithmeticAction γ '' D.submoduleAbsDef U y ∧ artinGaloisDef_1108 (ZMod M) p.2.1 = artinGaloisDef_1108 (ZMod M) γ := by
      simpa only [Prod.mk.injEq] using e
    obtain ⟨a, ha, t, t0, x', m, tr⟩ := f2 p (arithmeticAction γ x) (by rw [← (absDef_436 p.2).2.1, q, e1]; exact ⟨x, hx, rfl⟩) r
    refine ⟨p.2.1⁻¹ * γ, ((lv D M).1 _).2 ⟨ia ⟨_, mul_mem (inv_mem p.2.2) g⟩, fun i j =>
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 ?_⟩, by rw [L.core_arithmetic_eq_lem_24950, ← e1, ← L.core_arithmetic_eq_lem_24950, inv_mul_cancel, L.core_arithmetic_eq_lem_248], _,
      Set.mem_biUnion hp ⟨a, ha, rfl⟩, t, t0, _, ⟨x', m, rfl⟩, ?_⟩
    · have := matrix_eq_lem_940 (R := ZMod M) p.2.1⁻¹ γ
      rw [← e2, (matrix_linear_eq_lem_8980 _).2, ← L.matrix_eq_lem_1670] at this
      rw [Matrix.sub_apply, Int.cast_sub]; exact sub_eq_zero.2 (congrFun (congrFun this i) j)
    · rw [← core_arithmetic_eq_lem_6568]
      exact (congrArg (D.SchemesCurvesNs116 · _ _) (core_arithmetic_eq_lem_2210 artinGaloisDef_260 (ib _ p.2.2) a _)).mpr (core_arithmetic_prop_lem_3974 artinGaloisDef_260 (ib _ p.2.2) a _ (a.matrix_linear_exists_lem_198.2 m) tr).2
  · obtain ⟨p, -, a, ha, rfl⟩ := Set.mem_iUnion₂.1 m
    obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, k, f, linear_recurrence_eq_lem_476, hf, l⟩ := linear_recurrence_eq_lem_228 p a ha
    refine ⟨?_, fun j => ?_, k, _, linear_recurrence_eq_lem_476, ((h_step_hyp_5834 D).2.2 _ k f (ib _ (inv_mem p.2.2))).2.1 M hf,
      core_arithmetic_prop_lem_2880 artinGaloisDef_260 cn h_step_hyp_5834 _ (ib _ (inv_mem p.2.2)) l⟩
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨x', hx', rfl⟩ := (absDef_436 p.2).2.1.ge (mvpoly_poly_eq_lem_1986 hx)
      rwa [q, core_arithmetic_eq_lem_6568, inv_mul_cancel, core_arithmetic_mem_lem_162]
    · obtain ⟨x, hx, e⟩ := polynomial_rings_eq_lem_4406 j
      have : submoduleDef_248 ((coreArithmeticDef_292 artinGaloisDef_260 (ib _ p.2.2) a).N j) = artinGaloisDef_1108 ℚ p.2.1⁻¹ *ᵥ submoduleDef_248 (a.N j) :=
        funext fun i => RingHom.map_mulVec (Int.castRingHom ℚ) _ (a.N j) i
      rwa [this, ← e, show (submoduleDef_162 p.2.1).mulVecLin x = artinGaloisDef_1108 ℚ p.2.1 *ᵥ x from rfl, mulVec_mulVec, (matrix_linear_eq_lem_8980 _).2, one_mulVec]
end PureShimura.CombinatoricsGraphNs1064.Y
namespace PureShimura.MatrixLinearNs1676.CoreArithmeticNs2332
open Matrix Complex PureShimura.L PureShimura.CoreArithmeticNs3740 PureShimura.CoreArithmeticNs3740.A
open W (CoreArithmeticNs4008 IsPolynomialRingsNeZeroPred IsMatrixPrimeNormExistsPred4)
open CombinatoricsGraphNs1064.P (mvpoly_poly_coeff_le_lem_62)
open MatrixLinearNs826.MatrixLinearNs1796 (LinearRecurrenceNs142)

variable {H D : PolynomialRingsNs280} {z : IsPolynomialRingsEqPred490 D.n ℝ} {q : ℝ} {x : IsPolynomialRingsEqPred490 H.n ℝ}
theorem MatrixLinearNs2500.matrixDef_210 {φ : Matrix (Fin D.n) (Fin H.n) ℝ} (h : MatrixLinearNs2500 H D φ z q) (y : IsPolynomialRingsEqPred490 H.n ℝ) : matrixDef_210 D.L (φ *ᵥ y + z) * φ = φ * matrixDef_210 H.L y :=
  matrix_eq_lem_650 matrix_linear_eq_lem_12524 (matrix_eq_lem_384 _ (matrix_linear_eq_lem_5712 (h.matrix_eq_zero_lem_70 y)))
theorem MatrixLinearNs2500.matrixMatrixDef_250 {φ : Matrix (Fin D.n) (Fin H.n) ℝ} (h : MatrixLinearNs2500 H D φ z q) (y : IsPolynomialRingsEqPred490 H.n ℝ) :
    φᵀ * matrixMatrixDef_250 D.L (φ *ᵥ y + z) * φ = q • matrixMatrixDef_250 H.L y := by
  rw [L.matrixMatrixDef_250, L.matrixMatrixDef_250, Matrix.mul_neg, Matrix.neg_mul, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ φ, h.matrixDef_210, ← Matrix.mul_assoc, h.matrix_linear_mem_lem_2370,
    smul_neg, smul_mul_assoc]
theorem MatrixLinearNs2500.abs_le_of_sum_lem {φ : Matrix (Fin D.n) (Fin H.n) ℝ} (h : MatrixLinearNs2500 H D φ z q) (q0 : 0 < q) (m : φ *ᵥ x + z ∈ D.X) : x ∈ H.X := by
  have sumDef_200 := matrix_linear_mem_lem_2604 (h.mem _ mvpoly_poly_coeff_le_lem_62)
  obtain ⟨b, k, e⟩ := (matrix_linear_eq_lem_10916 _ D.L _ sumDef_200).1.surjOn ((matrix_linear_iff_lem_1008 (h.mem _ mvpoly_poly_coeff_le_lem_62)).ge m)
  obtain ⟨b, rfl⟩ := (((matrix_linear_eq_lem_10916 _ D.L _ sumDef_200).2.2.2.2.2.2 b k).2.2 (LinearMap.range φ.mulVecLin)
    (by rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩; exact ⟨_, (matrix_linear_eq_zero_lem_964 (h.hom u) v).symm⟩) (by rintro _ ⟨v, rfl⟩; exact ⟨_, (matrix_linear_eq_zero_lem_964 (h.matrix_eq_zero_lem_70 _) v).symm⟩)).1
    ⟨x - H.y₀, by rw [e, map_sub, add_sub_add_right_eq_sub]; rfl⟩
  rw [matrix_linear_eq_lem_2424 sumDef_200, mulVecLin_apply] at k
  have k' : b ∈ matrixLinearDef_486 H.L H.y₀ := ⟨h.inj (by rw [← matrix_linear_eq_zero_lem_964 (h.matrixDef_210 _), mulVec_neg]; exact k.1), by
    have := (k.2.conjTranspose_mul_mul_same h.inj).smul (inv_pos.2 q0)
    rwa [conjTranspose_eq_transpose_of_trivial, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ φ, matrix_eq_lem_2072 matrix_linear_eq_lem_12524 (h.hom b), ← Matrix.mul_assoc,
      h.matrixMatrixDef_250, smul_mul_assoc, inv_smul_smul₀ q0.ne'] at this⟩
  refine (closed_eq_lem_2 H.mem).1.ge ⟨b, k', ((cont_iff_lem k').2 (h.inj ?_)).symm⟩
  have := (cont_iff_lem k).1 e.symm
  rwa [mulVec_add, mulVec_add, matrix_linear_eq_zero_lem_964 (matrix_eq_lem_2072 matrix_linear_eq_lem_12524 (h.hom b)), matrix_linear_eq_zero_lem_964 (matrix_eq_lem_650 matrix_linear_eq_lem_12524 (h.hom b)), sub_mulVec _ _ z, add_mulVec _ _ z, h.IsAbsPropPred2,
    sub_zero, add_zero, add_left_inj] at this
theorem top (s : IsPolynomialRingsNeZeroPred H) {U : MatrixLinearNs1520 H.n} (h : ∀ y ∈ H.X, y ∈ matrixLinearDef_666 U) : U = ⊤ := by
  have a : MatrixLinearNs826.MatrixLinearNs1796.mvpolyPolySumDef H ≤ matrixLinearDef_666 (sInf {U | ∀ y ∈ H.X, y ∈ matrixLinearDef_666 U}) := Submodule.span_le.2 fun y m => submodule_iff_lem_170.2 fun _ k => k y m
  have b : ∀ V, (∀ y ∈ H.X, y ∈ matrixLinearDef_666 V) → sInf {U | ∀ y ∈ H.X, y ∈ matrixLinearDef_666 U} ≤ V := fun _ k => sInf_le k
  refine top_unique ((((s.2 _ fun x => b (Submodule.comap (ad H.L ℚ x).mulVecLin _) fun y m => submodule_matrix_iff_lem_6.2
    (matrix_eq_lem_2154 (L := H.L) x ▸ a (MatrixLinearNs826.MatrixLinearNs1796.mvpolyPolyIdealDef_2 _ (Submodule.subset_span m)))).resolve_left fun e => s.1 ?_).ge).trans (b _ h))
  have := a (Submodule.subset_span mvpoly_poly_coeff_le_lem_62)
  rw [e] at this
  exact (submodule_iff_lem_198 (W := ⊥)).2 (by rintro _ rfl; exact funext fun _ => Rat.cast_zero) this
theorem matrix_linear_exists_lem_646 {A A' : CoreArithmeticNs1920 H.n ℚ} {M : ℕ} (e : A * A' = 1) (a : H.Hom H A) (a' : H.Hom H A') (c : ∀ i j, ∃ m : ℤ, (A - 1) i j = M * m)
    (c' : ∀ i j, ∃ m : ℤ, (A' - 1) i j = M * m) : ∃ γ ∈ H.core_arithmetic_eq_of_matrix_lem_476 M, matrixMatrixDef_106 γ = A := by
  choose B b using c
  choose B' b' using c'
  let f : CoreArithmeticNs1920 H.n ℤ →+* CoreArithmeticNs1920 H.n ℚ := (Int.castRingHom ℚ).mapMatrix
  have i : Function.Injective f := Matrix.map_injective Int.cast_injective
  have t : ∀ (A : CoreArithmeticNs1920 H.n ℚ) (B : CoreArithmeticNs1920 H.n ℤ), (∀ i j, (A - 1) i j = M * B i j) → f (1 + (M : ℤ) • B) = A := fun A B b => by
    rw [map_add, map_one]
    exact (eq_add_of_sub_eq' (Matrix.ext fun i j => (b i j).trans (Int.cast_mul (M : ℤ) _).symm)).symm
  have u := i (by rw [map_mul, t A (of B) b, t A' (of B') b', e, map_one] : f ((1 + (M : ℤ) • of B) * (1 + (M : ℤ) • of B')) = f 1)
  let γ : matrixLinearDef_768 H.n := ⟨_, _, u, mul_eq_one_comm.1 u⟩
  have g : matrixMatrixDef_106 γ = A := t A B b
  have g' : ∀ y, arithmeticAction γ y = submoduleMatrixMatrixDef_2 A *ᵥ y := fun y => by rw [← g, matrixLinearDef_906]; rfl
  refine ⟨γ, Subgroup.subset_closure ⟨⟨fun x => i ?_, Set.Subset.antisymm (Set.image_subset_iff.2 fun y m => Set.mem_preimage.2 (Set.mem_of_eq_of_mem (g' y) (a.2 y m)))
    fun y m => ⟨_, a'.2 y m, (g' _).trans (show submoduleMatrixMatrixDef_2 A *ᵥ submoduleMatrixMatrixDef_2 A' *ᵥ y = y by
      rw [mulVec_mulVec, ← matrix_eq_lem_2850, e, matrix_eq_lem_870, one_mulVec])⟩⟩, fun i j => ⟨B i j, by
        rw [show γ.1 = 1 + (M : ℤ) • of B from rfl, add_sub_cancel_left]; rfl⟩⟩, g⟩
  rw [map_mul, map_mul, ← CombinatoricsGraphNs1064.Y.matrix_eq_lem_2770, ← CombinatoricsGraphNs1064.Y.matrix_eq_lem_2770, show f γ.1 = A from g, a.1, ← g]
  exact congrArg (ad H.L ℚ · * _) (funext fun i => (RingHom.map_mulVec (Int.castRingHom ℚ) _ x i).symm)
theorem polynomial_rings_prop_of_submodule_sum_lem {a b : ℕ} (φ : Matrix (Fin a) (Fin b) ℚ) : ∃ d : ℕ, 0 < d ∧ ∀ i j, (d : ℚ) * φ i j ∈ (⊥ : Subring ℚ) :=
  (MatrixLinearNs2072.matrix_linear_iff_lem_1012.1 ⟨∏ p : Fin a × Fin b, (φ p.1 p.2).den, Finset.prod_pos fun _ _ => Rat.pos _, le_rfl, fun i j =>
    Finset.dvd_prod_of_mem (fun p : Fin a × Fin b => (φ p.1 p.2).den) (Finset.mem_univ (i, j))⟩).imp fun _ h => ⟨h.1, h.2.2⟩
variable {φ : Matrix (Fin D.n) (Fin H.n) ℚ}
theorem wittSubspaceDef_24 (s : IsPolynomialRingsNeZeroPred H) (r : φ.rank = H.n) (a : ∀ x, φ * ad H.L ℚ x = ad D.L ℚ (φ *ᵥ x) * φ) : ∃ K, 0 < K ∧ ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 K,
    arithmeticAction γ '' ((submoduleMatrixMatrixDef_2 φ).mulVec '' H.X) = (submoduleMatrixMatrixDef_2 φ).mulVec '' H.X → ∃ γ' ∈ H.core_arithmetic_eq_of_matrix_lem_476 3, matrixMatrixDef_106 γ * φ = φ * matrixMatrixDef_106 γ' := by
  obtain ⟨ψ, i⟩ := artin_galois_le_lem_3720 r
  obtain ⟨⟨d, d0, hd⟩, d', d1, hd'⟩ := polynomial_rings_prop_of_submodule_sum_lem ψ, polynomial_rings_prop_of_submodule_sum_lem φ
  have c : ∀ A B : CoreArithmeticNs1920 H.n ℚ, φ * A = φ * B → A = B := fun A B k => by
    rw [← one_mul A, ← i, Matrix.mul_assoc, k, ← Matrix.mul_assoc, i, one_mul]
  have k : ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 (3 * (d * d')), arithmeticAction γ '' ((submoduleMatrixMatrixDef_2 φ).mulVec '' H.X) = (submoduleMatrixMatrixDef_2 φ).mulVec '' H.X → matrixMatrixDef_106 γ * φ = φ * (ψ * (matrixMatrixDef_106 γ * φ)) ∧
      H.Hom H (ψ * (matrixMatrixDef_106 γ * φ)) ∧ ∀ i j, ∃ m : ℤ, (ψ * (matrixMatrixDef_106 γ * φ) - 1 : CoreArithmeticNs1920 H.n ℚ) i j = (3 : ℕ) * m := fun γ m e => by
    obtain ⟨m1, log_sum_prod_exists_lem⟩ := ((card_abs_eq_lem_4 D _).1 γ).1 m
    replace e : ∀ y ∈ H.X, ∃ x ∈ H.X, submoduleMatrixMatrixDef_2 φ *ᵥ x = submoduleMatrixMatrixDef_2 (matrixMatrixDef_106 γ * φ) *ᵥ y := fun y p => by
      rw [matrix_eq_lem_2850, matrixLinearDef_906, ← mulVec_mulVec]; exact e.le ⟨_, ⟨y, p, rfl⟩, rfl⟩
    have w : matrixMatrixDef_106 γ * φ = φ * (ψ * (matrixMatrixDef_106 γ * φ)) := mulVec_injective (funext fun v => by
      obtain ⟨u, -, p⟩ := (top s (U := ((⊤ : MatrixLinearNs1520 H.n).map φ.mulVecLin).comap (matrixMatrixDef_106 γ * φ).mulVecLin) fun y p => submodule_matrix_iff_lem_6.2
        (submodule_mem_lem_98 φ ▸ (e y p).imp fun _ t => ⟨matrix_linear_mem_lem_2534, t.2⟩)).ge (Submodule.mem_top (x := v))
      rw [← mulVec_mulVec _ φ, ← mulVec_mulVec _ ψ, ← show φ *ᵥ u = (matrixMatrixDef_106 γ * φ) *ᵥ v from p, mulVec_mulVec u ψ, i, one_mulVec])
    refine ⟨w, ⟨fun x => c _ _ ?_, fun y p => ?_⟩, fun i j => ?_⟩
    · rw [← linear_recurrence_eq_lem_226 w (a x).symm, ← linear_recurrence_eq_lem_226 (a _).symm w, ← matrix_linear_eq_zero_lem_964 w]
      exact congrArg (· * φ) (matrix_linear_eq_lem_11240 m1 _)
    · obtain ⟨x, hx, t⟩ := e y p
      change submoduleMatrixMatrixDef_2 _ *ᵥ y ∈ _
      rwa [matrix_eq_lem_2850, ← mulVec_mulVec, ← t, mulVec_mulVec, ← matrix_eq_lem_2850, ‹ψ * φ = 1›, matrix_eq_lem_870, one_mulVec]
    choose B b using log_sum_prod_exists_lem
    obtain ⟨m, t⟩ := Subring.mem_bot.1 (sum_mem (t := Finset.univ) fun u _ => mul_mem (hd i u) (sum_mem (t := Finset.univ) fun v _ =>
      mul_mem (intCast_mem _ (B u v)) (hd' v j)))
    refine ⟨m, ?_⟩
    rw [t, ← ‹ψ * φ = 1›, ← Matrix.mul_sub, ← Matrix.one_mul φ, ← Matrix.mul_assoc, mul_one, ← Matrix.sub_mul, Matrix.one_mul]
    simp only [mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    rw [show (matrixMatrixDef_106 γ - 1) u v = ((γ.1 - 1) u v : ℤ) by simp [matrixMatrixDef_106, one_apply], b]
    push_cast; ring
  refine ⟨3 * (d * d'), by positivity, fun γ m e => ?_⟩
  obtain ⟨⟨p1, p2, core_arithmetic_ne_zero_lem_70⟩, r1, r2, matrix_linear_le_lem_238⟩ := k γ m e, k γ⁻¹ (inv_mem m) (by rw [← congrArg (arithmeticAction γ⁻¹ '' ·) e, ← core_arithmetic_eq_lem_24950, inv_mul_cancel, core_arithmetic_eq_lem_248])
  obtain ⟨γ', g, t⟩ := matrix_linear_exists_lem_646 (c _ _ (by rw [← linear_recurrence_eq_lem_226 p1 r1, show matrixMatrixDef_106 γ * matrixMatrixDef_106 γ⁻¹ = 1 from (matrix_linear_eq_lem_8980 γ).1, matrix_linear_eq_lem_12524])) p2 r2 core_arithmetic_ne_zero_lem_70 matrix_linear_le_lem_238
  exact ⟨γ', g, t ▸ p1⟩
variable {N X : ℕ} (s' : IsPolynomialRingsNeZeroPred H) (s : IsPolynomialRingsNeZeroPred D) (b : IsMatrixPrimeNormExistsPred4 H D φ N X)
include s' s b
theorem matrix_linear_eq_zero_lem_1542 : MatrixLinearNs2500 H D (submoduleMatrixMatrixDef_2 φ) 0 (D.n / H.n : ℕ) ∧ 0 < D.n / H.n ∧ ∀ A : CoreArithmeticNs1920 D.n ℝ, (∀ T, LinearRecurrenceNs142 D T → A * T = T * A) → A * submoduleMatrixMatrixDef_2 φ = 0 → A = 0 := by
  obtain ⟨r, e, t, p, e1, -, S, k⟩ := convexMeasureDef_26 s' s b
  have n0 := MatrixLinearNs2072.polynomial_rings_exists_of_coeff_lem_6 s
  have : NeZero D.n := ⟨n0.ne'⟩
  obtain ⟨i, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (e1.trans_ne one_ne_zero)
  have d : H.n ∣ D.n := ⟨_, (k _ (S i).pm).symm.trans (mul_comm _ _)⟩
  have h := fun x => (submodule_abs_mem_lem_16 (α := φ) ⟨b.2.2.1, b.2.2.2.1⟩ x).symm
  obtain ⟨ψ, l⟩ := artin_galois_le_lem_3720 b.2.1
  refine ⟨⟨h, by rw [sum_eq_zero_lem_176, Matrix.zero_mul], fun y m => (add_zero (submoduleMatrixMatrixDef_2 φ *ᵥ y)).symm ▸ b.2.2.2.1 y m, Function.LeftInverse.injective
    (g := (submoduleMatrixMatrixDef_2 ψ).mulVec) fun v => by rw [mulVec_mulVec, ← matrix_eq_lem_2850, l, matrix_eq_lem_870, one_mulVec], mvpoly_poly_coeff_eq_lem_76 fun u v => ?_⟩,
    Nat.div_pos (Nat.le_of_dvd n0 d) (MatrixLinearNs2072.polynomial_rings_exists_of_coeff_lem_6 s'), fun A c z => ?_⟩
  · have n1 : (H.n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (MatrixLinearNs2072.polynomial_rings_exists_of_coeff_lem_6 s').ne'
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose, smul_mulVec, dotProduct_smul, matrix_linear_eq_lem_12614, matrix_linear_eq_lem_12614,
      Nat.cast_div d n1, smul_eq_mul, div_mul_eq_mul_div, ← MatrixLinearNs2072.matrix_sum_eq_zero_lem s' s b (linear_recurrence_eq_lem_226 (h u) (h v)) fun P c => by
        rw [← mul_assoc, ← c, mul_assoc, ← c, mul_assoc], mul_div_cancel_left₀ _ n1]
  · rw [← mul_one A, ← e1, Finset.mul_sum]
    exact Finset.sum_eq_zero fun j _ => by
      rw [← (S j).mvpolyPolyIdealDef_138, ← Matrix.mul_assoc, ← Matrix.mul_assoc, c _ (p j).1, Matrix.mul_assoc _ A, z]; simp
end PureShimura.MatrixLinearNs1676.CoreArithmeticNs2332
