import Proofs.CombinatoricsGraph.BCoreArithmeticNs104
import Proofs.MatrixLinear.ArtinGaloisNs1838Abs12
import Proofs.MatrixLinear.CMatrixLinear1480
import Proofs.WittSubspace.ArtinGaloisNs298ConvexMeasureSites

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
open Matrix Complex MatrixLinearNs2372 Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ}

namespace OptimalSubvarieties.B.CoreArithmeticNs104
theorem card_exists_lem_80 (X : CoreArithmeticNs104) (hM : 0 < M) (h2 : 2 ∣ M) : ∃ G : Finset (IsMultiplicativeSpectrumPoint (g + r)),
    G.card ≤ (Fintype.card (MatrixLinearNs1568 g M)).factorial * (4 * M) ^ Fintype.card (tensorLiouvilleDef_74 g r M) ∧
      ∀ γ, MatrixLinearNs1276 γ → ∃ γ' ∈ G, MatrixLinearNs1276 γ' ∧ γ'⁻¹ * γ ∈ artin_galois_eq_lem_4852 g r M := by
  classical
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  haveI : NeZero (4 * M) := ⟨by omega⟩
  haveI : Nonempty {γ : IsMultiplicativeSpectrumPoint (g + r) // MatrixLinearNs1276 γ} := ⟨⟨1, X.matrix_linear_eq_lem_12654⟩⟩
  choose π n H using fun γ : {γ : IsMultiplicativeSpectrumPoint (g + r) // MatrixLinearNs1276 γ} => X.combinatorics_graph_ne_zero_lem_286 (M := M) hM h2 γ.2
  let d : {γ : IsMultiplicativeSpectrumPoint (g + r) // MatrixLinearNs1276 γ} → (MatrixLinearNs1568 g M ≃ MatrixLinearNs1568 g M) × (tensorLiouvilleDef_74 g r M → ZMod (4 * M)) := fun γ => (π γ, fun k => n γ k)
  refine ⟨Finset.univ.image fun t => (Function.invFun d t).1, Finset.card_image_le.trans (by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_perm, Fintype.card_fun (α := tensorLiouvilleDef_74 g r M), ZMod.card]), fun γ h => ?_⟩
  have e : d (Function.invFun d (d ⟨γ, h⟩)) = d ⟨γ, h⟩ := Function.invFun_eq ⟨_, rfl⟩
  refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (d ⟨γ, h⟩)), ?_⟩
  generalize Function.invFun d (d ⟨γ, h⟩) = γ' at e
  have hi := X.matrix_linear_eq_lem_3084 γ'.2
  refine ⟨γ'.2, (X.combinatorics_graph_iff_lem_188 _).2 ⟨X.matrix_linear_eq_lem_10010 hi h, fun T hT => ?_⟩⟩
  obtain ⟨s, hs, sum_eq_lem_1098⟩ := H ⟨γ, h⟩ T hT
  obtain ⟨s', hs', es'⟩ := H γ' T hT
  have := X.combinatorics_graph_prop_lem_1018 hM h2 hi (X.polynomial_rings_mem_lem_578 γ'.2 hT) (X.polynomial_rings_mem_lem_578 h hT) ⟨s / s', div_ne_zero hs hs', funext fun ⟨o, k⟩ => by
    obtain ⟨k, rfl⟩ := (π γ').surjective k
    obtain ⟨q, hq⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun (congrArg Prod.snd e) (o, k))
    have e2 : ex (n ⟨γ, h⟩ (o, k) / (4 * M)) = ex (n γ' (o, k) / (4 * M)) := by
      rw [sub_eq_iff_eq_add.1 hq, ← one_mul (ex (n γ' (o, k) / _)), ← artin_galois_ne_zero_lem_124 q, ← artin_galois_eq_lem_10166]
      congr 1
      push_cast; field_simp
    rw [Pi.smul_apply, es' (o, k), show π γ' = π ⟨γ, h⟩ from congrArg Prod.fst e, sum_eq_lem_1098 (o, k), e2, smul_eq_mul]
    field_simp⟩
  rwa [← X.core_arithmetic_eq_lem_24950 hi γ'.2 hT, inv_mul_cancel, X.core_arithmetic_eq_lem_248, ← X.core_arithmetic_eq_lem_24950 hi h hT] at this

open MvPolynomial in
theorem mvpoly_poly_iff_lem_80 (X : CoreArithmeticNs104) (hM : 0 < M) (h2 : 2 ∣ M) {γ : IsMultiplicativeSpectrumPoint (g + r)} (h : MatrixLinearNs1276 γ) {n : ℕ} {P : MvPolynomial (tensorLiouvilleDef_74 g r M) ℂ}
    (hP : P.IsHomogeneous n) : ∃ P' : MvPolynomial (tensorLiouvilleDef_74 g r M) ℂ, P'.IsHomogeneous n ∧
      ∀ T ∈ absDef_574 g r, eval (co M T) P' = 0 ↔ eval (co M (arithmeticAction γ.1 T)) P = 0 := by
  obtain ⟨π, m, H⟩ := X.combinatorics_graph_ne_zero_lem_286 hM h2 h
  refine ⟨bind₁ (fun k => C (ex (m (k.1, π.symm k.2) / (4 * M))) * MvPolynomial.X (k.1, π.symm k.2)) P,
    by simpa using! hP.aeval _ fun k => isHomogeneous_C_mul_X (ex (m (k.1, π.symm k.2) / (4 * M))) (k.1, π.symm k.2),
    fun T hT => ?_⟩
  obtain ⟨s, s0, e⟩ := H T hT
  rw [matrix_linear_eq_lem_13820]
  refine (convex_measure_eq_zero_lem_1000 (θ := id) (K := Set.univ) ⟨n, P, hP, fun _ => trivial, rfl⟩ ⟨s, s0, funext fun k => ?_⟩).symm
  have := e (k.1, π.symm k.2)
  simp only [Equiv.apply_symm_apply] at this
  refine this.trans ?_
  simp only [id, Pi.smul_apply, smul_eq_mul, map_mul, eval_C, eval_X, mul_assoc]
end OptimalSubvarieties.B.CoreArithmeticNs104

namespace OptimalSubvarieties.ArtinGaloisNs1838
theorem abs_le_lem_1750 (sqrtNormIntegralDef : ArtinGaloisNs94) (m1 : IsMatrixLinearIffPred110) (log_sum_prod_exists_lem : IsMatrixLinearIffPred122) (abelian_heights_eq_lem_2914 : IsMatrixLinearIffPred138) (combinatoricsGraphDef_88 : N.IsAbelianHeightsExistsPred208) {T : ArtinGaloisNs1088 (g + r)} (hT : T ∈ absDef_574 g r) :
    ∃ δ : IsMultiplicativeSpectrumPoint (g + r), MatrixLinearNs1276 δ ∧ ArtinGaloisNs298.IsAbsLePred72 (arithmeticAction δ.1 T) := by
  obtain ⟨γ, hc⟩ := (combinatoricsGraphDef_88 g).1 (tau_2 T) hT.2
  obtain ⟨a1, a2, -, IsNormLePred22, cs, -⟩ := abelian_heights_eq_lem_2914 g r
  obtain ⟨b, hb⟩ : ∃ b : MatrixLinearNs2262 g r ℤ, ∀ i j, |(toR (combinatoricsGraphDef_32 γ.1) * polynomial_rings_eq_lem_2610 T + submoduleMatrixMatrixDef_2 (abs_mem_lem_412 ℚ b)) i j| ≤ 1 / 2 :=
    ⟨of fun i j => -_root_.round ((toR (combinatoricsGraphDef_32 γ.1) * polynomial_rings_eq_lem_2610 T) i j), fun i j => by
      simpa [submoduleMatrixMatrixDef_2, sub_eq_add_neg] using abs_sub_round ((toR (combinatoricsGraphDef_32 γ.1) * polynomial_rings_eq_lem_2610 T) i j)⟩
  obtain ⟨δ, hδ, s, e, hs⟩ := (log_sum_prod_exists_lem g r).2.2.2 γ b _ (((a1 T hT).2.1.map re).add
    ((matrix_card_abs_le_lem_8 (submoduleMatrixMatrixDef_2 (abs_mem_lem_412 ℚ b)) (toR (combinatoricsGraphDef_32 γ.1) * polynomial_rings_eq_lem_2610 T) m1).smul (2 : ℝ)⁻¹))
  have hγ := ((sqrtNormIntegralDef g).2.1 γ).1
  have IsMatrixSumEqPred2 : s.IsSymm := by
    obtain ⟨γ', -, b', s', h1, e'⟩ := (((log_sum_prod_exists_lem g r).1 ℚ).1 _).1 ((log_sum_prod_exists_lem g r).2.2.1 δ hδ).1
    rw [e] at e'
    obtain rfl : b.map Int.cast = b' := Matrix.ext fun i j => (diff_deriv_eq_lem_2 ..).symm.trans
      ((congrFun (congrFun (congrArg (coreArithmeticDef_2466 ℚ) e') i) j).trans (diff_deriv_eq_lem_2 ..))
    have h2 : s - _ = s' - _ := Matrix.ext fun i j => (diff_deriv_eq_lem_2 ..).symm.trans
      ((congrFun (congrFun (congrArg (artinGaloisDef_1286 ℚ) e') i) j).trans (diff_deriv_eq_lem_2 ..))
    exact sub_left_injective h2 ▸ h1
  refine ⟨δ, hδ, ?_⟩
  have h4 := (a2 (tau_2 T) hT.2 (polynomial_rings_eq_lem_2610 T) (matrixLinearDef_1370 T) (a1 T hT).2.1).2.2.2.2 _ hγ (abs_mem_lem_412 ℚ b) s IsMatrixSumEqPred2
  rw [show IsConvexMeasureExistsPred2 _ _ _ = T from (a1 T hT).1, ← e, ← (sqrtNormIntegralDef _).1, ← (sqrtNormIntegralDef _).1] at h4
  obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_844, -⟩ := a2 _ hc.1 (toR (combinatoricsGraphDef_32 γ.1) * polynomial_rings_eq_lem_2610 T + submoduleMatrixMatrixDef_2 (abs_mem_lem_412 ℚ b)) _ ((a1 T hT).2.1.add (((IsMatrixSumEqPred2.map Rat.cast).add
    ((matrix_card_abs_le_lem_8 (submoduleMatrixMatrixDef_2 (abs_mem_lem_412 ℚ b)) (toR (combinatoricsGraphDef_32 γ.1) * polynomial_rings_eq_lem_2610 T) m1).smul (2 : ℝ)⁻¹)).map ofReal))
  rw [h4]
  refine ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500.symm ▸ hc, linear_recurrence_eq_lem_320.symm ▸ fun i j => (hb i j).trans (by norm_num),
    fun i j => le_of_eq_of_le (congrArg abs ?_) ((hs i j).trans (by norm_num))⟩
  exact (congrArg re (congrFun (congrFun linear_recurrence_eq_lem_844 i) j)).trans
    ((add_assoc (matrixLinearDef_1370 T i j).re (submoduleMatrixMatrixDef_2 s i j) _).symm.trans (add_right_comm _ _ _))
end OptimalSubvarieties.ArtinGaloisNs1838

namespace OptimalSubvarieties.C
theorem deg_ne_zero_lem {𝔲 : Sub r} (IsMatrixSumEqPred2 : ∀ S ∈ 𝔲, S.IsSymm) (c : complexAnalyticDef_96 r → MatrixLinearNs1568 g M) : ∃ Z : CoreArithmeticStepNs2 g r M 𝔲, (∀ i, (Z.β' i).degree = 1) ∧
    ∀ T ∈ absDef_574 g r, (∀ o, co M T (o, c o) ≠ 0) → T ∈ Z.CoreArithmeticNs16 := by
  obtain ⟨κ, a, a1, a2, a3⟩ := exists_linearIndependent' ℚ
    fun o : complexAnalyticDef_96 r => (LinearMap.proj o ∘ₗ matrixLinearDef_1480 r ∘ₗ 𝔲.subtype : Module.Dual ℚ 𝔲)
  have := Fintype.ofInjective a a1
  obtain ⟨e⟩ : Nonempty (κ ↪ Fin (Module.finrank ℚ 𝔲)) := Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_fin, ← Subspace.dual_finrank_eq]; exact a3.fintype_card_le_finrank)
  obtain ⟨o, ho⟩ : ∃ o : Fin (Module.finrank ℚ 𝔲) → complexAnalyticDef_96 r, ∀ k, o (e k) = a k :=
    ⟨Function.extend e a fun _ => none, e.injective.extend_apply _ _⟩
  refine ⟨⟨fun i => Finsupp.single (o i, c (o i)) 1, fun _ => Finsupp.single (none, c none) 1,
    fun i => by simp only [Finsupp.degree_single], fun S m h => matrix_inj_eq_lem_8 (IsMatrixSumEqPred2 _ m) (funext fun k => ?_)⟩,
    fun i => Finsupp.degree_single _ _, fun T hT h => ⟨hT, fun i => ?_⟩⟩
  · refine (Submodule.span_le (p := LinearMap.ker (Module.Dual.eval ℚ 𝔲 ⟨S, m⟩))).2 ?_
      (a2.ge (Submodule.subset_span ⟨k, rfl⟩))
    rintro _ ⟨k, rfl⟩
    have := (finrank_deg_sum_iff_lem.1 (h (e k))).2 S (Submodule.mem_span_singleton_self S)
    rw [deg_iff_lem_10, deg_iff_lem_10, polynomial_rings_eq_zero_lem_274, polynomial_rings_eq_zero_lem_274, show matrix_linear_prop_of_prime_lem_26 S none = 0 by simp [matrix_linear_prop_of_prime_lem_26, suppCoeffDef, dotProduct], mul_zero, Nat.cast_one,
      one_mul, ho] at this
    exact this
  · constructor <;> exact (matrix_linear_eq_lem_1586 _ _ _).trans_ne (pow_ne_zero _ (h _))
end OptimalSubvarieties.C
