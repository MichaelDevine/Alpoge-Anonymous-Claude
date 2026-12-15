import Proofs.PolynomialRings.VArtinGaloisNs2734
import Proofs.ArtinGalois.WMono
import Proofs.MatrixLinear.CoreArithmeticNs3002Le70
set_option autoImplicit false

noncomputable section
namespace UniformPoints2.CoreArithmeticNs510.V
open IntermediateField Set Module MvPolynomial UniformBounds UniformPoints2.ArtinGaloisNs2980.W UniformPoints2.W
open Submodule (span)
open Fintype (card)
open scoped Pointwise
variable {k K σ : Type} [Field k] [CharZero k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ] {z : σ → K} {D : σ → Derivation k K K} (matrixLinearDef_1116 : UniformBounds.MvpolyPolyCoeffStruct60) (val_iff_lem_160 : UniformBounds.IsMatrixLinearExistsPred558) (f : ArtinGaloisNs1316 z D)
include matrixLinearDef_1116 val_iff_lem_160 f
theorem matrix_linear_eq_of_mvpoly_poly_lem_274 (e : adjoin k (range z)) {c : ℕ} (h : H k z c (algebraMap _ K e)) : ∃ Q : MvPolynomial σ k, Q.totalDegree ≤ card σ * c ∧ aeval z Q = algebraMap _ K e := by
  have := f.fin
  have t := CoreArithmeticNs3002.poly_exists_lem_24 matrixLinearDef_1116 val_iff_lem_160 f (h := algebraMap _ K e) (N := c) (fun π O _ q => h O fun a => (O.valuation_le_one_iff _).1 (by simpa using q.1 (C a))) fun O d _ => h O d.2
  have n0 : (finrank (adjoin k (range z)) K : k) ≠ 0 := Nat.cast_ne_zero.2 finrank_pos.ne'
  have u := Submodule.smul_mem _ (finrank (adjoin k (range z)) K : k)⁻¹ t
  rw [Algebra.trace_algebraMap, show ((finrank (adjoin k (range z)) K • e : adjoin k (range z)) : K) = (finrank (adjoin k (range z)) K : k) • algebraMap _ K e from
    (map_nsmul (algebraMap (adjoin k (range z)) K) _ e).trans (Nat.cast_smul_eq_nsmul k _ _).symm, inv_smul_smul₀ n0] at u
  obtain ⟨Q, a, b⟩ := MatrixLinearNs2160.MatrixLinearNs718.J.pp.1 u
  exact ⟨Q, a, by first | exact b | exact b.symm⟩
theorem rel {s c : ℕ} (hs : finrank (adjoin k (range z)) K ≤ s) {φ θ : K} (schemesCurvesDef_408 : φ ≠ 0) (h1 : H k z c φ) (h2 : H k z c (φ * θ)) : ∃ P ≠ (0 : MvPolynomial (Option σ) k),
    P.totalDegree ≤ card σ * ((c * s + c) * s) + s * (card σ * (c * s) + 1) ∧ aeval (Option.elim · θ z) P = 0 := by
  have := f.fin
  have := submoduleDef_248 k K
  obtain ⟨r, ψ, abelianHeightsDef_526, e, h3, h4⟩ := mvpoly_poly_exists_lem_2 h1 schemesCurvesDef_408
  have ha := (h3.mono (Nat.mul_le_mul_left c hs)).mul h2
  rw [← mul_assoc, ← e] at ha
  have i := IsIntegral.of_finite (adjoin k (range z)) (algebraMap _ K r * θ)
  have dl := (minpoly.natDegree_le (A := adjoin k (range z)) (algebraMap _ K r * θ)).trans hs
  obtain ⟨R, d1, e1⟩ := matrix_linear_eq_of_mvpoly_poly_lem_274 matrixLinearDef_1116 val_iff_lem_160 f r (h4.mono (Nat.mul_le_mul_left c hs))
  choose Q d2 e2 using fun n => matrix_linear_eq_of_mvpoly_poly_lem_274 matrixLinearDef_1116 val_iff_lem_160 f (c := (c * s + c) * s) _ fun O o => (mvpoly_poly_tot_deg_exists_lem ha O o n).trans ((pow_mul _ _ _).symm.trans_le
    (pow_le_pow_right₀ (artin_galois_le_lem_100 z O) (Nat.mul_le_mul_left _ ((Nat.sub_le _ _).trans dl))))
  have m := minpoly.ne_zero i
  have v := minpoly.aeval (adjoin k (range z)) (algebraMap _ K r * θ)
  generalize minpoly (adjoin k (range z)) (algebraMap _ K r * θ) = χ at dl e2 m v
  have ev : ∀ t : K, aeval (Option.elim · t z) (∑ n ∈ Finset.range (χ.natDegree + 1), rename some (Q n) * (rename some R * X none) ^ n) = Polynomial.aeval (algebraMap _ K r * t) χ := fun t => by
    rw [Polynomial.aeval_eq_sum_range, map_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [map_mul, map_pow, map_mul, aeval_rename, aeval_rename, aeval_X, Algebra.smul_def, ← e2, ← e1]
    rfl
  refine ⟨_, fun q => Polynomial.map_ne_zero (f := algebraMap _ K) m (Polynomial.funext fun t => ?_), totalDegree_finsetSum_le fun n l => ?_, (ev θ).trans v⟩
  · have := ev ((algebraMap _ K r)⁻¹ * t)
    rwa [q, map_zero, mul_inv_cancel_left₀ ((_root_.map_ne_zero _).2 abelianHeightsDef_526), eq_comm, ← Polynomial.eval_map_algebraMap, ← Polynomial.eval_zero (x := t)] at this
  · exact (totalDegree_mul _ _).trans (add_le_add ((totalDegree_rename_le _ _).trans (d2 n)) ((totalDegree_pow _ _).trans (Nat.mul_le_mul ((Nat.le_of_lt_succ (Finset.mem_range.1 l)).trans dl)
      ((totalDegree_mul _ _).trans (add_le_add ((totalDegree_rename_le _ _).trans d1) (totalDegree_X _).le)))))
omit matrixLinearDef_1116 val_iff_lem_160 f
def artinGaloisDef_92 (s : ℕ) : ℕ := s * (((s + 1) * s + (s + 1)) * s) + s * (s * ((s + 1) * s) + 1)
def mvpoly_poly_coeff_le_lem_92 (N B m a : ℕ) : ℕ := (N * (B * N * a + (N * (B * (B + B)) * B + 1) * m + B * B) + N * (B * (B + B))) * B + (B + 1) * B
theorem IsCoreArithmeticLtPred24 (s : ℕ) : (s + 2) ^ mvpoly_poly_coeff_le_lem_92 (s + 1) (artinGaloisDef_92 s) s s ≤ SchemesCurvesNs264 6 (100 ^ 1) s := by
  have a : AbelianHeightsNs314 6 10 s (s + 1) := .computable_eq_lem_30 .coreArithmeticDef_56
  have b : AbelianHeightsNs314 6 10 s (artinGaloisDef_92 s) := .add (.mul .coreArithmeticDef_56 (.mul (.add (.mul (.computable_eq_lem_30 .coreArithmeticDef_56) .coreArithmeticDef_56) (.computable_eq_lem_30 .coreArithmeticDef_56)) .coreArithmeticDef_56)) (.mul .coreArithmeticDef_56 (.computable_eq_lem_30 (.mul .coreArithmeticDef_56 (.mul (.computable_eq_lem_30 .coreArithmeticDef_56) .coreArithmeticDef_56))))
  generalize artinGaloisDef_92 s = B at b
  have t : AbelianHeightsNs314 6 20 s ((s + 1) * (B * (B + B))) := .mul a.mono (.mul b.mono (.add b.mono b.mono))
  exact AbelianHeightsNs314.mono (j := 40) (.pow (.computable_eq_lem_30 .coreArithmeticDef_56) (.add (.mul (.add (.mul a.mono (.add (.add (.mul (.mul b.mono a.mono) .coreArithmeticDef_56) (.mul (.computable_eq_lem_30 (.mul t.mono b.mono)) .coreArithmeticDef_56)) (.mul b.mono b.mono))) t.mono) b.mono)
    (.mul (.computable_eq_lem_30 b.mono) b.mono)))
theorem abelian_heights_lt_lem_46 (matrixLinearDef_1116 : UniformBounds.MvpolyPolyCoeffStruct60) (val_iff_lem_160 : UniformBounds.IsMatrixLinearExistsPred558) (eta : UniformBounds.IsPolyEqPred8) : UniformPoints2.V.IsFinrankLePred58 := by
  refine ⟨_, IsCoreArithmeticLtPred24, ?_⟩
  rintro s k K _ _ _ _ - σ _ _ z D f ⟨hn, -, hs, θ, top, φ, schemesCurvesDef_408, hφ⟩ m hm
  classical
  obtain ⟨ξ, h_step_hyp_26964⟩ : ∃ ξ : Fin (card (Option σ)) → K, range ξ = insert θ (range z) := ⟨UniformPoints2.V.polynomial_rings_eq_lem_74 (Option.elim · θ z), ((Fintype.equivFin _).symm.surjective.range_comp _).trans (Option.range_eq _)⟩
  have hN : card (Option σ) ≤ s + 1 := Fintype.card_option.trans_le (Nat.succ_le_succ hn)
  have p1 : ∀ n, ∀ a ∈ span k (insert 1 (range ξ)) ^ n, H k z ((s + 1) * n) (φ ^ n * a) := fun n a q O o => by
    rw [map_mul, map_pow, pow_mul]
    refine (mul_le_mul' le_rfl (CoreArithmeticNs3002.polynomial_rings_eq_of_mvpoly_poly_lem_408 o q)).trans ((mul_pow _ _ _).symm.trans_le (pow_le_pow_left' ?_ n))
    refine (mul_le_mul' le_rfl (val_iff_lem_104 (γ := ht ![θ] O * ht z O) (one_le_mul (artin_galois_le_lem_100 _ _) (artin_galois_le_lem_100 _ _)) fun i => ?_)).trans ((mul_assoc _ _ _).symm.trans_le ((mul_le_mul' (hφ O o) le_rfl).trans_eq (pow_succ _ _).symm))
    rcases h_step_hyp_26964.le ⟨i, rfl⟩ with e | ⟨j, e⟩
    exacts [e ▸ (val_le_lem_190 ![θ] O 0).trans (le_mul_of_one_le_right' (artin_galois_le_lem_100 _ _)), e ▸ (val_le_lem_190 z O j).trans (le_mul_of_one_le_left' (artin_galois_le_lem_100 _ _))]
  have p2 : ∀ a ∈ span k (insert 1 (range ξ)), H k z (s + 1) (φ * a) := fun a q => by simpa only [pow_one, mul_one] using p1 1 a ((pow_one (span k (insert 1 (range ξ)))).ge q)
  obtain ⟨d, d0, hd⟩ := CoreArithmeticNs3002.matrix_linear_exists_of_mvpoly_poly_lem_10 matrixLinearDef_1116 val_iff_lem_160 f eta (B := artinGaloisDef_92 s) (m := m) (a := s) rfl rfl ξ (h_step_hyp_26964 ▸ subset_insert _ _) (h_step_hyp_26964 ▸ top) fun a q =>
    (rel matrixLinearDef_1116 val_iff_lem_160 f hs schemesCurvesDef_408 (by simpa only [mul_one] using p2 1 (Submodule.subset_span (.inl rfl))) (p2 a (Submodule.span_mono (subset_insert _ _) q))).imp fun P h => ⟨h.1, h.2.1.trans (by unfold artinGaloisDef_92; gcongr), h.2.2⟩
  replace hd : ∀ g, ArtinGaloisNs636 D m (fun O => ht z O ^ s) g → d * g ∈ span k (insert 1 (range ξ)) ^ mvpoly_poly_coeff_le_lem_92 (card (Option σ)) (artinGaloisDef_92 s) m s := fun g q =>
    hd g fun O o => (q O o).mono (pow_le_pow_left' (artin_galois_le_lem_3564 (h_step_hyp_26964 ▸ subset_insert _ _)) s)
  have lc : mvpoly_poly_coeff_le_lem_92 (card (Option σ)) (artinGaloisDef_92 s) m s ≤ mvpoly_poly_coeff_le_lem_92 (s + 1) (artinGaloisDef_92 s) s s := by
    unfold mvpoly_poly_coeff_le_lem_92
    gcongr
  generalize mvpoly_poly_coeff_le_lem_92 (card (Option σ)) (artinGaloisDef_92 s) m s = c at hd lc
  generalize mvpoly_poly_coeff_le_lem_92 (s + 1) (artinGaloisDef_92 s) s s = c' at lc
  refine ⟨?_, fun g g' q q' => ?_⟩
  · have e : span k (insert 1 (range ξ)) ^ c = span k ((insert 1 (Finset.univ.image ξ) ^ c : Finset K) : Set K) := by simp [Submodule.span_pow]
    have : Module.Finite k (span k (insert 1 (range ξ)) ^ c :) := e ▸ inferInstance
    refine (LinearMap.finrank_le_finrank_of_injective (f := (LinearMap.mulLeft k d).restrict (p := CombinatoricsGraphNs470 D m) fun g q => hd g fun O o => (submodule_iff_lem_30.1 q O o).mono (one_le_pow₀ (artin_galois_le_lem_100 _ _)))
      fun a b h => Subtype.ext (mul_left_cancel₀ d0 (congrArg Subtype.val h))).trans (e ▸ (finrank_span_finset_le_card _).trans (Finset.card_pow_le.trans ?_))
    exact (Nat.pow_le_pow_left ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_image_le.trans ((Finset.card_fin _).trans_le hN)))) c).trans (Nat.pow_le_pow_right (by omega) lc)
  by_cases matrixLinearDef_936 : g' = 0
  · exact ⟨1, one_ne_zero, fun O _ => by
      rw [map_one, one_mul]
      exact val_iff_lem_104 (one_le_pow₀ (artin_galois_le_lem_100 _ _)) fun i => by simp [matrixLinearDef_936]⟩
  have l : (s + 1) * c ≤ (s + 2) ^ c' := (Nat.mul_le_mul (Nat.le_succ _) lc).trans (Nat.mul_le_pow (by omega) _)
  refine ⟨φ ^ c * (d * g'), mul_ne_zero (pow_ne_zero _ schemesCurvesDef_408) (mul_ne_zero d0 matrixLinearDef_936), fun O o => ?_⟩
  obtain ⟨β, rfl | ⟨i, rfl⟩, -, e⟩ := val_exists_lem_122 ![g / g'] O <;> rw [← e, ← map_mul]
  · exact (mul_one (φ ^ c * (d * g'))).symm ▸ (p1 c _ (hd g' q')).mono l O o
  · rw [Matrix.cons_val_fin_one, mul_assoc, mul_assoc, mul_div_cancel₀ _ matrixLinearDef_936]
    exact (p1 c _ (hd g q)).mono l O o
end UniformPoints2.CoreArithmeticNs510.V
