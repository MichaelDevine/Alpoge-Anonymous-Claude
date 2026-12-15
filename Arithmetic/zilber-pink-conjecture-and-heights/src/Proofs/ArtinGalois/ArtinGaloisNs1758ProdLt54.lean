import Proofs.ArtinGalois.ArtinGaloisNs1758CardAbsLe
import Proofs.MatrixLinear.ArtinGaloisNs2456AbsSumMem
import Proofs.WittSubspace.PolynomialRingsNs606Prime44

set_option autoImplicit false
noncomputable section
namespace PureShimura.ArtinGaloisNs896.ArtinGaloisNs1758
open Matrix NumberField Module L CoreArithmeticNs2568.CombinatoricsGraphNs184 B Filter Topology
open PolynomialRingsNs1684 (ArtinGaloisNs2550 matrixMatrixDef_106 CoreArithmeticNs3878 ConvexMeasureSitesNs CoreArithmeticNs24)
open E (AlgClosureLoc10 MatrixLinearNs2246 core_arithmetic_eq_lem_218 IsMatrixLinearExistsPred124 IsDiscrFinrankLogExistsPred14 IsMatrixLinearEqPred740)
open PolynomialRingsNs606 hiding CoreArithmeticNs226 GeneralPosition ConvexMeasureNs1308
open PolynomialRingsNs606.R (val_le_lem_136 inf_place_exp_le_lem_6 submodule_le_of_witt_mvpoly_lem submodule_le_lem_38 artin_galois_iff_lem_156 matrix_linear_mem_lem_540 submodule_le_lem_132 submodule_matrix_mem_lem_24 matrix_linear_eq_lem_10968 matrix_eq_lem_1334)
open CoreArithmeticNs2568 (Val MatrixLinearNs2280 CoreArithmeticNs226 polynomialRingsDef_1212)
open PureShimura.LT (matrixLinearDef_828 matrix_linear_eq_lem_13454 matrix_linear_eq_lem_12662)
open CoreArithmeticNs3740 (polynomial_rings_eq_of_matrix_lem_166)
open scoped IntermediateField
open CoreArithmeticNs2568 (PolynomialRingsNs1866 PolynomialRingsNs8 CoreArithmeticNs3798)
section
variable {n n' : ℕ} {a b : Type}
theorem prod_lt_lem_54 {ι : Type} [Fintype ι] {z : ι → ℂ} (h : ∀ i, IsAlgebraic ℚ (z i)) : ∃ N : ℕ, 0 < N ∧ MatrixLinearNs2716 ((N : ℂ) • z) := by
  choose d d0 d1 using fun i => ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 (h i)).exists_integral_multiple
  refine ⟨(∏ i, d i).natAbs, Int.natAbs_pos.2 (Finset.prod_ne_zero_iff.2 fun p _ => d0 p), fun i => ?_⟩
  obtain ⟨c, hc⟩ := Int.dvd_natAbs.2 (Finset.dvd_prod_of_mem d (Finset.mem_univ i))
  have := (d1 i).smul c
  rw [smul_smul, mul_comm, ← hc] at this
  simpa using this
theorem polynomial_rings_dvd_lem_62 {N : ℕ} {z : ℂ} (o : 0 < N) (h : IsIntegral ℤ (N * z)) : IsAlgebraic ℚ z :=
  (IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).1 (.of_mul (mem_nonZeroDivisors_of_ne_zero (Nat.cast_ne_zero.2 o.ne')) (isAlgebraic_natCast N) h.isAlgebraic)
theorem artin_galois_eq_of_coprime_lem_6 {M N : ℕ} {z : ℂ} (c : M.Coprime N) (p : IsIntegral ℤ (M * z)) (q : IsIntegral ℤ (N * z)) : IsIntegral ℤ z := by
  obtain ⟨u, w, e⟩ := Nat.isCoprime_iff_coprime.2 c
  convert (p.smul u).add (q.smul w) using 1
  have := congrArg (Int.cast : ℤ → ℂ) e
  push_cast at this
  rw [zsmul_eq_mul, zsmul_eq_mul, ← mul_assoc, ← mul_assoc, ← add_mul, this, one_mul]
theorem artin_galois_prop_of_matrix_lem_36 [Fintype b] {M N : ℕ} {A : Matrix a b ℂ} {x : b → ℂ} (p : PolynomialRingsNs1866 M A) (q : MatrixLinearNs2716 ((N : ℂ) • x)) :
    MatrixLinearNs2716 (((M * N : ℕ) : ℂ) • A *ᵥ x) := fun i => by
  rw [Nat.cast_mul, mul_smul, ← mulVec_smul, ← smul_mulVec]
  exact IsIntegral.sum _ fun j _ => (p i j).mul (q j)
theorem artin_galois_mem_lem_908 (A : CoreArithmeticNs1920 n ℤ) : PolynomialRingsNs1866 1 (polynomial_rings_eq_of_matrix_lem_166 (matrixMatrixDef_106 A)) := fun i j => by simpa [polynomial_rings_eq_of_matrix_lem_166, matrixMatrixDef_106] using isIntegral_intCast (R := ℤ) (B := ℂ) (A i j)
theorem artin_galois_eq_lem_1892 (polynomialRingsDef_452 : CoreArithmeticNs2568.IsFinrankLogPrimeExistsPred) (v : Val ℂ) {M N : ℕ} {x : a → ℂ} (p : MatrixLinearNs2716 ((M : ℂ) • x)) (d : M ∣ N) (o : 0 < N) : CoreArithmeticNs2568.ConvexMeasureSitesNs v (v.ν N)⁻¹ x := fun i => by
  obtain ⟨c, rfl⟩ := d
  rw [← mul_one (_)⁻¹, le_inv_mul_iff₀ (v.ν.pos (Nat.cast_ne_zero.2 o.ne')), ← map_mul, Nat.cast_mul, mul_right_comm]
  exact (polynomialRingsDef_452 3).2.1 v _ ((p i).mul (isIntegral_natCast c))
open Polynomial in
theorem finrank_submodule_matrix_exists_lem {δ : CoreArithmeticNs1920 n ℚ} (s : (minpoly ℚ δ).Separable) : ∃ N : ℕ, 0 < N ∧ ∀ π ∈ Algebra.adjoin ℂ {polynomial_rings_eq_of_matrix_lem_166 δ}, π * π = π → PolynomialRingsNs1866 N π := by
  classical
  have mvpolyPolyDef_182 := minpoly.monic (Matrix.isIntegral (polynomial_rings_eq_of_matrix_lem_166 δ))
  have val_iff_lem_160 : minpoly ℂ (polynomial_rings_eq_of_matrix_lem_166 δ) ∣ (minpoly ℚ δ).map (algebraMap ℚ ℂ) := minpoly.dvd _ _ (by
    rw [aeval_map_algebraMap]
    exact (aeval_algHom_apply (Algebra.ofId ℚ ℂ).mapMatrix δ _).trans (by rw [minpoly.aeval, map_zero]))
  generalize hT : (minpoly ℂ (polynomial_rings_eq_of_matrix_lem_166 δ)).roots.toFinset = T
  have IsMvpolyPolyCoeffNeZeroPred : ∀ z ∈ T, ∀ {P}, minpoly ℂ (polynomial_rings_eq_of_matrix_lem_166 δ) ∣ P → P.eval z = 0 := fun z m P d =>
    (isRoot_of_mem_roots (Multiset.mem_toFinset.1 (hT ▸ m))).dvd d
  let 𝔸 := algebraicClosure ℚ ℂ
  have al : ∀ z ∈ T, z ∈ 𝔸 := fun z m => mem_algebraicClosure_iff.2 ⟨_, s.ne_zero, (eval_map_algebraMap _ z).symm.trans (IsMvpolyPolyCoeffNeZeroPred z m val_iff_lem_160)⟩
  let 𝓜 := 𝔸.toSubfield.toSubring.matrix.comap (aeval (polynomial_rings_eq_of_matrix_lem_166 δ) : ℂ[X] →ₐ[ℂ] _).toRingHom
  have c : ∀ z ∈ 𝔸, C z ∈ 𝓜 := fun z m i j => by
    show aeval (polynomial_rings_eq_of_matrix_lem_166 δ) (C z) i j ∈ 𝔸
    rw [aeval_C, algebraMap_matrix_apply]
    split_ifs
    exacts [m, zero_mem _]
  obtain ⟨N, o, h⟩ := prod_lt_lem_54 (z := fun i : T × _ × _ => aeval (polynomial_rings_eq_of_matrix_lem_166 δ) (Lagrange.basis T id i.1) i.2.1 i.2.2) fun i =>
    mem_algebraicClosure_iff.1 (𝓜.prod_mem (fun z m => have := al z (Finset.mem_of_mem_erase m)
      mul_mem (c _ (inv_mem (sub_mem (al _ i.1.2) this))) (sub_mem (fun a b => Set.mem_of_eq_of_mem (congrFun₂ (aeval_X (R := ℂ) (polynomial_rings_eq_of_matrix_lem_166 δ)) a b)
        (SubfieldClass.ratCast_mem 𝔸 _)) (c _ this))) _ _)
  refine ⟨N, o, fun π m e i j => ?_⟩
  rw [Algebra.adjoin_singleton_eq_range_aeval] at m
  obtain ⟨P, rfl⟩ := m
  change aeval _ P * aeval _ P = aeval _ P at e
  change IsIntegral ℤ (N * aeval (polynomial_rings_eq_of_matrix_lem_166 δ) P i j)
  rw [← aeval_modByMonic_eq_self_of_root (p := P) (minpoly.aeval ℂ (polynomial_rings_eq_of_matrix_lem_166 δ))] at e ⊢
  rw [Lagrange.eq_interpolate (s := T) (v := id) (f := P %ₘ _) (Set.injOn_id _) ((degree_modByMonic_lt _ mvpolyPolyDef_182).trans_eq (by
    rw [← hT, Multiset.toFinset_card_of_nodup (nodup_roots (s.map.of_dvd val_iff_lem_160)), IsAlgClosed.card_roots_eq_natDegree, degree_eq_natDegree mvpolyPolyDef_182.ne_zero])),
    Lagrange.interpolate_apply, map_sum, Matrix.sum_apply, Finset.mul_sum]
  refine IsIntegral.sum _ fun z m => ?_
  have := IsMvpolyPolyCoeffNeZeroPred z m (minpoly.dvd _ _ ((map_sub _ _ _).trans (sub_eq_zero.2 ((map_mul _ _ _).trans e))))
  rw [eval_sub, eval_mul, sub_eq_zero] at this
  rw [map_mul, aeval_C, ← Algebra.smul_def, Matrix.smul_apply, smul_eq_mul, mul_left_comm]
  exact IsIntegral.mul ((IsIdempotentElem.iff_eq_zero_or_one.1 this).elim (· ▸ isIntegral_zero) (· ▸ isIntegral_one)) (h (⟨z, m⟩, i, j))
variable {ψ : Matrix (Fin n') (Fin n) ℂ} {e : CoreArithmeticNs1920 n ℂ}
theorem matrix_eq_lem_292 (h : ∀ a, ψ *ᵥ a = 0 → e *ᵥ a = 0) (p : ∀ i j, IsAlgebraic ℚ (ψ i j)) (q : ∀ i j, IsAlgebraic ℚ (e i j)) :
    ∃ (X : Matrix (Fin n) (Fin n') ℂ) (N : ℕ), X * ψ = e ∧ 0 < N ∧ PolynomialRingsNs1866 N X := by
  obtain ⟨f, hf⟩ := ψ.mulVecLin.rangeRestrict.exists_rightInverse_of_surjective (LinearMap.range_rangeRestrict _)
  obtain ⟨g, rfl⟩ := f.exists_extend
  have k : e * LinearMap.toMatrix' g * ψ = e := ext_iff_mulVec.2 fun a => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← sub_eq_zero, ← mulVec_sub, LinearMap.toMatrix'_mulVec]
    exact h _ ((mulVec_sub _ _ _).trans (sub_eq_zero.2 (congrArg Subtype.val (LinearMap.congr_fun hf ⟨_, a, rfl⟩))))
  generalize e * LinearMap.toMatrix' g = X at k
  let 𝔸 := algebraicClosure ℚ ℂ
  obtain ⟨φ, u⟩ := (Algebra.linearMap 𝔸 ℂ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 Subtype.val_injective)
  obtain ⟨N, o, z⟩ := prod_lt_lem_54 (z := fun i : _ × _ => φ (X i.1 i.2)) fun i => mem_algebraicClosure_iff.1 (φ _).2
  refine ⟨X.map fun x => φ x, N, Matrix.ext fun i j => ?_, o, fun i j => z (i, j)⟩
  refine Eq.trans ?_ (congrArg Subtype.val (LinearMap.congr_fun u ⟨_, mem_algebraicClosure_iff.2 (q i j)⟩))
  show _ = (φ (e i j) : ℂ)
  rw [← k, mul_apply, mul_apply, map_sum, IntermediateField.coe_sum]
  exact Finset.sum_congr rfl fun x _ => by
    rw [mul_comm, mul_comm (X i x)]
    exact (congrArg Subtype.val (φ.map_smul ⟨_, mem_algebraicClosure_iff.2 (p x j)⟩ (X i x))).symm
theorem fin_place_ideal_val_le_lem_4 (v : Val ℂ) (N : ℕ) : v.ν N ≤ 1 := v.sum_le_lem_288.apply_natCast_le_one (by simp) (by simp)
theorem norm_le_lem_740 {v : Val ℂ} {W G π : CoreArithmeticNs1920 n ℂ} {π' : CoreArithmeticNs1920 n' ℂ} {u} {d : ℕ} {r s : ℝ} (h : ψ * W * π = π' * (ψ * W)) (s1 : 1 ≤ s) (abelianHeightsDef_526 : 0 ≤ r)
    (o : s * (r * (s * s)) ≤ 1) (a : MatrixLinearNs2280 v s ψ) (b : MatrixLinearNs2280 v s π) (c : MatrixLinearNs2280 v r (W - G)) (f : MatrixLinearNs2280 v 1 ((d : ℂ) • π')) (p : CoreArithmeticNs2568.ConvexMeasureSitesNs v s u)
    (q : CoreArithmeticNs2568.ConvexMeasureSitesNs v 1 (ψ *ᵥ G *ᵥ u)) : CoreArithmeticNs2568.ConvexMeasureSitesNs v 1 ((d : ℂ) • ψ *ᵥ G *ᵥ π *ᵥ u) := by
  have s0 := one_pos.le.trans s1
  have t : ∀ {u}, CoreArithmeticNs2568.ConvexMeasureSitesNs v (s * s) u → CoreArithmeticNs2568.ConvexMeasureSitesNs v 1 (ψ *ᵥ (W - G) *ᵥ u) := fun p i =>
    (a.suppCoeffDef (c.suppCoeffDef p abelianHeightsDef_526 (by positivity)) s0 (by positivity) i).trans o
  have k : ψ *ᵥ W *ᵥ π *ᵥ u = π' *ᵥ ψ *ᵥ W *ᵥ u := by simp only [mulVec_mulVec, ← Matrix.mul_assoc, h]
  rw [show (d : ℂ) • ψ *ᵥ G *ᵥ π *ᵥ u = ((d : ℂ) • π') *ᵥ (ψ *ᵥ G *ᵥ u + ψ *ᵥ (W - G) *ᵥ u) + -(d : ℂ) • ψ *ᵥ (W - G) *ᵥ π *ᵥ u by
    rw [sub_mulVec, sub_mulVec, mulVec_sub, mulVec_sub, add_sub_cancel, smul_mulVec, k]; module]
  refine CoreArithmeticNs2568.ConvexMeasureSitesNs.add (one_mul (1 : ℝ) ▸ f.suppCoeffDef (q.add (t fun i => (p i).trans (le_mul_of_one_le_left s0 s1))) one_pos.le one_pos.le) fun i => ?_
  rw [Pi.smul_apply, smul_eq_mul, map_mul, v.ν.map_neg]
  exact (mul_le_of_le_one_left (v.ν.nonneg _) (fin_place_ideal_val_le_lem_4 v d)).trans (t (b.suppCoeffDef p s0 s0) i)
variable {l : ℕ} [Fact l.Prime] {L : MatrixMatrixSumStruct n} {L' : MatrixMatrixSumStruct n'}
theorem artin_galois_prop_lem_906 (κ : ℚ_[l] →+* ℂ) {p : ℕ} {w W} (h : PolynomialRingsNs402 p w W) (o : ∀ j, ConvexMeasureSitesNs p (3 * l ^ j))
    (c : ∀ M, ConvexMeasureSitesNs p M → Commute (polynomial_rings_eq_of_matrix_lem_166 (matrixMatrixDef_106 (w M).1)) e) : Commute (W.map κ) e := by
  have t : ∀ {A B : CoreArithmeticNs1920 n ℂ}, Commute A e → (∀ i j, B i j = A i j) → Commute B e := fun a b => Matrix.ext b ▸ a
  let V : Submodule ℚ_[l] (CoreArithmeticNs1920 n ℚ_[l]) := ⟨⟨⟨{A | Commute (A.map κ) e}, fun a b => t (a.add_left b) fun _ _ => map_add κ _ _⟩,
    t (.zero_left e) fun _ _ => map_zero κ⟩, fun c A a => t (a.smul_left (κ c)) fun _ _ => map_mul κ _ _⟩
  refine V.closed_of_finiteDimensional.mem_of_tendsto (x := W) (b := atTop) (f := fun j => core_arithmetic_eq_lem_218 (matrixMatrixDef_106 (w (3 * l ^ j)).1)) (tendsto_pi_nhds.2 fun a =>
    tendsto_pi_nhds.2 fun b => tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (Padic.norm_p_lt_one (p := l))))) (.of_forall fun j => t (c _ (o j)) fun _ _ => map_ratCast κ _)
  simpa [norm_sub_rev] using (h _ (o j) a b).trans (norm_le_lem_882 (dvd_mul_left _ _))
theorem matrix_exists_lem_152 {g : CoreArithmeticNs1920 n ℚ_[l]} {g' : CoreArithmeticNs1920 n' ℚ_[l]} (p : ∃ A, MatrixLinearNs1324 L g A) (q : ∃ A, MatrixLinearNs1324 L' g' A) {m : ℕ} (o : 0 < m) :
    ∃ A A', MatrixLinearNs1324 L g A ∧ MatrixLinearNs1324 L' g' A' ∧ ∀ (β : Matrix _ _ ℚ_[l]) a, (∀ j, g' ^ (m * j) *ᵥ β *ᵥ a = β *ᵥ g ^ (m * j) *ᵥ a) →
      ad L' ℚ_[l] A' *ᵥ β *ᵥ a = β *ᵥ ad L ℚ_[l] A *ᵥ a := by
  obtain ⟨⟨A, i, i0, p⟩, A', j, ideal_zmod_eventually_lem, q⟩ := And.intro p q
  have p := tendsto_eq_lem_328 (h := g ^ i) (by simpa only [← pow_mul] using p) (m * j)
  have q := tendsto_eq_lem_328 (h := g' ^ j) (by simpa only [← pow_mul] using q) (m * i)
  simp only [← pow_mul, ← mul_assoc, ← matrix_linear_eq_zero_lem_1314] at p q
  refine ⟨_, _, ⟨_, by positivity, p⟩, ⟨_, by positivity, q⟩, fun β a h => tendsto_nhds_unique
    (((continuous_id.matrix_mulVec continuous_const).tendsto _).comp q) (Tendsto.congr (fun k => ?_)
      (((continuous_const.matrix_mulVec (continuous_id.matrix_mulVec continuous_const)).tendsto _).comp p))⟩
  simp only [Function.comp, id, smul_mulVec, mulVec_smul, sub_mulVec, mulVec_sub, one_mulVec]
  rw [show j * m * i * l ^ k = m * (i * j * l ^ k) by ring, h, show i * m * j * l ^ k = m * (i * j * l ^ k) by ring]
end
open CoreArithmeticNs2568.ArtinGaloisNs2456 (inj combinatorics_graph_eq_lem_5482 mvpoly_poly_card_ne_zero_lem_12)
open PolynomialRingsNs606.R (matrix_linear_mem_lem_1614 matrix_linear_exists_of_matrix_lem_32)
section
variable {D : PolynomialRingsNs280} {U 𝔱 : MatrixLinearNs1520 D.n} {y x : IsPolynomialRingsEqPred490 D.n ℝ}
theorem artin_galois_le_lem_2714 (val_fld_3346 : F.PolynomialRingsNs1912) (t : D.CoreArithmeticNs236 U y) (u : U ≤ D.submoduleDef_14 y) : matrix_linear_prop_lem_2132 D.L (D.submoduleDef_14 y) ≤ matrix_linear_prop_lem_2132 D.L U := fun a p => by
  have b : D.submoduleDef_14 y ≤ matrix_linear_prop_lem_2132 D.L U := sInf_le ⟨fun x p x' q => submodule_iff_lem_76.2 fun b r => by
    rw [matrix_linear_eq_lem_4996, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
    exact sub_mem (submodule_iff_lem_76.1 p _ (submodule_iff_lem_76.1 q b r)) (submodule_iff_lem_76.1 q _ (submodule_iff_lem_76.1 p b r)), matrix_linear_iff_lem_1258.2 fun φ => submodule_iff_lem_76.2
      ((PolynomialRingsNs606.R.matrix_linear_iff_lem_1104.1 t.1).2.2 φ)⟩
  refine submodule_iff_lem_76.2 (((val_fld_3346 D U y).2 t).2.1.ge.trans (Submodule.span_le (p := U.comap (mulVecLin _)).2 ?_))
  rintro _ ⟨x, q, x', r, rfl⟩
  have := add_mem (submodule_iff_lem_76.1 (b (submodule_iff_lem_76.1 p x (u q))) x' r) (neg_mem (submodule_iff_lem_76.1 (b (submodule_iff_lem_76.1 p x' (u r))) x q))
  rwa [← matrix_eq_lem_1910, ← matrix_linear_eq_lem_128] at this
theorem sum_mem_lem_286 {α β : CoreArithmeticNs1920 D.n ℚ} (p : D.Hom D α) (q : D.Hom D β) : D.Hom D (α * β) := ⟨MatrixLinearNs2814.mul p.1 q.1, fun y h =>
  Set.mem_of_eq_of_mem ((congrArg (· *ᵥ y) (matrix_eq_lem_2850 α β)).trans (mulVec_mulVec _ _ _).symm) (p.2 _ (q.2 y h))⟩
theorem finrank_iff_lem_6 {A A' : CoreArithmeticNs1920 D.n ℤ} {δ : CoreArithmeticNs1920 D.n ℚ} {N : ℕ} (h : D.Hom D (matrixMatrixDef_106 A)) (h' : D.Hom D (matrixMatrixDef_106 A')) (e : matrixMatrixDef_106 A * matrixMatrixDef_106 A' = 1)
    (t : D.ConvexMeasureNs1540 𝔱 x ∧ D.cen 𝔱 = 𝔱 ∧ ∀ a, a ∈ 𝔱 ↔ δ *ᵥ a = a) (d : CoreArithmeticNs3878 N δ) {val_fld_846 δ'} (p : 𝔱.map (matrixMatrixDef_106 A).mulVecLin = val_fld_846)
    (q : matrixMatrixDef_106 A * δ * matrixMatrixDef_106 A' = δ') : minpoly ℚ δ' = minpoly ℚ δ ∧ (D.ConvexMeasureNs1540 val_fld_846 (submoduleMatrixMatrixDef_2 (matrixMatrixDef_106 A) *ᵥ x) ∧ D.cen val_fld_846 = val_fld_846 ∧ ∀ a, a ∈ val_fld_846 ↔ δ' *ᵥ a = a) ∧
      CoreArithmeticNs3878 N δ' ∧ finrank ℚ 𝔱 = finrank ℚ val_fld_846 := by
  subst p q
  obtain ⟨MatrixLinearNs996, d0, P, Q, hP, hQ⟩ := d
  have z : ∀ X, matrixMatrixDef_106 (A * X * A') = matrixMatrixDef_106 A * matrixMatrixDef_106 X * matrixMatrixDef_106 A' := fun X => (CoreArithmeticNs2568.MatrixLinearNs2860.matrix_eq_lem_2654 ℚ _ _).trans (congrArg (· * _) (CoreArithmeticNs2568.MatrixLinearNs2860.matrix_eq_lem_2654 ℚ _ _))
  generalize matrixMatrixDef_106 A = g, matrixMatrixDef_106 A' = g' at *
  have e' := mul_eq_one_comm.1 e
  have v : ∀ b, g *ᵥ g' *ᵥ b = b := fun b => by rw [mulVec_mulVec, e, one_mulVec]
  have v' : ∀ b, g' *ᵥ g *ᵥ b = b := fun b => by rw [mulVec_mulVec, e', one_mulVec]
  have m : ∀ b, b ∈ 𝔱.map g.mulVecLin ↔ g' *ᵥ b ∈ 𝔱 := fun b => ⟨fun ⟨c, u, f⟩ => f ▸ Set.mem_of_eq_of_mem (v' c) u, fun u => ⟨_, u, v b⟩⟩
  have j : Function.Injective g.mulVec := Function.LeftInverse.injective v'
  refine ⟨minpoly.algEquiv_eq (MulSemiringAction.toAlgEquiv ℚ _ (ConjAct.toConjAct (⟨g, g', e, e'⟩ : (CoreArithmeticNs1920 _ ℚ)ˣ))) δ,
    ⟨⟨h.2 x t.1.1, fun a u b w => (m _).2 (MatrixLinearNs2814.matrix_linear_le_of_matrix_lem_2 h'.1 a b ▸ t.1.2.1 _ ((m a).1 u) _ ((m b).1 w)), (submodule_mem_lem_98 g).ge ⟨x, t.1.2.2, rfl⟩⟩,
    Submodule.ext fun b => ⟨fun u => (m b).2 (t.2.1.le (matrix_linear_iff_lem_1120.2 fun z w => j ?_)), fun u => matrix_linear_iff_lem_1120.2 fun z w => ?_⟩, fun b => ?_⟩,
    ⟨MatrixLinearNs996, by rwa [det_mul, det_mul, mul_right_comm, ← det_mul, e, det_one, one_mul], _, _, (z P).trans ?_, (z Q).trans ?_⟩,
    (Submodule.equivMapOfInjective g.mulVecLin j 𝔱).finrank_eq⟩
  · rw [MatrixLinearNs2814.matrix_linear_le_of_matrix_lem_2 h.1, v, mulVec_zero]; exact matrix_linear_iff_lem_1120.1 u _ ⟨z, w, rfl⟩
  · rw [← v (_ *ᵥ b), MatrixLinearNs2814.matrix_linear_le_of_matrix_lem_2 h'.1, matrix_linear_iff_lem_1120.1 (t.2.1.ge ((m b).1 u)) _ ((m z).1 w), mulVec_zero]
  · rw [m, t.2.2, ← j.eq_iff, v, mulVec_mulVec, mulVec_mulVec]
  · rw [hP, mul_smul_comm, smul_mul_assoc]
  · rw [hQ, mul_smul_comm, smul_mul_assoc, Matrix.mul_inv_rev, Matrix.mul_inv_rev, inv_eq_right_inv e, inv_eq_right_inv e', mul_assoc]
theorem schemes_curves_iff_of_scheme_lem_14 {n : ℕ} {A : CoreArithmeticNs1920 n ℂ} {z} : z ∈ spectrum ℂ A ↔ ∃ b ≠ 0, z • b = A *ᵥ b := by
  simp only [spectrum.mem_iff, isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not, ← exists_mulVec_eq_zero_iff, sub_mulVec,
    Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec, sub_eq_zero]
theorem complex_analytic_eq_zero_of_mvpoly_poly_lem_12 (wf : MatrixLinearNs126) {e K} (s : CoreArithmeticNs2568.CoreArithmeticNs3798 D.L e) (c : CombinatoricsGraphAlgNs D.L e (measurableDef_2 e 𝔱)) (f : SchemesCurvesStruct258 D.L e (measurableDef_2 e 𝔱) K) {g : CoreArithmeticNs1920 D.n ℚ} (h : MatrixLinearNs2814 D.L g)
    (o : IsUnit (polynomial_rings_eq_of_matrix_lem_166 g)) (k : Commute (polynomial_rings_eq_of_matrix_lem_166 g) e) : IsMvpolyPolyEqZeroPred22 D K e (𝔱.map g.mulVecLin) := fun ν m₀ e1 h_lt_hyp_206 sp a u₀ => by
  have on := (submodule_le_lem_38 (W := 𝔱.map g.mulVecLin) (S := (core_arithmetic_le_lem 𝔱).map (polynomial_rings_eq_of_matrix_lem_166 g).mulVecLin)).2 fun _ ⟨a, u, e⟩ => e ▸ ⟨_, submodule_le_lem_132 u, submodule_matrix_mem_lem_24 g a⟩
  have j := mulVec_injective_iff_isUnit.2 o
  obtain ⟨⟨ν, m, rfl⟩, a, u, rfl⟩ := And.intro (on m₀) (on u₀)
  have t : ∀ b, e *ᵥ polynomial_rings_eq_of_matrix_lem_166 g *ᵥ b = polynomial_rings_eq_of_matrix_lem_166 g *ᵥ e *ᵥ b := fun b => by rw [mulVec_mulVec, mulVec_mulVec, k.eq]
  replace e1 : e *ᵥ ν = ν := j ((t ν).symm.trans e1)
  have n : ν ∈ cont_measurable_norm_eq_lem D.L e (measurableDef_2 e 𝔱) := ⟨⟨ν, m, e1⟩, fun z hz => by
    obtain ⟨b, matrix_linear_eq_lem_4104, q⟩ := schemes_curves_iff_of_scheme_lem_14.1 hz
    by_cases w : e *ᵥ b = 0
    · rw [← mulVec_mulVec, w, mulVec_zero] at q
      exact ⟨0, ((smul_eq_zero.1 q).resolve_right matrix_linear_eq_lem_4104).trans Rat.cast_zero.symm⟩
    refine sp z (schemes_curves_iff_of_scheme_lem_14.2 ⟨polynomial_rings_eq_of_matrix_lem_166 g *ᵥ e *ᵥ b, fun r => w (j (r.trans (mulVec_zero _).symm)),
      Eq.trans ?_ ((artin_galois_eq_lem_9362 (Rat.castHom ℂ) h).matrix_linear_le_of_matrix_lem_2 _ _)⟩)
    rw [← mulVec_smul, ← mulVec_smul, q, mulVec_mulVec b, ← mul_assoc, ← s.2.2.1 ν e1, mul_assoc, s.1, ← mulVec_mulVec]; rfl⟩
  obtain ⟨_, w⟩ := wf D.n
  refine Set.mem_of_eq_of_mem (t a) (Submodule.mem_comap (f := (polynomial_rings_eq_of_matrix_lem_166 g).mulVecLin).1 (Submodule.span_le.2 ?_
    ((w D.L e _ (det_ne_zero_lem_14 D.mem) s c).2.1 ν n.1 (fun r => h_lt_hyp_206 (r.symm ▸ map_zero _)) ⟨a, u, rfl⟩)))
  rintro _ ⟨ω, hω, rfl⟩
  obtain ⟨τ, t1, -, t2⟩ := f ω hω
  have := t2 ν n
  rw [one_mulVec, one_mulVec] at this
  exact Submodule.subset_span ⟨τ, linear_recurrence_iff_lem_16.1 t1, ((matrix_linear_eq_lem_10968 τ _ ν).trans (by rw [matrix_eq_lem_1334, this]; rfl)).symm⟩
end
theorem core_arithmetic_eq_zero_lem_8 {S : WittSubspaceNs1120} (lv : F.CanonicalHeights) (val_fld_3346 : F.PolynomialRingsNs1912) (core_arithmetic_eq_lem_8278 : ContClosedLogStruct) (val : IsFinrankLogAbsExistsPred) (core_arithmetic_le_lem_4662 : IsPrimeExistsPred94) (log : IsPolynomialRingsEqPred1598) (wf : MatrixLinearNs126) (ta : combinatoricsGraphDef_604) (prod_mem_of_submodule_lem_12 : IsMvpolyPolyExistsPred266) (artin_galois_eq_lem_5126 : IsAbsMemPred40)
    (gen : PolynomialRingsNs1888) (polynomialRingsDef_452 : CoreArithmeticNs2568.IsFinrankLogPrimeExistsPred) : IsArtinGaloisEqPred2042 S := fun abs_ne_zero_lem_140 ty D' D => by
  refine ⟨1, ?_⟩
  rintro k y R U t B - gp y' R' U' β e e' ψ F p v σ E d m x w 𝔱 δ ex absDef_436 ev ⟨core_arithmetic_ne_zero_lem_70, r₀, γ, c, f, δ₁, mk, abs_exists_lem_148, -, artin_galois_le_lem_2234, convexMeasureDef_372, -⟩ matrixLinearDef_580 core_arithmetic_eq_lem_18448 m0 H M MvpolyPolyCardStruct14
  rw [ev] at mk
  rw [pow_one]
  have h_mem_hyp_1832 := gp.IsSumPrimeExistsPred2.1.1
  obtain ⟨matrix_linear_le_lem_2338, ae, ce, -, polynomial_rings_exists_lem_684, ge⟩ := (artin_galois_eq_lem_5126 D U y h_mem_hyp_1832).2.2 e absDef_436.fac.1
  obtain ⟨_, mvpolyPolySuppDef_90⟩ := gen D
  obtain ⟨g1, -, g2, coreArithmeticDef_2204⟩ := mvpolyPolySuppDef_90 y U t B gp (ty D U y gp.IsSumPrimeExistsPred2.1).1
  have matrix_linear_le_lem_368 : D.cen 𝔱 = 𝔱 := Submodule.ext fun b => matrix_linear_iff_lem_1120.trans (abs_exists_lem_148.tor.2.1 b).symm
  obtain ⟨N, coreArithmeticDef_1968, deriv_norm_integral_le_lem_2⟩ := abs_exists_lem_148.reg.2
  obtain ⟨_, tt⟩ := ta D
  obtain ⟨_, _, _, T⟩ := tt 𝔱 x δ N abs_exists_lem_148.tor.1 matrix_linear_le_lem_368 abs_exists_lem_148.reg.1 deriv_norm_integral_le_lem_2 abs_exists_lem_148.tor.2.2
  obtain ⟨⟨ArtinGaloisNs2632⟩, matrix_linear_le_lem_378, -⟩ := prod_mem_of_submodule_lem_12 D U y e 𝔱 _ _ _ _ h_mem_hyp_1832 absDef_436.fac.1 T (artin_galois_le_lem_2234.trans (sup_le_sup_left inf_le_left _))
  clear mvpolyPolySuppDef_90 tt T
  have mvpolyPolyIdealDef_138 := mvpoly_poly_card_ne_zero_lem_12 absDef_436 h_mem_hyp_1832.1.2.1 (matrix_linear_mem_lem_1614 val_fld_3346 h_mem_hyp_1832) (matrix_linear_mem_lem_1614 val_fld_3346 ex.1)
  have hw : ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, D.Hom D (matrixMatrixDef_106 γ.1) := fun γ u => ((lv D 3).2 γ (((lv D 3).1 γ).1 u).1).2.2
  have mvpolyPolyDef_574 : ∀ M, ConvexMeasureSitesNs p M → Commute (polynomial_rings_eq_of_matrix_lem_166 (matrixMatrixDef_106 (w M).1)) e := fun M u => ge _ (abs_exists_lem_148.core_arithmetic_ne_zero_lem_468 M u).1 fun a h => g2.le
    (Submodule.span_le (p := (D.deriv_sum_eq_of_coeff_lem _).comap (matrixMatrixDef_106 (w M).1).mulVecLin).2 (by
      rintro _ ⟨a, u1, b, core_arithmetic_eq_lem_20322, rfl⟩
      exact Submodule.subset_span ⟨_, (convexMeasureDef_372 M u).2 a u1, _, (convexMeasureDef_372 M u).2 b core_arithmetic_eq_lem_20322, MatrixLinearNs2814.matrix_linear_le_of_matrix_lem_2 (hw _ (abs_exists_lem_148.core_arithmetic_ne_zero_lem_468 M u).1).1 a b⟩) (g2.ge h))
  have cp : ∀ l : ℕ, [Fact l.Prime] → l ≠ p → l.Coprime p := fun l _ => (Nat.coprime_primes Fact.out v.hp.1).2
  have loc : ∀ (l : ℕ) [Fact l.Prime] (u : CoreArithmeticNs226 l), l ≠ p → ∃ W : CoreArithmeticNs1920 D.n ℂ, IsUnit W ∧ Commute W e ∧
      (∀ M, ConvexMeasureSitesNs p M → MatrixLinearNs2280 u.toVal (u.ν M) (W - polynomial_rings_eq_of_matrix_lem_166 (matrixMatrixDef_106 (w M).1))) ∧ ∀ π ∈ Algebra.adjoin ℂ {polynomial_rings_eq_of_matrix_lem_166 δ}, π * π = π →
        ∃ π' : CoreArithmeticNs1920 D'.n ℂ, MatrixLinearNs2280 u.toVal 1 ((d : ℂ) • π') ∧ ψ * W * π = π' * (ψ * W) := fun l _ u lp => by
    obtain ⟨W, ap, kw, -, -, fx⟩ := core_arithmetic_le_lem_4662 D _ k y R σ p v r₀ γ c E f x w 𝔱 δ δ₁ core_arithmetic_ne_zero_lem_70 mk abs_exists_lem_148 l lp
    have matrixLinearDef_900 := log _ _ l _ ⟨_, D.mem⟩ (matrixLinearDef_800 R l σ)
    obtain ⟨A, A', a1, a2, a3⟩ := matrix_exists_lem_152 matrixLinearDef_900.1 (log _ _ l _ ⟨_, D'.mem⟩ (matrixLinearDef_800 R' l σ)).1 m0
    obtain ⟨id, polynomial_rings_eq_lem_3886⟩ := core_arithmetic_eq_lem_18448.2 l u A' lp a2
    replace polynomial_rings_eq_lem_3886 := polynomial_rings_eq_lem_3886 U' ex
    have cm := artin_galois_prop_lem_906 u.κ ap (fun j => ⟨mul_pos three_pos (pow_pos (Fact.out : l.Prime).pos j), dvd_mul_right _ _,
      (cp 3 core_arithmetic_ne_zero_lem_70.ne).mul_left ((cp l lp).pow_left j)⟩) mvpolyPolyDef_574
    have hm := artin_galois_eq_lem_9362 u.κ kw.1.2
    have un : IsUnit (W.map u.κ) := kw.1.1.map u.κ.mapMatrix
    have n0 : ∀ {V}, matrix_linear_prop_lem_2132 D.L (D.submoduleDef_14 y) ≤ matrix_linear_prop_lem_2132 D.L V → u.κ ∘ A ∈ matrix_linear_prop_lem_2132 D.L (core_arithmetic_le_lem V) := fun h => submodule_abs_iff_lem_2.2 (Submodule.span_mono (Set.image_mono h)
      (submodule_abs_iff_lem_2.1 (submodule_iff_lem_76.2 (matrix_sum_eq_lem_132 u.κ A ▸ abs_mem_lem_300 (core_arithmetic_prop_of_tendsto_lem_2 (polynomial_rings_eq_lem_24 R mk) (abs_ne_zero_lem_140 D _ y γ _ mk (matrix_linear_eq_lem_13516 h_mem_hyp_1832.1.1)) u.κ) (artin_galois_mem_lem_616 u.κ (matrixLinearDef_900.2 A a1).1)))))
    have mvpoly_poly_eq_lem_1986 : ∀ a ∈ core_arithmetic_le_lem U, ad D'.L ℂ (u.κ ∘ A') *ᵥ polynomial_rings_eq_of_matrix_lem_166 β *ᵥ a = polynomial_rings_eq_of_matrix_lem_166 β *ᵥ ad D.L ℂ (u.κ ∘ A) *ᵥ a :=
      (submodule_le_lem_38 (S := ((ad D'.L ℂ _).mulVecLin ∘ₗ (polynomial_rings_eq_of_matrix_lem_166 β).mulVecLin).eqLocus ((polynomial_rings_eq_of_matrix_lem_166 β).mulVecLin ∘ₗ (ad D.L ℂ _).mulVecLin))).2 fun a h => by
        have := congrArg (u.κ ∘ ·) (a3 (injDef_100 β) (matrix_linear_eq_lem_11738 a) fun j => (congrArg (_ *ᵥ ·) (CoreArithmeticNs2568.CombinatoricsGraphNs184.matrix_eq_lem_24 (Rat.castHom ℚ_[l]) β a)).symm.trans (H l j a h))
        simp only [CoreArithmeticNs2568.CombinatoricsGraphNs184.matrix_eq_lem_24, matrix_sum_eq_lem_132, artin_galois_iff_lem_570, show (injDef_100 β).map u.κ = polynomial_rings_eq_of_matrix_lem_166 β from Matrix.ext fun _ _ => map_ratCast u.κ _] at this
        exact this
    have polynomial_rings_eq_lem_4406 : ∀ z, ad D.L ℂ (u.κ ∘ A) *ᵥ z = 0 → ad D'.L ℂ (u.κ ∘ A') *ᵥ ψ *ᵥ z = 0 := fun z h0 => by
      obtain ⟨a, h, q : e *ᵥ a = e *ᵥ z⟩ := polynomial_rings_exists_lem_684.ge ⟨z, rfl⟩
      have polynomial_rings_not_lem_24 := ce _ (n0 (linear_recurrence_le_lem_22 val_fld_3346 h_mem_hyp_1832 gp.IsSumPrimeExistsPred2.1.2.1))
      rw [← combinatorics_graph_eq_lem_5482 absDef_436.psi.1 q, absDef_436.psi.2 a h, mulVec_mulVec, ((artin_galois_eq_lem_5126 D' U' y' ex.1).2.2 e' absDef_436.fac.2).2.2.1 _ polynomial_rings_eq_lem_3886.1, ← mulVec_mulVec, mvpoly_poly_eq_lem_1986 a h,
        ← absDef_436.psi.2 _ (submodule_iff_lem_76.1 (n0 (artin_galois_le_lem_2714 val_fld_3346 h_mem_hyp_1832 gp.IsSumPrimeExistsPred2.1.2.1)) a h), ← mulVec_zero ψ, ← h0]
      exact combinatorics_graph_eq_lem_5482 absDef_436.psi.1 (by rw [mulVec_mulVec, mulVec_mulVec, ← polynomial_rings_not_lem_24, ← mulVec_mulVec, ← mulVec_mulVec, q])
    refine ⟨W.map u.κ, un, cm, fun M h i j => ?_, fun π hπ e2 => (core_arithmetic_eq_lem_8278 _ _ D.L D'.L _ ArtinGaloisNs2632 e e' (ψ * W.map u.κ) (polynomial_rings_eq_of_matrix_lem_166 δ) _ (det_ne_zero_lem_14 D.mem)
      ⟨matrix_linear_le_lem_2338, mvpolyPolyIdealDef_138.2.1, ?_, ?_, fun a => ?_⟩ (fun s hs => ⟨ce _ (submodule_iff_lem_76.2 (matrix_linear_mem_lem_540 (fun a u b v => g2.le (Submodule.subset_span
        ⟨a, artin_galois_le_lem_2234 u, b, le_sup_left (a := coreArithmeticDef_62 D U) v, rfl⟩)) s hs)), (submodule_le_lem_38 (S := (mulVecLin _).eqLocus LinearMap.id)).2 (fun a h =>
          (submodule_matrix_mem_lem_24 δ a).trans (congrArg _ ((abs_exists_lem_148.tor.2.2 a).1 h))) hs, polynomial_rings_eq_lem_3886.2.2 _ (absDef_436.fac.2.2.2.prop.2.1 (mvpolyPolyIdealDef_138.2.2.2.1.le ⟨_, mulVec_mulVec s ψ _⟩)) ?_⟩)
      (artin_galois_eq_lem_9362 (Rat.castHom ℂ) abs_exists_lem_148.reg.1.1) π hπ e2).imp fun π' q => ⟨id π' q.1 q.2.1, q.2.2⟩⟩
    · rw [← matrix_le_of_prime_lem u.κ, ← map_natCast u.κ, u.nm, Matrix.sub_apply, map_apply, map_apply, ← map_sub, u.nm]
      exact ap M h i j
    · rw [Matrix.mul_assoc, cm.eq, ← Matrix.mul_assoc, absDef_436.psi.1]
    · rw [mulVecLin_mul, LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.2 (mulVec_surjective_iff_isUnit.2 un)), mvpolyPolyIdealDef_138.2.2.2.1]
    · rw [Matrix.mul_assoc, hm, mulVec_mulVec, cm.eq, ← mulVec_mulVec, ← Matrix.mul_assoc, mvpolyPolyIdealDef_138.2.2.2.2, mulVec_mulVec, Matrix.mul_assoc]
    rw [← mulVec_mulVec]
    refine polynomial_rings_eq_lem_4406 _ ((mulVec_mulVec _ _ _).trans (artin_galois_iff_lem_156 (V := ⊥) (fun a h => ?_) s hs))
    rw [← mulVec_mulVec, ← artin_galois_iff_lem_570 u.κ, ← CoreArithmeticNs2568.CombinatoricsGraphNs184.matrix_eq_lem_24]
    exact (artin_galois_iff_lem_840 _).2 (artin_galois_eq_zero_lem_606 a1 (fx a h))
  obtain ⟨N₁, n1, matrix_linear_mem_lem_1776⟩ := finrank_submodule_matrix_exists_lem abs_exists_lem_148.sep.1
  obtain ⟨N₂, polynomial_rings_not_lem_24, _, matrix_linear_ne_zero_lem_38⟩ := matrix_linear_exists_of_matrix_lem_32 val_fld_3346 h_mem_hyp_1832 ex.1 absDef_436 1
  rw [one_pow, mul_one] at matrix_linear_ne_zero_lem_38
  obtain ⟨X, N₃, hX, convexMeasureDef_106, matrix_linear_mem_lem_616⟩ := matrix_eq_lem_292 (inj mvpolyPolyIdealDef_138) (fun i j => polynomial_rings_dvd_lem_62 polynomial_rings_not_lem_24 (matrix_linear_ne_zero_lem_38 i j)) ae
  obtain ⟨n, hn⟩ : ∃ n, n = N₂ * (1 * (N₁ * (1 * (N₃ * 1)))) := ⟨_, rfl⟩
  have n0 : 0 < n := hn ▸ by positivity
  obtain ⟨j, M₁, pM, core_arithmetic_le_lem_5014⟩ := Nat.exists_eq_pow_mul_and_not_dvd (pow_pos n0 3).ne' p (by omega)
  have matrixDef_390 := (v.hp.1.coprime_iff_not_dvd.2 pM).symm
  have h_log_card_le_hyp_20 : ConvexMeasureSitesNs p (M * M₁) := ⟨mul_pos MvpolyPolyCardStruct14.1 (Nat.pos_of_ne_zero fun h => pM (h ▸ dvd_zero p)), MvpolyPolyCardStruct14.2.1.mul_right _, MvpolyPolyCardStruct14.2.2.mul_left matrixDef_390⟩
  obtain ⟨hg, cg, st, convexMeasureDef_372, lc⟩ := And.intro (abs_exists_lem_148.core_arithmetic_ne_zero_lem_468 _ h_log_card_le_hyp_20).1 (And.intro (mvpolyPolyDef_574 _ h_log_card_le_hyp_20) (And.intro (abs_exists_lem_148.step _ h_log_card_le_hyp_20) (And.intro (convexMeasureDef_372 _ h_log_card_le_hyp_20).2
    fun (l : ℕ) [Fact l.Prime] u a => (loc l u a).imp fun _ => And.imp_right (And.imp_right (And.imp_left (· _ h_log_card_le_hyp_20))))))
  clear loc mvpolyPolyDef_574
  generalize w (M * M₁) = g at *
  have e1 : matrixMatrixDef_106 g.1 * matrixMatrixDef_106 g⁻¹.1 = 1 := (matrix_linear_eq_lem_8980 g).1
  have mm : ∀ A B : CoreArithmeticNs1920 D.n ℚ, polynomial_rings_eq_of_matrix_lem_166 (A * B) = polynomial_rings_eq_of_matrix_lem_166 A * polynomial_rings_eq_of_matrix_lem_166 B := fun _ _ => Matrix.map_mul (f := Rat.castHom ℂ)
  have matrix_linear_eq_lem_9940 : polynomial_rings_eq_of_matrix_lem_166 (matrixMatrixDef_106 g.1) * polynomial_rings_eq_of_matrix_lem_166 (matrixMatrixDef_106 g⁻¹.1) = 1 := by rw [← mm, e1]; exact Matrix.map_one _ Rat.cast_zero Rat.cast_one
  have complexAnalyticDef_138 := IsUnit.of_mul_eq_one _ matrix_linear_eq_lem_9940
  obtain ⟨mp, t1, t2, matrix_linear_le_lem_2088⟩ := finrank_iff_lem_6 (hw _ hg) (hw _ (inv_mem hg)) e1 ⟨abs_exists_lem_148.tor.1, matrix_linear_le_lem_368, abs_exists_lem_148.tor.2.2⟩ deriv_norm_integral_le_lem_2 rfl rfl
  have schemesCurvesDef_666 : 𝔱.map (matrixMatrixDef_106 g.1).mulVecLin ≤ coreArithmeticDef_62 D U ⊔ prod_eq_of_matrix_sum_lem D U t := Submodule.map_le_iff_le_comap.2 fun a h => convexMeasureDef_372 a (artin_galois_le_lem_2234 h)
  rw [← WittSubspaceNs26.matrix_linear_eq_lem_8040] at st
  refine ⟨_, _, _, mp, ⟨t1, ⟨sum_mem_lem_286 (sum_mem_lem_286 (hw _ hg) abs_exists_lem_148.reg.1) (hw _ (inv_mem hg)), ⟨N, by omega, t2⟩, mp ▸ matrix_linear_le_lem_2088 ▸ abs_exists_lem_148.sep⟩,
    coreArithmeticDef_2204 _ ⟨t1.1.1, g1.1.2.1, matrix_linear_iff_lem_238.2 schemesCurvesDef_666 t1.1.2.2⟩, schemesCurvesDef_666⟩, ⟨d, by omega, core_arithmetic_eq_lem_18448.1, j, fun π hπ e2 a norm_abs_le_lem_50 i => ?_⟩,
    complex_analytic_eq_zero_of_mvpoly_poly_lem_12 wf matrix_linear_le_lem_2338 matrix_linear_le_lem_378 matrixLinearDef_580 (hw _ hg).1 complexAnalyticDef_138 cg, submodule_le_of_witt_mvpoly_lem st.2 (by omega) (dvd_mul_right _ _), submodule_le_of_witt_mvpoly_lem st.1 (by omega) (dvd_mul_right _ _)⟩
  obtain ⟨π₀, h0, sc⟩ := linear_recurrence_exists_lem_62 (W := polynomial_rings_eq_of_matrix_lem_166 (matrixMatrixDef_106 g.1)) (𝒜 := Algebra.adjoin ℂ {polynomial_rings_eq_of_matrix_lem_166 δ}) (fun _ h => ⟨_, Algebra.self_mem_adjoin_singleton _ _, by
    rw [h, SemiconjBy, mm, mm, mul_assoc, mul_eq_one_comm.1 matrix_linear_eq_lem_9940, mul_one]⟩) π hπ
  have e0 : π₀ * π₀ = π₀ := complexAnalyticDef_138.mul_left_cancel (by rw [(sc.mul_right sc).eq, e2, sc.eq])
  have mvpolyPolyDef_1280 := artin_galois_prop_of_matrix_lem_36 (artin_galois_mem_lem_908 g⁻¹.1) (artin_galois_prop_of_matrix_lem_36 (N := 1) matrix_linear_mem_lem_616 (by rwa [Nat.cast_one, one_smul]))
  have core_arithmetic_eq_of_matrix_lem_184 := hn ▸ artin_galois_prop_of_matrix_lem_36 matrix_linear_ne_zero_lem_38 (artin_galois_prop_of_matrix_lem_36 (artin_galois_mem_lem_908 g.1) (artin_galois_prop_of_matrix_lem_36 (matrix_linear_mem_lem_1776 π₀ h0 e0) mvpolyPolyDef_1280)) i
  have linear_recurrence_eq_lem_476 : polynomial_rings_eq_of_matrix_lem_166 (matrixMatrixDef_106 g.1) *ᵥ polynomial_rings_eq_of_matrix_lem_166 (matrixMatrixDef_106 g⁻¹.1) *ᵥ X *ᵥ ψ *ᵥ a = e *ᵥ a := by rw [mulVec_mulVec, matrix_linear_eq_lem_9940, one_mulVec, mulVec_mulVec, hX]
  generalize polynomial_rings_eq_of_matrix_lem_166 (matrixMatrixDef_106 g⁻¹.1) *ᵥ X *ᵥ ψ *ᵥ a = b, polynomial_rings_eq_of_matrix_lem_166 (matrixMatrixDef_106 g.1) = G at mvpolyPolyDef_1280 core_arithmetic_eq_of_matrix_lem_184 linear_recurrence_eq_lem_476 sc complexAnalyticDef_138 cg lc
  have linear_recurrence_eq_lem_486 : ψ *ᵥ π *ᵥ a = ψ *ᵥ G *ᵥ π₀ *ᵥ b := by
    obtain ⟨u⟩ := (polynomialRingsDef_452 3).1
    obtain ⟨W, un, cm, -, q⟩ := lc 3 u core_arithmetic_ne_zero_lem_70.ne
    obtain ⟨π', -, q⟩ := q π₀ h0 e0
    have r : e * W * π₀ = X * (π' * (ψ * W)) := by rw [← q, ← hX]; simp only [Matrix.mul_assoc]
    have r : e * π₀ * e = e * π₀ := un.mul_left_cancel (by
      rw [← mul_assoc, ← mul_assoc, cm.eq, r]
      simp only [Matrix.mul_assoc]
      rw [cm.eq, ← Matrix.mul_assoc ψ, absDef_436.psi.1])
    have r : e * π * e = e * π := complexAnalyticDef_138.mul_right_cancel (by
      rw [mul_assoc, ← cg.eq, ← mul_assoc, mul_assoc e, ← sc.eq, ← mul_assoc, ← cg.eq, mul_assoc G, mul_assoc G, r])
    exact combinatorics_graph_eq_lem_5482 absDef_436.psi.1 (by rw [mulVec_mulVec b, sc.eq, ← mulVec_mulVec, linear_recurrence_eq_lem_476, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, r])
  obtain ⟨j', mvpoly_poly_mem_lem_158⟩ := val p (((d : ℂ) • ψ *ᵥ G *ᵥ π₀ *ᵥ b) i) v.hp.1 ((isAlgebraic_natCast d).mul (polynomial_rings_dvd_lem_62 n0 core_arithmetic_eq_of_matrix_lem_184)) fun l _ u lp => by
    obtain ⟨W, -, -, norm_sum_eq_lem_28, q⟩ := lc l u lp
    obtain ⟨π', a1, q⟩ := q π₀ h0 e0
    have s0 := u.ν.pos (Nat.cast_ne_zero.2 n0.ne')
    have s1 : u.ν (M * M₁ : ℕ) ≤ u.ν n ^ 3 := by
      rw [← map_pow, ← Nat.cast_pow, core_arithmetic_le_lem_5014, Nat.cast_mul, Nat.cast_mul, map_mul, map_mul, ← map_natCast u.κ (p ^ j), u.nm,
        Padic.norm_natCast_eq_one_iff.2 ((cp l lp).pow_right j)]
      exact mul_le_mul_of_nonneg_right (fin_place_ideal_val_le_lem_4 u.toVal _) (u.ν.nonneg _)
    refine norm_le_lem_740 q ((one_le_inv₀ s0).2 (fin_place_ideal_val_le_lem_4 u.toVal _)) (u.ν.nonneg _) ?_ (fun i => artin_galois_eq_lem_1892 polynomialRingsDef_452 _ (matrix_linear_ne_zero_lem_38 i) ⟨_, hn⟩ n0)
      (fun i => artin_galois_eq_lem_1892 polynomialRingsDef_452 _ (matrix_linear_mem_lem_1776 π₀ h0 e0 i) ⟨N₂ * N₃, hn.trans (by ring)⟩ n0) norm_sum_eq_lem_28 a1 (artin_galois_eq_lem_1892 polynomialRingsDef_452 _ mvpolyPolyDef_1280 ⟨N₂ * N₁, hn.trans (by ring)⟩ n0)
      (fun i => (polynomialRingsDef_452 3).2.1 _ _ (by rw [linear_recurrence_eq_lem_476, mulVec_mulVec, absDef_436.psi.1]; exact norm_abs_le_lem_50 i)) i
    field_simp
    exact s1
  rw [linear_recurrence_eq_lem_486]
  simp only [Pi.smul_apply, smul_eq_mul] at core_arithmetic_eq_of_matrix_lem_184 mvpoly_poly_mem_lem_158 ⊢
  refine artin_galois_eq_of_coprime_lem_6 (matrixDef_390.pow_right j') ?_ ?_
  · convert (isIntegral_natCast (d * n ^ 2)).mul core_arithmetic_eq_of_matrix_lem_184 using 1
    have := congrArg (Nat.cast : ℕ → ℂ) core_arithmetic_le_lem_5014
    push_cast at this ⊢
    linear_combination (-d * (ψ *ᵥ G *ᵥ π₀ *ᵥ b) i) * this
  · convert (isIntegral_natCast (p ^ j)).mul mvpoly_poly_mem_lem_158 using 1
    push_cast
    ring
end PureShimura.ArtinGaloisNs896.ArtinGaloisNs1758
