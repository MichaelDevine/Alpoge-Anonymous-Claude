import Proofs.CombinatoricsGraph.TNormLe1096
import Proofs.MatrixLinear.TStatementTypeBridge
import Proofs.MatrixLinear.ZSumZmodEq
import Proofs.MatrixLinear.MatrixLinearNs1854MatrixLinearExistsPart2
import Proofs.PolynomialRings.MatrixLinearNs790PolynomialRingsEqPart2
import Proofs.PolynomialRings.MatrixLinearNs790PolynomialRingsEq
import Proofs.MatrixLinear.MatrixLinearNs2372MatrixEq766
import Proofs.MatrixLinear.MatrixLinearNs2372AbstractSubmoduleMem200
import Proofs.MatrixLinear.MatrixLinearNs2372SubmoduleLe82
import Proofs.MatrixLinear.MatrixLinearNs2372CoreArithmeticNs3616
import Proofs.CombinatoricsGraph.MatrixLinearNs2372CombinatoricsGraphEqPart2
import Proofs.MatrixLinear.MatrixLinearNs2372MatrixLinearEq
import Proofs.MatrixLinear.MatrixLinearNs2372MatrixLinearEqPart9

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs3740.T
open Matrix Complex MatrixLinearNs2372 MatrixLinearNs2372.MatrixLinearNs1854 MatrixLinearNs2372.MatrixLinearNs1854.T IntermediateField
open W (CombinatoricsGraphNs186 CoreArithmeticNs86)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g m N : ℕ} {τ τ' : ArtinGaloisNs1088 g} {V : Fin m → AbelianHeightsNs14 g ℤ}

structure MatrixLinearNs1132 (N : ℕ) (τ : ArtinGaloisNs1088 g) (V : Fin m → AbelianHeightsNs14 g ℤ) : Prop where
  pt : τ ∈ absDef_314 g
  en : ∀ k, combinatoricsGraphDef_32 (V k) ∈ matrixDef_710 τ ∧ matrixDef_582 (V k) ≤ N
  ce : ∀ A : AbelianHeightsNs14 g ℤ, (∀ k, A * V k = V k * A) → combinatoricsGraphDef_32 A ∈ matrixDef_710 τ

theorem matrix_linear_eq_lem_9482 (x : AbelianHeightsNs14 g ℤ) : matrixDef_582 x = -(xᵀ * J _ ℤ * x * J _ ℤ).trace := by
  rw [matrixDef_582, trace_mul_comm _ (J _ _)]
  simp only [mul_assoc]
theorem MatrixLinearNs1132.mvpoly_poly_eq_lem_4 (h : MatrixLinearNs1132 N τ V) (h' : τ' ∈ absDef_314 g) {u u' : ℕ → AbelianHeightsNs14 g ℤ} (core_arithmetic_iff_lem_206 : ∀ n, 0 < n → TensorLiouvilleNs68 n (u' n * u n) 1)
    (artin_galois_le_lem_818 : ∀ n, 0 < n → ∃ k : ℤ, TensorLiouvilleNs68 n ((u n)ᵀ * J _ ℤ * u n) (k • J _ ℤ))
    (abs_exists_lem_148 : ∀ φ, combinatoricsGraphDef_32 φ ∈ matrixDef_710 τ → ∃ ψ, combinatoricsGraphDef_32 ψ ∈ matrixDef_710 τ' ∧ ∀ n, 0 < n → TensorLiouvilleNs68 n (u n * φ) (ψ * u n)) :
    ∃ V' : Fin m → AbelianHeightsNs14 g ℤ, MatrixLinearNs1132 N τ' V' := by
  classical
  choose V' v1 v2 using fun k => abs_exists_lem_148 _ (h.en k).1
  refine ⟨V', h', fun k => ⟨v1 k, ?_⟩, fun A' hA => (MatrixLinearNs790.linear_recurrence_eq_lem_476 (artinGaloisDef_1040 g)).2 (matrixDef_710 τ') A' fun n hn => ?_⟩
  · refine le_of_eq_of_le ?_ (h.en k).2
    rw [matrix_linear_eq_lem_9482, matrix_linear_eq_lem_9482, zmod_eq_lem_1162 fun n n0 => zmod_eq_lem_180 (artin_galois_le_lem_818 n n0).choose_spec (core_arithmetic_iff_lem_206 n n0) (v2 k n n0) (v2 k n n0)]
  have linear_recurrence_eq_lem_500 : ∀ (t A : AbelianHeightsNs14 g ℤ) i j, ((single j i 1 * t - t * single j i 1) * A).trace =
      (t * A - A * t) i j := fun t A i j => by rw [matrix_linear_eq_lem_5754, trace_single_mul, one_smul]
  obtain ⟨e, he, H⟩ := (MatrixLinearNs790.linear_recurrence_eq_lem_476 (artinGaloisDef_1040 g)).1 (Finset.univ.image fun p : Fin m × artinGaloisDef_1040 g × artinGaloisDef_1040 g =>
    single p.2.2 p.2.1 1 * V p.1 - V p.1 * single p.2.2 p.2.1 1)
  simp only [Finset.forall_mem_image, linear_recurrence_eq_lem_500] at H
  have hp := Nat.mul_pos he hn
  obtain ⟨A₀, a1, a2⟩ := H n (u' (e * n) * A' * u (e * n)) fun p _ => by
    refine Nat.cast_mul (α := ℤ) e n ▸ (T.matrix_eq_lem_1104.2 ?_ : TensorLiouvilleNs68 (e * n) _ _) p.2.1 p.2.2
    have mvpolyPolyDef_950 := T.matrix_eq_lem_1104.1 (core_arithmetic_iff_lem_206 _ hp)
    have prop_fld_68 := T.matrix_eq_lem_1104.1 (v2 p.1 _ hp)
    have prop_fld_1064 := congrArg (zmodZmodDef (e * n)) (hA p.1)
    simp only [map_mul, map_one] at mvpolyPolyDef_950 prop_fld_68 prop_fld_1064 ⊢
    have core_arithmetic_eq_lem_9840 := mul_eq_one_comm.1 mvpolyPolyDef_950
    generalize zmodZmodDef (e * n) (u _) = a, zmodZmodDef (e * n) (u' _) = a', zmodZmodDef (e * n) (V _) = s, zmodZmodDef (e * n) (V' _) = s',
      zmodZmodDef (e * n) A' = b at *
    have f2 : s = a' * s' * a := by rw [mul_assoc, ← prop_fld_68, ← mul_assoc, mvpolyPolyDef_950, one_mul]
    rw [f2]
    linear_combination (norm := noncomm_ring) a' * (s' * core_arithmetic_eq_lem_9840 * b - b * core_arithmetic_eq_lem_9840 * s' - prop_fld_1064) * a
  obtain ⟨ψ, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := abs_exists_lem_148 A₀ (h.ce _ fun k => (sub_eq_zero.1 (Matrix.ext fun i j => a1 (Finset.mem_univ (k, i, j)))).symm)
  refine ⟨ψ, witt_subspace_eq_lem_336, T.matrix_eq_lem_1104.2 ?_⟩
  have f2 := matrix_linear_exists_lem_720 (core_arithmetic_exists_lem_182 _ hp)
  have linear_recurrence_eq_lem_228 := matrix_linear_exists_lem_720 (core_arithmetic_iff_lem_206 _ hp)
  replace a2 := T.matrix_eq_lem_1104.1 a2
  simp only [T.matrix_eq_lem_1104, map_mul, map_one] at f2 linear_recurrence_eq_lem_228 a2
  rw [← mul_one (zmodZmodDef n ψ), ← mul_eq_one_comm.1 linear_recurrence_eq_lem_228, ← mul_assoc, ← f2, ← a2, ← mul_assoc, ← mul_assoc, mul_eq_one_comm.1 linear_recurrence_eq_lem_228,
    one_mul, mul_assoc, mul_eq_one_comm.1 linear_recurrence_eq_lem_228, mul_one]

theorem val_lt_lem_128 (γ : MatrixLinearNs2372.IsMultiplicativeSpectrumPoint g) (hτ : τ ∈ absDef_314 g) {φ : AbelianHeightsNs14 g ℤ} (h : combinatoricsGraphDef_32 φ ∈ matrixDef_710 τ) : combinatoricsGraphDef_32 (γ.1 * φ * γ⁻¹.1) ∈ matrixDef_710 (MatrixLinearNs2372.arithmeticAction γ.1 τ) := by
  change _ = _ at h ⊢
  rw [core_arithmetic_eq_lem_9436] at h ⊢
  rw [T.matrix_linear_eq_lem_13876 abelian_heights_eq_lem_1568 γ hτ, matrix_eq_lem_2440, matrix_eq_lem_2440]
  linear_combination (norm := noncomm_ring) matrixMatrixDef_80 γ.1 * (artinGaloisDef_132 τ * matrix_mem_lem_2 γ * matrixMatrixDef_80 φ - matrixMatrixDef_80 φ * matrix_mem_lem_2 γ * artinGaloisDef_132 τ + h) * matrixMatrixDef_80 γ⁻¹.1
theorem artin_galois_prop_lem_84 (γ : MatrixLinearNs2372.IsMultiplicativeSpectrumPoint g) (n : ℕ) : TensorLiouvilleNs68 n (γ⁻¹.1 * γ.1) 1 ∧ TensorLiouvilleNs68 n (γ.1ᵀ * J _ ℤ * γ.1) ((1 : ℤ) • J _ ℤ) ∧
    ∀ φ, TensorLiouvilleNs68 n (γ.1 * φ) (γ.1 * φ * γ⁻¹.1 * γ.1) :=
  ⟨T.matrix_eq_lem_1104.2 (by rw [T.core_arithmetic_eq_lem_44]), T.matrix_eq_lem_1104.2 (by rw [SymplecticGroup.mem_iff'.1 γ.2, one_smul]),
    fun φ => T.matrix_eq_lem_1104.2 (by rw [mul_assoc _ _ γ.1, T.core_arithmetic_eq_lem_44, mul_one])⟩

theorem MatrixLinearNs1132.cont_eq_zero_lem (h : MatrixLinearNs1132 N τ V) (h' : MatrixLinearNs1132 N τ' V) : τ' = τ := by
  obtain ⟨𝔷, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := (abs_mem_lem_390 g).2.2.2.1 (Set.range fun k => combinatoricsGraphDef_32 (V k))
  obtain ⟨mvpolyPolyDef_950, -, core_arithmetic_eq_lem_9840, -⟩ := (matrix_linear_eq_lem_7998 g).1 τ h.pt
  obtain ⟨prop_fld_68, -, prop_fld_1064, -⟩ := (matrix_linear_eq_lem_7998 g).1 τ' h'.pt
  have k := matrix_linear_eq_lem_8956 (𝔩 := 𝔷) (Z := artinGaloisDef_132 τ) (Y := artinGaloisDef_132 τ') (fun A hA => by
    obtain ⟨c, A', hc, e1⟩ := T.tensorLiouvilleDef_6 A
    refine ((matrixDef_710 τ).smul_mem_iff hc).1 (e1 ▸ h.ce A' fun k => T.core_arithmetic_exists_lem_626 ?_)
    rw [T.matrix_eq_lem_772, T.matrix_eq_lem_772, e1, smul_mul_assoc, mul_smul_comm, (matrix_linear_mem_lem_1776 A).1 hA _ ⟨k, rfl⟩])
    ((matrix_linear_ne_zero_lem_38 _).2 (by rintro _ ⟨k, rfl⟩; exact (h'.en k).1))
  refine (matrix_linear_eq_lem_7998 g).2.1 h'.pt h.pt ((core_arithmetic_eq_lem_9840.add prop_fld_1064).isUnit.mul_left_cancel ?_)
  rw [matrixMatrixDef_250, matrixMatrixDef_250]
  linear_combination (norm := noncomm_ring) J (Fin g) ℝ * (mvpolyPolyDef_950 - prop_fld_68 - k)

theorem artinGaloisDef_934 (g : ℕ) {c : ℝ} (hc : 0 < c) : ∃ C : ℕ, ∀ (τ : ArtinGaloisNs1088 g) (A : AbelianHeightsNs14 g ℤ) (N : ℕ), CombinatoricsGraphNs10 c τ → combinatoricsGraphDef_32 A ∈ matrixDef_710 τ → matrixDef_582 A ≤ N →
    ∀ i j, |(A i j : ℝ)| ≤ (C * (N + 1) : ℕ) := by
  obtain ⟨c', hc', witt_subspace_eq_lem_3180⟩ := combinatorics_graph_eq_lem_1990 g c hc
  obtain ⟨C, witt_subspace_le_lem_560⟩ := matrix_linear_eq_lem_1390 (artinGaloisDef_1040 g) c' hc'
  refine ⟨⌈C⌉₊, fun τ A N r a1 a2 i j => ?_⟩
  obtain ⟨-, mvpolyPolyDef_950, core_arithmetic_eq_lem_9840, -⟩ := (matrix_linear_eq_lem_7998 g).1 τ r.1
  replace mvpolyPolyDef_950 : _ = _ := mvpolyPolyDef_950
  have IsCardProdExistsPred12 : matrixMatrixDef_80 (J (Fin g) ℤ) = J (Fin g) ℝ := Matrix.map_J _ (Int.castRingHom ℝ)
  have combinatoricsGraphDef_306 := J_squared (Fin g) ℝ
  have ad : ∀ A : AbelianHeightsNs14 g ℤ, matrixMatrixDef_80 (-(J _ ℤ * Aᵀ * J _ ℤ)) = -(J _ ℝ * (matrixMatrixDef_80 A)ᵀ * J _ ℝ) := fun A => by
    rw [← IsCardProdExistsPred12, show (matrixMatrixDef_80 A)ᵀ = matrixMatrixDef_80 Aᵀ from rfl, ← matrix_eq_lem_2440, ← matrix_eq_lem_2440]
    exact Matrix.map_neg _ (by simp) _
  have linear_recurrence_eq_lem_486 : ∀ A : AbelianHeightsNs14 g ℤ, combinatoricsGraphDef_32 A ∈ matrixDef_710 τ → combinatoricsGraphDef_32 (-(J _ ℤ * Aᵀ * J _ ℤ)) ∈ matrixDef_710 τ := fun A (h : _ = _) => by
    have := congrArg transpose h
    rw [core_arithmetic_eq_lem_9436, transpose_mul, transpose_mul] at this
    change _ = _
    rw [core_arithmetic_eq_lem_9436, ad]
    have h_eq_hyp_8928 : J (Fin g) ℝ * (artinGaloisDef_132 τ)ᵀ + artinGaloisDef_132 τ * J (Fin g) ℝ = 0 := by
      linear_combination (norm := noncomm_ring) J (Fin g) ℝ * (artinGaloisDef_132 τ)ᵀ * combinatoricsGraphDef_306 + combinatoricsGraphDef_306 * artinGaloisDef_132 τ * J (Fin g) ℝ -
        J (Fin g) ℝ * mvpolyPolyDef_950 * J (Fin g) ℝ
    linear_combination (norm := noncomm_ring) J (Fin g) ℝ * (matrixMatrixDef_80 A)ᵀ * mvpolyPolyDef_950 - h_eq_hyp_8928 * (matrixMatrixDef_80 A)ᵀ * J (Fin g) ℝ -
      J (Fin g) ℝ * this * J (Fin g) ℝ
  have linear_recurrence_eq_lem_500 : ∀ A : AbelianHeightsNs14 g ℤ, combinatoricsGraphDef_32 A ∈ matrixDef_710 τ → (matrixMatrixDef_250 τ)⁻¹ * (matrixMatrixDef_80 A)ᵀ * matrixMatrixDef_250 τ = matrixMatrixDef_80 (-(J _ ℤ * Aᵀ * J _ ℤ)) := fun A h => by
    have : _ = _ := linear_recurrence_eq_lem_486 A h
    rw [core_arithmetic_eq_lem_9436] at this
    rw [mul_assoc, ← nonsing_inv_mul_cancel_left _ (matrixMatrixDef_80 (-_)) core_arithmetic_eq_lem_9840.det_pos.ne'.isUnit, matrixMatrixDef_250, neg_mul, mul_assoc (J _ _), this, ad]
    congr 1
    linear_combination (norm := noncomm_ring) -combinatoricsGraphDef_306 * (matrixMatrixDef_80 A)ᵀ * J (Fin g) ℝ * artinGaloisDef_132 τ
  refine (witt_subspace_le_lem_560 _ _ (N + 1) {A | combinatoricsGraphDef_32 A ∈ matrixDef_710 τ ∧ matrixDef_582 A ≤ N} (witt_subspace_eq_lem_3180 τ r).1 (by positivity) (fun A hA => ?_) A ⟨a1, a2⟩
    (Submodule.subset_span ⟨_, ⟨linear_recurrence_eq_lem_486 A a1, le_of_eq_of_le ?_ a2⟩, (linear_recurrence_eq_lem_500 A a1).symm⟩) i j).trans ?_
  · rw [trace_mul_comm, ← mul_assoc, ← mul_assoc, linear_recurrence_eq_lem_500 A hA.1, ← matrix_eq_lem_2440, ← core_arithmetic_eq_lem_9436, T.matrix_linear_mem_lem_1104, matrix_linear_eq_lem_4956, neg_mul, trace_neg]
    exact_mod_cast Int.le_add_one hA.2
  · rw [matrixDef_582, matrixDef_582, trace_mul_comm]
    simp only [transpose_neg, transpose_mul, J_transpose, transpose_transpose, mul_neg, neg_mul, neg_neg, mul_assoc, J_squared,
      ← mul_assoc (J (Fin g) ℤ) (J _ _), one_mul, mul_one]
  · push_cast
    exact mul_le_mul_of_nonneg_right (Nat.le_ceil C) (by positivity)

theorem abel (hV : ∀ k l, V k * V l = V l * V k) (h : artinGaloisDef_132 τ ∈ Submodule.span ℝ (Set.range fun k => matrixMatrixDef_80 (V k))) :
    ∃ 𝔞 : Lie g, 𝔞.toSubmodule = Submodule.span ℚ (Set.range fun k => combinatoricsGraphDef_32 (V k)) ∧ artinGaloisDef_132 τ ∈ MatrixLinearNs2372.matrixLinearDef_666 𝔞 ∧
      ∀ A ∈ 𝔞, ∀ B ∈ 𝔞, A * B - B * A = 0 := by
  have k : ∀ A ∈ Submodule.span ℚ (Set.range fun k => combinatoricsGraphDef_32 (V k)), ∀ B ∈ Submodule.span ℚ (Set.range fun k => combinatoricsGraphDef_32 (V k)),
      A * B - B * A = 0 := fun A hA B hB => sub_eq_zero.2 (Commute.span_left (by
    rintro _ ⟨k, rfl⟩
    exact Commute.span_right (by rintro _ ⟨l, rfl⟩; exact (T.matrix_eq_lem_772 _ _).symm.trans ((congrArg combinatoricsGraphDef_32 (hV k l)).trans
      (T.matrix_eq_lem_772 _ _))) B hB) A hA).eq
  refine ⟨⟨_, fun {A B} hA hB => Set.mem_of_eq_of_mem (k A hA B hB) (Submodule.zero_mem _)⟩, rfl, Submodule.span_le.2 ?_ h, k⟩
  rintro _ ⟨k, rfl⟩
  exact Set.mem_of_eq_of_mem (core_arithmetic_eq_lem_9436 (V k)).symm (matrix_linear_iff_lem_1258 (Submodule.subset_span ⟨k, rfl⟩))

theorem core_arithmetic_le_lem_4242 (base : MatrixLinearNs2372.IsConvexMeasureEqPred2) (g : ℕ) {c : ℝ} (hc : 0 < c) : ∃ κ : ℕ, ∀ (τ : ArtinGaloisNs1088 g) m (V : Fin m → AbelianHeightsNs14 g ℤ) (N : ℕ), CombinatoricsGraphNs10 c τ →
    (∀ k, combinatoricsGraphDef_32 (V k) ∈ matrixDef_710 τ ∧ matrixDef_582 (V k) ≤ N) → (∀ k l, V k * V l = V l * V k) →
    artinGaloisDef_132 τ ∈ Submodule.span ℝ (Set.range fun k => matrixMatrixDef_80 (V k)) → ∃ N', CoreArithmeticNs2664 τ N' ∧ (N' : ℝ) ≤ (N + 2) ^ κ := by
  obtain ⟨C, en⟩ := artinGaloisDef_934 g hc
  obtain ⟨b, Z⟩ := MatrixLinearNs790.Z.matrix_linear_ne_zero_lem_38 MatrixLinearNs790.matrixDef_4 MatrixLinearNs790.Z.matrix_linear_mem_lem_1776 (artinGaloisDef_1040 g)
  obtain ⟨κ, H⟩ := artin_galois_eq_lem_4184 matrix_linear_eq_lem_1458 (matrix_linear_eq_lem_11138 matrix_linear_eq_lem_7998 artin_galois_eq_lem_5302 matrix_linear_eq_lem_1458 tensor_liouville_eq_lem_446 core_arithmetic_eq_lem_17102 combinatorics_graph_eq_lem_1990 matrix_linear_eq_lem_1390) MatrixLinearNs790.Z.matrix_linear_mem_lem_1776 g c hc
  refine ⟨((C + 1 + b + 2) * b + 2) * κ, fun τ m V N r h1 h2 h3 => ?_⟩
  obtain ⟨𝔞, a1, a2, a3⟩ := abel h2 h3
  obtain ⟨𝔰, s1, s2⟩ := (abs_mem_lem_390 g).2.1
  have ad : ConvexMeasureNs1540 (𝔞 ⊓ 𝔰) τ := ⟨r.1, fun A hA => (s1 A).1 hA.2, (submodule_eq_lem_226 abs_mem_lem_390 _ _).ge ⟨a2, (s2 _).2 ((matrix_linear_eq_lem_7998 g).1 τ r.1).2.1⟩⟩
  have MatrixLinearNs996 : (0 : ℝ) ≤ N := N.cast_nonneg
  have core_arithmetic_le_lem_5742 : (2 : ℝ) ≤ N + 2 := by linarith
  have x1 := one_le_two.trans core_arithmetic_le_lem_5742
  have t2 : MatrixLinearNs790.ConvexMeasurePermNs (matrix_linear_le_lem_32 𝔰) ((N + 2) ^ b) := by
    convert (Z N MatrixLinearNs996).2.1 _ (abs_lt_lem_182 matrix_linear_eq_lem_7998 base (convexMeasureDef_34 matrix_linear_eq_lem_7998) g).1 using 1
    refine Set.ext fun A => (s1 A).trans ?_
    change _ ↔ Aᵀ * combinatoricsGraphDef_32 _ + combinatoricsGraphDef_32 _ * A = 0
    rw [← zero_sub, matrix_linear_eq_lem_9496, T.abs_lt_lem_476, show combinatoricsGraphDef_32 (0 : AbelianHeightsNs14 g ℤ) = 0 from Matrix.map_zero _ Int.cast_zero,
      zero_sub, mul_neg, neg_mul, ← neg_add, neg_eq_zero, PolynomialRingsNs660]
  obtain ⟨N', mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := (H _ τ ((matrix_linear_eq_lem_10910 g τ).2.1 _ ad).1).2 _ (by positivity) ((Z ((N + 2) ^ (C + 1 + b)) (by positivity)).2.2
    𝔞.toSubmodule 𝔰.toSubmodule (fun A hA => Submodule.span_mono (by
      rintro _ ⟨k, rfl⟩
      refine ⟨a1.ge (Submodule.subset_span ⟨k, rfl⟩), V k, rfl, fun i j => (en τ _ N r (h1 k).1 (h1 k).2 i j).trans
        (le_trans ?_ ((witt_subspace_eq_of_mvpoly_poly_lem C 1 core_arithmetic_le_lem_5742).trans (pow_le_pow_right₀ x1 (Nat.le_add_right _ _))))⟩
      push_cast
      exact mul_le_mul_of_nonneg_left (by linarith) C.cast_nonneg) (a1.le hA))
    ((Z _ (by positivity)).1 _ _ (pow_le_pow_right₀ x1 (Nat.le_add_left _ _)) t2)).2.1
  exact ⟨N', ⟨_, ⟨ad, fun A hA B hB => (a3 A hA.1 B hB.1).symm ▸ zero_mem _⟩, mvpoly_poly_eq_lem_1986⟩,
    polynomial_rings_eq_lem_4406.trans (T.up core_arithmetic_le_lem_5742 (by positivity) (T.up core_arithmetic_le_lem_5742 (by positivity) le_rfl b) κ)⟩

theorem artin_galois_eq_lem_9278 (base : MatrixLinearNs2372.IsConvexMeasureEqPred2) (matrix_linear_exists_lem_470 : MatrixLinearNs2372.IsArtinGaloisExistsPred504) (g1 : IsArtinGaloisExistsPred268) (ht : MatrixLinearNs1854.ComplexAnalyticNs108) : IsSubmoduleExistsPred60 := fun g => by
  obtain ⟨c, hc, matrix_linear_exists_lem_470⟩ := matrix_linear_exists_lem_470 g
  obtain ⟨M₀, m0, bs⟩ := base g c hc
  obtain ⟨M₁, m1, ht⟩ := ht g
  obtain ⟨M₂, log_sum_prod_exists_lem, g1⟩ := g1 g
  obtain ⟨C, en⟩ := artinGaloisDef_934 g hc
  obtain ⟨κ, cs⟩ := core_arithmetic_le_lem_4242 base g hc
  refine ⟨M₀ * M₁, by positivity, fun M hM hd => ?_⟩
  obtain ⟨-, 𝒯, b⟩ := bs M hM (dvd_of_mul_right_dvd hd)
  obtain ⟨c₁, ht⟩ := ht M hM (dvd_of_mul_left_dvd hd)
  obtain ⟨C', matrix_linear_lt_lem_352⟩ := matrix_linear_lt_lem_352 abelian_heights_eq_lem_1568 (abs_lt_lem_182 matrix_linear_eq_lem_7998 base (convexMeasureDef_34 matrix_linear_eq_lem_7998)) (MatrixLinearNs790.linear_recurrence_eq_lem_6 MatrixLinearNs790.polynomial_rings_eq_lem_3572) g M c 𝒯 b hM
  have core_arithmetic_eq_of_matrix_lem_184 : IsIntegral ℚ _ := ((artin_galois_eq_lem_1596 hM).isIntegral (by positivity)).tower_top
  have := adjoin.finiteDimensional core_arithmetic_eq_of_matrix_lem_184
  refine ⟨(Module.finrank ℚ ℚ⟮ex (1 / (8 * M ^ 2))⟯ * C' * 3 + ((2 * C + 1 + 1) * (g + g) ^ 4 + κ) + 2) * c₁,
    fun τ hτ N U hU hs => ?_⟩
  obtain ⟨f, f1, f2, -⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ ((fun A : AbelianHeightsNs14 g ℤ => A.map (Int.cast : ℤ → ℝ)) '' U)
  choose V v1 v2 using f1
  have hm := (Submodule.span ℝ ((fun A : AbelianHeightsNs14 g ℤ => A.map (Int.cast : ℤ → ℝ)) '' U)).finrank_le
  rw [← f2, ← funext v2] at hs
  clear v2 f2 f
  generalize Module.finrank ℝ (Submodule.span ℝ ((fun A : AbelianHeightsNs14 g ℤ => A.map (Int.cast : ℤ → ℝ)) '' U)) = m at hm V v1 hs
  have p : MatrixLinearNs1132 N τ V := ⟨hτ, fun k => ⟨show _ = _ from core_arithmetic_eq_lem_9436 (V k) ▸ (hU _ (v1 k)).2.1, (hU _ (v1 k)).2.2⟩, fun A hA =>
    (Commute.span_left (by
      rintro _ ⟨k, rfl⟩
      rw [core_arithmetic_eq_lem_9436]
      exact (matrix_eq_lem_2440 _ _).symm.trans ((congrArg matrixMatrixDef_80 (hA k).symm).trans (matrix_eq_lem_2440 _ _))) _ hs).eq⟩
  have polynomialRingsDef_562 : ∀ k l, V k * V l = V l * V k := fun k l => (hU _ (v1 k)).1 _ (v1 l)
  obtain ⟨S, s1, s2⟩ := T.count_2 (ι := Fin m × artinGaloisDef_1040 g × artinGaloisDef_1040 g) (C * (N + 1))
    (fun d (σ : ArtinGaloisNs1088 g) => MatrixLinearNs1132 N σ fun k => Matrix.of fun i j => d (k, i, j)) fun d p q hp hq => hq.cont_eq_zero_lem hp
  obtain ⟨k₁, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := matrix_linear_lt_lem_352 τ _ S this (mem_adjoin_simple_self _ _) fun σ _ => by
    obtain ⟨τ', u, mk, -⟩ := g1 M₂ log_sum_prod_exists_lem dvd_rfl σ τ hτ
    obtain ⟨γ, r⟩ := matrix_linear_exists_lem_470 τ' mk.tgt
    obtain ⟨u', -, core_arithmetic_iff_lem_206⟩ := (CoreArithmeticNs4000.core_arithmetic_eq_lem_11216 matrix_linear_eq_lem_7998 g σ τ τ' u mk).1
    obtain ⟨V', p'⟩ := p.mvpoly_poly_eq_lem_4 mk.tgt core_arithmetic_iff_lem_206 (fun n hn => (mk.mul n hn).imp fun _ h => h.2) fun φ => T.core_arithmetic_eq_of_matrix_zmod_lem (CoreArithmeticNs4000.core_arithmetic_eq_lem_11216 matrix_linear_eq_lem_7998) mk
    obtain ⟨V'', p''⟩ := p'.mvpoly_poly_eq_lem_4 r.1 (fun n _ => (artin_galois_prop_lem_84 γ n).1) (fun n _ => ⟨1, (artin_galois_prop_lem_84 γ n).2.1⟩) fun φ h =>
      ⟨_, val_lt_lem_128 γ mk.tgt h, fun n _ => (artin_galois_prop_lem_84 γ n).2.2 φ⟩
    exact ⟨τ', u, γ, mk, s2 (fun q => V'' q.1 q.2.1 q.2.2) _ (fun q => en _ _ N r (p''.en _).1 (p''.en _).2 _ _) p''⟩
  obtain ⟨γ, r⟩ := matrix_linear_exists_lem_470 τ hτ
  obtain ⟨N', n1, polynomial_rings_not_lem_24⟩ := cs _ m (fun k => γ.1 * V k * γ⁻¹.1) N r (fun k => ⟨val_lt_lem_128 γ hτ (p.en k).1, le_of_eq_of_le (by
      rw [matrix_linear_eq_lem_9482, matrix_linear_eq_lem_9482, zmod_eq_lem_1162 fun n _ => zmod_eq_lem_180 (artin_galois_prop_lem_84 γ n).2.1 (artin_galois_prop_lem_84 γ n).1 ((artin_galois_prop_lem_84 γ n).2.2 _) ((artin_galois_prop_lem_84 γ n).2.2 _)]) (p.en k).2⟩)
    (fun k l => by
      linear_combination (norm := noncomm_ring) γ.1 * (V k * T.core_arithmetic_eq_lem_44 γ * V l - V l * T.core_arithmetic_eq_lem_44 γ * V k + polynomialRingsDef_562 k l) * γ⁻¹.1) (by
      rw [T.matrix_linear_eq_lem_13876 abelian_heights_eq_lem_1568 γ hτ]
      refine Submodule.mem_comap (f := LinearMap.mulRight ℝ (matrixMatrixDef_80 γ⁻¹.1) ∘ₗ LinearMap.mulLeft ℝ (matrixMatrixDef_80 γ.1)).1
        (Submodule.span_le.2 ?_ hs)
      rintro _ ⟨k, rfl⟩
      exact Submodule.subset_span ⟨k, (matrix_eq_lem_2440 _ _).trans (congrArg (· * _) (matrix_eq_lem_2440 _ _))⟩)
  replace n1 := (artin_galois_eq_lem_10278 abelian_heights_eq_lem_1568 det_eq_lem_296 g γ⁻¹ _).1 _ n1
  obtain ⟨l1, sqrtNormIntegralDef, core_arithmetic_le_lem_1308, core_arithmetic_le_lem_2090⟩ := abelian_heights_eq_lem_1568 g
  rw [l1, l1, ← ((core_arithmetic_le_lem_2090 _ (sqrtNormIntegralDef γ).1).2 τ hτ).2.2 _ (sqrtNormIntegralDef γ⁻¹).1, ← T.matrix_eq_lem_772, T.core_arithmetic_eq_lem_44, matrix_eq_lem_1702, (core_arithmetic_le_lem_1308 τ).1] at n1
  obtain ⟨-, s, s0, hs⟩ | ⟨𝔫, X, x0, x1, core_arithmetic_le_lem_5742, -⟩ := ht τ k₁ N' linear_recurrence_eq_lem_486 n1
  · refine ⟨Function.ne_iff.2 (combinatorics_graph_exists_lem_356 b hτ), s, s0, fun i => W.MatrixLinearNs852.mono (hs i).2 ?_⟩
    have MatrixLinearNs996 : (0 : ℝ) ≤ N := N.cast_nonneg
    have core_arithmetic_le_lem_5742 : (2 : ℝ) ≤ N + 2 := by linarith
    have matrixLinearDef_900 : 0 ≤ Real.log (3 * N') := by exact_mod_cast Real.log_natCast_nonneg (3 * N')
    refine T.up core_arithmetic_le_lem_5742 (by positivity) (le_trans ?_ (witt_subspace_eq_of_mvpoly_poly_lem _ _ core_arithmetic_le_lem_5742)) _
    have core_arithmetic_le_lem_1694 : (S.card : ℝ) ≤ (N + 2) ^ ((2 * C + 1 + 1) * (g + g) ^ 4) := by
      have : S.card ≤ ((2 * C + 1) * (N + 2) ^ 1) ^ (g + g) ^ 4 := s1.trans ((Nat.pow_le_pow_left (by nlinarith) _).trans
        (Nat.pow_le_pow_right (by positivity) (by
          simp only [Module.finrank_matrix, Module.finrank_self, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin] at hm ⊢
          nlinarith [Nat.mul_le_mul_right ((g + g) * (g + g)) hm])))
      rw [pow_mul]
      exact le_trans (by exact_mod_cast this) (pow_le_pow_left₀ (by positivity) (witt_subspace_eq_of_mvpoly_poly_lem (2 * C + 1) 1 core_arithmetic_le_lem_5742) _)
    have y2 : Real.log (3 * N') ≤ 3 * (N + 2) ^ κ := (Real.log_le_self (by positivity)).trans (by linarith)
    refine (mul_le_mul (Nat.cast_le.2 linear_recurrence_eq_lem_500) y2 matrixLinearDef_900 (by positivity)).trans ?_
    rw [pow_add]
    push_cast
    refine le_of_le_of_eq (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left core_arithmetic_le_lem_1694 C'.cast_nonneg)
      (Nat.cast_nonneg _)) (by positivity)) (by ring)
  · obtain ⟨𝔞, -, a2, a3⟩ := abel polynomialRingsDef_562 hs
    have le := core_arithmetic_le_lem_5742.trans (((abs_mem_lem_390 g).2.2.2.2 τ hτ).2 𝔞 a2)
    refine absurd (eq_bot_iff.2 fun A hA => Submodule.span_le (p := ⊥).2 ?_ (x1 hA)) x0
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact a3 x (le hx) y (le hy)

end PureShimura.CoreArithmeticNs3740.T
