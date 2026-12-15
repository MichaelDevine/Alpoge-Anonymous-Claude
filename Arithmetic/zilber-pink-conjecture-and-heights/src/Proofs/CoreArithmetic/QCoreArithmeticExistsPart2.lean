import Proofs.CoreArithmetic.CoreArithmeticNs2366MvpolyPolyAbs
import Proofs.MatrixLinear.NMatrixLinearNs1998
import Proofs.MatrixLinear.ECoreArithmeticEq

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds.Q
open Matrix PureShimura MixedShimura MixedShimura.ProjectiveVarieties AddSubgroup
def IsCoreArithmeticExistsPred150 (F : ℕ → ℕ) : Prop := IsPolynomialRingsEqPred1054 fun _ D μ₀ g r B 𝔲 e => ∀ R N, IsMatrixExistsPred86 e R → 0 < N → N ≤ R → ∃ e' : CoreArithmeticNs40 D μ₀ r B 𝔲, IsMatrixExistsPred86 e' (F R) ∧
  ∀ M Λ, ArtinGaloisNs298.ConvexMeasureSitesNs 9 g M → (F R).factorial ∣ M → e'.IsComplexAnalyticIffPred M Λ → ∀ γ ∈ Λ, ∀ i j, (N : ℤ) ∣ (γ.1 - 1) i j
namespace CoreArithmeticNs2366
open MatrixLinearNs2372 (artinGaloisDef_1040 AbelianHeightsNs14 IsMultiplicativeSpectrumPoint combinatoricsGraphDef_32)
open OptimalSubvarieties (matrix_linear_eq_lem_9940 low MatrixLinearNs1276)
open CoreArithmeticNs1418 (ContainsSpecialLinear E Le)
variable {g r : ℕ}

section
variable {β : IsMultiplicativeSpectrumPoint (g + r)} (p : MatrixLinearNs1276 β)
include p
theorem core_arithmetic_eq_lem_19368 (j : Fin r) (a) : β.1 a (matrix_linear_eq_lem_9940 g r (.inr (.inl j))) = (1 : AbelianHeightsNs14 (g + r) ℤ) a (matrix_linear_eq_lem_9940 g r (.inr (.inl j))) := by
  have q := p j
  rw [low, mulVec_single_one] at q
  exact (congrFun q a).trans ((Pi.single_apply _ _ _).trans Matrix.one_apply.symm)
theorem core_arithmetic_eq_lem_17068 (j : Fin r) (b) : β.1 (matrix_linear_eq_lem_9940 g r (.inr (.inr j))) b = (1 : AbelianHeightsNs14 (g + r) ℤ) (matrix_linear_eq_lem_9940 g r (.inr (.inr j))) b := by
  have q := congrArg (low ℤ g j ᵥ* ·) (SymplecticGroup.mem_iff'.1 β.2)
  have u : low ℤ g j ᵥ* J (Fin (g + r)) ℤ = -Pi.single (.inr (Fin.natAdd g j)) 1 := by
    rw [low, single_one_vecMul]
    ext (i | i) <;> simp [J, Matrix.one_apply, Pi.single_apply, eq_comm]
  simp only [← vecMul_vecMul, vecMul_transpose] at q
  rw [p j, u, neg_vecMul, neg_inj, single_one_vecMul] at q
  exact (congrFun q b).trans ((Pi.single_apply _ _ _).trans ((if_congr eq_comm rfl rfl).trans Matrix.one_apply.symm))
theorem polynomial_rings_eq_lem_78 {c : ℕ} (h : (c : ℚ) ≠ 0) {ε : ℤ} (o : Fin r → ε = 1) (u : ∀ i j, (c : ℤ) ∣ (OptimalSubvarieties.artin_galois_mem_lem_1100 β.1 - ε • (1 : AbelianHeightsNs14 g ℤ)) i j) :
    ArtinGaloisNs846 c (val_lt_lem_128 (c : ℚ) (combinatoricsGraphDef_32 β.1) - (ε : ℚ) • (1 : AbelianHeightsNs14 (g + r) ℚ)) := fun a b => by
  rw [Matrix.sub_apply, core_arithmetic_eq_lem_24244 h, Matrix.smul_apply, smul_eq_mul, combinatoricsGraphDef_32, map_apply]
  have : (ε = 1 ∧ β.1 a b = (1 : AbelianHeightsNs14 (g + r) ℤ) a b) ∨ (∃ k : ℕ, ω g r a - ω g r b = (k + 1 : ℕ)) ∨
      ∃ i j, a = matrix_linear_eq_lem_9940 g r (.inl i) ∧ b = matrix_linear_eq_lem_9940 g r (.inl j) := by
    obtain ⟨a | a | a, rfl⟩ := (matrix_linear_eq_lem_9940 g r).surjective a <;> obtain ⟨b | b | b, rfl⟩ := (matrix_linear_eq_lem_9940 g r).surjective b
    exacts [.inr (.inr ⟨a, b, rfl, rfl⟩), .inl ⟨o b, core_arithmetic_eq_lem_19368 p b _⟩, .inr (.inl ⟨0, by rw [abs_eq_zero_lem_310, core_arithmetic_eq_lem_10590]; rfl⟩),
      .inr (.inl ⟨0, by rw [core_arithmetic_eq_lem_11754, abs_eq_zero_lem_310]; rfl⟩), .inl ⟨o b, core_arithmetic_eq_lem_19368 p b _⟩, .inr (.inl ⟨1, by rw [core_arithmetic_eq_lem_11754, core_arithmetic_eq_lem_10590]; rfl⟩),
      .inl ⟨o a, core_arithmetic_eq_lem_17068 p a _⟩, .inl ⟨o a, core_arithmetic_eq_lem_17068 p a _⟩, .inl ⟨o a, core_arithmetic_eq_lem_17068 p a _⟩]
  obtain ⟨e, q⟩ | ⟨k, q⟩ | ⟨i, j, rfl, rfl⟩ := this
  · rw [e, q]
    by_cases i : a = b
    · subst i
      rw [sub_self, zpow_zero, one_apply_eq, one_apply_eq, Int.cast_one, sub_self]
      exact zero_mem _
    · rw [one_apply_ne i, one_apply_ne i, Int.cast_zero, mul_zero, mul_zero, sub_self]
      exact zero_mem _
  · rw [q, zpow_natCast, one_apply_ne fun i => by rw [i, sub_self] at q; omega]
    exact ⟨c ^ k * β.1 a b, by simp only [zsmul_eq_mul]; push_cast; ring⟩
  · obtain ⟨k, q⟩ := u i j
    have f : ∀ i, Sum.map (Fin.castAdd r) (Fin.castAdd r) i = matrix_linear_eq_lem_9940 g r (.inl i) := by rintro (i | i) <;> rfl
    rw [Matrix.sub_apply, OptimalSubvarieties.artin_galois_mem_lem_1100, submatrix_apply, f, f, Matrix.smul_apply, smul_eq_mul] at q
    refine ⟨k, ?_⟩
    rw [abs_eq_zero_lem_310, abs_eq_zero_lem_310, sub_eq_iff_eq_add.1 q]
    by_cases e : i = j <;> simp [Matrix.one_apply, e, mul_comm]
end
theorem den {b : ℕ} {q : ℚ} (h : PureShimuraBounds.AbelianHeightsNs252 b q) : q ∈ zmultiples (b.factorial : ℚ)⁻¹ := by
  obtain ⟨k, e⟩ := Nat.dvd_factorial q.den_pos h.2
  have : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul (e ▸ b.factorial_ne_zero))
  refine ⟨q.num * k, ?_⟩
  simp only [zsmul_eq_mul, e]
  push_cast
  rw [← Rat.mul_den_eq_num]
  field_simp
theorem IsAbsMvpolyPolyEqZeroPred {b : ℕ} {q : ℚ} (h : PureShimuraBounds.AbelianHeightsNs252 b q) (a) : PureShimuraBounds.AbelianHeightsNs252 b (q ^ ω g r a) := by
  obtain ⟨a | a | a, rfl⟩ := (matrix_linear_eq_lem_9940 g r).surjective a
  · rw [abs_eq_zero_lem_310, zpow_zero]
    exact PureShimuraBounds.B.artin_galois_le_lem_3564 (B := 1) ⟨by simp, by simp⟩ (q.den_pos.trans_le h.2)
  · rwa [core_arithmetic_eq_lem_11754, zpow_one]
  · rw [core_arithmetic_eq_lem_10590, _root_.zpow_neg_one]
    exact PureShimuraBounds.B.ArtinGaloisNs1354.log_height_eq_lem_14 h

variable {n : ℕ} {D : SchemesCurvesNs262 n} {μ₀ : IsPolynomialRingsEqPred490 n ℂ} {B : CoreArithmeticNs3622 g} {𝔲 : OptimalSubvarieties.Sub r} (e : CoreArithmeticNs40 D μ₀ r B 𝔲)
def Φ : Matrix (artinGaloisDef_1040 (g + r) × artinGaloisDef_1040 (g + r) ⊕ Fin B.D.n) (Fin n) ℚ := fromRows (of fun p k => e.ρ (Pi.single k 1) p.1 p.2) e.α
theorem absDef_232 (X : CoreArithmeticNs1920 n ℚ) (k a b) : (Φ e * X) (.inl (a, b)) k = e.ρ (X *ᵥ Pi.single k 1) a b := by
  rw [mulVec_single_one, pi_eq_sum_univ' (X.col k), map_sum, Matrix.sum_apply, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul]; exact mul_comm _ _
theorem lin_indep_eq_of_matrix_lem {C : Matrix (Fin n) (artinGaloisDef_1040 (g + r) × artinGaloisDef_1040 (g + r) ⊕ Fin B.D.n) ℚ} (h : Φ e * C * Φ e = Φ e) : C * Φ e = 1 := by
  rw [Matrix.mul_assoc] at h
  replace h := h.trans (Matrix.mul_one _).symm
  ext i k
  have := ProjectiveVarieties.inj e (x := (C * Φ e) *ᵥ Pi.single k 1) (y := (1 : CoreArithmeticNs1920 n ℚ) *ᵥ Pi.single k 1) (Matrix.ext fun a b => by rw [← absDef_232, ← absDef_232, h]) (by
    rw [mulVec_mulVec, mulVec_mulVec, show e.α * (C * Φ e) = e.α * (1 : CoreArithmeticNs1920 n ℚ) from Matrix.ext fun a => congrFun (congrFun h (.inr a))])
  rw [mulVec_single_one, mulVec_single_one] at this
  exact congrFun this i
theorem matrix_linear_prop_of_matrix_lem {c d : ℚ} {G : CoreArithmeticNs1920 n ℚ} {β : AbelianHeightsNs14 (g + r) ℚ} {δ : CoreArithmeticNs1920 B.D.n ℚ} {ε : ℤ} (s : ArtinGaloisNs846 d (Φ e)) (i : ArtinGaloisNs846 1 G) (u : (ε : ℚ) * ε = 1)
    (y : ArtinGaloisNs846 c (β - (ε : ℚ) • (1 : AbelianHeightsNs14 (g + r) ℚ)))
    (z : ArtinGaloisNs846 c (δ - 1)) (h : ProjectiveVarieties.MatrixLinearNs100 e β δ G) : ArtinGaloisNs846 (c * d) (Φ e * (G - 1)) := by
  rintro (⟨a, b⟩ | a) k
  · have v : ∀ X : CoreArithmeticNs1920 n ℚ, ArtinGaloisNs846 1 X → ArtinGaloisNs846 d (e.ρ (X *ᵥ Pi.single k 1)) := fun X x a b => by rw [← absDef_232]; exact s.artin_galois_iff_lem_86 x _ _
    have := zsmul_mem ((y.mul (v 1 matrix_linear_le_lem_66)).core_arithmetic_prop_lem_12 (((v G i).mul y).mono 1 (by rw [Int.cast_one,       one_mul, mul_comm])) a b) ε
    rw [one_mulVec, sub_mul, mul_sub, h.2, sub_sub_sub_cancel_left, mul_smul_comm, smul_mul_assoc,       mul_one, one_mul, ← smul_sub,
      Matrix.smul_apply, zsmul_eq_mul, smul_eq_mul, ← mul_assoc, u, one_mul] at this
    rwa [absDef_232, sub_mulVec, one_mulVec, map_sub]
  · have := z.mul (show ArtinGaloisNs846 d e.α from fun a => s (.inr a)) a k
    rwa [show (δ - 1) * e.α = e.α * (G - 1) by rw [Matrix.sub_mul, Matrix.mul_sub, h.1, Matrix.one_mul, Matrix.mul_one]] at this

theorem val_le_lem_22 (a : CoreArithmeticStruct268) (x : CoreArithmeticStruct38) (norm_le_lem_130 : PureShimuraBounds.K.IsNormAbsNeZeroPred) (go : OptimalSubvarieties.IsMatrixExistsPred246 9) (F : ℕ → ℕ) (f : PureShimuraBounds.PolynomialRingsNs712 F) : IsCoreArithmeticExistsPred150 F := by
  intro n D μ₀ _ g r B 𝔲 e R N s MatrixLinearNs996 IsSqrtPrimeLePred
  obtain ⟨⟨nR, -⟩, matrixDef_32, ⟨⟨b, ⟨h_step_hyp_61794, -⟩, -⟩, -⟩, sα, h_eq_hyp_4360, -⟩ := id s
  have l : E 4 (E 1 R) ≤ F R := (CoreArithmeticNs1418.abs_le_lem_1444 4 1 R).trans_le (core_arithmetic_le_lem_354 (m := 0) f b le_rfl)
  replace b : ContainsSpecialLinear R := b
  have abs_lt_lem_418 := Fact.mk (b.E 1)
  have : ProjectiveVarieties.N.MatrixLinearNs1998 (E 1 R) (Fin n) := ⟨(Fintype.card_fin n).trans_le (nR.trans (CoreArithmeticNs1418.core_arithmetic_le_lem_4468 1 R))⟩
  have : ProjectiveVarieties.N.MatrixLinearNs1998 (E 1 R) (artinGaloisDef_1040 (g + r) × artinGaloisDef_1040 (g + r) ⊕ Fin B.D.n) := ⟨by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    exact CoreArithmeticNs1418.matrix_linear_prop_of_surj_lem_4 b (.add (.mul (.add (.coreArithmeticDef_56 matrixDef_32) (.coreArithmeticDef_56 matrixDef_32)) (.add (.coreArithmeticDef_56 matrixDef_32) (.coreArithmeticDef_56 matrixDef_32))) (.coreArithmeticDef_56 h_step_hyp_61794))⟩
  have h_mvpoly_poly_hyp_56 : ∀ ν, ProjectiveVarieties.N.MatrixLinearNs466 ν (E 1 R) (Φ e) := fun ν => .polynomial_rings_eq_lem_4394 (fun p k => CoreArithmeticNs2842.matrix_linear_eq_of_matrix_lem_1238 norm_le_lem_130 (h_eq_hyp_4360 k) ν p.1 p.2) (CoreArithmeticNs2842.matrix_linear_eq_of_matrix_lem_1238 norm_le_lem_130 sα ν)
  obtain ⟨C, hC, IsCoreArithmeticEqPred2394⟩ := (h_mvpoly_poly_hyp_56 0).cont_eq_lem_10
  have hd : (E 1 (E 1 R)).factorial ≤ E 2 (E 1 R) := CoreArithmeticNs1418.matrix_linear_eq_lem_192 abs_lt_lem_418.1 (Le.core_arithmetic_eq_lem_178 (.coreArithmeticDef_56 le_rfl))
  have d0 := (E 1 (E 1 R)).factorial_pos
  have h_step_hyp_48884 : ArtinGaloisNs846 ((E 1 (E 1 R)).factorial : ℚ)⁻¹ (Φ e) := fun p k => den (h_mvpoly_poly_hyp_56 1 p k)
  have iC : ArtinGaloisNs846 ((E 1 (E 1 R)).factorial : ℚ)⁻¹ C := fun p k => den (IsCoreArithmeticEqPred2394 p k)
  generalize (E 1 (E 1 R)).factorial = d at hd d0 h_step_hyp_48884 iC
  have hc : N * d * d ≤ E 3 (E 1 R) := CoreArithmeticNs1418.matrix_linear_eq_lem_192 abs_lt_lem_418.1 (.mul (.mul (.coreArithmeticDef_56 (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 2 (IsSqrtPrimeLePred.trans (CoreArithmeticNs1418.core_arithmetic_le_lem_4468 1 R)))) (.coreArithmeticDef_56 hd)) (.coreArithmeticDef_56 hd))
  have c0 : 0 < N * d * d := by positivity
  have ce : (d : ℚ)⁻¹ * ((N * d * d : ℕ) * (d : ℚ)⁻¹) = N := by
    have : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.2 d0.ne'
    push_cast
    field_simp
  generalize N * d * d = c at hc c0 ce
  have h : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.2 c0.ne'
  have h' := inv_ne_zero h
  have t : PureShimuraBounds.AbelianHeightsNs252 c (c : ℚ)⁻¹ := PureShimuraBounds.B.ArtinGaloisNs1354.log_height_eq_lem_14 ⟨by simp, (Rat.den_natCast c).trans_le c0⟩
  obtain ⟨s1, s2, witt_subspace_eq_lem_2272, witt_subspace_eq_lem_3180, -, core_arithmetic_eq_lem_5898⟩ := MixedShimuraBounds.E.submodule_le_lem_244 s (core_arithmetic_le_lem_4074 f R).le
  refine ⟨submodule_eq_lem_242 e h' (by rw [inv_inv]; exact Rat.den_natCast c), ⟨s1, s2, witt_subspace_eq_lem_2272, witt_subspace_eq_lem_3180, fun k p q => ?_, core_arithmetic_eq_lem_5898⟩, fun M Λ lv val_iff_lem_160 G γ m i j => ?_⟩
  · have := PureShimuraBounds.B.artin_galois_le_lem_3564 (PureShimuraBounds.B.combinatorics_graph_eq_lem_3564 (PureShimuraBounds.B.combinatorics_graph_eq_lem_3564 (IsAbsMvpolyPolyEqZeroPred t p) (CoreArithmeticNs2842.matrix_linear_eq_of_matrix_lem_1238 norm_le_lem_130 (h_eq_hyp_4360 k) 3 p q)) (IsAbsMvpolyPolyEqZeroPred (PureShimuraBounds.B.ArtinGaloisNs1354.log_height_eq_lem_14 t) q))
      ((CoreArithmeticNs1418.matrix_linear_eq_lem_192 abs_lt_lem_418.1 (.mul (.mul (.coreArithmeticDef_56 hc) (.coreArithmeticDef_56 le_rfl)) (.coreArithmeticDef_56 hc))).trans l)
    change PureShimuraBounds.PolynomialRingsNs410 _ (val_lt_lem_128 (c : ℚ)⁻¹ (e.ρ (Pi.single k 1)) p q)
    rw [core_arithmetic_eq_lem_9248, complexAnalyticDef_2, complexAnalyticDef_2, mul_diagonal, diagonal_mul]
    exact MixedShimuraBounds.E.poly_coeff_nat_deg_eq_lem this.1 this.2
  · obtain ⟨β, coreArithmeticDef_504, δ, mδ, r1, r2⟩ := G.2.1 γ m
    obtain ⟨κ, 𝒯, CoreArithmeticNs1002⟩ := go g M lv
    have coreArithmeticDef_2492 := a.b.val_fld_5832 g r M κ 𝒯 CoreArithmeticNs1002
    have matrixDef_390 : (c : ℤ) ∣ M := Int.natCast_dvd_natCast.2 ((Nat.dvd_factorial c0 ((hc.trans (CoreArithmeticNs1418.core_arithmetic_le_lem_5820 (by omega) _)).trans l)).trans val_iff_lem_160)
    have c2 : (c : ℤ) ∣ (2 * M : ℕ) := matrixDef_390.trans (Int.natCast_dvd_natCast.2 (dvd_mul_left M 2))
    obtain ⟨ε, u, o, w⟩ : ∃ ε : ℤ, (ε : ℚ) * ε = 1 ∧ (Fin r → ε = 1) ∧ ∀ i j, (c : ℤ) ∣ (OptimalSubvarieties.artin_galois_mem_lem_1100 β.1 - ε • (1 : AbelianHeightsNs14 g ℤ)) i j := by
      obtain w | ⟨abelianHeightsDef_526, w⟩ := (coreArithmeticDef_2492.polynomial_rings_prop_of_mvpoly_poly_lem_702 β coreArithmeticDef_504).1
      · exact ⟨1, by simp, fun _ => rfl, fun i j => by rw [one_smul]; exact c2.trans (w i j)⟩
      · exact ⟨-1, by simp, fun j => absurd j.2 (by omega), fun i j => by rw [neg_one_smul]; exact c2.trans (w i j)⟩
    obtain ⟨k, q⟩ := iC.mul (matrix_linear_prop_of_matrix_lem e h_step_hyp_48884 (polynomial_rings_eq_lem_6602 γ.1) u (polynomial_rings_eq_lem_78 ((coreArithmeticDef_2492.mem β).1 coreArithmeticDef_504).1 h o w)
      (matrix_linear_prop_of_matrix_lem_290 fun i j => matrixDef_390.trans ((((x.lv B.D M).1 δ).1 mδ).2 i j)) ⟨r1, fun y => by
        have : val_lt_lem_128 (c : ℚ)⁻¹⁻¹ (val_lt_lem_128 (c : ℚ)⁻¹ (e.ρ (γ.1.map Int.cast *ᵥ y)) * combinatoricsGraphDef_32 β.1) =
            val_lt_lem_128 (c : ℚ)⁻¹⁻¹ (combinatoricsGraphDef_32 β.1 * val_lt_lem_128 (c : ℚ)⁻¹ (e.ρ y)) := congrArg _ (r2 y)
        rwa [matrix_eq_lem_942 (inv_ne_zero h'), matrix_eq_lem_942 (inv_ne_zero h'), artin_galois_mem_lem_802 h', artin_galois_mem_lem_802 h', inv_inv] at this⟩) i j
    rw [← Matrix.mul_assoc, lin_indep_eq_of_matrix_lem e hC, Matrix.one_mul, ce] at q
    refine ⟨k, Int.cast_injective (α := ℚ) ?_⟩
    simp only [zsmul_eq_mul, Matrix.sub_apply, map_apply, Matrix.one_apply] at q ⊢
    push_cast
    rw [← q, mul_comm]
end CoreArithmeticNs2366
end MixedShimuraBounds.Q
