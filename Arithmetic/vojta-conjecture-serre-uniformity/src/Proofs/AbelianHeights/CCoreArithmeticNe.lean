module
public import Proofs.AbelianHeights.CConvexMeasure20
public import Proofs.CoreArithmetic.CoreArithmeticNs172CoreArithmetic714
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart26
public import Proofs.MatrixLinear.CorollariesMatrixLinearEqPart2
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart21
public import Proofs.PolynomialRings.CoreArithmeticNs172PolynomialRings430
public import Proofs.CoreArithmetic.CoreArithmeticNs172ZmodPrime32

@[expose] public section

open Corollaries UpperHalfPlane Matrix
open scoped MatrixGroups Classical

namespace AbelianHeightsNs304.C
variable {σ : ℂ ≃+* ℂ} {P Q P' Q' : MatrixLinearNs718} {X : MatrixLinearNs2774} {τ : ℍ}

theorem core_arithmetic_ne_zero_lem_16 (P : MatrixLinearNs718) : P.u ≠ 0 := fun h => discr_ne_zero_lem_16 P.τ (by rw [← P.matrix_linear_eq_lem_10600, h]; simp)

theorem artin_galois_eq_lem_82 (P : MatrixLinearNs718) : discrMatrixDef P.τ = P.c₄ ^ 3 := by
  rw [← core_arithmetic_prop_lem_458.2.2.2.1, zmodDef_170, ← P.matrix_linear_eq_lem_10600, MatrixLinearNs718.c₄, div_pow, ← pow_mul]

theorem abelian_heights_eq_lem_2104 (P : MatrixLinearNs718) : P.c₄ ^ 3 - P.c₆ ^ 2 = 1728 := by
  have := core_arithmetic_ne_zero_lem_16 P
  have h := P.matrix_linear_eq_lem_10600
  rw [abelianHeightsDef_74] at h
  rw [MatrixLinearNs718.c₄, MatrixLinearNs718.c₆]
  field_simp
  linear_combination -1728 * h

theorem matrix_linear_lt_lem_92 {a b : ℂ} (r : a ^ 3 - b ^ 2 = 1728) (h : discrMatrixDef τ = a ^ 3) :
    ∃ P : MatrixLinearNs718, P.τ = τ ∧ P.c₄ = a ∧ P.c₆ = b := by
  have D := discr_ne_zero_lem_16 τ
  rw [← core_arithmetic_prop_lem_458.2.2.2.1, zmodDef_170, div_eq_iff D] at h
  have h' : abelianHeightsDef_328 τ ^ 2 = b ^ 2 * abelianHeightsDef_74 τ := by
    linear_combination h + abelianHeightsDef_74 τ * r + 1728 * (show abelianHeightsDef_74 τ = _ from rfl : abelianHeightsDef_74 τ =
      (abelianHeightsDef_246 τ ^ 3 - abelianHeightsDef_328 τ ^ 2) / 1728)
  suffices ∃ u, abelianHeightsDef_246 τ = a * u ^ 2 ∧ abelianHeightsDef_328 τ = b * u ^ 3 by
    obtain ⟨u, e, e'⟩ := this
    have k : u ^ 6 = abelianHeightsDef_74 τ := by rw [abelianHeightsDef_74, e, e']; linear_combination -u ^ 6 / 1728 * r
    have := core_arithmetic_ne_zero_lem_16 ⟨τ, u, k⟩
    exact ⟨⟨τ, u, k⟩, rfl, (div_eq_iff (pow_ne_zero _ this)).2 e, (div_eq_iff (pow_ne_zero _ this)).2 e'⟩
  by_cases a0 : a = 0
  · have matrix_linear_eq_lem_4104 : b ≠ 0 := fun matrix_linear_eq_lem_4104 => by simp [a0, matrix_linear_eq_lem_4104] at r
    obtain ⟨u, e⟩ := IsAlgClosed.exists_pow_nat_eq (abelianHeightsDef_328 τ / b) three_pos
    exact ⟨u, by simpa [a0] using h,           by rw [e]; field_simp⟩
  obtain ⟨u, e⟩ := IsAlgClosed.exists_pow_nat_eq (abelianHeightsDef_246 τ / a) two_pos
  rw [eq_div_iff a0] at e
  have k : abelianHeightsDef_328 τ ^ 2 = (b * u ^ 3) ^ 2 := mul_left_cancel₀ (pow_ne_zero 3 a0) (by
    rw [← e] at h; linear_combination a ^ 3 * h' - b ^ 2 * h)
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 k with k | k
  · exact ⟨u, by linear_combination -e, k⟩
  · exact ⟨-u, by linear_combination -e, by linear_combination k⟩

theorem abelian_heights_eq_lem_3054 (h : σ (discrMatrixDef P.τ) = discrMatrixDef τ) : ∃ P' : MatrixLinearNs718, P'.τ = τ ∧ σ P.c₄ = P'.c₄ ∧ σ P.c₆ = P'.c₆ := by
  obtain ⟨P', a, b, c⟩ := matrix_linear_lt_lem_92 (a := σ P.c₄) (b := σ P.c₆) (τ := τ)
    (by rw [← map_pow, ← map_pow, ← map_sub, abelian_heights_eq_lem_2104, map_ofNat]) (by rw [← h, artin_galois_eq_lem_82, map_pow])
  exact ⟨P', a, b.symm, c.symm⟩

theorem abelian_heights_eq_lem_2716 (c : WithoutComplexMultiplication τ) {β : ℂ} (h_ne_zero_hyp_1158 : β ≠ 0) (h₂ : β ^ 4 * (abelianHeightsDef_192 τ).g₂ = (abelianHeightsDef_192 τ).g₂)
    (h₃ : β ^ 6 * (abelianHeightsDef_192 τ).g₃ = (abelianHeightsDef_192 τ).g₃) : ∃ k : ℤ, β = k := by
  obtain ⟨L, m, a, b, -⟩ := deriv_iff_lem_18 (abelianHeightsDef_192 τ) h_ne_zero_hyp_1158
  obtain ⟨X, h, e⟩ := abelian_heights_exists_lem_38 (τ := τ) h_ne_zero_hyp_1158 fun ω k =>
    (m ω).1 (by rwa [abelian_heights_eq_lem_48 (a.trans h₂) (b.trans h₃)])
  obtain ⟨k, rfl⟩ := c X h
  exact ⟨k, by simpa [IsConvexMeasureExistsPred2, smul_mulVec] using e ![1, 0]⟩

theorem coprime_ne_zero_lem_8 (c : WithoutComplexMultiplication P.τ) : P.c₄ ≠ 0 ∧ P.c₆ ≠ 0 := by
  have := core_arithmetic_ne_zero_lem_16 P
  constructor <;> intro h
  · have g : (abelianHeightsDef_192 P.τ).g₂ = 0 := by simpa [MatrixLinearNs718.c₄, abelianHeightsDef_246, this] using h
    obtain ⟨s, e⟩ := IsAlgClosed.exists_pow_nat_eq (-3 : ℂ) two_pos
    have w : ((1 + s) / 2) ^ 6 = 1 := by
      linear_combination (s ^ 4 + 6 * s ^ 3 + 12 * s ^ 2 + 2 * s - 21) / 64 * e
    obtain ⟨k, r⟩ := abelian_heights_eq_lem_2716 c (β := (1  + s) / 2) (fun z => by simp [z] at w) (by simp [g]) (by simp [w])
    have : ((2 * k - 1) ^ 2 : ℤ) = -3 := by
      have : ((2 * k - 1) ^ 2 : ℂ) = -3 := by rw [← r]; linear_combination e
      exact_mod_cast this
    nlinarith [sq_nonneg (2 * k - 1)]
  · have g : (abelianHeightsDef_192 P.τ).g₃ = 0 := by simpa [MatrixLinearNs718.c₆, abelianHeightsDef_328, this] using h
    obtain ⟨k, r⟩ := abelian_heights_eq_lem_2716 c Complex.I_ne_zero (by simp) (by simp [g])
    simpa using congrArg Complex.im r

theorem abelian_heights_eq_lem_96 (n₄ : P.c₄ ≠ 0) (h_le_hyp_4538 : P.c₆ ≠ 0) (t : P.τ = Q.τ) (h₄ : P.c₄ = Q.c₄) (h₆ : P.c₆ = Q.c₆) : P = Q := by
  have a := core_arithmetic_ne_zero_lem_16 P
  have b := core_arithmetic_ne_zero_lem_16 Q
  obtain ⟨τ, u, d⟩ := P
  obtain ⟨τ', u', d'⟩ := Q
  subst t
  simp only [MatrixLinearNs718.c₄, MatrixLinearNs718.c₆, ne_eq, div_eq_zero_iff, not_or] at *
  obtain ⟨n₄, -⟩ := n₄
  obtain ⟨h_le_hyp_4538, -⟩ := h_le_hyp_4538
  field_simp at h₄ h₆
  obtain rfl : u = u' := mul_left_cancel₀ (pow_ne_zero 2 a) (by linear_combination u' * h₄ - h₆)
  rfl

theorem core_arithmetic_eq_lem_140 {R : Type} [CommRing R] {A B : Matrix (Fin 2) (Fin 2) R}
    (h : ∀ a, A *ᵥ a = B *ᵥ a ∨ A *ᵥ a = -(B *ᵥ a)) : A = B ∨ A = -B := by
  by_contra c
  simp only [not_or, Matrix.ext_iff_mulVec, not_forall, neg_mulVec] at c
  obtain ⟨⟨a, ha⟩, b, hb⟩ := c
  rcases h (a + b) with k | k <;> rw [mulVec_add, mulVec_add] at k
  · exact ha (by rwa [(h b).resolve_right hb, add_left_inj] at k)
  · exact hb (by rwa [(h a).resolve_left ha, neg_add, add_right_inj] at k)

theorem abelian_heights_ne_zero_of_matrix_det_lem_4 {R : Type} [CommRing R] {M : Matrix (Fin 2) (Fin 2) R} (h : IsUnit M.det) {a : Fin 2 → R}
    (a0 : a ≠ 0) : M *ᵥ a ≠ 0 := fun z =>
  a0 (by rw [← one_mulVec a, ← nonsing_inv_mul M h, ← mulVec_mulVec, z, mulVec_zero])

theorem abelian_heights_iff_lem_18 (h₄ : σ P.c₄ = P'.c₄) (h₆ : σ P.c₆ = P'.c₆) : ∃ (c : ℂ) (M : PeriodPair), c ≠ 0 ∧
    (∀ z, z ∈ M.lattice ↔ c * z ∈ (abelianHeightsDef_192 P'.τ).lattice) ∧ M.g₂ = σ (abelianHeightsDef_192 P.τ).g₂ ∧
    M.g₃ = σ (abelianHeightsDef_192 P.τ).g₃ ∧ ∀ x w, M.weierstrassP w = σ x ↔
      σ (x / P.u) = (abelianHeightsDef_192 P'.τ).weierstrassP (c * w) / P'.u := by
  have a := (map_ne_zero σ).2 (core_arithmetic_ne_zero_lem_16 P)
  have b := core_arithmetic_ne_zero_lem_16 P'
  obtain ⟨c, e⟩ := IsAlgClosed.exists_pow_nat_eq (σ P.u / P'.u) two_pos
  have c0 : c ≠ 0 := fun z => div_ne_zero a b (by rw [← e, z]; simp)
  obtain ⟨M, m, g₂, g₃, w⟩ := deriv_iff_lem_18 (abelianHeightsDef_192 P'.τ) c0
  simp only [MatrixLinearNs718.c₄, MatrixLinearNs718.c₆, abelianHeightsDef_246, abelianHeightsDef_328, map_div₀, map_mul, map_pow, map_ofNat] at h₄ h₆
  refine ⟨c, M, c0, m, ?_, ?_, fun x z => ?_⟩
  · rw [g₂, pow_mul c 2 2, e]; field_simp at h₄ ⊢; linear_combination -h₄
  · rw [g₃, pow_mul c 2 3, e]; field_simp at h₆ ⊢; linear_combination -h₆
  · rw [(w z).1, e, map_div₀, div_eq_iff a, eq_comm]; ring_nf

theorem prime_spectrum_ideal_norm_ideal_le_lem_2 (h : CoreArithmeticNs3616 X P.τ Q.τ) (p₄ : σ P.c₄ = P'.c₄) (p₆ : σ P.c₆ = P'.c₆) (h_step_hyp_62198 : σ Q.c₄ = Q'.c₄)
    (h_step_hyp_3950 : σ Q.c₆ = Q'.c₆) : ∃ X', CoreArithmeticNs3616 X' P'.τ Q'.τ ∧ ∀ N M M', 1 < N → MatrixLinearNs100 σ P P' N M → MatrixLinearNs100 σ Q Q' N M' →
      zmodZmodDef N X' * M = M' * zmodZmodDef N X ∨ zmodZmodDef N X' * M = -(M' * zmodZmodDef N X) := by
  obtain ⟨c, M₁, c0, m₁, a₂, a₃, w₁⟩ := abelian_heights_iff_lem_18 p₄ p₆
  obtain ⟨d, M₂, d0, m₂, b₂, b₃, w₂⟩ := abelian_heights_iff_lem_18 h_step_hyp_62198 h_step_hyp_3950
  obtain ⟨β, h_ne_zero_hyp_1158, hβ⟩ := abelian_heights_exists_lem_56 h
  obtain ⟨k₁, k₂⟩ := polynomial_rings_ne_zero_of_matrix_abs_lem (σ : ℂ →+* ℂ) a₂ a₃ b₂ b₃ h_ne_zero_hyp_1158 hβ.convex_measure_mem_lem_12
  simp only [RingHom.coe_coe] at k₁ k₂
  have e : ∀ z, d * (σ β * (z / c)) = d * σ β / c * z := fun z => by ring
  have e' : ∀ z, c * (z / c) = z := fun z => by field_simp
  obtain ⟨X', h', hβ'⟩ := abelian_heights_exists_lem_38 (τ := P'.τ) (τ' := Q'.τ) (β := d * σ β / c) (by simp [c0, d0, h_ne_zero_hyp_1158])
    fun ω k => by rw [← e, ← m₂]; exact k₁ _ (by rwa [m₁, e'])
  refine ⟨X', h', fun N M M' WittSubspaceWeightNs10 r r' => core_arithmetic_eq_lem_140 fun a => ?_⟩
  have : Fact (1 < N) := ⟨WittSubspaceWeightNs10⟩
  rcases eq_or_ne a 0 with rfl | a0
  · simp
  have k := k₂ (polynomialRingsDef_88 N a P.τ) (submodule_mem_lem_158.not.2 a0) (polynomialRingsDef_88 N (M *ᵥ a) P'.τ / c)
    (by rw [m₁, e']; exact submodule_mem_lem_158.not.2 (abelian_heights_ne_zero_of_matrix_det_lem_4 r.2.2.1 a0)) (by rw [w₁, e']; exact r.2.2.2 a a0)
  rw [m₂, w₂, e, (hβ.submoduleDef_184 a).1, (hβ.submoduleDef_184 a).2, (hβ'.submoduleDef_184 _).1, (hβ'.submoduleDef_184 _).2] at k
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  by_cases z : zmodZmodDef N X *ᵥ a = 0
  · rw [k.1.1 z, z]; simp
  by_contra n
  rw [not_or] at n
  exact CoreArithmeticNs172.matrix_linear_ne_of_prime_zmod_lem_4 N _ _ (k.1.not.1 z) (abelian_heights_ne_zero_of_matrix_det_lem_4 r'.2.2.1 z) n.1 n.2 Q'.τ
    ((div_left_inj' (core_arithmetic_ne_zero_lem_16 Q')).1 ((k.2 z).symm.trans (r'.2.2.2 _ z)))

theorem det_zmod_eq_lem_6 (N : ℕ) (g : SL(2, ℤ)) : (zmodZmodDef N g.1).det = 1 :=
  ((Int.castRingHom (ZMod N)).map_det g.1).symm.trans (by rw [g.2, map_one])

theorem zmod_le_lem_74 (N : ℕ) (X Y : MatrixLinearNs2774) : zmodZmodDef N (X * Y) = zmodZmodDef N X * zmodZmodDef N Y := Matrix.map_mul (f := Int.castRingHom _)

theorem abelian_heights_eq_of_zmod_lem_20 (P : MatrixLinearNs718) (N : ℕ) (a : Fin 2 → ZMod N) : absZmodDef_24 0 N a P.τ = P.c₄ * P.c₆ * P.x N a := by
  have := core_arithmetic_ne_zero_lem_16 P
  simp only [absZmodDef_24, MatrixLinearNs718.c₄, MatrixLinearNs718.c₆, MatrixLinearNs718.x, ← P.matrix_linear_eq_lem_10600]
  field_simp

theorem deriv_val_exists_of_mvpoly_poly_lem (N : ℕ) [NeZero N] : IsPrimitiveRoot (zmodDef_408 N) N := by
  have h := ZMod.stdAddChar_coe (N := N) 1
  simp only [Int.cast_one, mul_one] at h
  rw [zmodDef_408, h]
  exact Complex.isPrimitiveRoot_exp N (NeZero.ne N)

theorem rel (n₄ : P.c₄ ≠ 0) (h_le_hyp_4538 : P.c₆ ≠ 0) (h₄ : σ P.c₄ = P'.c₄) (h₆ : σ P.c₆ = P'.c₆) (N : ℕ) [NeZero N]
    (WittSubspaceWeightNs10 : 1 < N) : ∃ M, MatrixLinearNs100 σ P P' N M ∧ σ (zmodDef_408 N) = zmodDef_408 N ^ M.det.val := by
  have : Fact (1 < N) := ⟨WittSubspaceWeightNs10⟩
  obtain ⟨i, iN, co, matrixLinearDef_166⟩ := ((deriv_val_exists_of_mvpoly_poly_lem N).isPrimitiveRoot_iff).1 ((deriv_val_exists_of_mvpoly_poly_lem N).map_of_injective σ.injective)
  obtain ⟨s, sum_eq_lem_1098⟩ := (ZMod.isUnit_iff_coprime i N).2 co
  have hs : σ (zmodDef_408 N) = zmodDef_408 N ^ (s : ZMod N).val := by rw [sum_eq_lem_1098, ZMod.val_cast_of_lt iN, matrixLinearDef_166]
  let ι := {a : Fin 2 → ZMod N // a ≠ 0}
  let : MulAction SL(2, ℤ) ι :=
    { smul g a := ⟨zmodZmodDef N g.1 *ᵥ a.1, abelian_heights_ne_zero_of_matrix_det_lem_4 (by simp [det_zmod_eq_lem_6]) a.2⟩
      one_smul a := Subtype.ext (show zmodZmodDef N (1 : SL(2, ℤ)).1 *ᵥ a.1 = a.1 by simp)
      mul_smul g h a := Subtype.ext (show zmodZmodDef N (g.1 * h.1) *ᵥ a.1 = zmodZmodDef N g.1 *ᵥ zmodZmodDef N h.1 *ᵥ a.1 by
        rw [zmod_le_lem_74, mulVec_mulVec]) }
  let D : (ZMod N)ˣ → ι → ι := fun t a => ⟨!![t.1, 0; 0, 1] *ᵥ a.1, abelian_heights_ne_zero_of_matrix_det_lem_4 (by simp) a.2⟩
  have polyDef_4 : ∀ t a, D t⁻¹ (D t a) = a := fun t a => Subtype.ext (by
    simp only [D, mulVec_mulVec, mul_fin_two]; simp [← one_fin_two])
  let l : ι ≃ ι := ⟨D s, D s⁻¹, polyDef_4 s, fun a => polyDef_4 s⁻¹ a⟩
  choose β m ex using fun a : ι => CoreArithmeticNs172.core_arithmetic_lt_lem_806 0 N a.1 a.2
  let f : (⊤ : Subfield ℂ) →+* ℂ := (σ : ℂ →+* ℂ).comp (Subfield.subtype _)
  obtain ⟨σ', e'⟩ := CoreArithmeticNs172.core_arithmetic_mem_of_prime_lem (p := N) ⊤ (fun _ _ => trivial) f
  obtain ⟨g, hg⟩ := CoreArithmeticNs172.polynomial_rings_prop_of_prime_lem_24 (matrix_linear_eq_lem_8756 core_arithmetic_eq_lem_788)
    core_arithmetic_prop_lem_458.2.2.2.2.1
    (fun (a : ι) τ => abelianHeightsDef_274 0 N * absZmodDef_24 0 N a.1 τ) (fun a k => ⟨β a k, m a k⟩) N ex
    (fun g a τ => congrArg _ (CoreArithmeticNs172.abelian_heights_eq_lem_1520 0 N g a.1 τ)) σ' l
    (fun a k => Subtype.ext ((e' _ _).symm.trans (CoreArithmeticNs172.core_arithmetic_lt_lem_16 0 N a.1 s σ _ _ a.2 s.isUnit hs (ex a)
      (by convert ex (l a); ext j; fin_cases j <;> simp [l, D, dotProduct]) k)))
    ⊤ (fun _ _ => trivial) f e' P.τ P'.τ (fun _ => trivial) trivial
    (show discrMatrixDef P'.τ = σ (discrMatrixDef P.τ) by rw [artin_galois_eq_lem_82, artin_galois_eq_lem_82, map_pow, h₄])
  have d : (!![s.1, 0; 0, 1] * zmodZmodDef N (g⁻¹).1).det = s := by rw [det_mul, det_zmod_eq_lem_6]; simp
  refine ⟨!![s.1, 0; 0, 1] * zmodZmodDef N (g⁻¹).1, ⟨h₄, h₆, by rw [d]; exact s.isUnit, fun a a0 => ?_⟩, by rwa [d]⟩
  have k := hg (g⁻¹ • (⟨a, a0⟩ : ι))
  simp only [smul_inv_smul] at k
  change σ (_ * absZmodDef_24 0 N a P.τ) = _ * absZmodDef_24 0 N (_ *ᵥ zmodZmodDef N (g⁻¹).1 *ᵥ a) P'.τ at k
  rw [abelian_heights_eq_of_zmod_lem_20, abelian_heights_eq_of_zmod_lem_20, mulVec_mulVec, ← h₄, ← h₆] at k
  simpa [abelianHeightsDef_274, n₄, h_le_hyp_4538, NeZero.ne N, map_ofNat] using k

theorem inj_iff_lem_14 {a b : ℤ} (h : ∀ N : ℕ, 1 < N → (a : ZMod N) = b) : a = b := by
  have := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (h ((b - a).natAbs + 2) (by omega))
  have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs this (by omega)
  omega

theorem conj : ArtinGaloisNs4 := fun σ P => ⟨by
  obtain ⟨τ, h⟩ := core_arithmetic_prop_lem_458.1.1 (σ (discrMatrixDef P.τ))
  obtain ⟨P', -, k⟩ := abelian_heights_eq_lem_3054 h.symm
  exact ⟨P', k⟩, fun P' c h₄ h₆ => ⟨fun X h => by
  have i₄ : σ.symm P'.c₄ = P.c₄ := by simp [← h₄]
  have i₆ : σ.symm P'.c₆ = P.c₆ := by simp [← h₆]
  obtain ⟨X', h', k⟩ := prime_spectrum_ideal_norm_ideal_le_lem_2 h i₄ i₆ i₄ i₆
  obtain ⟨n, rfl⟩ := c X' h'
  have s : ∀ N : ℕ, 1 < N → ∃ t : ZMod N, zmodZmodDef N X = t • 1 := fun N WittSubspaceWeightNs10 => by
    have : NeZero N := ⟨by omega⟩
    obtain ⟨M, r, -⟩ := rel (by simp [← h₄, (coprime_ne_zero_lem_8 c).1]) (by simp [← h₆, (coprime_ne_zero_lem_8 c).2]) i₄ i₆ N WittSubspaceWeightNs10
    have u := (isUnit_iff_isUnit_det M).2 r.2.2.1
    have e : zmodZmodDef N (n • 1) = (n : ZMod N) • 1 := by
      ext i j; simp only [map_apply, Matrix.smul_apply, Matrix.one_apply]; split_ifs <;> simp
    rcases k N M M WittSubspaceWeightNs10 r r with k | k <;> rw [e] at k
    · exact ⟨n, u.mul_left_cancel (by simpa using k.symm)⟩
    · exact ⟨-n, u.mul_left_cancel (by simpa using (neg_eq_iff_eq_neg.2 k).symm)⟩
  refine ⟨X 0 0, Matrix.ext fun i j => inj_iff_lem_14 fun N WittSubspaceWeightNs10 => ?_⟩
  obtain ⟨t, e⟩ := s N WittSubspaceWeightNs10
  have e := fun i j => congrFun (congrFun e i) j
  simp only [map_apply] at e
  fin_cases i <;> fin_cases j <;> simp [e], rel (coprime_ne_zero_lem_8 c).1 (coprime_ne_zero_lem_8 c).2 h₄ h₆⟩⟩

theorem det_eq_lem_206 {Y : MatrixLinearNs2774} {τ₁ τ₂ τ₃ : ℍ} (hX : CoreArithmeticNs3616 X τ₂ τ₃) (hY : CoreArithmeticNs3616 Y τ₁ τ₂) : CoreArithmeticNs3616 (X * Y) τ₁ τ₃ := by
  refine ⟨by rw [det_mul]; exact mul_pos hX.1 hY.1, ?_⟩
  simp only [mul_apply, Fin.sum_univ_two]
  push_cast
  linear_combination ((X 0 0 : ℂ) - X 1 0 * τ₃) * hY.2 + ((Y 1 0 : ℂ) * τ₁ + Y 1 1) * hX.2

theorem abelian_heights_eq_lem_982 {τ' : ℍ} (c : WithoutComplexMultiplication τ) (h : CoreArithmeticNs3616 X τ τ') : WithoutComplexMultiplication τ' := fun Y y => by
  have a : CoreArithmeticNs3616 X.adjugate τ' τ :=
    ⟨by simpa [det_adjugate] using h.1, by simp [adjugate_fin_two]; linear_combination -h.2⟩
  obtain ⟨k, e⟩ := c _ (det_eq_lem_206 a (det_eq_lem_206 y h))
  have e2 : X.det • X.det • Y = X.det • k • (1 : MatrixLinearNs2774) := by
    have := congrArg (X * · * X.adjugate) e
    simpa only [← Matrix.mul_assoc, mul_adjugate, Matrix.mul_assoc _ X, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, smul_comm k] using this
  rw [smul_right_inj h.1.ne'] at e2
  have matrix_linear_eq_lem_9940 := fun i j => congrFun (congrFun e2 i) j
  refine ⟨Y 0 0, (smul_right_inj h.1.ne').1 ?_⟩
  rw [e2, smul_smul]
  simpa using congrArg (· • (1 : MatrixLinearNs2774)) (matrix_linear_eq_lem_9940 0 0).symm

theorem abelian_heights_eq_lem_1870 : IsDetExistsPred22 := fun σ P Q P' Q' X c h matrix_linear_eq_lem_5414 mvpolyPolyDef_766 => by
  obtain ⟨P₁, polynomial_rings_iff_lem_474, p₄, p₆⟩ := abelian_heights_eq_lem_3054 matrix_linear_eq_lem_5414
  obtain ⟨Q₁, matrix_linear_mem_lem_514, h_step_hyp_62198, h_step_hyp_3950⟩ := abelian_heights_eq_lem_3054 mvpolyPolyDef_766
  obtain ⟨X', h', k⟩ := prime_spectrum_ideal_norm_ideal_le_lem_2 h p₄ p₆ h_step_hyp_62198 h_step_hyp_3950
  have IsPrimeCardLePred := coprime_ne_zero_lem_8 c
  have h_eq_hyp_8096 := coprime_ne_zero_lem_8 (abelian_heights_eq_lem_982 c h)
  have s : ∀ N : ℕ, 1 < N → ∃ M M' : matrixZmodDef_32 N, IsUnit M'.det ∧ M.det = M'.det ∧
      (zmodZmodDef N X' * M = M' * zmodZmodDef N X ∨ zmodZmodDef N X' * M = -(M' * zmodZmodDef N X)) := fun N WittSubspaceWeightNs10 => by
    have : NeZero N := ⟨by omega⟩
    obtain ⟨M, r, d⟩ := rel IsPrimeCardLePred.1 IsPrimeCardLePred.2 p₄ p₆ N WittSubspaceWeightNs10
    obtain ⟨M', r', d'⟩ := rel h_eq_hyp_8096.1 h_eq_hyp_8096.2 h_step_hyp_62198 h_step_hyp_3950 N WittSubspaceWeightNs10
    exact ⟨M, M', r'.2.2.1, ZMod.val_injective N ((deriv_val_exists_of_mvpoly_poly_lem N).pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
      (d.symm.trans d')), k N M M' WittSubspaceWeightNs10 r r'⟩
  refine ⟨X', polynomial_rings_iff_lem_474 ▸ matrix_linear_mem_lem_514 ▸ h', inj_iff_lem_14 fun N WittSubspaceWeightNs10 => ?_, fun pr n Y e => ?_, fun N M M' WittSubspaceWeightNs10 r r' => ?_⟩
  · obtain ⟨M, M', u, d, e⟩ := s N WittSubspaceWeightNs10
    have matrix_linear_exists_lem_470 : ∀ Z : MatrixLinearNs2774, (zmodZmodDef N Z).det = Z.det := fun Z => ((Int.castRingHom (ZMod N)).map_det Z).symm
    refine u.mul_left_cancel ?_
    rcases e with e | e <;> simpa [det_neg, matrix_linear_exists_lem_470, d, mul_comm] using congrArg det e
  · by_contra nu
    have n0 : n ≠ 0 := by rintro rfl; simpa [e] using h'.1
    obtain ⟨M, M', u, -, r⟩ := s n.natAbs (by rw [Int.isUnit_iff] at nu; omega)
    have z : zmodZmodDef n.natAbs X' = 0 := by
      ext i j; simp [e, -zsmul_eq_mul, (ZMod.intCast_zmod_eq_zero_iff_dvd n n.natAbs).2 (by simp)]
    have z' : zmodZmodDef n.natAbs X = 0 := ((isUnit_iff_isUnit_det M').2 u).mul_left_cancel (by
      rcases r with r | r <;> simpa [z] using r.symm)
    choose Z IsConvexMeasureExistsPred82 using fun i j => Int.natAbs_dvd.1
      ((ZMod.intCast_zmod_eq_zero_iff_dvd (X i j) n.natAbs).1 (congrFun (congrFun z' i) j))
    exact nu (pr n (of Z) (Matrix.ext IsConvexMeasureExistsPred82))
  · obtain rfl := abelian_heights_eq_lem_96 (by simp [← p₄, IsPrimeCardLePred.1]) (by simp [← p₆, IsPrimeCardLePred.2]) polynomial_rings_iff_lem_474 (p₄.symm.trans r.1) (p₆.symm.trans r.2.1)
    obtain rfl := abelian_heights_eq_lem_96 (by simp [← h_step_hyp_62198, h_eq_hyp_8096.1]) (by simp [← h_step_hyp_3950, h_eq_hyp_8096.2]) matrix_linear_mem_lem_514 (h_step_hyp_62198.symm.trans r'.1) (h_step_hyp_3950.symm.trans r'.2.1)
    exact k N M M' WittSubspaceWeightNs10 r r'

end AbelianHeightsNs304.C
