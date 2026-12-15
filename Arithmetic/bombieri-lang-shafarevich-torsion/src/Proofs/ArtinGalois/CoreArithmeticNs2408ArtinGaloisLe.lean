module
public import Proofs.CoreArithmetic.CoreArithmeticNs2408ConvexMeasureNs1966
public import Proofs.MatrixLinear.DualMatrixLinearEqPart2
public import Proofs.MatrixLinear.DualCoreArithmetic2934
public import Proofs.MatrixLinear.DualMatrixLinearExists

noncomputable section
namespace Arithmetic2.AbelianHeights.CoreArithmeticNs2408
open Dual
open scoped NNReal

namespace FreeRing

theorem artin_galois_le_of_coeff_lem_10 {K L : Type} [Field K] [Field L] [Algebra K L] (v : Valuation L ℝ≥0) {p : Polynomial K}
    (hp : p.Monic) (hc : ∀ i, v (algebraMap K L (p.coeff i)) ≤ 1) {y : L} (hy : Polynomial.aeval y p = 0) :
    v y ≤ 1 := by
  by_contra h
  push_neg at h
  have hy0 : (0 : ℝ≥0) < v y := lt_trans zero_lt_one h
  rw [hp.as_sum] at hy
  simp only [map_add, map_pow, Polynomial.aeval_X, map_sum, map_mul, Polynomial.aeval_C] at hy
  have heq := eq_neg_of_add_eq_zero_left hy
  have hlt : v (∑ i ∈ Finset.range p.natDegree, algebraMap K L (p.coeff i) * y ^ i) < v y ^ p.natDegree := by
    apply Valuation.map_sum_lt _ (pow_ne_zero _ hy0.ne')
    intro i hi
    rw [map_mul, map_pow]
    calc v (algebraMap K L (p.coeff i)) * v y ^ i ≤ 1 * v y ^ i := mul_le_mul_of_nonneg_right (hc i) zero_le
      _ = v y ^ i := one_mul _
      _ < v y ^ p.natDegree := pow_lt_pow_right₀ h (Finset.mem_range.1 hi)
  have h2 := congrArg v heq
  rw [map_pow, Valuation.map_neg] at h2
  rw [← h2] at hlt
  exact lt_irrefl _ hlt

theorem artin_galois_exists_lem_1006 {Ω : Type} [Field Ω] (w : Valuation Ω ℝ≥0) (R : Subring Ω) (S : Set Ω)
    (hS : ∀ s ∈ S, ∃ β ∈ R, w β = 1 ∧ s * β ∈ R) : ∀ x ∈ Subring.closure S, ∃ β ∈ R, w β = 1 ∧ x * β ∈ R := by
  intro x hx
  induction hx using Subring.closure_induction with
  | mem x hx => exact hS x hx
  | zero => exact ⟨1, R.one_mem, map_one w, by simpa using R.zero_mem⟩
  | one => exact ⟨1, R.one_mem, map_one w, by simpa using R.one_mem⟩
  | add x y _ _ hx hy =>
    obtain ⟨β, hβ, h_step_hyp_55350, h_step_hyp_21112⟩ := hx
    obtain ⟨γ, hγ, h_step_hyp_36414, h_step_hyp_11960⟩ := hy
    refine ⟨β * γ, R.mul_mem hβ hγ, by rw [map_mul, h_step_hyp_55350, h_step_hyp_36414, one_mul], ?_⟩
    rw [show (x + y) * (β * γ) = x * β * γ + y * γ * β by ring]
    exact R.add_mem (R.mul_mem h_step_hyp_21112 hγ) (R.mul_mem h_step_hyp_11960 hβ)
  | neg x _ hx =>
    obtain ⟨β, hβ, h_step_hyp_55350, h_step_hyp_21112⟩ := hx
    exact ⟨β, hβ, h_step_hyp_55350, by rw [neg_mul]; exact R.neg_mem h_step_hyp_21112⟩
  | mul x y _ _ hx hy =>
    obtain ⟨β, hβ, h_step_hyp_55350, h_step_hyp_21112⟩ := hx
    obtain ⟨γ, hγ, h_step_hyp_36414, h_step_hyp_11960⟩ := hy
    refine ⟨β * γ, R.mul_mem hβ hγ, by rw [map_mul, h_step_hyp_55350, h_step_hyp_36414, one_mul], ?_⟩
    rw [show x * y * (β * γ) = x * β * (y * γ) by ring]
    exact R.mul_mem h_step_hyp_21112 h_step_hyp_11960

theorem supp_coeff_le_of_mvpoly_poly_lem {E : Type} [Field E] {g : ℕ} (u : Valuation E ℝ≥0) (P : MvPolynomial (Fin g) E)
    (d : Fin g →₀ ℕ) : u (P.coeff d) ≤ P.support.sup fun d => u (P.coeff d) := by
  classical
  by_cases hd : d ∈ P.support
  · exact Finset.le_sup (f := fun d => u (P.coeff d)) hd
  · rw [MvPolynomial.notMem_support_iff.1 hd, map_zero]
    exact zero_le

theorem mvpoly_poly_coeff_le_lem_44 {E F : Type} [Field E] [Field F] [Algebra E F] {g : ℕ} (u : Valuation E ℝ≥0)
    (v : Valuation F ℝ≥0) (T : Fin g → F) (hG : ArtinGaloisNs1820 u v T) (htop : IntermediateField.adjoin E (Set.range T) = ⊤)
    (x : F) (hx : v x ≤ 1) : ∃ A B : MvPolynomial (Fin g) E, (∀ d, u (A.coeff d) ≤ 1 ∧ u (B.coeff d) ≤ 1) ∧
      v (MvPolynomial.aeval T B) = 1 ∧ x * MvPolynomial.aeval T B = MvPolynomial.aeval T A := by
  classical
  have hx' : x ∈ IntermediateField.adjoin E (Set.range T) := htop ▸ IntermediateField.mem_top
  obtain ⟨r, hr, q, hq, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hx'
  rw [Algebra.adjoin_range_eq_range_aeval] at hr hq
  obtain ⟨P, rfl⟩ := hr
  obtain ⟨Q, rfl⟩ := hq
  change v (MvPolynomial.aeval T P / MvPolynomial.aeval T Q) ≤ 1 at hx
  change ∃ A B : MvPolynomial (Fin g) E, (∀ d, u (A.coeff d) ≤ 1 ∧ u (B.coeff d) ≤ 1) ∧
    v (MvPolynomial.aeval T B) = 1 ∧
      MvPolynomial.aeval T P / MvPolynomial.aeval T Q * MvPolynomial.aeval T B = MvPolynomial.aeval T A
  by_cases hQ : MvPolynomial.aeval T Q = 0
  · refine ⟨0, 1, fun d => ⟨by simp, ?_⟩, by simp, by simp [hQ]⟩
    rw [MvPolynomial.coeff_one]
    split_ifs <;> simp
  have h_ne_zero_hyp_604 : Q ≠ 0 := by rintro rfl; exact hQ (map_zero _)
  obtain ⟨d₀, hd₀, hmax⟩ := Finset.exists_mem_eq_sup Q.support (MvPolynomial.support_nonempty.2 h_ne_zero_hyp_604)
    fun d => u (Q.coeff d)
  set c := Q.coeff d₀
  have hc0 : c ≠ 0 := MvPolynomial.mem_support_iff.1 hd₀
  have h_step_hyp_46874 : v (MvPolynomial.aeval T Q) = u c := by rw [hG Q, hmax]
  have hvc : ∀ e : E, v (algebraMap E F e) = u e := fun e => by
    by_cases he : e = 0
    · simp [he]
    have := hG (MvPolynomial.C e)
    rw [MvPolynomial.aeval_C, MvPolynomial.support_C, if_neg he] at this
    simpa using this
  have huc : u c ≠ 0 := by rw [← h_step_hyp_46874]; exact (Valuation.ne_zero_iff v).2 hQ
  refine ⟨MvPolynomial.C c⁻¹ * P, MvPolynomial.C c⁻¹ * Q, fun d => ⟨?_, ?_⟩, ?_, ?_⟩
  · have hA : v (MvPolynomial.aeval T (MvPolynomial.C c⁻¹ * P)) ≤ 1 := by
      rw [map_mul, MvPolynomial.aeval_C, map_mul, hvc, map_inv₀]
      rw [map_div₀, h_step_hyp_46874] at hx
      rwa [div_eq_inv_mul] at hx
    exact (supp_coeff_le_of_mvpoly_poly_lem u _ d).trans ((hG _).symm.le.trans hA)
  · rw [MvPolynomial.coeff_C_mul, map_mul, map_inv₀]
    calc (u c)⁻¹ * u (Q.coeff d) ≤ (u c)⁻¹ * u c := by gcongr; exact (supp_coeff_le_of_mvpoly_poly_lem u Q d).trans hmax.le
      _ = 1 := inv_mul_cancel₀ huc
  · rw [map_mul, MvPolynomial.aeval_C, map_mul, hvc, map_inv₀, h_step_hyp_46874, inv_mul_cancel₀ huc]
  · rw [map_mul, map_mul, MvPolynomial.aeval_C, mul_comm (algebraMap E F c⁻¹), ← mul_assoc,
      div_mul_cancel₀ _ hQ, mul_comm]

end FreeRing

open FreeRing in
public theorem artin_galois_eq_lem_2474 : IsCoreArithmeticEqPred650 := by
  classical
  intro hF h_le_hyp_1800 prop_fld_480 F E Ω _ _ _ _ _ _ a b s w hW g hP ⟨T, hT⟩ h_step_hyp_46974
  obtain ⟨y, hy⟩ := hT.etale
  have h_eq_hyp_7290 := (prop_fld_480 F E Ω a b s w hW h_step_hyp_46974).2.1 g T hT.matrix_linear_dvd_of_ideal_prime_lem
  set K₀ : IntermediateField ArtinGaloisStruct462 F := IntermediateField.adjoin ArtinGaloisStruct462 (Set.range T) with hK₀
  set E' : IntermediateField ArtinGaloisStruct462 Ω := IntermediateField.adjoin ArtinGaloisStruct462 (Set.range b ∪ a '' (K₀ : Set F)) with h_exp_le_hyp_114
  have h_eq_hyp_6258 : ∀ e, b e ∈ E' := fun e => IntermediateField.subset_adjoin _ _ (Or.inl ⟨e, rfl⟩)
  have h_mem_hyp_4078 : ∀ k : K₀, a k ∈ E' := fun k => IntermediateField.subset_adjoin _ _ (Or.inr ⟨k, k.2, rfl⟩)
  let j₁ : E →+* E' := (b : E →+* Ω).codRestrict E' h_eq_hyp_6258
  letI : Algebra E E' := j₁.toAlgebra
  haveI : IsScalarTower ArtinGaloisStruct462 E E' := IsScalarTower.of_algebraMap_eq fun c => Subtype.ext (by
    change algebraMap ArtinGaloisStruct462 Ω c = b (algebraMap ArtinGaloisStruct462 E c)
    exact (b.commutes c).symm)
  have val_fld_2864 : ∀ i, T i ∈ K₀ := fun i => IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
  let T' : Fin g → E' := fun i => ⟨a (T i), h_mem_hyp_4078 ⟨T i, val_fld_2864 i⟩⟩
  have matrix_linear_eq_lem_5150 : ∀ P : MvPolynomial (Fin g) E, algebraMap E' Ω (MvPolynomial.aeval T' P) =
      ∑ d ∈ P.support, b (P.coeff d) * ∏ i ∈ d.support, a (T i) ^ d i := by
    intro P
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
    simp only [map_sum, map_mul, map_prod, map_pow]
    rfl
  have h_step_hyp_13586 : ∀ P : MvPolynomial (Fin g) E,
      w (∑ d ∈ P.support, b (P.coeff d) * ∏ i ∈ d.support, a (T i) ^ d i) =
        P.support.sup fun d => mvpolyPolyDerivDef_50 w b (P.coeff d) := by
    intro P
    letI : Algebra E Ω := (b : E →+* Ω).toAlgebra
    have h := h_eq_hyp_7290 P
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq] at h
    exact h
  have hG' : ArtinGaloisNs1820 (mvpolyPolyDerivDef_50 w b) (w.comap (algebraMap E' Ω)) T' := fun P => by
    rw [Valuation.comap_apply, matrix_linear_eq_lem_5150]
    exact h_step_hyp_13586 P
  have htop : IntermediateField.adjoin E (Set.range T') = ⊤ := by
    let Q : IntermediateField ArtinGaloisStruct462 Ω :=
      ((IntermediateField.adjoin E (Set.range T')).restrictScalars ArtinGaloisStruct462).map E'.val
    have h_step_hyp_5246 : ∀ i, a (T i) ∈ Q := fun i => (IntermediateField.mem_map _).2
      ⟨T' i, (IntermediateField.mem_restrictScalars ArtinGaloisStruct462).2 (IntermediateField.subset_adjoin E _ ⟨i, rfl⟩), rfl⟩
    have h_le_hyp_9034 : K₀.map a ≤ Q := by
      rw [hK₀, IntermediateField.adjoin_map]
      exact IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩; exact h_step_hyp_5246 i)
    have h_le_hyp_1350 : E' ≤ Q := IntermediateField.adjoin_le_iff.2 (Set.union_subset
      (by
        rintro _ ⟨e, rfl⟩
        exact (IntermediateField.mem_map _).2 ⟨algebraMap E E' e,
          (IntermediateField.mem_restrictScalars ArtinGaloisStruct462).2 ((IntermediateField.adjoin E (Set.range T')).algebraMap_mem e),
          rfl⟩)
      (by rintro _ ⟨k, hk, rfl⟩; exact h_le_hyp_9034 ⟨k, hk, rfl⟩))
    refine eq_top_iff.2 fun e _ => ?_
    obtain ⟨m, hm, h_step_hyp_3144⟩ := (IntermediateField.mem_map _).1 (h_le_hyp_1350 e.2)
    have h_step_hyp_27964 : m = e := Subtype.ext h_step_hyp_3144
    rw [← h_step_hyp_27964]
    exact (IntermediateField.mem_restrictScalars ArtinGaloisStruct462).1 hm
  let wittSumDef_2 : K₀ →+* E' := ((a : F →+* Ω).comp (algebraMap K₀ F)).codRestrict E' h_mem_hyp_4078
  letI : Algebra K₀ E' := wittSumDef_2.toAlgebra
  have hb : ∀ k, algebraMap E' Ω (wittSumDef_2 k) = a k := fun k => rfl
  have hb' : ∀ k, ((wittSumDef_2 k : E') : Ω) = a k := fun k => rfl
  have hP' := MatrixLinearNs2070.matrix_linear_eq_lem_13442 _ _ _ _ _ _ _ _ hP
  have hcomp : IsCompositum (algebraMap K₀ F) (algebraMap K₀ E') (a : F →+* Ω) (algebraMap E' Ω) := by
    refine ⟨RingHom.ext fun k => rfl, fun n x hx => ?_, ?_⟩
    · letI := (a : F →+* Ω).toAlgebra
      rw [Fintype.linearIndependent_iff] at hx ⊢
      have key := MatrixLinearNs2070.matrix_linear_eq_lem_2880 ArtinGaloisStruct462 E F Ω b a K₀ hP' n (fun j => algebraMap E' Ω (x j))
        (fun j => (x j).2)
        (fun c hc => funext fun j => hx c ((algebraMap E' Ω).injective (by
          rw [map_sum, map_zero]
          simpa [Algebra.smul_def, RingHom.algebraMap_toAlgebra, hb, hb'] using hc)) j)
      intro f hf
      exact congrFun (key f (by simpa [Algebra.smul_def, RingHom.algebraMap_toAlgebra] using hf))
    · rw [eq_top_iff, ← hP.2.2]
      refine Subfield.closure_mono (Set.union_subset ?_ ?_)
      · rintro _ ⟨e, rfl⟩
        exact Or.inr ⟨j₁ e, rfl⟩
      · rintro _ ⟨f, rfl⟩
        exact Or.inl ⟨f, rfl⟩
  have h_submodule_mem_hyp_62 : ConvexMeasureNs2102 E' w (a y) := MatrixLinearNs2070.matrix_linear_eq_lem_5656 K₀ F E' Ω a (mvpolyPolyDerivDef_50 w a) w y hcomp (fun _ => rfl) hy
  refine ⟨fun x _ hx => ?_, fun matrix_linear_eq_lem_8968 => ?_⟩
  · set R : Subring Ω := Subring.closure (a '' {x | w (a x) ≤ 1} ∪ b '' {x | w (b x) ≤ 1})
    have matrix_linear_eq_of_mvpoly_poly_lem_444 : ∀ P : MvPolynomial (Fin g) E, (∀ d, mvpolyPolyDerivDef_50 w b (P.coeff d) ≤ 1) →
        algebraMap E' Ω (MvPolynomial.aeval T' P) ∈ R := by
      intro P hP
      rw [matrix_linear_eq_lem_5150]
      refine R.sum_mem fun d _ => R.mul_mem (Subring.subset_closure (Or.inr ⟨P.coeff d, hP d, rfl⟩)) ?_
      exact R.prod_mem fun i _ => R.pow_mem (Subring.subset_closure (Or.inl ⟨T i, hT.frame.mem i, rfl⟩)) _
    have hyv : w (a y) ≤ 1 := artin_galois_le_of_coeff_lem_10 (mvpolyPolyDerivDef_50 w a) (minpoly.monic hy.1) hy.2.2.1 (minpoly.aeval _ _)
    have hgen : ∀ z ∈ insert (a y) {z ∈ Set.range (algebraMap E' Ω) | w z ≤ 1}, ∃ β ∈ R, w β = 1 ∧ z * β ∈ R := by
      rintro z (rfl | ⟨⟨e, rfl⟩, he⟩)
      · exact ⟨1, R.one_mem, map_one w, by rw [mul_one]; exact Subring.subset_closure (Or.inl ⟨y, hyv, rfl⟩)⟩
      · obtain ⟨A, B, hAB, hB1, heq⟩ := mvpoly_poly_coeff_le_lem_44 (mvpolyPolyDerivDef_50 w b) (w.comap (algebraMap E' Ω)) T' hG' htop e he
        refine ⟨_, matrix_linear_eq_of_mvpoly_poly_lem_444 B fun d => (hAB d).2, hB1, ?_⟩
        rw [← map_mul, heq]
        exact matrix_linear_eq_of_mvpoly_poly_lem_444 A fun d => (hAB d).1
    obtain ⟨α, hα, β, hβ, h_step_hyp_55350, h_step_hyp_21112⟩ := h_le_hyp_1800 E' Ω w (a y) h_submodule_mem_hyp_62 x hx
    obtain ⟨β₁, hβ₁, h_step_hyp_49540, h_step_hyp_39128⟩ := artin_galois_exists_lem_1006 w R _ hgen α hα
    obtain ⟨β₂, h_step_hyp_50378, h_step_hyp_34858, h_step_hyp_45258⟩ := artin_galois_exists_lem_1006 w R _ hgen β hβ
    refine ⟨α * β₁ * β₂, R.mul_mem h_step_hyp_39128 h_step_hyp_50378, β * β₂ * β₁, R.mul_mem h_step_hyp_45258 hβ₁, ?_, ?_⟩
    · rw [map_mul, map_mul, h_step_hyp_55350, h_step_hyp_49540, h_step_hyp_34858, one_mul, one_mul]
    · rw [← h_step_hyp_21112]
      ring
  · have h_eq_hyp_2758 := (hF.core_arithmetic_eq_lem_764 E E' g T' s (mvpolyPolyDerivDef_50 w b) (w.comap (algebraMap E' Ω)) matrix_linear_eq_lem_8968 htop hG').1
    exact (hF.core_arithmetic_eq_lem_1584 E' Ω s w (a y) h_eq_hyp_2758 h_submodule_mem_hyp_62).1

end Arithmetic2.AbelianHeights.CoreArithmeticNs2408
