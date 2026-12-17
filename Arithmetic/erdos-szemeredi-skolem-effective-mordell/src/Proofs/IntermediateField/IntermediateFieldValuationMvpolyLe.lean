module
public import Proofs.General.AuxDefs20
public import Proofs.Submodule.FinrankSubmoduleLinIndep3
public import Proofs.IntermediateField.IntermediateFieldSubmoduleLinIndep
public import Proofs.IntermediateField.IntermediateFieldPolySubmoduleEq3

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs4104
open Dual
open scoped NNReal

namespace FreeRing

theorem le_of_valuation_poly_lem_9 {K L : Type} [Field K] [Field L] [Algebra K L] (v : Valuation L ℝ≥0) {p : Polynomial K}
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

theorem subring_eq_of_valuation_nnreal_lem {Ω : Type} [Field Ω] (w : Valuation Ω ℝ≥0) (R : Subring Ω) (S : Set Ω)
    (hS : ∀ s ∈ S, ∃ β ∈ R, w β = 1 ∧ s * β ∈ R) : ∀ x ∈ Subring.closure S, ∃ β ∈ R, w β = 1 ∧ x * β ∈ R := by
  intro x hx
  induction hx using Subring.closure_induction with
  | mem x hx => exact hS x hx
  | zero => exact ⟨1, R.one_mem, map_one w, by simpa using R.zero_mem⟩
  | one => exact ⟨1, R.one_mem, map_one w, by simpa using R.one_mem⟩
  | add x y _ _ hx hy =>
    obtain ⟨β, hβ, h_step_49006, h_step_18680⟩ := hx
    obtain ⟨γ, hγ, h_step_32131, h_step_10538⟩ := hy
    refine ⟨β * γ, R.mul_mem hβ hγ, by rw [map_mul, h_step_49006, h_step_32131, one_mul], ?_⟩
    rw [show (x + y) * (β * γ) = x * β * γ + y * γ * β by ring]
    exact R.add_mem (R.mul_mem h_step_18680 hγ) (R.mul_mem h_step_10538 hβ)
  | neg x _ hx =>
    obtain ⟨β, hβ, h_step_49006, h_step_18680⟩ := hx
    exact ⟨β, hβ, h_step_49006, by rw [neg_mul]; exact R.neg_mem h_step_18680⟩
  | mul x y _ _ hx hy =>
    obtain ⟨β, hβ, h_step_49006, h_step_18680⟩ := hx
    obtain ⟨γ, hγ, h_step_32131, h_step_10538⟩ := hy
    refine ⟨β * γ, R.mul_mem hβ hγ, by rw [map_mul, h_step_49006, h_step_32131, one_mul], ?_⟩
    rw [show x * y * (β * γ) = x * β * (y * γ) by ring]
    exact R.mul_mem h_step_18680 h_step_10538

theorem coeff_le_of_valuation_mvpoly_lem {E : Type} [Field E] {g : ℕ} (u : Valuation E ℝ≥0) (P : MvPolynomial (Fin g) E)
    (d : Fin g →₀ ℕ) : u (P.coeff d) ≤ P.support.sup fun d => u (P.coeff d) := by
  classical
  by_cases hd : d ∈ P.support
  · exact Finset.le_sup (f := fun d => u (P.coeff d)) hd
  · rw [MvPolynomial.notMem_support_iff.1 hd, map_zero]
    exact zero_le

theorem mvpoly_coeff_le_of_intermediate_field_lem {E F : Type} [Field E] [Field F] [Algebra E F] {g : ℕ} (u : Valuation E ℝ≥0)
    (v : Valuation F ℝ≥0) (T : Fin g → F) (hG : AuxNs4021 u v T) (htop : IntermediateField.adjoin E (Set.range T) = ⊤)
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
  have h_step_17208 : Q ≠ 0 := by rintro rfl; exact hQ (map_zero _)
  obtain ⟨d₀, hd₀, hmax⟩ := Finset.exists_mem_eq_sup Q.support (MvPolynomial.support_nonempty.2 h_step_17208)
    fun d => u (Q.coeff d)
  set c := Q.coeff d₀
  have hc0 : c ≠ 0 := MvPolynomial.mem_support_iff.1 hd₀
  have h_step_41411 : v (MvPolynomial.aeval T Q) = u c := by rw [hG Q, hmax]
  have hvc : ∀ e : E, v (algebraMap E F e) = u e := fun e => by
    by_cases he : e = 0
    · simp [he]
    have := hG (MvPolynomial.C e)
    rw [MvPolynomial.aeval_C, MvPolynomial.support_C, if_neg he] at this
    simpa using this
  have huc : u c ≠ 0 := by rw [← h_step_41411]; exact (Valuation.ne_zero_iff v).2 hQ
  refine ⟨MvPolynomial.C c⁻¹ * P, MvPolynomial.C c⁻¹ * Q, fun d => ⟨?_, ?_⟩, ?_, ?_⟩
  · have hA : v (MvPolynomial.aeval T (MvPolynomial.C c⁻¹ * P)) ≤ 1 := by
      rw [map_mul, MvPolynomial.aeval_C, map_mul, hvc, map_inv₀]
      rw [map_div₀, h_step_41411] at hx
      rwa [div_eq_inv_mul] at hx
    exact (coeff_le_of_valuation_mvpoly_lem u _ d).trans ((hG _).symm.le.trans hA)
  · rw [MvPolynomial.coeff_C_mul, map_mul, map_inv₀]
    calc (u c)⁻¹ * u (Q.coeff d) ≤ (u c)⁻¹ * u c := by gcongr; exact (coeff_le_of_valuation_mvpoly_lem u Q d).trans hmax.le
      _ = 1 := inv_mul_cancel₀ huc
  · rw [map_mul, MvPolynomial.aeval_C, map_mul, hvc, map_inv₀, h_step_41411, inv_mul_cancel₀ huc]
  · rw [map_mul, map_mul, MvPolynomial.aeval_C, mul_comm (algebraMap E F c⁻¹), ← mul_assoc,
      div_mul_cancel₀ _ hQ, mul_comm]

end FreeRing

open FreeRing in
public theorem aux_lem_8012 : auxDef_3088 := by
  classical
  intro hF h_step_6700 aux_sym_2575 F E Ω _ _ _ _ _ _ a b s w hW g hP ⟨T, hT⟩ h_step_41498
  obtain ⟨y, hy⟩ := hT.etale
  have h_step_41784 := (aux_sym_2575 F E Ω a b s w hW h_step_41498).2.1 g T hT.aux_sym_3533
  set K₀ : IntermediateField aux_sym_7787 F := IntermediateField.adjoin aux_sym_7787 (Set.range T) with hK₀
  set E' : IntermediateField aux_sym_7787 Ω := IntermediateField.adjoin aux_sym_7787 (Set.range b ∪ a '' (K₀ : Set F)) with h_step_42058
  have h_step_36039 : ∀ e, b e ∈ E' := fun e => IntermediateField.subset_adjoin _ _ (Or.inl ⟨e, rfl⟩)
  have h_step_52434 : ∀ k : K₀, a k ∈ E' := fun k => IntermediateField.subset_adjoin _ _ (Or.inr ⟨k, k.2, rfl⟩)
  let j₁ : E →+* E' := (b : E →+* Ω).codRestrict E' h_step_36039
  letI : Algebra E E' := j₁.toAlgebra
  haveI : IsScalarTower aux_sym_7787 E E' := IsScalarTower.of_algebraMap_eq fun c => Subtype.ext (by
    change algebraMap aux_sym_7787 Ω c = b (algebraMap aux_sym_7787 E c)
    exact (b.commutes c).symm)
  have aux_sym_4786 : ∀ i, T i ∈ K₀ := fun i => IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
  let T' : Fin g → E' := fun i => ⟨a (T i), h_step_52434 ⟨T i, aux_sym_4786 i⟩⟩
  have aux_sym_4200 : ∀ P : MvPolynomial (Fin g) E, algebraMap E' Ω (MvPolynomial.aeval T' P) =
      ∑ d ∈ P.support, b (P.coeff d) * ∏ i ∈ d.support, a (T i) ^ d i := by
    intro P
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
    simp only [map_sum, map_mul, map_prod, map_pow]
    rfl
  have h_step_11989 : ∀ P : MvPolynomial (Fin g) E,
      w (∑ d ∈ P.support, b (P.coeff d) * ∏ i ∈ d.support, a (T i) ^ d i) =
        P.support.sup fun d => aux_sym_6637 w b (P.coeff d) := by
    intro P
    letI : Algebra E Ω := (b : E →+* Ω).toAlgebra
    have h := h_step_41784 P
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq] at h
    exact h
  have hG' : AuxNs4021 (aux_sym_6637 w b) (w.comap (algebraMap E' Ω)) T' := fun P => by
    rw [Valuation.comap_apply, aux_sym_4200]
    exact h_step_11989 P
  have htop : IntermediateField.adjoin E (Set.range T') = ⊤ := by
    let Q : IntermediateField aux_sym_7787 Ω :=
      ((IntermediateField.adjoin E (Set.range T')).restrictScalars aux_sym_7787).map E'.val
    have h_step_4604 : ∀ i, a (T i) ∈ Q := fun i => (IntermediateField.mem_map _).2
      ⟨T' i, (IntermediateField.mem_restrictScalars aux_sym_7787).2 (IntermediateField.subset_adjoin E _ ⟨i, rfl⟩), rfl⟩
    have h_step_32267 : K₀.map a ≤ Q := by
      rw [hK₀, IntermediateField.adjoin_map]
      exact IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩; exact h_step_4604 i)
    have h_step_4984 : E' ≤ Q := IntermediateField.adjoin_le_iff.2 (Set.union_subset
      (by
        rintro _ ⟨e, rfl⟩
        exact (IntermediateField.mem_map _).2 ⟨algebraMap E E' e,
          (IntermediateField.mem_restrictScalars aux_sym_7787).2 ((IntermediateField.adjoin E (Set.range T')).algebraMap_mem e),
          rfl⟩)
      (by rintro _ ⟨k, hk, rfl⟩; exact h_step_32267 ⟨k, hk, rfl⟩))
    refine eq_top_iff.2 fun e _ => ?_
    obtain ⟨m, hm, h_step_2717⟩ := (IntermediateField.mem_map _).1 (h_step_4984 e.2)
    have h_step_24708 : m = e := Subtype.ext h_step_2717
    rw [← h_step_24708]
    exact (IntermediateField.mem_restrictScalars aux_sym_7787).1 hm
  let aux_sym_9925 : K₀ →+* E' := ((a : F →+* Ω).comp (algebraMap K₀ F)).codRestrict E' h_step_52434
  letI : Algebra K₀ E' := aux_sym_9925.toAlgebra
  have hb : ∀ k, algebraMap E' Ω (aux_sym_9925 k) = a k := fun k => rfl
  have hb' : ∀ k, ((aux_sym_9925 k : E') : Ω) = a k := fun k => rfl
  have hP' := AuxNs5058.aux_lem_31934 _ _ _ _ _ _ _ _ hP
  have hcomp : IsCompositumInternal (algebraMap K₀ F) (algebraMap K₀ E') (a : F →+* Ω) (algebraMap E' Ω) := by
    refine ⟨RingHom.ext fun k => rfl, fun n x hx => ?_, ?_⟩
    · letI := (a : F →+* Ω).toAlgebra
      rw [Fintype.linearIndependent_iff] at hx ⊢
      have key := AuxNs5058.aux_lem_6902 aux_sym_7787 E F Ω b a K₀ hP' n (fun j => algebraMap E' Ω (x j))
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
  have h_step_40408 : AuxNs6535 E' w (a y) := AuxNs5058.aux_lem_13416 K₀ F E' Ω a (aux_sym_6637 w a) w y hcomp (fun _ => rfl) hy
  refine ⟨fun x _ hx => ?_, fun aux_sym_7039 => ?_⟩
  · set R : Subring Ω := Subring.closure (a '' {x | w (a x) ≤ 1} ∪ b '' {x | w (b x) ≤ 1})
    have aux_sym_8159 : ∀ P : MvPolynomial (Fin g) E, (∀ d, aux_sym_6637 w b (P.coeff d) ≤ 1) →
        algebraMap E' Ω (MvPolynomial.aeval T' P) ∈ R := by
      intro P hP
      rw [aux_sym_4200]
      refine R.sum_mem fun d _ => R.mul_mem (Subring.subset_closure (Or.inr ⟨P.coeff d, hP d, rfl⟩)) ?_
      exact R.prod_mem fun i _ => R.pow_mem (Subring.subset_closure (Or.inl ⟨T i, hT.frame.mem i, rfl⟩)) _
    have hyv : w (a y) ≤ 1 := le_of_valuation_poly_lem_9 (aux_sym_6637 w a) (minpoly.monic hy.1) hy.2.2.1 (minpoly.aeval _ _)
    have hgen : ∀ z ∈ insert (a y) {z ∈ Set.range (algebraMap E' Ω) | w z ≤ 1}, ∃ β ∈ R, w β = 1 ∧ z * β ∈ R := by
      rintro z (rfl | ⟨⟨e, rfl⟩, he⟩)
      · exact ⟨1, R.one_mem, map_one w, by rw [mul_one]; exact Subring.subset_closure (Or.inl ⟨y, hyv, rfl⟩)⟩
      · obtain ⟨A, B, hAB, hB1, heq⟩ := mvpoly_coeff_le_of_intermediate_field_lem (aux_sym_6637 w b) (w.comap (algebraMap E' Ω)) T' hG' htop e he
        refine ⟨_, aux_sym_8159 B fun d => (hAB d).2, hB1, ?_⟩
        rw [← map_mul, heq]
        exact aux_sym_8159 A fun d => (hAB d).1
    obtain ⟨α, hα, β, hβ, h_step_49006, h_step_18680⟩ := h_step_6700 E' Ω w (a y) h_step_40408 x hx
    obtain ⟨β₁, hβ₁, h_step_43861, h_step_34574⟩ := subring_eq_of_valuation_nnreal_lem w R _ hgen α hα
    obtain ⟨β₂, h_step_44594, h_step_30730, h_step_39962⟩ := subring_eq_of_valuation_nnreal_lem w R _ hgen β hβ
    refine ⟨α * β₁ * β₂, R.mul_mem h_step_34574 h_step_44594, β * β₂ * β₁, R.mul_mem h_step_39962 hβ₁, ?_, ?_⟩
    · rw [map_mul, map_mul, h_step_49006, h_step_43861, h_step_30730, one_mul, one_mul]
    · rw [← h_step_18680]
      ring
  · have h_step_15831 := (hF.aux_sym_589 E E' g T' s (aux_sym_6637 w b) (w.comap (algebraMap E' Ω)) aux_sym_7039 htop hG').1
    exact (hF.aux_sym_933 E' Ω s w (a y) h_step_15831 h_step_40408).1

end aux_sym_5167.aux_sym_6953.AuxNs4104
