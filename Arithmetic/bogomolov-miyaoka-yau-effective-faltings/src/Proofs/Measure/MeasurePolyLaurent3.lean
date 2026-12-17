import Proofs.LaurentSeries.LaurentAlgHomSubalgebraEq
import Proofs.Measure.MeasureIntegralMvpoly7

noncomputable section

namespace aux_sym_5167.aux_sym_7962.aux_sym_3661

open MeasureTheory Set Filter Topology Metric Polynomial
open scoped LaurentSeries ENNReal ComplexOrder
open AuxNs3968 AuxNs5282
open AuxNs5459 (AuxStruct22 aux_sym_1914)
open AuxNs3968 AuxNs5282
open AuxNs5459 (AuxStruct22 aux_sym_1914)

namespace AuxNs3757

def aux_decl_38 (Q : ℂ[X]) (n : ℤ) : ℂ := if 0 ≤ n then Q.coeff n.toNat else 0

def sig (p Z : ℂ⸨X⸩) (n : ℤ) : ℂ := -(Z * p ^ (-n - 1)).coeff (-1)

def conv (P : ℂ[X]) (R : ℤ → ℂ) (n : ℤ) : ℂ :=
  ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * R (n - i)

lemma aux_lem_29068 {P Q : ℂ[X]} (h : aux_decl_38 P = aux_decl_38 Q) : P = Q := by
  ext n
  have := congrFun h n
  simpa [aux_decl_38] using this

lemma eq_zero_of_poly_complex_lem_7 (Q : ℂ[X]) {n : ℤ} (h : n < 0) : aux_decl_38 Q n = 0 := by
  simp [aux_decl_38, not_le.mpr h]

lemma eq_zero_of_poly_complex_lem_2 (Q : ℂ[X]) {n : ℤ} (h : (Q.natDegree : ℤ) < n) : aux_decl_38 Q n = 0 := by
  unfold aux_decl_38
  split_ifs with h0
  · apply Polynomial.coeff_eq_zero_of_natDegree_lt; omega
  · rfl

lemma sum_eq_of_poly_complex_lem {ι : Type} (s : Finset ι) (P : ι → ℂ[X]) :
    aux_decl_38 (∑ i ∈ s, P i) = ∑ i ∈ s, aux_decl_38 (P i) := by
  funext n
  simp only [aux_decl_38, Finset.sum_apply]
  split_ifs <;> simp [Polynomial.finsetSum_coeff]

lemma eq_of_poly_complex_lem_19 (P Q : ℂ[X]) : conv P (aux_decl_38 Q) = aux_decl_38 (P * Q) := by
  funext n
  unfold conv
  rcases lt_or_ge n 0 with hn | hn
  · rw [eq_zero_of_poly_complex_lem_7 _ hn]
    apply Finset.sum_eq_zero
    intro i _
    rw [eq_zero_of_poly_complex_lem_7 _ (by omega), mul_zero]
  · lift n to ℕ using hn
    have hP : P * Q = (∑ i ∈ Finset.range (P.natDegree + 1), C (P.coeff i) * X ^ i) * Q := by
      rw [← Polynomial.as_sum_range_C_mul_X_pow P]
    simp only [aux_decl_38, Nat.cast_nonneg, if_true, Int.toNat_natCast]
    rw [hP, Finset.sum_mul, Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
    split_ifs with h1 h2 h2
    · congr 2; omega
    · omega
    · omega
    · simp

lemma eq_of_poly_complex_lem_6 (P : ℂ[X]) (R S : ℤ → ℂ) : conv P (R - S) = conv P R - conv P S := by
  funext n
  simp [conv, mul_sub, Finset.sum_sub_distrib]

lemma eq_zero_of_poly_complex_lem_6 (P : ℂ[X]) : conv P 0 = 0 := by
  funext n
  simp [conv]

lemma eq_zero_of_poly_complex_lem {D : ℂ[X]} (hD : D ≠ 0) {S : ℤ → ℂ} (N : ℤ) (hS : ∀ n, N ≤ n → S n = 0)
    (h : conv D S = 0) : S = 0 := by
  classical
  by_contra aux_sym_8036
  have hex : ∃ m, S m ≠ 0 := by
    by_contra h'
    push_neg at h'
    exact aux_sym_8036 (funext h')
  obtain ⟨M, hM, h_step_3182⟩ := Int.exists_greatest_of_bdd (P := fun m => S m ≠ 0)
    ⟨N, fun m hm => by
      by_contra hlt
      push_neg at hlt
      exact hm (hS m hlt.le)⟩ hex
  have hc := congrFun h (M + D.natDegree)
  unfold conv at hc
  rw [Finset.sum_range_succ, Finset.sum_eq_zero, zero_add, add_sub_cancel_right] at hc
  · exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hD) hM hc
  · intro i hi
    rw [Finset.mem_range] at hi
    have : S (M + D.natDegree - i) = 0 := by
      by_contra hc'
      have := h_step_3182 _ hc'
      omega
    rw [this, mul_zero]

lemma poly_complex_eq_lem_2 (R : ℤ → ℂ) (N : ℕ) (h1 : ∀ n < 0, R n = 0) (h2 : ∀ n : ℤ, N ≤ n → R n = 0) :
    ∃ Q : ℂ[X], aux_decl_38 Q = R := by
  classical
  refine ⟨∑ i ∈ Finset.range N, C (R i) * X ^ i, funext fun n => ?_⟩
  unfold aux_decl_38
  split_ifs with hn
  · rw [Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
    split_ifs with h
    · congr; omega
    · rw [Finset.mem_range] at h
      exact (h2 n (by omega)).symm
  · exact (h1 n (by omega)).symm

lemma ne_zero_of_laurent_complex_lem {j : ℕ} {y : ℂ⸨X⸩} (h : AuxNs2916 j y) : y ≠ 0 ∧ y.order = -(j : ℤ) := by
  have aux_sym_8036 : y ≠ 0 := by
    intro h0
    have := h.1
    rw [h0] at this
    simp at this
  refine ⟨aux_sym_8036, le_antisymm
    (HahnSeries.order_le_of_coeff_ne_zero (by rw [h.1]; exact one_ne_zero)) ?_⟩
  by_contra hlt
  push_neg at hlt
  have hl := HahnSeries.leadingCoeff_ne_zero.mpr aux_sym_8036
  rw [HahnSeries.leadingCoeff_eq] at hl
  exact hl (h.2 _ hlt)

lemma eq_of_laurent_complex_lem_4 {x : ℂ⸨X⸩} (hx : x ≠ 0) (m : ℤ) : (x ^ m).order = m * x.order := by
  have key : ∀ n : ℕ, (x ^ n).order = n * x.order := fun n => by
    simp [HahnSeries.order_pow, nsmul_eq_mul]
  rcases Int.eq_nat_or_neg m with ⟨n, rfl | rfl⟩
  · simpa using key n
  · rw [zpow_neg, zpow_natCast]
    have hp : x ^ n ≠ 0 := pow_ne_zero _ hx
    have h1 := HahnSeries.order_mul hp (inv_ne_zero hp)
    rw [mul_inv_cancel₀ hp, HahnSeries.order_one, key n] at h1
    push_cast
    linarith

section
variable {p : ℂ⸨X⸩}

lemma eq_of_laurent_complex_lem_3 (Z W : ℂ⸨X⸩) : sig p (Z - W) = sig p Z - sig p W := by
  funext n
  simp [sig, sub_mul, HahnSeries.coeff_sub]
  ring

lemma sum_lem_11 {ι : Type} (s : Finset ι) (Z : ι → ℂ⸨X⸩) :
    sig p (∑ i ∈ s, Z i) = ∑ i ∈ s, sig p (Z i) := by
  funext n
  simp [sig, Finset.sum_mul, HahnSeries.coeff_sum, Finset.sum_apply]

lemma laurent_alg_hom_eq_lem_21 (c : ℂ) (Z : ℂ⸨X⸩) (n : ℤ) :
    (algebraMap ℂ ℂ⸨X⸩ c * Z).coeff n = c * Z.coeff n := by
  rw [HahnSeries.algebraMap_apply']
  simp [HahnSeries.ofPowerSeries_C, HahnSeries.C_apply]

lemma laurent_alg_hom_eq_lem_29 (c : ℂ) (W : ℂ⸨X⸩) (n : ℤ) :
    sig p (algebraMap ℂ ℂ⸨X⸩ c * W) n = c * sig p W n := by
  unfold sig
  rw [mul_assoc, laurent_alg_hom_eq_lem_21]
  ring

lemma eq_of_laurent_complex_lem_6 (hp : p ≠ 0) (i : ℕ) (Z : ℂ⸨X⸩) (n : ℤ) :
    sig p (p ^ i * Z) n = sig p Z (n - i) := by
  unfold sig
  rw [mul_comm (p ^ i) Z, mul_assoc, ← zpow_natCast, ← zpow_add₀ hp]
  congr 4
  ring

lemma aeval_eq_of_poly_laurent_lem (hp : p ≠ 0) (P : ℂ[X]) (Z : ℂ⸨X⸩) : sig p (aeval p P * Z) = conv P (sig p Z) := by
  funext n
  rw [Polynomial.aeval_eq_sum_range, Finset.sum_mul, sum_lem_11, Finset.sum_apply]
  unfold conv
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Algebra.smul_def, mul_assoc, laurent_alg_hom_eq_lem_29, eq_of_laurent_complex_lem_6 hp]

lemma eq_zero_of_laurent_complex_lem {k : ℕ} (hp : p ≠ 0) (hk : 0 < k) (h_step_26621 : p.order = -(k : ℤ)) (Z : ℂ⸨X⸩) :
    ∃ N : ℕ, ∀ n : ℤ, (N : ℤ) ≤ n → sig p Z n = 0 := by
  by_cases aux_sym_5944 : Z = 0
  · exact ⟨0, fun n _ => by simp [sig, aux_sym_5944]⟩
  refine ⟨(-Z.order).toNat, fun n hn => ?_⟩
  unfold sig
  rw [neg_eq_zero]
  apply HahnSeries.coeff_eq_zero_of_lt_order
  rw [HahnSeries.order_mul aux_sym_5944 (zpow_ne_zero _ hp), eq_of_laurent_complex_lem_4 hp, h_step_26621]
  have aux_sym_6640 : (1 : ℤ) ≤ k := by exact_mod_cast hk
  have h0 : -Z.order ≤ n := by omega
  have h1 : 0 ≤ n := by omega
  have : (n + 1) * 1 ≤ (n + 1) * (k : ℤ) := mul_le_mul_of_nonneg_left aux_sym_6640 (by omega)
  nlinarith

lemma eq_zero_of_laurent_subalgebra_lem {A : Subalgebra ℂ ℂ⸨X⸩} {ω : ℂ⸨X⸩} (h_step_47421 : p ∈ A)
    (hω : ∀ y ∈ A, (y * ω).coeff (-1) = 0) {y : ℂ⸨X⸩} (hy : y ∈ A) {n : ℤ} (hn : n < 0) :
    sig p (y * ω) n = 0 := by
  unfold sig
  obtain ⟨t, ht⟩ : ∃ t : ℕ, -n - 1 = t := ⟨(-n - 1).toNat, by omega⟩
  rw [ht, zpow_natCast, neg_eq_zero, mul_right_comm]
  exact hω _ (A.mul_mem hy (A.pow_mem h_step_47421 t))

end

lemma aux_lem_9633 {P Q : ℂ[X]} (h : ∀ᶠ T in cofinite, P.eval T = Q.eval T) : P = Q := by
  apply Polynomial.eq_of_infinite_eval_eq
  have := (Filter.eventually_cofinite.mp h).infinite_compl
  simpa [Set.compl_setOf] using this

lemma eventually_eq_of_laurent_subalgebra_lem (fl : polyLaurentSubalgebraDef_2) {A : Subalgebra ℂ ℂ⸨X⸩} {γ k : ℕ} {φ f : A} (hA : AuxNs923 A γ)
    (hk : 0 < k) (hφ : AuxNs2916 k φ.1) (hf : AuxNs2916 (k + 1) f.1) :
    ∀ᶠ T in cofinite, (aux_sym_8060 φ T).ncard = k := by
  obtain ⟨-, ⟨c, hc, -⟩, -, hu⟩ := fl A γ k φ f hA hk hφ hf
  obtain ⟨hsep, aux_sym_3246⟩ := hu 0 (c, Fin.elim0) hc
  refine hsep.mono fun T hT => ?_
  obtain ⟨-, aux_sym_8921, hbij⟩ := aux_sym_3246 T
  rw [(hbij hT).ncard_eq, Set.ncard_eq_toFinset_card', Set.toFinset_card,
    Polynomial.card_rootSet_eq_natDegree hT (IsAlgClosed.splits _), aux_sym_8921]

lemma trace (tr : polyLaurentSubalgebraDef) {A : Subalgebra ℂ ℂ⸨X⸩} {γ k : ℕ} {φ f : A} (hA : AuxNs923 A γ)
    (hk : 0 < k) (hφ : AuxNs2916 k φ.1) (hf : AuxNs2916 (k + 1) f.1) (y : A) :
    ∃ Q : ℂ[X], (∀ T, (aux_sym_8060 φ T).ncard = k → ∑ᶠ x ∈ aux_sym_8060 φ T, x y = Q.eval T) ∧
      sig φ.1 (y.1 * aux_sym_1508 φ.1) = aux_decl_38 Q := by
  obtain ⟨Q, h1, h2⟩ := tr A γ k φ f y hA hk hφ hf
  refine ⟨Q, h1, funext fun n => ?_⟩
  simp only [sig, aux_decl_38, h2 n]
  split_ifs <;> simp

lemma aux_sym_5360 {A : Subalgebra ℂ ℂ⸨X⸩} {γ k : ℕ} (aux_sym_8265 : laurentSubalgebraComplexDef_3) (hA : AuxNs923 A γ) (hk : 0 < k)
    {p : ℂ⸨X⸩} (hp : AuxNs2916 k p) (w : ℂ⸨X⸩)
    (h : ∀ y ∈ A, ∀ m : ℤ, (w * y * p ^ m).coeff (-1) = 0) : w = 0 := by
  by_contra hw
  obtain ⟨hp0, hpo⟩ := ne_zero_of_laurent_complex_lem hp
  set o := w.order with ho
  set M : ℕ := o.natAbs + 2 * γ with hM
  have aux_sym_6640 : (1 : ℤ) ≤ k := by exact_mod_cast hk
  have habs : (o.natAbs : ℤ) = |o| := Int.natCast_natAbs o
  have h_step_25904 : -|o| ≤ o := neg_abs_le o
  have h_step_22929 : (M : ℤ) = |o| + 2 * γ := by rw [hM]; push_cast; ring
  have aux_sym_7333 : (0 : ℤ) ≤ M := by positivity
  have hMk : (M : ℤ) ≤ k * M := by nlinarith
  have hj : 0 ≤ 1 + o + k * M := by nlinarith [abs_nonneg o]
  have hj2 : ((2 * γ : ℕ) : ℤ) ≤ 1 + o + k * M := by push_cast; nlinarith [abs_nonneg o]
  obtain ⟨y, hyA, hy⟩ := (aux_sym_8265.2 A γ hA).1 (1 + o + k * M).toNat (by omega)
  obtain ⟨hy0, hyo⟩ := ne_zero_of_laurent_complex_lem hy
  have aux_sym_2439 : p ^ (-(M : ℤ)) ≠ 0 := zpow_ne_zero _ hp0
  have hu0 : y * p ^ (-(M : ℤ)) ≠ 0 := mul_ne_zero hy0 aux_sym_2439
  have h_step_26621 : w.order + (y * p ^ (-(M : ℤ))).order = -1 := by
    rw [HahnSeries.order_mul hy0 aux_sym_2439, eq_of_laurent_complex_lem_4 hp0, hyo, hpo, Int.toNat_of_nonneg hj]
    ring
  have hc := HahnSeries.coeff_mul_order_add_order w (y * p ^ (-(M : ℤ)))
  rw [h_step_26621, ← mul_assoc, h y hyA _] at hc
  exact mul_ne_zero (HahnSeries.leadingCoeff_ne_zero.mpr hw)
    (HahnSeries.leadingCoeff_ne_zero.mpr hu0) hc.symm

lemma aux_decl_21 : auxDef_9316 := by
  intro e tr A γ k φ f ω hA hk hφ hf
  classical
  obtain ⟨h_step_1004, h_step_44134⟩ := ne_zero_of_laurent_complex_lem hφ
  have aux_sym_398 := eventually_eq_of_laurent_subalgebra_lem e.fld_1465 hA hk hφ hf
  have hφA : φ.1 ∈ A := φ.2
  refine ⟨fun hω => ⟨?_, ?_⟩, ?_⟩
  · intro D hD
    obtain ⟨b, c, hb, hc, h_step_8739⟩ := hD
    have hD0 : D ≠ 0 := by
      obtain ⟨⟨D₀, ⟨h_step_53976, h_step_19176⟩, -⟩, -, h3, -⟩ := e.aux_sym_7593 A γ k φ f hA hk hφ hf
      obtain ⟨c', hc', h'⟩ := h3 D₀ b h_step_19176 hb
      intro hDz
      have h0 : C c' * D₀ = 0 := aux_lem_9633 ((h_step_8739.and aux_sym_398).mono fun T hT => by
        rw [eval_mul, eval_C, ← h' T hT.2, hT.1, hDz]
        simp)
      rcases mul_eq_zero.mp h0 with h | h
      · exact hc' (Polynomial.C_eq_zero.mp h)
      · exact h_step_53976.ne_zero h
    choose aux_sym_1065 h_step_31524 h_step_22600 using fun y : A => trace tr hA hk hφ hf y
    let G : Matrix (Fin k) (Fin k) ℂ[X] := Matrix.of fun i i' => aux_sym_1065 (b i * b i')
    have aux_sym_6395 : G.det = C c * D := aux_lem_9633 ((h_step_8739.and aux_sym_398).mono fun T hT => by
      rw [eval_mul, eval_C, ← hT.1, ← Polynomial.coe_evalRingHom, RingHom.map_det]
      unfold aux_decl_156
      congr 1
      ext i i'
      simp only [G, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
        Polynomial.coe_evalRingHom]
      rw [← h_step_31524 _ T hT.2]
      simp_rw [map_mul])
    have aux_sym_6589 : ∀ i, ∃ V : ℂ[X], aux_decl_38 V = sig φ.1 ((b i).1 * ω) := fun i => by
      obtain ⟨N, hN⟩ := eq_zero_of_laurent_complex_lem h_step_1004 hk h_step_44134 ((b i).1 * ω)
      exact poly_complex_eq_lem_2 _ N (fun n hn => eq_zero_of_laurent_subalgebra_lem hφA hω (b i).2 hn) hN
    choose v aux_sym_6589 using aux_sym_6589
    let p : Fin k → ℂ[X] := C c⁻¹ • Matrix.vecMul v G.adjugate
    have h_step_7780 : ∀ i, ∑ i', p i' * G i' i = D * v i := by
      intro i
      have h1 : Matrix.vecMul p G = D • v := by
        simp only [p, Matrix.smul_vecMul, Matrix.vecMul_vecMul, Matrix.adjugate_mul, aux_sym_6395,
          Matrix.vecMul_smul, Matrix.vecMul_one, smul_smul]
        rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ hc, C_1, one_mul]
      have := congrFun h1 i
      simpa [Matrix.vecMul, dotProduct] using this
    refine ⟨∑ i, aeval φ (p i) * b i, hD0, ?_⟩
    have ha : ((∑ i, aeval φ (p i) * b i : A) : ℂ⸨X⸩) = ∑ i, aeval φ.1 (p i) * (b i).1 := by
      rw [AddSubmonoidClass.coe_finsetSum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Subalgebra.coe_mul, Polynomial.aeval_subalgebra_coe]
    rw [ha, Polynomial.aeval_subalgebra_coe, ← sub_eq_zero]
    set w := (∑ i, aeval φ.1 (p i) * (b i).1) * aux_sym_1508 φ.1 - aeval φ.1 D * ω with hw
    have hwb : ∀ i, sig φ.1 (w * (b i).1) = 0 := by
      intro i
      have e1 : w * (b i).1 = ∑ i', aeval φ.1 (p i') * ((b i' * b i).1 * aux_sym_1508 φ.1)
          - aeval φ.1 D * ((b i).1 * ω) := by
        rw [hw, sub_mul, Finset.sum_mul, Finset.sum_mul]
        congr 1
        · refine Finset.sum_congr rfl fun i' _ => ?_
          rw [Subalgebra.coe_mul]
          ring
        · ring
      have e2 : ∀ i', sig φ.1 (aeval φ.1 (p i') * ((b i' * b i).1 * aux_sym_1508 φ.1)) =
          aux_decl_38 (p i' * G i' i) := by
        intro i'
        rw [aeval_eq_of_poly_laurent_lem h_step_1004, h_step_22600, eq_of_poly_complex_lem_19]
        try rfl
      rw [e1, eq_of_laurent_complex_lem_3, sum_lem_11, Finset.sum_congr rfl fun i' _ => e2 i', ← sum_eq_of_poly_complex_lem, h_step_7780,
        aeval_eq_of_poly_laurent_lem h_step_1004, ← aux_sym_6589 i, eq_of_poly_complex_lem_19, sub_self]
    apply aux_sym_5360 e.aux_sym_4016 hA hk hφ
    intro y hy m
    obtain ⟨q, hq, -⟩ := hb ⟨y, hy⟩
    have hy' : y = ∑ j, aeval φ.1 (q j) * (b j).1 := by
      have := congrArg Subtype.val hq
      rw [AddSubmonoidClass.coe_finsetSum] at this
      refine Eq.trans this ?_
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Subalgebra.coe_mul, Polynomial.aeval_subalgebra_coe]
    have hs : sig φ.1 (w * y) = 0 := by
      rw [hy', Finset.mul_sum, sum_lem_11]
      apply Finset.sum_eq_zero
      intro j _
      rw [show w * (aeval φ.1 (q j) * (b j).1) = aeval φ.1 (q j) * (w * (b j).1) by ring,
        aeval_eq_of_poly_laurent_lem h_step_1004, hwb j, eq_zero_of_poly_complex_lem_6]
    have h2 := congrFun hs (-m - 1)
    simp only [sig, Pi.zero_apply, neg_eq_zero] at h2
    rwa [show -(-m - 1) - 1 = m by ring] at h2
  · rintro a D y ⟨hD0, hrep⟩
    rw [Polynomial.aeval_subalgebra_coe] at hrep
    obtain ⟨P, hP1, hP2⟩ := trace tr hA hk hφ hf (y * a)
    obtain ⟨N, hN⟩ := eq_zero_of_laurent_complex_lem h_step_1004 hk h_step_44134 (y.1 * ω)
    obtain ⟨Q, hQ⟩ := poly_complex_eq_lem_2 (sig φ.1 (y.1 * ω)) N (fun n hn => eq_zero_of_laurent_subalgebra_lem hφA hω y.2 hn) hN
    have e1 : (y * a).1 * aux_sym_1508 φ.1 = aeval φ.1 D * (y.1 * ω) := by
      rw [Subalgebra.coe_mul, mul_assoc, hrep]
      ring
    have h_step_23041 : P = D * Q := aux_lem_29068 (by rw [← hP2, e1, aeval_eq_of_poly_laurent_lem h_step_1004, ← hQ, eq_of_poly_complex_lem_19])
    refine ⟨Q, ?_, ?_⟩
    · have h0 := congrFun hQ 0
      simp only [aux_decl_38, le_refl, if_true, sig] at h0
      rw [div_eq_mul_inv, ← zpow_neg_one]
      simpa using h0
    · refine aux_sym_398.mono fun T hT => ?_
      rw [← eval_mul, ← h_step_23041, ← hP1 T hT]
      simp_rw [map_mul]
  · rintro a D ⟨hD0, hrep⟩ h_step_19043 y hy
    rw [Polynomial.aeval_subalgebra_coe] at hrep
    obtain ⟨Q, hQ⟩ := h_step_19043 ⟨y, hy⟩
    obtain ⟨P, hP1, hP2⟩ := trace tr hA hk hφ hf (⟨y, hy⟩ * a)
    have h_step_23041 : P = D * Q := aux_lem_9633 ((aux_sym_398.and hQ).mono fun T hT => by
      rw [eval_mul, ← hT.2, ← hP1 T hT.1]
      simp_rw [map_mul])
    have e1 : ((⟨y, hy⟩ * a : A) : ℂ⸨X⸩) * aux_sym_1508 φ.1 = aeval φ.1 D * (y * ω) := by
      show y * a.1 * aux_sym_1508 φ.1 = _
      rw [mul_assoc, hrep]
      ring
    obtain ⟨N, hN⟩ := eq_zero_of_laurent_complex_lem h_step_1004 hk h_step_44134 (y * ω)
    have hz : sig φ.1 (y * ω) - aux_decl_38 Q = 0 := by
      apply eq_zero_of_poly_complex_lem hD0 (max (N : ℤ) ((Q.natDegree : ℤ) + 1))
      · intro n hn
        simp only [Pi.sub_apply]
        rw [hN n (by omega), eq_zero_of_poly_complex_lem_2 Q (by omega), sub_zero]
      · rw [eq_of_poly_complex_lem_6, ← aeval_eq_of_poly_laurent_lem h_step_1004, ← e1, hP2, eq_of_poly_complex_lem_19, h_step_23041, sub_self]
    have h1 := congrFun hz (-1)
    simp only [Pi.sub_apply, Pi.zero_apply, eq_zero_of_poly_complex_lem_7 Q (show (-1 : ℤ) < 0 by norm_num), sub_zero,
      sig] at h1
    simpa using h1

end AuxNs3757


theorem AuxNs3757 : auxDef_9316 := by
  exact aux_sym_5167.aux_sym_7962.aux_sym_3661.AuxNs3757.aux_decl_21

end aux_sym_5167.aux_sym_7962.aux_sym_3661
