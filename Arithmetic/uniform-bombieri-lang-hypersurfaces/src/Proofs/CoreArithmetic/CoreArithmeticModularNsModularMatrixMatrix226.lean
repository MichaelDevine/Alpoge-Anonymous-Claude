module

public import Proofs.AbelianHeights.CorollariesAbelianHeights732

@[expose] public section

namespace Corollaries.CoreArithmeticModularNs

open Matrix MulAction

open scoped MatrixGroups Classical

section h_step_hyp_57510

variable {F : Type*} [Field F]

noncomputable def matrixMatrixDef_226 (A : Matrix (Fin 2) (Fin 2) F) :
    Matrix (Fin 2) (Fin 2) F :=
  A - (A.trace / 2) • 1

def IsMatrixMatrixNeZeroPred2 (A : Matrix (Fin 2) (Fin 2) F) : Prop :=
  A 0 1 ≠ 0 ∨ A 1 0 ≠ 0 ∨ A 0 0 ≠ A 1 1

lemma core_arithmetic_eq_of_matrix_lem_670 (h2 : (2 : F) ≠ 0) (A : Matrix (Fin 2) (Fin 2) F) :
    matrixMatrixDef_226 A = !![(A 0 0 - A 1 1) / 2, A 0 1; A 1 0, (A 1 1 - A 0 0) / 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matrixMatrixDef_226, trace_fin_two] <;> field_simp <;> ring

lemma core_arithmetic_eq_zero_of_matrix_lem (h2 : (2 : F) ≠ 0) (A : Matrix (Fin 2) (Fin 2) F) :
    (matrixMatrixDef_226 A).trace = 0 := by
  rw [core_arithmetic_eq_of_matrix_lem_670 h2, trace_fin_two_of]
  ring

lemma matrix_eq_lem_2114 (A : Matrix (Fin 2) (Fin 2) F) :
    A = (A.trace / 2) • (1 : Matrix (Fin 2) (Fin 2) F) + matrixMatrixDef_226 A := by
  simp [matrixMatrixDef_226]

lemma core_arithmetic_eq_of_matrix_lem_210 (A : Matrix (Fin 2) (Fin 2) F) :
    A * matrixMatrixDef_226 A = matrixMatrixDef_226 A * A := by
  simp [matrixMatrixDef_226, mul_sub, sub_mul]

lemma matrix_det_eq_lem_362 {J : Matrix (Fin 2) (Fin 2) F} (matrix_eq_zero_lem_168 : J.trace = 0) :
    J * J = (-J.det) • (1 : Matrix (Fin 2) (Fin 2) F) := by
  rw [trace_fin_two] at matrix_eq_zero_lem_168
  have h_step_hyp_13094 : J 1 1 = -J 0 0 := by linear_combination matrix_eq_zero_lem_168
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, det_fin_two, h_step_hyp_13094] <;> ring

lemma core_arithmetic_eq_of_matrix_lem_74 (h2 : (2 : F) ≠ 0) {A J : Matrix (Fin 2) (Fin 2) F}
    (hA : IsMatrixMatrixNeZeroPred2 A) (matrix_eq_zero_lem_168 : J.trace = 0) (hc : A * J = J * A) :
    ∃ c : F, J = c • matrixMatrixDef_226 A := by
  rw [trace_fin_two] at matrix_eq_zero_lem_168
  have h_step_hyp_13094 : J 1 1 = -J 0 0 := by linear_combination matrix_eq_zero_lem_168
  have matrix_linear_eq_lem_8896 := congrFun (congrFun hc 0) 0
  have h_eq_hyp_6922 := congrFun (congrFun hc 0) 1
  have artin_galois_ne_zero_lem_828 := congrFun (congrFun hc 1) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two, h_step_hyp_13094] at matrix_linear_eq_lem_8896 h_eq_hyp_6922 artin_galois_ne_zero_lem_828
  rw [core_arithmetic_eq_of_matrix_lem_670 h2]
  rcases hA with hb | hc' | hd
  · refine ⟨J 0 1 / A 0 1, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h_step_hyp_13094] <;> field_simp <;>
      (first
        | linear_combination h_eq_hyp_6922
        | linear_combination -h_eq_hyp_6922
        | linear_combination matrix_linear_eq_lem_8896)
  · refine ⟨J 1 0 / A 1 0, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h_step_hyp_13094] <;> field_simp <;>
      (first
        | linear_combination artin_galois_ne_zero_lem_828
        | linear_combination -artin_galois_ne_zero_lem_828
        | linear_combination matrix_linear_eq_lem_8896
        | linear_combination -matrix_linear_eq_lem_8896)
  · have hd' : A 0 0 - A 1 1 ≠ 0 := sub_ne_zero.mpr hd
    refine ⟨2 * J 0 0 / (A 0 0 - A 1 1), ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h_step_hyp_13094] <;> field_simp <;>
      (first
        | linear_combination artin_galois_ne_zero_lem_828
        | linear_combination -artin_galois_ne_zero_lem_828
        | linear_combination h_eq_hyp_6922
        | linear_combination -h_eq_hyp_6922
        | ring)

end h_step_hyp_57510


section Modular

variable {p : ℕ} [Fact p.Prime]

lemma zmod_ne_zero_lem_142 (hp : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [CharP.cast_eq_zero_iff (ZMod p) p] at h'
  have := Nat.le_of_dvd (by norm_num) h'
  have := (Fact.out : p.Prime).two_le
  omega

lemma zmod_eq_lem_1022 {g : GL (Fin 2) (ZMod p)}
    (hg : g ∈ Subgroup.center (GL (Fin 2) (ZMod p))) : ∃ a : ZMod p, g.1 = a • 1 := by
  obtain ⟨a, ha⟩ := GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.mp hg
  exact ⟨a, by rw [← ha]; simp [Matrix.smul_one_eq_diagonal]⟩

lemma zmod_mem_lem_24 {g : GL (Fin 2) (ZMod p)} (a : ZMod p)
    (h : g.1 = a • 1) : g ∈ Subgroup.center (GL (Fin 2) (ZMod p)) := by
  rw [Subgroup.mem_center_iff]
  intro x
  ext1
  simp [h]

lemma core_arithmetic_prop_of_zmod_lem_38 {g : GL (Fin 2) (ZMod p)}
    (hg : g ∉ Subgroup.center (GL (Fin 2) (ZMod p))) : IsMatrixMatrixNeZeroPred2 g.1 := by
  by_contra h
  simp only [IsMatrixMatrixNeZeroPred2, not_or, not_not] at h
  obtain ⟨matrix_linear_le_lem_662, h_step_hyp_48100, hd⟩ := h
  apply hg
  refine zmod_mem_lem_24 (g.1 0 0) ?_
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matrix_linear_le_lem_662, h_step_hyp_48100, hd]

lemma matrix_zmod_eq_lem_40 {s : ZMod p} {T : Matrix (Fin 2) (Fin 2) (ZMod p)} (hT : T * T = 0)
    (k : ℕ) : (s • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + T) ^ (k + 1) =
      s ^ (k + 1) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) +
        (((k + 1 : ℕ) : ZMod p) * s ^ k) • T := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, Matrix.one_mul, Matrix.mul_one,
      hT, smul_zero, add_zero]
    push_cast
    module

lemma det_ne_zero_of_card_zmod_lem (hp : p ≠ 2) {G : Subgroup (GL (Fin 2) (ZMod p))}
    (hG : ¬ p ∣ Nat.card G) {g : GL (Fin 2) (ZMod p)} (h_le_hyp_13138 : g ∈ G)
    (hg : g ∉ Subgroup.center (GL (Fin 2) (ZMod p))) : (matrixMatrixDef_226 g.1).det ≠ 0 := by
  have h2 := zmod_ne_zero_lem_142 hp
  intro diff_det_eq_of_matrix_lem_6
  set T := matrixMatrixDef_226 g.1 with h_step_hyp_60652
  set s := g.1.trace / 2 with hs
  have hT : T * T = 0 := by
    rw [matrix_det_eq_lem_362 (core_arithmetic_eq_zero_of_matrix_lem h2 _), diff_det_eq_of_matrix_lem_6]
    simp
  have val_fld_2864 : T ≠ 0 := by
    intro h0
    apply hg
    refine zmod_mem_lem_24 s ?_
    rw [matrix_eq_lem_2114 g.1, ← h_step_hyp_60652, h0, add_zero]
  have hm := orderOf_pos g
  obtain ⟨k, hk⟩ : ∃ k, orderOf g = k + 1 := ⟨orderOf g - 1, by omega⟩
  have deriv_coeff_nat_deg_le_lem_6 := matrix_zmod_eq_lem_40 (s := s) hT k
  rw [← matrix_eq_lem_2114, ← hk] at deriv_coeff_nat_deg_le_lem_6
  have h1 : g.1 ^ orderOf g = 1 := by rw [← Units.val_pow_eq_pow_val, pow_orderOf_eq_one]; rfl
  rw [h1] at deriv_coeff_nat_deg_le_lem_6
  have matrix_linear_mem_lem_1702 := congrArg Matrix.trace deriv_coeff_nat_deg_le_lem_6
  rw [trace_add, trace_smul, trace_smul, core_arithmetic_eq_zero_of_matrix_lem h2, trace_one] at matrix_linear_mem_lem_1702
  simp only [Fintype.card_fin, smul_eq_mul, mul_zero, add_zero] at matrix_linear_mem_lem_1702
  have hs1 : s ^ orderOf g = 1 := by
    have h2' : ((2 : ℕ) : ZMod p) ≠ 0 := by exact_mod_cast h2
    exact mul_right_cancel₀ h2' (matrix_linear_mem_lem_1702.symm.trans (one_mul _).symm)
  have hs0 : s ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by omega)] at hs1
    exact zero_ne_one hs1
  rw [hs1, one_smul] at deriv_coeff_nat_deg_le_lem_6
  have hz : ((orderOf g : ZMod p) * s ^ k) • T = 0 := by
    rw [← add_right_inj (1 : Matrix (Fin 2) (Fin 2) (ZMod p)), add_zero]
    exact deriv_coeff_nat_deg_le_lem_6.symm
  rw [smul_eq_zero, mul_eq_zero] at hz
  rcases hz with (deriv_coeff_nat_deg_le_lem_6 | deriv_coeff_nat_deg_le_lem_6) | deriv_coeff_nat_deg_le_lem_6
  · rw [CharP.cast_eq_zero_iff (ZMod p) p] at deriv_coeff_nat_deg_le_lem_6
    apply hG
    have hdvd := orderOf_dvd_natCard (⟨g, h_le_hyp_13138⟩ : G)
    rw [Subgroup.orderOf_mk] at hdvd
    exact deriv_coeff_nat_deg_le_lem_6.trans hdvd
  · exact pow_ne_zero k hs0 deriv_coeff_nat_deg_le_lem_6
  · exact val_fld_2864 deriv_coeff_nat_deg_le_lem_6

noncomputable scoped instance h_step_hyp_43806 : Fintype (GaloisField p 2) := Fintype.ofFinite _

lemma zmod_eq_lem_184 (hp : p ≠ 2) (a : ZMod p) (ha : a ≠ 0) :
    ∃ c : GaloisField p 2, c * c = algebraMap (ZMod p) (GaloisField p 2) a := by
  have hchar : ringChar (GaloisField p 2) ≠ 2 := by
    rw [ringChar.eq (GaloisField p 2) p]
    exact hp
  have coeff_ne_zero_of_val_lem : algebraMap (ZMod p) (GaloisField p 2) a ≠ 0 :=
    (map_ne_zero (algebraMap (ZMod p) (GaloisField p 2))).mpr ha
  have hcard : Fintype.card (GaloisField p 2) = p ^ 2 := by
    rw [Fintype.card_eq_nat_card, GaloisField.card p 2 (by norm_num)]
  obtain ⟨r, hr⟩ := ((Fact.out : p.Prime).odd_of_ne_two hp)
  have matrix_linear_eq_lem_5150 : p ^ 2 / 2 = (p - 1) * (r + 1) := by
    rw [hr, Nat.add_sub_cancel]
    have : (2 * r + 1) ^ 2 = 2 * (2 * r * (r + 1)) + 1 := by ring
    rw [this, Nat.mul_add_div (by norm_num)]
    norm_num
  have hsq : algebraMap (ZMod p) (GaloisField p 2) a ^ (Fintype.card (GaloisField p 2) / 2) =
      1 := by
    rw [hcard, matrix_linear_eq_lem_5150, pow_mul, ← map_pow, ZMod.pow_card_sub_one_eq_one ha, map_one, one_pow]
  obtain ⟨c, hc⟩ := (FiniteField.isSquare_iff hchar coeff_ne_zero_of_val_lem).mpr hsq
  exact ⟨c, hc.symm⟩

end Modular

section CoreArithmeticNs524

variable {p : ℕ} [Fact p.Prime]

noncomputable def zmodPrimeDef_6 (p : ℕ) [Fact p.Prime] :
    GL (Fin 2) (ZMod p) →* GL (Fin 2) (GaloisField p 2) :=
  GeneralLinearGroup.map (algebraMap (ZMod p) (GaloisField p 2))

lemma zmod_eq_lem_290 (g : GL (Fin 2) (ZMod p)) :
    (zmodPrimeDef_6 p g).1 = g.1.map (algebraMap (ZMod p) (GaloisField p 2)) := rfl

def MatrixLinearNs504 (G : Subgroup (GL (Fin 2) (ZMod p)))
    (J : Matrix (Fin 2) (Fin 2) (GaloisField p 2)) : Prop :=
  J * J = 1 ∧ J.trace = 0 ∧ ∃ h ∈ G, h ∉ Subgroup.center (GL (Fin 2) (ZMod p)) ∧
    (zmodPrimeDef_6 p h).1 * J = J * (zmodPrimeDef_6 p h).1

abbrev ArtinGaloisNs2818 (G : Subgroup (GL (Fin 2) (ZMod p))) : Type :=
  {J : Matrix (Fin 2) (Fin 2) (GaloisField p 2) // MatrixLinearNs504 G J}

lemma core_arithmetic_prop_of_matrix_zmod_lem_6 {G : Subgroup (GL (Fin 2) (ZMod p))}
    {J : Matrix (Fin 2) (Fin 2) (GaloisField p 2)} (matrix_eq_zero_lem_168 : MatrixLinearNs504 G J) (g : G) :
    MatrixLinearNs504 G ((zmodPrimeDef_6 p g).1 * J * (zmodPrimeDef_6 p g)⁻¹.1) := by
  obtain ⟨h1, h2, h, hG, IsConvexMeasureExistsPred82, hc⟩ := matrix_eq_zero_lem_168
  set A := zmodPrimeDef_6 p g
  have hAB : A.1 * A⁻¹.1 = 1 := A.mul_inv
  have hBA : A⁻¹.1 * A.1 = 1 := A.inv_mul
  refine ⟨?_, ?_, g * h * (g : GL (Fin 2) (ZMod p))⁻¹,
    G.mul_mem (G.mul_mem g.2 hG) (G.inv_mem g.2), ?_, ?_⟩
  · calc A.1 * J * A⁻¹.1 * (A.1 * J * A⁻¹.1) = A.1 * (J * (A⁻¹.1 * A.1) * J) * A⁻¹.1 := by
          simp only [mul_assoc]
      _ = 1 := by rw [hBA, mul_one, h1, mul_one, hAB]
  · rw [Matrix.trace_mul_cycle, hBA, Matrix.one_mul, h2]
  · intro hz
    apply IsConvexMeasureExistsPred82
    have := (inferInstance : (Subgroup.center (GL (Fin 2) (ZMod p))).Normal).conj_mem _ hz
      (g : GL (Fin 2) (ZMod p))⁻¹
    simpa [mul_assoc] using this
  · have hH : (zmodPrimeDef_6 p (g * h * (g : GL (Fin 2) (ZMod p))⁻¹)).1 =
        A.1 * (zmodPrimeDef_6 p h).1 * A⁻¹.1 := by
      simp [A, map_mul, map_inv]
    rw [hH]
    set H := (zmodPrimeDef_6 p h).1
    calc A.1 * H * A⁻¹.1 * (A.1 * J * A⁻¹.1) = A.1 * H * (A⁻¹.1 * A.1) * J * A⁻¹.1 := by
          simp only [mul_assoc]
      _ = A.1 * (H * J) * A⁻¹.1 := by rw [hBA, mul_one]; simp only [mul_assoc]
      _ = A.1 * (J * H) * A⁻¹.1 := by rw [hc]
      _ = A.1 * J * (A⁻¹.1 * A.1) * H * A⁻¹.1 := by rw [hBA, mul_one]; simp only [mul_assoc]
      _ = A.1 * J * A⁻¹.1 * (A.1 * H * A⁻¹.1) := by simp only [mul_assoc]

noncomputable scoped instance (G : Subgroup (GL (Fin 2) (ZMod p))) : MulAction G (ArtinGaloisNs2818 G) where
  smul g J := ⟨(zmodPrimeDef_6 p g).1 * J.1 * (zmodPrimeDef_6 p g)⁻¹.1, core_arithmetic_prop_of_matrix_zmod_lem_6 J.2 g⟩
  one_smul J := Subtype.ext (by
    change (zmodPrimeDef_6 p ((1 : G) : GL (Fin 2) (ZMod p))).1 * J.1 *
      (zmodPrimeDef_6 p ((1 : G) : GL (Fin 2) (ZMod p)))⁻¹.1 = J.1
    simp)
  mul_smul g h J := Subtype.ext (by
    change (zmodPrimeDef_6 p ((g * h : G) : GL (Fin 2) (ZMod p))).1 * J.1 *
      (zmodPrimeDef_6 p ((g * h : G) : GL (Fin 2) (ZMod p)))⁻¹.1 =
      (zmodPrimeDef_6 p g).1 * ((zmodPrimeDef_6 p h).1 * J.1 * (zmodPrimeDef_6 p h)⁻¹.1) * (zmodPrimeDef_6 p g)⁻¹.1
    simp [map_mul, mul_assoc])

lemma combinatorics_graph_eq_lem_2822 {G : Subgroup (GL (Fin 2) (ZMod p))} (g : G) (J : ArtinGaloisNs2818 G) :
    (g • J).1 = (zmodPrimeDef_6 p g).1 * J.1 * (zmodPrimeDef_6 p g)⁻¹.1 := rfl

lemma core_arithmetic_iff_of_zmod_lem {G : Subgroup (GL (Fin 2) (ZMod p))} (g : G) (J : ArtinGaloisNs2818 G) :
    g • J = J ↔ (zmodPrimeDef_6 p g).1 * J.1 = J.1 * (zmodPrimeDef_6 p g).1 := by
  have hAB : (zmodPrimeDef_6 p g).1 * (zmodPrimeDef_6 p g)⁻¹.1 = 1 := (zmodPrimeDef_6 p g).mul_inv
  have hBA : (zmodPrimeDef_6 p g)⁻¹.1 * (zmodPrimeDef_6 p g).1 = 1 := (zmodPrimeDef_6 p g).inv_mul
  rw [Subtype.ext_iff, combinatorics_graph_eq_lem_2822]
  constructor
  · intro h
    calc (zmodPrimeDef_6 p g).1 * J.1 = (zmodPrimeDef_6 p g).1 * J.1 * (zmodPrimeDef_6 p g)⁻¹.1 * (zmodPrimeDef_6 p g).1 := by
          rw [mul_assoc _ (zmodPrimeDef_6 p g)⁻¹.1, hBA, mul_one]
      _ = J.1 * (zmodPrimeDef_6 p g).1 := by rw [h]
  · intro h
    rw [h, mul_assoc, hAB, mul_one]

lemma core_arithmetic_prop_of_matrix_zmod_lem_2 {G : Subgroup (GL (Fin 2) (ZMod p))}
    {J : Matrix (Fin 2) (Fin 2) (GaloisField p 2)} (matrix_eq_zero_lem_168 : MatrixLinearNs504 G J) : MatrixLinearNs504 G (-J) := by
  obtain ⟨h1, h2, h, hG, IsConvexMeasureExistsPred82, hc⟩ := matrix_eq_zero_lem_168
  exact ⟨by rw [neg_mul_neg, h1], by rw [trace_neg, h2, neg_zero], h, hG, IsConvexMeasureExistsPred82,
    by rw [Matrix.mul_neg, Matrix.neg_mul, hc]⟩

end CoreArithmeticNs524

section Fixed

variable {p : ℕ} [Fact p.Prime] {G : Subgroup (GL (Fin 2) (ZMod p))}

lemma core_arithmetic_ne_zero_lem_176 (hp : p ≠ 2) : (2 : GaloisField p 2) ≠ 0 := by
  have := (map_ne_zero (algebraMap (ZMod p) (GaloisField p 2))).mpr (zmod_ne_zero_lem_142 hp)
  rwa [map_ofNat] at this

lemma zmod_eq_lem_1000 (hp : p ≠ 2) (g : GL (Fin 2) (ZMod p)) :
    (matrixMatrixDef_226 g.1).map (algebraMap (ZMod p) (GaloisField p 2)) =
      matrixMatrixDef_226 (zmodPrimeDef_6 p g).1 := by
  rw [core_arithmetic_eq_of_matrix_lem_670 (zmod_ne_zero_lem_142 hp), core_arithmetic_eq_of_matrix_lem_670 (core_arithmetic_ne_zero_lem_176 hp),
    zmod_eq_lem_290]
  ext i j
  have h_step_hyp_45256 : algebraMap (ZMod p) (GaloisField p 2) 2 = 2 := map_ofNat _ 2
  fin_cases i <;> fin_cases j <;> simp [map_div₀, h_step_hyp_45256]

lemma core_arithmetic_prop_of_zmod_lem_82 {g : GL (Fin 2) (ZMod p)} (hg : IsMatrixMatrixNeZeroPred2 g.1) :
    IsMatrixMatrixNeZeroPred2 (zmodPrimeDef_6 p g).1 := by
  have hinj := (algebraMap (ZMod p) (GaloisField p 2)).injective
  simp only [IsMatrixMatrixNeZeroPred2, zmod_eq_lem_290, Matrix.map_apply] at hg ⊢
  rcases hg with h | h | h
  · exact Or.inl ((map_ne_zero _).mpr h)
  · exact Or.inr (Or.inl ((map_ne_zero _).mpr h))
  · exact Or.inr (Or.inr fun e => h (hinj e))

lemma core_arithmetic_iff_of_card_zmod_lem (hp : p ≠ 2) (hG : ¬ p ∣ Nat.card G) (h : G)
    (hh : (h : GL (Fin 2) (ZMod p)) ∉ Subgroup.center (GL (Fin 2) (ZMod p))) :
    ∃ c : GaloisField p 2, c ≠ 0 ∧ MatrixLinearNs504 G (c • matrixMatrixDef_226 (zmodPrimeDef_6 p h).1) ∧
      ∀ J : ArtinGaloisNs2818 G, h • J = J ↔ (J.1 = c • matrixMatrixDef_226 (zmodPrimeDef_6 p h).1 ∨
        J.1 = -(c • matrixMatrixDef_226 (zmodPrimeDef_6 p h).1)) := by
  set φ := algebraMap (ZMod p) (GaloisField p 2) with hφ
  set D := (matrixMatrixDef_226 (h : GL (Fin 2) (ZMod p)).1).det with hD
  have hD0 : D ≠ 0 := det_ne_zero_of_card_zmod_lem hp hG h.2 hh
  obtain ⟨c, hc⟩ := zmod_eq_lem_184 hp (-D⁻¹) (neg_ne_zero.mpr (inv_ne_zero hD0))
  set T := matrixMatrixDef_226 (zmodPrimeDef_6 p h).1 with hT
  have h2 := core_arithmetic_ne_zero_lem_176 hp
  have h_step_hyp_9200 : T.trace = 0 := core_arithmetic_eq_zero_of_matrix_lem h2 _
  have h_det_ne_zero_hyp_4 : T.det = φ D := by
    rw [hT, ← zmod_eq_lem_1000 hp, hD, RingHom.map_det]
    rfl
  have h_step_hyp_26376 : T * T = (-φ D) • (1 : Matrix (Fin 2) (Fin 2) (GaloisField p 2)) := by
    rw [matrix_det_eq_lem_362 h_step_hyp_9200, h_det_ne_zero_hyp_4]
  have h_ne_zero_hyp_396 : φ D ≠ 0 := (map_ne_zero φ).mpr hD0
  have h_step_hyp_41072 : c * c * -φ D = 1 := by
    rw [hc, map_neg, map_inv₀, neg_mul_neg, inv_mul_cancel₀ h_ne_zero_hyp_396]
  have hc0 : c ≠ 0 := by
    rintro rfl
    simp at h_step_hyp_41072
  have hsq : ∀ c' : GaloisField p 2, (c' • T) * (c' • T) =
      (c' * c' * -φ D) • (1 : Matrix (Fin 2) (Fin 2) (GaloisField p 2)) := by
    intro c'
    rw [smul_mul_smul_comm, h_step_hyp_26376, smul_smul]
  have hcomm : (zmodPrimeDef_6 p h).1 * T = T * (zmodPrimeDef_6 p h).1 := core_arithmetic_eq_of_matrix_lem_210 _
  have h_step_hyp_59630 : MatrixLinearNs504 G (c • T) :=
    ⟨by rw [hsq, h_step_hyp_41072, one_smul], by rw [trace_smul, h_step_hyp_9200, smul_zero], h, h.2, hh,
      by rw [Matrix.mul_smul, hcomm, Matrix.smul_mul]⟩
  refine ⟨c, hc0, h_step_hyp_59630, fun J => ?_⟩
  rw [core_arithmetic_iff_of_zmod_lem]
  constructor
  · intro matrix_eq_zero_lem_168
    obtain ⟨c', hc'⟩ := core_arithmetic_eq_of_matrix_lem_74 h2
      (core_arithmetic_prop_of_zmod_lem_82 (core_arithmetic_prop_of_zmod_lem_38 hh)) J.2.2.1 matrix_eq_zero_lem_168
    have h_le_hyp_4674 := J.2.1
    rw [hc', hsq] at h_le_hyp_4674
    have e1 : c' * c' * -φ D = 1 := by
      have := congrFun (congrFun h_le_hyp_4674 0) 0
      simpa using this
    have hcc : c' * c' = c * c :=
      mul_right_cancel₀ (neg_ne_zero.mpr h_ne_zero_hyp_396) (e1.trans h_step_hyp_41072.symm)
    rcases mul_self_eq_mul_self_iff.mp hcc with e | e
    · left
      rw [hc', e]
    · right
      rw [hc', e, neg_smul]
  · rintro (matrix_eq_zero_lem_168 | matrix_eq_zero_lem_168) <;> rw [matrix_eq_zero_lem_168]
    · rw [Matrix.mul_smul, hcomm, Matrix.smul_mul]
    · rw [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul, hcomm, Matrix.smul_mul]

lemma card_eq_of_zmod_lem_6 (hp : p ≠ 2) (hG : ¬ p ∣ Nat.card G) (h : G)
    (hh : (h : GL (Fin 2) (ZMod p)) ∉ Subgroup.center (GL (Fin 2) (ZMod p))) :
    Fintype.card (fixedBy (ArtinGaloisNs2818 G) h) = 2 := by
  obtain ⟨c, hc0, h_step_hyp_59630, hfix⟩ := core_arithmetic_iff_of_card_zmod_lem hp hG h hh
  set P : ArtinGaloisNs2818 G := ⟨_, h_step_hyp_59630⟩ with hP
  set Q : ArtinGaloisNs2818 G := ⟨_, core_arithmetic_prop_of_matrix_zmod_lem_2 h_step_hyp_59630⟩ with hQ
  have hPQ : P ≠ Q := by
    intro e
    have e' : c • matrixMatrixDef_226 (zmodPrimeDef_6 p h).1 = -(c • matrixMatrixDef_226 (zmodPrimeDef_6 p h).1) :=
      congrArg Subtype.val e
    have h0 : c • matrixMatrixDef_226 (zmodPrimeDef_6 p h).1 = 0 := by
      have h2 : (2 : GaloisField p 2) • (c • matrixMatrixDef_226 (zmodPrimeDef_6 p h).1) = 0 := by
        rw [two_smul]
        nth_rewrite 1 [e']
        exact neg_add_cancel _
      exact (smul_eq_zero.mp h2).resolve_left (core_arithmetic_ne_zero_lem_176 hp)
    have h1 := h_step_hyp_59630.1
    rw [h0, Matrix.zero_mul] at h1
    exact zero_ne_one h1
  have h_closed_hyp_32 : fixedBy (ArtinGaloisNs2818 G) h = {P, Q} := by
    ext J
    rw [mem_fixedBy, hfix, Set.mem_insert_iff, Set.mem_singleton_iff, Subtype.ext_iff,
      Subtype.ext_iff]
  rw [Fintype.card_eq_nat_card, Nat.card_coe_set_eq, h_closed_hyp_32, Set.ncard_pair hPQ]

lemma core_arithmetic_eq_of_zmod_lem_64 (g : G)
    (hg : (g : GL (Fin 2) (ZMod p)) ∈ Subgroup.center (GL (Fin 2) (ZMod p))) (J : ArtinGaloisNs2818 G) :
    g • J = J := by
  rw [core_arithmetic_iff_of_zmod_lem]
  obtain ⟨a, ha⟩ := zmod_eq_lem_1022 hg
  have mvpoly_poly_coeff_eq_lem_106 : (g : GL (Fin 2) (ZMod p)).1.map (algebraMap (ZMod p) (GaloisField p 2)) =
      algebraMap (ZMod p) (GaloisField p 2) a • (1 : Matrix (Fin 2) (Fin 2) (GaloisField p 2)) := by
    rw [ha]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [zmod_eq_lem_290, mvpoly_poly_coeff_eq_lem_106, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]

end Fixed

end Corollaries.CoreArithmeticModularNs
