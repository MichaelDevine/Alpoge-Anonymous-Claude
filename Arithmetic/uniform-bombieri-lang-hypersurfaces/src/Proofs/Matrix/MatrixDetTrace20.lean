module

public import Proofs.Weierstrass.WeierstrassGaloisNumberField3

@[expose] public section

namespace AuxNs3019.MatrixDetNs3

open Matrix MulAction

open scoped MatrixGroups Classical

section h_step_50899

variable {F : Type*} [Field F]

noncomputable def matrixTraceDef_4 (A : Matrix (Fin 2) (Fin 2) F) :
    Matrix (Fin 2) (Fin 2) F :=
  A - (A.trace / 2) • 1

def matrixDef_131 (A : Matrix (Fin 2) (Fin 2) F) : Prop :=
  A 0 1 ≠ 0 ∨ A 1 0 ≠ 0 ∨ A 0 0 ≠ A 1 1

lemma eq_of_matrix_lem_707 (h2 : (2 : F) ≠ 0) (A : Matrix (Fin 2) (Fin 2) F) :
    matrixTraceDef_4 A = !![(A 0 0 - A 1 1) / 2, A 0 1; A 1 0, (A 1 1 - A 0 0) / 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matrixTraceDef_4, trace_fin_two] <;> field_simp <;> ring

lemma trace_eq_zero_of_matrix_lem (h2 : (2 : F) ≠ 0) (A : Matrix (Fin 2) (Fin 2) F) :
    (matrixTraceDef_4 A).trace = 0 := by
  rw [eq_of_matrix_lem_707 h2, trace_fin_two_of]
  ring

lemma matrix_trace_eq_lem_5 (A : Matrix (Fin 2) (Fin 2) F) :
    A = (A.trace / 2) • (1 : Matrix (Fin 2) (Fin 2) F) + matrixTraceDef_4 A := by
  simp [matrixTraceDef_4]

lemma eq_of_matrix_lem_213 (A : Matrix (Fin 2) (Fin 2) F) :
    A * matrixTraceDef_4 A = matrixTraceDef_4 A * A := by
  simp [matrixTraceDef_4, mul_sub, sub_mul]

lemma matrix_det_eq_of_trace_lem_3 {J : Matrix (Fin 2) (Fin 2) F} (aux_sym_5952 : J.trace = 0) :
    J * J = (-J.det) • (1 : Matrix (Fin 2) (Fin 2) F) := by
  rw [trace_fin_two] at aux_sym_5952
  have h_step_11541 : J 1 1 = -J 0 0 := by linear_combination aux_sym_5952
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, det_fin_two, h_step_11541] <;> ring

lemma eq_of_matrix_trace_lem (h2 : (2 : F) ≠ 0) {A J : Matrix (Fin 2) (Fin 2) F}
    (hA : matrixDef_131 A) (aux_sym_5952 : J.trace = 0) (hc : A * J = J * A) :
    ∃ c : F, J = c • matrixTraceDef_4 A := by
  rw [trace_fin_two] at aux_sym_5952
  have h_step_11541 : J 1 1 = -J 0 0 := by linear_combination aux_sym_5952
  have aux_sym_6981 := congrFun (congrFun hc 0) 0
  have h_step_39727 := congrFun (congrFun hc 0) 1
  have aux_sym_10327 := congrFun (congrFun hc 1) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two, h_step_11541] at aux_sym_6981 h_step_39727 aux_sym_10327
  rw [eq_of_matrix_lem_707 h2]
  rcases hA with hb | hc' | hd
  · refine ⟨J 0 1 / A 0 1, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h_step_11541] <;> field_simp <;>
      (first
        | linear_combination h_step_39727
        | linear_combination -h_step_39727
        | linear_combination aux_sym_6981)
  · refine ⟨J 1 0 / A 1 0, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h_step_11541] <;> field_simp <;>
      (first
        | linear_combination aux_sym_10327
        | linear_combination -aux_sym_10327
        | linear_combination aux_sym_6981
        | linear_combination -aux_sym_6981)
  · have hd' : A 0 0 - A 1 1 ≠ 0 := sub_ne_zero.mpr hd
    refine ⟨2 * J 0 0 / (A 0 0 - A 1 1), ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h_step_11541] <;> field_simp <;>
      (first
        | linear_combination aux_sym_10327
        | linear_combination -aux_sym_10327
        | linear_combination h_step_39727
        | linear_combination -h_step_39727
        | ring)

end h_step_50899


section Modular

variable {p : ℕ} [Fact p.Prime]

lemma zmod_ne_zero_lem_30 (hp : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [CharP.cast_eq_zero_iff (ZMod p) p] at h'
  have := Nat.le_of_dvd (by norm_num) h'
  have := (Fact.out : p.Prime).two_le
  omega

lemma zmod_eq_of_subgroup_lem {g : GL (Fin 2) (ZMod p)}
    (hg : g ∈ Subgroup.center (GL (Fin 2) (ZMod p))) : ∃ a : ZMod p, g.1 = a • 1 := by
  obtain ⟨a, ha⟩ := GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.mp hg
  exact ⟨a, by rw [← ha]; simp [Matrix.smul_one_eq_diagonal]⟩

lemma subgroup_zmod_mem_lem_2 {g : GL (Fin 2) (ZMod p)} (a : ZMod p)
    (h : g.1 = a • 1) : g ∈ Subgroup.center (GL (Fin 2) (ZMod p)) := by
  rw [Subgroup.mem_center_iff]
  intro x
  ext1
  simp [h]

lemma of_subgroup_zmod_lem {g : GL (Fin 2) (ZMod p)}
    (hg : g ∉ Subgroup.center (GL (Fin 2) (ZMod p))) : matrixDef_131 g.1 := by
  by_contra h
  simp only [matrixDef_131, not_or, not_not] at h
  obtain ⟨aux_sym_3145, h_step_42554, hd⟩ := h
  apply hg
  refine subgroup_zmod_mem_lem_2 (g.1 0 0) ?_
  ext i j
  fin_cases i <;> fin_cases j <;> simp [aux_sym_3145, h_step_42554, hd]

lemma matrix_zmod_lem_8 {s : ZMod p} {T : Matrix (Fin 2) (Fin 2) (ZMod p)} (hT : T * T = 0)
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

lemma det_ne_zero_of_subgroup_zmod_lem (hp : p ≠ 2) {G : Subgroup (GL (Fin 2) (ZMod p))}
    (hG : ¬ p ∣ Nat.card G) {g : GL (Fin 2) (ZMod p)} (h_step_47354 : g ∈ G)
    (hg : g ∉ Subgroup.center (GL (Fin 2) (ZMod p))) : (matrixTraceDef_4 g.1).det ≠ 0 := by
  have h2 := zmod_ne_zero_lem_30 hp
  intro aux_sym_6395
  set T := matrixTraceDef_4 g.1 with h_step_53689
  set s := g.1.trace / 2 with hs
  have hT : T * T = 0 := by
    rw [matrix_det_eq_of_trace_lem_3 (trace_eq_zero_of_matrix_lem h2 _), aux_sym_6395]
    simp
  have aux_sym_4786 : T ≠ 0 := by
    intro h0
    apply hg
    refine subgroup_zmod_mem_lem_2 s ?_
    rw [matrix_trace_eq_lem_5 g.1, ← h_step_53689, h0, add_zero]
  have hm := orderOf_pos g
  obtain ⟨k, hk⟩ : ∃ k, orderOf g = k + 1 := ⟨orderOf g - 1, by omega⟩
  have aux_sym_5406 := matrix_zmod_lem_8 (s := s) hT k
  rw [← matrix_trace_eq_lem_5, ← hk] at aux_sym_5406
  have h1 : g.1 ^ orderOf g = 1 := by rw [← Units.val_pow_eq_pow_val, pow_orderOf_eq_one]; rfl
  rw [h1] at aux_sym_5406
  have aux_sym_6778 := congrArg Matrix.trace aux_sym_5406
  rw [trace_add, trace_smul, trace_smul, trace_eq_zero_of_matrix_lem h2, trace_one] at aux_sym_6778
  simp only [Fintype.card_fin, smul_eq_mul, mul_zero, add_zero] at aux_sym_6778
  have hs1 : s ^ orderOf g = 1 := by
    have h2' : ((2 : ℕ) : ZMod p) ≠ 0 := by exact_mod_cast h2
    exact mul_right_cancel₀ h2' (aux_sym_6778.symm.trans (one_mul _).symm)
  have hs0 : s ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by omega)] at hs1
    exact zero_ne_one hs1
  rw [hs1, one_smul] at aux_sym_5406
  have hz : ((orderOf g : ZMod p) * s ^ k) • T = 0 := by
    rw [← add_right_inj (1 : Matrix (Fin 2) (Fin 2) (ZMod p)), add_zero]
    exact aux_sym_5406.symm
  rw [smul_eq_zero, mul_eq_zero] at hz
  rcases hz with (aux_sym_5406 | aux_sym_5406) | aux_sym_5406
  · rw [CharP.cast_eq_zero_iff (ZMod p) p] at aux_sym_5406
    apply hG
    have hdvd := orderOf_dvd_natCard (⟨g, h_step_47354⟩ : G)
    rw [Subgroup.orderOf_mk] at hdvd
    exact aux_sym_5406.trans hdvd
  · exact pow_ne_zero k hs0 aux_sym_5406
  · exact aux_sym_4786 aux_sym_5406

noncomputable scoped instance h_step_38704 : Fintype (GaloisField p 2) := Fintype.ofFinite _

lemma alg_hom_zmod_eq_lem (hp : p ≠ 2) (a : ZMod p) (ha : a ≠ 0) :
    ∃ c : GaloisField p 2, c * c = algebraMap (ZMod p) (GaloisField p 2) a := by
  have hchar : ringChar (GaloisField p 2) ≠ 2 := by
    rw [ringChar.eq (GaloisField p 2) p]
    exact hp
  have aux_sym_8036 : algebraMap (ZMod p) (GaloisField p 2) a ≠ 0 :=
    (map_ne_zero (algebraMap (ZMod p) (GaloisField p 2))).mpr ha
  have hcard : Fintype.card (GaloisField p 2) = p ^ 2 := by
    rw [Fintype.card_eq_nat_card, GaloisField.card p 2 (by norm_num)]
  obtain ⟨r, hr⟩ := ((Fact.out : p.Prime).odd_of_ne_two hp)
  have aux_sym_4200 : p ^ 2 / 2 = (p - 1) * (r + 1) := by
    rw [hr, Nat.add_sub_cancel]
    have : (2 * r + 1) ^ 2 = 2 * (2 * r * (r + 1)) + 1 := by ring
    rw [this, Nat.mul_add_div (by norm_num)]
    norm_num
  have hsq : algebraMap (ZMod p) (GaloisField p 2) a ^ (Fintype.card (GaloisField p 2) / 2) =
      1 := by
    rw [hcard, aux_sym_4200, pow_mul, ← map_pow, ZMod.pow_card_sub_one_eq_one ha, map_one, one_pow]
  obtain ⟨c, hc⟩ := (FiniteField.isSquare_iff hchar aux_sym_8036).mpr hsq
  exact ⟨c, hc.symm⟩

end Modular

section AuxNs1001

variable {p : ℕ} [Fact p.Prime]

noncomputable def algHomZmodPrimeDef (p : ℕ) [Fact p.Prime] :
    GL (Fin 2) (ZMod p) →* GL (Fin 2) (GaloisField p 2) :=
  GeneralLinearGroup.map (algebraMap (ZMod p) (GaloisField p 2))

lemma alg_hom_zmod_eq_lem_2 (g : GL (Fin 2) (ZMod p)) :
    (algHomZmodPrimeDef p g).1 = g.1.map (algebraMap (ZMod p) (GaloisField p 2)) := rfl

def AuxNs1348 (G : Subgroup (GL (Fin 2) (ZMod p)))
    (J : Matrix (Fin 2) (Fin 2) (GaloisField p 2)) : Prop :=
  J * J = 1 ∧ J.trace = 0 ∧ ∃ h ∈ G, h ∉ Subgroup.center (GL (Fin 2) (ZMod p)) ∧
    (algHomZmodPrimeDef p h).1 * J = J * (algHomZmodPrimeDef p h).1

abbrev AuxNs6116 (G : Subgroup (GL (Fin 2) (ZMod p))) : Type :=
  {J : Matrix (Fin 2) (Fin 2) (GaloisField p 2) // AuxNs1348 G J}

lemma of_matrix_subgroup_lem_2 {G : Subgroup (GL (Fin 2) (ZMod p))}
    {J : Matrix (Fin 2) (Fin 2) (GaloisField p 2)} (aux_sym_5952 : AuxNs1348 G J) (g : G) :
    AuxNs1348 G ((algHomZmodPrimeDef p g).1 * J * (algHomZmodPrimeDef p g)⁻¹.1) := by
  obtain ⟨h1, h2, h, hG, aux_sym_5944, hc⟩ := aux_sym_5952
  set A := algHomZmodPrimeDef p g
  have hAB : A.1 * A⁻¹.1 = 1 := A.mul_inv
  have hBA : A⁻¹.1 * A.1 = 1 := A.inv_mul
  refine ⟨?_, ?_, g * h * (g : GL (Fin 2) (ZMod p))⁻¹,
    G.mul_mem (G.mul_mem g.2 hG) (G.inv_mem g.2), ?_, ?_⟩
  · calc A.1 * J * A⁻¹.1 * (A.1 * J * A⁻¹.1) = A.1 * (J * (A⁻¹.1 * A.1) * J) * A⁻¹.1 := by
          simp only [mul_assoc]
      _ = 1 := by rw [hBA, mul_one, h1, mul_one, hAB]
  · rw [Matrix.trace_mul_cycle, hBA, Matrix.one_mul, h2]
  · intro hz
    apply aux_sym_5944
    have := (inferInstance : (Subgroup.center (GL (Fin 2) (ZMod p))).Normal).conj_mem _ hz
      (g : GL (Fin 2) (ZMod p))⁻¹
    simpa [mul_assoc] using this
  · have hH : (algHomZmodPrimeDef p (g * h * (g : GL (Fin 2) (ZMod p))⁻¹)).1 =
        A.1 * (algHomZmodPrimeDef p h).1 * A⁻¹.1 := by
      simp [A, map_mul, map_inv]
    rw [hH]
    set H := (algHomZmodPrimeDef p h).1
    calc A.1 * H * A⁻¹.1 * (A.1 * J * A⁻¹.1) = A.1 * H * (A⁻¹.1 * A.1) * J * A⁻¹.1 := by
          simp only [mul_assoc]
      _ = A.1 * (H * J) * A⁻¹.1 := by rw [hBA, mul_one]; simp only [mul_assoc]
      _ = A.1 * (J * H) * A⁻¹.1 := by rw [hc]
      _ = A.1 * J * (A⁻¹.1 * A.1) * H * A⁻¹.1 := by rw [hBA, mul_one]; simp only [mul_assoc]
      _ = A.1 * J * A⁻¹.1 * (A.1 * H * A⁻¹.1) := by simp only [mul_assoc]

noncomputable scoped instance (G : Subgroup (GL (Fin 2) (ZMod p))) : MulAction G (AuxNs6116 G) where
  smul g J := ⟨(algHomZmodPrimeDef p g).1 * J.1 * (algHomZmodPrimeDef p g)⁻¹.1, of_matrix_subgroup_lem_2 J.2 g⟩
  one_smul J := Subtype.ext (by
    change (algHomZmodPrimeDef p ((1 : G) : GL (Fin 2) (ZMod p))).1 * J.1 *
      (algHomZmodPrimeDef p ((1 : G) : GL (Fin 2) (ZMod p)))⁻¹.1 = J.1
    simp)
  mul_smul g h J := Subtype.ext (by
    change (algHomZmodPrimeDef p ((g * h : G) : GL (Fin 2) (ZMod p))).1 * J.1 *
      (algHomZmodPrimeDef p ((g * h : G) : GL (Fin 2) (ZMod p)))⁻¹.1 =
      (algHomZmodPrimeDef p g).1 * ((algHomZmodPrimeDef p h).1 * J.1 * (algHomZmodPrimeDef p h)⁻¹.1) * (algHomZmodPrimeDef p g)⁻¹.1
    simp [map_mul, mul_assoc])

lemma aux_eq_lem_7601 {G : Subgroup (GL (Fin 2) (ZMod p))} (g : G) (J : AuxNs6116 G) :
    (g • J).1 = (algHomZmodPrimeDef p g).1 * J.1 * (algHomZmodPrimeDef p g)⁻¹.1 := rfl

lemma iff_of_subgroup_zmod_lem {G : Subgroup (GL (Fin 2) (ZMod p))} (g : G) (J : AuxNs6116 G) :
    g • J = J ↔ (algHomZmodPrimeDef p g).1 * J.1 = J.1 * (algHomZmodPrimeDef p g).1 := by
  have hAB : (algHomZmodPrimeDef p g).1 * (algHomZmodPrimeDef p g)⁻¹.1 = 1 := (algHomZmodPrimeDef p g).mul_inv
  have hBA : (algHomZmodPrimeDef p g)⁻¹.1 * (algHomZmodPrimeDef p g).1 = 1 := (algHomZmodPrimeDef p g).inv_mul
  rw [Subtype.ext_iff, aux_eq_lem_7601]
  constructor
  · intro h
    calc (algHomZmodPrimeDef p g).1 * J.1 = (algHomZmodPrimeDef p g).1 * J.1 * (algHomZmodPrimeDef p g)⁻¹.1 * (algHomZmodPrimeDef p g).1 := by
          rw [mul_assoc _ (algHomZmodPrimeDef p g)⁻¹.1, hBA, mul_one]
      _ = J.1 * (algHomZmodPrimeDef p g).1 := by rw [h]
  · intro h
    rw [h, mul_assoc, hAB, mul_one]

lemma of_matrix_subgroup_lem {G : Subgroup (GL (Fin 2) (ZMod p))}
    {J : Matrix (Fin 2) (Fin 2) (GaloisField p 2)} (aux_sym_5952 : AuxNs1348 G J) : AuxNs1348 G (-J) := by
  obtain ⟨h1, h2, h, hG, aux_sym_5944, hc⟩ := aux_sym_5952
  exact ⟨by rw [neg_mul_neg, h1], by rw [trace_neg, h2, neg_zero], h, hG, aux_sym_5944,
    by rw [Matrix.mul_neg, Matrix.neg_mul, hc]⟩

end AuxNs1001

section Fixed

variable {p : ℕ} [Fact p.Prime] {G : Subgroup (GL (Fin 2) (ZMod p))}

lemma aux_ne_zero_lem_235 (hp : p ≠ 2) : (2 : GaloisField p 2) ≠ 0 := by
  have := (map_ne_zero (algebraMap (ZMod p) (GaloisField p 2))).mpr (zmod_ne_zero_lem_30 hp)
  rwa [map_ofNat] at this

lemma alg_hom_zmod_lem_2 (hp : p ≠ 2) (g : GL (Fin 2) (ZMod p)) :
    (matrixTraceDef_4 g.1).map (algebraMap (ZMod p) (GaloisField p 2)) =
      matrixTraceDef_4 (algHomZmodPrimeDef p g).1 := by
  rw [eq_of_matrix_lem_707 (zmod_ne_zero_lem_30 hp), eq_of_matrix_lem_707 (aux_ne_zero_lem_235 hp),
    alg_hom_zmod_eq_lem_2]
  ext i j
  have h_step_39961 : algebraMap (ZMod p) (GaloisField p 2) 2 = 2 := map_ofNat _ 2
  fin_cases i <;> fin_cases j <;> simp [map_div₀, h_step_39961]

lemma of_zmod_lem_247 {g : GL (Fin 2) (ZMod p)} (hg : matrixDef_131 g.1) :
    matrixDef_131 (algHomZmodPrimeDef p g).1 := by
  have hinj := (algebraMap (ZMod p) (GaloisField p 2)).injective
  simp only [matrixDef_131, alg_hom_zmod_eq_lem_2, Matrix.map_apply] at hg ⊢
  rcases hg with h | h | h
  · exact Or.inl ((map_ne_zero _).mpr h)
  · exact Or.inr (Or.inl ((map_ne_zero _).mpr h))
  · exact Or.inr (Or.inr fun e => h (hinj e))

lemma iff_of_subgroup_zmod_lem_2 (hp : p ≠ 2) (hG : ¬ p ∣ Nat.card G) (h : G)
    (hh : (h : GL (Fin 2) (ZMod p)) ∉ Subgroup.center (GL (Fin 2) (ZMod p))) :
    ∃ c : GaloisField p 2, c ≠ 0 ∧ AuxNs1348 G (c • matrixTraceDef_4 (algHomZmodPrimeDef p h).1) ∧
      ∀ J : AuxNs6116 G, h • J = J ↔ (J.1 = c • matrixTraceDef_4 (algHomZmodPrimeDef p h).1 ∨
        J.1 = -(c • matrixTraceDef_4 (algHomZmodPrimeDef p h).1)) := by
  set φ := algebraMap (ZMod p) (GaloisField p 2) with hφ
  set D := (matrixTraceDef_4 (h : GL (Fin 2) (ZMod p)).1).det with hD
  have hD0 : D ≠ 0 := det_ne_zero_of_subgroup_zmod_lem hp hG h.2 hh
  obtain ⟨c, hc⟩ := alg_hom_zmod_eq_lem hp (-D⁻¹) (neg_ne_zero.mpr (inv_ne_zero hD0))
  set T := matrixTraceDef_4 (algHomZmodPrimeDef p h).1 with hT
  have h2 := aux_ne_zero_lem_235 hp
  have h_step_8094 : T.trace = 0 := trace_eq_zero_of_matrix_lem h2 _
  have h_step_5833 : T.det = φ D := by
    rw [hT, ← alg_hom_zmod_lem_2 hp, hD, RingHom.map_det]
    rfl
  have h_step_23329 : T * T = (-φ D) • (1 : Matrix (Fin 2) (Fin 2) (GaloisField p 2)) := by
    rw [matrix_det_eq_of_trace_lem_3 h_step_8094, h_step_5833]
  have h_step_11639 : φ D ≠ 0 := (map_ne_zero φ).mpr hD0
  have h_step_36264 : c * c * -φ D = 1 := by
    rw [hc, map_neg, map_inv₀, neg_mul_neg, inv_mul_cancel₀ h_step_11639]
  have hc0 : c ≠ 0 := by
    rintro rfl
    simp at h_step_36264
  have hsq : ∀ c' : GaloisField p 2, (c' • T) * (c' • T) =
      (c' * c' * -φ D) • (1 : Matrix (Fin 2) (Fin 2) (GaloisField p 2)) := by
    intro c'
    rw [smul_mul_smul_comm, h_step_23329, smul_smul]
  have hcomm : (algHomZmodPrimeDef p h).1 * T = T * (algHomZmodPrimeDef p h).1 := eq_of_matrix_lem_213 _
  have h_step_52772 : AuxNs1348 G (c • T) :=
    ⟨by rw [hsq, h_step_36264, one_smul], by rw [trace_smul, h_step_8094, smul_zero], h, h.2, hh,
      by rw [Matrix.mul_smul, hcomm, Matrix.smul_mul]⟩
  refine ⟨c, hc0, h_step_52772, fun J => ?_⟩
  rw [iff_of_subgroup_zmod_lem]
  constructor
  · intro aux_sym_5952
    obtain ⟨c', hc'⟩ := eq_of_matrix_trace_lem h2
      (of_zmod_lem_247 (of_subgroup_zmod_lem hh)) J.2.2.1 aux_sym_5952
    have h_step_16957 := J.2.1
    rw [hc', hsq] at h_step_16957
    have e1 : c' * c' * -φ D = 1 := by
      have := congrFun (congrFun h_step_16957 0) 0
      simpa using this
    have hcc : c' * c' = c * c :=
      mul_right_cancel₀ (neg_ne_zero.mpr h_step_11639) (e1.trans h_step_36264.symm)
    rcases mul_self_eq_mul_self_iff.mp hcc with e | e
    · left
      rw [hc', e]
    · right
      rw [hc', e, neg_smul]
  · rintro (aux_sym_5952 | aux_sym_5952) <;> rw [aux_sym_5952]
    · rw [Matrix.mul_smul, hcomm, Matrix.smul_mul]
    · rw [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul, hcomm, Matrix.smul_mul]

lemma card_eq_of_subgroup_zmod_lem (hp : p ≠ 2) (hG : ¬ p ∣ Nat.card G) (h : G)
    (hh : (h : GL (Fin 2) (ZMod p)) ∉ Subgroup.center (GL (Fin 2) (ZMod p))) :
    Fintype.card (fixedBy (AuxNs6116 G) h) = 2 := by
  obtain ⟨c, hc0, h_step_52772, hfix⟩ := iff_of_subgroup_zmod_lem_2 hp hG h hh
  set P : AuxNs6116 G := ⟨_, h_step_52772⟩ with hP
  set Q : AuxNs6116 G := ⟨_, of_matrix_subgroup_lem h_step_52772⟩ with hQ
  have hPQ : P ≠ Q := by
    intro e
    have e' : c • matrixTraceDef_4 (algHomZmodPrimeDef p h).1 = -(c • matrixTraceDef_4 (algHomZmodPrimeDef p h).1) :=
      congrArg Subtype.val e
    have h0 : c • matrixTraceDef_4 (algHomZmodPrimeDef p h).1 = 0 := by
      have h2 : (2 : GaloisField p 2) • (c • matrixTraceDef_4 (algHomZmodPrimeDef p h).1) = 0 := by
        rw [two_smul]
        nth_rewrite 1 [e']
        exact neg_add_cancel _
      exact (smul_eq_zero.mp h2).resolve_left (aux_ne_zero_lem_235 hp)
    have h1 := h_step_52772.1
    rw [h0, Matrix.zero_mul] at h1
    exact zero_ne_one h1
  have h_step_10179 : fixedBy (AuxNs6116 G) h = {P, Q} := by
    ext J
    rw [mem_fixedBy, hfix, Set.mem_insert_iff, Set.mem_singleton_iff, Subtype.ext_iff,
      Subtype.ext_iff]
  rw [Fintype.card_eq_nat_card, Nat.card_coe_set_eq, h_step_10179, Set.ncard_pair hPQ]

lemma eq_of_subgroup_zmod_lem (g : G)
    (hg : (g : GL (Fin 2) (ZMod p)) ∈ Subgroup.center (GL (Fin 2) (ZMod p))) (J : AuxNs6116 G) :
    g • J = J := by
  rw [iff_of_subgroup_zmod_lem]
  obtain ⟨a, ha⟩ := zmod_eq_of_subgroup_lem hg
  have aux_sym_5060 : (g : GL (Fin 2) (ZMod p)).1.map (algebraMap (ZMod p) (GaloisField p 2)) =
      algebraMap (ZMod p) (GaloisField p 2) a • (1 : Matrix (Fin 2) (Fin 2) (GaloisField p 2)) := by
    rw [ha]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [alg_hom_zmod_eq_lem_2, aux_sym_5060, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]

end Fixed

end AuxNs3019.MatrixDetNs3
