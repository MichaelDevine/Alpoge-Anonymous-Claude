module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation76

@[expose] public section

noncomputable section

namespace aux_sym_5167.AuxNs288.AuxNs2543

namespace AuxNs972

open Polynomial

theorem sum_lem_2 (m : Fin 2 →₀ ℕ) : (m.sum fun _ e => e) = m 0 + m 1 := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]

theorem aux_sym_2988 {f : MvPolynomial (Fin 2) ℚ} {m : Fin 2 →₀ ℕ} (hm : m ∈ f.support) :
    m 0 + m 1 ≤ f.totalDegree := by
  rw [← sum_lem_2]
  exact MvPolynomial.le_totalDegree hm

theorem mvpoly_coeff_eq_lem_57 (f : MvPolynomial (Fin 2) ℚ) (s t : ℚ) :
    MvPolynomial.eval ![s, t] f = ∑ m ∈ f.support, f.coeff m * (s ^ m 0 * t ^ m 1) := by
  simp [MvPolynomial.eval_eq', Fin.prod_univ_two]

theorem eval_eq_lem_61 {f : MvPolynomial (Fin 2) ℚ} (hf : f.totalDegree ≤ 1) (s t : ℚ) :
    MvPolynomial.eval ![s, t] f = MvPolynomial.eval ![0, 0] f
      + s * (MvPolynomial.eval ![1, 0] f - MvPolynomial.eval ![0, 0] f)
      + t * (MvPolynomial.eval ![0, 1] f - MvPolynomial.eval ![0, 0] f) := by
  calc MvPolynomial.eval ![s, t] f
        = ∑ m ∈ f.support, f.coeff m * (s ^ m 0 * t ^ m 1) := mvpoly_coeff_eq_lem_57 f s t
    _ = ∑ m ∈ f.support, (f.coeff m * ((0 : ℚ) ^ m 0 * (0 : ℚ) ^ m 1)
          + s * (f.coeff m * ((1 : ℚ) ^ m 0 * (0 : ℚ) ^ m 1)
            - f.coeff m * ((0 : ℚ) ^ m 0 * (0 : ℚ) ^ m 1))
          + t * (f.coeff m * ((0 : ℚ) ^ m 0 * (1 : ℚ) ^ m 1)
            - f.coeff m * ((0 : ℚ) ^ m 0 * (0 : ℚ) ^ m 1))) := by
      refine Finset.sum_congr rfl fun m hm => ?_
      have h := (aux_sym_2988 hm).trans hf
      obtain h | h | h :
          (m 0 = 0 ∧ m 1 = 0) ∨ (m 0 = 1 ∧ m 1 = 0) ∨ (m 0 = 0 ∧ m 1 = 1) := by omega
      all_goals simp [h.1, h.2, mul_comm]
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, mvpoly_coeff_eq_lem_57]

theorem mvpoly_eval_injective_lem {f : MvPolynomial (Fin 2) ℚ} (hf : f.totalDegree ≤ 1) :
    ¬ Function.Injective fun z : ℚ × ℚ => MvPolynomial.eval ![z.1, z.2] f := by
  intro hinj
  set a := MvPolynomial.eval ![1, 0] f - MvPolynomial.eval ![0, 0] f with ha
  set b := MvPolynomial.eval ![0, 1] f - MvPolynomial.eval ![0, 0] f with hb
  have h1 : ((b, -a) : ℚ × ℚ) = (0, 0) := hinj (by
    simp only
    rw [eval_eq_lem_61 hf b (-a), eval_eq_lem_61 hf 0 0]
    ring)
  have ha0 : a = 0 := by simpa using congrArg Prod.snd h1
  have h2 : ((1, 0) : ℚ × ℚ) = (0, 0) := hinj (by
    simp only
    linarith)
  simp at h2

def aux_sym_215 (c : ℚ) : aux_sym_3199 := C X + C (C c) * X

theorem poly_le_lem_101 (c : ℚ) : (aux_sym_215 c).natDegree ≤ 1 :=
  (natDegree_add_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans natDegree_X_le))

theorem coeff_eq_lem_187 (c : ℚ) : (aux_sym_215 c).coeff 1 = C c := by
  simp [aux_sym_215]

def mvpolyEvalDef_11 (f : MvPolynomial (Fin 2) ℚ) (c : ℚ) : aux_sym_3199 :=
  MvPolynomial.eval₂ (C.comp C) ![aux_sym_215 c, X] f

theorem mvpoly_eval_eq_lem_2 (f : MvPolynomial (Fin 2) ℚ) (c x y : ℚ) :
    (mvpolyEvalDef_11 f c).evalEval x y = MvPolynomial.eval ![x + c * y, y] f := by
  rw [← coe_evalEvalRingHom, mvpolyEvalDef_11, MvPolynomial.eval₂_comp_left]
  change _ = MvPolynomial.eval₂ (RingHom.id ℚ) ![x + c * y, y] f
  congr 1
  · ext a
    simp
  · funext i
    fin_cases i <;> simp [aux_sym_215]

theorem coeff_sum_eq_of_mvpoly_lem_46 (f : MvPolynomial (Fin 2) ℚ) (c : ℚ) :
    mvpolyEvalDef_11 f c = ∑ m ∈ f.support, C (C (f.coeff m)) * (aux_sym_215 c ^ m 0 * X ^ m 1) := by
  simp [mvpolyEvalDef_11, MvPolynomial.eval₂_eq', Fin.prod_univ_two]

theorem poly_le_lem_134 (c a : ℚ) (i j : ℕ) :
    (C (C a) * (aux_sym_215 c ^ i * X ^ j) : aux_sym_3199).natDegree ≤ i + j := by
  calc (C (C a) * (aux_sym_215 c ^ i * X ^ j) : aux_sym_3199).natDegree ≤ (aux_sym_215 c ^ i * X ^ j).natDegree :=
        natDegree_C_mul_le _ _
    _ ≤ (aux_sym_215 c ^ i).natDegree + (X ^ j : aux_sym_3199).natDegree := natDegree_mul_le
    _ ≤ i * 1 + j :=
        add_le_add (natDegree_pow_le_of_le i (poly_le_lem_101 c)) (natDegree_X_pow_le j)
    _ = i + j := by rw [mul_one]

theorem coeff_lem_27 (c a : ℚ) (i j : ℕ) :
    (C (C a) * (aux_sym_215 c ^ i * X ^ j) : aux_sym_3199).coeff (i + j) = C (a * c ^ i) := by
  have h := coeff_pow_of_natDegree_le (m := i) (poly_le_lem_101 c)
  rw [mul_one] at h
  rw [coeff_C_mul, coeff_mul_X_pow, h, coeff_eq_lem_187, map_mul, map_pow]

def mvpolyPolyCoeffDef_23 (f : MvPolynomial (Fin 2) ℚ) : ℚ[X] :=
  ∑ m ∈ f.support, if m 0 + m 1 = f.totalDegree then C (f.coeff m) * X ^ m 0 else 0

theorem mvpoly_poly_le_lem_21 (f : MvPolynomial (Fin 2) ℚ) (c : ℚ) :
    (mvpolyEvalDef_11 f c).natDegree ≤ f.totalDegree := by
  rw [coeff_sum_eq_of_mvpoly_lem_46]
  exact natDegree_sum_le_of_forall_le _ _ fun m hm => (poly_le_lem_134 c _ _ _).trans (aux_sym_2988 hm)

theorem mvpoly_coeff_eq_lem_17 (f : MvPolynomial (Fin 2) ℚ) (c : ℚ) :
    (mvpolyEvalDef_11 f c).coeff f.totalDegree = C ((mvpolyPolyCoeffDef_23 f).eval c) := by
  rw [coeff_sum_eq_of_mvpoly_lem_46, finsetSum_coeff, mvpolyPolyCoeffDef_23, eval_finsetSum, map_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  split_ifs with h
  · rw [← h, coeff_lem_27]
    simp
  · rw [coeff_eq_zero_of_natDegree_lt ((poly_le_lem_134 c _ _ _).trans_lt
      (lt_of_le_of_ne (aux_sym_2988 hm) h))]
    simp

theorem ne_zero_of_mvpoly_lem_29 {f : MvPolynomial (Fin 2) ℚ} (hf : f ≠ 0) : mvpolyPolyCoeffDef_23 f ≠ 0 := by
  have aux_sym_8036 : f.support.Nonempty := Finset.nonempty_iff_ne_empty.2 (by simpa using hf)
  obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup f.support aux_sym_8036 fun s => s.sum fun _ e => e
  have hd : m 0 + m 1 = f.totalDegree := by
    rw [← sum_lem_2, MvPolynomial.totalDegree, hmax]
  intro h0
  have h := congrArg (fun p => Polynomial.coeff p (m 0)) h0
  simp only [mvpolyPolyCoeffDef_23, finsetSum_coeff, coeff_zero] at h
  rw [Finset.sum_eq_single m] at h
  · exact (MvPolynomial.mem_support_iff.1 hm) (by simpa [hd] using h)
  · intro m' hm' hne'
    split_ifs with h'
    · rw [coeff_C_mul, coeff_X_pow]
      split_ifs with h_step_51736
      · refine absurd (Finsupp.ext fun i => ?_) hne'
        fin_cases i <;> simp <;> omega
      · exact mul_zero _
    · exact coeff_zero _
  · intro hm'
    exact absurd hm hm'

theorem aux_bijective_lem_10 (c : ℚ) :
    Function.Bijective fun z : ℚ × ℚ => (z.1 + c * z.2, z.2) := by
  constructor
  · rintro ⟨a, b⟩ ⟨a', b'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, rfl⟩ := h
    simp only [Prod.mk.injEq, and_true]
    linarith
  · rintro ⟨u, v⟩
    exact ⟨(u - c * v, v), by simp⟩

end AuxNs972

open Polynomial AuxNs972 in
theorem aux_sym_4519 : AuxNs972 := by
  intro f hf
  have hd : 2 ≤ f.totalDegree := by
    by_contra h
    exact mvpoly_eval_injective_lem (by omega) hf.1
  have aux_sym_706 : f ≠ 0 := by
    rintro rfl
    simp at hd
  have aux_sym_3246 : ¬ ∀ r, (mvpolyPolyCoeffDef_23 f).eval r = 0 := fun h =>
    ne_zero_of_mvpoly_lem_29 aux_sym_706 (Polynomial.funext fun r => by simpa using h r)
  obtain ⟨c, hc⟩ := not_forall.1 aux_sym_3246
  set e := (mvpolyPolyCoeffDef_23 f).eval c
  have hcoeff : (C (C e⁻¹) * mvpolyEvalDef_11 f c).coeff f.totalDegree = 1 := by
    rw [coeff_C_mul, mvpoly_coeff_eq_lem_17, ← map_mul, inv_mul_cancel₀ hc, map_one]
  have aux_sym_8921 : (C (C e⁻¹) * mvpolyEvalDef_11 f c).natDegree = f.totalDegree :=
    natDegree_eq_of_le_of_coeff_ne_zero ((natDegree_C_mul_le _ _).trans (mvpoly_poly_le_lem_21 f c))
      (by rw [hcoeff]; exact one_ne_zero)
  refine ⟨C (C e⁻¹) * mvpolyEvalDef_11 f c, ?_, aux_sym_8921 ▸ hd, ?_⟩
  · rw [Monic, leadingCoeff, aux_sym_8921, hcoeff]
  · have h : ev (C (C e⁻¹) * mvpolyEvalDef_11 f c) = (fun w => e⁻¹ * w) ∘
        (fun z : ℚ × ℚ => MvPolynomial.eval ![z.1, z.2] f) ∘
          fun z : ℚ × ℚ => (z.1 + c * z.2, z.2) := by
      funext z
      simp [ev, mvpoly_eval_eq_lem_2]
    rw [h]
    exact (mulLeft_bijective₀ _ (inv_ne_zero hc)).comp (hf.comp (aux_bijective_lem_10 c))

end aux_sym_5167.AuxNs288.AuxNs2543
