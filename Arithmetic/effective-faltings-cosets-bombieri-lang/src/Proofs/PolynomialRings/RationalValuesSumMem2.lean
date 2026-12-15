module
public import Proofs.PolynomialRings.RationalValuesDefsNoRatPairing

@[expose] public section

noncomputable section

namespace Arithmetic2.Deduction.RationalValues

namespace CoreArithmeticNs502

open Polynomial

theorem sum_mem_lem_2 (m : Fin 2 →₀ ℕ) : (m.sum fun _ e => e) = m 0 + m 1 := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]

theorem convex_measure_le_lem_1108 {f : MvPolynomial (Fin 2) ℚ} {m : Fin 2 →₀ ℕ} (hm : m ∈ f.support) :
    m 0 + m 1 ≤ f.totalDegree := by
  rw [← sum_mem_lem_2]
  exact MvPolynomial.le_totalDegree hm

theorem mvpoly_poly_supp_mem_lem_94 (f : MvPolynomial (Fin 2) ℚ) (s t : ℚ) :
    MvPolynomial.eval ![s, t] f = ∑ m ∈ f.support, f.coeff m * (s ^ m 0 * t ^ m 1) := by
  simp [MvPolynomial.eval_eq', Fin.prod_univ_two]

theorem sum_eq_lem_1108 {f : MvPolynomial (Fin 2) ℚ} (hf : f.totalDegree ≤ 1) (s t : ℚ) :
    MvPolynomial.eval ![s, t] f = MvPolynomial.eval ![0, 0] f
      + s * (MvPolynomial.eval ![1, 0] f - MvPolynomial.eval ![0, 0] f)
      + t * (MvPolynomial.eval ![0, 1] f - MvPolynomial.eval ![0, 0] f) := by
  calc MvPolynomial.eval ![s, t] f
        = ∑ m ∈ f.support, f.coeff m * (s ^ m 0 * t ^ m 1) := mvpoly_poly_supp_mem_lem_94 f s t
    _ = ∑ m ∈ f.support, (f.coeff m * ((0 : ℚ) ^ m 0 * (0 : ℚ) ^ m 1)
          + s * (f.coeff m * ((1 : ℚ) ^ m 0 * (0 : ℚ) ^ m 1)
            - f.coeff m * ((0 : ℚ) ^ m 0 * (0 : ℚ) ^ m 1))
          + t * (f.coeff m * ((0 : ℚ) ^ m 0 * (1 : ℚ) ^ m 1)
            - f.coeff m * ((0 : ℚ) ^ m 0 * (0 : ℚ) ^ m 1))) := by
      refine Finset.sum_congr rfl fun m hm => ?_
      have h := (convex_measure_le_lem_1108 hm).trans hf
      obtain h | h | h :
          (m 0 = 0 ∧ m 1 = 0) ∨ (m 0 = 1 ∧ m 1 = 0) ∨ (m 0 = 0 ∧ m 1 = 1) := by omega
      all_goals simp [h.1, h.2, mul_comm]
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, mvpoly_poly_supp_mem_lem_94]

theorem mvpoly_poly_eq_lem_22 {f : MvPolynomial (Fin 2) ℚ} (hf : f.totalDegree ≤ 1) :
    ¬ Function.Injective fun z : ℚ × ℚ => MvPolynomial.eval ![z.1, z.2] f := by
  intro hinj
  set a := MvPolynomial.eval ![1, 0] f - MvPolynomial.eval ![0, 0] f with ha
  set b := MvPolynomial.eval ![0, 1] f - MvPolynomial.eval ![0, 0] f with hb
  have h1 : ((b, -a) : ℚ × ℚ) = (0, 0) := hinj (by
    simp only
    rw [sum_eq_lem_1108 hf b (-a), sum_eq_lem_1108 hf 0 0]
    ring)
  have ha0 : a = 0 := by simpa using congrArg Prod.snd h1
  have h2 : ((1, 0) : ℚ × ℚ) = (0, 0) := hinj (by
    simp only
    linarith)
  simp at h2

def poly_eq_lem_2 (c : ℚ) : BinaryPolynomial := C X + C (C c) * X

theorem coeff_nat_deg_le_lem_56 (c : ℚ) : (poly_eq_lem_2 c).natDegree ≤ 1 :=
  (natDegree_add_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans natDegree_X_le))

theorem mvpoly_poly_coeff_eq_lem_220 (c : ℚ) : (poly_eq_lem_2 c).coeff 1 = C c := by
  simp [poly_eq_lem_2]

def mvpolyPolyMvpolyDef_86 (f : MvPolynomial (Fin 2) ℚ) (c : ℚ) : BinaryPolynomial :=
  MvPolynomial.eval₂ (C.comp C) ![poly_eq_lem_2 c, X] f

theorem mvpoly_poly_eq_lem_78 (f : MvPolynomial (Fin 2) ℚ) (c x y : ℚ) :
    (mvpolyPolyMvpolyDef_86 f c).evalEval x y = MvPolynomial.eval ![x + c * y, y] f := by
  rw [← coe_evalEvalRingHom, mvpolyPolyMvpolyDef_86, MvPolynomial.eval₂_comp_left]
  change _ = MvPolynomial.eval₂ (RingHom.id ℚ) ![x + c * y, y] f
  congr 1
  · ext a
    simp
  · funext i
    fin_cases i <;> simp [poly_eq_lem_2]

theorem supp_coeff_mem_of_mvpoly_poly_lem_108 (f : MvPolynomial (Fin 2) ℚ) (c : ℚ) :
    mvpolyPolyMvpolyDef_86 f c = ∑ m ∈ f.support, C (C (f.coeff m)) * (poly_eq_lem_2 c ^ m 0 * X ^ m 1) := by
  simp [mvpolyPolyMvpolyDef_86, MvPolynomial.eval₂_eq', Fin.prod_univ_two]

theorem nat_deg_le_lem_204 (c a : ℚ) (i j : ℕ) :
    (C (C a) * (poly_eq_lem_2 c ^ i * X ^ j) : BinaryPolynomial).natDegree ≤ i + j := by
  calc (C (C a) * (poly_eq_lem_2 c ^ i * X ^ j) : BinaryPolynomial).natDegree ≤ (poly_eq_lem_2 c ^ i * X ^ j).natDegree :=
        natDegree_C_mul_le _ _
    _ ≤ (poly_eq_lem_2 c ^ i).natDegree + (X ^ j : BinaryPolynomial).natDegree := natDegree_mul_le
    _ ≤ i * 1 + j :=
        add_le_add (natDegree_pow_le_of_le i (coeff_nat_deg_le_lem_56 c)) (natDegree_X_pow_le j)
    _ = i + j := by rw [mul_one]

theorem mvpoly_poly_coeff_eq_lem_68 (c a : ℚ) (i j : ℕ) :
    (C (C a) * (poly_eq_lem_2 c ^ i * X ^ j) : BinaryPolynomial).coeff (i + j) = C (a * c ^ i) := by
  have h := coeff_pow_of_natDegree_le (m := i) (coeff_nat_deg_le_lem_56 c)
  rw [mul_one] at h
  rw [coeff_C_mul, coeff_mul_X_pow, h, mvpoly_poly_coeff_eq_lem_220, map_mul, map_pow]

def IsMvpolyPolySuppLePred30 (f : MvPolynomial (Fin 2) ℚ) : ℚ[X] :=
  ∑ m ∈ f.support, if m 0 + m 1 = f.totalDegree then C (f.coeff m) * X ^ m 0 else 0

theorem nat_deg_tot_deg_le_of_mvpoly_poly_lem_10 (f : MvPolynomial (Fin 2) ℚ) (c : ℚ) :
    (mvpolyPolyMvpolyDef_86 f c).natDegree ≤ f.totalDegree := by
  rw [supp_coeff_mem_of_mvpoly_poly_lem_108]
  exact natDegree_sum_le_of_forall_le _ _ fun m hm => (nat_deg_le_lem_204 c _ _ _).trans (convex_measure_le_lem_1108 hm)

theorem coeff_tot_deg_eq_of_mvpoly_poly_lem (f : MvPolynomial (Fin 2) ℚ) (c : ℚ) :
    (mvpolyPolyMvpolyDef_86 f c).coeff f.totalDegree = C ((IsMvpolyPolySuppLePred30 f).eval c) := by
  rw [supp_coeff_mem_of_mvpoly_poly_lem_108, finsetSum_coeff, IsMvpolyPolySuppLePred30, eval_finsetSum, map_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  split_ifs with h
  · rw [← h, mvpoly_poly_coeff_eq_lem_68]
    simp
  · rw [coeff_eq_zero_of_natDegree_lt ((nat_deg_le_lem_204 c _ _ _).trans_lt
      (lt_of_le_of_ne (convex_measure_le_lem_1108 hm) h))]
    simp

theorem supp_ne_zero_of_mvpoly_poly_lem_2 {f : MvPolynomial (Fin 2) ℚ} (hf : f ≠ 0) : IsMvpolyPolySuppLePred30 f ≠ 0 := by
  have coeff_ne_zero_of_val_lem : f.support.Nonempty := Finset.nonempty_iff_ne_empty.2 (by simpa using hf)
  obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup f.support coeff_ne_zero_of_val_lem fun s => s.sum fun _ e => e
  have hd : m 0 + m 1 = f.totalDegree := by
    rw [← sum_mem_lem_2, MvPolynomial.totalDegree, hmax]
  intro h0
  have h := congrArg (fun p => Polynomial.coeff p (m 0)) h0
  simp only [IsMvpolyPolySuppLePred30, finsetSum_coeff, coeff_zero] at h
  rw [Finset.sum_eq_single m] at h
  · exact (MvPolynomial.mem_support_iff.1 hm) (by simpa [hd] using h)
  · intro m' hm' hne'
    split_ifs with h'
    · rw [coeff_C_mul, coeff_X_pow]
      split_ifs with h_deriv_hyp_28
      · refine absurd (Finsupp.ext fun i => ?_) hne'
        fin_cases i <;> simp <;> omega
      · exact mul_zero _
    · exact coeff_zero _
  · intro hm'
    exact absurd hm hm'

theorem polynomial_rings_eq_of_bij_lem (c : ℚ) :
    Function.Bijective fun z : ℚ × ℚ => (z.1 + c * z.2, z.2) := by
  constructor
  · rintro ⟨a, b⟩ ⟨a', b'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, rfl⟩ := h
    simp only [Prod.mk.injEq, and_true]
    linarith
  · rintro ⟨u, v⟩
    exact ⟨(u - c * v, v), by simp⟩

end CoreArithmeticNs502

open Polynomial CoreArithmeticNs502 in
theorem wittSubspaceDef_454 : CoreArithmeticNs502 := by
  intro f hf
  have hd : 2 ≤ f.totalDegree := by
    by_contra h
    exact mvpoly_poly_eq_lem_22 (by omega) hf.1
  have core_arithmetic_eq_zero_lem_46 : f ≠ 0 := by
    rintro rfl
    simp at hd
  have core_arithmetic_eq_lem_7230 : ¬ ∀ r, (IsMvpolyPolySuppLePred30 f).eval r = 0 := fun h =>
    supp_ne_zero_of_mvpoly_poly_lem_2 core_arithmetic_eq_zero_lem_46 (Polynomial.funext fun r => by simpa using h r)
  obtain ⟨c, hc⟩ := not_forall.1 core_arithmetic_eq_lem_7230
  set e := (IsMvpolyPolySuppLePred30 f).eval c
  have hcoeff : (C (C e⁻¹) * mvpolyPolyMvpolyDef_86 f c).coeff f.totalDegree = 1 := by
    rw [coeff_C_mul, coeff_tot_deg_eq_of_mvpoly_poly_lem, ← map_mul, inv_mul_cancel₀ hc, map_one]
  have IsPolyCoeffNatDegLePred6 : (C (C e⁻¹) * mvpolyPolyMvpolyDef_86 f c).natDegree = f.totalDegree :=
    natDegree_eq_of_le_of_coeff_ne_zero ((natDegree_C_mul_le _ _).trans (nat_deg_tot_deg_le_of_mvpoly_poly_lem_10 f c))
      (by rw [hcoeff]; exact one_ne_zero)
  refine ⟨C (C e⁻¹) * mvpolyPolyMvpolyDef_86 f c, ?_, IsPolyCoeffNatDegLePred6 ▸ hd, ?_⟩
  · rw [Monic, leadingCoeff, IsPolyCoeffNatDegLePred6, hcoeff]
  · have h : ev (C (C e⁻¹) * mvpolyPolyMvpolyDef_86 f c) = (fun w => e⁻¹ * w) ∘
        (fun z : ℚ × ℚ => MvPolynomial.eval ![z.1, z.2] f) ∘
          fun z : ℚ × ℚ => (z.1 + c * z.2, z.2) := by
      funext z
      simp [ev, mvpoly_poly_eq_lem_78]
    rw [h]
    exact (mulLeft_bijective₀ _ (inv_ne_zero hc)).comp (hf.comp (polynomial_rings_eq_of_bij_lem c))

end Arithmetic2.Deduction.RationalValues
