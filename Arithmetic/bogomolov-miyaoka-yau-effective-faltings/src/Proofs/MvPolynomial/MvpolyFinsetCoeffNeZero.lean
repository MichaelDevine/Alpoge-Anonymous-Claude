module
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Push

@[expose] public section

noncomputable section

namespace AuxNs3019.AuxNs4389.aux_sym_7037.MvpolyFinsetNs5

open MvPolynomial

section mvpolyAevalDef_16

variable {τ : Type}

private lemma coeff_finsupp_ne_zero_of_mvpoly_lem_2 {G : MvPolynomial τ ℤ} {s : τ} {m : τ →₀ ℕ}
    (h : (pderiv s G).coeff m ≠ 0) : G.coeff (m + Finsupp.single s 1) ≠ 0 := by
  rw [coeff_pderiv] at h
  exact left_ne_zero_of_mul h

private lemma mvpoly_ne_zero_lem_27 {G : MvPolynomial τ ℤ} {s : τ} (hs : s ∈ G.vars) :
    pderiv s G ≠ 0 := by
  classical
  obtain ⟨m, hm, aux_sym_4595⟩ := (mem_vars_iff_mem_support s).mp hs
  have hle : Finsupp.single s 1 ≤ m := by
    rw [Finsupp.single_le_iff]
    exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp aux_sym_4595)
  intro h
  have hc := congrArg (fun p => p.coeff (m - Finsupp.single s 1)) h
  simp only [coeff_pderiv, tsub_add_cancel_of_le hle, Finsupp.coe_tsub, Pi.sub_apply,
    Finsupp.single_eq_same, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply,
    mul_eq_zero] at hc
  rcases hc with h0 | h0
  · exact mem_support_iff.mp hm h0
  · omega

private lemma aux_sym_6705 {G : MvPolynomial τ ℤ} {d : ℕ} (s : τ)
    (hG : G.totalDegree ≤ d + 1) : (pderiv s G).totalDegree ≤ d := by
  refine Finset.sup_le fun m hm => ?_
  have h := le_totalDegree (mem_support_iff.mpr (coeff_finsupp_ne_zero_of_mvpoly_lem_2 (mem_support_iff.mp hm)))
  change (m + Finsupp.single s 1).degree ≤ _ at h
  change m.degree ≤ d
  rw [map_add, Finsupp.degree_single] at h
  omega

private lemma mvpoly_coeff_le_lem_44 {G : MvPolynomial τ ℤ} {d : ℕ} (s : τ)
    (hG : G.totalDegree ≤ d) (m : τ →₀ ℕ) :
    ((pderiv s G).coeff m).natAbs ≤ (G.coeff (m + Finsupp.single s 1)).natAbs * d := by
  by_cases h : (pderiv s G).coeff m = 0
  · simp [h]
  have h1 := le_totalDegree (mem_support_iff.mpr (coeff_finsupp_ne_zero_of_mvpoly_lem_2 h))
  have h2 := Finsupp.le_degree s (m + Finsupp.single s 1)
  change (m + Finsupp.single s 1).degree ≤ _ at h1
  rw [Finsupp.add_apply, Finsupp.single_eq_same] at h2
  rw [coeff_pderiv, Int.natAbs_mul]
  have h3 : ((m s : ℤ) + 1).natAbs = m s + 1 := by omega
  rw [h3]
  exact Nat.mul_le_mul le_rfl (by omega)

private lemma mvpoly_coeff_le_lem_47 {G : MvPolynomial τ ℤ} {d : ℕ} (s : τ)
    (hG : G.totalDegree ≤ d) :
    ∑ a ∈ (pderiv s G).support, ((pderiv s G).coeff a).natAbs ≤
      (∑ a ∈ G.support, (G.coeff a).natAbs) * d := by
  classical
  calc ∑ a ∈ (pderiv s G).support, ((pderiv s G).coeff a).natAbs
      ≤ ∑ a ∈ (pderiv s G).support, (G.coeff (a + Finsupp.single s 1)).natAbs * d :=
        Finset.sum_le_sum fun a _ => mvpoly_coeff_le_lem_44 s hG a
    _ = (∑ b ∈ (pderiv s G).support.image (· + Finsupp.single s 1), (G.coeff b).natAbs) * d := by
        rw [Finset.sum_mul, Finset.sum_image fun a _ b _ h => add_right_cancel h]
    _ ≤ (∑ a ∈ G.support, (G.coeff a).natAbs) * d := by
        refine Nat.mul_le_mul_right _ (Finset.sum_le_sum_of_subset fun b hb => ?_)
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
        exact mem_support_iff.mpr (coeff_finsupp_ne_zero_of_mvpoly_lem_2 (mem_support_iff.mp ha))

private lemma mem_of_mvpoly_aeval_lem {F : Type} [Field F] [CharZero F] (x : τ → F)
    {G : MvPolynomial τ ℤ} (hG : G ≠ 0) (hx : aeval x G = 0) : ∃ l, l ∈ G.vars := by
  by_contra h
  push Not at h
  have hC : G = C (G.coeff 0) := vars_eq_empty_iff_eq_C.mp (Finset.eq_empty_of_forall_notMem h)
  have h0 : G.coeff 0 ≠ 0 := fun h0 => hG (by rw [hC, h0, C_0])
  rw [hC, aeval_C, algebraMap_int_eq, eq_intCast, Int.cast_eq_zero] at hx
  exact h0 hx

theorem mvpoly_aeval_ne_zero_lem_9 {F : Type} [Field F] [CharZero F] (x : τ → F) {d c : ℕ}
    {G : MvPolynomial τ ℤ} (hG : G ≠ 0) (hd : G.totalDegree ≤ d)
    (hc : ∑ a ∈ G.support, (G.coeff a).natAbs ≤ c) (hx : aeval x G = 0) :
    ∃ (H : MvPolynomial τ ℤ) (s : τ), H.totalDegree ≤ d ∧
      ∑ a ∈ H.support, (H.coeff a).natAbs ≤ c * d ^ d ∧ aeval x H = 0 ∧
      aeval x (pderiv s H) ≠ 0 := by
  induction d generalizing c G with
  | zero =>
    obtain ⟨l, hl⟩ := mem_of_mvpoly_aeval_lem x hG hx
    rw [totalDegree_eq_zero_iff_eq_C.mp (Nat.le_zero.mp hd), vars_C] at hl
    exact absurd hl (Finset.notMem_empty l)
  | succ d ih =>
    obtain ⟨s, hs⟩ := mem_of_mvpoly_aeval_lem x hG hx
    by_cases h1 : aeval x (pderiv s G) = 0
    · obtain ⟨H, s', hd', hc', h0, h2⟩ := ih (mvpoly_ne_zero_lem_27 hs) (aux_sym_6705 s hd)
        ((mvpoly_coeff_le_lem_47 s hd).trans (Nat.mul_le_mul_right _ hc)) h1
      refine ⟨H, s', by omega, hc'.trans ?_, h0, h2⟩
      rw [mul_assoc, pow_succ']
      exact Nat.mul_le_mul_left c (Nat.mul_le_mul_left (d + 1) (Nat.pow_le_pow_left (by omega) d))
    · exact ⟨G, s, hd, hc.trans (Nat.le_mul_of_pos_right c (by positivity)), hx, h1⟩

end mvpolyAevalDef_16

section wittMatrixDef

variable {ι F : Type} [Fintype ι] [Field F]

def aux_sym_3509 (x v : ι → F) (P : MvPolynomial ι ℤ) : F :=
  ∑ l, v l * aeval x (pderiv l P)

theorem eq_of_mvpoly_lem_102 (x v : ι → F) (P Q : MvPolynomial ι ℤ) :
    aux_sym_3509 x v (P - Q) = aux_sym_3509 x v P - aux_sym_3509 x v Q := by
  simp only [aux_sym_3509, map_sub, mul_sub, Finset.sum_sub_distrib]

theorem aeval_eq_of_mvpoly_lem_157 (x v : ι → F) (P Q : MvPolynomial ι ℤ) :
    aux_sym_3509 x v (P * Q) = aux_sym_3509 x v P * aeval x Q + aeval x P * aux_sym_3509 x v Q := by
  simp only [aux_sym_3509, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [pderiv_mul, map_add, map_mul, map_mul]
  ring

theorem aux_eq_lem_1862 (x v : ι → F) (w : ι) : aux_sym_3509 x v (X w) = v w := by
  rw [aux_sym_3509, Finset.sum_eq_single w]
  · rw [pderiv_X_self, map_one, mul_one]
  · intro l _ hl
    rw [pderiv_X_of_ne (Ne.symm hl), map_zero, mul_zero]
  · exact fun h => absurd (Finset.mem_univ w) h

theorem aux_eq_zero_lem_2092 (x v : ι → F) : aux_sym_3509 x v 1 = 0 := by
  simp [aux_sym_3509]

theorem eq_zero_of_mvpoly_lem_7 (x v : ι → F) {P : MvPolynomial ι ℤ} (h : ∀ l ∈ P.vars, v l = 0) :
    aux_sym_3509 x v P = 0 := by
  refine Finset.sum_eq_zero fun l _ => ?_
  by_cases hl : l ∈ P.vars
  · rw [h l hl, zero_mul]
  · rw [pderiv_eq_zero_of_notMem_vars hl, map_zero, mul_zero]

theorem mvpoly_aeval_lem_74 (x v : ι → F) (w : ι) (Q : MvPolynomial Unit ℤ) :
    aux_sym_3509 x v (rename (fun _ : Unit => w) Q) =
      v w * aeval x (rename (fun _ : Unit => w) (pderiv () Q)) := by
  rw [aux_sym_3509, Finset.sum_eq_single w]
  · exact congrArg (fun P => v w * aeval x P)
      (pderiv_rename (f := fun _ : Unit => w) (fun a c _ => Subsingleton.elim a c) () Q)
  · intro l _ hl
    rw [pderiv_eq_zero_of_notMem_vars, map_zero, mul_zero]
    intro hm
    obtain ⟨u, -, hu⟩ := mem_vars_rename _ Q hm
    exact hl hu.symm
  · exact fun h => absurd (Finset.mem_univ _) h

end wittMatrixDef

end AuxNs3019.AuxNs4389.aux_sym_7037.MvpolyFinsetNs5
