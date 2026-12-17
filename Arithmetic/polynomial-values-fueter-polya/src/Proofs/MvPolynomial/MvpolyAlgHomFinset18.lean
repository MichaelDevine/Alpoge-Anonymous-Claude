module
public import Proofs.MvPolynomial.MvpolyPolyAlgHom51

@[expose] public section

noncomputable section

namespace aux_sym_5167.AuxNs288.AuxNs4518

open MvPolynomial

namespace MvpolyAlgHomNs6

def auxDef_2078 (i j : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 i + Finsupp.single 1 j

def auxDef_1910 (f : aux_sym_3199) (i j : ℕ) : ℚ := f.coeff (auxDef_2078 i j)

lemma aux_eq_lem_13841 (i j : ℕ) : auxDef_2078 i j 0 = i := by simp [auxDef_2078]

lemma aux_eq_lem_1544 (i j : ℕ) : auxDef_2078 i j 1 = j := by simp [auxDef_2078]

lemma aux_eq_lem_12190 (m : Fin 2 →₀ ℕ) : m = auxDef_2078 (m 0) (m 1) := by
  ext k; fin_cases k <;> simp [auxDef_2078]

lemma aux_sym_2988 {f : aux_sym_3199} (hf : f.totalDegree ≤ 2) {m : Fin 2 →₀ ℕ} (hm : m ∈ f.support) :
    m 0 + m 1 ≤ 2 := by
  have h := le_totalDegree hm
  have h2 : (m.sum fun _ e => e) = m 0 + m 1 := by
    rw [Finsupp.sum_fintype _ _ (by simp)]; simp [Fin.sum_univ_two]
  omega

lemma eval_eq_of_mvpoly_lem_42 {f : aux_sym_3199} (hf : f.totalDegree ≤ 2) (x : Fin 2 → ℚ) :
    eval x f = auxDef_1910 f 2 0 * x 0 ^ 2 + auxDef_1910 f 1 1 * (x 0 * x 1) + auxDef_1910 f 0 2 * x 1 ^ 2 +
      auxDef_1910 f 1 0 * x 0 + auxDef_1910 f 0 1 * x 1 + auxDef_1910 f 0 0 := by
  have hinj : Set.InjOn (fun p : ℕ × ℕ => auxDef_2078 p.1 p.2) Set.univ := by
    intro p _ q _ h
    have h0 := congrArg (fun m : Fin 2 →₀ ℕ => m 0) h
    have h1 := congrArg (fun m : Fin 2 →₀ ℕ => m 1) h
    simp only [aux_eq_lem_13841, aux_eq_lem_1544] at h0 h1
    exact Prod.ext h0 h1
  have hsub : f.support ⊆ ({(2, 0), (1, 1), (0, 2), (1, 0), (0, 1), (0, 0)} : Finset (ℕ × ℕ)).image
      (fun p => auxDef_2078 p.1 p.2) := by
    intro m hm
    have h := aux_sym_2988 hf hm
    rw [Finset.mem_image]
    refine ⟨(m 0, m 1), ?_, (aux_eq_lem_12190 m).symm⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    omega
  rw [eval_eq', Finset.sum_subset hsub, Finset.sum_image (fun p _ q _ h => hinj trivial trivial h)]
  · simp [Fin.prod_univ_two, auxDef_1910, aux_eq_lem_13841, aux_eq_lem_1544]
    ring
  · intro m _ hm
    rw [mem_support_iff, not_not] at hm
    simp [hm]

lemma le_of_mvpoly_lem_86 {f : aux_sym_3199} (hf : f.totalDegree ≤ 2) (h : auxDef_1910 f 2 0 = 0) :
    f.degreeOf 0 ≤ 1 := by
  rw [degreeOf_le_iff]
  intro m hm
  have h2 := aux_sym_2988 hf hm
  by_contra hc
  rw [mem_support_iff] at hm
  apply hm
  rw [aux_eq_lem_12190 m, show m 0 = 2 by omega, show m 1 = 0 by omega]
  exact h

def aux_sym_4519 (w : ℚ) : aux_sym_3199 ≃ₐ[ℚ] aux_sym_3199 :=
  AlgEquiv.ofAlgHom (aeval ![C w * X 0 + X 1, X 0]) (aeval ![X 1, X 0 - C w * X 1])
    (by apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp)
    (by apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp)

lemma aux_eq_lem_6310 (w : ℚ) (z : ℚ × ℚ) : aux_sym_3472 (aux_sym_4519 w) z = (w * z.1 + z.2, z.1) := by
  simp [aux_sym_3472, aux_sym_4519, ev]

lemma eval_eq_lem_119 (w : ℚ) (f : aux_sym_3199) (x : Fin 2 → ℚ) :
    eval x (aux_sym_4519 w f) = eval ![w * x 0 + x 1, x 0] f := by
  have h1 : eval x (aux_sym_4519 w f) = aeval x (aeval ![C w * X 0 + X 1, X 0] f) := rfl
  have h2 : (fun i => aeval x (![C w * X 0 + X 1, X 0] i)) = ![w * x 0 + x 1, x 0] := by
    funext i; fin_cases i <;> simp
  rw [h1, comp_aeval_apply, h2, aeval_eq_eval]


lemma aux_eq_zero_lem_848 (a b g : ℚ) : (C a * X 1 ^ 2 + C b * X 1 + C g : aux_sym_3199).degreeOf 0 = 0 := by
  have hX : (X 1 : aux_sym_3199).degreeOf 0 = 0 := by simp [degreeOf_X]
  apply Nat.eq_zero_of_le_zero
  refine (degreeOf_add_le _ _ _).trans
    (max_le ((degreeOf_add_le _ _ _).trans (max_le ?_ ?_)) (by simp))
  · refine (degreeOf_C_mul_le _ _ _).trans ((degreeOf_pow_le _ _ _).trans ?_)
    simp [hX]
  · exact (degreeOf_C_mul_le _ _ _).trans hX.le

lemma aux_le_lem_8980 (p q : aux_sym_3199) (hp : p.degreeOf 0 = 0) (hq : q.degreeOf 0 = 0) :
    (X 0 * p + q).degreeOf 0 ≤ 1 := by
  refine (degreeOf_add_le _ _ _).trans (max_le ((degreeOf_mul_le _ _ _).trans ?_) (by omega))
  simp [hp]

lemma of_mvpoly_lem_105 {f : aux_sym_3199} {S : Set (ℚ × ℚ)} (hf : f.totalDegree ≤ 2) (hS : aux_sym_4585 S) (w : ℚ)
    (hw : auxDef_1910 f 2 0 * w ^ 2 + auxDef_1910 f 1 1 * w + auxDef_1910 f 0 2 = 0) : auxDef_12235 f S := by
  refine ⟨aux_sym_4519 w, 0, by simp [aux_eq_lem_6310], ?_, ?_⟩
  · have heq : aux_sym_4519 w f = X 0 * (C (2 * auxDef_1910 f 2 0 * w + auxDef_1910 f 1 1) * X 1 +
          C (auxDef_1910 f 1 0 * w + auxDef_1910 f 0 1)) +
        (C (auxDef_1910 f 2 0) * X 1 ^ 2 + C (auxDef_1910 f 1 0) * X 1 + C (auxDef_1910 f 0 0)) := by
      apply MvPolynomial.funext
      intro x
      rw [eval_eq_lem_119, eval_eq_of_mvpoly_lem_42 hf]
      simp
      linear_combination x 0 ^ 2 * hw
    rw [heq]
    apply aux_le_lem_8980 _ _ _ (aux_eq_zero_lem_848 _ _ _)
    have := aux_eq_zero_lem_848 0 (2 * auxDef_1910 f 2 0 * w + auxDef_1910 f 1 1)
      (auxDef_1910 f 1 0 * w + auxDef_1910 f 0 1)
    simpa using this
  · intro c hc
    obtain ⟨c', hc'⟩ := hS (|w| + 1)
    refine ⟨max c' c, fun t ht => ?_⟩
    have htc : c < t := lt_of_le_of_lt (le_max_right _ _) ht
    rw [aux_eq_lem_6310]
    apply hc'
    · calc |w * t + c| ≤ |w * t| + |c| := abs_add_le _ _
        _ = |w| * t + c := by rw [abs_mul, abs_of_pos (hc.trans htc), abs_of_pos hc]
        _ ≤ (|w| + 1) * t := by nlinarith
    · exact lt_of_le_of_lt (le_max_left _ _) ht

lemma of_mvpoly_lem_359 {f : aux_sym_3199} (hf : f.totalDegree ≤ 2) (ha : auxDef_1910 f 2 0 ≠ 0)
    (hD : ¬ IsSquare (auxDef_1910 f 1 1 ^ 2 - 4 * auxDef_1910 f 2 0 * auxDef_1910 f 0 2)) : AuxNs397 f := by
  set a := auxDef_1910 f 2 0 with ha'
  set b := auxDef_1910 f 1 1 with hb'
  set c := auxDef_1910 f 0 2 with hc'
  set d := auxDef_1910 f 1 0 with hd'
  set e := auxDef_1910 f 0 1 with aux_sym_7719
  set g := auxDef_1910 f 0 0 with hg'
  set D := b ^ 2 - 4 * a * c with h_step_7547
  have hD0 : D ≠ 0 := fun h => hD ⟨0, by rw [h]; ring⟩
  have hden : (D.den : ℚ) ≠ 0 := by positivity
  have hnum : (D.num : ℚ) = D * D.den := (Rat.mul_den_eq_num D).symm
  set L := 4 * a * e - 2 * b * d with hL
  right
  refine ⟨C (2 * a) * X 0 + C b * X 1 + C d, C (1 / (D.den : ℚ)) * (X 1 - C (L / (2 * D))),
    D.num * D.den, 1 / (4 * a), (4 * a * g - d ^ 2 + L ^ 2 / (4 * D)) / (4 * a), ?_, ?_⟩
  · rintro ⟨r, hr⟩
    apply hD
    refine ⟨r / D.den, ?_⟩
    have hr' : (D.num : ℚ) * D.den = (r : ℚ) * r := by exact_mod_cast hr
    rw [hnum] at hr'
    field_simp
    linear_combination hr'
  · apply MvPolynomial.funext
    intro x
    rw [eval_eq_of_mvpoly_lem_42 hf]
    simp only [map_add, map_mul, map_sub, eval_C, eval_X, map_pow]
    push_cast
    rw [hnum]
    field_simp
    rw [h_step_7547, hL]
    ring

end MvpolyAlgHomNs6

open MvpolyAlgHomNs6 in
theorem aux_sym_2817 : mvpolyDef_5 := by
  intro f S hf hS
  by_cases ha : auxDef_1910 f 2 0 = 0
  · exact Or.inr (Or.inr (le_of_mvpoly_lem_86 hf ha))
  by_cases hD : IsSquare (auxDef_1910 f 1 1 ^ 2 - 4 * auxDef_1910 f 2 0 * auxDef_1910 f 0 2)
  · obtain ⟨r, hr⟩ := hD
    refine Or.inl (of_mvpoly_lem_105 hf hS ((r - auxDef_1910 f 1 1) / (2 * auxDef_1910 f 2 0)) ?_)
    field_simp
    linear_combination (-1 : ℚ) * hr
  · exact Or.inr (Or.inl (of_mvpoly_lem_359 hf ha hD))
end aux_sym_5167.AuxNs288.AuxNs4518
