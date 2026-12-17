module
public import Proofs.MvPolynomial.MvpolyPolyAlgHom51

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs288.AuxNs4518
open Polynomial

namespace PolyAlgHomNs4

theorem aux_lem_6521 {f : aux_sym_3199} {lam μ : ℚ} {j : ℕ} (hj : j ∈ (aux_decl_391 f lam μ).support) :
    ∃ m₁ : ℕ, (j : ℚ) * lam + m₁ = μ := by
  classical
  rw [Polynomial.mem_support_iff, aux_decl_391, Polynomial.finsetSum_coeff] at hj
  obtain ⟨m, hm, aux_sym_8036⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj
  rw [Polynomial.coeff_monomial] at aux_sym_8036
  rw [Finset.mem_filter] at hm
  have h0 : m 0 = j := by
    by_contra h
    exact aux_sym_8036 (by simp [h])
  exact ⟨m 1, by rw [← hm.2, wt, h0]⟩

theorem aux_eq_lem_7603 {lam : ℚ} (h : 0 < lam) :
    ∃ P : ℕ, lam * lam.den = P ∧ Nat.Coprime lam.den P ∧ lam.num = P := by
  obtain ⟨P, hP⟩ := Int.eq_ofNat_of_zero_le (Rat.num_pos.mpr h).le
  refine ⟨P, ?_, ?_, hP⟩
  · rw [Rat.mul_den_eq_num, hP]
    rfl
  · have := lam.reduced
    rw [hP] at this
    simpa using this.symm

theorem aux_lem_460 {f : aux_sym_3199} {lam μ : ℚ} {P : ℕ} (hP : lam * lam.den = P)
    (hcop : Nat.Coprime lam.den P) {i s : ℕ} (hi : i ∈ (aux_decl_391 f lam μ).support)
    (hj : i + s ∈ (aux_decl_391 f lam μ).support) : lam.den ∣ s := by
  obtain ⟨a, ha⟩ := aux_lem_6521 hi
  obtain ⟨b, hb⟩ := aux_lem_6521 hj
  have hq : ((s * P + b * lam.den : ℕ) : ℚ) = ((a * lam.den : ℕ) : ℚ) := by
    push_cast at hb ⊢
    linear_combination (lam.den : ℚ) * (hb - ha) - (s : ℚ) * hP
  have hq' : s * P + b * lam.den = a * lam.den := by exact_mod_cast hq
  have hdvd : lam.den ∣ s * P + b * lam.den := ⟨a, by rw [hq', mul_comm]⟩
  exact hcop.dvd_of_dvd_mul_right ((Nat.dvd_add_left (dvd_mul_left _ _)).mp hdvd)

theorem poly_eq_of_coeff_lem_2 {E : ℚ[X]} {q t : ℕ} (hq : 0 < q) (aux_sym_8976 : ∀ d < t, E.coeff d = 0)
    (aux_sym_2720 : ∀ j, E.coeff (j + t) ≠ 0 → q ∣ j) : ∃ G : ℚ[X], E = X ^ t * expand ℚ q G := by
  obtain ⟨E₁, h_step_20940⟩ : X ^ t ∣ E := Polynomial.X_pow_dvd_iff.mpr aux_sym_8976
  refine ⟨contract q E₁, ?_⟩
  rw [h_step_20940]
  congr 1
  ext n
  rw [coeff_expand hq, coeff_contract hq.ne']
  split_ifs with h
  · rw [Nat.div_mul_cancel h]
  · by_contra aux_sym_8036
    apply h
    apply aux_sym_2720
    rw [h_step_20940, coeff_X_pow_mul]
    exact aux_sym_8036

theorem poly_le_lem_6 {a : ℝ} (ha : a ≠ 0) {q : ℕ} (hq : 0 < q) :
    (X ^ q - C (a ^ q) : ℝ[X]).rootMultiplicity a ≤ 1 := by
  by_contra h
  rw [not_le, one_lt_rootMultiplicity_iff_isRoot (X_pow_sub_C_ne_zero hq _)] at h
  have h2 := h.2
  simp only [IsRoot, derivative_sub, derivative_C, sub_zero, derivative_X_pow] at h2
  simp [ha, hq.ne'] at h2

theorem le_of_poly_lem_68 {F : ℝ[X]} (hF : F ≠ 0) {a : ℝ} (h1 : F.rootMultiplicity a ≤ 1) :
    ∀ m : ℕ, (F ^ m).rootMultiplicity a ≤ m
  | 0 => by simp
  | m + 1 => by
    rw [pow_succ, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ hF) hF)]
    have := le_of_poly_lem_68 hF h1 m
    omega

theorem le_of_poly_lem_32 {H : ℝ[X]} (hH : H ≠ 0) {a : ℝ} (ha : a ≠ 0) {q : ℕ}
    (hq : 0 < q) : (expand ℝ q H).rootMultiplicity a ≤ H.rootMultiplicity (a ^ q) := by
  have hH₁ := eval_divByMonic_pow_rootMultiplicity_ne_zero (a ^ q) hH
  have hfac := pow_mul_divByMonic_rootMultiplicity_eq H (a ^ q)
  have aux_sym_4200 : expand ℝ q H = (X ^ q - C (a ^ q)) ^ H.rootMultiplicity (a ^ q) *
      expand ℝ q (H /ₘ (X - C (a ^ q)) ^ H.rootMultiplicity (a ^ q)) := by
    conv_lhs => rw [← hfac]
    rw [map_mul, map_pow, map_sub, expand_X, expand_C]
  have aux_sym_8036 : expand ℝ q H ≠ 0 := (expand_ne_zero hq).mpr hH
  rw [aux_sym_4200] at aux_sym_8036 ⊢
  rw [rootMultiplicity_mul aux_sym_8036, rootMultiplicity_eq_zero (p := expand ℝ q _), add_zero]
  · exact le_of_poly_lem_68 (X_pow_sub_C_ne_zero hq _) (poly_le_lem_6 ha hq) _
  · simpa [IsRoot] using hH₁

theorem poly_alg_hom_ne_zero_lem_19 {b : ℝ} (hb : IsIntegral ℚ b) :
    ∀ (k : ℕ) (G : ℚ[X]), G ≠ 0 → k ≤ (G.map (algebraMap ℚ ℝ)).rootMultiplicity b →
      minpoly ℚ b ^ k ∣ G
  | 0, _, _, _ => by simp
  | k + 1, G, hG, hk => by
    have h_step_40784 : G.map (algebraMap ℚ ℝ) ≠ 0 :=
      (Polynomial.map_ne_zero_iff (algebraMap ℚ ℝ).injective).mpr hG
    have aux_sym_5102 : aeval b G = 0 := by
      have h0 : 0 < (G.map (algebraMap ℚ ℝ)).rootMultiplicity b := by omega
      rw [rootMultiplicity_pos h_step_40784] at h0
      rwa [aeval_def, eval₂_eq_eval_map]
    obtain ⟨G₁, rfl⟩ := minpoly.dvd ℚ b aux_sym_5102
    have hG₁ : G₁ ≠ 0 := right_ne_zero_of_mul hG
    have hsep : (minpoly ℚ b).Separable :=
      PerfectField.separable_of_irreducible (minpoly.irreducible hb)
    have h1 := rootMultiplicity_le_one_of_separable (hsep.map (f := algebraMap ℚ ℝ)) b
    rw [Polynomial.map_mul, rootMultiplicity_mul (by rwa [← Polynomial.map_mul])] at hk
    rw [pow_succ']
    exact mul_dvd_mul_left _ (poly_alg_hom_ne_zero_lem_19 hb k G₁ hG₁ (by omega))

theorem aux_sym_8716 {lam μ : ℚ} {P q t D k d M₁ M₂ : ℕ} (h_step_41741 : 0 < lam) (h_step_32984 : lam ≤ 1)
    (hP : lam * q = P) (hq : 0 < q) (hcop : Nat.Coprime q P) (hk : 1 ≤ k) (hd : 1 ≤ d)
    (aux_sym_5488 : P = 1 → 2 ≤ d)
    (aux_sym_5302 : k * d ≤ D) (h₁ : (t : ℚ) * lam + M₁ = μ) (h₂ : ((t + D * q : ℕ) : ℚ) * lam + M₂ = μ) :
    lam + k * (1 + lam) < μ ∨ (lam = 2 / 3 ∧ μ = 4 ∧ k = 2) ∨
      (lam = 1 ∧ μ = 2 * k + 1 ∧ (d = 2 ∨ d = 3)) ∨ (lam = 1 ∧ μ = 2 * k ∧ 2 ≤ k ∧ d = 2) ∨
      (μ = 2 ∧ k = 1 ∧ t = 0) := by
  have hM : ((M₁ : ℕ) : ℚ) = ((D * P + M₂ : ℕ) : ℚ) := by
    push_cast at h₂ ⊢
    linear_combination (h₁ - h₂) + (D : ℚ) * hP
  have h_step_28705 : M₁ = D * P + M₂ := by exact_mod_cast hM
  have h_step_28935 : P * k * d ≤ M₁ := by
    have : k * d * P ≤ D * P := Nat.mul_le_mul_right _ aux_sym_5302
    rw [h_step_28705]
    calc P * k * d = k * d * P := by ring
      _ ≤ D * P + M₂ := by omega
  have h_step_3981 : (0 : ℚ) < q := by exact_mod_cast hq
  have hP1 : 1 ≤ P := by
    have : (0 : ℚ) < P := by rw [← hP]; positivity
    have : 0 < P := by exact_mod_cast this
    omega
  have h_step_8840 : P ≤ q := by
    have : (P : ℚ) ≤ q := by rw [← hP]; nlinarith
    exact_mod_cast this
  have aux_sym_3753 : lam = 1 → P = 1 ∧ q = 1 := by
    intro h
    rw [h, one_mul] at hP
    have h_step_38416 : q = P := by exact_mod_cast hP
    rw [h_step_38416] at hcop ⊢
    have h1 : P = 1 := by simpa [Nat.Coprime] using hcop
    exact ⟨h1, h1⟩
  have h_step_52142 : 2 ≤ P * d := by
    rcases Nat.lt_or_ge P 2 with h | h
    · have h_step_52600 : P = 1 := by omega
      have := aux_sym_5488 h_step_52600
      rw [h_step_52600]
      omega
    · nlinarith
  have h_step_39428 : (1 : ℚ) ≤ k := by exact_mod_cast hk
  rcases Nat.eq_zero_or_pos t with ht | ht
  · subst ht
    have hμ : μ = M₁ := by rw [← h₁]; push_cast; ring
    rcases (show 2 * k + 2 ≤ M₁ ∨ M₁ = 2 * k + 1 ∨ M₁ ≤ 2 * k by omega) with h | h | h
    · left
      have : ((2 * k + 2 : ℕ) : ℚ) ≤ M₁ := by exact_mod_cast h
      push_cast at this
      rw [hμ]
      nlinarith
    · rcases h_step_32984.lt_or_eq with hlt | heq
      · left
        have : ((M₁ : ℕ) : ℚ) = ((2 * k + 1 : ℕ) : ℚ) := by rw [h]
        push_cast at this
        rw [hμ, this]
        nlinarith
      · obtain ⟨hP', -⟩ := aux_sym_3753 heq
        have hd' := aux_sym_5488 hP'
        rw [hP', one_mul] at h_step_28935
        have h_step_56180 : d ≤ 3 := by
          by_contra h4
          have : k * 4 ≤ k * d := Nat.mul_le_mul_left _ (by omega)
          omega
        right; right; left
        refine ⟨heq, ?_, by omega⟩
        rw [hμ, h]
        push_cast
        ring
    · have h_step_43519 : P * d ≤ 2 := by
        have : P * d * k ≤ 2 * k := by
          calc P * d * k = P * k * d := by ring
            _ ≤ 2 * k := h_step_28935.trans h
        exact Nat.le_of_mul_le_mul_right this hk
      have h_step_47678 : P * d = 2 := by omega
      have hM2 : M₁ = 2 * k := by
        have : P * k * d = 2 * k := by
          calc P * k * d = P * d * k := by ring
            _ = 2 * k := by rw [h_step_47678]
        omega
      have h_step_55639 : μ = 2 * k := by rw [hμ, hM2]; push_cast; ring
      rcases Nat.lt_or_ge k 2 with aux_sym_969 | aux_sym_969
      · have aux_sym_6640 : k = 1 := by omega
        right; right; right; right
        refine ⟨?_, aux_sym_6640, rfl⟩
        rw [h_step_55639, aux_sym_6640]
        norm_num
      · have h_step_25333 : (2 : ℚ) ≤ k := by exact_mod_cast aux_sym_969
        have hcases : (P = 1 ∧ d = 2) ∨   (P = 2 ∧ d = 1) := by
          rcases Nat.lt_or_ge P 2 with    h | h
          · left
            have hP' : P = 1 := by omega
            rw [hP'] at h_step_47678
            omega
          · right
            have aux_sym_1538 : d ≤ 1 := by nlinarith
            have aux_sym_6653 : d ≠ 0 := by rintro rfl; simp at h_step_47678
            have h_step_12493 : d = 1 := by omega
            rw [h_step_12493] at h_step_47678
            omega
        rcases hcases with ⟨hP', hd'⟩ |   ⟨hP', hd'⟩
        · rcases h_step_32984.lt_or_eq with hlt | heq
          · left
            have aux_sym_5010 : 2 ≤ q := by
              by_contra h2
              have aux_sym_1386 : q = 1 := by omega
              rw [aux_sym_1386, hP'] at hP
              push_cast at hP
              linarith
            have h_step_52781 : (2 : ℚ) ≤ q := by exact_mod_cast aux_sym_5010
            rw [hP'] at hP
            push_cast at hP
            have aux_sym_4200 : (lam + k * (1 + lam)) * q = 1 + k * q + k := by
              linear_combination (1 + (k  : ℚ)) * hP
            refine lt_of_mul_lt_mul_right ?_ h_step_3981.le
            rw [aux_sym_4200, h_step_55639]
            nlinarith
          · right; right; right; left
            exact ⟨heq, h_step_55639, aux_sym_969, hd'⟩
        · have hq3 : 3 ≤ q := by
            have aux_sym_5010 : q ≠ 2 := by
              rintro rfl
              rw [hP'] at hcop
              norm_num at hcop
            omega
          rw [hP'] at hP
          push_cast at hP
          by_cases hc : q = 3 ∧ k = 2
          · obtain ⟨h_step_34937, h_step_22335⟩ := hc
            right; left
            refine ⟨?_, ?_, h_step_22335⟩
            · rw [h_step_34937] at hP
              push_cast at hP
              linarith
            · rw [h_step_55639, h_step_22335]
              norm_num
          · left
            have h_step_36560 : 2 * k + 3 ≤ k * q := by
              rcases (show q = 3 ∨ 4 ≤    q by omega) with h3 | h4
              · have : k ≠ 2 := fun hk'   => hc ⟨h3, hk'⟩
                rw [h3]
                omega
              · nlinarith
            have h_step_30005 : ((2 * k + 3 : ℕ) : ℚ) ≤ ((k * q : ℕ) : ℚ) := by exact_mod_cast h_step_36560
            push_cast at h_step_30005
            have aux_sym_4200 : (lam + k * (1 + lam)) * q = 2 + k * q + 2 * k := by
              linear_combination (1 + (k  : ℚ)) * hP
            refine lt_of_mul_lt_mul_right ?_ h_step_3981.le
            rw [aux_sym_4200, h_step_55639]
            nlinarith
  · have h_step_19783 : (1 : ℚ) ≤ t := by exact_mod_cast ht
    have hμ : lam + M₁ ≤ μ := by rw   [← h₁]; nlinarith
    rcases h_step_32984.lt_or_eq with hlt  | heq
    · left
      have h_step_10441 : 2 * k ≤ M₁ := by
        have : 2 * k ≤ P * k * d :=   by
          calc 2 * k ≤ P * d * k :=   Nat.mul_le_mul_right _ h_step_52142
            _ = P * k * d := by ring
        omega
      have : ((2 * k : ℕ) : ℚ) ≤ M₁   := by exact_mod_cast h_step_10441
      push_cast at this
      nlinarith
    · obtain ⟨hP', -⟩ := aux_sym_3753 heq
      have hd' := aux_sym_5488 hP'
      rw [hP', one_mul] at h_step_28935
      rw [heq] at hμ
      rcases (show d = 2 ∨ 3 ≤ d by   omega) with h_step_54728 | h_step_56180
      · rw [h_step_54728] at h_step_28935
        have : ((k * 2 : ℕ) : ℚ) ≤    M₁ := by exact_mod_cast h_step_28935
        push_cast at this
        rcases (show 1 + (2 * k :     ℚ) < μ ∨ μ = 1 + 2 * k by
            rcases lt_or_eq_of_le     (show 1 + (2 * k : ℚ) ≤ μ by linarith) with h | h
            · exact Or.inl h
            · exact Or.inr h.symm)    with h | h
        · left
          rw [heq]
          linarith
        · right; right; left
          exact ⟨heq, by rw [h]; ring, Or.inl h_step_54728⟩
      · left
        have h_step_3084 : 3 * k ≤ M₁ := by
          have : k * 3 ≤ k * d :=     Nat.mul_le_mul_left _ h_step_56180
          omega
        have : ((3 * k : ℕ) : ℚ) ≤    M₁ := by exact_mod_cast h_step_3084
        push_cast at this
        rw [heq]
        linarith

end PolyAlgHomNs4

open PolyAlgHomNs4 in
theorem aux_sym_6625 : polyDef_128 := by
  intro f lam μ a _ h_step_41741 h_step_32984 ha0 hk hnot
  have h_step_24538 : (aux_decl_391 f lam μ).map (algebraMap ℚ ℝ) ≠ 0 := by
    intro h
    simp [aux_sym_199, h] at hk
  have hE : aux_decl_391 f lam μ ≠ 0 := fun h => h_step_24538 (by simp [h])
  obtain ⟨P, hP, hcop, hnum⟩ := aux_eq_lem_7603 h_step_41741
  have hq : 0 < lam.den := lam.den_pos
  obtain ⟨G, hG⟩ := poly_eq_of_coeff_lem_2 (E := aux_decl_391 f lam μ) (t := (aux_decl_391 f lam μ).natTrailingDegree)
    hq (fun _ hd => coeff_eq_zero_of_lt_natTrailingDegree hd)
    (fun j hj => aux_lem_460 hP hcop (natTrailingDegree_mem_support_of_nonzero hE)
      (by rw [add_comm]; exact Polynomial.mem_support_iff.mpr hj))
  have h_step_41509 : G ≠ 0 := by
    rintro rfl
    simp only [map_zero, mul_zero] at hG
    exact hE hG
  have h_step_6587 : G.map (algebraMap ℚ ℝ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap ℚ ℝ).injective).mpr h_step_41509
  have h_step_515 : aux_sym_199 f lam μ a ≤ (G.map (algebraMap ℚ ℝ)).rootMultiplicity (a ^ lam.den) := by
    have aux_sym_8200 : (X ^ (aux_decl_391 f lam μ).natTrailingDegree * expand ℝ lam.den (G.map (algebraMap ℚ ℝ)) :
        ℝ[X]) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) ((expand_ne_zero hq).mpr h_step_6587)
    have h_step_5457 : aux_sym_199 f lam μ a = ((aux_decl_391 f lam μ).map (algebraMap ℚ ℝ)).rootMultiplicity a := rfl
    rw [h_step_5457]
    conv_lhs => rw [hG]
    rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, map_expand,
      rootMultiplicity_mul aux_sym_8200, rootMultiplicity_eq_zero (p := X ^ _) (by simp [IsRoot, ha0.ne']),
      zero_add]
    exact le_of_poly_lem_32 h_step_6587 ha0.ne' hq
  have aux_sym_5102 : aeval (a ^ lam.den) G = 0 := by
    have h0 : 0 < (G.map (algebraMap ℚ ℝ)).rootMultiplicity (a ^ lam.den) := by omega
    rw [rootMultiplicity_pos h_step_6587] at h0
    rwa [aeval_def, eval₂_eq_eval_map]
  have hint : IsIntegral ℚ (a ^ lam.den) := IsAlgebraic.isIntegral ⟨G, h_step_41509, aux_sym_5102⟩
  have aux_sym_1538 : 1 ≤ (minpoly ℚ (a ^ lam.den)).natDegree := minpoly.natDegree_pos hint
  have aux_sym_5302 : aux_sym_199 f lam μ a * (minpoly ℚ (a ^ lam.den)).natDegree ≤ G.natDegree := by
    have hdvd := poly_alg_hom_ne_zero_lem_19 hint _ G h_step_41509 h_step_515
    have := natDegree_le_of_dvd hdvd h_step_41509
    rwa [natDegree_pow] at this
  have aux_sym_5488 : P = 1 → 2 ≤ (minpoly ℚ (a ^ lam.den)).natDegree := by
    intro hP1
    by_contra hlt
    have hd : (minpoly ℚ (a ^ lam.den)).natDegree = 1 := by omega
    obtain ⟨r, hr⟩ := minpoly.natDegree_eq_one_iff.mp hd
    exact hnot ⟨by rw [hnum, hP1]; rfl, r, hr.symm⟩
  have hn : (aux_decl_391 f lam μ).natDegree =
      (aux_decl_391 f lam μ).natTrailingDegree + G.natDegree * lam.den := by
    conv_lhs => rw [hG]
    rw [natDegree_mul (pow_ne_zero _ X_ne_zero) ((expand_ne_zero hq).mpr h_step_41509), natDegree_X_pow,
      natDegree_expand]
  obtain ⟨M₁, hM₁⟩ := aux_lem_6521 (natTrailingDegree_mem_support_of_nonzero hE)
  obtain ⟨M₂, hM₂⟩ := aux_lem_6521 (natDegree_mem_support_of_nonzero hE)
  rw [hn] at hM₂
  rcases aux_sym_8716 h_step_41741 h_step_32984 hP hq hcop hk aux_sym_1538 aux_sym_5488 aux_sym_5302 hM₁ hM₂ with h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · obtain ⟨h1, h2, h3⟩ := h
    have hden : lam.den = 1 := by rw [h1]; rfl
    rw [hden, pow_one] at h3
    exact Or.inr (Or.inr (Or.inl ⟨h1, h2, h3⟩))
  · obtain ⟨h1, h2, h3, h4⟩ := h
    have hden : lam.den = 1 := by rw [h1]; rfl
    rw [hden, pow_one] at h4
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, h3, h4⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h)))

end aux_sym_5167.AuxNs288.AuxNs4518
