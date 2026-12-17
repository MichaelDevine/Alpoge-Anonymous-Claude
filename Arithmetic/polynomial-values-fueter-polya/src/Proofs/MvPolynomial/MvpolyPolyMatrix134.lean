module
public import Proofs.MvPolynomial.MvpolyRingHomAlgHom44

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs288.AuxNs4518
namespace AuxNs2481
open MvPolynomial

variable {K : Type*} [Field K]

def aux_sym_10904 (i j : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 i + Finsupp.single 1 j

@[simp] theorem aux_eq_lem_1365 (i j : ℕ) : aux_sym_10904 i j 0 = i := by simp [aux_sym_10904]

@[simp] theorem aux_eq_lem_12228 (i j : ℕ) : aux_sym_10904 i j 1 = j := by simp [aux_sym_10904]

theorem aux_eq_lem_10188 (m : Fin 2 →₀ ℕ) : m = aux_sym_10904 (m 0) (m 1) := by
  ext i; fin_cases i <;> simp

theorem mvpoly_eq_lem_185 (r : K) (n : ℕ) :
    C r * (X 0 * X 1 : MvPolynomial (Fin 2) K) ^ n = monomial (aux_sym_10904 n n) r := by
  rw [mul_pow, X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, C_mul_monomial,
    mul_one, mul_one]
  rfl

theorem mvpoly_le_lem_218 (x y z : K) :
    (C x * X 0 + C y * X 1 + C z : MvPolynomial (Fin 2) K).totalDegree ≤ 1 := by
  refine (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans (max_le ?_ ?_)) ?_)
  · exact (totalDegree_mul _ _).trans (by simp)
  · exact (totalDegree_mul _ _).trans (by simp)
  · simp

theorem mvpoly_le_lem_127 (α α' b b' : K) (G : MvPolynomial (Fin 2) K) :
    (mvpolyAlgHomAevalDef_26 α α' b b' G).totalDegree ≤ G.totalDegree := by
  apply mvpoly_aeval_le_lem_16
  refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · have : (C (α' - α)⁻¹ * (C α' * (X 0 + C b) - C α * (X 1 + C b')) : MvPolynomial (Fin 2) K) =
        C ((α' - α)⁻¹ * α') * X 0 + C (-((α' - α)⁻¹ * α)) * X 1 +
          C ((α' - α)⁻¹ * (α' * b - α * b')) := by
      simp only [C_mul, C_neg, C_sub]; ring
    simp only [Matrix.cons_val_zero]
    rw [this]; exact mvpoly_le_lem_218 _ _ _
  · have : (C (α' - α)⁻¹ * (X 0 + C b - (X 1 + C b')) : MvPolynomial (Fin 2) K) =
        C ((α' - α)⁻¹) * X 0 + C (-(α' - α)⁻¹) * X 1 + C ((α' - α)⁻¹ * (b - b')) := by
      simp only [C_mul, C_neg, C_sub]; ring
    simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [this]; exact mvpoly_le_lem_218 _ _ _

theorem aux_sym_216 [CharZero K] (τ : K →+* K) (α α' : K) (hαα' : α ≠ α') (h_step_41725 : τ α = α')
    (h_step_35642 : ∀ x, τ (τ x) = x) (hfix : ∀ x, τ x = x → x ∈ Set.range (algebraMap ℚ K))
    (f : aux_sym_3199) (k : ℕ) (hk : 2 ≤ k) (c : ℚ) (hc : c ≠ 0) (R : MvPolynomial (Fin 2) K)
    (hR : R.totalDegree < 2 * k)
    (hf : map (algebraMap ℚ K) f =
      C (algebraMap ℚ K c) * ((X 0 - C α * X 1) * (X 0 - C α' * X 1)) ^ k + R) :
    AuxNs397 f ∨ ∃ (F : MvPolynomial (Fin 2) K) (b : K),
      map (algebraMap ℚ K) f = auxDef_10658 α α' b (τ b) F ∧
      (∀ m ∈ F.support, (m 0 + m 1 < 2 * k ∨ (m 0 = k ∧ m 1 = k)) ∧ ¬ (m 0 + 1 = k ∧ m 1 = k)) ∧
      (∃ m ∈ F.support, m 0 = k ∧ m 1 = k) ∧ ∃ m ∈ F.support, m 0 < m 1 := by
  set ι := algebraMap ℚ K with hι
  have hc' : ι c ≠ 0 := by simpa [hι] using hc
  have aux_sym_6142 : (k : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h_step_31745 : τ α' = α := by rw [← h_step_41725, h_step_35642]
  set aux_sym_7579 := mvpolyAlgHomAevalDef_26 α α' 0 0 R with h_step_51769
  have h_step_12408 : aux_sym_7579.totalDegree < 2 * k := (mvpoly_le_lem_127 _ _ _ _ R).trans_lt hR
  set aux_sym_849 := monomial (aux_sym_10904 k k) (ι c) + aux_sym_7579 with h_step_552
  have hF0 : auxDef_10658 α α' 0 0 aux_sym_849 = map ι f := by
    rw [h_step_552, map_add, h_step_51769, eq_of_mvpoly_lem_245 hαα', hf, ← mvpoly_eq_lem_185]
    simp [auxDef_10658]
  have h_step_14617 : aux_sym_849.totalDegree ≤ 2 * k := by
    refine (totalDegree_add _ _).trans (max_le ?_ h_step_12408.le)
    rw [totalDegree_monomial _ hc']
    rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two, aux_eq_lem_1365, aux_eq_lem_12228]
    omega
  set ρ := aux_sym_7579.coeff (aux_sym_10904 (k - 1) k) with hρ
  set b : K := -ρ / (ι c * k) with hb
  set F := shift b (τ b) aux_sym_849 with h_step_29193
  have hF : map ι f = auxDef_10658 α α' b (τ b) F := by rw [h_step_29193, eq_of_mvpoly_lem_277, hF0]
  have h_step_43801 : ∀ m : Fin 2 →₀ ℕ, 2 * k ≤ m 0 + m 1 →
      F.coeff m = if aux_sym_10904 k k = m then ι c else 0 := by
    intro m hm
    rw [h_step_29193, coeff_eq_of_mvpoly_lem_45 _ _ _ _ (h_step_14617.trans hm), h_step_552,
      AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_monomial,
      coeff_eq_zero_of_totalDegree_lt (h_step_12408.trans_le ?_), add_zero]
    change 2 * k ≤ m.degree
    rwa [Finsupp.degree_eq_sum, Fin.sum_univ_two]
  have h_step_34492 : F.coeff (aux_sym_10904 (k - 1) k) = 0 := by
    rw [h_step_29193, h_step_552, map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_lem_26,
      coeff_eq_of_mvpoly_lem_45 _ _ _ _ (by simp only [aux_eq_lem_1365, aux_eq_lem_12228]; omega)]
    simp only [aux_eq_lem_1365, aux_eq_lem_12228, Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, mul_one]
    rw [show k - (k - 1) = 1 by omega, pow_one,
      Nat.choose_symm_of_eq_add (by omega : k = (k - 1) + 1), Nat.choose_one_right, ← hρ, hb]
    field_simp
    ring
  have h_step_10934 : map τ (map ι f) = map ι f := by
    have h : τ.comp ι = ι := RingHom.ext_rat _ _
    rw [map_map, h]
  have hsym : F = rename (Equiv.swap 0 1) (map τ F) := by
    apply (show Function.Injective (auxDef_10658 α α' b (τ b)) from
      fun p q hpq => by
        simpa [eq_of_mvpoly_lem_161 hαα'] using congrArg (mvpolyAlgHomAevalDef_26 α α' b (τ b)) hpq)
    have h := eq_of_mvpoly_ring_hom_lem_15 τ α α' b (τ b) F
    rw [h_step_41725, h_step_31745, h_step_35642, ← hF, h_step_10934] at h
    rw [eq_of_mvpoly_lem_274, ← hF, h]
  have hswap : ∀ m : Fin 2 →₀ ℕ,
      F.coeff (Finsupp.mapDomain (Equiv.swap 0 1) m) = τ (F.coeff m) := by
    intro m
    conv_lhs => rw [hsym]
    rw [coeff_rename_mapDomain _ (Equiv.injective _), coeff_map]
  have h_step_9964 : ∀ m : Fin 2 →₀ ℕ, Finsupp.mapDomain (Equiv.swap 0 1) m 0 = m 1 := by
    intro m
    simp
  have h_step_11083 : ∀ m : Fin 2 →₀ ℕ, Finsupp.mapDomain (Equiv.swap 0 1) m 1 = m 0 := by
    intro m
    simp
  have h_step_3248 : F.coeff (aux_sym_10904 k k) = ι c := by
    rw [h_step_43801 _ (by simp only [aux_eq_lem_1365, aux_eq_lem_12228]; omega)]
    simp
  by_cases hlt : ∃ m ∈ F.support, m 0 < m 1
  · refine Or.inr ⟨F, b, hF, fun m hm => ⟨?_, ?_⟩, ⟨aux_sym_10904 k k, ?_, by simp⟩, hlt⟩
    · by_contra hcon
      push Not at hcon
      have aux_sym_8036 : aux_sym_10904 k k ≠ m := fun h => by
        have := hcon.2; rw [← h] at this; simp at this
      rw [mem_support_iff, h_step_43801 m hcon.1] at hm
      simp [aux_sym_8036] at hm
    · rintro ⟨h0, h1⟩
      rw [mem_support_iff, aux_eq_lem_10188 m, h1, show m 0 = k - 1 by omega, h_step_34492] at hm
      exact hm rfl
    · rw [mem_support_iff, h_step_3248]; exact hc'
  · left
    push Not at hlt
    have hdiag : ∀ m ∈ F.support, m 0 = m 1 := by
      intro m hm
      refine le_antisymm (not_lt.mp fun h => ?_) (hlt m hm)
      have hm' : Finsupp.mapDomain (Equiv.swap 0 1) m ∈ F.support := by
        rw [mem_support_iff, hswap]
        exact (map_ne_zero τ).mpr (mem_support_iff.mp hm)
      have := hlt _ hm'
      rw [h_step_9964, h_step_11083] at this
      omega
    have h_step_37748 : ∀ m ∈ F.support, τ (F.coeff m) = F.coeff m := by
      intro m hm
      rw [← hswap]
      congr 1
      ext i
      fin_cases i
      · simp [h_step_9964, hdiag m hm]
      · simp [h_step_11083, hdiag m hm]
    set aux_sym_7290 : Polynomial K := ∑ m ∈ F.support, Polynomial.monomial (m 0) (F.coeff m) with hPK
    have h_step_37305 : Polynomial.aeval (X 0 * X 1 : MvPolynomial (Fin 2) K) aux_sym_7290 = F := by
      rw [hPK, map_sum]
      conv_rhs => rw [← F.support_sum_monomial_coeff]
      refine Finset.sum_congr rfl fun m hm => ?_
      have e : aux_sym_10904 (m 0) (m 0) = m := by
        ext i; fin_cases i <;> simp [hdiag m hm]
      rw [Polynomial.aeval_monomial, algebraMap_eq, mvpoly_eq_lem_185, e]
    have h_step_40840 : ∀ n, τ (aux_sym_7290.coeff n) = aux_sym_7290.coeff n := by
      intro n
      rw [hPK, Polynomial.finsetSum_coeff, map_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [Polynomial.coeff_monomial]
      split_ifs <;> simp [h_step_37748 m hm]
    obtain ⟨P, hP⟩ : ∃ P : Polynomial ℚ, P.map ι = aux_sym_7290 := by
      rw [← Polynomial.mem_lifts, Polynomial.lifts_iff_coeff_lifts]
      exact fun n => hfix _ (h_step_40840 n)
    have h_step_13890 : aux_sym_7290.coeff k = ι c := by
      rw [hPK, Polynomial.finsetSum_coeff, Finset.sum_eq_single (aux_sym_10904 k k)]
      · simp [h_step_3248]
      · intro m hm aux_sym_8036
        rw [Polynomial.coeff_monomial]
        split_ifs with h
        · exact absurd (by ext i; fin_cases i <;> simp [← h, hdiag m hm]) aux_sym_8036
        · rfl
      · intro h
        exact absurd (mem_support_iff.mpr (by rw [h_step_3248]; exact hc')) h
    have hPdeg : 2 ≤ P.natDegree := by
      refine hk.trans (Polynomial.le_natDegree_of_ne_zero fun h0 => hc' ?_)
      rw [← h_step_13890, ← hP, Polynomial.coeff_map, h0, map_zero]
    set st := auxDef_10658 α α' b (τ b) (X 0 * X 1) with hst
    have h_step_14197 : map τ st = st := by
      rw [hst, eq_of_mvpoly_ring_hom_lem_15, h_step_41725, h_step_31745, h_step_35642]
      simp only [auxDef_10658, map_mul, map_X, aeval_X]
      simp [mul_comm]
    obtain ⟨Q, hQ⟩ : st ∈ Set.range (map ι) := by
      rw [mem_range_map_iff_coeffs_subset]
      intro x hx
      obtain ⟨m, -, rfl⟩ := mem_coeffs_iff.mp hx
      exact hfix _ (by rw [← coeff_map, h_step_14197])
    refine Or.inl ⟨P, Q, hPdeg, map_injective ι ι.injective ?_⟩
    rw [hF, ← h_step_37305, ← Polynomial.aeval_algHom_apply, ← hst, ← hQ, ← hP]
    exact (Polynomial.map_aeval_eq_aeval_map (RingHom.ext_rat _ _) P Q).symm

end AuxNs2481
end aux_sym_5167.AuxNs288.AuxNs4518
