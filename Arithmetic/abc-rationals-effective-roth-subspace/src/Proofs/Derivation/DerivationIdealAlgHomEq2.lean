import Proofs.WittVector.WittDerivationMvpoly11

noncomputable section

namespace aux_sym_4781.AuxNs6255

variable {K B : Type} [Field K] [CommRing B] [Algebra K B] (aux_sym_1652 : Derivation K B B)

private theorem aux_eq_lem_11327 (a b : B) : aux_sym_1652 (a * b) = a * aux_sym_1652 b + b * aux_sym_1652 a := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]

private theorem aux_eq_lem_5343 (g u : B) (j : ℕ) :
    auxDef_4118 aux_sym_1652 g u (j + 2) = g * aux_sym_1652 (auxDef_4118 aux_sym_1652 g u (j + 1)) -
      ((2 * j + 1 : ℕ) : B) * (aux_sym_1652 g * auxDef_4118 aux_sym_1652 g u (j + 1)) := rfl

private theorem aux_eq_lem_3256 {c : B} (hc : aux_sym_1652 c = 0) (g u : B) :
    ∀ j, auxDef_4118 aux_sym_1652 g (c * u) j = c * auxDef_4118 aux_sym_1652 g u j
  | 0 => rfl
  | 1 => by simp [auxDef_4118, hc]
  | j + 2 => by
    rw [aux_eq_lem_5343, aux_eq_lem_5343, aux_eq_lem_3256 hc g u (j + 1),
      aux_eq_lem_11327, hc]
    ring

private theorem aux_eq_lem_11250 (g u v : B) :
    ∀ j, auxDef_4118 aux_sym_1652 g (u + v) j = auxDef_4118 aux_sym_1652 g u j + auxDef_4118 aux_sym_1652 g v j
  | 0 => rfl
  | 1 => map_add aux_sym_1652 u v
  | j + 2 => by
    rw [aux_eq_lem_5343, aux_eq_lem_5343, aux_eq_lem_5343,
      aux_eq_lem_11250 g u v (j + 1), map_add]
    ring

theorem aux_eq_lem_8512 (p : ℕ) (g aux_sym_6643 : B) {c : B} (hc : aux_sym_1652 c = 0) (u : B) :
    aux_decl_743 p aux_sym_1652 g aux_sym_6643 (c * u) = c * aux_decl_743 p aux_sym_1652 g aux_sym_6643 u := by
  simp only [aux_decl_743, aux_eq_lem_3256 aux_sym_1652 hc, mul_add, Finset.mul_sum]
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun j _ => by ring

theorem aux_eq_lem_8518 (p : ℕ) (g aux_sym_6643 u v : B) :
    aux_decl_743 p aux_sym_1652 g aux_sym_6643 (u + v) = aux_decl_743 p aux_sym_1652 g aux_sym_6643 u + aux_decl_743 p aux_sym_1652 g aux_sym_6643 v := by
  simp only [aux_decl_743, aux_eq_lem_11250, mul_add, Finset.sum_add_distrib]
  ring

theorem ideal_mem_lem_45 (p : ℕ) (g aux_sym_6643 u : B) :
    aux_decl_743 p aux_sym_1652 g aux_sym_6643 u - g ^ (2 * p) * u ∈ Ideal.span {aux_sym_6643} := by
  rw [aux_decl_743, add_sub_cancel_left]
  refine Ideal.sum_mem _ fun j hj => Ideal.mem_span_singleton.mpr ?_
  have hj : j ≠ 0 := Nat.one_le_iff_ne_zero.mp (Finset.mem_Ico.mp hj).1
  exact (((dvd_pow (dvd_neg.mpr dvd_rfl) hj).mul_right _).mul_right _).mul_right _

private theorem ideal_mem_lem_25 {aux_sym_6643 x : B} (n : ℕ) (hx : x ∈ Ideal.span {aux_sym_6643 ^ n}) :
    aux_sym_1652 x ∈ Ideal.span {aux_sym_6643 ^ (n - 1)} := by
  obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton'.mp hx
  rw [aux_eq_lem_11327, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul]
  refine Ideal.add_mem _ (Ideal.mul_mem_left _ _ ?_) (Ideal.mul_mem_right _ _ ?_)
  · exact Ideal.mem_span_singleton.mpr ⟨(n : B) * aux_sym_1652 aux_sym_6643, by ring⟩
  · exact Ideal.mem_span_singleton.mpr (pow_dvd_pow aux_sym_6643 (Nat.sub_le n 1))

private theorem aux_eq_lem_12773 (g aux_sym_6643 E : B) (hw0 : aux_sym_1652 aux_sym_6643 = g) :
    auxDef_4118 aux_sym_1652 g (aux_sym_6643 * E) 1 = aux_sym_6643 * auxDef_4118 aux_sym_1652 g E 1 + g * E := by
  simp only [auxDef_4118, aux_eq_lem_11327, hw0]
  ring

private theorem aux_lem_6989 (g aux_sym_6643 E : B) (hw0 : aux_sym_1652 aux_sym_6643 = g) :
    ∀ j, auxDef_4118 aux_sym_1652 g (aux_sym_6643 * E) (j + 2) =
      aux_sym_6643 * auxDef_4118 aux_sym_1652 g E (j + 2) + ((j + 2 : ℕ) : B) * g ^ 2 * auxDef_4118 aux_sym_1652 g E (j + 1)
  | 0 => by
    rw [aux_eq_lem_5343, aux_eq_lem_5343, aux_eq_lem_12773 aux_sym_1652 g aux_sym_6643 E hw0]
    simp only [auxDef_4118, map_add, aux_eq_lem_11327, hw0, sq]
    push_cast
    ring
  | j + 1 => by
    have hY := aux_eq_lem_5343 aux_sym_1652 g E j
    rw [aux_eq_lem_5343, aux_eq_lem_5343 aux_sym_1652 g E (j + 1),
      aux_lem_6989 g aux_sym_6643 E hw0 j]
    simp only [map_add, aux_eq_lem_11327, hw0, Derivation.map_natCast, sq]
    push_cast at hY ⊢
    linear_combination (-((j : B) + 2) * (g * g)) * hY

private theorem ideal_mem_lem_35 (p : ℕ) (g aux_sym_6643 aux_sym_3055 E : B)
    (hw1 : aux_sym_1652 aux_sym_3055 = -(aux_sym_6643 ^ (p - 1) * g)) :
    ∀ j, auxDef_4118 aux_sym_1652 g (aux_sym_3055 * E) j - aux_sym_3055 * auxDef_4118 aux_sym_1652 g E j ∈
      Ideal.span {aux_sym_6643 ^ (p - j)}
  | 0 => by simp [auxDef_4118]
  | 1 => by
    rw [auxDef_4118, auxDef_4118, aux_eq_lem_11327, hw1, add_sub_cancel_left]
    exact Ideal.mem_span_singleton.mpr ⟨-(E * g), by ring⟩
  | j + 2 => by
    have ih := ideal_mem_lem_35 p g aux_sym_6643 aux_sym_3055 E hw1 (j + 1)
    have hD := ideal_mem_lem_25 aux_sym_1652 _ ih
    rw [Nat.sub_sub] at hD
    have hle : Ideal.span {aux_sym_6643 ^ (p - (j + 1))} ≤ Ideal.span {aux_sym_6643 ^ (p - (j + 2))} :=
      Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow aux_sym_6643 (by omega))
    have hw : aux_sym_1652 aux_sym_3055 ∈ Ideal.span {aux_sym_6643 ^ (p - (j + 2))} := by
      rw [hw1]
      exact neg_mem (Ideal.mul_mem_right _ _
        (Ideal.mem_span_singleton.mpr (pow_dvd_pow aux_sym_6643 (by omega))))
    have heq : auxDef_4118 aux_sym_1652 g (aux_sym_3055 * E) (j + 2) - aux_sym_3055 * auxDef_4118 aux_sym_1652 g E (j + 2) =
        g * aux_sym_1652 (auxDef_4118 aux_sym_1652 g (aux_sym_3055 * E) (j + 1) - aux_sym_3055 * auxDef_4118 aux_sym_1652 g E (j + 1)) +
          g * auxDef_4118 aux_sym_1652 g E (j + 1) * aux_sym_1652 aux_sym_3055 - ((2 * j + 1 : ℕ) : B) * aux_sym_1652 g *
          (auxDef_4118 aux_sym_1652 g (aux_sym_3055 * E) (j + 1) - aux_sym_3055 * auxDef_4118 aux_sym_1652 g E (j + 1)) := by
      rw [aux_eq_lem_5343, aux_eq_lem_5343, map_sub, aux_eq_lem_11327 aux_sym_1652 aux_sym_3055]
      ring
    rw [heq]
    exact Ideal.sub_mem _ (Ideal.add_mem _ (Ideal.mul_mem_left _ _ hD)
      (Ideal.mul_mem_left _ _ hw)) (Ideal.mul_mem_left _ _ (hle ih))

private theorem alg_hom_finset_le_lem_8 (p : ℕ) [CharP K p] (g aux_sym_6643 E : B) (hw0 : aux_sym_1652 aux_sym_6643 = g) :
    ∀ n, n + 2 ≤ p → g ^ (2 * p) * (aux_sym_6643 * E) + ∑ j ∈ Finset.Ico 1 (n + 2),
        (-aux_sym_6643) ^ j * algebraMap K B ((j.factorial : K)⁻¹) * g ^ (2 * p + 1 - 2 * j) *
          auxDef_4118 aux_sym_1652 g (aux_sym_6643 * E) j =
      (-aux_sym_6643) ^ (n + 1) * aux_sym_6643 * algebraMap K B (((n + 1).factorial : K)⁻¹) *
        g ^ (2 * p + 1 - 2 * (n + 1)) * auxDef_4118 aux_sym_1652 g E (n + 1)
  | 0, hn => by
    have hg : g ^ (2 * p) = g ^ (2 * p + 1 - 2 * 1) * g := by
      rw [← pow_succ]
      congr 1
      omega
    rw [show Finset.Ico 1 (0 + 2) = {1} from rfl, Finset.sum_singleton,
      aux_eq_lem_12773 aux_sym_1652 g aux_sym_6643 E hw0, hg]
    simp only [zero_add, Nat.factorial_one, Nat.cast_one, inv_one, map_one]
    ring
  | n + 1, hn => by
    rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ n + 2), ← add_assoc,
      alg_hom_finset_le_lem_8 p g aux_sym_6643 E hw0 n (by omega), aux_lem_6989 aux_sym_1652 g aux_sym_6643 E hw0 n]
    have hn2 : ((n + 2 : ℕ) : K) ≠ 0 := by
      rw [Ne, CharP.cast_eq_zero_iff K p]
      exact fun hd => by have := Nat.le_of_dvd (by omega) hd; omega
    have ha : algebraMap K B (((n + 2).factorial : K)⁻¹) * ((n + 2 : ℕ) : B) =
        algebraMap K B (((n + 1).factorial : K)⁻¹) := by
      rw [← map_natCast (algebraMap K B) (n + 2), ← map_mul, Nat.factorial_succ (n + 1),
        Nat.cast_mul, mul_inv, mul_right_comm, inv_mul_cancel₀ hn2, one_mul]
    have hg : g ^ (2 * p + 1 - 2 * (n + 1)) = g ^ (2 * p + 1 - 2 * (n + 2)) * g ^ 2 := by
      rw [← pow_add]
      congr 1
      omega
    rw [hg, ← ha]
    ring

theorem ideal_mem_of_prime_lem (p : ℕ) [hp : Fact p.Prime] [CharP K p] (g aux_sym_6643 E : B)
    (hw0 : aux_sym_1652 aux_sym_6643 = g) :
    aux_decl_743 p aux_sym_1652 g aux_sym_6643 (aux_sym_6643 * E) ∈ Ideal.span {aux_sym_6643 ^ p} := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 2 := ⟨p - 2, by have := hp.out.two_le; omega⟩
  rw [aux_decl_743, alg_hom_finset_le_lem_8 aux_sym_1652 (q + 2) g aux_sym_6643 E hw0 q le_rfl, neg_pow]
  exact Ideal.mem_span_singleton.mpr ⟨(-1) ^ (q + 1) * algebraMap K B (((q + 1).factorial : K)⁻¹) *
    g ^ (2 * (q + 2) + 1 - 2 * (q + 1)) * auxDef_4118 aux_sym_1652 g E (q + 1), by ring⟩

theorem ideal_mem_lem_30 (p : ℕ) (g aux_sym_6643 aux_sym_3055 E : B) (hw1 : aux_sym_1652 aux_sym_3055 = -(aux_sym_6643 ^ (p - 1) * g)) :
    aux_decl_743 p aux_sym_1652 g aux_sym_6643 (aux_sym_3055 * E) ∈ Ideal.span {aux_sym_6643 ^ p, aux_sym_3055} := by
  have h1 : aux_sym_3055 ∈ Ideal.span ({aux_sym_6643 ^ p, aux_sym_3055} : Set B) := Ideal.subset_span (by simp)
  have h0 : aux_sym_6643 ^ p ∈ Ideal.span ({aux_sym_6643 ^ p, aux_sym_3055} : Set B) := Ideal.subset_span (by simp)
  refine Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ h1))
    (Ideal.sum_mem _ fun j hj => ?_)
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.mp
    (ideal_mem_lem_35 aux_sym_1652 p g aux_sym_6643 aux_sym_3055 E hw1 j)
  rw [eq_add_of_sub_eq' hz.symm, mul_add]
  refine Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ h1)) ?_
  have aux_sym_5406 : aux_sym_6643 ^ p = aux_sym_6643 ^ j * aux_sym_6643 ^ (p - j) := by
    rw [← pow_add, Nat.add_sub_cancel' (Finset.mem_Ico.mp hj).2.le]
  convert Ideal.mul_mem_left _ ((-1) ^ j * algebraMap K B ((j.factorial : K)⁻¹) *
    g ^ (2 * p + 1 - 2 * j) * z) h0 using 1
  rw [aux_sym_5406, neg_pow]
  ring

end aux_sym_4781.AuxNs6255
