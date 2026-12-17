import Proofs.WittVector.WittDerivationMvpoly6

noncomputable section

namespace aux_sym_5167.D

namespace AuxNs4425

variable {K B : Type} [Field K] [CommRing B] [Algebra K B] (aux_sym_1652 : Derivation K B B)

theorem aux_eq_lem_11327 (a b : B) : aux_sym_1652 (a * b) = a * aux_sym_1652 b + b * aux_sym_1652 a := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]

theorem aux_eq_lem_15496 (g u : B) : aux_decl_188 aux_sym_1652 g u 1 = aux_sym_1652 u := rfl

theorem aux_lem_17407 (g u : B) (j : ℕ) :
    aux_decl_188 aux_sym_1652 g u (j + 2) =
      g * aux_sym_1652 (aux_decl_188 aux_sym_1652 g u (j + 1)) - ((2 * j + 1 : ℕ) : B) * (aux_sym_1652 g * aux_decl_188 aux_sym_1652 g u (j + 1)) := rfl

theorem aux_lem_18926 (g u : B) (j : ℕ) :
    aux_decl_188 aux_sym_1652 g u (j + 1 + 1) =
      g * aux_sym_1652 (aux_decl_188 aux_sym_1652 g u (j + 1)) - ((2 * j + 1 : ℕ) : B) * (aux_sym_1652 g * aux_decl_188 aux_sym_1652 g u (j + 1)) := rfl

theorem aux_eq_lem_1412 {c : B} (hc : aux_sym_1652 c = 0) (g u : B) (j : ℕ) :
    aux_decl_188 aux_sym_1652 g (c * u) j = c * aux_decl_188 aux_sym_1652 g u j := by
  have key : ∀ j, aux_decl_188 aux_sym_1652 g (c * u) j = c * aux_decl_188 aux_sym_1652 g u j ∧
      aux_decl_188 aux_sym_1652 g (c * u) (j + 1) = c * aux_decl_188 aux_sym_1652 g u (j + 1) := by
    intro j
    induction j with
    | zero => exact ⟨rfl, by rw [zero_add, aux_eq_lem_15496, aux_eq_lem_15496, aux_eq_lem_11327, hc, mul_zero, add_zero]⟩
    | succ j ih =>
      refine ⟨ih.2, ?_⟩
      rw [aux_lem_18926, aux_lem_18926, ih.2, aux_eq_lem_11327, hc]
      ring
  exact (key j).1

theorem aux_eq_lem_6877 (g u v : B) (j : ℕ) : aux_decl_188 aux_sym_1652 g (u + v) j = aux_decl_188 aux_sym_1652 g u j + aux_decl_188 aux_sym_1652 g v j := by
  have key : ∀ j, aux_decl_188 aux_sym_1652 g (u + v) j = aux_decl_188 aux_sym_1652 g u j + aux_decl_188 aux_sym_1652 g v j ∧
      aux_decl_188 aux_sym_1652 g (u + v) (j + 1) = aux_decl_188 aux_sym_1652 g u (j + 1) + aux_decl_188 aux_sym_1652 g v (j + 1) := by
    intro j
    induction j with
    | zero => exact ⟨rfl, by rw [zero_add, aux_eq_lem_15496, aux_eq_lem_15496, aux_eq_lem_15496, map_add]⟩
    | succ j ih =>
      refine ⟨ih.2, ?_⟩
      rw [aux_lem_18926 aux_sym_1652 g (u + v), aux_lem_18926 aux_sym_1652 g u, aux_lem_18926 aux_sym_1652 g v, ih.2, map_add]
      ring
  exact (key j).1

theorem aux_eq_lem_2590 (p : ℕ) (g aux_sym_6643 : B) {c : B} (hc : aux_sym_1652 c = 0) (u : B) :
    proj p aux_sym_1652 g aux_sym_6643 (c * u) = c * proj p aux_sym_1652 g aux_sym_6643 u := by
  simp only [proj, aux_eq_lem_1412 aux_sym_1652 hc, mul_add, Finset.mul_sum]
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun j _ => by ring

theorem aux_eq_lem_2803 (p : ℕ) (g aux_sym_6643 u v : B) :
    proj p aux_sym_1652 g aux_sym_6643 (u + v) = proj p aux_sym_1652 g aux_sym_6643 u + proj p aux_sym_1652 g aux_sym_6643 v := by
  simp only [proj, aux_eq_lem_6877, mul_add, Finset.sum_add_distrib]
  ring

theorem ideal_mem_lem_34 (p : ℕ) (g aux_sym_6643 u : B) :
    proj p aux_sym_1652 g aux_sym_6643 u - g ^ (2 * p) * u ∈ Ideal.span {aux_sym_6643} := by
  rw [proj, add_sub_cancel_left]
  refine Ideal.sum_mem _ fun j hj => Ideal.mem_span_singleton.mpr ?_
  have hj1 : j ≠ 0 := by have := (Finset.mem_Ico.mp hj).1; omega
  exact (((dvd_pow (dvd_neg.mpr dvd_rfl) hj1).mul_right _).mul_right _).mul_right _

theorem ideal_mem_lem_25 {aux_sym_6643 x : B} (n : ℕ) (hx : x ∈ Ideal.span {aux_sym_6643 ^ n}) :
    aux_sym_1652 x ∈ Ideal.span {aux_sym_6643 ^ (n - 1)} := by
  obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton'.mp hx
  rw [aux_eq_lem_11327, Derivation.leibniz_pow]
  refine Ideal.add_mem _ (Ideal.mul_mem_left _ _ ?_) (Ideal.mul_mem_right _ _ ?_)
  · rw [smul_eq_mul, nsmul_eq_mul]
    exact Ideal.mem_span_singleton.mpr ⟨(n : B) * aux_sym_1652 aux_sym_6643, by ring⟩
  · exact Ideal.mem_span_singleton.mpr (pow_dvd_pow aux_sym_6643 (Nat.sub_le n 1))

theorem aux_eq_lem_8043 (g aux_sym_6643 E : B) (hw0 : aux_sym_1652 aux_sym_6643 = g) :
    aux_decl_188 aux_sym_1652 g (aux_sym_6643 * E) 1 = aux_sym_6643 * aux_decl_188 aux_sym_1652 g E 1 + g * E := by
  rw [aux_eq_lem_15496, aux_eq_lem_15496, aux_eq_lem_11327, hw0]
  ring

theorem aux_lem_2839 (g aux_sym_6643 E : B) (hw0 : aux_sym_1652 aux_sym_6643 = g) (i : ℕ) :
    aux_decl_188 aux_sym_1652 g (aux_sym_6643 * E) (i + 2) =
      aux_sym_6643 * aux_decl_188 aux_sym_1652 g E (i + 2) + ((i + 2 : ℕ) : B) * (g * g) * aux_decl_188 aux_sym_1652 g E (i + 1) := by
  induction i with
  | zero =>
    rw [aux_lem_17407 aux_sym_1652 g (aux_sym_6643 * E) 0, aux_lem_17407 aux_sym_1652 g E 0]
    simp only [zero_add, aux_eq_lem_8043 aux_sym_1652 g aux_sym_6643 E hw0, aux_eq_lem_15496, map_add, aux_eq_lem_11327, hw0]
    push_cast
    ring
  | succ i ih =>
    have hY := aux_lem_17407 aux_sym_1652 g E i
    rw [aux_lem_17407 aux_sym_1652 g (aux_sym_6643 * E) (i + 1), aux_lem_17407 aux_sym_1652 g E (i + 1), show i + 1 + 1 = i + 2 from rfl, ih]
    simp only [map_add, aux_eq_lem_11327, hw0, Derivation.map_natCast]
    push_cast at hY ⊢
    linear_combination (-((i : B) + 2) * (g * g)) * hY

theorem ideal_mem_lem_17 (p : ℕ) (g aux_sym_6643 aux_sym_3055 E : B) (hw1 : aux_sym_1652 aux_sym_3055 = -(aux_sym_6643 ^ (p - 1) * g)) (j : ℕ) :
    aux_decl_188 aux_sym_1652 g (aux_sym_3055 * E) j - aux_sym_3055 * aux_decl_188 aux_sym_1652 g E j ∈ Ideal.span {aux_sym_6643 ^ (p - j)} := by
  have key : ∀ j, (aux_decl_188 aux_sym_1652 g (aux_sym_3055 * E) j - aux_sym_3055 * aux_decl_188 aux_sym_1652 g E j ∈ Ideal.span {aux_sym_6643 ^ (p - j)}) ∧
      (aux_decl_188 aux_sym_1652 g (aux_sym_3055 * E) (j + 1) - aux_sym_3055 * aux_decl_188 aux_sym_1652 g E (j + 1) ∈ Ideal.span {aux_sym_6643 ^ (p - (j + 1))}) := by
    intro j
    induction j with
    | zero =>
      refine ⟨?_, ?_⟩
      · show aux_sym_3055 * E - aux_sym_3055 * E ∈ _
        rw [sub_self]
        exact Ideal.zero_mem _
      · rw [zero_add, aux_eq_lem_15496, aux_eq_lem_15496, aux_eq_lem_11327, hw1, add_sub_cancel_left]
        exact Ideal.mem_span_singleton.mpr ⟨-(E * g), by ring⟩
    | succ j ih =>
      refine ⟨ih.2, ?_⟩
      have hD := ideal_mem_lem_25 aux_sym_1652 _ ih.2
      rw [Nat.sub_sub] at hD
      have heq : aux_decl_188 aux_sym_1652 g (aux_sym_3055 * E) (j + 1 + 1) - aux_sym_3055 * aux_decl_188 aux_sym_1652 g E (j + 1 + 1) =
          g * aux_sym_1652 (aux_decl_188 aux_sym_1652 g (aux_sym_3055 * E) (j + 1) - aux_sym_3055 * aux_decl_188 aux_sym_1652 g E (j + 1)) +
            g * (aux_decl_188 aux_sym_1652 g E (j + 1) * aux_sym_1652 aux_sym_3055) -
            ((2 * j + 1 : ℕ) : B) * aux_sym_1652 g * (aux_decl_188 aux_sym_1652 g (aux_sym_3055 * E) (j + 1) - aux_sym_3055 * aux_decl_188 aux_sym_1652 g E (j + 1)) := by
        rw [aux_lem_18926 aux_sym_1652 g (aux_sym_3055 * E) j, aux_lem_18926 aux_sym_1652 g E j, map_sub, aux_eq_lem_11327 aux_sym_1652 aux_sym_3055]
        ring
      rw [heq]
      refine Ideal.sub_mem _ (Ideal.add_mem _ (Ideal.mul_mem_left _ _ hD)
        (Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ ?_)))
        (Ideal.mul_mem_left _ _
          (Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow aux_sym_6643 (by omega)) ih.2))
      rw [hw1]
      exact neg_mem (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton.mpr (pow_dvd_pow aux_sym_6643 (by omega))))
  exact (key j).1

theorem alg_hom_finset_mem_lem_4 (p : ℕ) [CharP K p] (g aux_sym_6643 v E : B) (hw0 : aux_sym_1652 aux_sym_6643 = g)
    (aux_sym_6589 : v = -aux_sym_6643) (n : ℕ) (hn : n + 2 ≤ p) :
    g ^ (2 * p) * (aux_sym_6643 * E) + ∑ j ∈ Finset.Ico 1 (n + 2),
        v ^ j * algebraMap K B ((j.factorial : K)⁻¹) * g ^ (2 * p + 1 - 2 * j) * aux_decl_188 aux_sym_1652 g (aux_sym_6643 * E) j =
      v ^ (n + 1) * aux_sym_6643 * algebraMap K B (((n + 1).factorial : K)⁻¹) * g ^ (2 * p + 1 - 2 * (n + 1)) *
        aux_decl_188 aux_sym_1652 g E (n + 1) := by
  induction n with
  | zero =>
    simp only [zero_add]
    rw [show Finset.Ico 1 2 = {1} by decide, Finset.sum_singleton, aux_eq_lem_8043 aux_sym_1652 g aux_sym_6643 E hw0]
    have hA : algebraMap K B (((Nat.factorial 1 : ℕ) : K)⁻¹) = 1 := by simp
    have hg : g ^ (2 * p) = g ^ (2 * p + 1 - 2 * 1) * g := by
      rw [← pow_succ]
      congr 1
      omega
    linear_combination (aux_sym_6643 * E) * hg + (v * g ^ (2 * p + 1 - 2 * 1) * g * E) * hA +
      (g ^ (2 * p + 1 - 2 * 1) * g * E) * aux_sym_6589
  | succ n ih =>
    rw [show n + 1 + 2 = n + 2 + 1 by omega, Finset.sum_Ico_succ_top (by omega : 1 ≤ n + 2), ← add_assoc,
      ih (by omega), show n + 1 + 1 = n + 2 from rfl, aux_lem_2839 aux_sym_1652 g aux_sym_6643 E hw0 n]
    have hn2 : ((n + 2 : ℕ) : K) ≠ 0 := by
      rw [Ne, CharP.cast_eq_zero_iff K p]
      intro hd
      have := Nat.le_of_dvd (by omega) hd
      omega
    have hfac : (n + 2).factorial = (n + 2) * (n + 1).factorial := Nat.factorial_succ (n + 1)
    have ha : algebraMap K B (((n + 2).factorial : K)⁻¹) * ((n + 2 : ℕ) : B) =
        algebraMap K B (((n + 1).factorial : K)⁻¹) := by
      rw [← map_natCast (algebraMap K B) (n + 2), ← map_mul]
      congr 1
      rw [hfac, Nat.cast_mul, mul_inv, mul_right_comm, inv_mul_cancel₀ hn2, one_mul]
    have hg1 : g ^ (2 * p + 1 - 2 * (n + 1)) = g ^ (2 * p + 1 - 2 * (n + 2)) * (g * g) := by
      rw [← sq, ← pow_add]
      congr 1
      omega
    linear_combination (v ^ (n + 2) * g ^ (2 * p + 1 - 2 * (n + 2)) * (g * g) * aux_decl_188 aux_sym_1652 g E (n + 1)) * ha -
      (v ^ (n + 1) * v * algebraMap K B (((n + 1).factorial : K)⁻¹) * aux_decl_188 aux_sym_1652 g E (n + 1)) * hg1 +
      (v ^ (n + 1) * algebraMap K B (((n + 1).factorial : K)⁻¹) * aux_decl_188 aux_sym_1652 g E (n + 1) *
        g ^ (2 * p + 1 - 2 * (n + 1))) * aux_sym_6589

theorem ideal_mem_of_prime_lem_3 (p : ℕ) [hp : Fact p.Prime] [CharP K p] (g aux_sym_6643 E : B) (hw0 : aux_sym_1652 aux_sym_6643 = g) :
    proj p aux_sym_1652 g aux_sym_6643 (aux_sym_6643 * E) ∈ Ideal.span {aux_sym_6643 ^ p} := by
  have h2 := hp.out.two_le
  have key := alg_hom_finset_mem_lem_4 aux_sym_1652 p g aux_sym_6643 (-aux_sym_6643) E hw0 rfl (p - 2) (by omega)
  rw [show p - 2 + 2 = p by omega] at key
  rw [proj, key, neg_pow]
  refine Ideal.mem_span_singleton.mpr ⟨(-1) ^ (p - 2 + 1) * algebraMap K B (((p - 2 + 1).factorial : K)⁻¹) *
    g ^ (2 * p + 1 - 2 * (p - 2 + 1)) * aux_decl_188 aux_sym_1652 g E (p - 2 + 1), ?_⟩
  have hw : aux_sym_6643 ^ p = aux_sym_6643 ^ (p - 2 + 1) * aux_sym_6643 := by
    rw [← pow_succ]
    congr 1
    omega
  rw [hw]
  ring

theorem ideal_mem_lem_21 (p : ℕ) (g aux_sym_6643 aux_sym_3055 E : B) (hw1 : aux_sym_1652 aux_sym_3055 = -(aux_sym_6643 ^ (p - 1) * g)) :
    proj p aux_sym_1652 g aux_sym_6643 (aux_sym_3055 * E) ∈ Ideal.span {aux_sym_6643 ^ p, aux_sym_3055} := by
  have h1 : aux_sym_3055 ∈ Ideal.span ({aux_sym_6643 ^ p, aux_sym_3055} : Set B) := Ideal.subset_span (by simp)
  have h0 : aux_sym_6643 ^ p ∈ Ideal.span ({aux_sym_6643 ^ p, aux_sym_3055} : Set B) := Ideal.subset_span (by simp)
  rw [proj]
  refine Ideal.add_mem _ ?_ (Ideal.sum_mem _ fun j hj => ?_)
  · rw [mul_comm aux_sym_3055 E, ← mul_assoc]
    exact Ideal.mul_mem_left _ _ h1
  · have h_step_3961 : j ≤ p := (Finset.mem_Ico.mp hj).2.le
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.mp (ideal_mem_lem_17 aux_sym_1652 p g aux_sym_6643 aux_sym_3055 E hw1 j)
    have hX : aux_decl_188 aux_sym_1652 g (aux_sym_3055 * E) j = aux_decl_188 aux_sym_1652 g E j * aux_sym_3055 + z * aux_sym_6643 ^ (p - j) := by
      rw [hz]
      ring
    have aux_sym_5406 : aux_sym_6643 ^ p = aux_sym_6643 ^ j * aux_sym_6643 ^ (p - j) := by rw [← pow_add, Nat.add_sub_cancel' h_step_3961]
    rw [hX, neg_pow]
    have hsplit : (-1) ^ j * aux_sym_6643 ^ j * algebraMap K B ((j.factorial : K)⁻¹) * g ^ (2 * p + 1 - 2 * j) *
        (aux_decl_188 aux_sym_1652 g E j * aux_sym_3055 + z * aux_sym_6643 ^ (p - j)) =
        ((-1) ^ j * aux_sym_6643 ^ j * algebraMap K B ((j.factorial : K)⁻¹) * g ^ (2 * p + 1 - 2 * j) * aux_decl_188 aux_sym_1652 g E j) * aux_sym_3055 +
        ((-1) ^ j * algebraMap K B ((j.factorial : K)⁻¹) * g ^ (2 * p + 1 - 2 * j) * z) * aux_sym_6643 ^ p := by
      rw [aux_sym_5406]
      ring
    rw [hsplit]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ h1) (Ideal.mul_mem_left _ _ h0)

end AuxNs4425

theorem aux_decl_743 : AuxNs4425 := by
  unfold AuxNs4425
  intro p _ K _ _ B _ _ _ aux_sym_1652 g aux_sym_6643 aux_sym_3055 _ hw0 hw1
  refine ⟨fun c u hc => AuxNs4425.aux_eq_lem_2590 aux_sym_1652 p g aux_sym_6643 hc u, fun u v => AuxNs4425.aux_eq_lem_2803 aux_sym_1652 p g aux_sym_6643 u v,
    fun u => AuxNs4425.ideal_mem_lem_34 aux_sym_1652 p g aux_sym_6643 u, fun E => ⟨?_, AuxNs4425.ideal_mem_lem_21 aux_sym_1652 p g aux_sym_6643 aux_sym_3055 E hw1⟩⟩
  exact Ideal.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
    (AuxNs4425.ideal_mem_of_prime_lem_3 aux_sym_1652 p g aux_sym_6643 E hw0)

end aux_sym_5167.D
