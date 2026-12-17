import Proofs.NumberField.NumberFieldRingHomZmod3

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs263
open aux_sym_4249 aux_sym_4249.AuxNs1028 NumberField aux_sym_349 aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs4887 aux_sym_4249.aux_sym_10033

namespace AuxNs5800

variable {A : AuxStruct6} {k : ℕ}

open Classical in
def aux_sym_5624 (E : A.B.AuxNs3693 k) (π : A.aux_sym_7730) : ℝ :=
  if h : ∃ E' : aux_sym_10033.AuxStruct29 (A.A₀.res π.1).M k, E.AuxNs3959 π E' then
    ∑ j ∈ Finset.range (2 * E.aux_sym_5734), (aux_sym_3844.aux_sym_6360 (h.choose.aux_decl_973 (j + 1)) - aux_sym_3844.aux_sym_6360 (E.aux_decl_973 (j + 1)))
  else 0

def aux_decl_185 (E : A.B.AuxNs3693 k) (P : Nat.Primes) (j : ℕ) : ℝ :=
  (A.B.matrixEnnrealNnrealDef_2 P (AuxNs6798.aux_decl_172 (AuxNs6798.co E.aux_sym_9587 E.R (j + 1)))
    ((⊤ : A.M.Sub (Fin (j + 1))).aux_sym_6126 (AuxNs6798.lam E.z E.R))).toReal

def aux_decl_660 (E : A.B.AuxNs3693 k) (P : Nat.Primes) : ℝ := ∑ j ∈ Finset.range (2 * E.aux_sym_5734), aux_decl_185 E P j

theorem aux_lem_12051 (E : A.B.AuxNs3693 k) (e : ℕ) : A.B.toAuxStruct53.AuxNs457 (E.aux_decl_973 e) :=
  (E.aux_lem_23312 (fun v => (E.fin v).2) e e).2

theorem finset_sum_eq_lem_13 (E : A.B.AuxNs3693 k) {π : A.aux_sym_7730} (h : ∃ E' : aux_sym_10033.AuxStruct29 (A.A₀.res π.1).M k, E.AuxNs3959 π E') :
    aux_sym_5624 E π = ∑ j ∈ Finset.range (2 * E.aux_sym_5734), (aux_sym_3844.aux_sym_6360 (h.choose.aux_decl_973 (j + 1)) - aux_sym_3844.aux_sym_6360 (E.aux_decl_973 (j + 1))) := by
  rw [aux_sym_5624, dif_pos h]

theorem aux_le_lem_6842 (length : AuxNs3802.AuxNs4341) (E : A.B.AuxNs3693 k) (π : A.aux_sym_7730) : 0 ≤ aux_sym_5624 E π := by
  by_cases h : ∃ E' : aux_sym_10033.AuxStruct29 (A.A₀.res π.1).M k, E.AuxNs3959 π E'
  · rw [finset_sum_eq_lem_13 E h]
    refine Finset.sum_nonneg fun j _ => sub_nonneg.2 ?_
    exact (length A E π.1 {π.2} (fun _ => h.choose) (j + 1) (by simpa using h.choose_spec)).1 π.2
      (Finset.mem_singleton_self _)
  · rw [aux_sym_5624, dif_neg h]

theorem aux_le_lem_5955 (E : A.B.AuxNs3693 k) (P : Nat.Primes) : 0 ≤ aux_decl_660 E P :=
  Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg

theorem sum_le_of_ring_hom_finset_lem (length : AuxNs3802.AuxNs4341) (E : A.B.AuxNs3693 k) (P : Nat.Primes)
    (s : Finset (A.AuxStruct4 →+* AuxNs265 P)) : ∑ τ ∈ s, aux_sym_5624 E ⟨P, τ⟩ ≤ A.dim * aux_decl_660 E P := by
  classical
  set t := s.filter fun τ => ∃ E' : aux_sym_10033.AuxStruct29 (A.A₀.res P).M k, E.AuxNs3959 ⟨P, τ⟩ E'
  have split : ∑ τ ∈ s, aux_sym_5624 E ⟨P, τ⟩ = ∑ τ ∈ t, aux_sym_5624 E ⟨P, τ⟩ := by
    refine (Finset.sum_filter_of_ne fun τ _ aux_sym_8036 => ?_).symm
    by_contra h
    exact aux_sym_8036 (by rw [aux_sym_5624, dif_neg h])
  rw [split]
  rcases t.eq_empty_or_nonempty with ht | ⟨τ₀, h_step_13602⟩
  · rw [ht, Finset.sum_empty]
    exact mul_nonneg (le_trans zero_le_one A.aux_sym_10455) (aux_le_lem_5955 E P)
  have h₀ := (Finset.mem_filter.1 h_step_13602).2
  let E' : (A.AuxStruct4 →+* AuxNs265 P) → aux_sym_10033.AuxStruct29 (A.A₀.res P).M k := fun τ =>
    if h : ∃ E' : aux_sym_10033.AuxStruct29 (A.A₀.res P).M k, E.AuxNs3959 ⟨P, τ⟩ E' then h.choose else h₀.choose
  have red : ∀ τ ∈ t, E.AuxNs3959 ⟨P, τ⟩ (E' τ) := fun τ hτ => by
    have h := (Finset.mem_filter.1 hτ).2
    simp only [E', dif_pos h]
    exact h.choose_spec
  have aux_sym_805 : ∀ τ ∈ t, aux_sym_5624 E ⟨P, τ⟩ =
      ∑ j ∈ Finset.range (2 * E.aux_sym_5734), (aux_sym_3844.aux_sym_6360 ((E' τ).aux_decl_973 (j + 1)) - aux_sym_3844.aux_sym_6360 (E.aux_decl_973 (j + 1))) := fun τ hτ => by
    have h := (Finset.mem_filter.1 hτ).2
    rw [finset_sum_eq_lem_13 E h]
    simp only [E', dif_pos h]
  rw [Finset.sum_congr rfl aux_sym_805, Finset.sum_comm, aux_decl_660, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => (length A E P t E' (j + 1) red).2

theorem log_sum_le_of_finset_lem_2 (aux_sym_9676 : AuxNs3802.logFinsetSumDef_4) (E : A.B.AuxNs3693 k) (t : Finset Nat.Primes) :
    ∑ P ∈ t, aux_decl_660 E P * Real.log (P : ℕ) ≤
      2 * E.aux_sym_5734 * (∑ v, A.D (E.z v) + 90 * E.aux_sym_5734 ^ 2 * Real.log (2 * E.H * E.aux_sym_5734)) := by
  rcases Nat.eq_zero_or_pos E.aux_sym_5734 with h0 | hpos
  · simp [aux_decl_660, h0]
  have aux_sym_805 : ∀ j ∈ Finset.range (2 * E.aux_sym_5734), ∑ P ∈ t, Real.log (P : ℕ) * aux_decl_185 E P j ≤
      ∑ v, A.D (E.z v) + 90 * E.aux_sym_5734 ^ 2 * Real.log (2 * E.H * E.aux_sym_5734) := fun j hj => by
    have hj' : j + 1 ≤ 2 * E.aux_sym_5734 + 1 := by have := Finset.mem_range.1 hj; omega
    have low := aux_sym_9676 A E (j + 1) t hpos hj'
    have top := A.dg.nonpos _ (aux_lem_12051 E (j + 1))
    simp only [Finset.sum_neg_distrib] at low
    unfold aux_decl_185
    linarith
  calc ∑ P ∈ t, aux_decl_660 E P * Real.log (P : ℕ)
      = ∑ j ∈ Finset.range (2 * E.aux_sym_5734), ∑ P ∈ t, Real.log (P : ℕ) * aux_decl_185 E P j := by
        simp only [aux_decl_660, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _
    _ ≤ ∑ _j ∈ Finset.range (2 * E.aux_sym_5734), (∑ v, A.D (E.z v) + 90 * E.aux_sym_5734 ^ 2 * Real.log (2 * E.H * E.aux_sym_5734)) :=
        Finset.sum_le_sum aux_sym_805
    _ = 2 * E.aux_sym_5734 * (∑ v, A.D (E.z v) + 90 * E.aux_sym_5734 ^ 2 * Real.log (2 * E.H * E.aux_sym_5734)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring

theorem aux_eq_lem_14167 {R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.AuxStruct209 k R H N z) : C.E.aux_sym_5734 = k * R := by
  simp [AuxStruct29.aux_sym_5734, C.range]

theorem aux_lem_4698 {R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.AuxStruct209 k R H N z) (π : A.aux_sym_7730)
    (E' : aux_sym_10033.AuxStruct29 (A.A₀.res π.1).M k) (hE : C.E.AuxNs3959 π E') (s : A.AuxStruct4)
    (unit : ∀ v, IsUnit (π.2 s - (N v : AuxNs265 π.1))) : E'.aux_sym_10349 (Pair.aux_sym_81 π s, 1) := by
  refine ⟨fun h => one_ne_zero (congrArg Prod.snd h), fun v => ?_⟩
  have hu := ((unit v).map (WittVector.constantCoeff (p := π.1))).ne_zero
  rw [map_sub, map_intCast] at hu
  simpa [AuxStruct29.aux_sym_378, hE.1 v, C.aux_sym_9587 v, AuxNs2799.aux_sym_118, Pair.aux_sym_81, sub_eq_add_neg] using hu

end AuxNs5800

open AuxNs5800 in
theorem aux_lem_2674 (data : AuxNs3802.AuxNs5047) (length : AuxNs3802.AuxNs4341) (fiber : AuxNs3802.AuxNs2286)
    (aux_sym_9212 : AuxNs3802.AuxNs4662) (aux_sym_9676 : AuxNs3802.logFinsetSumDef_4) : AuxNs5800 := by
  intro A k R H N z C
  have rr : (C.E.aux_sym_5734 : ℝ) = k * R := by exact_mod_cast aux_eq_lem_14167 C
  refine ⟨aux_sym_5624 C.E, aux_decl_660 C.E, ⟨aux_le_lem_6842 length C.E, sum_le_of_ring_hom_finset_lem length C.E⟩,
    ⟨aux_le_lem_5955 C.E, fun t => ?_⟩, fun P s hP unit => ?_⟩
  · refine (log_sum_le_of_finset_lem_2 aux_sym_9676 C.E t).trans ?_
    have hz : ∀ v, C.E.z v = z v := C.aux_sym_5829
    simp only [hz, C.aux_sym_7207, rr, aux_sym_10964]
    have aux_sym_6806 : (0 : ℝ) ≤ k * R := by positivity
    have L : 0 ≤ Real.log (2 * H * (k * R)) := by exact_mod_cast Real.log_natCast_nonneg (2 * H * (k * R))
    have : 90 * (k * R : ℝ) ^ 2 * Real.log (2 * H * (k * R)) ≤ 2000 * (k * R : ℝ) ^ 2 * Real.log (2 * H * (k * R)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)) L
    have := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 2 * (k * R))
    nlinarith
  · obtain ⟨hex, inj⟩ := data A C P hP
    have off := aux_lem_4698 C P hex.choose hex.choose_spec s unit
    rw [aux_sym_9212 A C P hex.choose s hex.choose_spec inj off, finset_sum_eq_lem_13 C.E hex, ← rr]
    exact fiber A C.E P hex.choose s hex.choose_spec off

end aux_sym_5167.aux_sym_10058.AuxNs263
