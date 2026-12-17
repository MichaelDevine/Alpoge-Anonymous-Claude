import Proofs.General.AuxLemmas933
import Proofs.General.CardLe3

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 NumberField aux_sym_349

namespace AuxNs1229

theorem exp_le_of_number_field_lem {F : Type} [Field F] [NumberField F] (c : ℤ) :
    |(c : ℝ)| ≤ Real.exp (aux_sym_2211 (c : 𝓞 F)) := by
  unfold aux_sym_2211
  have h : ((c : 𝓞 F) : F) = ((c : ℤ) : F) := rfl
  rw [h, house_intCast, Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))]
  push_cast
  exact le_max_right _ _

theorem aux_eq_lem_3154 {A : AuxStruct6} {n : ℕ} (K : aux_sym_190 A n) (k : ℤ) :
    K.val (fun I => if I = ∅ then k else 0) = (k : A.AuxStruct4) := by
  unfold aux_sym_190.val
  rw [Finset.sum_eq_single ∅ (fun I _ hI => by simp [hI]) (fun h => absurd (Finset.mem_univ _) h)]
  simp [K.fld_1778]

end AuxNs1229

theorem aux_lem_15679 : auxDef_886 := by
  classical
  intro h_step_41516 hH A T K a Q' M aux_sym_2516 y e hK hQ h_step_51915 _hι hV
  have hN := hK.num
  have hF := h_step_41516 A.AuxStruct4 T.n
  have aux_sym_2439 : (0 : ℝ) < ((a.q : ℕ) : ℝ) := by exact_mod_cast a.q.2.pos
  have aux_sym_5417 : 0 < Real.log ((a.q : ℕ) : ℝ) := Real.log_pos (by exact_mod_cast a.q.2.one_lt)
  have hQR : (K.Q : ℝ) ^ 13 ≤ (Q' : ℝ) := by exact_mod_cast hQ
  have h_step_54612 : (0 : ℝ) < (Q' : ℝ) := (hN.aux_lt_lem_883 13).trans_le hQR
  have h_step_52719 : K.J / (Q' : ℝ) ≤ K.J / (K.Q : ℝ) ^ 13 :=
    div_le_div_of_nonneg_left hN.aux_lt_lem_956.le (hN.aux_lt_lem_883 13) hQR
  have h_step_23118 : 0 ≤ K.J / (Q' : ℝ) := div_nonneg hN.aux_lt_lem_956.le h_step_54612.le
  have h12 : 100 * (K.J / (K.Q : ℝ) ^ 13) ≤ K.J / (K.Q : ℝ) ^ 12 :=
    hN.aux_le_lem_17 hN.aux_lt_lem_956.le (by norm_num)
  have h13 : 0 ≤ K.J / (K.Q : ℝ) ^ 13 := (div_pos hN.aux_lt_lem_956 (hN.aux_lt_lem_883 13)).le
  have hx0 : 0 ≤ K.x := hN.aux_sym_9445.2.2.2.2.2
  have hoff : ∀ I, K.aux_sym_90 I ≤ K.x := fun I => by unfold aux_sym_190.aux_sym_90; split_ifs <;> linarith
  have h_step_11467 : K.aux_sym_90 ∅ = 0 := by simp [aux_sym_190.aux_sym_90]
  have h_step_3968 : ∀ l, 3 * K.x ≤ a.aux_sym_9930 l * Real.log ((a.q : ℕ) : ℝ) := fun l =>
    hN.flat.1.trans ((hV.flat.2.1 l).trans (a.aux_sym_4537 l).1)
  have h_step_4520 : ∀ l I, K.aux_sym_7415 (a.aux_sym_9930 l * Real.log ((a.q : ℕ) : ℝ)) I =
      K.J / (K.Q : ℝ) ^ 12 - K.aux_sym_90 I := fun l I => by
    unfold aux_sym_190.aux_sym_7415; simp only [h_step_3968 l, ↓reduceIte]
  have he : ∀ v l, e v l ≤ a.aux_sym_9930 l := by
    intro v l
    have h1 := (hV.adm v l).1
    have h2 := (a.aux_sym_4537 l).1
    have hk : 0 ≤ 1 / (T.k : ℝ) * K.J := mul_nonneg (by positivity) hN.aux_lt_lem_956.le
    have h3 : (e v l : ℝ) * Real.log ((a.q : ℕ) : ℝ) ≤ (a.aux_sym_9930 l : ℝ) * Real.log ((a.q : ℕ) : ℝ) := by
      nlinarith
    exact_mod_cast le_of_mul_le_mul_right h3 aux_sym_5417
  have h_step_18595 : ∀ v l, aux_sym_2211 (y v l) ≤ e v l * Real.log ((a.q : ℕ) : ℝ) + K.J / Q' := by
    intro v l
    have h := (le_div_iff₀' h_step_54612).2 (hV.adm v l).2
    linarith
  have hlq : ∀ k : ℕ, aux_sym_2211 (((a.q : ℕ) : A.AuxStruct4) ^ k) ≤ k * Real.log ((a.q : ℕ) : ℝ) := by
    intro k
    have h := (hH (F := A.F) 0 0).2.2.2.2.2.2.1 (((a.q : ℕ) : ℤ) ^ k) (k * Real.log ((a.q : ℕ) : ℝ))
      (mul_nonneg (Nat.cast_nonneg _) aux_sym_5417.le) (by
        rw [Real.exp_nat_mul, Real.exp_log aux_sym_2439]; push_cast
        exact (abs_of_nonneg (by positivity)).le)
    push_cast at h
    exact h
  have hw : ∀ v l, ∃ c : K.C → ℤ, K.val c = 1 * ((a.q : ℕ) : A.AuxStruct4) ^ (a.aux_sym_9930 l - e v l) * y v l ∧
      (y v l = 0 → c = 0) ∧ ∀ I, |(c I : ℝ)| ≤ ((a.q : ℕ) : ℝ) ^ a.aux_sym_9930 l *
        Real.exp (K.aux_sym_7415 (a.aux_sym_9930 l * Real.log ((a.q : ℕ) : ℝ)) I) := by
    intro v l
    have hfl : auxDef_11231 T.n (((a.q : ℕ) : A.AuxStruct4) ^ (a.aux_sym_9930 l - e v l) * y v l) := by
      have h1 : auxDef_11231 T.n (((((a.q : ℕ) : ℤ) ^ (a.aux_sym_9930 l - e v l) : ℤ) : A.AuxStruct4)) := hF.1 _
      push_cast at h1
      exact ((hF.2.1 _ _ h1 (hV.flat.2.2.1 v l)).2.2)
    have hz : aux_sym_2211 (((a.q : ℕ) : A.AuxStruct4) ^ (a.aux_sym_9930 l - e v l) * y v l) ≤
        a.aux_sym_9930 l * Real.log ((a.q : ℕ) : ℝ) + K.J / Q' := by
      have h1 := (hH (F := A.F) (((a.q : ℕ) : A.AuxStruct4) ^ (a.aux_sym_9930 l - e v l)) (y v l)).2.2.1
      have h2 := hlq (a.aux_sym_9930 l - e v l)
      have h3 := h_step_18595 v l
      have h4 : ((a.aux_sym_9930 l - e v l : ℕ) : ℝ) = a.aux_sym_9930 l - e v l := Nat.cast_sub (he v l)
      rw [h4] at h2
      have h5 : ((a.aux_sym_9930 l : ℝ) - e v l) * Real.log ((a.q : ℕ) : ℝ) + e v l * Real.log ((a.q : ℕ) : ℝ) =
          a.aux_sym_9930 l * Real.log ((a.q : ℕ) : ℝ) := by ring
      linarith
    obtain ⟨c, hc, hc0, hcb⟩ := hK.fld_2961 _ _ hfl hz (by linarith [h_step_3968 l])
    refine ⟨c, by rw [one_mul, ← hc], fun hy => hc0 (by rw [hy, mul_zero]), fun I => ?_⟩
    rw [h_step_4520 l I]
    calc |(c I : ℝ)|
        ≤ Real.exp (a.aux_sym_9930 l * Real.log ((a.q : ℕ) : ℝ) + K.J / Q' + K.J / (K.Q : ℝ) ^ 13 - K.x) := hcb I
      _ ≤ Real.exp (a.aux_sym_9930 l * Real.log ((a.q : ℕ) : ℝ) + (K.J / (K.Q : ℝ) ^ 12 - K.aux_sym_90 I)) :=
          Real.exp_le_exp.2 (by linarith [hoff I])
      _ = ((a.q : ℕ) : ℝ) ^ a.aux_sym_9930 l * Real.exp (K.J / (K.Q : ℝ) ^ 12 - K.aux_sym_90 I) := by
          rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log aux_sym_2439]
  choose aux_sym_9789 h_step_34580 using hw
  choose c0 hc0 using hV.flat.2.2.2
  have h_step_4502 : ∀ v (h : v ∈ T.small) l, |(c0 v h l : ℝ)| ≤ Real.exp (K.J / (K.Q : ℝ) ^ 12) := by
    intro v h l
    have h1 := AuxNs1229.exp_le_of_number_field_lem (F := A.F) (c0 v h l)
    have h2 := h_step_18595 v l
    have he0 : e v l = 0 := by simp [hV.small v h]
    rw [he0, hc0 v h l, Nat.cast_zero, zero_mul, zero_add] at h2
    exact h1.trans (Real.exp_le_exp.2 (h2.trans (h_step_52719.trans (by linarith))))
  let c : T.V → T.ι → K.C → ℤ := fun v l =>
    if h : v ∈ T.small then fun I => if I = ∅ then c0 v h l * ((a.q : ℕ) : ℤ) ^ a.aux_sym_9930 l else 0
    else aux_sym_9789 v l
  refine ⟨1, c, ⟨one_ne_zero, ?_⟩, he, fun v l I => ?_, fun v l hy => ?_, fun v aux_sym_6589 => ?_, fun v _ l => ?_⟩
  ·
    have h := (hH (F := A.F) 0 0).2.2.2.2.2.2.1 1 0 le_rfl (by simp)
    push_cast at h
    exact h.trans hN.aux_lt_lem_956.le
  ·
    show |(((c v l I : ℤ)) : ℝ)| ≤ ((1 : ℕ) : ℝ) *
      (((a.q : ℕ) : ℝ) ^ a.aux_sym_9930 l * Real.exp (K.aux_sym_7415 (a.aux_sym_9930 l * Real.log ((a.q : ℕ) : ℝ)) I))
    rw [Nat.cast_one, one_mul]
    by_cases aux_sym_6589 : v ∈ T.small
    · simp only [c, aux_sym_6589, ↓reduceDIte]
      rw [h_step_4520 l I]
      split_ifs with hI
      · subst hI
        push_cast
        rw [abs_mul, abs_of_nonneg (pow_nonneg aux_sym_2439.le _), mul_comm, h_step_11467, sub_zero]
        exact mul_le_mul_of_nonneg_left (h_step_4502 v aux_sym_6589 l) (pow_nonneg aux_sym_2439.le _)
      · simp only [Int.cast_zero, abs_zero]
        positivity
    · simp only [c, aux_sym_6589, ↓reduceDIte]
      exact (h_step_34580 v l).2.2 I
  ·
    by_cases aux_sym_6589 : v ∈ T.small
    · have h0 : c0 v aux_sym_6589 l = 0 := by
        have h := hc0 v aux_sym_6589 l
        rw [hy] at h
        exact_mod_cast h.symm
      funext I
      simp [c, aux_sym_6589, h0]
    · simp only [c, aux_sym_6589, ↓reduceDIte]
      exact (h_step_34580 v l).2.1 hy
  ·
    refine ⟨fun l I => if I = ∅ then c0 v aux_sym_6589 l else 0, fun l I => ?_, ?_⟩
    · dsimp only
      rw [h_step_4520 l ∅, h_step_11467, sub_zero]
      split_ifs with hI
      · exact h_step_4502 v aux_sym_6589 l
      · simp
    · funext l I
      simp only [c, aux_sym_6589, ↓reduceDIte]
      split_ifs <;> simp
  ·
    by_cases aux_sym_6589 : v ∈ T.small
    · simp only [c, aux_sym_6589, ↓reduceDIte]
      have he0 : e v l = 0 := by simp [hV.small v aux_sym_6589]
      rw [AuxNs1229.aux_eq_lem_3154, hc0 v aux_sym_6589 l, he0, Nat.sub_zero]
      push_cast
      ring
    · simp only [c, aux_sym_6589, ↓reduceDIte]
      exact (h_step_34580 v l).1

end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
