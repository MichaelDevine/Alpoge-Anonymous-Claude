import Proofs.General.AuxLemmas597
import Proofs.General.CardLe3

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 NumberField aux_sym_349

namespace AuxNs1229

theorem aux_eq_lem_6666 {A : AuxStruct6} {n : ℕ} (K : aux_sym_190 A n) (k : ℤ) (f : K.C → ℤ) :
    K.val (fun I => k * f I) = (k : A.AuxStruct4) * K.val f := by
  simp only [aux_sym_190.val, Int.cast_mul, Finset.mul_sum, mul_assoc]

theorem aux_sym_4968 {A : AuxStruct6} {n : ℕ} {K : aux_sym_190 A n} (hK : K.AuxNs2514) {Q' : ℕ} (hQ : K.Q ^ 13 ≤ Q')
    {q x : ℝ} (hq : 0 < q) (e : ℕ) (h : (Q' : ℝ) * (x - e * Real.log q) ≤ K.J) :
    Real.exp (K.J / (K.Q : ℝ) ^ 13 + x) ≤ q ^ e * Real.exp (K.J / (K.Q : ℝ) ^ 12) := by
  have hQR : (K.Q : ℝ) ^ 13 ≤ (Q' : ℝ) := by exact_mod_cast hQ
  have h_step_54612 : (0 : ℝ) < (Q' : ℝ) := (hK.aux_lt_lem_883 13).trans_le hQR
  have h13 : 0 ≤ K.J / (K.Q : ℝ) ^ 13 := (div_pos hK.aux_lt_lem_956 (hK.aux_lt_lem_883 13)).le
  have h1 : x - e * Real.log q ≤ K.J / (K.Q : ℝ) ^ 13 :=
    ((le_div_iff₀' h_step_54612).2 h).trans (div_le_div_of_nonneg_left hK.aux_lt_lem_956.le (hK.aux_lt_lem_883 13) hQR)
  have h2 : 100 * (K.J / (K.Q : ℝ) ^ 13) ≤ K.J / (K.Q : ℝ) ^ 12 :=
    hK.aux_le_lem_17 hK.aux_lt_lem_956.le (by norm_num)
  calc Real.exp (K.J / (K.Q : ℝ) ^ 13 + x) ≤ Real.exp (e * Real.log q + K.J / (K.Q : ℝ) ^ 12) :=
        Real.exp_le_exp.2 (by linarith)
    _ = q ^ e * Real.exp (K.J / (K.Q : ℝ) ^ 12) := by
        rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log hq]

end AuxNs1229

theorem aux_lem_15679 : auxDef_886 := by
  classical
  intro A T K a Q' M aux_sym_2516 y e hK hQ h_step_18955 hι hV
  have hN := hK.num
  have aux_sym_2439 : (0 : ℝ) < ((a.q : ℕ) : ℝ) := by exact_mod_cast a.q.2.pos
  have aux_sym_5417 : 0 < Real.log ((a.q : ℕ) : ℝ) := Real.log_pos (by exact_mod_cast a.q.2.one_lt)
  obtain ⟨m, c', hm0, hm, hc'⟩ :=
    hK.fld_2961 (Fin aux_sym_2516.length × T.ι) (fun p => y (aux_sym_2516.get p.1) p.2) (by
    rw [Fintype.card_prod, Fintype.card_fin, sq]
    exact Nat.mul_le_mul h_step_18955 hι)
  let d : T.V → T.ι → K.C → ℤ := fun v l =>
    if h : v ∈ aux_sym_2516 then c' ((List.mem_iff_get.1 h).choose, l) else 0
  have hd : ∀ v ∈ aux_sym_2516, ∀ l, m * y v l = K.val (d v l) ∧ (y v l = 0 → d v l = 0) ∧
      ∀ I, |(d v l I : ℝ)| ≤ Real.exp (K.J / (K.Q : ℝ) ^ 13 + aux_sym_2211 (y v l)) := by
    intro v aux_sym_6589 l
    have hs := (List.mem_iff_get.1 aux_sym_6589).choose_spec
    have := hc' ((List.mem_iff_get.1 aux_sym_6589).choose, l)
    simp only [hs] at this
    simp only [d, aux_sym_6589, ↓reduceDIte]
    exact this
  have hb : ∀ v l I,
      |(d v l I : ℝ)| ≤ ((a.q : ℕ) : ℝ) ^ e v l * Real.exp (K.J / (K.Q : ℝ) ^ 12) := by
    intro v l I
    have hx := AuxNs1229.aux_sym_4968 hN hQ aux_sym_2439 (e v l) (hV.adm v l).2
    by_cases aux_sym_6589 : v ∈ aux_sym_2516
    · exact ((hd v aux_sym_6589 l).2.2 I).trans hx
    · simp only [d, aux_sym_6589, ↓reduceDIte, Pi.zero_apply, Int.cast_zero, abs_zero]
      positivity
  have he : ∀ v l, e v l ≤ a.aux_sym_9930 l := by
    intro v l
    have h1 := (hV.adm v l).1
    have h2 := (a.aux_sym_4537 l).1
    have hk : 0 ≤ 1 / (T.k : ℝ) * K.J := mul_nonneg (by positivity) hN.aux_lt_lem_956.le
    have h3 : (e v l : ℝ) * Real.log ((a.q : ℕ) : ℝ) ≤ (a.aux_sym_9930 l : ℝ) * Real.log ((a.q : ℕ) : ℝ) := by
      nlinarith
    exact_mod_cast le_of_mul_le_mul_right h3 aux_sym_5417
  refine ⟨m, fun v l I => ((a.q : ℕ) : ℤ) ^ (a.aux_sym_9930 l - e v l) * d v l I,
    ⟨⟨hm0, hm⟩, he, fun v l I => ?_, fun v l hy => ?_, fun v aux_sym_6589 => ?_, fun v aux_sym_6589 l => ?_⟩⟩
  ·
    show |(((((a.q : ℕ) : ℤ) ^ (a.aux_sym_9930 l - e v l) * d v l I : ℤ)) : ℝ)| ≤
      ((1 : ℕ) : ℝ) * (((a.q : ℕ) : ℝ) ^ a.aux_sym_9930 l * Real.exp (K.J / (K.Q : ℝ) ^ 12))
    push_cast
    rw [one_mul, abs_mul, abs_of_nonneg (pow_nonneg aux_sym_2439.le _)]
    calc ((a.q : ℕ) : ℝ) ^ (a.aux_sym_9930 l - e v l) * |(d v l I : ℝ)|
        ≤ ((a.q : ℕ) : ℝ) ^ (a.aux_sym_9930 l - e v l) *
            (((a.q : ℕ) : ℝ) ^ e v l * Real.exp (K.J / (K.Q : ℝ) ^ 12)) :=
          mul_le_mul_of_nonneg_left (hb v l I) (pow_nonneg aux_sym_2439.le _)
      _ = ((a.q : ℕ) : ℝ) ^ a.aux_sym_9930 l * Real.exp (K.J / (K.Q : ℝ) ^ 12) := by
          rw [← mul_assoc, pow_sub_mul_pow _ (he v l)]
  ·
    have h0 : d v l = 0 := by
      by_cases aux_sym_6589 : v ∈ aux_sym_2516
      · exact (hd v aux_sym_6589 l).2.1 hy
      · funext I
        simp only [d, aux_sym_6589, ↓reduceDIte, Pi.zero_apply]
    funext I
    simp [h0]
  ·
    have hs : e v = 0 := hV.small v aux_sym_6589
    refine ⟨d v, fun l I => ?_, ?_⟩
    · simpa [hs] using hb v l I
    · funext l I
      simp [hs, mul_comm]
  ·
    have h1 := (hd v aux_sym_6589 l).1
    rw [AuxNs1229.aux_eq_lem_6666, ← h1]
    push_cast
    ring

end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
