module

public import Proofs.Measure.MeasureIntegralZmodDefs
public import Proofs.Measure.MeasureZmodDistDefs3
public import Proofs.Measure.MeasureZmodPrimeNeZero7
public import Proofs.Measure.MeasureDistSqrtLe2
public import Proofs.Measure.MeasurableMeasureIntegrable95
import Proofs.Measure.MeasurableMeasureIntegrableMem4

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.MeasureZmodNs61

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207

private theorem aux_lem_11334 {c c' : ℕ} (hcc : c ≤ c') {sc : AuxStruct286} {g : aux_sym_6503} (h : AuxNs1240 c' sc g) : AuxNs1240 c sc g := by
  obtain ⟨⟨he, hτ⟩, hK, h_step_27655, h_step_49283, h_step_38957, h_step_34540, hlo, h_step_12496, hY⟩ := h
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.aux_sym_5686
  have aux_sym_5406 : sc.T ^ c ≤ sc.T ^ c' := pow_le_pow_right₀ aux_sym_9572 hcc
  have h_step_17974 : (1 : ℝ) ≤ g.β * sc.T := by
    have : (1 : ℝ) ≤ g.β := le_trans (one_le_pow₀ aux_sym_9572) h_step_49283
    nlinarith
  have h_step_23672 : (g.β * sc.T) ^ c ≤ (g.β * sc.T) ^ c' := pow_le_pow_right₀ h_step_17974 hcc
  have hpos : 0 < sc.T ^ c := pow_pos (by linarith) c
  refine ⟨⟨le_trans he (inv_anti₀ hpos aux_sym_5406), hτ⟩, hK, h_step_27655, le_trans aux_sym_5406 h_step_49283, le_trans h_step_23672 h_step_38957,
    le_trans h_step_23672 h_step_34540, hlo, ?_, hY⟩
  intro P hP
  obtain ⟨h1, h2⟩ := h_step_12496 P hP
  refine ⟨h1, le_trans h2 ?_⟩
  have hl : (0 : ℝ) ≤ (⌊sc.lo⌋₊ : ℝ) := Nat.cast_nonneg _
  have : (sc.T ^ c')⁻¹ ≤ (sc.T ^ c)⁻¹ := inv_anti₀ hpos aux_sym_5406
  nlinarith

private theorem aux_le_lem_4265 {T s r : ℝ} (hs : 10 ≤ s) (hT : T = s ^ 2) (hr : r ≤ 3 / 2 * s) :
    (2 / T + 10 / T * (6 * r + 10 / T)) / 2 ≤ 100 / s := by
  subst hT
  have hs0 : 0 < s := by linarith
  have he : (2 / s ^ 2 + 10 / s ^ 2 * (6 * r + 10 / s ^ 2)) / 2 = (s ^ 2 + 30 * r * s ^ 2 + 50) / s ^ 4 := by
    field_simp
    ring
  rw [he, div_le_div_iff₀ (by positivity) hs0]
  have h3 : 0 ≤ s ^ 3 := by positivity
  have h1 := mul_le_mul_of_nonneg_right hr h3
  nlinarith [mul_le_mul_of_nonneg_right hs h3, mul_le_mul_of_nonneg_left hs (le_of_lt hs0)]

private theorem aux_le_lem_5875 {T s r : ℝ} (hs : 10 ≤ s) (hT : T = s ^ 2) (hr : r ≤ 3 / 2 * s) :
    2 / T + 4 * (10 / T) * r ≤ 100 / s := by
  subst hT
  have hs0 : 0 < s := by linarith
  have he : 2 / s ^ 2 + 4 * (10 / s ^ 2) * r = (2 + 40 * r) / s ^ 2 := by
    field_simp
    ring
  rw [he, div_le_div_iff₀ (by positivity) hs0]
  nlinarith [mul_le_mul_of_nonneg_right hr (le_of_lt hs0)]

private theorem sqrt_le_lem_29 {x T : ℝ} (hx : 0 ≤ x) (h : x ^ 2 ≤ 8 * T) : x ≤ 2 * Real.sqrt (2 * T) := by
  calc x = Real.sqrt (x ^ 2) := (Real.sqrt_sq hx).symm
    _ ≤ Real.sqrt (8 * T) := Real.sqrt_le_sqrt h
    _ = 2 * Real.sqrt (2 * T) := by
      rw [show (8 : ℝ) * T = 2 ^ 2 * (2 * T) by ring, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]

theorem zmod_coprime_le_lem_6 (hH : expNnrealDef_4) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : AuxNs1686), distDef_18 w.A →
    ∀ (sc : AuxStruct286) (g : aux_sym_6503) (S z : ℝ), aux_sym_7899 c sc g S z →
    ∀ (a : ℕ → ℝ → ℝ≥0), g.AuxNs4445 a → ∀ (q : ℕ) [NeZero q], Real.log q ≤ z →
    ∀ (J : w.AuxNs3805 sc q a) (M : ℕ), (q : ℝ) * (g.β * sc.T) ^ c ≤ M → Real.log M + z ≤ sc.T / 2 →
      (∀ (Q : ℕ) [NeZero Q], M ≤ Q → Q ≤ M * q → Nonempty (w.AuxNs3805 sc Q a)) →
    ∀ (q' : ℕ) [NeZero q'], (5 : ℝ) ^ sc.n * sc.T ^ c ≤ q' →
    ∀ ζ' : ZmodDistLogStruct2 w sc q' a,
      (∀ X : aux_sym_1797 → ZMod q', AuxNs2909 X → |aux_sym_2804 (ζ'.Y X) ^ 2 - integralNnrealFinsetDef sc.n a a| ≤ 1 / sc.T) →
    ∀ (aux_sym_9563 : ℕ) [NeZero aux_sym_9563], (∀ P ∈ sc.ω.S, Nat.Coprime aux_sym_9563 P) →
      (aux_sym_9563 : ℝ) * q' * (g.β * sc.T) ^ (2 * c) ≤ q →
    ∀ (X₁ : aux_sym_1797 → ZMod q) (E : aux_sym_1797 → ZMod aux_sym_9563) (X' : aux_sym_1797 → ZMod q'), AuxNs2909 (fun o => (X₁ o, E o, X' o)) →
      |aux_sym_6129 (J.Y fun o => X₁ o + ((E o).val : ZMod q) + ((aux_sym_9563 * (X' o).val : ℕ) : ZMod q))
               (aux_sym_9505 w.A.toAuxStruct53 (aux_sym_352 X₁ E))| ≤ 100 / Real.sqrt sc.T ∧
      ∀ ρ : ℝ≥0, 1 ≤ ρ →
        dist ((J.Y fun o => X₁ o + ((E o).val : ZMod q) + ((aux_sym_9563 * (X' o).val : ℕ) : ZMod q)) ⊞₂
            ρ • aux_sym_9505 w.A.toAuxStruct53 (aux_sym_352 X₁ E))
          (ζ'.Y X' ⊞₂ ρ • aux_sym_9505 w.A.toAuxStruct53 (aux_sym_352 X₁ E)) ^ 2 ≤ 100 / Real.sqrt sc.T := by
  obtain ⟨cd, hcd⟩ := aux_sym_10207.AuxNs204.zmod_prime_ne_zero_lem_3 hH
  refine ⟨cd + 3, ?_⟩
  intro c hc w hI sc g S z h_step_8966 a ht q _ hqz J M hM h_step_12873 h_step_35481 q' _ hq' ζ' hζ' aux_sym_9563 _ h_step_45970 h_step_48168 X₁ E X' hU
  have h_step_49552 : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have aux_sym_4786 : 0 < sc.T := by linarith
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith
  have h_step_49283 : sc.T ^ c ≤ g.β := h_step_8966.aux_sym_7415.2.2.2.1
  have h_step_39800 : (1 : ℝ) ≤ sc.T ^ c := one_le_pow₀ aux_sym_9572
  have h_step_45884 : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
  have h_step_4953 : (100 : ℝ) ≤ S := le_trans h_step_8966.fld_935 h_step_8966.aux_sym_7790
  have hS2 : S ^ 2 ≤ sc.T := le_trans (pow_le_pow_right₀ (by linarith) (by omega)) h_step_8966.fld_767
  have h_step_36618 : z ≤ sc.T / 100 := by nlinarith [h_step_8966.aux_sym_7790]
  have aux_sym_1386 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have h_step_39069 : (1 : ℝ) ≤ q' := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q')
  have h_step_22466 : (1 : ℝ) ≤ aux_sym_9563 := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne aux_sym_9563)
  have aux_sym_5406 : (g.β * sc.T) ^ cd ≤ (g.β * sc.T) ^ c := pow_le_pow_right₀ h_step_45884 (by omega)
  have hpow2 : (g.β * sc.T) ^ c ≤ (g.β * sc.T) ^ (2 * c) := pow_le_pow_right₀ h_step_45884 (by omega)
  have h_step_10907 : (1 : ℝ) ≤ (g.β * sc.T) ^ c := one_le_pow₀ h_step_45884
  have h_step_52059 : (aux_sym_9563 : ℝ) ≤ q := by
    have h1 : (aux_sym_9563 : ℝ) ≤ aux_sym_9563 * q' * (g.β * sc.T) ^ (2 * c) := by
      have : (1 : ℝ) ≤ q' * (g.β * sc.T) ^ (2 * c) := one_le_mul_of_one_le_of_one_le h_step_39069 (one_le_pow₀ h_step_45884)
      nlinarith
    linarith
  have h_step_27369 : aux_sym_9563 ≤ q := by exact_mod_cast h_step_52059
  have h_step_52482 : (1 : ℝ) ≤ M := le_trans (one_le_mul_of_one_le_of_one_le aux_sym_1386 h_step_10907) hM
  haveI : NeZero M := ⟨by intro h; rw [h] at h_step_52482; norm_num at h_step_52482⟩
  have hM1 : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr (NeZero.ne M)
  have h_step_43686 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have h_step_11391 : 1 ≤ aux_sym_9563 := Nat.one_le_iff_ne_zero.mpr (NeZero.ne aux_sym_9563)
  have aux_sym_2506 : w.AuxNs3805 sc M a := (h_step_35481 M le_rfl (Nat.le_mul_of_pos_right M h_step_43686)).some
  have h_step_23924 : w.AuxNs3805 sc (aux_sym_9563 * M) a :=
    (h_step_35481 (aux_sym_9563 * M) (Nat.le_mul_of_pos_left M h_step_11391) (by rw [mul_comm M q]; exact Nat.mul_le_mul_right M h_step_27369)).some
  have h_step_52646 : Real.log ((aux_sym_9563 * M : ℕ) : ℝ) ≤ sc.T / 2 := by
    rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
    have := Real.log_le_log (by positivity) h_step_52059
    linarith
  have hsupp : ∀ j μ, a j μ ≠ 0 → ∃ i ∈ Finset.Ico 0 (0 + g.K), μ ∈ g.aux_sym_2084 i := by
    intro j μ hj
    by_contra hno
    apply hj
    refine ht.2 j μ fun i hi hμ => hno ⟨i, ?_, hμ⟩
    simp [hi]
  have h_step_27655 : (g.K : ℝ) * g.η ≤ 1 := by
    have := Real.add_one_le_exp ((g.K : ℝ) * g.η)
    linarith [h_step_8966.aux_sym_4968]
  have aux_sym_4200 : Real.exp (((g.K : ℕ) : ℝ) * g.η) ≤ ((5 : ℕ) : ℝ) * (1 - 1 / sc.T) := by
    have : 1 / sc.T ≤ 1 / 100 := by gcongr
    have := h_step_8966.aux_sym_4968
    push_cast
    linarith
  have hd := hcd w sc g (aux_lem_11334 (by omega) h_step_8966.aux_sym_7415) (aux_sym_5406.trans h_step_8966.fld_2759) 5 Nat.prime_five
    (by push_cast; linarith) 0 g.K (by simp) (by simpa using aux_sym_4200) a sc.n le_rfl J.aux_sym_3831 J.le_one ht hsupp q'
    (by
      have : sc.T ^ cd ≤ sc.T ^ c := pow_le_pow_right₀ aux_sym_9572 (by omega)
      have h5 : (0 : ℝ) ≤ ((5 : ℕ) : ℝ) ^ sc.n := by positivity
      exact le_trans (mul_le_mul_of_nonneg_left this h5) (by exact_mod_cast hq'))
    ζ' aux_sym_9563 h_step_45970 q
    (by
      have h0 : (0 : ℝ) ≤ aux_sym_9563 * q' := by positivity
      exact le_trans (mul_le_mul_of_nonneg_left (aux_sym_5406.trans hpow2) h0) h_step_48168)
    (by linarith) M
    (by
      have h0 : (0 : ℝ) ≤ q := by positivity
      exact le_trans (mul_le_mul_of_nonneg_left aux_sym_5406 h0) hM)
    h_step_52646 aux_sym_2506 h_step_23924 J X₁ E X' hU
  have h_step_23455 : AuxNs2909 (aux_sym_352 X₁ (aux_sym_352 E X')) := hU
  have hU' : AuxNs2909 (aux_sym_352 (aux_sym_352 X₁ E) X') := aux_sym_1069.aux_lem_17925 h_step_23455 (Equiv.prodAssoc _ _ _).symm
  obtain ⟨aux_sym_514, hX', hind⟩ := aux_sym_3104.mp hU'
  obtain ⟨hX₁, -, h_step_42871⟩ := aux_sym_3104.mp h_step_23455
  have h_step_45997 : AuxNs2909 fun o => X₁ o + ((E o).val : ZMod q) + ((aux_sym_9563 * (X' o).val : ℕ) : ZMod q) := by
    have h := (Indep.aux_sym_4519 hX₁ h_step_42871 fun v : ZMod aux_sym_9563 × ZMod q' =>
      Equiv.addRight (((v.1).val : ZMod q) + ((aux_sym_9563 * v.2.val : ℕ) : ZMod q))).1
    convert h using 2 with o
    simp [aux_sym_352, add_assoc]
  have ha : (J.Y fun o => X₁ o + ((E o).val : ZMod q) + ((aux_sym_9563 * (X' o).val : ℕ) : ZMod q)).aux_sym_181 = 0 := J.mean _ h_step_45997
  have h_step_18399 : (ζ'.Y X').aux_sym_181 = 0 := ζ'.mean _ hX'
  have hfix : aux_sym_34 X' (ζ'.Y X') := ζ'.fix _ hX'
  have h_step_43708 : H (aux_sym_352 X₁ E) ≤ 2 * sc.T := by
    rw [aux_sym_514.H, Fintype.card_prod, ZMod.card, ZMod.card, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
    have := Real.log_le_log (by positivity) h_step_52059
    linarith
  have h_step_9279 : 100 * sc.e * sc.T ≤ 1 / sc.T := by
    have aux_sym_7728 : sc.e ≤ (sc.T ^ c)⁻¹ := h_step_8966.aux_sym_7415.1.1
    have h3 : sc.T ^ 3 ≤ sc.T ^ c := pow_le_pow_right₀ aux_sym_9572 (by omega)
    have h_step_54981 : (sc.T ^ c)⁻¹ ≤ (sc.T ^ 3)⁻¹ := inv_anti₀ (by positivity) h3
    have hee : sc.e * sc.T ≤ (sc.T ^ 3)⁻¹ * sc.T := mul_le_mul_of_nonneg_right (aux_sym_7728.trans h_step_54981) aux_sym_4786.le
    have aux_sym_8526 : (sc.T ^ 3)⁻¹ * sc.T * 100 ≤ 1 / sc.T := by
      rw [show (sc.T ^ 3)⁻¹ * sc.T * 100 = 100 / sc.T ^ 2 by field_simp, div_le_div_iff₀ (by positivity) aux_sym_4786]
      nlinarith
    nlinarith
  have hg : integralNnrealFinsetDef sc.n a a ≤ z := by
    have h1 := le_of_measurable_nnreal_lem_7 (n := sc.n) ht J.le_one J.aux_sym_3831.1
    have h2 : (sc.n : ℝ) * ((g.K : ℝ) * g.η) ≤ z * 1 :=
      mul_le_mul h_step_8966.aux_sym_9024 h_step_27655 (by have := g.fld_2681; positivity) (by linarith [h_step_8966.fld_935])
    linarith
  have h_step_6023 := abs_le.mp (AuxNs1686.AuxNs3805.le_of_nnreal_lem_24 w J h_step_45997)
  have h_step_20110 := abs_le.mp (hζ' X' hX')
  have h_step_50869 : 1 / sc.T ≤ 1 := by rw [div_le_one aux_sym_4786]; exact aux_sym_9572
  have hna : aux_sym_2804 (J.Y fun o => X₁ o + ((E o).val : ZMod q) + ((aux_sym_9563 * (X' o).val : ℕ) : ZMod q)) ≤
      2 * Real.sqrt (2 * sc.T) := sqrt_le_lem_29 (aux_sym_6881 _) (by linarith [h_step_6023.1, h_step_6023.2, h_step_20110.1, h_step_20110.2])
  have hnx : aux_sym_2804 (ζ'.Y X') ≤ 2 * Real.sqrt (2 * sc.T) := sqrt_le_lem_29 (aux_sym_6881 _) (by linarith [h_step_6023.1, h_step_6023.2, h_step_20110.1, h_step_20110.2])
  have hn : |aux_sym_2804 (J.Y fun o => X₁ o + ((E o).val : ZMod q) + ((aux_sym_9563 * (X' o).val : ℕ) : ZMod q)) ^ 2 -
      aux_sym_2804 (ζ'.Y X') ^ 2| ≤ 2 / sc.T := by
    have h_step_44630 : 2 / sc.T = 1 / sc.T + 1 / sc.T := by ring
    rw [abs_le, h_step_44630]; constructor <;> linarith [h_step_6023.1, h_step_6023.2, h_step_20110.1, h_step_20110.2]
  obtain ⟨s, hs⟩ : ∃ s, s = Real.sqrt sc.T := ⟨_, rfl⟩
  have h_step_37202 : 10 ≤ s := by
    rw [hs, show (10 : ℝ) = Real.sqrt (10 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have h_step_53037 : sc.T = s ^ 2 := by rw [hs, Real.sq_sqrt aux_sym_4786.le]
  have hr : Real.sqrt (2 * sc.T) ≤ 3 / 2 * s := by
    have h_step_42300 : 2 * sc.T ≤ (3 / 2 * s) ^ 2 := by
      rw [show (3 / 2 * s) ^ 2 = 9 / 4 * s ^ 2 by ring, ← h_step_53037]
      linarith
    calc Real.sqrt (2 * sc.T) ≤ Real.sqrt ((3 / 2 * s) ^ 2) := Real.sqrt_le_sqrt h_step_42300
      _ = 3 / 2 * s := Real.sqrt_sq (by linarith)
  rw [← hs]
  refine ⟨?_, fun ρ hρ => ?_⟩
  · have h := aux_sym_10207.AuxNs204.AuxNs243.sqrt_le_of_dist_lem w.A aux_sym_514.1 hX'.1 hind.symm ha h_step_18399 hfix h_step_43708 hna hnx hd hn
    exact h.trans (aux_le_lem_4265 h_step_37202 h_step_53037 hr)
  · have h := aux_sym_10207.AuxNs204.AuxNs243.dist_sqrt_le_of_nnreal_lem w.A aux_sym_514.1 hX'.1 hind.symm ha h_step_18399 hfix h_step_43708 hna hnx hd hn hρ
    exact h.trans (aux_le_lem_5875 h_step_37202 h_step_53037 hr)

end aux_sym_10207.MeasureZmodNs61
