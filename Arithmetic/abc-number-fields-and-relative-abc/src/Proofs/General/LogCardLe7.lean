import Proofs.Prime.CoprimeLogCard3
import Proofs.MvPolynomial.MvpolyPrimeNnreal5
import Proofs.MvPolynomial.MvpolyAlgHomPrime10
import Proofs.MvPolynomial.MvpolyZmodPrime3
import Proofs.MvPolynomial.MvpolySubmodulePrime23
import Proofs.WittVector.WittMvpolyRingHom3
import Proofs.WittVector.WittMvpolySubmodule117
import Proofs.WittVector.WittMvpolySubmodule100
import Proofs.MvPolynomial.MvpolySubmodulePrimeEqZero
import Proofs.WittVector.WittMvpolyFinrankLt
import Proofs.WittVector.WittMvpolyLinearMapEq
import Proofs.MvPolynomial.MvpolyFinrankSubmoduleLe
import Proofs.WittVector.WittMvpolyRingHom7
import Proofs.MvPolynomial.MvpolyNnrealFinsetEq5
import Proofs.MvPolynomial.MvpolySubmodulePrimeLe20
import Proofs.General.Nnreal28
import Proofs.MvPolynomial.MvpolySubmodulePrime21
import Proofs.MvPolynomial.MvpolySubmodulePrime20
import Proofs.MvPolynomial.MvpolyLogNnrealDefs4
import Proofs.General.AuxLemmas1307
import Proofs.NumberField.NumberFieldCard4
import Proofs.General.AuxLemmas1303
import Proofs.Measure.MeasurableMeasureZmodEq3
import Proofs.Measure.MeasureZmodPrimeDefs12
import Proofs.Topology.ZmodPrimeTendsto3
import Proofs.Topology.FilterNnrealLt
import Proofs.MvPolynomial.MvpolyPolyAlgHomNeZero6
import Proofs.Finset.FinsetSumEq18
import Proofs.MvPolynomial.MvpolySubmoduleAlgHomMem11
import Proofs.NumberField.NumberFieldMvpolyCoeff
import Proofs.WittVector.WittNumberFieldMvpoly73
import Proofs.NumberField.NumberFieldPolyFinsetLe6
import Proofs.NumberField.NumberFieldMvpolyFinsetLe8
import Proofs.NumberField.NumberFieldPlaceFinrank66
import Proofs.NumberField.NumberFieldMvpolyFinrank131
import Proofs.NumberField.NumberFieldFinrankRingHomLe3
import Proofs.NumberField.NumberFieldPlaceFinrankLe92
import Proofs.NumberField.NumberFieldIdealLogEq3
import Proofs.NumberField.NumberFieldIdealLogEq2
import Proofs.MvPolynomial.Mvpoly43
import Proofs.MvPolynomial.Mvpoly44
import Proofs.WittVector.WittMvpolyAlgHom5
import Proofs.WittVector.WittMvpolyRingHomDefs2
import Proofs.MvPolynomial.MvpolyPrimeAeval
import Proofs.MvPolynomial.MvpolyPrimeFinsetEq8
import Proofs.MvPolynomial.MvpolyAlgHomFinsetEqZero2
import Proofs.MvPolynomial.MvpolySubmodulePrimeLe19
import Proofs.General.NnrealCardLe
import Proofs.Topology.FilterNnrealSumLe3
import Proofs.Finset.ExpLogNnreal5
import Proofs.Topology.PrimeFilterNnrealLe5
import Proofs.Topology.PrimeFilterNnrealLe6
import Proofs.Metric.DistNnrealFinsetLe9
import Proofs.Topology.FilterNnrealFinset
import Proofs.Prime.PrimeLogFinsetLe14
import Proofs.General.AuxLemmas1393
import Proofs.General.AuxLemmas1370
import Proofs.MvPolynomial.Mvpoly46
import Proofs.Measure.MeasureZmodPrimeLe30
import Proofs.Topology.ZmodPrimeFilter16
import Proofs.MvPolynomial.MvpolyPrimeFinset14
import Proofs.General.AuxLeLemmas151

namespace aux_sym_5167.aux_sym_6479
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_10514 aux_sym_10514.AuxNs3032
open aux_sym_10514.AuxNs302 (aux_le_lem_4403 aux_le_lem_6802 aux_le_lem_4229)

section
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s a k : ℕ}

theorem card_le_lem_218 (hι : Fintype.card ι ≤ a) (hκ : Fintype.card κ ≤ a) (hφ : Fintype.card φ ≤ a)
    (ha : 1 ≤ a) :
    Fintype.card (aux_sym_6157 ι κ φ s) ≤ (2 * s + 3) * a := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  nlinarith [Nat.mul_le_mul_left s hφ, Nat.mul_le_mul_left s hι]

theorem card_le_lem_84 (hι : Fintype.card ι ≤ a) (hκ : Fintype.card κ ≤ a) (hφ : Fintype.card φ ≤ a)
    (ha : 1 ≤ a)
    (hn : 0 < n) : Fintype.card (aux_sym_384 (aux_sym_2524 ι κ φ n s)) ≤ (2 * s + 3) * a * n := by
  have dep : ∀ l, aux_sym_2524 ι κ φ n s l ≤ n := fun l => by unfold aux_sym_2524; split <;> omega
  have h := Fintype.card_le_of_injective
    (fun v : aux_sym_384 (aux_sym_2524 ι κ φ n s) => (v.1.1, (⟨v.1.2, lt_of_lt_of_le v.2 (dep _)⟩ : Fin n))) (by
      rintro ⟨⟨l, i⟩, hi⟩ ⟨⟨l', j⟩, hj⟩ h
      simp only [Prod.mk.injEq, Fin.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl)
  rw [Fintype.card_prod, Fintype.card_fin] at h
  exact h.trans (Nat.mul_le_mul_right n (card_le_lem_218 hι hκ hφ ha))
end

theorem aux_le_lem_9152 {k s d n : ℕ} (hk : 1 ≤ k) (hd : d ≤ k) (hn : n ≤ k) :
    aux_sym_9444.aux_sym_9927 d n (aux_sym_3479 k s) ≤ (2 * k + 2) ^ (n + (4 * s + 15) * n) := by
  have h₁ : (n - 1).factorial ≤ (2 * k + 2) ^ n :=
    (Nat.factorial_le_pow _).trans ((Nat.pow_le_pow_left (by omega) _).trans
        (Nat.pow_le_pow_right (by omega) (by omega)))
  have h₂ : n * d * aux_sym_3479 k s ≤ (2 * k + 2) ^ (4 * s + 14) := by
    rw [aux_eq_lem_9054 k s hk]
    calc _ ≤ (2 * k + 2) * (2 * k + 2) * ((2 * k + 2) * (2 * k + 2) ^ (4 * s + 11)) :=
          Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega))
              (Nat.mul_le_mul (by omega) (aux_le_lem_6802 hk le_rfl))
      _ = _ := by rw [← pow_succ', mul_assoc, ← pow_succ', ← pow_succ']
  have h₃ : 2 * n * d * aux_sym_3479 k s + 1 ≤ (2 * k + 2) ^ (4 * s + 15) := by
    have h1 : 1 ≤ (2 * k + 2) ^ (4 * s + 14) := Nat.one_le_pow _ _ (by omega)
    have h4 := Nat.mul_le_mul_right ((2 * k + 2) ^ (4 * s + 14)) (show 4 ≤ 2 * k + 2 by omega)
    rw [mul_assoc 2 n, mul_assoc 2, show 4 * s + 15 = 4 * s + 14 + 1 from rfl, pow_succ']
    omega
  rw [pow_add, pow_mul]
  exact Nat.mul_le_mul h₁ (Nat.pow_le_pow_left h₃ _)

theorem aux_le_lem_9811 {k s d n a : ℕ} (hk : 1 ≤ k) (hd : d ≤ a) :
    aux_sym_9892 d n k s ≤ (2 * k + 2) ^ ((4 * s + 14) * 3 ^ (n * a)) := by
  have h₁ : aux_sym_9892 d n k s ≤ auxDef_10321 (n * a) (aux_sym_3479 k s) :=
      aux_sym_3181.1 (n * d) (n * a) _ _ (Nat.mul_le_mul_left n hd) le_rfl
  have h₂ : 8 * aux_sym_3479 k s + 8 ≤ (2 * k + 2) ^ (4 * s + 14) := by
    have hX := Nat.mul_le_mul_left k (aux_le_lem_6802 (s := s) hk le_rfl)
    have h1 : 1 ≤ (2 * k + 2) ^ (4 * s + 11) := Nat.one_le_pow _ _ (by omega)
    have h3 : 8 * k + 8 ≤ (2 * k + 2) ^ 3 := by
      have : (2 * k + 2) ^ 3 = 8 * k + 8 + (8 * k ^ 3 + 24 * k ^ 2 + 16 * k) := by ring
      omega
    rw [aux_eq_lem_9054 k s hk, show 4 * s + 14 = 3 + (4 * s + 11) by ring, pow_add]
    refine le_trans ?_ (Nat.mul_le_mul_right _ h3)
    rw [add_mul, mul_assoc 8 k]
    omega
  rw [pow_mul]
  exact (h₁.trans (aux_sym_3181.2 _ _)).trans (Nat.pow_le_pow_left h₂ _)

theorem log_le_lem_427 {a k s d n : ℕ} (hk : 1 ≤ k) (hs : s ≤ k) (hd : d ≤ a) :
    Real.log ((aux_sym_9892 d n k s + 2) * (k + 1)) ≤ (((2 * k + 2) ^ (n * a + 4) : ℕ) : ℝ) := by
  have hg := aux_le_lem_9811 (s := s) (n := n) hk hd
  have hG : (4 * s + 14) * 3 ^ (n * a) + 2 ≤ (2 * k + 2) ^ (n * a + 3) := by
    have h1 : 1 ≤ 3 ^ (n * a) := Nat.one_le_pow _ _ (by norm_num)
    have h3 : 4 * s + 16 ≤ (2 * k + 2) ^ 3 := by
      have : (2 * k + 2) ^ 3 = 24 * k + 8 + (8 * k ^ 3 + 24 * k ^ 2) := by ring
      omega
    calc _ ≤ 3 ^ (n * a) * (4 * s + 16) := by nlinarith
      _ ≤ (2 * k + 2) ^ (n * a) * (2 * k + 2) ^ 3 :=
          Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) h3
      _ = _ := (pow_add _ _ _).symm
  generalize (4 * s + 14) * 3 ^ (n * a) = G at hg hG
  have h₁ : (aux_sym_9892 d n k s + 2) * (k + 1) ≤ (2 * k + 2) ^ (G + 2) := by
    have h1 : 1 ≤ (2 * k + 2) ^ G := Nat.one_le_pow _ _ (by omega)
    have h4 := Nat.mul_le_mul_left ((2 * k + 2) ^ G) (show 4 ≤ 2 * k + 2 by omega)
    rw [pow_succ, pow_succ]
    exact Nat.mul_le_mul (by omega) (by omega)
  have h₂ : ((aux_sym_9892 d n k s : ℝ) + 2) * (k + 1) ≤ ((2 * k + 2 : ℕ) : ℝ) ^ (G + 2) := by
    exact_mod_cast h₁
  have h₃ : Real.log ((2 * k + 2 : ℕ) : ℝ) ≤ ((2 * k + 2 : ℕ) : ℝ) :=
      Real.log_le_self (Nat.cast_nonneg _)
  refine (Real.log_le_log (by positivity) h₂).trans ?_
  rw [Real.log_pow, show n * a + 4 = n * a + 3 + 1 from rfl, pow_succ, Nat.cast_mul]
  exact mul_le_mul (Nat.cast_le.2 hG) h₃ (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)

theorem of_card_lem_35 [AuxNs32] {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s a k E : ℕ}
    (hι : Fintype.card ι ≤ a) (hκ : Fintype.card κ ≤ a) (hφ : Fintype.card φ ≤ a) (ha : 1 ≤ a)
    (hak : a ≤ k)
    (aux_sym_1930 : 0 < n) (hn : n ≤ k) (hs : s ≤ k) (hR : AuxNs32.sz k = (2 * k + 2) ^ E)
    (hE : (4 * s + 14) * ((2 * s + 3) * a * n) + 10 * (s + 2) ≤ E)
    (h_step_51285 : aux_sym_389 ι n s k ≤ aux_sym_9444.aux_sym_9927 (Fintype.card ι) n (aux_sym_3479 k s)) :
        AuxNs6177 ι κ φ n s k := by
  have hk : 1 ≤ k := ha.trans hak
  have q := aux_le_lem_4403 k
  have hX := aux_le_lem_6802 (s := s) hk le_rfl
  have hg := h_step_51285.trans (aux_le_lem_9152 hk (hι.trans hak) hn)
  have hw : s + ((n + (4 * s + 15) * n + 1) * a + 2) + n * a + 18 + 4 * s ≤ E := by
    have h₁ : a ≤ n * a := Nat.le_mul_of_pos_left a aux_sym_1930
    have h₂ : (4 * s + 14) * ((2 * s + 3) * a * n) = (n + (4 * s + 15) * n) * a + 2 * (n * a) +
      (8 * s ^ 2 + 36 * s + 24) * (n * a) := by ring
    rw [add_mul _ 1]
    omega
  have he : 4 * (s + 1) + (4 * s + 11) + (4 * s + 11 + 1) * ((2 * s + 3) * a * n) < E := by
    have := Nat.mul_le_mul_right ((2 * s + 3) * a * n) (show 4 * s + 11 + 1 ≤ 4 * s + 14 by omega)
    omega
  clear hE h_step_51285
  generalize n + (4 * s + 15) * n = G at hg hw
  have h_step_16401 : G + 1 ≤ (G + 1) * a := Nat.le_mul_of_pos_right _ ha
  have up : ∀ {e : ℕ}, e ≤ E → (2 * k + 2) ^ e ≤ AuxNs32.sz k := fun h =>
    hR ▸ Nat.pow_le_pow_right (by omega) h
  have one : ∀ e : ℕ, 1 ≤ (2 * k + 2) ^ e := fun e => Nat.one_le_pow _ _ (by omega)
  have four : ∀ e : ℕ, 4 * (2 * k + 2) ^ e ≤ (2 * k + 2) ^ (e + 1) := fun e => by
    rw [pow_succ']
    exact Nat.mul_le_mul_right _ (by omega)
  have hg1 : aux_sym_389 ι n s k + 1 ≤ (2 * k + 2) ^ (G + 1) := by
    have := four G
    have := one G
    omega
  have h_step_24650 : (0 : ℝ) < ((960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) : ℕ) : ℝ) :=
    Nat.cast_pos.2 (lt_of_lt_of_le two_pos (aux_le_lem_2225 k s hk))
  have h_step_15949 := (Nat.mul_le_mul_left 4 hX).trans (four _)
  refine ⟨hs, aux_lt_lem_1145 k s hk, ?_, ?_, ?_, ?_, ?_⟩
  · have hB : (1 : ℝ) < ((2 * k + 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 < 2 * k + 2 by omega)
    have hB0 : (0 : ℝ) < ((2 * k + 2 : ℕ) : ℝ) := one_pos.trans hB
    have hθ : 1 / ((2 * k + 2 : ℕ) : ℝ) ^ (4 * s + 11 + 1) ≤ auxDef_12410 k s / 2 := by
      rw [aux_eq_lem_6606 k s hk, div_div]
      refine one_div_le_one_div_of_le (mul_pos h_step_24650 two_pos) ?_
      have h4 : (4 : ℝ) * ((960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) : ℕ) : ℝ) ≤
          ((2 * k + 2 : ℕ) : ℝ) ^ (4 * s + 11 + 1) := by exact_mod_cast h_step_15949
      linarith
    have hc := Nat.mul_le_mul_left (4 * s + 11 + 1) (card_le_lem_84 (s := s) hι hκ hφ ha aux_sym_1930)
    refine lt_of_lt_of_le ?_ (pow_le_pow_left₀ (by positivity) hθ _)
    rw [hR, Nat.cast_pow, div_pow, one_pow, ← pow_mul,
        div_lt_div_iff₀ (pow_pos hB0 _) (pow_pos hB0 _), one_mul]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right (aux_le_lem_4229 hk le_rfl) (pow_pos hB0 _).le) ?_
    rw [← pow_add]
    exact pow_lt_pow_right₀ hB (by omega)
  · rw [aux_eq_lem_6606 k s hk, div_mul_eq_mul_div, one_mul, le_div_iff₀ h_step_24650]
    have h3 : 3 * (960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1)) ≤ AuxNs32.sz k :=
      (Nat.mul_le_mul_right _ (by norm_num)).trans (h_step_15949.trans (up (by omega)))
    exact_mod_cast h3
  · exact lt_of_lt_of_le (by omega) (hg1.trans (up (by omega)))
  · have h_step_53081 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have aux_sym_5417 := log_le_lem_427           (n := n) hk hs hι
    have heq : aux_sym_2158 k / k * (AuxNs32.sz k : ℝ) = (AuxNs32.sz k : ℝ) / (12 * (k : ℝ) ^ 3) := by
      unfold aux_sym_2158; field_simp
    have h₁ : (k + 1) * (2 * k + 2)   ^ (n * a + 4) ≤ (2 * k + 2) ^ (n * a + 4 + 1) := by
      rw [pow_succ' _ (n * a + 4)]
      exact Nat.mul_le_mul_right _    (by omega)
    have h₂ : ((k + 1) * (2 * k +     2) ^ (n * a + 4) + 2) * (12 * k ^ 3) ≤ AuxNs32.sz k := by
      have h4 := four (n * a + 4 +    1)
      have h1 := one (n * a + 4 +     1)
      refine le_trans ?_ (up (e :=    n * a + 4 + 1 + 1 + 4) (by omega))
      rw [pow_add _ (n * a + 4 + 1    + 1)]
      exact Nat.mul_le_mul (by omega) (by omega)
    have h₃ : (((k : ℝ) + 1) * (((2   * k + 2) ^ (n * a + 4) : ℕ) : ℝ) + 2) * (12 * (k : ℝ) ^ 3) ≤
        AuxNs32.sz k := by
      exact_mod_cast h₂
    rw [heq, le_div_iff₀ (by positivity)]
    refine le_trans ?_ h₃
    gcongr
  · have h₁ : (k + 2) ^ s ≤ (2 * k + 2) ^ s := Nat.pow_le_pow_left (by omega) _
    have h₂ : (aux_sym_389 ι n s k + 1) ^ Fintype.card ι ≤ (2 * k + 2) ^ ((G + 1) * a) := by
      rw [pow_mul]
      exact (Nat.pow_le_pow_left hg1 _).trans (Nat.pow_le_pow_right (one _) hι)
    have h₃ := four ((G + 1) * a)
    have h₄ := four ((G + 1) * a + 1)
    have h₅ := one ((G + 1) * a)
    refine le_trans ?_ (up (e := s + ((G + 1) * a + 2)) (by omega))
    rw [pow_add _ s]
    exact Nat.mul_le_mul h₁ (le_trans (by omega) h₄)

@[reducible] def auxDef_6303 (a s n : ℕ) : AuxNs32 where
  sz := auxDef_11267 a s n
  aux_sym_7269 k := by
    have h : (2 * k + 2) ^ 8 ≤ auxDef_11267 a s n k := Nat.pow_le_pow_right (by omega) (by omega)
    have h₁ : (2 * k) ^ 3 ≤ (2 * k + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have h₂ : 2 ^ 3 ≤ (2 * k + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have h₃ : 2 ^ 5 ≤ (2 * k + 2) ^ 5 := Nat.pow_le_pow_left (by omega) 5
    have h₄ : (2 * k + 2) ^ 3 * 2 ^ 5 ≤ (2 * k + 2) ^ 8 :=
        (Nat.mul_le_mul_left _ h₃).trans_eq (by ring)
    rw [mul_pow] at h₁
    omega
  aux_sym_7090 d n M := min (aux_sym_9444.aux_sym_9927 d n M) (aux_sym_5025 d n M)
  aux_sym_6022 _ _ _ := min_le_right _ _

end aux_sym_5167.aux_sym_6479
