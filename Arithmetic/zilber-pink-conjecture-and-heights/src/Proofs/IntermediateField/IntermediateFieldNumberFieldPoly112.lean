import Mathlib
import Proofs.Weierstrass.WeierstrassNumberFieldPoly
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceEq14
import Proofs.MvPolynomial.MvpolyPolyIdeal13
import Proofs.Derivation.DerivationMvpolyMatrix46
import Proofs.MvPolynomial.MvpolyLinIndepIdeal
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly49

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_2662.AuxNs5951.IntermediateFieldNumberFieldNs26

open aux_sym_2662 aux_sym_2662.AuxNs5951

noncomputable section

theorem aux_lem_8340 : aux_sym_2662.AuxNs5951.auxDef_4154 := by
  intro k θ Q hQ
  have h_step_18664 : (0 : ℝ) < Q := by exact_mod_cast hQ
  let f : ℕ → (Fin k → ℤ) := fun u j => ⌊Int.fract ((u : ℝ) * θ j) * (Q : ℝ)⌋
  let s : Finset ℕ := Finset.range (Q ^ k + 1)
  let t : Finset (Fin k → ℤ) := Fintype.piFinset fun _ => Finset.Ico (0 : ℤ) (Q : ℤ)
  have ht : t.card = Q ^ k := by simp [t, Fintype.card_piFinset, Int.card_Ico]
  have hmaps : ∀ u ∈ s, f u ∈ t := by
    intro u _
    simp only [t, f, Fintype.mem_piFinset, Finset.mem_Ico]
    intro j
    refine ⟨Int.floor_nonneg.mpr (mul_nonneg (Int.fract_nonneg _) h_step_18664.le), ?_⟩
    rw [Int.floor_lt]
    push_cast
    calc Int.fract ((u : ℝ) * θ j) * (Q : ℝ) < 1 * (Q : ℝ) :=
          mul_lt_mul_of_pos_right (Int.fract_lt_one _) h_step_18664
      _ = (Q : ℝ) := one_mul _
  have hc : t.card < s.card := by rw [ht, Finset.card_range]; omega
  obtain ⟨u1, hu1, aux_sym_8753, hu2, aux_sym_8036, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hc hmaps
  have key : ∀ v w : ℕ, v ∈ s → w ∈ s → v < w → f v = f w →
      ∃ (u : ℕ) (b : Fin k → ℤ), 1 ≤ u ∧ u ≤ Q ^ k ∧
        ∀ j : Fin k, |(u : ℝ) * θ j - (b j : ℝ)| < 1 / (Q : ℝ) := by
    intro v w aux_sym_6589 hw hvw hf
    refine ⟨w - v, fun j => ⌊(w : ℝ) * θ j⌋ - ⌊(v : ℝ) * θ j⌋, by omega, ?_, ?_⟩
    · simp only [s, Finset.mem_range] at aux_sym_6589 hw; omega
    · intro j
      have h1 : ⌊Int.fract ((v : ℝ) * θ j) * (Q : ℝ)⌋ = ⌊Int.fract ((w : ℝ) * θ j) * (Q : ℝ)⌋ :=
        congrFun hf j
      have h2 := Int.abs_sub_lt_one_of_floor_eq_floor h1
      have h3 : |Int.fract ((v : ℝ) * θ j) * (Q : ℝ) - Int.fract ((w : ℝ) * θ j) * (Q : ℝ)| =
          |Int.fract ((w : ℝ) * θ j) - Int.fract ((v : ℝ) * θ j)| * (Q : ℝ) := by
        rw [← sub_mul, abs_mul, abs_of_pos h_step_18664, abs_sub_comm]
      have e : ((w - v : ℕ) : ℝ) * θ j - (((⌊(w : ℝ) * θ j⌋ - ⌊(v : ℝ) * θ j⌋ : ℤ)) : ℝ) =
          Int.fract ((w : ℝ) * θ j) - Int.fract ((v : ℝ) * θ j) := by
        rw [Nat.cast_sub hvw.le]; push_cast; unfold Int.fract; ring
      rw [e, lt_div_iff₀ h_step_18664]
      linarith
  rcases Nat.lt_or_gt_of_ne aux_sym_8036 with h | h
  · exact key u1 aux_sym_8753 hu1 hu2 h heq
  · exact key aux_sym_8753 u1 hu2 hu1 h heq.symm

theorem eq_of_complex_lem_211 {n k : ℕ} (P : Fin n ⊕ Fin k → ℂ) (hP : ∀ j, P (Sum.inr j) ≠ 0) (s t : ℤ)
    (a a' : Fin k → ℤ) :
    aux_sym_8126 (fun l => s * a l + t * a' l) P = aux_sym_8126 a P ^ s * aux_sym_8126 a' P ^ t := by
  unfold aux_sym_8126
  rw [← Finset.prod_zpow, ← Finset.prod_zpow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [zpow_add₀ (hP j), mul_comm s, mul_comm t, zpow_mul, zpow_mul]

theorem ne_zero_of_lin_indep_lem_6 {k : ℕ} (a a' : Fin k → ℤ) (hind : LinearIndependent ℤ ![a, a']) :
    ∃ i i' : Fin k, auxDef_12743 a a' i i' ≠ 0 := by
  by_contra hcon
  push_neg at hcon
  have ha0 : a ≠ 0 := by simpa using hind.ne_zero 0
  obtain ⟨i, hi⟩ := Function.ne_iff.mp ha0
  have hrel : a' i • a + (-(a i)) • a' = 0 := by
    funext l
    have := hcon i l
    unfold auxDef_12743 at this
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    linear_combination -this
  have := (LinearIndependent.pair_iff.mp hind) (a' i) (-(a i)) hrel
  exact hi (by simpa using this.2)

theorem aux_lem_9326 : aux_sym_2662.AuxNs5951.linIndepComplexDef_6 := by
  intro n k P a a' hP hind ha ha'
  obtain ⟨i0, h_step_39199, aux_sym_8999⟩ := ne_zero_of_lin_indep_lem_6 a a' hind
  obtain ⟨⟨j, j'⟩, -, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin k × Fin k))
    (fun p => |auxDef_12743 a a' p.1 p.2|) ⟨(i0, h_step_39199), Finset.mem_univ _⟩
  have h_step_5434 : ∀ l l' : Fin k, |auxDef_12743 a a' l l'| ≤ |auxDef_12743 a a' j j'| :=
    fun l l' => hmax (l, l') (Finset.mem_univ _)
  have hM : auxDef_12743 a a' j j' ≠ 0 := by
    intro h0
    have := h_step_5434 i0 h_step_39199
    rw [h0, abs_zero] at this
    exact aux_sym_8999 (abs_nonpos_iff.mp this)
  have h_step_34372 : j ≠ j' := by
    rintro rfl
    apply hM
    unfold auxDef_12743; ring
  refine ⟨j, j', fun l => a' j' * a l + (-(a j')) * a' l, fun l => a j * a' l + (-(a' j)) * a l,
    h_step_34372, hM, h_step_5434, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold auxDef_12743; ring
  · ring
  · ring
  · unfold auxDef_12743; ring
  · intro l
    have e : a' j' * a l + (-(a j')) * a' l = auxDef_12743 a a' l j' := by unfold auxDef_12743; ring
    show |a' j' * a l + (-(a j')) * a' l| ≤ _
    rw [e]; exact h_step_5434 l j'
  · intro l
    have e : a j * a' l + (-(a' j)) * a l = auxDef_12743 a a' j l := by unfold auxDef_12743; ring
    show |a j * a' l + (-(a' j)) * a l| ≤ _
    rw [e]; exact h_step_5434 j l
  · rw [eq_of_complex_lem_211 P hP, ha, ha', one_zpow, one_zpow, one_mul]
  · rw [eq_of_complex_lem_211 P hP, ha, ha', one_zpow, one_zpow, one_mul]

theorem aux_le_lem_3271 {F : Type*} [Field F] [CharZero F] (t : F) : 0 ≤ aux_sym_8266.aux_decl_372 t := by
  unfold aux_sym_8266.aux_decl_372 NumberField.absLogHeight₁
  apply Real.log_nonneg
  unfold NumberField.absMulHeight₁
  split_ifs with h
  · have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {t}) :=
      IntermediateField.adjoin.finiteDimensional h
    have : NumberField (IntermediateField.adjoin ℚ {t}) := {}
    exact Real.one_le_rpow (Height.one_le_mulHeight₁ _) (by positivity)
  · exact le_refl _

theorem le_of_complex_lem_88 {n k : ℕ} (P : Fin n ⊕ Fin k → ℂ) (hP0 : ∀ j, P (Sum.inr j) ≠ 0)
    (halg : ∀ j, IsAlgebraic ℚ (P (Sum.inr j))) (b e : Fin k → ℤ) (m : ℕ)
    (hm : aux_sym_8126 b P ^ m = aux_sym_8126 e P) :
    (m : ℝ) * aux_sym_8266.aux_decl_372 (aux_sym_8126 b P) ≤ ∑ j, |(e j : ℝ)| * aux_sym_8266.aux_decl_372 (P (Sum.inr j)) := by
  classical
  let K : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (Set.range fun j => P (Sum.inr j))
  have hS : ∀ z ∈ Set.range (fun j => P (Sum.inr j)), IsIntegral ℚ z := by
    rintro _ ⟨j, rfl⟩; exact (halg j).isIntegral
  haveI : FiniteDimensional ℚ K := IntermediateField.finiteDimensional_adjoin hS
  haveI : NumberField K := {}
  let x : Fin k → K := fun j => ⟨P (Sum.inr j), IntermediateField.subset_adjoin ℚ _ ⟨j, rfl⟩⟩
  have hx : ∀ j, algebraMap K ℂ (x j) = P (Sum.inr j) := fun j => rfl
  have h_step_49800 : ∀ c : Fin k → ℤ, aux_sym_8126 c P = algebraMap K ℂ (∏ j, x j ^ c j) := by
    intro c; unfold aux_sym_8126; rw [map_prod]; simp only [map_zpow₀, hx]
  have h_step_42392 : ∀ z : K, aux_sym_8266.aux_decl_372 (algebraMap K ℂ z) = aux_sym_8266.aux_decl_372 z :=
    fun z => aux_sym_8266.G.ring_hom_eq_lem_32 K ℂ (algebraMap K ℂ) z
  have hb1 : ∀ z : K, Height.logHeight₁ z = (Module.finrank ℚ K : ℝ) * aux_sym_8266.aux_decl_372 z :=
    aux_sym_8266.G.number_field_finrank_eq_lem K
  have hD : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := by
    have := Module.finrank_pos (R := ℚ) (M := K); exact_mod_cast this
  have aux_sym_5406 : (∏ j, x j ^ b j) ^ m = ∏ j, x j ^ e j := by
    apply (algebraMap K ℂ).injective
    rw [map_pow, ← h_step_49800, ← h_step_49800, hm]
  have hL : (m : ℝ) * Height.logHeight₁ (∏ j, x j ^ b j) ≤
      ∑ j, |(e j : ℝ)| * Height.logHeight₁ (x j) := by
    rw [← Height.logHeight₁_pow, aux_sym_5406]
    refine le_trans (Height.logHeight₁_prod_le _ _) (le_of_eq ?_)
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Height.logHeight₁_zpow, Nat.cast_natAbs, Int.cast_abs]
  rw [hb1] at hL
  simp only [hb1] at hL
  rw [h_step_49800 b, h_step_42392]
  have hxj : ∀ j, aux_sym_8266.aux_decl_372 (P (Sum.inr j)) = aux_sym_8266.aux_decl_372 (x j) := fun j => by rw [← hx j, h_step_42392]
  simp only [hxj]
  have e1 : (m : ℝ) * ((Module.finrank ℚ K : ℝ) * aux_sym_8266.aux_decl_372 (∏ j, x j ^ b j)) =
      (Module.finrank ℚ K : ℝ) * ((m : ℝ) * aux_sym_8266.aux_decl_372 (∏ j, x j ^ b j)) := by ring
  have e2 : ∑ j, |(e j : ℝ)| * ((Module.finrank ℚ K : ℝ) * aux_sym_8266.aux_decl_372 (x j)) =
      (Module.finrank ℚ K : ℝ) * ∑ j, |(e j : ℝ)| * aux_sym_8266.aux_decl_372 (x j) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_; ring
  rw [e1, e2] at hL
  exact le_of_mul_le_mul_left hL hD

theorem aux_lem_13847 : aux_sym_2662.AuxNs5951.aux_decl_919 := by
  intro h_step_16385 n k P a H Q hP0 h_step_23070 h_step_31056 ha0 aux_sym_4153 hQ
  classical
  have h_step_18664 : (0 : ℝ) < Q := by exact_mod_cast hQ
  have h_step_8187 : 1 / (Q : ℝ) ≤ 1 := by rw [div_le_one h_step_18664]; exact_mod_cast hQ
  obtain ⟨i0, aux_sym_8999⟩ := Function.ne_iff.mp ha0
  have hA1 : 1 ≤ finsetDef_313 a := le_trans (Int.natAbs_pos.mpr aux_sym_8999) (aux_le_lem_6999 a i0)
  have h_step_51935 : (0 : ℝ) < (finsetDef_313 a : ℝ) := by exact_mod_cast hA1
  have h_step_25992 : ∀ j, |(a j : ℝ)| ≤ (finsetDef_313 a : ℝ) := by
    intro j
    have h := aux_le_lem_6999 a j
    have h' : ((a j).natAbs : ℝ) ≤ (finsetDef_313 a : ℝ) := by exact_mod_cast h
    rwa [Nat.cast_natAbs, Int.cast_abs] at h'
  obtain ⟨aux_sym_9735, -, hjm⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin k))
    ⟨i0, Finset.mem_univ _⟩ (fun j => (a j).natAbs)
  obtain ⟨u, b, hu1, h_step_31892, hb⟩ := h_step_16385 k (fun j => (a j : ℝ) / (finsetDef_313 a : ℝ)) Q hQ
  have h_step_46587 : (1 : ℝ) ≤ u := by exact_mod_cast hu1
  have hbz : ∀ j, a j = 0 → b j = 0 := by
    intro j hj
    have h := hb j
    simp only [hj, Int.cast_zero, zero_div, mul_zero, zero_sub, abs_neg] at h
    have h' : |(b j : ℝ)| < 1 := lt_of_lt_of_le h h_step_8187
    have h'' : |b j| < 1 := by exact_mod_cast h'
    exact Int.abs_lt_one_iff.mp h''
  have h_step_42712 : ∀ j, (a j).natAbs = finsetDef_313 a → b j ≠ 0 := by
    intro j hj aux_sym_989
    have h := hb j
    rw [aux_sym_989, Int.cast_zero, sub_zero, abs_mul, abs_div, abs_of_pos h_step_51935] at h
    have h2 : |(a j : ℝ)| = (finsetDef_313 a : ℝ) := by
      rw [← Int.cast_abs, ← Nat.cast_natAbs, hj]
    rw [h2, div_self h_step_51935.ne', mul_one, abs_of_pos (by linarith)] at h
    linarith
  refine ⟨b, ?_, ?_, hbz, h_step_42712, ?_⟩
  · intro h0
    have hsup : finsetDef_313 a = (a aux_sym_9735).natAbs := hjm
    exact h_step_42712 aux_sym_9735 hsup.symm (by rw [h0]; rfl)
  · intro j
    have h := hb j
    have hx : |(u : ℝ) * ((a j : ℝ) / (finsetDef_313 a : ℝ))| ≤ (u : ℝ) := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ u), abs_div, abs_of_pos h_step_51935]
      calc (u : ℝ) * (|(a j : ℝ)| / (finsetDef_313 a : ℝ)) ≤ (u : ℝ) * 1 := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            rw [div_le_one h_step_51935]; exact h_step_25992 j
        _ = u := mul_one _
    have hr : |(b j : ℝ)| < ((Q : ℝ) ^ k) + 1 := by
      have h_step_33829 : (u : ℝ) ≤ (Q : ℝ) ^ k := by exact_mod_cast h_step_31892
      have := abs_sub_abs_le_abs_sub ((u : ℝ) * ((a j : ℝ) / (finsetDef_313 a : ℝ))) (b j : ℝ)
      rw [abs_sub_comm] at this
      have h3 := abs_sub_abs_le_abs_sub (b j : ℝ) ((u : ℝ) * ((a j : ℝ) / (finsetDef_313 a : ℝ)))
      rw [abs_sub_comm] at h3
      linarith
    have hr' : |b j| < (Q : ℤ) ^ k + 1 := by exact_mod_cast hr
    exact Int.lt_add_one_iff.mp hr'
  · let e : Fin k → ℤ := fun l => (finsetDef_313 a : ℤ) * b l + (-(u : ℤ)) * a l
    have hm : aux_sym_8126 b P ^ (finsetDef_313 a) = aux_sym_8126 e P := by
      rw [eq_of_complex_lem_211 P hP0, aux_sym_4153, one_zpow, mul_one, zpow_natCast]
    have hle := le_of_complex_lem_88 P hP0 h_step_23070 b e (finsetDef_313 a) hm
    have he : ∀ j, |(e j : ℝ)| ≤ (finsetDef_313 a : ℝ) / (Q : ℝ) := by
      intro j
      have h := hb j
      have e1 : (e j : ℝ) = -((finsetDef_313 a : ℝ) * ((u : ℝ) * ((a j : ℝ) / (finsetDef_313 a : ℝ)) - (b j : ℝ))) := by
        simp only [e]; push_cast; field_simp; ring
      rw [e1, abs_neg, abs_mul, abs_of_pos h_step_51935]
      have : (finsetDef_313 a : ℝ) * |(u : ℝ) * ((a j : ℝ) / (finsetDef_313 a : ℝ)) - (b j : ℝ)| <
          (finsetDef_313 a : ℝ) * (1 / (Q : ℝ)) := mul_lt_mul_of_pos_left h h_step_51935
      rw [mul_one_div] at this
      exact this.le
    have hsum : ∑ j, |(e j : ℝ)| * aux_sym_8266.aux_decl_372 (P (Sum.inr j)) ≤
        ∑ _j : Fin k, (finsetDef_313 a : ℝ) / (Q : ℝ) * H := by
      refine Finset.sum_le_sum fun j _ => ?_
      exact mul_le_mul (he j) (h_step_31056 j) (aux_le_lem_3271 _) (by positivity)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    rw [le_div_iff₀ h_step_18664]
    have aux_sym_10106 : (finsetDef_313 a : ℝ) * (aux_sym_8266.aux_decl_372 (aux_sym_8126 b P) * (Q : ℝ)) ≤ (finsetDef_313 a : ℝ) * ((k : ℝ) * H) := by
      calc (finsetDef_313 a : ℝ) * (aux_sym_8266.aux_decl_372 (aux_sym_8126 b P) * (Q : ℝ))
          = ((finsetDef_313 a : ℝ) * aux_sym_8266.aux_decl_372 (aux_sym_8126 b P)) * (Q : ℝ) := by ring
        _ ≤ ((k : ℝ) * ((finsetDef_313 a : ℝ) / (Q : ℝ) * H)) * (Q : ℝ) :=
            mul_le_mul_of_nonneg_right (le_trans hle hsum) h_step_18664.le
        _ = (finsetDef_313 a : ℝ) * ((k : ℝ) * H) := by field_simp
    exact le_of_mul_le_mul_left aux_sym_10106 h_step_51935

theorem aux_lem_31815 : aux_sym_2662.AuxNs5951.complexDef_213 := aux_lem_13847 aux_lem_8340

theorem aux_lem_9006 (h1 : aux_sym_2662.AuxNs5951.AuxNs382) (h2 : aux_sym_2662.AuxNs5951.AuxNs459) : aux_sym_2662.AuxNs5951.complexDef_427 := by
  intro n k P a H Q d F h_step_55963 h_step_34781 h_step_50015 hP0 h_step_31056 ha0 aux_sym_4153 hQ h_step_8207
  classical
  have hint : ∀ z : ℂ, z ∈ F → IsIntegral ℚ z := fun z hz =>
    (IntermediateField.isIntegral_iff (x := (⟨z, hz⟩ : F))).mp (IsIntegral.of_finite ℚ _)
  have halg : ∀ j, IsAlgebraic ℚ (P (Sum.inr j)) := fun j => (hint _ (h_step_50015 j)).isAlgebraic
  obtain ⟨b, aux_sym_989, h_step_53993, hbz, h_step_42712, h_step_29025⟩ := aux_lem_31815 n k P a H Q hP0 halg h_step_31056 ha0 aux_sym_4153 hQ
  have h_step_18664 : (0 : ℝ) < Q := by exact_mod_cast hQ
  have h_step_51429 : aux_sym_8126 b P ∈ F := by
    unfold aux_sym_8126
    exact prod_mem fun j _ => zpow_mem (h_step_50015 j) (b j)
  have hα0 : aux_sym_8126 b P ≠ 0 := by
    unfold aux_sym_8126
    exact Finset.prod_ne_zero_iff.mpr fun j _ => zpow_ne_zero _ (hP0 j)
  have aux_sym_8921 : (minpoly ℚ (aux_sym_8126 b P)).natDegree ≤ d := by
    have e : minpoly ℚ (aux_sym_8126 b P) = minpoly ℚ (⟨aux_sym_8126 b P, h_step_51429⟩ : F) :=
      minpoly.algebraMap_eq (algebraMap F ℂ).injective (⟨aux_sym_8126 b P, h_step_51429⟩ : F)
    rw [e]
    exact le_trans (minpoly.natDegree_le _) h_step_34781
  have h_step_40436 : 1 ≤ (minpoly ℚ (aux_sym_8126 b P)).natDegree := minpoly.natDegree_pos (hint _ h_step_51429)
  have aux_sym_1538 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast le_trans h_step_40436 aux_sym_8921
  have h_step_36076 : ∃ m : ℕ, 0 < m ∧ aux_sym_8126 b P ^ m = 1 := by
    by_contra hcon
    push_neg at hcon
    have hL := h1 (aux_sym_8126 b P) hα0 (hint _ h_step_51429).isAlgebraic hcon
    have he1 : (1 : ℝ) ≤ ((minpoly ℚ (aux_sym_8126 b P)).natDegree : ℝ) := by exact_mod_cast h_step_40436
    have hed : ((minpoly ℚ (aux_sym_8126 b P)).natDegree : ℝ) ≤ (d : ℝ) := by exact_mod_cast aux_sym_8921
    have hlt : (k : ℝ) * H / (Q : ℝ) < 1 / (50 * (d : ℝ) ^ 3) := by
      rw [div_lt_div_iff₀ h_step_18664 (by positivity)]
      have : (k : ℝ) * H * (50 * (d : ℝ) ^ 3) = 50 * (k : ℝ) * H * (d : ℝ) ^ 3 := by ring
      linarith
    have hle : 1 / (50 * (d : ℝ) ^ 3) ≤ 1 / (50 * ((minpoly ℚ (aux_sym_8126 b P)).natDegree : ℝ) ^ 3) := by
      apply one_div_le_one_div_of_le (by positivity)
      gcongr
    linarith
  obtain ⟨m, hm, h_step_38509⟩ := h_step_36076
  have hfin : IsOfFinOrder (aux_sym_8126 b P) := isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm, h_step_38509⟩
  have ho : 0 < orderOf (aux_sym_8126 b P) := hfin.orderOf_pos
  have h_step_31796 : orderOf (aux_sym_8126 b P) ≤ 2 * d ^ 2 := h2 (aux_sym_8126 b P) m d hm h_step_38509 aux_sym_8921
  have h_step_9892 : ((orderOf (aux_sym_8126 b P) : ℕ) : ℤ) ≤ 2 * (d : ℤ) ^ 2 := by exact_mod_cast h_step_31796
  refine ⟨fun j => (orderOf (aux_sym_8126 b P) : ℤ) * b j, ?_, ?_, ?_, ?_, ?_⟩
  · intro h0
    apply aux_sym_989
    funext j
    have hj := congrFun h0 j
    simp only [Pi.zero_apply, mul_eq_zero, Nat.cast_eq_zero] at hj
    rcases hj with h' | h'
    · omega
    · exact h'
  · have e : aux_sym_8126 (fun j => (orderOf (aux_sym_8126 b P) : ℤ) * b j) P = aux_sym_8126 b P ^ orderOf (aux_sym_8126 b P) := by
      unfold aux_sym_8126
      rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun j _ => ?_
      dsimp only
      rw [mul_comm, zpow_mul, zpow_natCast]
    rw [e]
    exact pow_orderOf_eq_one _
  · intro j
    rw [abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul h_step_9892 (h_step_53993 j) (abs_nonneg _) (by positivity)
  · intro j hj
    simp [hbz j hj]
  · intro j hj
    exact mul_ne_zero (by exact_mod_cast ho.ne') (h_step_42712 j hj)

theorem aux_eq_lem_5626 {k : ℕ} (c : Fin k → ℤ) (j : Fin k) (h : ∀ l, |c l| ≤ |c j|) :
    (c j).natAbs = finsetDef_313 c := by
  apply le_antisymm (aux_le_lem_6999 c j)
  unfold finsetDef_313
  apply Finset.sup_le
  intro l _
  have := h l
  rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs] at this
  exact_mod_cast this

theorem aux_lem_18289 (h1 : aux_sym_2662.AuxNs5951.AuxNs382) (h2 : aux_sym_2662.AuxNs5951.AuxNs459) : aux_sym_2662.AuxNs5951.intermediateFieldFinrankLinIndepDef := by
  intro n k P a a' H Q d F h_step_55963 h_step_34781 h_step_50015 hP0 h_step_31056 hind ha ha' hQ h_step_8207
  obtain ⟨j, j', c, c', h_step_34372, hM, -, hcj, h_step_47603, h_step_49249, h_step_28553, aux_sym_446, h_step_11794, hyc, h_step_41848⟩ :=
    aux_lem_9326 n k P a a' hP0 hind ha ha'
  have hc0 : c ≠ 0 := fun h0 => hM (by rw [← hcj, h0]; rfl)
  have h_step_51377 : c' ≠ 0 := fun h0 => hM (by rw [← h_step_28553, h0]; rfl)
  obtain ⟨e, -, h_step_25185, h_step_42796, h_step_7548, h_step_5513⟩ :=
    aux_lem_9006 h1 h2 n k P c H Q d F h_step_55963 h_step_34781 h_step_50015 hP0 h_step_31056 hc0 hyc hQ h_step_8207
  obtain ⟨e', -, h_step_9394, h_step_35851, h_step_13238, h_step_55685⟩ :=
    aux_lem_9006 h1 h2 n k P c' H Q d F h_step_55963 h_step_34781 h_step_50015 hP0 h_step_31056 h_step_51377 h_step_41848 hQ h_step_8207
  refine ⟨j, j', e, e', h_step_34372, ?_, h_step_7548 j' h_step_47603, h_step_13238 j h_step_49249, ?_, h_step_42796, h_step_35851, h_step_25185, h_step_9394⟩
  · exact h_step_5513 j (aux_eq_lem_5626 c j (by rw [hcj]; exact aux_sym_446))
  · exact h_step_55685 j' (aux_eq_lem_5626 c' j' (by rw [h_step_28553]; exact h_step_11794))

end

end aux_sym_2662.AuxNs5951.IntermediateFieldNumberFieldNs26
