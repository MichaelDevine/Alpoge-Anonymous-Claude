module
public import Proofs.Weierstrass.WeierstrassMatrixLinIndep2

@[expose] public section

namespace AuxNs3019.AuxNs6114.AuxNs3489

open aux_sym_4157 Real Module Matrix Complex
open scoped Classical

namespace AuxNs2520

noncomputable def aux_sym_8733 (Λ : PeriodPair) (v : Fin 2 → ℤ) : ℂ := (v 0 : ℂ) * Λ.ω₁ + (v 1 : ℂ) * Λ.ω₂

def aux_sym_7661 {p : ℕ} (a : Fin 2 → ZMod p) (m : Fin 2 → ℤ) : Fin 2 → ℤ := fun i => ((a i).val : ℤ) - p * m i

theorem eq_of_zmod_prime_lem_28 {p : ℕ} [Fact p.Prime] (ν : Fin 2 → ZMod p) {t : ZMod p} (ht : t ≠ 0) :
    matrixZmodDef_41 (t • ν) = matrixZmodDef_41 ν := by
  ext a
  simp only [matrixZmodDef_41, Set.mem_ofPred_eq, Matrix.smul_vecMul]
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨s, ?_⟩
    have h2 : t • (ν ᵥ* a) = t • (s • ν) := by rw [hs, smul_comm]
    exact smul_right_injective _ ht h2
  · rintro ⟨s, hs⟩
    exact ⟨s, by rw [hs, smul_comm]⟩

theorem zmod_eq_lem_198 {p : ℕ} :
    (fun i => ((Pi.single 0 1 : Fin 2 → ℤ) i : ZMod p)) = zmodDef_9 p := by
  funext i; fin_cases i <;> simp [zmodDef_9]

theorem norm_le_of_zmod_prime_lem_7 {p : ℕ} [Fact p.Prime] {ν : Fin 2 → ZMod p} (hp : 10 ^ 8 ≤ p)
    (h_step_54498 : ∀ μ : Fin 2 → ℤ, (fun i => (μ i : ZMod p)) ≠ 0 →
      matrixZmodDef_41 ν = matrixZmodDef_41 (fun i => (μ i : ZMod p)) → p < max (μ 0).natAbs (μ 1).natAbs ^ 4)
    {v : Fin 2 → ℤ} (aux_sym_6589 : (fun i => (v i : ZMod p)) ∈ zmodFinsetDef_8 (zmodDef_9 p) ν)
    (aux_sym_8036 : v ≠ Pi.single 0 1) : (100 : ℝ) ≤ ‖v‖ := by
  set μ : Fin 2 → ℤ := v - Pi.single 0 1 with hμ
  have hμ0 : μ ≠ 0 := sub_ne_zero.mpr aux_sym_8036
  obtain ⟨t, ht⟩ := (Finset.mem_filter.mp aux_sym_6589).2
  have hcast : (fun i => (μ i : ZMod p)) = t • ν := by
    have h1 := congrFun ht
    funext i
    have h2 := congrFun (zmod_eq_lem_198 (p := p)) i
    simp only [hμ, Pi.sub_apply, Int.cast_sub, Pi.add_apply, Pi.smul_apply] at h1 h2 ⊢
    rw [h1 i, h2]; ring
  have hM : 101 ≤ max (μ 0).natAbs (μ 1).natAbs := by
    by_cases h0 : (fun i => (μ i : ZMod p)) = 0
    · obtain ⟨i, hi⟩ : ∃ i, μ i ≠ 0 := by
        by_contra h; push Not at h; exact hμ0 (funext h)
      have hdvd : (p : ℤ) ∣ μ i := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrFun h0 i)
      have hle : p ≤ (μ i).natAbs :=
        Nat.le_of_dvd (Int.natAbs_pos.mpr hi) (Int.natCast_dvd.mp hdvd)
      fin_cases i <;> simp at hle <;> omega
    · have htne : t ≠ 0 := by rintro rfl; exact h0 (by rw [hcast, zero_smul])
      have hb : matrixZmodDef_41 ν = matrixZmodDef_41 (fun i => (μ i : ZMod p)) := by rw [hcast, eq_of_zmod_prime_lem_28 ν htne]
      have hlt := h_step_54498 μ h0 hb
      by_contra hle
      push Not at hle
      have : max (μ 0).natAbs (μ 1).natAbs ^ 4 ≤ 100 ^ 4 := Nat.pow_le_pow_left (by omega) 4
      omega
  have key : ∀ i, 101 ≤ (μ i).natAbs → (100 : ℝ) ≤ ‖v‖ := by
    intro i hi
    have h_step_41242 : v i = μ i + (Pi.single 0 1 : Fin 2 → ℤ) i := by simp [hμ]
    have hs : |(Pi.single 0 1 : Fin 2 → ℤ) i| ≤ 1 := by fin_cases i <;> simp
    have hai : (101 : ℤ) ≤ |μ i| := by rw [← Int.natCast_natAbs]; exact_mod_cast hi
    have h_step_40367 : (100 : ℤ) ≤ |v i| := by
      rw [h_step_41242]
      have := abs_sub_abs_le_abs_sub (μ i) (-(Pi.single 0 1 : Fin 2 → ℤ) i)
      rw [abs_neg, sub_neg_eq_add] at this
      linarith
    calc (100 : ℝ) ≤ |((v i : ℤ) : ℝ)| := by exact_mod_cast h_step_40367
      _ = ‖v i‖ := (Int.norm_eq_abs _).symm
      _ ≤ ‖v‖ := norm_le_pi_norm v i
  rcases le_max_iff.mp hM with h | h
  · exact key 0 h
  · exact key 1 h

theorem zmod_eq_lem_210 {p : ℕ} [NeZero p] (a : Fin 2 → ZMod p) (m : Fin 2 → ℤ) :
    (fun i => (aux_sym_7661 a m i : ZMod p)) = a := by
  funext i; simp [aux_sym_7661]

theorem injective_of_zmod_lem_2 {p : ℕ} [NeZero p] (a : Fin 2 → ZMod p) :
    Function.Injective (aux_sym_7661 a) := by
  intro m m' h
  funext i
  have h1 := congrFun h i
  simp only [aux_sym_7661, sub_right_inj] at h1
  exact mul_left_cancel₀ (by exact_mod_cast NeZero.ne p) h1

theorem aux_sym_4766 {p : ℕ} [NeZero p] (Λ : PeriodPair) (a : Fin 2 → ZMod p) (m : Fin 2 → ℤ) :
    aux_sym_728 Λ a - aux_sym_8733 Λ m = aux_sym_8733 Λ (aux_sym_7661 a m) / p := by
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
  simp only [aux_sym_728, aux_sym_8733, aux_sym_7661]
  push_cast
  field_simp
  ring

theorem aux_eq_zero_lem_424 (Λ : PeriodPair) {v : Fin 2 → ℤ} (h : aux_sym_8733 Λ v = 0) : v = 0 := by
  have := LinearIndependent.pair_iff.mp Λ.indep (v 0) (v 1) (by
    simp only [Complex.real_smul]; push_cast; exact h)
  funext i; fin_cases i
  · exact_mod_cast this.1
  · exact_mod_cast this.2

theorem norm_lem_18 (Λ : PeriodPair) : Summable fun v : Fin 2 → ℤ => ‖aux_sym_8733 Λ v‖⁻¹ ^ 4 := by
  let e : (Fin 2 → ℤ) ≃ Λ.lattice := (finTwoArrowEquiv ℤ).trans Λ.latticeEquivProd.symm.toEquiv
  have he : ∀ v, ((e v : Λ.lattice) : ℂ) = aux_sym_8733 Λ v := fun v => by
    simp [e, aux_sym_8733, PeriodPair.latticeEquiv_symm_apply]
  have hs := ZLattice.summable_norm_pow_inv Λ.lattice 4 (by simp)
  have := (e.summable_iff (f := fun z : Λ.lattice => ‖(z : ℂ)‖⁻¹ ^ 4)).mpr hs
  simpa [Function.comp_def, he] using this

theorem weierstrass_of_complex_lem (h_step_28819 : AuxNs6815) (Λ : PeriodPair) {z : ℂ} (hz : z ∉ Λ.lattice) :
    HasSum (fun m : Fin 2 → ℤ => 6 / (z - aux_sym_8733 Λ m) ^ 4) (6 * Λ.weierstrassP z ^ 2 - Λ.g₂ / 2) := by
  let e : (Fin 2 → ℤ) ≃ Λ.lattice := (finTwoArrowEquiv ℤ).trans Λ.latticeEquivProd.symm.toEquiv
  have he : ∀ v, ((e v : Λ.lattice) : ℂ) = aux_sym_8733 Λ v := fun v => by
    simp [e, aux_sym_8733, PeriodPair.latticeEquiv_symm_apply]
  have := (e.hasSum_iff (f := fun ω : Λ.lattice => 6 / (z - ω) ^ 4)).mpr (h_step_28819 Λ z hz)
  simpa [Function.comp_def, he] using this

theorem eq_of_prime_lem_125 {p : ℕ} [Fact p.Prime] :
    aux_sym_7661 (zmodDef_9 p) 0 = Pi.single 0 1 := by
  have : Fact (1 < p) := ⟨(Fact.out : p.Prime).one_lt⟩
  funext i; fin_cases i <;> simp [aux_sym_7661, zmodDef_9, ZMod.val_one]

end AuxNs2520

open AuxNs2520 in
theorem aux_lem_33157 : auxDef_3734 := by
  intro h_step_4434 h_step_28819 p _ Λ ν hp h_step_23599 _ h_step_54498
  set s := zmodFinsetDef_8 (zmodDef_9 p) ν with hs
  have hω : Λ.ω₁ ≠ 0 := by simpa using Λ.indep.ne_zero 0
  have h_step_54295 : ∀ a ∈ s, ∀ m, aux_sym_7661 a m ≠ Pi.single 0 1 → (100 : ℝ) ≤ ‖aux_sym_7661 a m‖ :=
    fun a ha m aux_sym_8036 => norm_le_of_zmod_prime_lem_7 hp h_step_54498 (by rw [zmod_eq_lem_210]; exact ha) aux_sym_8036
  have hat : ∀ a m, aux_sym_7661 a m = Pi.single 0 1 → a = zmodDef_9 p ∧ m = 0 := by
    intro a m h
    have ha : a = zmodDef_9 p := by rw [← zmod_eq_lem_210 a m, h, zmod_eq_lem_198]
    subst ha
    exact ⟨rfl, injective_of_zmod_lem_2 _ (h.trans eq_of_prime_lem_125.symm)⟩
  have hnot : ∀ a ∈ s, aux_sym_728 Λ a ∉ Λ.lattice := by
    intro a ha hmem
    obtain ⟨m0, n0, h⟩ := PeriodPair.mem_lattice.mp hmem
    have h0 : aux_sym_8733 Λ (aux_sym_7661 a ![m0, n0]) = 0 := by
      have h1 := aux_sym_4766 Λ a ![m0, n0]
      have h2 : aux_sym_8733 Λ ![m0, n0] = aux_sym_728 Λ a := by simp [aux_sym_8733, h]
      rw [h2, sub_self, eq_comm, div_eq_zero_iff] at h1
      exact h1.resolve_right (by exact_mod_cast NeZero.ne p)
    have hz := aux_eq_zero_lem_424 Λ h0
    by_cases hw : aux_sym_7661 a ![m0, n0] = Pi.single 0 1
    · have := congrFun (hz.symm.trans hw) 0
      simp at this
    · have := h_step_54295 a ha _ hw
      rw [hz, norm_zero] at this
      norm_num at this
  set g : (Fin 2 → ℤ) → ℝ := fun v =>
    6 * p ^ 4 * (if (100 : ℝ) ≤ ‖v‖ then ‖aux_sym_8733 Λ v‖⁻¹ ^ 4 else 0) with hg
  have hg0 : ∀ v, 0 ≤ g v := fun v => by simp only [hg]; split_ifs <;> positivity
  have hgs : Summable g := by
    refine Summable.mul_left _ ((norm_lem_18 Λ).of_nonneg_of_le (fun v => ?_) (fun v => ?_))
    · split_ifs <;> positivity
    · split_ifs
      · exact le_rfl
      · positivity
  set c : (Fin 2 → ZMod p) → ℂ := fun a => if a = zmodDef_9 p then 6 * p ^ 4 / Λ.ω₁ ^ 4 else 0 with hc
  have h_step_12338 : ∀ (a : Fin 2 → ZMod p) (m : Fin 2 → ℤ), 6 / (aux_sym_728 Λ a - aux_sym_8733 Λ m) ^ 4 =
      6 * p ^ 4 / aux_sym_8733 Λ (aux_sym_7661 a m) ^ 4 := by
    intro a m; rw [aux_sym_4766, div_pow, div_div_eq_mul_div]
  have aux_sym_3753 : ∀ a ∈ s, ‖(6 * Λ.weierstrassP (aux_sym_728 Λ a) ^ 2 - Λ.g₂ / 2) - c a‖ ≤
      ∑' m, g (aux_sym_7661 a m) := by
    intro a ha
    have hH := (weierstrass_of_complex_lem h_step_28819 Λ (hnot a ha)).sub (hasSum_ite_eq (0 : Fin 2 → ℤ) (c a))
    refine hH.norm_le_of_bounded (hgs.comp_injective (injective_of_zmod_lem_2 a)).hasSum ?_
    intro m
    by_cases hw : aux_sym_7661 a m = Pi.single 0 1
    · obtain ⟨rfl, rfl⟩ := hat a m hw
      have h1 : aux_sym_8733 Λ (aux_sym_7661 (zmodDef_9 p) 0) = Λ.ω₁ := by
        rw [eq_of_prime_lem_125]; simp [aux_sym_8733]
      simp only [hc, h_step_12338, h1, ↓reduceIte, sub_self, norm_zero]
      exact hg0 _
    · have h_step_40367 := h_step_54295 a ha m hw
      have h_step_51808 : (if m = 0 then c a else 0) = 0 := by
        split_ifs with hm
        · subst hm
          simp only [hc]
          split_ifs with ha'
          · subst ha'; exact absurd eq_of_prime_lem_125 hw
          · rfl
        · rfl
      rw [h_step_51808, sub_zero, h_step_12338]
      simp only [Function.comp_apply, hg, h_step_40367, ↓reduceIte]
      rw [norm_div, norm_mul, norm_pow, norm_pow, inv_pow, div_eq_mul_inv]
      simp
  have h_step_35130 : zmodDef_9 p ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, by simp⟩
  have h_step_10380 : ∑ a ∈ s, c a = 6 * p ^ 4 / Λ.ω₁ ^ 4 := by
    simp only [hc]; rw [Finset.sum_ite_eq' s (zmodDef_9 p)]; simp [h_step_35130]
  set ψ : (Fin 2 → ZMod p) → (Fin 2 → ℤ) → ℝ := fun a v =>
    if (fun i => (v i : ZMod p)) = a then g v else 0 with hψ
  have hψs : ∀ a, Summable (ψ a) := fun a =>
    hgs.of_nonneg_of_le (fun v => by simp only [hψ]; split_ifs <;> [exact hg0 v; exact le_rfl])
      (fun v => by simp only [hψ]; split_ifs <;> [exact le_rfl; exact hg0 v])
  have h_step_12352 : ‖weierstrassZmodComplexDef_3 Λ s - 6 * p ^ 4 / Λ.ω₁ ^ 4‖ ≤ ∑' v, g v := by
    rw [← h_step_10380, weierstrassZmodComplexDef_3, ← Finset.sum_sub_distrib]
    calc _ ≤ ∑ a ∈ s, ‖(6 * Λ.weierstrassP (aux_sym_728 Λ a) ^ 2 - Λ.g₂ / 2) - c a‖ := norm_sum_le _ _
      _ ≤ ∑ a ∈ s, ∑' m, g (aux_sym_7661 a m) := Finset.sum_le_sum aux_sym_3753
      _ ≤ ∑ a ∈ s, ∑' v, ψ a v := by
        refine Finset.sum_le_sum fun a _ => ?_
        have h1 : ∀ m, g (aux_sym_7661 a m) = ψ a (aux_sym_7661 a m) := fun m => by
          simp only [hψ, zmod_eq_lem_210, ↓reduceIte]
        simp only [h1]
        exact tsum_comp_le_tsum_of_inj (hψs a)
          (fun v => by simp only [hψ]; split_ifs <;> [exact hg0 v; exact le_rfl]) (injective_of_zmod_lem_2 a)
      _ = ∑' v, ∑ a ∈ s, ψ a v := (Summable.tsum_finsetSum fun a _ => hψs a).symm
      _ ≤ ∑' v, g v := by
        refine Summable.tsum_le_tsum (fun v => ?_) (summable_sum fun a _ => hψs a) hgs
        simp only [hψ]
        rw [Finset.sum_ite_eq]
        split_ifs <;> [exact le_rfl; exact hg0 v]
  have h_step_6662 := (h_step_4434 Λ h_step_23599).2 100 (by norm_num)
  have h_step_52917 : ∑' v, g v = 6 * p ^ 4 *
      ∑' v : Fin 2 → ℤ, (if (100 : ℝ) ≤ ‖v‖ then ‖(v 0 : ℂ) * Λ.ω₁ + (v 1 : ℂ) * Λ.ω₂‖⁻¹ ^ 4 else 0) := by
    simp only [hg, aux_sym_8733]; exact tsum_mul_left
  have hF : ‖6 * (p : ℂ) ^ 4 / Λ.ω₁ ^ 4‖ = 6 * p ^ 4 / ‖Λ.ω₁‖ ^ 4 := by simp
  have h_step_35581 := norm_sub_norm_le (6 * (p : ℂ) ^ 4 / Λ.ω₁ ^ 4) (weierstrassZmodComplexDef_3 Λ s)
  rw [norm_sub_rev, hF] at h_step_35581
  have hA : 0 < ‖Λ.ω₁‖ ^ 4 := by positivity
  have hX : 0 ≤ (p : ℝ) ^ 4 / ‖Λ.ω₁‖ ^ 4 := by positivity
  have hB : 6 * (p : ℝ) ^ 4 * (30 / (100 ^ 2 * ‖Λ.ω₁‖ ^ 4)) = 18 / 1000 * ((p : ℝ) ^ 4 / ‖Λ.ω₁‖ ^ 4) := by
    field_simp; ring
  have hC : 6 * (p : ℝ) ^ 4 / ‖Λ.ω₁‖ ^ 4 = 6 * ((p : ℝ) ^ 4 / ‖Λ.ω₁‖ ^ 4) := by ring
  have hD : 5 * (p : ℝ) ^ 4 / ‖Λ.ω₁‖ ^ 4 = 5 * ((p : ℝ) ^ 4 / ‖Λ.ω₁‖ ^ 4) := by ring
  have aux_sym_10106 : (0 : ℝ) ≤ 6 * p ^ 4 := by positivity
  have hmul := mul_le_mul_of_nonneg_left h_step_6662 aux_sym_10106
  rw [hD]
  rw [hC] at h_step_35581
  rw [hB] at hmul
  linarith [h_step_12352, h_step_52917]

end AuxNs3019.AuxNs6114.AuxNs3489
