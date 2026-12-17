import Mathlib
import Proofs.Derivation.DerivationMvpolyPoly3
import Proofs.IntermediateField.IntermediateFieldValuationDerivation5
import Proofs.General.AuxLemmas582
import Proofs.IntermediateField.IntermediateFieldDerivationPolyLe
import Proofs.MvPolynomial.MvpolyFinsetCoeffEq6
import Proofs.Derivation.DerivationMvpolyMatrixLe6
import Proofs.MvPolynomial.MvpolyAlgHomFinsetMem

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_8266.M.AuxNs5747

open MvPolynomial aux_sym_8266 aux_sym_8266.M aux_sym_8266.E aux_sym_8266.G IntermediateField aux_sym_8266.M.DerivationMvpolyNs13

noncomputable section

section AuxNs1802
variable {aux_sym_9700 : Type} [Field aux_sym_9700] [CharZero aux_sym_9700] (z : ℕ) (η : Fin 10 → aux_sym_9700)

theorem aux_mem_lem_2091 {j : Fin 10} (hj : j.val + 1 < z) : η j ∈ intermediateFieldDef_78 z η :=
  IntermediateField.subset_adjoin _ _ ⟨j, hj, rfl⟩

theorem eq_zero_of_derivation_lem_25 (d : Derivation ℚ aux_sym_9700 aux_sym_9700)
    (hS : ∀ j : Fin 10, j.val + 1 < z → d (η j) = 0) : ∀ x ∈ intermediateFieldDef_78 z η, d x = 0 := by
  intro x hx
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx => obtain ⟨j, hj, rfl⟩ := hx; exact hS j hj
  | algebraMap c => exact d.map_algebraMap c
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | inv x _ hx => rw [Derivation.leibniz_inv, hx, smul_zero]
  | mul x y _ _ hx hy => rw [Derivation.leibniz, hx, hy, smul_zero, smul_zero, add_zero]

theorem mem_of_derivation_lem_2 (d : Derivation ℚ aux_sym_9700 aux_sym_9700)
    (hS : ∀ j : Fin 10, j.val + 1 < z → d (η j) ∈ intermediateFieldDef_78 z η) : ∀ x ∈ intermediateFieldDef_78 z η, d x ∈ intermediateFieldDef_78 z η := by
  intro x hx
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx => obtain ⟨j, hj, rfl⟩ := hx; exact hS j hj
  | algebraMap c => rw [d.map_algebraMap]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | inv x hx' hx =>
    rw [Derivation.leibniz_inv, smul_eq_mul]
    exact mul_mem (neg_mem (pow_mem (inv_mem hx') 2)) hx
  | mul x y hx' hy' hx hy =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem hx' hy) (mul_mem hy' hx)

theorem derivation_eq_lem_18 (d : Derivation ℚ aux_sym_9700 aux_sym_9700) (hk : ∀ x ∈ intermediateFieldDef_78 z η, d x = 0) :
    ∃ aux_sym_4684 : Derivation (intermediateFieldDef_78 z η) aux_sym_9700 aux_sym_9700, ⇑aux_sym_4684 = ⇑d := by
  let L : aux_sym_9700 →ₗ[intermediateFieldDef_78 z η] aux_sym_9700 :=
    { toFun := d
      map_add' := d.map_add
      map_smul' := fun c x => by
        rw [Algebra.smul_def, Derivation.leibniz, smul_eq_mul, smul_eq_mul, RingHom.id_apply,
          Algebra.smul_def]
        have : d (algebraMap (intermediateFieldDef_78 z η) aux_sym_9700 c) = 0 := hk _ c.2
        rw [this, mul_zero, add_zero] }
  exact ⟨Derivation.mk' L fun a b => d.leibniz a b, rfl⟩

theorem of_derivation_lem_243 (w : Fin 10) (d : Derivation ℚ aux_sym_9700 aux_sym_9700) (hk : ∀ x ∈ intermediateFieldDef_78 z η, d x ∈ intermediateFieldDef_78 z η)
    (hσ : d (η w) ∈ intermediateFieldDef_78 z η) : derivationAevalDef_6 (κ := intermediateFieldDef_78 z η) (η w) (d.restrictScalars ℤ) := by
  intro p
  refine ⟨∑ j ∈ Finset.range (p.natDegree + 1),
    (Polynomial.C ⟨d (p.coeff j), hk _ (p.coeff j).2⟩ * Polynomial.X ^ j +
      Polynomial.C (p.coeff j * (j : intermediateFieldDef_78 z η) * ⟨d (η w), hσ⟩) * Polynomial.X ^ (j - 1)), ?_⟩
  rw [Polynomial.aeval_eq_sum_range, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Derivation.coe_restrictScalars, Algebra.smul_def, Derivation.leibniz, Derivation.leibniz_pow,
    map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow, map_natCast,
    Algebra.algebraMap_self, RingHom.id_apply, IntermediateField.algebraMap_apply]
  rw [show (algebraMap ℕ aux_sym_9700) j = (j : aux_sym_9700) from rfl]
  ring

theorem intermediate_field_eq_lem_12 (w : Fin 10) (hw : w.val + 1 = z) :
    (IntermediateField.adjoin (intermediateFieldDef_78 z η) {η w}).restrictScalars ℚ = intermediateFieldDef_16 z η := by
  refine (IntermediateField.adjoin_adjoin_left ℚ (η '' {i : Fin 10 | i.val + 1 < z}) {η w}).trans ?_
  rw [intermediateFieldDef_16]
  congr 1
  ext x
  simp only [Set.mem_union, Set.mem_image, Set.mem_setOf_eq, Set.mem_singleton_iff, auxDef_428]
  constructor
  · rintro (⟨j, hj, rfl⟩ | rfl)
    · exact ⟨j, by omega, rfl⟩
    · exact ⟨w, by omega, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    by_cases h : j.val + 1 < z
    · exact Or.inl ⟨j, h, rfl⟩
    · right; congr 1; ext; omega

omit [CharZero aux_sym_9700] in
theorem of_derivation_lem_142 (nu : AddValuation aux_sym_9700 (WithTop ℤ)) (e : ℕ) (d : Derivation ℤ aux_sym_9700 aux_sym_9700)
    (h : ∀ f : aux_sym_9700, nu f ≤ nu (d f) + ((e : ℤ) : WithTop ℤ)) :
    ∀ (k : ℤ) (f : aux_sym_9700), aux_sym_10637 nu k f → aux_sym_10637 nu (k - e) (d f) := by
  intro k f hf
  unfold aux_sym_10637 at *
  have h1 := le_trans hf (h f)
  cases aux_sym_7270 : nu (d f) with
  | top => exact le_top
  | coe b =>
    rw [aux_sym_7270, ← WithTop.coe_add] at h1
    have : k ≤ b + e := by exact_mod_cast h1
    exact_mod_cast (show k - e ≤ b by omega)

end AuxNs1802

section Gen
variable {aux_sym_9700 : Type} [Field aux_sym_9700] [CharZero aux_sym_9700]

theorem aux_le_lem_2288 {k : ℤ} {x : WithTop ℤ} (h : ((k : ℤ) : WithTop ℤ) < x) : ((k + 1 : ℤ) : WithTop ℤ) ≤ x := by
  cases x with
  | top => exact le_top
  | coe b => have : k < b := by exact_mod_cast h
             exact_mod_cast (show k + 1 ≤ b by omega)

theorem alg_hom_ne_zero_lem_28 {z : ℕ} {η : Fin 10 → aux_sym_9700} {σ : aux_sym_9700} (nu : AddValuation aux_sym_9700 (WithTop ℤ)) (π : aux_sym_9700)
    (h_step_9001 : algHomDef_258 (κ := intermediateFieldDef_78 z η) σ nu π) : ∀ c : ℚ, c ≠ 0 → nu (algebraMap ℚ aux_sym_9700 c) = 0 := by
  intro c hc
  have := h_step_9001.1 (algebraMap ℚ (intermediateFieldDef_78 z η) c) (by simpa using hc)
  rwa [← IsScalarTower.algebraMap_apply] at this

theorem aux_sym_5218 {F : Type} [Field F] [CharZero F] {z δ : ℕ} {ξ : Fin 10 → F}
    {m : Fin 10 → MvPolynomial (Fin 10) ℤ} {η : Fin 10 → aux_sym_9700} (hG : mvpolyAevalDef_89 z δ ξ m η) (w : Fin 10)
    (hw : w.val + 1 = z) (nu : AddValuation aux_sym_9700 (WithTop ℤ)) (π : aux_sym_9700)
    (h_step_9001 : algHomDef_258 (κ := intermediateFieldDef_78 z η) (η w) nu π) (p : MvPolynomial (Fin 10) ℤ) :
    aux_sym_10637 nu 0 (aeval η p) := by
  have hQ := alg_hom_ne_zero_lem_28 nu π h_step_9001
  have hs : ∀ x ∈ subalgebraDef_17 z η, 0 ≤ nu x := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨j, hj, rfl⟩ := hx
      by_cases h : j.val + 1 < z
      · exact aux_sym_8266.G.IntermediateFieldDerivationNs33.alg_hom_le_lem_22 nu h_step_9001.1 ⟨η j, aux_mem_lem_2091 z η h⟩
      · have : j = w := Fin.ext (by simp [auxDef_428] at hj; omega)
        subst this; exact h_step_9001.2.1
    | algebraMap c => exact aux_sym_8266.G.IntermediateFieldDerivationNs33.alg_hom_le_lem_22 nu hQ c
    | add x y _ _ hx hy => exact le_trans (le_min hx hy) (nu.map_add x y)
    | mul x y _ _ hx hy => rw [nu.map_mul]; exact add_nonneg hx hy
  have hη : ∀ i, aux_sym_10637 nu 0 (η i) := fun i => by
    simpa [aux_sym_10637] using aux_sym_8266.G.IntermediateFieldDerivationNs33.le_of_subalgebra_lem nu (subalgebraDef_17 z η) hs (hG.2.2.1 i)
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, show algebraMap ℤ aux_sym_9700 a = algebraMap ℚ aux_sym_9700 (a : ℚ) by simp]
    exact alg_hom_lem_12 nu hQ _
  | add p q hp hq => rw [map_add]; exact aux_lem_26278 nu hp hq
  | mul_X p n hp => rw [map_mul, aeval_X]; simpa using aux_sym_1014 nu hp (hη n)

theorem transfer {F : Type} [Field F] [CharZero F] {z δ : ℕ} {ξ : Fin 10 → F}
    {m : Fin 10 → MvPolynomial (Fin 10) ℤ} {η : Fin 10 → aux_sym_9700} (hG : mvpolyAevalDef_89 z δ ξ m η)
    (G : MvPolynomial (Fin 10) ℤ) (h : aeval η G = 0) : aeval ξ G = 0 := by
  have := hG.2.2.2.2.2.2 (map (algebraMap ℤ ℚ) G)
  rw [aeval_map_algebraMap, aeval_map_algebraMap] at this
  exact this h

theorem aux_sym_150 (p : auxDef_8039 ℤ) : map (algebraMap ℤ ℚ) (D ℤ p) = D ℚ (map (algebraMap ℤ ℚ) p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    have h1 : D ℤ (C a : auxDef_8039 ℤ) = 0 := by
      rw [show (C a : auxDef_8039 ℤ) = algebraMap ℤ (auxDef_8039 ℤ) a from rfl, Derivation.map_algebraMap]
    have h2 : D ℚ (C (algebraMap ℤ ℚ a) : auxDef_8039 ℚ) = 0 := by
      rw [show (C (algebraMap ℤ ℚ a) : auxDef_8039 ℚ) = algebraMap ℚ (auxDef_8039 ℚ) (algebraMap ℤ ℚ a) from rfl,
        Derivation.map_algebraMap]
    rw [h1, map_zero, map_C, h2]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]
  | mul_X p n hp =>
    have hX : map (algebraMap ℤ ℚ) (D ℤ (X n)) = D ℚ (X n) := by
      fin_cases n <;> simp [aux_eq_lem_12906]
    rw [Derivation.leibniz, map_add, map_mul, map_X, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, map_mul, map_mul, hX, hp, map_X]

theorem aeval_eq_lem_153 (y : Fin 5 → aux_sym_9700) (j : ℕ) (i : Fin 5) :
    aeval y ((D ℤ)^[j] (X i)) = aeval y ((D ℚ)^[j] (X i)) := by
  have : ∀ p : auxDef_8039 ℤ, map (algebraMap ℤ ℚ) ((D ℤ)^[j] p) = (D ℚ)^[j] (map (algebraMap ℤ ℚ) p) := by
    induction j with
    | zero => intro p; rfl
    | succ j ih => intro p; rw [Function.iterate_succ_apply', aux_sym_150, ih, Function.iterate_succ_apply']
  rw [← aeval_map_algebraMap ℚ, this, map_X]

theorem aux_lem_22214 (lam : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → aux_sym_9700) (μ : ℕ) (i : Fin 5) :
    aeval η (bind₁ lam (mvpolySumDef_5 μ i)) / (μ.factorial : aux_sym_9700) =
      mvpolyAevalDef_71 lam η i - ev (auxDef_2285 lam η) (mvpolyDef_114 lam η) μ (powerSeriesDef_30 (X i)) := by
  have hf : (μ.factorial : aux_sym_9700) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [div_eq_iff hf]
  simp only [mvpolySumDef_5, ev, powerSeriesDef_30, map_sub, map_mul, map_sum, map_pow, map_natCast, mvpolyDef_290, auxDef_2734,
    bind₁_X_right, PowerSeries.coeff_mk, map_smul, aeval_bind₁, aeval_X, mvpolyAevalDef_71, auxDef_2285, mvpolyDef_114]
  rw [sub_mul, Finset.sum_mul]
  congr 1
  · ring
  · refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j.factorial ∣ μ.factorial :=
      Nat.factorial_dvd_factorial (by simpa [Nat.lt_succ_iff] using hj)
    have aux_sym_4852 : (j.factorial : aux_sym_9700) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [Nat.cast_div hj' aux_sym_4852, aeval_eq_lem_153, Algebra.smul_def, map_inv₀, map_natCast]
    field_simp
    rw [mul_comm]; rfl

theorem mvpoly_aeval_eq_of_derivation_lem_24 (d : Derivation ℚ aux_sym_9700 aux_sym_9700) (η : Fin 10 → aux_sym_9700) (p : MvPolynomial (Fin 10) ℤ) :
    d (aeval η p) = ∑ j, aeval η (pderiv j p) * d (η j) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, show algebraMap ℤ aux_sym_9700 a = algebraMap ℚ aux_sym_9700 (a : ℚ) by simp, d.map_algebraMap]
    simp
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p n hp =>
    rw [map_mul, aeval_X, Derivation.leibniz, hp, smul_eq_mul, smul_eq_mul]
    simp only [Derivation.leibniz, pderiv_X, map_add, map_mul, smul_eq_mul, aeval_X, add_mul,
      Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    · rw [Finset.sum_eq_single n]
      · simp
      · intro b _ hb; simp [hb]
      · simp
    · exact Finset.sum_congr rfl fun j _ => by ring

end Gen

section Main
open aux_sym_8266.M.DerivationMvpolyNs31

theorem aux_lem_14608 (h_step_15314 : aux_sym_8266.E.derivationMvpolyAevalDef_10) (h_step_11643 : aux_sym_8266.E.derivationMvpolyDef_7) (h_step_6881 : aux_sym_8266.E.mvpolyDef_19) (h_step_40739 : aux_sym_8266.M.derivationMvpolyDef_10) :
    aux_sym_8266.M.AuxNs693 := by
  intro F _ _ y q h_step_17485 h_step_17067 aux_sym_8012 z δ ξ lam mu m hδ hz hSt aux_sym_9700 _ _ η d h_step_15831 hr0 h_step_35907 w hw h_step_54001 i hi n n'
    hn hn' aux_sym_1930 nu π h_step_9001 h_step_3842
  by_contra H
  push_neg at H
  set Y := auxDef_2285 lam η with h_step_53363
  set Q := mvpolyAevalDef_71 lam η with h_step_17269
  have hQ := alg_hom_ne_zero_lem_28 nu π h_step_9001
  have hO := aux_sym_5218 h_step_15831 w hw nu π h_step_9001
  have hy : ∀ j, aux_sym_10637 nu 0 (Y j) := fun j => hO _
  have hq : ∀ j, aux_sym_10637 nu 0 (Q j) := fun j => hO _
  have hr : ∀ Z : Fin 5 → aux_sym_9700, aeval Z (aux_sym_6612 ℤ) = 0 → 2 * Z 0 * (Z 0 - 1) * Z 1 = 1 := by
    intro Z h; simp [aux_sym_6612, aux_sym_6285, aux_sym_2453] at h; linear_combination h
  have h_step_52497 := hr Y hr0.1
  have hrq := hr Q hr0.2
  have aux_sym_8036 : ∀ Z : Fin 5 → aux_sym_9700, 2 * Z 0 * (Z 0 - 1) * Z 1 = 1 → Z 0 ≠ 0 ∧ Z 0 ≠ 1 := by
    intro Z aux_sym_5944
    exact ⟨fun h => by rw [h] at aux_sym_5944; simp at aux_sym_5944, fun h => by rw [h] at aux_sym_5944; simp at aux_sym_5944⟩
  have ht : aux_sym_10637 nu 1 (Q 0 - Y 0) := by
    have h0 : ((0 : ℤ) : WithTop ℤ) < nu (Q 0 - Y 0) := h_step_3842
    have := aux_le_lem_2288 h0
    simpa [aux_sym_10637] using this
  have hg : ∀ j ∈ ({2, 3, 4} : Finset (Fin 5)),
      aux_sym_10637 nu ((auxDef_7947 δ : ℕ) + 1) (ev Y (Q 0 - Y 0) (auxDef_7947 δ) (powerSeriesDef_30 (X j)) - Q j) := by
    intro j hj
    have h1 := H j hj
    rw [aux_lem_22214] at h1
    have h3 := aux_sym_7075 nu (aux_le_lem_2288 (k := ((auxDef_7947 δ : ℕ) : ℤ)) (by exact_mod_cast h1))
    rw [neg_sub] at h3
    exact h3
  have hwz : w.val < z := by omega
  have h_step_20801 : ∀ x ∈ intermediateFieldDef_78 z η, d w x = 0 := eq_zero_of_derivation_lem_25 z η (d w) fun j hj => by
    rw [h_step_35907 w hwz j (by omega), if_neg (fun h => by subst h; omega)]
  obtain ⟨aux_sym_4684, h_step_12493⟩ := derivation_eq_lem_18 z η (d w) h_step_20801
  have hσ1 : d w (η w) = 1 := by rw [h_step_35907 w hwz w hwz, if_pos rfl]
  have aux_sym_6778 : Transcendental (intermediateFieldDef_78 z η) (η w) :=
    aux_sym_8266.M.AuxNs4799.of_derivation_lem_82 aux_sym_4684 (by rw [h_step_12493, hσ1]; exact one_ne_zero)
  have aux_sym_1427 := intermediate_field_eq_lem_12 z η w hw
  have hfin : FiniteDimensional (IntermediateField.adjoin (intermediateFieldDef_78 z η) {η w}) aux_sym_9700 := by
    have h := h_step_15831.2.2.2.2.1; rw [← aux_sym_1427] at h; exact h
  have hrank : Module.finrank (IntermediateField.adjoin (intermediateFieldDef_78 z η) {η w}) aux_sym_9700 ≤ aux_sym_7793 δ := by
    have h := h_step_15831.2.2.2.2.2.1; rw [← aux_sym_1427] at h; exact h
  set e := Module.finrank (IntermediateField.adjoin (intermediateFieldDef_78 z η) {η w}) aux_sym_9700
  have aux_sym_7917 : ∀ j : Fin 10, j.val < z → ∀ (k : ℤ) (f : aux_sym_9700), aux_sym_10637 nu k f → aux_sym_10637 nu (k - e) (d j f) := by
    intro j hj
    have hgen : ∀ l : Fin 10, l.val + 1 < z → d j (η l) ∈ intermediateFieldDef_78 z η := fun l hl => by
      rw [h_step_35907 j hj l (by omega)]; split_ifs
      · exact one_mem _
      · exact zero_mem _
    have hσ : d j (η w) ∈ intermediateFieldDef_78 z η := by
      rw [h_step_35907 j hj w hwz]; split_ifs
      · exact one_mem _
      · exact zero_mem _
    exact of_derivation_lem_142 nu e ((d j).restrictScalars ℤ)
      (aux_sym_8266.G.aux_lem_32563 (intermediateFieldDef_78 z η) aux_sym_9700 (η w) aux_sym_6778 hfin nu π h_step_9001 _
        (of_derivation_lem_243 z η w (d j) (mem_of_derivation_lem_2 z η (d j) hgen) hσ))
  have aux_sym_8433 : ∀ (Z : Fin 5 → F) (aux_sym_10991 : Fin 5 → Fin 10), (∀ j, aeval ξ (lam (aux_sym_10991 j)) = Z j) →
      aeval Z (AuxNs261 ℤ) ≠ 0 → aeval η (bind₁ (fun j => lam (aux_sym_10991 j)) (AuxNs261 ℤ)) ≠ 0 := by
    intro Z aux_sym_10991 aux_sym_5944 h_step_10306 h0
    apply h_step_10306
    have := transfer h_step_15831 _ h0
    rw [aeval_bind₁] at this
    have hf : (fun j => aeval ξ (lam (aux_sym_10991 j))) = Z := funext aux_sym_5944
    rwa [hf] at this
  have h_step_12415 : ∀ j, aeval ξ (lam (Fin.castAdd 5 j)) = y j := fun j => by rw [hSt.2.2.1]; exact Fin.append_left y q j
  have h_step_51894 : ∀ j, aeval ξ (lam (Fin.natAdd 5 j)) = q j := fun j => by
    rw [hSt.2.2.1]; exact Fin.append_right y q j
  have h_step_55749 := aux_sym_8433 y (Fin.castAdd 5) h_step_12415 h_step_17485.2
  have h_step_33839 := aux_sym_8433 q (Fin.natAdd 5) h_step_51894 h_step_17067.2
  have h_step_44911 : aeval Y (AuxNs261 ℤ) ≠ 0 := by rw [aeval_bind₁] at h_step_55749; exact h_step_55749
  have h_step_52748 : aeval Q (AuxNs261 ℤ) ≠ 0 := by rw [aeval_bind₁] at h_step_33839; exact h_step_33839
  have htne : Q 0 - Y 0 ≠ 0 := by
    intro h0; apply aux_sym_8012
    have := transfer h_step_15831 (lam (Fin.natAdd 5 (0 : Fin 5)) - lam (Fin.castAdd 5 (0 : Fin 5))) (by rw [map_sub]; exact h0)
    rw [map_sub, h_step_12415, h_step_51894] at this; exact this
  have hΔ : aeval η (AuxNs359 z m) ≠ 0 := by
    intro h0
    have := transfer h_step_15831 _ h0
    simp only [AuxNs359, map_prod] at this
    obtain ⟨j, hj, hj0⟩ := Finset.prod_eq_zero_iff.1 this
    exact (hSt.2.2.2.2 j (by simpa [aux_sym_6156] using hj)).2 hj0
  have h_step_22072 : aux_sym_10153 z lam m η ≠ 0 := mul_ne_zero (mul_ne_zero hΔ h_step_44911) h_step_52748
  obtain ⟨aux_sym_1545, hnl, -⟩ := aux_sym_8266.M.aux_lem_15849 aux_sym_9700 (d w) Y h_step_44911
  have hC := h_step_11643 F aux_sym_9700 z δ ξ lam mu m η (by omega) hSt.2.1 hSt.2.2.2.1 h_step_15831 h_step_22072
  have aux_sym_3418 : ∀ k φ ψ, φ ∈ aux_sym_2504 z δ lam m η k → ψ ∈ aux_sym_2504 z δ lam m η k → φ + ψ ∈ aux_sym_2504 z δ lam m η k :=
    fun k φ ψ h1 h2 => ((hC.1 k).2 φ ψ h1 h2).1
  have h_step_1571 : ∀ k φ, φ ∈ aux_sym_2504 z δ lam m η k → -φ ∈ aux_sym_2504 z δ lam m η k :=
    fun k φ h => ((hC.1 k).2 φ φ h h).2
  have aux_sym_4260 : ∀ k φ ψ, φ ∈ aux_sym_2504 z δ lam m η k → ψ ∈ aux_sym_2504 z δ lam m η k → φ - ψ ∈ aux_sym_2504 z δ lam m η k :=
    fun k φ ψ h1 h2 => by rw [sub_eq_add_neg]; exact aux_sym_3418 k _ _ h1 (h_step_1571 k _ h2)
  have h_step_21767 : ∀ k, (0 : aux_sym_9700) ∈ aux_sym_2504 z δ lam m η k := fun k => (hC.1 k).1
  have aux_sym_3982 : ∀ k k' φ, k ≤ k' → φ ∈ aux_sym_2504 z δ lam m η k → φ ∈ aux_sym_2504 z δ lam m η k' :=
    fun k k' φ h hφ => hC.2.2.1 k k' h hφ
  have aux_sym_3805 : ∀ k k' k'' φ ψ, φ ∈ aux_sym_2504 z δ lam m η k → ψ ∈ aux_sym_2504 z δ lam m η k' → k + k' ≤ k'' →
      φ * ψ ∈ aux_sym_2504 z δ lam m η k'' := fun k k' k'' φ ψ h1 h2 h3 => aux_sym_3982 _ _ _ h3 (hC.2.1 k k' φ ψ h1 h2)
  have h_step_28777 : ∀ k φ, φ ∈ aux_sym_2504 z δ lam m η k → aux_sym_4684 φ ∈ aux_sym_2504 z δ lam m η (k + 2) := fun k φ h => by
    rw [h_step_12493]; exact hC.2.2.2 (d w) w hwz (h_step_35907 w hwz) k φ h
  have h_step_44252 : ∀ (c : ℚ) k, algebraMap ℚ aux_sym_9700 c ∈ aux_sym_2504 z δ lam m η k := fun c k =>
    aux_sym_3982 0 k _ (Nat.zero_le _) ⟨C c, by simp, by simp⟩
  have h_step_32984 : ∀ j, (lam j).totalDegree ≤ 1 := fun j => (hSt.2.1.1 j).1.totalDegree_le
  have h_step_38024 : (AuxNs261 ℤ).totalDegree ≤ 3 := by
    unfold AuxNs261 auxDef_14107 auxDef_12785; exact le_trans (aux_lem_7426 (aux_lem_21514 3 (aux_decl_278 _)) (aux_lem_21514 2 (aux_decl_278 _))) (by norm_num)
  have h_step_43949 : (AuxNs359 z m).totalDegree ≤ 10 * δ := by
    refine (totalDegree_finsetProd _ _).trans ?_
    refine le_trans (Finset.sum_le_sum fun j hj =>
      ((aux_sym_8266.E.AuxNs939.aux_sym_6705 j (m j)).trans (Nat.sub_le _ _)).trans
        (hSt.2.2.2.1 j (by simpa [aux_sym_6156] using hj)).2.1) ?_
    rw [Finset.sum_const, smul_eq_mul]
    exact Nat.mul_le_mul_right _ ((Finset.card_le_univ _).trans (by simp))
  have hby : (bind₁ (fun j => lam (Fin.castAdd 5 j)) (AuxNs261 ℤ)).totalDegree ≤ 3 :=
    (mvpoly_le_lem_20 _ (fun j => h_step_32984 _) _).trans h_step_38024
  have hbq : (bind₁ (fun j => lam (Fin.natAdd 5 j)) (AuxNs261 ℤ)).totalDegree ≤ 3 :=
    (mvpoly_le_lem_20 _ (fun j => h_step_32984 _) _).trans h_step_38024
  set h_step_29610 := AuxNs359 z m * bind₁ (fun j => lam (Fin.castAdd 5 j)) (AuxNs261 ℤ) *
    bind₁ (fun j => lam (Fin.natAdd 5 j)) (AuxNs261 ℤ) with h_step_7866
  have h_step_21400 : aeval η h_step_29610 = aux_sym_10153 z lam m η := by
    simp only [h_step_7866, map_mul, aeval_bind₁, aux_sym_10153]; rfl
  have h_step_26985 : h_step_29610.totalDegree ≤ 10 * δ + 6 := (aux_lem_23233 (aux_lem_23233 h_step_43949 hby) hbq).trans (by omega)
  have fint : ∀ p : MvPolynomial (Fin 10) ℤ, p.totalDegree ≤ 19 * δ → aeval η p ∈ aux_sym_2504 z δ lam m η 1 := by
    intro p hp
    refine ⟨map (algebraMap ℤ ℚ) (p * h_step_29610), (aux_le_lem_4379 _ _).trans ((aux_lem_23233 hp h_step_26985).trans (by omega)), ?_⟩
    rw [aeval_map_algebraMap, map_mul, h_step_21400, pow_one, mul_div_assoc, div_self h_step_22072, mul_one]
  have h_step_40752 : Y 1 ∈ aux_sym_2504 z δ lam m η 1 := fint _ ((h_step_32984 _).trans (by omega))
  have h_step_8187 : Q 1 ∈ aux_sym_2504 z δ lam m η 1 := fint _ ((h_step_32984 _).trans (by omega))
  have aux_sym_799 : Q 0 - Y 0 ∈ aux_sym_2504 z δ lam m η 1 := by
    have := fint (lam (Fin.natAdd 5 (0 : Fin 5)) - lam (Fin.castAdd 5 (0 : Fin 5))) ((aux_lem_7426 (h_step_32984 _) (h_step_32984 _)).trans (by omega))
    rwa [map_sub] at this
  have h_step_34621 : aeval Q (AuxNs261 ℤ) ∈ aux_sym_2504 z δ lam m η 1 := by
    have := fint _ (hbq.trans (by omega)); rwa [aeval_bind₁] at this
  choose G hG using h_step_15314 F aux_sym_9700 z δ ξ m η (d w) w (by omega) hSt.2.2.2.1 h_step_15831 hΔ hwz (h_step_35907 w hwz)
  have aux_sym_2511 : ∀ p : MvPolynomial (Fin 10) ℤ, p.totalDegree ≤ 1 → aux_sym_4684 (aeval η p) ∈ aux_sym_2504 z δ lam m η 1 := by
    intro p hp
    refine ⟨(∑ j, map (algebraMap ℤ ℚ) (pderiv j p) * G j) *
      map (algebraMap ℤ ℚ) (bind₁ (fun j => lam (Fin.castAdd 5 j)) (AuxNs261 ℤ) *
        bind₁ (fun j => lam (Fin.natAdd 5 j)) (AuxNs261 ℤ)), ?_, ?_⟩
    · refine (aux_lem_23233 ((totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ =>
        aux_lem_23233 ((aux_le_lem_4379 _ _).trans ((aux_sym_8266.E.AuxNs939.aux_sym_6705 j p).trans (Nat.sub_le _ _)))
          (hG j).1)) ((aux_le_lem_4379 _ _).trans (aux_lem_23233 hby hbq))).trans ?_
      nlinarith
    · rw [pow_one, eq_div_iff h_step_22072, ← h_step_21400, h_step_12493, mvpoly_aeval_eq_of_derivation_lem_24]
      simp only [h_step_7866, map_mul, map_sum, aeval_map_algebraMap, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← (hG j).2]; ring
  have h_step_26276 : aux_sym_4684 (Y 0) ∈ aux_sym_2504 z δ lam m η 1 := aux_sym_2511 _ (h_step_32984 _)
  have h_step_9566 : aux_sym_4684 (Q 0) ∈ aux_sym_2504 z δ lam m η 1 := aux_sym_2511 _ (h_step_32984 _)
  have hBK : ∀ Z : Fin 5 → aux_sym_9700, 2 * Z 0 * (Z 0 - 1) * Z 1 = 1 → Z 1 ∈ aux_sym_2504 z δ lam m η 1 →
      ∀ a b, aux_sym_10372 (Z 0) a b ∈ aux_sym_2504 z δ lam m η 1 := by
    intro Z aux_sym_5944 aux_sym_1266 a b
    rw [← aeval_eq_lem_27 nu hQ aux_sym_5944]
    have hc : Z 1 * Z 0 * (Z 0 - 1) = 1 / 2 := by linear_combination aux_sym_5944 / 2
    have h2 : (2 : aux_sym_9700) ∈ aux_sym_2504 z δ lam m η 0 := by simpa using h_step_44252 2 0
    have hh : (2⁻¹ : aux_sym_9700) ∈ aux_sym_2504 z δ lam m η 1 := by simpa using h_step_44252 2⁻¹ 1
    have h1 : (1 : aux_sym_9700) ∈ aux_sym_2504 z δ lam m η 1 := by simpa using h_step_44252 1 1
    fin_cases a <;> fin_cases b <;> simp [aux_sym_2822, matrixDef_123, aux_sym_2453, aux_sym_2906, aux_sym_6285, hc] <;>
      (first | exact h_step_21767 1 | exact aux_sym_1266 | exact h_step_1571 1 _ hh | exact h_step_1571 1 _ h1 |
        exact aux_sym_3805 0 1 1 _ _ h2 aux_sym_1266 (by norm_num))
  have h_step_19676 := hBK Y h_step_52497 h_step_40752
  have h_step_22959 := hBK Q hrq h_step_8187
  have hnab : ∀ Z : Fin 5 → aux_sym_9700, (∀ a b, aux_sym_10372 (Z 0) a b ∈ aux_sym_2504 z δ lam m η 1) → aux_sym_4684 (Z 0) ∈ aux_sym_2504 z δ lam m η 1 →
      ∀ k (v : Fin 3 → aux_sym_9700), (∀ r, v r ∈ aux_sym_2504 z δ lam m η k) → ∀ r, aux_sym_1652 aux_sym_4684 (Z 0) v r ∈ aux_sym_2504 z δ lam m η (k + 2) := by
    intro Z hB aux_sym_6653 k v aux_sym_6589 r
    simp only [aux_sym_1652, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    refine aux_sym_4260 _ _ _ (h_step_28777 k _ (aux_sym_6589 r)) (aux_sym_3805 1 (k + 1) _ _ _ aux_sym_6653 (aux_sym_3418 _ _ _ (aux_sym_3418 _ _ _
      (aux_sym_3805 1 k _ _ _ (hB r 0) (aux_sym_6589 0) (by omega)) (aux_sym_3805 1 k _ _ _ (hB r 1) (aux_sym_6589 1) (by omega)))
      (aux_sym_3805 1 k _ _ _ (hB r 2) (aux_sym_6589 2) (by omega))) (by omega))
  have h_step_46286 : ∀ (M : Matrix (Fin 3) (Fin 3) aux_sym_9700) (aux_sym_5270 aux_sym_5336 aux_sym_5555 : ℕ), (∀ a, M a 0 ∈ aux_sym_2504 z δ lam m η aux_sym_5270) →
      (∀ a, M a 1 ∈ aux_sym_2504 z δ lam m η aux_sym_5336) → (∀ a, M a 2 ∈ aux_sym_2504 z δ lam m η aux_sym_5555) →
      M.det ∈ aux_sym_2504 z δ lam m η (aux_sym_5270 + aux_sym_5336 + aux_sym_5555) := by
    intro M aux_sym_5270 aux_sym_5336 aux_sym_5555 h0 h1 h2
    have aux_sym_9222 : ∀ (x y u : aux_sym_9700) (aux_sym_5702 aux_sym_1352 aux_sym_5653 : ℕ), x ∈ aux_sym_2504 z δ lam m η aux_sym_5702 → y ∈ aux_sym_2504 z δ lam m η aux_sym_1352 →
        u ∈ aux_sym_2504 z δ lam m η aux_sym_5653 → aux_sym_5702 + aux_sym_1352 + aux_sym_5653 = aux_sym_5270 + aux_sym_5336 + aux_sym_5555 → x * y * u ∈ aux_sym_2504 z δ lam m η (aux_sym_5270 + aux_sym_5336 + aux_sym_5555) :=
      fun x y u aux_sym_5702 aux_sym_1352 aux_sym_5653 hx hy hu he => aux_sym_3805 (aux_sym_5702 + aux_sym_1352) aux_sym_5653 _ _ _ (aux_sym_3805 aux_sym_5702 aux_sym_1352 _ _ _ hx hy le_rfl) hu (by omega)
    rw [Matrix.det_fin_three]
    refine aux_sym_4260 _ _ _ (aux_sym_3418 _ _ _ (aux_sym_3418 _ _ _ (aux_sym_4260 _ _ _ (aux_sym_4260 _ _ _ ?_ ?_) ?_) ?_) ?_) ?_
    · exact aux_sym_9222 _ _ _ aux_sym_5270 aux_sym_5336 aux_sym_5555 (h0 0) (h1 1) (h2 2) rfl
    · exact aux_sym_9222 _ _ _ aux_sym_5270 aux_sym_5555 aux_sym_5336 (h0 0) (h2 1) (h1 2) (by omega)
    · exact aux_sym_9222 _ _ _ aux_sym_5336 aux_sym_5270 aux_sym_5555 (h1 0) (h0 1) (h2 2) (by omega)
    · exact aux_sym_9222 _ _ _ aux_sym_5336 aux_sym_5555 aux_sym_5270 (h1 0) (h2 1) (h0 2) (by omega)
    · exact aux_sym_9222 _ _ _ aux_sym_5555 aux_sym_5270 aux_sym_5336 (h2 0) (h0 1) (h1 2) (by omega)
    · exact aux_sym_9222 _ _ _ aux_sym_5555 aux_sym_5336 aux_sym_5270 (h2 0) (h1 1) (h0 2) (by omega)
  have h_step_28705 := h_step_40739 F (auxDef_2825 y q) z δ ξ lam mu m aux_sym_9700 η (d i) i hδ hSt h_step_15831 h_step_22072 hi (h_step_35907 i hi)
  have h_step_27243 : ∀ r, n r ∈ aux_sym_2504 z δ lam m η 1 := h_step_28705.1 n hn
  have h_step_21047 : ∀ r, n' r ∈ aux_sym_2504 z δ lam m η 1 := h_step_28705.2 n' hn'
  have c1 := hnab Y h_step_19676 h_step_26276 1 n h_step_27243
  have c2 := hnab Y h_step_19676 h_step_26276 _ _ c1
  have aux_sym_10146 := hnab Y h_step_19676 h_step_26276 _ _ c2
  have h_step_17152 := hnab Q h_step_22959 h_step_9566 1 n' h_step_21047
  have h_step_50428 := hnab Q h_step_22959 h_step_9566 _ _ h_step_17152
  have h_step_38829 := hnab Q h_step_22959 h_step_9566 _ _ h_step_50428
  have h_step_23637 : (aux_sym_3295 aux_sym_4684 (Y 0) n).det ∈ aux_sym_2504 z δ lam m η 9 :=
    h_step_46286 _ 1 3 5 (fun a => by simpa [aux_sym_3295] using h_step_27243 a) (fun a => by simpa [aux_sym_3295] using c1 a)
      (fun a => by simpa [aux_sym_3295] using c2 a)
  have h_step_48017 : ∀ r, ((aux_sym_3295 aux_sym_4684 (Y 0) n).det • aux_sym_1652 aux_sym_4684 (Q 0) (aux_sym_1652 aux_sym_4684 (Q 0) (aux_sym_1652 aux_sym_4684 (Q 0) n')) -
      (aux_sym_3295 aux_sym_4684 (Q 0) n').mulVec ((aux_sym_3295 aux_sym_4684 (Y 0) n).adjugate.mulVec
        (aux_sym_1652 aux_sym_4684 (Y 0) (aux_sym_1652 aux_sym_4684 (Y 0) (aux_sym_1652 aux_sym_4684 (Y 0) n))))) r ∈ aux_sym_2504 z δ lam m η 16 := by
    intro r
    rw [← Matrix.cramer_eq_adjugate_mulVec]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.cramer_apply]
    refine aux_sym_4260 _ _ _ (aux_sym_3805 9 7 _ _ _ h_step_23637 (h_step_38829 r) le_rfl) (aux_sym_3418 _ _ _ (aux_sym_3418 _ _ _ ?_ ?_) ?_)
    · refine aux_sym_3805 1 15 _ _ _ (by simpa [aux_sym_3295] using h_step_21047 r) (h_step_46286 _ 7 3 5 ?_ ?_ ?_) le_rfl <;>
        intro a <;> simp [Matrix.updateCol_apply, aux_sym_3295] <;> first | exact aux_sym_10146 a | exact c1 a | exact c2 a
    · refine aux_sym_3805 3 13 _ _ _ (by simpa [aux_sym_3295] using h_step_17152 r) (h_step_46286 _ 1 7 5 ?_ ?_ ?_) le_rfl <;>
        intro a <;> simp [Matrix.updateCol_apply, aux_sym_3295] <;> first | exact aux_sym_10146 a | exact h_step_27243 a | exact c2 a
    · refine aux_sym_3805 5 11 _ _ _ (by simpa [aux_sym_3295] using h_step_50428 r) (h_step_46286 _ 1 3 7 ?_ ?_ ?_) le_rfl <;>
        intro a <;> simp [Matrix.updateCol_apply, aux_sym_3295] <;> first | exact aux_sym_10146 a | exact h_step_27243 a | exact c1 a
  have hε := h_step_6881 F aux_sym_9700 z δ ξ lam mu m η w hw hδ hSt.2.1 hSt.2.2.2.1 h_step_15831 h_step_22072 nu π h_step_9001
  have h_step_41701 : ∀ φ (k : ℕ), φ ∈ aux_sym_2504 z δ lam m η k → k ≤ 20 → φ ≠ 0 →
      ((-(auxDef_7537 δ : ℤ) : ℤ) : WithTop ℤ) ≤ nu φ ∧ nu φ ≤ (((auxDef_7537 δ : ℕ) : ℤ) : WithTop ℤ) :=
    fun φ k h hk aux_sym_8036 => hε φ (aux_sym_3982 k 20 φ hk h) aux_sym_8036
  have hnb : ∀ r, aux_sym_10637 nu (-((auxDef_7537 δ : ℕ) : ℤ)) (n r) := by
    intro r
    by_cases h0 : n r = 0
    · rw [h0]; exact aux_sym_9741 nu _
    · exact (h_step_41701 _ 1 (h_step_27243 r) (by norm_num) h0).1
  have h_step_10179 : AuxNs1802 (η w) aux_sym_4684 (Y 0) := ⟨aux_sym_6778, hfin, by rw [h_step_12493]; exact h_step_54001, (aux_sym_8036 Y h_step_52497).1, (aux_sym_8036 Y h_step_52497).2⟩
  have h_step_5008 := aux_sym_8266.M.aux_lem_11475 (intermediateFieldDef_78 z η) aux_sym_9700 (η w) aux_sym_4684 (Y 0) h_step_10179 n aux_sym_1930
  have h_step_7403 : aeval Q (AuxNs261 ℚ) = aeval Q (AuxNs261 ℤ) := by simp [AuxNs261, auxDef_14107, auxDef_12785]
  have hrk : e ≤ δ ^ 10 := hrank
  have hμ : δ ^ 28 = δ * δ ^ 27 := by ring
  have h_step_1127 : δ ^ 10 ≤ δ ^ 27 := Nat.pow_le_pow_right (by omega) (by norm_num)
  refine aux_lem_6149 nu hQ aux_sym_4684 π h_step_9001.2.2 hy hq ht h_step_52497 hrq (auxDef_7947 δ) ?_ hg (d i) (d w) h_step_12493.symm e (auxDef_7537 δ)
    (auxDef_7537 δ) (auxDef_7537 δ) (auxDef_7537 δ) (auxDef_7537 δ) (aux_sym_7917 i hi) (aux_sym_7917 w hwz) n n' aux_sym_1545 hn hn' hnl hnb ?_ ?_ h_step_5008
    ?_ ?_ ?_ ?_
  · unfold auxDef_7947; exact le_trans (by omega) (Nat.le_self_pow (by norm_num) δ)
  · rw [h_step_7403]; exact_mod_cast (h_step_41701 _ 1 h_step_34621 (by norm_num) h_step_52748).2
  · exact_mod_cast (h_step_41701 _ 1 aux_sym_799 (by norm_num) htne).2
  · exact_mod_cast (h_step_41701 _ 9 h_step_23637 (by norm_num) h_step_5008).2
  · intro r h_step_19245; exact_mod_cast (h_step_41701 _ 16 (h_step_48017 r) (by norm_num) h_step_19245).2
  · intro Ψ hΨ
    exact aux_sym_8266.M.aux_lem_30737 (intermediateFieldDef_78 z η) aux_sym_9700 (η w) aux_sym_4684 (Y 0) (Q 0) h_step_10179 (aux_sym_8036 Q hrq).1 (aux_sym_8036 Q hrq).2 Ψ hΨ
  · have hA : 1024 * δ ^ 27 ≤ δ ^ 28 := by rw [hμ]; exact Nat.mul_le_mul_right _ hδ
    have hp : 0 < δ ^ 27 := by positivity
    unfold auxDef_7947 auxDef_7537; linarith

end Main

end

end aux_sym_8266.M.AuxNs5747
