import Mathlib
import Proofs.AbelianHeights.MatrixLinearGradedNs4BasicAbelianHeightsEq
import Proofs.CombinatoricsGraph.MatrixLinearNs1864ZmodLtPred8
import Proofs.ComplexAnalytic.PolynomialRingsNs408AbelianHeightsEq
import Proofs.AbelianHeights.PolynomialRingsNs408AbelianHeightsEq

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AbelianHeightsNs446.MatrixLinearNs1640.MatrixLinearGradedNs4

open AbelianHeightsNs446.MatrixLinearNs1640 AbelianHeightsNs446.MatrixLinearNs1640.Z

noncomputable section

section PowerSeries

variable {m : ℕ}

def IsAbelianHeightsEqZeroPred14 (f : MvPowerSeries (Fin m) ℂ) (j : ℕ) : MvPowerSeries (Fin m) ℂ :=
  fun d => if ∀ i : Fin m, (i : ℕ) < j → d i = 0 then f d else 0

theorem abelian_heights_eq_zero_lem_120 (f : MvPowerSeries (Fin m) ℂ) : IsAbelianHeightsEqZeroPred14 f 0 = f := by
  funext d
  simp [IsAbelianHeightsEqZeroPred14]

theorem abelian_heights_eq_zero_lem_212 (f : MvPowerSeries (Fin m) ℂ) (hf : f ∈ idealDef_180 m) : IsAbelianHeightsEqZeroPred14 f m = 0 := by
  funext d
  simp only [IsAbelianHeightsEqZeroPred14]
  split_ifs with hd
  · have : d = 0 := by
      ext i
      exact hd i i.2
    subst this
    have := hf
    simp only [idealDef_180, RingHom.mem_ker] at this
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff] at this
    exact this
  · rfl

theorem abelian_heights_dvd_lem_174 (f : MvPowerSeries (Fin m) ℂ) (j : Fin m) :
    MvPowerSeries.X j ∣ IsAbelianHeightsEqZeroPred14 f j - IsAbelianHeightsEqZeroPred14 f (j + 1) := by
  rw [MvPowerSeries.X_dvd_iff]
  intro d hd
  rw [map_sub, MvPowerSeries.coeff_apply, MvPowerSeries.coeff_apply]
  simp only [IsAbelianHeightsEqZeroPred14]
  have e : (∀ i : Fin m, (i : ℕ) < j → d i = 0) ↔ (∀ i : Fin m, (i : ℕ) < j + 1 → d i = 0) := by
    constructor
    · intro h i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
      · exact h i hi
      · rw [show i = j from Fin.ext hi]
        exact hd
    · intro h i hi
      exact h i (by omega)
  by_cases h1 : ∀ i : Fin m, (i : ℕ) < j → d i = 0
  · rw [if_pos h1, if_pos (e.mp h1), sub_self]
  · rw [if_neg h1, if_neg (fun h => h1 (e.mpr h)), sub_self]

theorem coeff_eq_lem_914 (j : Fin m) (q : MvPowerSeries (Fin m) ℂ) :
    MvPowerSeries.coeff (Finsupp.single j 1) (MvPowerSeries.X j * q) =
      MvPowerSeries.constantCoeff q := by
  rw [MvPowerSeries.X_def, MvPowerSeries.coeff_monomial_mul, if_pos le_rfl, tsub_self, one_mul,
    MvPowerSeries.coeff_zero_eq_constantCoeff]

theorem sum_eq_lem_1494 (f : MvPowerSeries (Fin m) ℂ) (hf : f ∈ idealDef_180 m) :
    ∃ q : Fin m → MvPowerSeries (Fin m) ℂ, f = ∑ j, MvPowerSeries.X j * q j ∧
      ∀ j, MvPowerSeries.constantCoeff (q j) = MvPowerSeries.coeff (Finsupp.single j 1) f := by
  choose q hq using fun j : Fin m => abelian_heights_dvd_lem_174 f j
  refine ⟨q, ?_, fun j => ?_⟩
  · have h1 : ∑ j : Fin m, MvPowerSeries.X j * q j = ∑ j : Fin m, (IsAbelianHeightsEqZeroPred14 f j - IsAbelianHeightsEqZeroPred14 f (j + 1)) :=
      Finset.sum_congr rfl fun j _ => (hq j).symm
    rw [h1, Fin.sum_univ_eq_sum_range (fun j => IsAbelianHeightsEqZeroPred14 f j - IsAbelianHeightsEqZeroPred14 f (j + 1)) m,
      Finset.sum_range_sub', abelian_heights_eq_zero_lem_120, abelian_heights_eq_zero_lem_212 f hf, sub_zero]
  · rw [← coeff_eq_lem_914, ← hq j, map_sub, MvPowerSeries.coeff_apply,
      MvPowerSeries.coeff_apply]
    simp only [IsAbelianHeightsEqZeroPred14]
    have h1 : ∀ i : Fin m, (i : ℕ) < j → (Finsupp.single j 1 : Fin m →₀ ℕ) i = 0 := by
      intro i hi
      rw [Finsupp.single_apply, if_neg]
      intro e
      rw [e] at hi
      exact lt_irrefl _ hi
    have h2 : ¬ ∀ i : Fin m, (i : ℕ) < j + 1 → (Finsupp.single j 1 : Fin m →₀ ℕ) i = 0 := by
      intro h
      have := h j (Nat.lt_succ_self _)
      simp at this
    rw [if_pos h1, if_neg h2, sub_zero, MvPowerSeries.coeff_apply]

theorem coeff_eq_zero_lem_328 (j : Fin m) : (MvPowerSeries.X j : MvPowerSeries (Fin m) ℂ) ∈ idealDef_180 m := by
  simp [idealDef_180, RingHom.mem_ker, MvPowerSeries.constantCoeff_X]

theorem abelian_heights_mem_of_coeff_lem_2 (f : MvPowerSeries (Fin m) ℂ) (hf : f ∈ idealDef_180 m)
    (matrixLinearDef_1242 : ∀ j, MvPowerSeries.coeff (Finsupp.single j 1) f = 0) : f ∈ idealDef_180 m ^ 2 := by
  obtain ⟨q, rfl, hq⟩ := sum_eq_lem_1494 f hf
  refine Ideal.sum_mem _ fun j _ => ?_
  rw [pow_two]
  refine Ideal.mul_mem_mul (coeff_eq_zero_lem_328 j) ?_
  simp only [idealDef_180, RingHom.mem_ker]
  rw [hq j, matrixLinearDef_1242 j]

theorem abelian_heights_le_of_ideal_lem_8 (H : Ideal (MvPowerSeries (Fin m) ℂ)) (h2 : idealDef_180 m ≤ H ⊔ idealDef_180 m ^ 2) :
    ∀ k : ℕ, idealDef_180 m ≤ H ⊔ idealDef_180 m ^ k := by
  intro k
  induction k with
  | zero => rw [pow_zero, Ideal.one_eq_top, sup_top_eq]; exact le_top
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk
      rw [pow_one]
      exact le_sup_right
    calc idealDef_180 m ≤ H ⊔ idealDef_180 m ^ 2 := h2
      _ = H ⊔ idealDef_180 m * idealDef_180 m := by rw [pow_two]
      _ ≤ H ⊔ idealDef_180 m * (H ⊔ idealDef_180 m ^ k) := sup_le_sup_left (Ideal.mul_mono_right ih) _
      _ = H ⊔ (idealDef_180 m * H ⊔ idealDef_180 m * idealDef_180 m ^ k) := by rw [Ideal.mul_sup]
      _ ≤ H ⊔ idealDef_180 m ^ (k + 1) := by
        refine sup_le le_sup_left (sup_le ?_ ?_)
        · exact le_sup_of_le_left Ideal.mul_le_right
        · rw [← pow_succ']
          exact le_sup_right

end PowerSeries

section Ideals

variable {R : Type} [CommRing R]

theorem matrix_linear_le_lem_2394 (H B : Ideal R) : ∀ N : ℕ, 1 ≤ N → (H ⊔ B) ^ N ≤ H ^ N ⊔ B := by
  intro N hN
  induction N with
  | zero => omega
  | succ N ih =>
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · subst h0
      simp
    calc (H ⊔ B) ^ (N + 1) = (H ⊔ B) ^ N * (H ⊔ B) := pow_succ _ _
      _ ≤ (H ^ N ⊔ B) * (H ⊔ B) := Ideal.mul_mono_left (ih h0)
      _ ≤ H ^ (N + 1) ⊔ B := by
        rw [Ideal.sup_mul, Ideal.mul_sup, Ideal.mul_sup, ← pow_succ]
        exact sup_le (sup_le le_sup_left (le_sup_of_le_right Ideal.mul_le_right))
          (le_sup_of_le_right (sup_le Ideal.mul_le_left Ideal.mul_le_left))

open Pointwise in
theorem submodule_abs_le_lem_2 {ι : Type} [Fintype ι] [DecidableEq ι] (hh : ι → R) (c n : ℕ) (hc : 1 ≤ c)
    (hn : Fintype.card ι * (c - 1) < n) :
    Ideal.span (Set.range hh) ^ n ≤ Ideal.span (Set.range fun i => hh i ^ c) := by
  have e : Ideal.span (Set.range hh) ^ n = Submodule.span R (Set.range hh ^ n) :=
    Submodule.span_pow _ n
  rw [e]
  refine Submodule.span_le.mpr ?_
  intro a ha
  obtain ⟨f, rfl⟩ := Set.mem_pow.mp ha
  have hf : ∀ x : Fin n, ∃ y, hh y = (f x : R) := fun x => (f x).2
  choose g hg using hf
  rw [List.prod_ofFn]
  have e2 : ∏ x : Fin n, (f x : R) = ∏ x : Fin n, hh (g x) :=
    Finset.prod_congr rfl fun x _ => (hg x).symm
  rw [e2]
  have hcard : Fintype.card ι * (c - 1) < Fintype.card (Fin n) := by simpa using hn
  obtain ⟨y, hy⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card g hcard
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun x => g x = y)]
  have matrix_linear_eq_lem_9940 : ∏ x ∈ Finset.univ.filter (fun x => g x = y), hh (g x) =
      hh y ^ (Finset.univ.filter (fun x => g x = y)).card := by
    rw [Finset.prod_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2], Finset.prod_const]
  rw [matrix_linear_eq_lem_9940]
  have matrix_linear_eq_lem_662 : hh y ^ (Finset.univ.filter (fun x => g x = y)).card =
      hh y ^ c * hh y ^ ((Finset.univ.filter (fun x => g x = y)).card - c) := by
    rw [← pow_add]
    congr 1
    omega
  rw [matrix_linear_eq_lem_662, mul_assoc]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨y, rfl⟩)

end Ideals

section Exp

variable {l : ℂ} (Λ : AbelianHeightsNs22 l) {m : ℕ} (u : Fin m → Fin 4 → ℂ)

theorem abelian_heights_eq_lem_26 (L : List (Fin m)) (b : MatrixLinearNs2040) :
    (L.foldr (fun j g => (⇑(Λ.val_iff_lem_160 (u j)))^[(0 : Fin m →₀ ℕ) j] ∘ g) id) b = b := by
  induction L with
  | nil => rfl
  | cons j L ih =>
    rw [List.foldr_cons, Function.comp_apply, ih, Finsupp.coe_zero, Pi.zero_apply,
      Function.iterate_zero, id]

theorem abelian_heights_mem_lem_74 (k : Fin m) (L : List (Fin m)) (hL : L.Nodup) (b : MatrixLinearNs2040) :
    (L.foldr (fun j g => (⇑(Λ.val_iff_lem_160 (u j)))^[(Finsupp.single k 1 : Fin m →₀ ℕ) j] ∘ g) id) b =
      if k ∈ L then Λ.val_iff_lem_160 (u k) b else b := by
  induction L with
  | nil => simp
  | cons j L ih =>
    rw [List.foldr_cons, Function.comp_apply, ih (List.nodup_cons.mp hL).2]
    by_cases hjk : j = k
    · subst hjk
      have hk : j ∉ L := (List.nodup_cons.mp hL).1
      rw [if_neg hk, if_pos List.mem_cons_self, Finsupp.single_eq_same, Function.iterate_one]
    · have h0 : (Finsupp.single k 1 : Fin m →₀ ℕ) j = 0 := by
        rw [Finsupp.single_apply, if_neg (Ne.symm hjk)]
      rw [h0, Function.iterate_zero, id]
      by_cases h_lt_hyp_880 : k ∈ L
      · rw [if_pos h_lt_hyp_880, if_pos (List.mem_cons_of_mem _ h_lt_hyp_880)]
      · rw [if_neg h_lt_hyp_880, if_neg]
        intro hk
        rcases List.mem_cons.mp hk with hk | hk
        · exact hjk hk.symm
        · exact h_lt_hyp_880 hk

theorem mvpoly_poly_eq_lem_1712 (w : Fin 4 → ℂ) (b : MatrixLinearNs2040) :
    MvPowerSeries.constantCoeff (mvpolyPolyIdealDef_64 Λ u w b) = MvPolynomial.aeval (Λ.IsSuppAbsLePred w) b := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff, MvPowerSeries.coeff_apply]
  simp only [mvpolyPolyIdealDef_64, matrixLinearDef_488, matrixLinearDef_680, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [abelian_heights_eq_lem_26]
  simp

theorem mvpoly_poly_coeff_eq_lem_54 (w : Fin 4 → ℂ) (b : MatrixLinearNs2040) (k : Fin m) :
    MvPowerSeries.coeff (Finsupp.single k 1) (mvpolyPolyIdealDef_64 Λ u w b) =
      MvPolynomial.aeval (Λ.IsSuppAbsLePred w) (Λ.val_iff_lem_160 (u k) b) := by
  rw [MvPowerSeries.coeff_apply]
  simp only [mvpolyPolyIdealDef_64, matrixLinearDef_488, matrixLinearDef_680, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [abelian_heights_mem_lem_74 Λ u k _ (List.nodup_finRange m), if_pos (List.mem_finRange k)]
  have : ∏ j : Fin m, (((Finsupp.single k 1 : Fin m →₀ ℕ) j).factorial : ℂ) = 1 := by
    refine Finset.prod_eq_one fun j _ => ?_
    rw [Finsupp.single_apply]
    split_ifs <;> simp
  rw [this, inv_one, one_mul]

theorem abelian_heights_eq_lem_94 (w : Fin 4 → ℂ) (a b : MatrixLinearNs2040) (c : ℕ) :
    mvpolyPolyIdealDef_64 Λ u w (a * b ^ c) = mvpolyPolyIdealDef_64 Λ u w a * mvpolyPolyIdealDef_64 Λ u w b ^ c := by
  show MatrixLinearNs1864.combinatoricsGraphDef_582 _ _ (a * b ^ c) =
    MatrixLinearNs1864.combinatoricsGraphDef_582 _ _ a * MatrixLinearNs1864.combinatoricsGraphDef_582 _ _ b ^ c
  rw [map_mul, map_pow]

end Exp

section Points

variable {l : ℂ} (Λ : AbelianHeightsNs22 l)

theorem abelian_heights_eq_lem_598 (z : Fin 4 → ℂ) (i : Fin 4) : Λ.IsSuppAbsLePred z (Fin.castAdd 4 i) = Λ.abelianHeightsDef_14 i (z i) := by
  unfold AbelianHeightsNs22.IsSuppAbsLePred
  exact Fin.addCases_left _

theorem abelian_heights_mem_lem_106 (z : Fin 4 → ℂ) (i : Fin 4) : Λ.IsSuppAbsLePred z (Fin.natAdd 4 i) = Λ.derivDef_4 i (z i) := by
  unfold AbelianHeightsNs22.IsSuppAbsLePred
  exact Fin.addCases_right _

theorem abelian_heights_eq_lem_72 (i : Fin 4) (x t : ℂ) (ht : t ∈ (Λ.core_arithmetic_eq_lem_17920 i).lattice) :
    Λ.abelianHeightsDef_14 i (x + t) = Λ.abelianHeightsDef_14 i x := by
  simp only [AbelianHeightsNs22.abelianHeightsDef_14]
  rw [PeriodPair.weierstrassP_add_coe (Λ.core_arithmetic_eq_lem_17920 i) x ⟨t, ht⟩]

theorem abelian_heights_mem_lem_32 (hinj : IsDerivMemPred4) (L : PeriodPair) (a b : ℂ) (ha : a ∉ L.lattice) (hb : b ∉ L.lattice)
    (hab : PeriodPair.weierstrassP L a = PeriodPair.weierstrassP L b) :
    a - b ∈ L.lattice ∨ a + b ∈ L.lattice := by
  have h1 := L.derivWeierstrassP_sq a ha
  have h2 := L.derivWeierstrassP_sq b hb
  rw [hab] at h1
  have : (PeriodPair.derivWeierstrassP L a - PeriodPair.derivWeierstrassP L b) *
      (PeriodPair.derivWeierstrassP L a + PeriodPair.derivWeierstrassP L b) = 0 := by
    linear_combination h1 - h2
  rcases mul_eq_zero.mp this with h | h
  · exact Or.inl (hinj L a b ha hb hab (by linear_combination h))
  · right
    have hnb : -b ∉ L.lattice := fun hh => hb (by simpa using L.lattice.neg_mem hh)
    have := hinj L a (-b) ha hnb (by rw [L.weierstrassP_neg]; exact hab)
      (by rw [L.derivWeierstrassP_neg]; linear_combination h)
    simpa using this

def IsAbsLePred118 (v γ p1 : Fin 4 → ℂ) (Γ : Finset (Fin 4 → ℂ)) (i : Fin 4) : Finset ℂ :=
  insert (-v i) (insert (γ i + p1 i)
    (Γ.image (fun g => γ i - g i) ∪ Γ.image (fun g => 2 * p1 i + γ i + g i)))

variable (p : Ideal MatrixLinearNs2040) {J : Finset (Fin 4)} (h : IsCompl (absDef_26 J) (Stab Λ p))
  (Γ : Finset (Fin 4 → ℂ)) (p1 γ la : Fin 4 → ℂ)

theorem abelian_heights_mem_of_mvpoly_poly_lem_6 (hV0 : ∀ (i : Fin 4) (c : ℂ), convexMeasureDef_152 i - MvPolynomial.C c ∈ p → ∀ w ∈ Stab Λ p, w i = 0)
    (hΓ : ∀ g ∈ Γ, ∃ la ∈ Λ.MatrixLinearNs596, proj h la = g) (hG : GeneralPosition Λ p J Γ p1) (hla : la ∈ Λ.MatrixLinearNs596)
    (hγ : proj h la = γ) (i : Fin 4) (t : ℂ) (ht : t ∈ IsAbsLePred118 (la - γ) γ p1 Γ i)
    (hφ : convexMeasureDef_152 i - MvPolynomial.C (Λ.abelianHeightsDef_14 i t) ∈ p) : t ∈ (Λ.core_arithmetic_eq_lem_17920 i).lattice := by
  have hw := hV0 i _ hφ
  have h_step_hyp_7594 : ∀ g ∈ Γ, g i ∈ (Λ.core_arithmetic_eq_lem_17920 i).lattice := by
    intro g hg
    obtain ⟨la', h_step_hyp_49148, rfl⟩ := hΓ g hg
    have h0 := hw _ (abelian_heights_mem_of_submodule_lem h la').2
    rw [Pi.sub_apply, sub_eq_zero] at h0
    rw [← h0]
    exact h_step_hyp_49148 i (Set.mem_univ i)
  have abs_sum_le_lem_246 : (la - γ) i = 0 := hw _ (by rw [← hγ]; exact (abelian_heights_mem_of_submodule_lem h la).2)
  have h_le_hyp_1166 : γ i ∈ (Λ.core_arithmetic_eq_lem_17920 i).lattice := by
    rw [Pi.sub_apply, sub_eq_zero] at abs_sum_le_lem_246
    rw [← abs_sum_le_lem_246]
    exact hla i (Set.mem_univ i)
  have hp1 : i ∉ J → p1 i = 0 := fun hi => hG.1 i hi
  simp only [IsAbsLePred118, Finset.mem_insert, Finset.mem_union, Finset.mem_image] at ht
  rcases ht with rfl | rfl | ⟨g, hg, rfl⟩ | ⟨g, hg, rfl⟩
  · rw [abs_sum_le_lem_246, neg_zero]
    exact (Λ.core_arithmetic_eq_lem_17920 i).lattice.zero_mem
  · by_cases hi : i ∈ J
    · exfalso
      apply ((hG.2 i hi).2 _ hφ).2.1
      rw [add_comm, abelian_heights_eq_lem_72 Λ i _ _ h_le_hyp_1166]
    · rw [hp1 hi, add_zero]
      exact h_le_hyp_1166
  · exact (Λ.core_arithmetic_eq_lem_17920 i).lattice.sub_mem h_le_hyp_1166 (h_step_hyp_7594 g hg)
  · by_cases hi : i ∈ J
    · exfalso
      apply ((hG.2 i hi).2 _ hφ).2.2
      rw [add_assoc, abelian_heights_eq_lem_72 Λ i _ _ ((Λ.core_arithmetic_eq_lem_17920 i).lattice.add_mem h_le_hyp_1166 (h_step_hyp_7594 g hg))]
    · rw [hp1 hi, mul_zero, zero_add]
      exact (Λ.core_arithmetic_eq_lem_17920 i).lattice.add_mem h_le_hyp_1166 (h_step_hyp_7594 g hg)

open Classical in
def computable_abs_exists_lem (i : Fin 4) (t : ℂ) : MatrixLinearNs2040 :=
  if convexMeasureDef_152 i - MvPolynomial.C (Λ.abelianHeightsDef_14 i t) ∈ p then 1 else convexMeasureDef_152 i - MvPolynomial.C (Λ.abelianHeightsDef_14 i t)

def coreArithmeticDef_660 : MatrixLinearNs2040 := ∏ i : Fin 4, ∏ t ∈ IsAbsLePred118 (la - γ) γ p1 Γ i, computable_abs_exists_lem Λ p i t

theorem abelian_heights_eq_of_prime_lem [p.IsPrime] : coreArithmeticDef_660 Λ p Γ p1 γ la ∉ p := by
  intro hmem
  obtain ⟨i, _, hi⟩ := (Ideal.IsPrime.prod_mem_iff).mp hmem
  obtain ⟨t, _, ht⟩ := (Ideal.IsPrime.prod_mem_iff).mp hi
  unfold computable_abs_exists_lem at ht
  split_ifs at ht with h1
  · exact (Ideal.IsPrime.ne_top ‹_›) ((Ideal.eq_top_iff_one _).mpr ht)
  · exact h1 ht

theorem artin_galois_exists_lem_6 (hV0 : ∀ (i : Fin 4) (c : ℂ), convexMeasureDef_152 i - MvPolynomial.C c ∈ p → ∀ w ∈ Stab Λ p, w i = 0)
    (hΓ : ∀ g ∈ Γ, ∃ la ∈ Λ.MatrixLinearNs596, proj h la = g) (hG : GeneralPosition Λ p J Γ p1) (hla : la ∈ Λ.MatrixLinearNs596)
    (hγ : proj h la = γ) (P : Fin 8 → ℂ) (hP : MvPolynomial.aeval P (coreArithmeticDef_660 Λ p Γ p1 γ la) ≠ 0)
    (z' : Fin 4 → ℂ) (hz' : ∀ i, z' i ∉ (Λ.core_arithmetic_eq_lem_17920 i).lattice)
    (hx : ∀ i, Λ.abelianHeightsDef_14 i (z' i) = P (Fin.castAdd 4 i)) :
    ∀ i, ∀ t ∈ IsAbsLePred118 (la - γ) γ p1 Γ i, z' i - t ∉ (Λ.core_arithmetic_eq_lem_17920 i).lattice := by
  intro i t ht hmem
  unfold coreArithmeticDef_660 at hP
  rw [map_prod] at hP
  have h1 := (Finset.prod_ne_zero_iff.mp hP) i (Finset.mem_univ i)
  rw [map_prod] at h1
  have h2 := (Finset.prod_ne_zero_iff.mp h1) t ht
  unfold computable_abs_exists_lem at h2
  split_ifs at h2 with hφ
  · have h_step_hyp_16722 := abelian_heights_mem_of_mvpoly_poly_lem_6 Λ p h Γ p1 γ la hV0 hΓ hG hla hγ i t ht hφ
    apply hz' i
    have := (Λ.core_arithmetic_eq_lem_17920 i).lattice.add_mem hmem h_step_hyp_16722
    rwa [sub_add_cancel] at this
  · apply h2
    have e1 : Λ.abelianHeightsDef_14 i (z' i) = Λ.abelianHeightsDef_14 i t := by
      have := abelian_heights_eq_lem_72 Λ i t _ hmem
      rwa [add_sub_cancel] at this
    simp [convexMeasureDef_152, ← hx i, e1]

theorem lift (hon : IsIdealDerivExistsPred) (h_le_hyp_4836 : mvpolyPolyIdealDef_48 Λ ≤ p) (P : Fin 8 → ℂ)
    (hP : P ∈ MvPolynomial.zeroLocus ℂ p) :
    ∃ z' : Fin 4 → ℂ, (∀ i, z' i ∉ (Λ.core_arithmetic_eq_lem_17920 i).lattice) ∧ Λ.IsSuppAbsLePred z' = P := by
  have key : ∀ i : Fin 4, ∃ z : ℂ, z ∉ (Λ.core_arithmetic_eq_lem_17920 i).lattice ∧
      PeriodPair.weierstrassP (Λ.core_arithmetic_eq_lem_17920 i) z = P (Fin.castAdd 4 i) + polynomial_rings_le_lem_2 l / 3 ∧
      PeriodPair.derivWeierstrassP (Λ.core_arithmetic_eq_lem_17920 i) z = 2 * P (Fin.natAdd 4 i) := by
    intro i
    have hc := (MvPolynomial.mem_zeroLocus_iff.mp hP) _ (h_le_hyp_4836 (Ideal.subset_span ⟨i, rfl⟩))
    simp only [map_sub, map_pow, map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C,
      AlgHom.commutes, artinGaloisDef_864, convexMeasureDef_152, MvPolynomial.aeval_X, AbelianHeightsNs22.linear_recurrence_eq_zero_of_submodule_matrix_lem_4, polyDef_8, Algebra.algebraMap_self,
      RingHom.id_apply] at hc
    exact hon (Λ.core_arithmetic_eq_lem_17920 i) _ _ (by linear_combination 4 * hc)
  choose z' hz' using key
  refine ⟨z', fun i => (hz' i).1, ?_⟩
  funext k
  refine Fin.addCases (m := 4) (n := 4) (fun i => ?_) (fun i => ?_) k
  · rw [abelian_heights_eq_lem_598]
    simp only [AbelianHeightsNs22.abelianHeightsDef_14, (hz' i).2.1]
    ring
  · rw [abelian_heights_mem_lem_106]
    simp only [AbelianHeightsNs22.derivDef_4, (hz' i).2.2]
    ring

theorem abelian_heights_prop_lem_716 {L : PeriodPair} {y x : ℂ} (hx : x ∈ L.lattice) (hy : y + x ∉ L.lattice) :
    y ∉ L.lattice := fun h => hy (L.lattice.add_mem h hx)

theorem points_2 (h_step_hyp_36080 : IsIdealMemPred18) (hinj : IsDerivMemPred4) (hon : IsIdealDerivExistsPred)
    (hV0 : ∀ (i : Fin 4) (c : ℂ), convexMeasureDef_152 i - MvPolynomial.C c ∈ p → ∀ w ∈ Stab Λ p, w i = 0)
    (hΓ : ∀ g ∈ Γ, ∃ la ∈ Λ.MatrixLinearNs596, proj h la = g) (hG : GeneralPosition Λ p J Γ p1) (h_le_hyp_4836 : mvpolyPolyIdealDef_48 Λ ≤ p)
    (hla : la ∈ Λ.MatrixLinearNs596) (hγ : proj h la = γ) (P : Fin 8 → ℂ)
    (hP : P ∈ MvPolynomial.zeroLocus ℂ p) (matrix_linear_eq_zero_lem_1192 : MvPolynomial.aeval P (coreArithmeticDef_660 Λ p Γ p1 γ la) ≠ 0) :
    ∃ z, ConvexMeasureNs1540 Λ p J Γ p1 z ∧ Λ.IsSuppAbsLePred (z + γ) = P := by
  obtain ⟨z', h_step_hyp_22544, hψ⟩ := lift Λ p hon h_le_hyp_4836 P hP
  have hx : ∀ i, Λ.abelianHeightsDef_14 i (z' i) = P (Fin.castAdd 4 i) := fun i => by rw [← hψ, abelian_heights_eq_lem_598]
  have hav := artin_galois_exists_lem_6 Λ p h Γ p1 γ la hV0 hΓ hG hla hγ P matrix_linear_eq_zero_lem_1192 z' h_step_hyp_22544 hx
  have h_mem_hyp_68 : la - γ ∈ Stab Λ p := by rw [← hγ]; exact (abelian_heights_mem_of_submodule_lem h la).2
  have h_mem_hyp_2472 : ∀ i, la i ∈ (Λ.core_arithmetic_eq_lem_17920 i).lattice := fun i => hla i (Set.mem_univ i)
  have m1 : ∀ i, -(la - γ) i ∈ IsAbsLePred118 (la - γ) γ p1 Γ i := fun i => Finset.mem_insert_self _ _
  have log_sum_prod_exists_lem : ∀ i, γ i + p1 i ∈ IsAbsLePred118 (la - γ) γ p1 Γ i :=
    fun i => Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have abelian_heights_eq_lem_2914 : ∀ i, ∀ g ∈ Γ, γ i - g i ∈ IsAbsLePred118 (la - γ) γ p1 Γ i := fun i g hg =>
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hg)))
  have val_fld_1812 : ∀ i, ∀ g ∈ Γ, 2 * p1 i + γ i + g i ∈ IsAbsLePred118 (la - γ) γ p1 Γ i := fun i g hg =>
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (Finset.mem_image_of_mem (fun g => 2 * p1 i + γ i + g i) hg)))
  have h_step_hyp_11482 : IsIdealEqPred24 Λ (z' + (la - γ)) := by
    intro i hi
    apply hav i _ (m1 i)
    have : z' i - -(la - γ) i = (z' + (la - γ)) i := by simp only [Pi.add_apply, Pi.sub_apply]; ring
    rw [this]
    exact hi
  have h_mem_hyp_318 : z' ∈ PolynomialRingsNs988 Λ p := ⟨h_step_hyp_22544, fun b hb => by
    rw [hψ]
    exact (MvPolynomial.mem_zeroLocus_iff.mp hP) b hb⟩
  have witt_subspace_prop_lem_538 := h_step_hyp_36080 l Λ p z' (la - γ) h_mem_hyp_318 h_mem_hyp_68 h_step_hyp_11482
  have complexAnalyticDef_58 : z' - γ = (z' + (la - γ)) + -la := by abel
  have hfz : IsIdealEqPred24 Λ (z' - γ) := by
    intro i hi
    apply h_step_hyp_11482 i
    have : (z' + (la - γ)) i = (z' - γ) i + la i := by simp only [Pi.add_apply, Pi.sub_apply]; ring
    rw [this]
    exact (Λ.core_arithmetic_eq_lem_17920 i).lattice.add_mem hi (h_mem_hyp_2472 i)
  have hfp : IsIdealEqPred24 Λ (z' - γ - p1) := by
    intro i hi
    apply hav i _ (log_sum_prod_exists_lem i)
    have : (z' - γ - p1) i = z' i - (γ i + p1 i) := by simp only [Pi.sub_apply]; ring
    rwa [this] at hi
  refine ⟨z' - γ, ⟨⟨hfz, fun b hb => ?_⟩, hfp, fun g hg => ⟨?_, fun i hi heq => ?_⟩⟩, by rw [sub_add_cancel]; exact hψ⟩
  · rw [complexAnalyticDef_58, abelian_heights_mem_lem_142 Λ _ _ (Λ.MatrixLinearNs596.neg_mem hla)]
    exact witt_subspace_prop_lem_538.2 b hb
  · intro i hi
    apply hav i _ (abelian_heights_eq_lem_2914 i g hg)
    have : (z' - γ + g) i = z' i - (γ i - g i) := by simp only [Pi.add_apply, Pi.sub_apply]; ring
    rwa [this] at hi
  · have ha : (z' - γ) i - p1 i ∉ (Λ.core_arithmetic_eq_lem_17920 i).lattice := by
      have := hfp i
      simpa only [Pi.sub_apply] using this
    have hb : p1 i + g i ∉ (Λ.core_arithmetic_eq_lem_17920 i).lattice := by
      intro hb
      apply (hG.2 i hi).1 g hg
      rw [two_mul]
      exact (Λ.core_arithmetic_eq_lem_17920 i).lattice.add_mem hb hb
    have hw : PeriodPair.weierstrassP (Λ.core_arithmetic_eq_lem_17920 i) ((z' - γ) i - p1 i) =
        PeriodPair.weierstrassP (Λ.core_arithmetic_eq_lem_17920 i) (p1 i + g i) := by
      simp only [AbelianHeightsNs22.abelianHeightsDef_14] at heq
      linear_combination -heq
    rcases abelian_heights_mem_lem_32 hinj (Λ.core_arithmetic_eq_lem_17920 i) _ _ ha hb hw with h1 | h1
    · apply hav i _ (val_fld_1812 i g hg)
      have : (z' - γ) i - p1 i - (p1 i + g i) = z' i - (2 * p1 i + γ i + g i) := by
        simp only [Pi.sub_apply]; ring
      rwa [this] at h1
    · apply hav i _ (abelian_heights_eq_lem_2914 i g hg)
      have : (z' - γ) i - p1 i + (p1 i + g i) = z' i - (γ i - g i) := by
        simp only [Pi.sub_apply]; ring
      rwa [this] at h1

theorem abelian_heights_prop_of_mvpoly_poly_lem_56 (h_step_hyp_36080 : IsIdealMemPred18) (hinj : IsDerivMemPred4) (hon : IsIdealDerivExistsPred) [hp : p.IsPrime]
    (hV0 : ∀ (i : Fin 4) (c : ℂ), convexMeasureDef_152 i - MvPolynomial.C c ∈ p → ∀ w ∈ Stab Λ p, w i = 0)
    (hΓ : ∀ g ∈ Γ, ∃ la ∈ Λ.MatrixLinearNs596, proj h la = g) (hG : GeneralPosition Λ p J Γ p1) (h_le_hyp_4836 : mvpolyPolyIdealDef_48 Λ ≤ p)
    (hla : la ∈ Λ.MatrixLinearNs596) (hγ : proj h la = γ) (e : MatrixLinearNs2040) (he : e ∉ p) (q : MatrixLinearNs2040)
    (hq : ∀ z, ConvexMeasureNs1540 Λ p J Γ p1 z → MvPolynomial.aeval (Λ.IsSuppAbsLePred (z + γ)) e ≠ 0 →
      MvPolynomial.aeval (Λ.IsSuppAbsLePred (z + γ)) q = 0) : q ∈ p := by
  have hmem : e * coreArithmeticDef_660 Λ p Γ p1 γ la * q ∈
      MvPolynomial.vanishingIdeal ℂ (MvPolynomial.zeroLocus ℂ p) := by
    rw [MvPolynomial.mem_vanishingIdeal_iff]
    intro P hP
    rw [map_mul, map_mul]
    by_cases h1 : MvPolynomial.aeval P (coreArithmeticDef_660 Λ p Γ p1 γ la) = 0
    · rw [h1, mul_zero, zero_mul]
    obtain ⟨z, hz, rfl⟩ := points_2 Λ p h Γ p1 γ la h_step_hyp_36080 hinj hon hV0 hΓ hG h_le_hyp_4836 hla hγ P hP h1
    by_cases h2 : MvPolynomial.aeval (Λ.IsSuppAbsLePred (z + γ)) e = 0
    · rw [h2, zero_mul, zero_mul]
    · rw [hq z hz h2, mul_zero]
  rw [MvPolynomial.vanishingIdeal_zeroLocus_eq_radical, hp.radical] at hmem
  rcases hp.mem_or_mem hmem with h1 | h1
  · rcases hp.mem_or_mem h1 with h2 | h2
    · exact absurd h2 he
    · exact absurd h2 (abelian_heights_eq_of_prime_lem Λ p Γ p1 γ la)
  · exact h1

theorem sum_mem_lem_748 {m : ℕ} (cc : Fin m → ℂ) (u : Fin m → Fin 4 → ℂ) (b : MatrixLinearNs2040) (s : Finset (Fin m)) :
    Λ.val_iff_lem_160 (∑ j ∈ s, cc j • u j) b = ∑ j ∈ s, cc j • Λ.val_iff_lem_160 (u j) b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Z.ideal_submodule_eq_zero_lem_2]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Z.matrix_eq_lem_1552, Derivation.add_apply, Z.matrix_linear_eq_zero_lem_1484,
      Derivation.smul_apply, ih]

end Points

end

end AbelianHeightsNs446.MatrixLinearNs1640.MatrixLinearGradedNs4

namespace AbelianHeightsNs446.MatrixLinearNs1640

open AbelianHeightsNs446.MatrixLinearNs1640.Z AbelianHeightsNs446.MatrixLinearNs1640.MatrixLinearGradedNs4

theorem abelian_heights_eq_lem_2718 : Z.IsMvpolyPolyIdealLePred4 := by
  intro hon hinj l Λ F n c p e J h Γ p1 m u hprime h_le_hyp_4836 h_step_hyp_62788 he hep _ hm hu hli hΓ hG γ h_step_hyp_29922 k
  classical
  obtain ⟨la, hla, hγ⟩ := hΓ γ h_step_hyp_29922
  have hV0 := abelian_heights_eq_lem_318 hinj l Λ p hprime h_le_hyp_4836
  have hc : 1 ≤ c := by
    by_contra hc0
    have h_le_hyp_10988 : c = 0 := by omega
    subst h_le_hyp_10988
    apply he
    apply h_step_hyp_62788
    apply hep
    rw [pow_zero, Ideal.one_eq_top, Ideal.mul_top]
    exact Ideal.mem_span_singleton_self e
  have K := abelian_heights_prop_of_mvpoly_poly_lem_56 Λ p h Γ p1 γ la complex_analytic_eq_lem_158 hinj hon hV0 hΓ hG h_le_hyp_4836 hla hγ e he
  let h_step_hyp_26914 : Set (Fin m → ℂ) := {x | ∃ b z, b ∈ p ∧ ConvexMeasureNs1540 Λ p J Γ p1 z ∧
    MvPolynomial.aeval (Λ.IsSuppAbsLePred (z + γ)) e ≠ 0 ∧
    x = fun j => MvPolynomial.aeval (Λ.IsSuppAbsLePred (z + γ)) (Λ.val_iff_lem_160 (u j) b)}
  have h_mem_hyp_2074 : Submodule.span ℂ h_step_hyp_26914 = ⊤ := by
    by_contra coeff_ne_zero_of_val_lem
    obtain ⟨f, core_arithmetic_eq_zero_lem_46, h_step_hyp_23872⟩ :=
      Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.mpr coeff_ne_zero_of_val_lem) inferInstance
    let cc : Fin m → ℂ := fun i => f (fun j => if i = j then 1 else 0)
    have h_sum_mem_hyp_154 : (∑ j, cc j • u j) ∈ absDef_26 J :=
      Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hu j)
    have h_sum_mem_hyp_88 : (∑ j, cc j • u j) ∈ Stab Λ p := by
      intro b hb
      refine K _ fun z hz h_norm_hyp_18 => ?_
      have hx : (fun j => MvPolynomial.aeval (Λ.IsSuppAbsLePred (z + γ)) (Λ.val_iff_lem_160 (u j) b)) ∈ h_step_hyp_26914 :=
        ⟨b, z, hb, hz, h_norm_hyp_18, rfl⟩
      have hfx : f (fun j => MvPolynomial.aeval (Λ.IsSuppAbsLePred (z + γ)) (Λ.val_iff_lem_160 (u j) b)) = 0 := by
        have := Submodule.mem_map_of_mem (f := f) (Submodule.subset_span hx)
        rw [h_step_hyp_23872] at this
        exact (Submodule.mem_bot _).mp this
      rw [LinearMap.pi_apply_eq_sum_univ] at hfx
      rw [sum_mem_lem_748, map_sum]
      rw [← hfx]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, smul_eq_mul, smul_eq_mul, mul_comm]
    have h_sum_eq_zero_hyp_2 : (∑ j, cc j • u j) = 0 :=
      Submodule.disjoint_def.mp h.disjoint _ h_sum_mem_hyp_154 h_sum_mem_hyp_88
    have hcc : ∀ j, cc j = 0 := Fintype.linearIndependent_iff.mp hli cc h_sum_eq_zero_hyp_2
    apply core_arithmetic_eq_zero_lem_46
    refine LinearMap.ext fun x => ?_
    rw [LinearMap.pi_apply_eq_sum_univ, LinearMap.zero_apply]
    exact Finset.sum_eq_zero fun j _ => by rw [show f _ = cc j from rfl, hcc j, smul_zero]
  obtain ⟨B, hBS, h_step_hyp_9478, h_lin_indep_hyp_110⟩ := exists_linearIndependent ℂ h_step_hyp_26914
  have : Finite B := h_lin_indep_hyp_110.finite
  haveI : Fintype B := Fintype.ofFinite B
  have hcard : Fintype.card B ≤ 4 := by
    have h1 : Fintype.card B ≤ m := by
      have := h_lin_indep_hyp_110.fintype_card_le_finrank
      rw [Module.finrank_fin_fun] at this
      convert this using 1
    have h2 : J.card ≤ 4 := by simpa using Finset.card_le_univ J
    omega
  choose matrix_det_ne_zero_of_lin_indep_lem_4 submoduleDef_176 h_ne_zero_hyp_1932 h_eq_hyp_7932 h_norm_hyp_18 hxe using fun x : B => hBS x.2
  let hh : B → MvPowerSeries (Fin m) ℂ := fun x => mvpolyPolyIdealDef_64 Λ u (submoduleDef_176 x + γ) (matrix_det_ne_zero_of_lin_indep_lem_4 x)
  have infPlaceFinPlaceDiscrDef : ∀ x, MvPowerSeries.constantCoeff (hh x) = 0 := by
    intro x
    rw [mvpoly_poly_eq_lem_1712]
    have := mvpoly_poly_eq_zero_of_ideal_lem Λ complex_analytic_eq_lem_158 p h (submoduleDef_176 x) la hla (h_eq_hyp_7932 x).1
      (by rw [hγ]; exact ((h_eq_hyp_7932 x).2.2 γ h_step_hyp_29922).1) (matrix_det_ne_zero_of_lin_indep_lem_4 x) (h_ne_zero_hyp_1932 x)
    rwa [hγ] at this
  let H : Ideal (MvPowerSeries (Fin m) ℂ) := Ideal.span (Set.range hh)
  have h2 : idealDef_180 m ≤ H ⊔ idealDef_180 m ^ 2 := by
    intro f hf
    obtain ⟨q, rfl, _⟩ := sum_eq_lem_1494 f hf
    refine Ideal.sum_mem _ fun j _ => Ideal.mul_mem_right _ _ ?_
    have h_step_hyp_62094 : (fun j' => if j = j' then (1 : ℂ) else 0) ∈ Submodule.span ℂ (Set.range (Subtype.val : B → Fin m → ℂ)) := by
      rw [Subtype.range_coe, h_step_hyp_9478, h_mem_hyp_2074]
      trivial
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp h_step_hyp_62094
    have hg : (∑ x, a x • hh x) ∈ H :=
      Ideal.sum_mem _ fun x _ => Submodule.smul_of_tower_mem _ _ (Ideal.subset_span ⟨x, rfl⟩)
    have hr : MvPowerSeries.X j - ∑ x, a x • hh x ∈ idealDef_180 m ^ 2 := by
      refine abelian_heights_mem_of_coeff_lem_2 _ ?_ fun k' => ?_
      · show MvPowerSeries.constantCoeff _ = 0
        rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, map_sub, map_sum]
        simp only [MvPowerSeries.coeff_smul, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, infPlaceFinPlaceDiscrDef,
          MvPowerSeries.constantCoeff_X, mul_zero, Finset.sum_const_zero, sub_zero]
      · rw [map_sub, map_sum]
        have e1 : ∀ x : B, MvPowerSeries.coeff (Finsupp.single k' 1) (a x • hh x) =
            a x * (x : Fin m → ℂ) k' := by
          intro x
          rw [map_smul, mvpoly_poly_coeff_eq_lem_54, smul_eq_mul, hxe x]
        rw [Finset.sum_congr rfl fun x _ => e1 x]
        have e2 := congrFun ha k'
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at e2
        rw [e2, MvPowerSeries.X_def, MvPowerSeries.coeff_monomial]
        by_cases hjk : j = k'
        · subst hjk; simp
        · rw [if_neg (fun e => hjk (Finsupp.single_left_injective one_ne_zero e).symm), if_neg hjk,
            sub_zero]
    have := Submodule.add_mem_sup hg hr
    rwa [add_sub_cancel] at this
  have hk := abelian_heights_le_of_ideal_lem_8 H h2 k
  have hgen : Ideal.span (Set.range fun x => hh x ^ c) ≤ idealMvpolyPolyDef Λ F n p J Γ p1 u γ := by
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨x, rfl⟩
    have hmem : mvpolyPolyIdealDef_64 Λ u (submoduleDef_176 x + γ) (e * matrix_det_ne_zero_of_lin_indep_lem_4 x ^ c) ∈ idealMvpolyPolyDef Λ F n p J Γ p1 u γ :=
      Ideal.subset_span ⟨submoduleDef_176 x, e * matrix_det_ne_zero_of_lin_indep_lem_4 x ^ c, h_eq_hyp_7932 x,
        hep (Ideal.mul_mem_mul (Ideal.mem_span_singleton_self e) (Ideal.pow_mem_pow (h_ne_zero_hyp_1932 x) c)),
        rfl⟩
    rw [abelian_heights_eq_lem_94] at hmem
    have hu' : IsUnit (mvpolyPolyIdealDef_64 Λ u (submoduleDef_176 x + γ) e) := by
      rw [MvPowerSeries.isUnit_iff_constantCoeff, mvpoly_poly_eq_lem_1712]
      exact Ne.isUnit (h_norm_hyp_18 x)
    exact (Ideal.unit_mul_mem_iff_mem _ hu').mp hmem
  calc idealDef_180 m ^ (4 * c) ≤ (H ⊔ idealDef_180 m ^ k) ^ (4 * c) := Ideal.pow_right_mono hk _
    _ ≤ H ^ (4 * c) ⊔ idealDef_180 m ^ k := matrix_linear_le_lem_2394 H _ (4 * c) (by omega)
    _ ≤ Ideal.span (Set.range fun x => hh x ^ c) ⊔ idealDef_180 m ^ k := by
      refine sup_le_sup_right (submodule_abs_le_lem_2 hh c (4 * c) hc ?_) _
      have : Fintype.card B * (c - 1) ≤ 4 * (c - 1) := Nat.mul_le_mul_right _ hcard
      omega
    _ ≤ idealMvpolyPolyDef Λ F n p J Γ p1 u γ ⊔ idealDef_180 m ^ k := sup_le_sup_right hgen _

end AbelianHeightsNs446.MatrixLinearNs1640
