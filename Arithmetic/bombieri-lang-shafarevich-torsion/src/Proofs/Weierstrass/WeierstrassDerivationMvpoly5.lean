import Mathlib
import Proofs.Derivation.DerivationMvpolyPolyEq6
import Proofs.Derivation.DerivationRingHomAlgHom3
import Proofs.Weierstrass.WeierstrassDerivationMvpoly2
import Proofs.Weierstrass.WeierstrassDerivationMvpolyEq

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_8266.aux_sym_6392.AuxNs6063

open aux_sym_8266.aux_sym_6392 aux_sym_8266.aux_sym_6392.Z

noncomputable section

section PowerSeries

variable {m : ℕ}

def aux_decl_821 (f : MvPowerSeries (Fin m) ℂ) (j : ℕ) : MvPowerSeries (Fin m) ℂ :=
  fun d => if ∀ i : Fin m, (i : ℕ) < j → d i = 0 then f d else 0

theorem eq_of_complex_lem_519 (f : MvPowerSeries (Fin m) ℂ) : aux_decl_821 f 0 = f := by
  funext d
  simp [aux_decl_821]

theorem eq_zero_of_complex_lem_151 (f : MvPowerSeries (Fin m) ℂ) (hf : f ∈ aux_sym_6263 m) : aux_decl_821 f m = 0 := by
  funext d
  simp only [aux_decl_821]
  split_ifs with hd
  · have : d = 0 := by
      ext i
      exact hd i i.2
    subst this
    have := hf
    simp only [aux_sym_6263, RingHom.mem_ker] at this
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff] at this
    exact this
  · rfl

theorem of_complex_lem_730 (f : MvPowerSeries (Fin m) ℂ) (j : Fin m) :
    MvPowerSeries.X j ∣ aux_decl_821 f j - aux_decl_821 f (j + 1) := by
  rw [MvPowerSeries.X_dvd_iff]
  intro d hd
  rw [map_sub, MvPowerSeries.coeff_apply, MvPowerSeries.coeff_apply]
  simp only [aux_decl_821]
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

theorem coeff_finsupp_of_complex_lem (j : Fin m) (q : MvPowerSeries (Fin m) ℂ) :
    MvPowerSeries.coeff (Finsupp.single j 1) (MvPowerSeries.X j * q) =
      MvPowerSeries.constantCoeff q := by
  rw [MvPowerSeries.X_def, MvPowerSeries.coeff_monomial_mul, if_pos le_rfl, tsub_self, one_mul,
    MvPowerSeries.coeff_zero_eq_constantCoeff]

theorem aux_decl_758 (f : MvPowerSeries (Fin m) ℂ) (hf : f ∈ aux_sym_6263 m) :
    ∃ q : Fin m → MvPowerSeries (Fin m) ℂ, f = ∑ j, MvPowerSeries.X j * q j ∧
      ∀ j, MvPowerSeries.constantCoeff (q j) = MvPowerSeries.coeff (Finsupp.single j 1) f := by
  choose q hq using fun j : Fin m => of_complex_lem_730 f j
  refine ⟨q, ?_, fun j => ?_⟩
  · have h1 : ∑ j : Fin m, MvPowerSeries.X j * q j = ∑ j : Fin m, (aux_decl_821 f j - aux_decl_821 f (j + 1)) :=
      Finset.sum_congr rfl fun j _ => (hq j).symm
    rw [h1, Fin.sum_univ_eq_sum_range (fun j => aux_decl_821 f j - aux_decl_821 f (j + 1)) m,
      Finset.sum_range_sub', eq_of_complex_lem_519, eq_zero_of_complex_lem_151 f hf, sub_zero]
  · rw [← coeff_finsupp_of_complex_lem, ← hq j, map_sub, MvPowerSeries.coeff_apply,
      MvPowerSeries.coeff_apply]
    simp only [aux_decl_821]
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

theorem complex_mem_lem_77 (j : Fin m) : (MvPowerSeries.X j : MvPowerSeries (Fin m) ℂ) ∈ aux_sym_6263 m := by
  simp [aux_sym_6263, RingHom.mem_ker, MvPowerSeries.constantCoeff_X]

theorem mem_of_complex_coeff_lem_2 (f : MvPowerSeries (Fin m) ℂ) (hf : f ∈ aux_sym_6263 m)
    (aux_sym_8385 : ∀ j, MvPowerSeries.coeff (Finsupp.single j 1) f = 0) : f ∈ aux_sym_6263 m ^ 2 := by
  obtain ⟨q, rfl, hq⟩ := aux_decl_758 f hf
  refine Ideal.sum_mem _ fun j _ => ?_
  rw [pow_two]
  refine Ideal.mul_mem_mul (complex_mem_lem_77 j) ?_
  simp only [aux_sym_6263, RingHom.mem_ker]
  rw [hq j, aux_sym_8385 j]

theorem le_of_ideal_complex_lem_2 (H : Ideal (MvPowerSeries (Fin m) ℂ)) (h2 : aux_sym_6263 m ≤ H ⊔ aux_sym_6263 m ^ 2) :
    ∀ k : ℕ, aux_sym_6263 m ≤ H ⊔ aux_sym_6263 m ^ k := by
  intro k
  induction k with
  | zero => rw [pow_zero, Ideal.one_eq_top, sup_top_eq]; exact le_top
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk
      rw [pow_one]
      exact le_sup_right
    calc aux_sym_6263 m ≤ H ⊔ aux_sym_6263 m ^ 2 := h2
      _ = H ⊔ aux_sym_6263 m * aux_sym_6263 m := by rw [pow_two]
      _ ≤ H ⊔ aux_sym_6263 m * (H ⊔ aux_sym_6263 m ^ k) := sup_le_sup_left (Ideal.mul_mono_right ih) _
      _ = H ⊔ (aux_sym_6263 m * H ⊔ aux_sym_6263 m * aux_sym_6263 m ^ k) := by rw [Ideal.mul_sup]
      _ ≤ H ⊔ aux_sym_6263 m ^ (k + 1) := by
        refine sup_le le_sup_left (sup_le ?_ ?_)
        · exact le_sup_of_le_left Ideal.mul_le_right
        · rw [← pow_succ']
          exact le_sup_right

end PowerSeries

section Ideals

variable {R : Type} [CommRing R]

theorem aux_le_lem_10339 (H B : Ideal R) : ∀ N : ℕ, 1 ≤ N → (H ⊔ B) ^ N ≤ H ^ N ⊔ B := by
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
theorem aux_le_lem_272 {ι : Type} [Fintype ι] [DecidableEq ι] (hh : ι → R) (c n : ℕ) (hc : 1 ≤ c)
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
  have aux_sym_7858 : ∏ x ∈ Finset.univ.filter (fun x => g x = y), hh (g x) =
      hh y ^ (Finset.univ.filter (fun x => g x = y)).card := by
    rw [Finset.prod_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2], Finset.prod_const]
  rw [aux_sym_7858]
  have aux_sym_755 : hh y ^ (Finset.univ.filter (fun x => g x = y)).card =
      hh y ^ c * hh y ^ ((Finset.univ.filter (fun x => g x = y)).card - c) := by
    rw [← pow_add]
    congr 1
    omega
  rw [aux_sym_755, mul_assoc]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨y, rfl⟩)

end Ideals

section Exp

variable {l : ℂ} (Λ : AuxNs420 l) {m : ℕ} (u : Fin m → Fin 4 → ℂ)

theorem eq_of_list_lem_3 (L : List (Fin m)) (b : aux_sym_7951) :
    (L.foldr (fun j g => (⇑(Λ.aux_sym_3308 (u j)))^[(0 : Fin m →₀ ℕ) j] ∘ g) id) b = b := by
  induction L with
  | nil => rfl
  | cons j L ih =>
    rw [List.foldr_cons, Function.comp_apply, ih, Finsupp.coe_zero, Pi.zero_apply,
      Function.iterate_zero, id]

theorem of_list_lem_36 (k : Fin m) (L : List (Fin m)) (hL : L.Nodup) (b : aux_sym_7951) :
    (L.foldr (fun j g => (⇑(Λ.aux_sym_3308 (u j)))^[(Finsupp.single k 1 : Fin m →₀ ℕ) j] ∘ g) id) b =
      if k ∈ L then Λ.aux_sym_3308 (u k) b else b := by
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
      by_cases h_step_22207 : k ∈ L
      · rw [if_pos h_step_22207, if_pos (List.mem_cons_of_mem _ h_step_22207)]
      · rw [if_neg h_step_22207, if_neg]
        intro hk
        rcases List.mem_cons.mp hk with hk | hk
        · exact hjk hk.symm
        · exact h_step_22207 hk

theorem mvpoly_aeval_eq_of_complex_lem_10 (w : Fin 4 → ℂ) (b : aux_sym_7951) :
    MvPowerSeries.constantCoeff (mvpolyComplexAevalDef_6 Λ u w b) = MvPolynomial.aeval (Λ.aux_sym_18 w) b := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff, MvPowerSeries.coeff_apply]
  simp only [mvpolyComplexAevalDef_6, derivationRingHomComplexDef, derivationComplexListDef, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [eq_of_list_lem_3]
  simp

theorem mvpoly_coeff_of_complex_lem (w : Fin 4 → ℂ) (b : aux_sym_7951) (k : Fin m) :
    MvPowerSeries.coeff (Finsupp.single k 1) (mvpolyComplexAevalDef_6 Λ u w b) =
      MvPolynomial.aeval (Λ.aux_sym_18 w) (Λ.aux_sym_3308 (u k) b) := by
  rw [MvPowerSeries.coeff_apply]
  simp only [mvpolyComplexAevalDef_6, derivationRingHomComplexDef, derivationComplexListDef, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [of_list_lem_36 Λ u k _ (List.nodup_finRange m), if_pos (List.mem_finRange k)]
  have : ∏ j : Fin m, (((Finsupp.single k 1 : Fin m →₀ ℕ) j).factorial : ℂ) = 1 := by
    refine Finset.prod_eq_one fun j _ => ?_
    rw [Finsupp.single_apply]
    split_ifs <;> simp
  rw [this, inv_one, one_mul]

theorem eq_of_complex_lem_33 (w : Fin 4 → ℂ) (a b : aux_sym_7951) (c : ℕ) :
    mvpolyComplexAevalDef_6 Λ u w (a * b ^ c) = mvpolyComplexAevalDef_6 Λ u w a * mvpolyComplexAevalDef_6 Λ u w b ^ c := by
  show AuxNs4676.derivationRingHomComplexDef_2 _ _ (a * b ^ c) =
    AuxNs4676.derivationRingHomComplexDef_2 _ _ a * AuxNs4676.derivationRingHomComplexDef_2 _ _ b ^ c
  rw [map_mul, map_pow]

end Exp

section Points

variable {l : ℂ} (Λ : AuxNs420 l)

theorem eq_of_complex_lem_197 (z : Fin 4 → ℂ) (i : Fin 4) : Λ.aux_sym_18 z (Fin.castAdd 4 i) = Λ.aux_decl_281 i (z i) := by
  unfold AuxNs420.aux_sym_18
  exact Fin.addCases_left _

theorem eq_of_complex_lem_804 (z : Fin 4 → ℂ) (i : Fin 4) : Λ.aux_sym_18 z (Fin.natAdd 4 i) = Λ.complexDef_3 i (z i) := by
  unfold AuxNs420.aux_sym_18
  exact Fin.addCases_right _

theorem eq_of_complex_lem_26 (i : Fin 4) (x t : ℂ) (ht : t ∈ (Λ.aux_sym_7739 i).lattice) :
    Λ.aux_decl_281 i (x + t) = Λ.aux_decl_281 i x := by
  simp only [AuxNs420.aux_decl_281]
  rw [PeriodPair.weierstrassP_add_coe (Λ.aux_sym_7739 i) x ⟨t, ht⟩]

theorem aux_sym_2481 (hinj : weierstrassComplexDef_14) (L : PeriodPair) (a b : ℂ) (ha : a ∉ L.lattice) (hb : b ∉ L.lattice)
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

def aux_sym_6772 (v γ p1 : Fin 4 → ℂ) (Γ : Finset (Fin 4 → ℂ)) (i : Fin 4) : Finset ℂ :=
  insert (-v i) (insert (γ i + p1 i)
    (Γ.image (fun g => γ i - g i) ∪ Γ.image (fun g => 2 * p1 i + γ i + g i)))

variable (p : Ideal aux_sym_7951) {J : Finset (Fin 4)} (h : IsCompl (auxDef_222 J) (Stab Λ p))
  (Γ : Finset (Fin 4 → ℂ)) (p1 γ la : Fin 4 → ℂ)

theorem mem_of_mvpoly_complex_lem_10 (hV0 : ∀ (i : Fin 4) (c : ℂ), aux_sym_1878 i - MvPolynomial.C c ∈ p → ∀ w ∈ Stab Λ p, w i = 0)
    (hΓ : ∀ g ∈ Γ, ∃ la ∈ Λ.aux_sym_2064, proj h la = g) (hG : AuxStruct27 Λ p J Γ p1) (hla : la ∈ Λ.aux_sym_2064)
    (hγ : proj h la = γ) (i : Fin 4) (t : ℂ) (ht : t ∈ aux_sym_6772 (la - γ) γ p1 Γ i)
    (hφ : aux_sym_1878 i - MvPolynomial.C (Λ.aux_decl_281 i t) ∈ p) : t ∈ (Λ.aux_sym_7739 i).lattice := by
  have hw := hV0 i _ hφ
  have h_step_6662 : ∀ g ∈ Γ, g i ∈ (Λ.aux_sym_7739 i).lattice := by
    intro g hg
    obtain ⟨la', h_step_43481, rfl⟩ := hΓ g hg
    have h0 := hw _ (aux_lem_5750 h la').2
    rw [Pi.sub_apply, sub_eq_zero] at h0
    rw [← h0]
    exact h_step_43481 i (Set.mem_univ i)
  have aux_sym_10642 : (la - γ) i = 0 := hw _ (by rw [← hγ]; exact (aux_lem_5750 h la).2)
  have h_step_4235 : γ i ∈ (Λ.aux_sym_7739 i).lattice := by
    rw [Pi.sub_apply, sub_eq_zero] at aux_sym_10642
    rw [← aux_sym_10642]
    exact hla i (Set.mem_univ i)
  have hp1 : i ∉ J → p1 i = 0 := fun hi => hG.1 i hi
  simp only [aux_sym_6772, Finset.mem_insert, Finset.mem_union, Finset.mem_image] at ht
  rcases ht with rfl | rfl | ⟨g, hg, rfl⟩ | ⟨g, hg, rfl⟩
  · rw [aux_sym_10642, neg_zero]
    exact (Λ.aux_sym_7739 i).lattice.zero_mem
  · by_cases hi : i ∈ J
    · exfalso
      apply ((hG.2 i hi).2 _ hφ).2.1
      rw [add_comm, eq_of_complex_lem_26 Λ i _ _ h_step_4235]
    · rw [hp1 hi, add_zero]
      exact h_step_4235
  · exact (Λ.aux_sym_7739 i).lattice.sub_mem h_step_4235 (h_step_6662 g hg)
  · by_cases hi : i ∈ J
    · exfalso
      apply ((hG.2 i hi).2 _ hφ).2.2
      rw [add_assoc, eq_of_complex_lem_26 Λ i _ _ ((Λ.aux_sym_7739 i).lattice.add_mem h_step_4235 (h_step_6662 g hg))]
    · rw [hp1 hi, mul_zero, zero_add]
      exact (Λ.aux_sym_7739 i).lattice.add_mem h_step_4235 (h_step_6662 g hg)

open Classical in
def aux_sym_111 (i : Fin 4) (t : ℂ) : aux_sym_7951 :=
  if aux_sym_1878 i - MvPolynomial.C (Λ.aux_decl_281 i t) ∈ p then 1 else aux_sym_1878 i - MvPolynomial.C (Λ.aux_decl_281 i t)

def aux_sym_2418 : aux_sym_7951 := ∏ i : Fin 4, ∏ t ∈ aux_sym_6772 (la - γ) γ p1 Γ i, aux_sym_111 Λ p i t

theorem aux_lem_1851 [p.IsPrime] : aux_sym_2418 Λ p Γ p1 γ la ∉ p := by
  intro hmem
  obtain ⟨i, _, hi⟩ := (Ideal.IsPrime.prod_mem_iff).mp hmem
  obtain ⟨t, _, ht⟩ := (Ideal.IsPrime.prod_mem_iff).mp hi
  unfold aux_sym_111 at ht
  split_ifs at ht with h1
  · exact (Ideal.IsPrime.ne_top ‹_›) ((Ideal.eq_top_iff_one _).mpr ht)
  · exact h1 ht

theorem aux_lem_117 (hV0 : ∀ (i : Fin 4) (c : ℂ), aux_sym_1878 i - MvPolynomial.C c ∈ p → ∀ w ∈ Stab Λ p, w i = 0)
    (hΓ : ∀ g ∈ Γ, ∃ la ∈ Λ.aux_sym_2064, proj h la = g) (hG : AuxStruct27 Λ p J Γ p1) (hla : la ∈ Λ.aux_sym_2064)
    (hγ : proj h la = γ) (P : Fin 8 → ℂ) (hP : MvPolynomial.aeval P (aux_sym_2418 Λ p Γ p1 γ la) ≠ 0)
    (z' : Fin 4 → ℂ) (hz' : ∀ i, z' i ∉ (Λ.aux_sym_7739 i).lattice)
    (hx : ∀ i, Λ.aux_decl_281 i (z' i) = P (Fin.castAdd 4 i)) :
    ∀ i, ∀ t ∈ aux_sym_6772 (la - γ) γ p1 Γ i, z' i - t ∉ (Λ.aux_sym_7739 i).lattice := by
  intro i t ht hmem
  unfold aux_sym_2418 at hP
  rw [map_prod] at hP
  have h1 := (Finset.prod_ne_zero_iff.mp hP) i (Finset.mem_univ i)
  rw [map_prod] at h1
  have h2 := (Finset.prod_ne_zero_iff.mp h1) t ht
  unfold aux_sym_111 at h2
  split_ifs at h2 with hφ
  · have h_step_14728 := mem_of_mvpoly_complex_lem_10 Λ p h Γ p1 γ la hV0 hΓ hG hla hγ i t ht hφ
    apply hz' i
    have := (Λ.aux_sym_7739 i).lattice.add_mem hmem h_step_14728
    rwa [sub_add_cancel] at this
  · apply h2
    have e1 : Λ.aux_decl_281 i (z' i) = Λ.aux_decl_281 i t := by
      have := eq_of_complex_lem_26 Λ i t _ hmem
      rwa [add_sub_cancel] at this
    simp [aux_sym_1878, ← hx i, e1]

theorem lift (hon : weierstrassComplexDef_11) (h_step_17468 : aux_decl_554 Λ ≤ p) (P : Fin 8 → ℂ)
    (hP : P ∈ MvPolynomial.zeroLocus ℂ p) :
    ∃ z' : Fin 4 → ℂ, (∀ i, z' i ∉ (Λ.aux_sym_7739 i).lattice) ∧ Λ.aux_sym_18 z' = P := by
  have key : ∀ i : Fin 4, ∃ z : ℂ, z ∉ (Λ.aux_sym_7739 i).lattice ∧
      PeriodPair.weierstrassP (Λ.aux_sym_7739 i) z = P (Fin.castAdd 4 i) + aux_decl_67 l / 3 ∧
      PeriodPair.derivWeierstrassP (Λ.aux_sym_7739 i) z = 2 * P (Fin.natAdd 4 i) := by
    intro i
    have hc := (MvPolynomial.mem_zeroLocus_iff.mp hP) _ (h_step_17468 (Ideal.subset_span ⟨i, rfl⟩))
    simp only [map_sub, map_pow, map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C,
      AlgHom.commutes, aux_sym_5721, aux_sym_1878, MvPolynomial.aeval_X, AuxNs420.aux_sym_3081, aux_sym_1134, Algebra.algebraMap_self,
      RingHom.id_apply] at hc
    exact hon (Λ.aux_sym_7739 i) _ _ (by linear_combination 4 * hc)
  choose z' hz' using key
  refine ⟨z', fun i => (hz' i).1, ?_⟩
  funext k
  refine Fin.addCases (m := 4) (n := 4) (fun i => ?_) (fun i => ?_) k
  · rw [eq_of_complex_lem_197]
    simp only [AuxNs420.aux_decl_281, (hz' i).2.1]
    ring
  · rw [eq_of_complex_lem_804]
    simp only [AuxNs420.complexDef_3, (hz' i).2.2]
    ring

theorem of_complex_lem_937 {L : PeriodPair} {y x : ℂ} (hx : x ∈ L.lattice) (hy : y + x ∉ L.lattice) :
    y ∉ L.lattice := fun h => hy (L.lattice.add_mem h hx)

theorem aux_decl_252 (h_step_31821 : idealComplexDef_13) (hinj : weierstrassComplexDef_14) (hon : weierstrassComplexDef_11)
    (hV0 : ∀ (i : Fin 4) (c : ℂ), aux_sym_1878 i - MvPolynomial.C c ∈ p → ∀ w ∈ Stab Λ p, w i = 0)
    (hΓ : ∀ g ∈ Γ, ∃ la ∈ Λ.aux_sym_2064, proj h la = g) (hG : AuxStruct27 Λ p J Γ p1) (h_step_17468 : aux_decl_554 Λ ≤ p)
    (hla : la ∈ Λ.aux_sym_2064) (hγ : proj h la = γ) (P : Fin 8 → ℂ)
    (hP : P ∈ MvPolynomial.zeroLocus ℂ p) (aux_sym_7719 : MvPolynomial.aeval P (aux_sym_2418 Λ p Γ p1 γ la) ≠ 0) :
    ∃ z, aux_sym_7570 Λ p J Γ p1 z ∧ Λ.aux_sym_18 (z + γ) = P := by
  obtain ⟨z', h_step_19927, hψ⟩ := lift Λ p hon h_step_17468 P hP
  have hx : ∀ i, Λ.aux_decl_281 i (z' i) = P (Fin.castAdd 4 i) := fun i => by rw [← hψ, eq_of_complex_lem_197]
  have hav := aux_lem_117 Λ p h Γ p1 γ la hV0 hΓ hG hla hγ P aux_sym_7719 z' h_step_19927 hx
  have h_step_699 : la - γ ∈ Stab Λ p := by rw [← hγ]; exact (aux_lem_5750 h la).2
  have h_step_31848 : ∀ i, la i ∈ (Λ.aux_sym_7739 i).lattice := fun i => hla i (Set.mem_univ i)
  have m1 : ∀ i, -(la - γ) i ∈ aux_sym_6772 (la - γ) γ p1 Γ i := fun i => Finset.mem_insert_self _ _
  have aux_sym_1112 : ∀ i, γ i + p1 i ∈ aux_sym_6772 (la - γ) γ p1 Γ i :=
    fun i => Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have aux_sym_9946 : ∀ i, ∀ g ∈ Γ, γ i - g i ∈ aux_sym_6772 (la - γ) γ p1 Γ i := fun i g hg =>
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hg)))
  have aux_sym_3185 : ∀ i, ∀ g ∈ Γ, 2 * p1 i + γ i + g i ∈ aux_sym_6772 (la - γ) γ p1 Γ i := fun i g hg =>
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (Finset.mem_image_of_mem (fun g => 2 * p1 i + γ i + g i) hg)))
  have h_step_10082 : complexDef_528 Λ (z' + (la - γ)) := by
    intro i hi
    apply hav i _ (m1 i)
    have : z' i - -(la - γ) i = (z' + (la - γ)) i := by simp only [Pi.add_apply, Pi.sub_apply]; ring
    rw [this]
    exact hi
  have h_step_3610 : z' ∈ aux_sym_4529 Λ p := ⟨h_step_19927, fun b hb => by
    rw [hψ]
    exact (MvPolynomial.mem_zeroLocus_iff.mp hP) b hb⟩
  have aux_sym_6080 := h_step_31821 l Λ p z' (la - γ) h_step_3610 h_step_699 h_step_10082
  have aux_sym_3994 : z' - γ = (z' + (la - γ)) + -la := by abel
  have hfz : complexDef_528 Λ (z' - γ) := by
    intro i hi
    apply h_step_10082 i
    have : (z' + (la - γ)) i = (z' - γ) i + la i := by simp only [Pi.add_apply, Pi.sub_apply]; ring
    rw [this]
    exact (Λ.aux_sym_7739 i).lattice.add_mem hi (h_step_31848 i)
  have hfp : complexDef_528 Λ (z' - γ - p1) := by
    intro i hi
    apply hav i _ (aux_sym_1112 i)
    have : (z' - γ - p1) i = z' i - (γ i + p1 i) := by simp only [Pi.sub_apply]; ring
    rwa [this] at hi
  refine ⟨z' - γ, ⟨⟨hfz, fun b hb => ?_⟩, hfp, fun g hg => ⟨?_, fun i hi heq => ?_⟩⟩, by rw [sub_add_cancel]; exact hψ⟩
  · rw [aux_sym_3994, eq_of_complex_lem_1023 Λ _ _ (Λ.aux_sym_2064.neg_mem hla)]
    exact aux_sym_6080.2 b hb
  · intro i hi
    apply hav i _ (aux_sym_9946 i g hg)
    have : (z' - γ + g) i = z' i - (γ i - g i) := by simp only [Pi.add_apply, Pi.sub_apply]; ring
    rwa [this] at hi
  · have ha : (z' - γ) i - p1 i ∉ (Λ.aux_sym_7739 i).lattice := by
      have := hfp i
      simpa only [Pi.sub_apply] using this
    have hb : p1 i + g i ∉ (Λ.aux_sym_7739 i).lattice := by
      intro hb
      apply (hG.2 i hi).1 g hg
      rw [two_mul]
      exact (Λ.aux_sym_7739 i).lattice.add_mem hb hb
    have hw : PeriodPair.weierstrassP (Λ.aux_sym_7739 i) ((z' - γ) i - p1 i) =
        PeriodPair.weierstrassP (Λ.aux_sym_7739 i) (p1 i + g i) := by
      simp only [AuxNs420.aux_decl_281] at heq
      linear_combination -heq
    rcases aux_sym_2481 hinj (Λ.aux_sym_7739 i) _ _ ha hb hw with h1 | h1
    · apply hav i _ (aux_sym_3185 i g hg)
      have : (z' - γ) i - p1 i - (p1 i + g i) = z' i - (2 * p1 i + γ i + g i) := by
        simp only [Pi.sub_apply]; ring
      rwa [this] at h1
    · apply hav i _ (aux_sym_9946 i g hg)
      have : (z' - γ) i - p1 i + (p1 i + g i) = z' i - (γ i - g i) := by
        simp only [Pi.sub_apply]; ring
      rwa [this] at h1

theorem mem_of_mvpoly_complex_lem_11 (h_step_31821 : idealComplexDef_13) (hinj : weierstrassComplexDef_14) (hon : weierstrassComplexDef_11) [hp : p.IsPrime]
    (hV0 : ∀ (i : Fin 4) (c : ℂ), aux_sym_1878 i - MvPolynomial.C c ∈ p → ∀ w ∈ Stab Λ p, w i = 0)
    (hΓ : ∀ g ∈ Γ, ∃ la ∈ Λ.aux_sym_2064, proj h la = g) (hG : AuxStruct27 Λ p J Γ p1) (h_step_17468 : aux_decl_554 Λ ≤ p)
    (hla : la ∈ Λ.aux_sym_2064) (hγ : proj h la = γ) (e : aux_sym_7951) (he : e ∉ p) (q : aux_sym_7951)
    (hq : ∀ z, aux_sym_7570 Λ p J Γ p1 z → MvPolynomial.aeval (Λ.aux_sym_18 (z + γ)) e ≠ 0 →
      MvPolynomial.aeval (Λ.aux_sym_18 (z + γ)) q = 0) : q ∈ p := by
  have hmem : e * aux_sym_2418 Λ p Γ p1 γ la * q ∈
      MvPolynomial.vanishingIdeal ℂ (MvPolynomial.zeroLocus ℂ p) := by
    rw [MvPolynomial.mem_vanishingIdeal_iff]
    intro P hP
    rw [map_mul, map_mul]
    by_cases h1 : MvPolynomial.aeval P (aux_sym_2418 Λ p Γ p1 γ la) = 0
    · rw [h1, mul_zero, zero_mul]
    obtain ⟨z, hz, rfl⟩ := aux_decl_252 Λ p h Γ p1 γ la h_step_31821 hinj hon hV0 hΓ hG h_step_17468 hla hγ P hP h1
    by_cases h2 : MvPolynomial.aeval (Λ.aux_sym_18 (z + γ)) e = 0
    · rw [h2, zero_mul, zero_mul]
    · rw [hq z hz h2, mul_zero]
  rw [MvPolynomial.vanishingIdeal_zeroLocus_eq_radical, hp.radical] at hmem
  rcases hp.mem_or_mem hmem with h1 | h1
  · rcases hp.mem_or_mem h1 with h2 | h2
    · exact absurd h2 he
    · exact absurd h2 (aux_lem_1851 Λ p Γ p1 γ la)
  · exact h1

theorem sum_eq_of_complex_finset_lem_9 {m : ℕ} (cc : Fin m → ℂ) (u : Fin m → Fin 4 → ℂ) (b : aux_sym_7951) (s : Finset (Fin m)) :
    Λ.aux_sym_3308 (∑ j ∈ s, cc j • u j) b = ∑ j ∈ s, cc j • Λ.aux_sym_3308 (u j) b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Z.aux_lem_4912]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Z.aux_lem_16951, Derivation.add_apply, Z.aux_eq_lem_14524,
      Derivation.smul_apply, ih]

end Points

end

end aux_sym_8266.aux_sym_6392.AuxNs6063

namespace aux_sym_8266.aux_sym_6392

open aux_sym_8266.aux_sym_6392.Z aux_sym_8266.aux_sym_6392.AuxNs6063

theorem aux_lem_28068 : Z.mvpolyLinIndepIdealDef := by
  intro hon hinj l Λ F n c p e J h Γ p1 m u hprime h_step_17468 h_step_55579 he hep _ hm hu hli hΓ hG γ h_step_26418 k
  classical
  obtain ⟨la, hla, hγ⟩ := hΓ γ h_step_26418
  have hV0 := aux_lem_3660 hinj l Λ p hprime h_step_17468
  have hc : 1 ≤ c := by
    by_contra hc0
    have h_step_39290 : c = 0 := by omega
    subst h_step_39290
    apply he
    apply h_step_55579
    apply hep
    rw [pow_zero, Ideal.one_eq_top, Ideal.mul_top]
    exact Ideal.mem_span_singleton_self e
  have K := mem_of_mvpoly_complex_lem_11 Λ p h Γ p1 γ la aux_lem_5513 hinj hon hV0 hΓ hG h_step_17468 hla hγ e he
  let h_step_23797 : Set (Fin m → ℂ) := {x | ∃ b z, b ∈ p ∧ aux_sym_7570 Λ p J Γ p1 z ∧
    MvPolynomial.aeval (Λ.aux_sym_18 (z + γ)) e ≠ 0 ∧
    x = fun j => MvPolynomial.aeval (Λ.aux_sym_18 (z + γ)) (Λ.aux_sym_3308 (u j) b)}
  have h_step_26873 : Submodule.span ℂ h_step_23797 = ⊤ := by
    by_contra aux_sym_8036
    obtain ⟨f, aux_sym_706, h_step_21156⟩ :=
      Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.mpr aux_sym_8036) inferInstance
    let cc : Fin m → ℂ := fun i => f (fun j => if i = j then 1 else 0)
    have h_step_50768 : (∑ j, cc j • u j) ∈ auxDef_222 J :=
      Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hu j)
    have h_step_28362 : (∑ j, cc j • u j) ∈ Stab Λ p := by
      intro b hb
      refine K _ fun z hz h_step_7548 => ?_
      have hx : (fun j => MvPolynomial.aeval (Λ.aux_sym_18 (z + γ)) (Λ.aux_sym_3308 (u j) b)) ∈ h_step_23797 :=
        ⟨b, z, hb, hz, h_step_7548, rfl⟩
      have hfx : f (fun j => MvPolynomial.aeval (Λ.aux_sym_18 (z + γ)) (Λ.aux_sym_3308 (u j) b)) = 0 := by
        have := Submodule.mem_map_of_mem (f := f) (Submodule.subset_span hx)
        rw [h_step_21156] at this
        exact (Submodule.mem_bot _).mp this
      rw [LinearMap.pi_apply_eq_sum_univ] at hfx
      rw [sum_eq_of_complex_finset_lem_9, map_sum]
      rw [← hfx]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, smul_eq_mul, smul_eq_mul, mul_comm]
    have h_step_34911 : (∑ j, cc j • u j) = 0 :=
      Submodule.disjoint_def.mp h.disjoint _ h_step_50768 h_step_28362
    have hcc : ∀ j, cc j = 0 := Fintype.linearIndependent_iff.mp hli cc h_step_34911
    apply aux_sym_706
    refine LinearMap.ext fun x => ?_
    rw [LinearMap.pi_apply_eq_sum_univ, LinearMap.zero_apply]
    exact Finset.sum_eq_zero fun j _ => by rw [show f _ = cc j from rfl, hcc j, smul_zero]
  obtain ⟨B, hBS, h_step_8328, h_step_40114⟩ := exists_linearIndependent ℂ h_step_23797
  have : Finite B := h_step_40114.finite
  haveI : Fintype B := Fintype.ofFinite B
  have hcard : Fintype.card B ≤ 4 := by
    have h1 : Fintype.card B ≤ m := by
      have := h_step_40114.fintype_card_le_finrank
      rw [Module.finrank_fin_fun] at this
      convert this using 1
    have h2 : J.card ≤ 4 := by simpa using Finset.card_le_univ J
    omega
  choose aux_sym_1749 aux_sym_5578 h_step_51704 h_step_45611 h_step_7548 hxe using fun x : B => hBS x.2
  let hh : B → MvPowerSeries (Fin m) ℂ := fun x => mvpolyComplexAevalDef_6 Λ u (aux_sym_5578 x + γ) (aux_sym_1749 x)
  have aux_sym_8602 : ∀ x, MvPowerSeries.constantCoeff (hh x) = 0 := by
    intro x
    rw [mvpoly_aeval_eq_of_complex_lem_10]
    have := mvpoly_aeval_eq_zero_of_ideal_lem Λ aux_lem_5513 p h (aux_sym_5578 x) la hla (h_step_45611 x).1
      (by rw [hγ]; exact ((h_step_45611 x).2.2 γ h_step_26418).1) (aux_sym_1749 x) (h_step_51704 x)
    rwa [hγ] at this
  let H : Ideal (MvPowerSeries (Fin m) ℂ) := Ideal.span (Set.range hh)
  have h2 : aux_sym_6263 m ≤ H ⊔ aux_sym_6263 m ^ 2 := by
    intro f hf
    obtain ⟨q, rfl, _⟩ := aux_decl_758 f hf
    refine Ideal.sum_mem _ fun j _ => Ideal.mul_mem_right _ _ ?_
    have h_step_54970 : (fun j' => if j = j' then (1 : ℂ) else 0) ∈ Submodule.span ℂ (Set.range (Subtype.val : B → Fin m → ℂ)) := by
      rw [Subtype.range_coe, h_step_8328, h_step_26873]
      trivial
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp h_step_54970
    have hg : (∑ x, a x • hh x) ∈ H :=
      Ideal.sum_mem _ fun x _ => Submodule.smul_of_tower_mem _ _ (Ideal.subset_span ⟨x, rfl⟩)
    have hr : MvPowerSeries.X j - ∑ x, a x • hh x ∈ aux_sym_6263 m ^ 2 := by
      refine mem_of_complex_coeff_lem_2 _ ?_ fun k' => ?_
      · show MvPowerSeries.constantCoeff _ = 0
        rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, map_sub, map_sum]
        simp only [MvPowerSeries.coeff_smul, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, aux_sym_8602,
          MvPowerSeries.constantCoeff_X, mul_zero, Finset.sum_const_zero, sub_zero]
      · rw [map_sub, map_sum]
        have e1 : ∀ x : B, MvPowerSeries.coeff (Finsupp.single k' 1) (a x • hh x) =
            a x * (x : Fin m → ℂ) k' := by
          intro x
          rw [map_smul, mvpoly_coeff_of_complex_lem, smul_eq_mul, hxe x]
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
  have hk := le_of_ideal_complex_lem_2 H h2 k
  have hgen : Ideal.span (Set.range fun x => hh x ^ c) ≤ mvpolyIdealComplexDef Λ F n p J Γ p1 u γ := by
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨x, rfl⟩
    have hmem : mvpolyComplexAevalDef_6 Λ u (aux_sym_5578 x + γ) (e * aux_sym_1749 x ^ c) ∈ mvpolyIdealComplexDef Λ F n p J Γ p1 u γ :=
      Ideal.subset_span ⟨aux_sym_5578 x, e * aux_sym_1749 x ^ c, h_step_45611 x,
        hep (Ideal.mul_mem_mul (Ideal.mem_span_singleton_self e) (Ideal.pow_mem_pow (h_step_51704 x) c)),
        rfl⟩
    rw [eq_of_complex_lem_33] at hmem
    have hu' : IsUnit (mvpolyComplexAevalDef_6 Λ u (aux_sym_5578 x + γ) e) := by
      rw [MvPowerSeries.isUnit_iff_constantCoeff, mvpoly_aeval_eq_of_complex_lem_10]
      exact Ne.isUnit (h_step_7548 x)
    exact (Ideal.unit_mul_mem_iff_mem _ hu').mp hmem
  calc aux_sym_6263 m ^ (4 * c) ≤ (H ⊔ aux_sym_6263 m ^ k) ^ (4 * c) := Ideal.pow_right_mono hk _
    _ ≤ H ^ (4 * c) ⊔ aux_sym_6263 m ^ k := aux_le_lem_10339 H _ (4 * c) (by omega)
    _ ≤ Ideal.span (Set.range fun x => hh x ^ c) ⊔ aux_sym_6263 m ^ k := by
      refine sup_le_sup_right (aux_le_lem_272 hh c (4 * c) hc ?_) _
      have : Fintype.card B * (c - 1) ≤ 4 * (c - 1) := Nat.mul_le_mul_right _ hcard
      omega
    _ ≤ mvpolyIdealComplexDef Λ F n p J Γ p1 u γ ⊔ aux_sym_6263 m ^ k := sup_le_sup_right hgen _

end aux_sym_8266.aux_sym_6392
