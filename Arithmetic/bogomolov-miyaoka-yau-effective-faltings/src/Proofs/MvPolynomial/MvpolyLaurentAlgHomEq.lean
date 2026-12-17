import Proofs.MvPolynomial.MvpolyLaurentMatrixEq6

noncomputable section

open MvPolynomial
open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.AuxNs1513.AuxNs3344.AuxNs41.MvpolyLaurentNs2

open aux_sym_5167.aux_sym_7962.AuxNs1513 aux_sym_5167.aux_sym_7962.AuxNs1513.AuxNs3344.AuxNs41.MvpolyPowerSeriesNs
  aux_sym_5167.aux_sym_7962.AuxNs1513.AuxNs3344.AuxNs41.MvpolyLaurentNs17

variable {R : Type} [CommRing R]

private lemma laurent_alg_hom_eq_lem_28 (c : R) : algebraMap R R⸨X⸩ c = HahnSeries.single 0 c := by
  rw [HahnSeries.algebraMap_apply']
  simp [HahnSeries.ofPowerSeries_C, HahnSeries.C_apply]

private lemma le_of_laurent_lem_2 {x : R⸨X⸩} {a : ℤ} (h : (a : WithTop ℤ) ≤ x.orderTop) (n : ℕ) :
    ((n * a : ℤ) : WithTop ℤ) ≤ (x ^ n).orderTop := by
  induction n with
  | zero =>
    rw [pow_zero, ← HahnSeries.single_zero_one]
    simpa using HahnSeries.orderTop_single_le (a := (0 : ℤ)) (r := (1 : R))
  | succ n ih =>
    rw [pow_succ]
    refine le_trans ?_ HahnSeries.orderTop_add_le_mul
    have := add_le_add ih h
    rw [← WithTop.coe_add] at this
    simpa [add_mul] using this

private lemma aeval_le_lem_8 {X : Fin 3 → R⸨X⸩} (hX : ∀ i, ((0 : ℤ) : WithTop ℤ) ≤ (X i).orderTop)
    (F : MvPolynomial (Fin 3) R) : ((0 : ℤ) : WithTop ℤ) ≤ (aeval X F).orderTop := by
  induction F using MvPolynomial.induction_on with
  | C c =>
    rw [aeval_C, laurent_alg_hom_eq_lem_28]
    exact HahnSeries.orderTop_single_le
  | add p q hp hq => rw [map_add]; exact le_trans (le_min hp hq) HahnSeries.min_orderTop_le_orderTop_add
  | mul_X p i hp =>
    rw [map_mul, aeval_X]
    refine le_trans ?_ HahnSeries.orderTop_add_le_mul
    simpa using add_le_add hp (hX i)


private lemma le_of_laurent_lem_3 {δ : ℕ} {G : AuxNs781 R} {X : Fin 3 → R⸨X⸩} (hP : laurentCoeffFinsuppDef δ G X) (i : Fin 3) :
    ((0 : ℤ) : WithTop ℤ) ≤ (X i).orderTop := by
  obtain ⟨ρ, hρ⟩ := hP.2.2.2.2.2
  rw [HahnSeries.le_orderTop_iff_forall]
  intro j hj
  exact (hρ.2.1 i).2 j (by exact_mod_cast hj)

private lemma le_of_laurent_lem {δ : ℕ} {G : AuxNs781 R} {X : Fin 3 → R⸨X⸩} (hP : laurentCoeffFinsuppDef δ G X) :
    ((1 : ℤ) : WithTop ℤ) ≤ (X 2).orderTop := by
  obtain ⟨ρ, hρ⟩ := hP.2.2.2.2.2
  rw [HahnSeries.le_orderTop_iff_forall]
  intro j hj
  have hj' : j < 1 := by exact_mod_cast hj
  rcases lt_or_eq_of_le (show j ≤ 0 by omega) with h | h
  · exact (hρ.2.1 2).2 j h
  · rw [h]; simpa using (hρ.2.1 2).1

private lemma coeff_eq_zero_lem_28 {δ : ℕ} {G : AuxNs781 R} {X : Fin 3 → R⸨X⸩} (hP : laurentCoeffFinsuppDef δ G X) {e u : R⸨X⸩}
    (hu : u ∈ (aeval X : AuxNs781 R →ₐ[R] R⸨X⸩).range) {n : ℕ} (he : 1 - e = X 2 ^ (n + 1) * u) {i : ℤ}
    (hi : i < n + 1) : e.coeff i = if i = 0 then 1 else 0 := by
  have h_step_26621 : (((n + 1 : ℕ) : ℤ) : WithTop ℤ) ≤ (X 2 ^ (n + 1) * u).orderTop := by
    obtain ⟨U, rfl⟩ := hu
    refine le_trans ?_ HahnSeries.orderTop_add_le_mul
    have h1 := le_of_laurent_lem_2 (le_of_laurent_lem hP) (n + 1)
    have h2 := aeval_le_lem_8 (le_of_laurent_lem_3 hP) U
    have := add_le_add h1 h2
    rw [← WithTop.coe_add] at this
    simpa using this
  have hz := HahnSeries.coeff_eq_zero_of_lt_orderTop (lt_of_lt_of_le (by exact_mod_cast hi) h_step_26621)
  rw [← he] at hz
  have : e = 1 - (1 - e) := by ring
  rw [this, HahnSeries.coeff_sub, hz, sub_zero, ← HahnSeries.single_zero_one, HahnSeries.coeff_single]
  by_cases h0 : i = 0 <;> simp [h0]

section Domain

variable {D : Type} [CommRing D] [IsDomain D]

private def laurentAevalDef_2 (X : Fin 3 → D⸨X⸩) (E : ℕ → AuxNs781 D) (n : ℕ) : D⸨X⸩ :=
  HahnSeries.single (-((n + 1 : ℕ) : ℤ)) (1 : D) * aeval X (E n)

private lemma aeval_eq_of_laurent_lem {X : Fin 3 → D⸨X⸩} (hs : X 0 = HahnSeries.single 1 1) (E : ℕ → AuxNs781 D)
    (n : ℕ) : laurentAevalDef_2 X E n * X 0 ^ (n + 1) = aeval X (E n) := by
  rw [laurentAevalDef_2, hs, HahnSeries.single_pow, mul_comm, ← mul_assoc, HahnSeries.single_mul_single]
  simp

private lemma coeff_eq_of_laurent_lem_6 {δ : ℕ} {G : AuxNs781 D} {X : Fin 3 → D⸨X⸩} (hP : laurentCoeffFinsuppDef δ G X)
    {E : ℕ → AuxNs781 D} (hE : laurentAlgHomAevalDef δ X E) (n m : ℕ) :
    (laurentAevalDef_2 X E n).coeff (-((m + 1 : ℕ) : ℤ)) = if m = n then 1 else 0 := by
  rw [laurentAevalDef_2, HahnSeries.coeff_single_mul, one_mul]
  obtain ⟨u, hu, he⟩ := (hE n).2.1
  rw [coeff_eq_zero_lem_28 hP hu he (by push_cast; omega)]
  by_cases h : m = n
  · subst h; simp
  · rw [if_neg (by push_cast; omega), if_neg h]

private lemma laurent_alg_hom_mem_lem_2 {X : Fin 3 → D⸨X⸩} (hs : X 0 = HahnSeries.single 1 1)
    {δ : ℕ} {E : ℕ → AuxNs781 D} (hE : laurentAlgHomAevalDef δ X E) (n : ℕ) :
    laurentAevalDef_2 X E n * X 2 ^ (n + 1) ∈ (aeval X : AuxNs781 D →ₐ[D] D⸨X⸩).range := by
  obtain ⟨w, hw, hw'⟩ := (hE n).2.2.1
  have : laurentAevalDef_2 X E n * X 2 ^ (n + 1) = w := by
    rw [laurentAevalDef_2, mul_assoc, mul_comm (aeval X (E n)), hw', ← mul_assoc, hs, HahnSeries.single_pow,
      HahnSeries.single_mul_single]
    simp
  rw [this]
  exact hw


lemma aux_lem_5128 {P : AuxNs781 R} {M : ℕ}
    (h : ∀ i k, M < i + k → coeffSumDef_6 P i k = 0) : (aux_sym_45 M P).IsHomogeneous M := by
  intro d hd
  have hd' := mem_support_iff.mpr hd
  obtain ⟨m, hm, hdm⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hd')
  have h_step_8357 := Finset.mem_singleton.mp (support_monomial_subset hdm)
  rw [h_step_8357] at hd
  rw [coeff_eq_lem] at hd
  have hle : m 0 + m 2 ≤ M := by
    by_contra hlt
    exact hd (h _ _ (by omega))
  rw [h_step_8357]
  have := aux_eq_lem_11450 (D := M) hle
  simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one]
  exact this

lemma aux_eq_lem_4854 (t : Fin 3 →₀ ℕ) (a : R) (i k : ℕ) :
    coeffSumDef_6 (monomial t a) i k = if t 0 = i ∧ t 2 = k then a else 0 := by
  rw [coeff_finsupp_eq_lem_4, aux_eq_lem_6487, coeff_monomial]
  by_cases h : t 0 = i ∧ t 2 = k
  · rw [if_pos, if_pos h]
    rw [h.1, h.2]
  · rw [if_neg, if_neg h]
    intro he
    apply h
    have h0 := DFunLike.congr_fun he 0
    have h2 := DFunLike.congr_fun he 2
    simp at h0 h2
    exact ⟨h0, h2⟩

def aux_sym_1342 (L : ℕ) (F : AuxNs781 R) : AuxNs781 R :=
  ∑ m ∈ F.support.filter (fun m => L ≤ m 0), monomial (m - Finsupp.single 0 L) (F.coeff m)

lemma aux_eq_lem_16535 (L : ℕ) (F : AuxNs781 R) (i k : ℕ) :
    coeffSumDef_6 (aux_sym_1342 L F) i k = coeffSumDef_6 F (i + L) k := by
  rw [aux_sym_1342, sum_eq_of_finset_lem_53]
  simp only [aux_eq_lem_4854, Finsupp.tsub_apply, Finsupp.single_apply]
  rw [Finset.sum_filter, coeffSumDef_6, Finset.sum_filter]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq, tsub_zero]
  by_cases h1 : L ≤ m 0 <;> by_cases h2 : m 2 = k <;> by_cases h3 : m 0 = i + L <;> simp [h1, h2, h3] <;> omega

def aux_sym_1769 (L : ℕ) (F : AuxNs781 R) : AuxNs781 R := F - MvPolynomial.X 0 ^ L * aux_sym_1342 L F

lemma aux_lt_lem_825 (L : ℕ) (F : AuxNs781 R) (i k : ℕ) :
    coeffSumDef_6 (aux_sym_1769 L F) i k = if i < L then coeffSumDef_6 F i k else 0 := by
  rw [aux_sym_1769, aux_eq_lem_16086, mvpoly_le_lem_258, aux_eq_lem_16535]
  by_cases h : i < L
  · rw [if_neg (by omega), if_pos h, sub_zero]
  · rw [if_pos (by omega), if_neg h, Nat.sub_add_cancel (by omega), sub_self]

lemma aux_eq_zero_lem_1416 {F : AuxNs781 R} {δ : ℕ} (hF : degreeOf 2 F < δ) {i k : ℕ} (hk : δ ≤ k) :
    coeffSumDef_6 F i k = 0 := by
  apply Finset.sum_eq_zero
  intro m hm
  obtain ⟨hm, -, h2⟩ := Finset.mem_filter.mp hm
  exfalso
  have := monomial_le_degreeOf 2 hm
  omega

theorem coeff_eq_of_laurent_sum_lem (hB : AuxNs1996) (hK : auxDef_277) {δ : ℕ} {G : AuxNs781 D}
    {X : Fin 3 → D⸨X⸩} (hP : laurentCoeffFinsuppDef δ G X) {E : ℕ → AuxNs781 D} (hE : laurentAlgHomAevalDef δ X E) (c : ℕ →₀ D)
    (h0 : (c.sum fun n a => a • auxDef_10865 δ E n) = 0) :
    ∃ y ∈ aux_decl_46 X, ∀ n : ℕ, y.coeff (-(n + 1 : ℕ) : ℤ) = c n := by
  have hδ := lt_of_laurent_lem_2 hP
  have hs : X 0 = HahnSeries.single 1 1 := hP.2.2.2.1
  have h1 : X 1 = 1 := hP.2.2.2.2.1
  obtain ⟨ρ, hρ⟩ := hP.2.2.2.2.2
  have hz : ∀ n ≤ 0, (X 2).coeff n = 0 := by
    intro n hn
    rcases lt_or_eq_of_le hn with h | h
    · exact (hρ.2.1 2).2 n h
    · rw [h]; simpa using (hρ.2.1 2).1
  set L := c.support.sup id + δ + 1 with hL
  have h_step_25519 : ∀ n ∈ c.support, n + 1 ≤ L := fun n hn => by
    have := Finset.le_sup (f := id) hn
    simp only [id] at this
    omega
  set W := ∑ n ∈ c.support, algebraMap D D⸨X⸩ (c n) * laurentAevalDef_2 X E n with hW
  set F := ∑ n ∈ c.support, C (c n) * (MvPolynomial.X 0 ^ (L - (n + 1)) * E n) with hF
  have h_step_8023 : W * X 0 ^ L = aeval X F := by
    rw [hW, hF, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [map_mul, aeval_C, map_mul, map_pow, aeval_X, ← aeval_eq_of_laurent_lem hs E n]
    conv_lhs => rw [show L = (n + 1) + (L - (n + 1)) by have := h_step_25519 n hn; omega, pow_add]
    ring
  have h_step_16388 : ∀ m : ℕ, W.coeff (-(m + 1 : ℕ) : ℤ) = c m := by
    intro m
    rw [hW]
    simp only [HahnSeries.coeff_sum, laurent_alg_hom_eq_lem_28, HahnSeries.coeff_single_mul, sub_zero,
      coeff_eq_of_laurent_lem_6 hP hE, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
    split_ifs with hm
    · rfl
    · exact (Finsupp.notMem_support_iff.mp hm).symm
  have h_step_4508 : ∀ i, X i ∈ (aeval X : AuxNs781 D →ₐ[D] D⸨X⸩).range := fun i => ⟨MvPolynomial.X i, aeval_X _ _⟩
  have h_step_52757 : W * X 2 ^ L ∈ (aeval X : AuxNs781 D →ₐ[D] D⸨X⸩).range := by
    rw [hW, Finset.sum_mul]
    refine Subalgebra.sum_mem _ fun n hn => ?_
    rw [mul_assoc, show L = (n + 1) + (L - (n + 1)) by have := h_step_25519 n hn; omega, pow_add,
      ← mul_assoc (laurentAevalDef_2 X E n)]
    exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (Subalgebra.mul_mem _
      (laurent_alg_hom_mem_lem_2 hs hE n) (Subalgebra.pow_mem _ (h_step_4508 2) _))
  have h_step_33338 : degreeOf 2 F < δ := by
    rw [hF]
    refine Finset.sum_induction _ (fun P : AuxNs781 D => degreeOf 2 P < δ) (fun a b ha hb =>
      lt_of_le_of_lt (degreeOf_add_le _ _ _) (max_lt ha hb)) (by simpa using hδ) ?_
    intro n _
    exact lt_of_le_of_lt (degreeOf_C_mul_le _ _ _) (mvpoly_lt_lem_8 (hE n).1 _)
  have h_step_33026 : ∀ i k, i < L → L < i + k → coeffSumDef_6 F i k = 0 := by
    intro i k hi hik
    by_cases hk : δ ≤ k
    · exact aux_eq_zero_lem_1416 h_step_33338 hk
    have hmem : (⟨k, L - i⟩ : Σ _ : ℕ, ℕ) ∈ (Finset.range δ).sigma fun k => Finset.Ioo 0 k := by
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ioo]
      omega
    set ι := (aux_sym_1882 δ).symm ⟨_, hmem⟩
    have hι : aux_sym_1882 δ ι = ⟨_, hmem⟩ := by simp [ι]
    have aux_sym_1515 := congrFun h0 ι
    rw [Finsupp.sum, Finset.sum_apply, Pi.zero_apply] at aux_sym_1515
    have h_step_316 : (aux_sym_1882 δ ι).1.2 ≤ L := by rw [hι]; dsimp only; omega
    have key : coeffSumDef_6 F (L - (aux_sym_1882 δ ι).1.2) (aux_sym_1882 δ ι).1.1 =
        ∑ n ∈ c.support, (c n • auxDef_10865 δ E n) ι := by
      rw [hF, sum_eq_of_finset_lem_53]
      refine Finset.sum_congr rfl fun n hn => ?_
      have := h_step_25519 n hn
      rw [aux_eq_lem_11516, mvpoly_le_lem_258, Pi.smul_apply, smul_eq_mul, auxDef_10865]
      congr 1
      by_cases hjn : (aux_sym_1882 δ ι).1.2 ≤ n + 1
      · rw [if_pos (by omega), if_pos hjn]
        congr 1
        omega
      · rw [if_neg (by omega), if_neg hjn]
    rw [aux_sym_1515, hι] at key
    simpa [show L - (L - i) = i by omega] using key
  set a := aeval X (aux_sym_1342 L F) with ha
  have haS : a ∈ (aeval X : AuxNs781 D →ₐ[D] D⸨X⸩).range := ⟨aux_sym_1342 L F, rfl⟩
  set B := aux_sym_45 L (aux_sym_1769 L F) with h_step_18648
  have h_step_37722 : B.IsHomogeneous L := by
    apply aux_lem_5128
    intro i k hik
    rw [aux_lt_lem_825]
    split_ifs with hi
    · exact h_step_33026 i k hi hik
    · rfl
  refine ⟨W - a, ?_, ?_⟩
  · have hyL : (W - a) * X 0 ^ L = aeval X B := by
      rw [h_step_18648, aeval_eq_lem_106 h1, aux_sym_1769, sub_mul, h_step_8023, ha, map_sub, map_mul, map_pow, aeval_X]
      ring
    have hyz : (W - a) * X 2 ^ L ∈ (aeval X : AuxNs781 D →ₐ[D] D⸨X⸩).range := by
      rw [sub_mul]
      exact Subalgebra.sub_mem _ h_step_52757 (Subalgebra.mul_mem _ haS (Subalgebra.pow_mem _ (h_step_4508 2) _))
    obtain ⟨P, hP0⟩ := hyz
    have h_step_23601 : aeval X P = (W - a) * X 2 ^ L := hP0
    obtain ⟨P0, h_step_47142, h_step_35608⟩ := aux_lem_15611 hP hδ P
    obtain ⟨aux_sym_9284, h_step_17208, h_step_9566, h_step_25179⟩ := aeval_lt_of_laurent_lem hP hδ
      (h_step_37722.mul (isHomogeneous_X_pow (2 : Fin 3) L))
    have hdiff : aeval X (MvPolynomial.X 0 ^ L * P0 - aux_sym_9284) = 0 := by
      rw [map_sub, map_mul, map_pow, aeval_X, h_step_35608, h_step_23601, h_step_25179, map_mul, map_pow, aeval_X, ← hyL]
      ring
    have aux_sym_8921 : degreeOf 2 (MvPolynomial.X 0 ^ L * P0 - aux_sym_9284) < δ :=
      lt_of_le_of_lt (degreeOf_sub_le _ _ _) (max_lt (mvpoly_lt_lem_8 h_step_47142 _) h_step_9566)
    have h_step_53092 : (aux_sym_45 L P0).IsHomogeneous L := by
      apply aux_lem_5128
      intro i k hik
      have := eq_zero_of_laurent_aeval_lem hK hP aux_sym_8921 hdiff (i + L) k
      rw [aux_eq_lem_16086, mvpoly_le_lem_258, if_pos (by omega), Nat.add_sub_cancel,
        aux_eq_zero_lem_977 h_step_17208 (by omega), sub_zero] at this
      exact this
    have hreg : AuxNs19 X (W - a) :=
      (AuxNs3344.AuxNs41.MvpolyPowerSeriesNs2.aux_iff_lem_7 (by rw [hs]; simp) (by rw [h1]; simp)
        (hz 0 le_rfl) _).mpr ⟨⟨L, B, h_step_37722, hyL⟩, ⟨L, aux_sym_45 L P0, h_step_53092,
          by rw [aeval_eq_lem_106 h1, h_step_35608, h_step_23601]⟩⟩
    exact (((hB δ D G hP.1).2 _ X ρ hρ).1 _).mpr hreg
  · intro n
    rw [HahnSeries.coeff_sub, h_step_16388]
    have hneg : HahnSeries.coeff a (-((n + 1 : ℕ) : ℤ)) = 0 := by
      apply HahnSeries.coeff_eq_zero_of_lt_orderTop
      refine lt_of_lt_of_le ?_ (aeval_le_lem_8 (le_of_laurent_lem_3 hP) _)
      exact_mod_cast (by omega : (-((n + 1 : ℕ) : ℤ)) < 0)
    rw [hneg, sub_zero]

theorem coeff_sum_iff_of_laurent_lem (hB : AuxNs1996) (hK : auxDef_277) {δ : ℕ} {G : AuxNs781 D}
    {X : Fin 3 → D⸨X⸩} (hP : laurentCoeffFinsuppDef δ G X) {E : ℕ → AuxNs781 D} (hE : laurentAlgHomAevalDef δ X E) (c : ℕ →₀ D) :
    (c.sum fun n a => a • auxDef_10865 δ E n) = 0 ↔
      ∃ y ∈ aux_decl_46 X, ∀ n : ℕ, y.coeff (-(n + 1 : ℕ) : ℤ) = c n :=
  ⟨coeff_eq_of_laurent_sum_lem hB hK hP hE c,
    fun ⟨_, hy, hc⟩ => sum_eq_zero_of_laurent_coeff_lem hB hK hP hE c hy hc⟩

end Domain

end aux_sym_5167.aux_sym_7962.AuxNs1513.AuxNs3344.AuxNs41.MvpolyLaurentNs2
