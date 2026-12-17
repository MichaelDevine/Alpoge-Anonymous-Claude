module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly2

@[expose] public section

namespace AuxNs3019

open NumberField IsDedekindDomain aux_sym_4157

variable {F : Type} [Field F] [NumberField F]

private lemma finrank_lt_lem_8 : (0 : ℝ) < Module.finrank ℚ F := by
  exact_mod_cast Module.finrank_pos

theorem aux_sym_6339 (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

@[simp] theorem aux_sym_2091 : ht (0 : F) = 0 := by
  simp [ht]

@[simp] theorem aux_sym_7452 : ht (1 : F) = 0 := by
  simp [ht]

@[simp] theorem aux_lem_7544 (x : F) : ht x⁻¹ = ht x := by
  rw [ht, ht, Height.logHeight₁_inv]

@[simp] theorem aux_sym_1665 (x : F) : ht (-x) = ht x := by
  rw [ht, ht, Height.logHeight₁_neg]

theorem aux_eq_lem_12976 (x : F) (n : ℕ) : ht (x ^ n) = n * ht x := by
  rw [ht, ht, Height.logHeight₁_pow, mul_div_assoc]

theorem aux_sym_8418 (x y : F) : ht (x * y) ≤ ht x + ht y := by
  rw [ht, ht, ht, ← add_div]
  exact div_le_div_of_nonneg_right (Height.logHeight₁_mul_le x y) (Nat.cast_nonneg _)

theorem aux_le_lem_9477 (x y : F) : ht (x / y) ≤ ht x + ht y := by
  rw [div_eq_mul_inv, ← aux_lem_7544 y]
  exact aux_sym_8418 x y⁻¹

theorem aux_le_lem_992 (x y : F) : ht (x + y) ≤ ht x + ht y + Real.log 2 := by
  have hd := finrank_lt_lem_8 (F := F)
  have h := Height.logHeight₁_add_le x y
  rw [NumberField.totalWeight_eq_finrank] at h
  rw [ht, ht, ht, div_le_iff₀ hd, add_mul, add_mul, div_mul_cancel₀ _ hd.ne',
    div_mul_cancel₀ _ hd.ne']
  linarith

theorem log_le_lem_657 (x y : F) : ht (x - y) ≤ ht x + ht y + Real.log 2 := by
  rw [sub_eq_add_neg, ← aux_sym_1665 y]
  exact aux_le_lem_992 x (-y)

private lemma le_of_place_lem_102 (w : FinitePlace F) (n : ℤ) : w (n : F) ≤ 1 := by
  rw [← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding]
  exact NumberField.HeightOneSpectrum.adicAbv_intCast_le_one F _ n

theorem log_lem_44 (n : ℤ) : ht (n : F) = Real.log (max |(n : ℝ)| 1) := by
  have hfin (w : FinitePlace F) : Real.posLog (w (n : F)) = 0 := by
    rw [Real.posLog_eq_zero_iff, abs_of_nonneg (apply_nonneg w _)]
    exact le_of_place_lem_102 w n
  have hsum : (∑ v : InfinitePlace F, (v.mult : ℝ)) = Module.finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  rw [ht, NumberField.logHeight₁_eq]
  simp only [hfin, finsum_zero, add_zero, InfinitePlace.map_intCast, Int.norm_eq_abs,
    Real.posLog_abs]
  rw [← Finset.sum_mul, hsum, mul_div_cancel_left₀ _ finrank_lt_lem_8.ne', ← Real.posLog_abs,
    Real.posLog_eq_log_max_one (abs_nonneg _), max_comm]

theorem le_of_finset_lem_129 (S : Finset (HeightOneSpectrum (𝓞 F))) : 0 ≤ aux_decl_841 S :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.log_natCast_nonneg _) (Nat.cast_nonneg _)

theorem le_of_finset_lem_33 {S T : Finset (HeightOneSpectrum (𝓞 F))} (h : S ⊆ T) :
    aux_decl_841 S ≤ aux_decl_841 T :=
  div_le_div_of_nonneg_right
    (Finset.sum_le_sum_of_subset_of_nonneg h fun _ _ _ ↦ Real.log_natCast_nonneg _)
    (Nat.cast_nonneg _)

open Classical in
theorem le_of_finset_lem_10 (S T : Finset (HeightOneSpectrum (𝓞 F))) :
    aux_decl_841 (S ∪ T) ≤ aux_decl_841 S + aux_decl_841 T := by
  rw [aux_decl_841, aux_decl_841, aux_decl_841, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [← Finset.sum_union_inter]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ Real.log_natCast_nonneg _)

open Classical in
noncomputable def finsetDef_122 (x : F) : Finset (HeightOneSpectrum (𝓞 F)) :=
  if h : {v : HeightOneSpectrum (𝓞 F) | v.valuation F x ≠ 1}.Finite then h.toFinset else ∅

private lemma number_field_place_eq_lem (v : HeightOneSpectrum (𝓞 F)) (x : F) :
    FinitePlace.mk v x = (WithZeroMulInt.toNNReal
      (NumberField.HeightOneSpectrum.absNorm_ne_zero v) (v.valuation F x) : ℝ) := by
  rw [FinitePlace.mk_apply, FinitePlace.norm_embedding']

private lemma place_iff_lem (v : HeightOneSpectrum (𝓞 F)) (x : F) :
    FinitePlace.mk v x = 1 ↔ v.valuation F x = 1 := by
  rw [number_field_place_eq_lem, NNReal.coe_eq_one, WithZeroMulInt.toNNReal_eq_one_iff _ _
    (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v).ne']

private lemma place_injective_lem :
    Function.Injective (FinitePlace.mk : HeightOneSpectrum (𝓞 F) → FinitePlace F) :=
  fun _ _ h ↦ FinitePlace.mk_eq_iff.mp h

private lemma place_ne_lem_3 {x : F} (hx : x ≠ 0) :
    {v : HeightOneSpectrum (𝓞 F) | FinitePlace.mk v x ≠ 1}.Finite :=
  Set.Finite.preimage (f := FinitePlace.mk) place_injective_lem.injOn (FinitePlace.hasFiniteMulSupport hx)

private lemma aux_ne_lem_177 {x : F} (hx : x ≠ 0) :
    {v : HeightOneSpectrum (𝓞 F) | v.valuation F x ≠ 1}.Finite := by
  simpa only [ne_eq, place_iff_lem] using place_ne_lem_3 hx

theorem aux_iff_lem_416 {x : F} (hx : x ≠ 0) {v : HeightOneSpectrum (𝓞 F)} :
    v ∈ finsetDef_122 x ↔ v.valuation F x ≠ 1 := by
  simp only [finsetDef_122, aux_ne_lem_177 hx, ↓reduceDIte,
    Set.Finite.mem_toFinset, Set.mem_ofPred_eq]

private lemma place_lt_lem_5 (p : ℕ) (hp : 2 ≤ p) :
    ∃ w : FinitePlace F, w (p : F) < 1 := by
  by_contra! h
  have h1 (w : FinitePlace F) : w (p : F) = 1 :=
    le_antisymm (by simpa using le_of_place_lem_102 w p) (h w)
  have aux_sym_8200 := prod_abs_eq_one (K := F) (x := (p : F)) (by exact_mod_cast (by omega : p ≠ 0))
  rw [finprod_eq_one_of_forall_eq_one h1, mul_one] at aux_sym_8200
  simp only [InfinitePlace.map_natCast, Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
    at aux_sym_8200
  have : (1 : ℝ) < (p : ℝ) ^ Module.finrank ℚ F :=
    one_lt_pow₀ (by exact_mod_cast hp) Module.finrank_pos.ne'
  linarith

private lemma aux_lem_27645 : Infinite (HeightOneSpectrum (𝓞 F)) := by
  choose w hw using fun p : Nat.Primes ↦ place_lt_lem_5 (F := F) p p.2.two_le
  refine Infinite.of_injective (fun p ↦ (w p).maximalIdeal) fun p q hpq ↦ ?_
  have hw' : w p = w q := FinitePlace.maximalIdeal_injective hpq
  by_contra aux_sym_8036
  obtain ⟨a, b, hab⟩ : IsCoprime (p : ℤ) (q : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes p.2 q.2).mpr fun h ↦ aux_sym_8036 (Subtype.ext h))
  have h1 : ((a * p + b * q : ℤ) : F) = 1 := by rw [hab, Int.cast_one]
  have key : w p ((a * p + b * q : ℤ) : F) < 1 := by
    push_cast
    refine lt_of_le_of_lt (FinitePlace.add_le _ _ _) (max_lt ?_ ?_)
    · rw [map_mul]
      exact (mul_le_of_le_one_left (apply_nonneg _ _) (le_of_place_lem_102 _ a)).trans_lt
        (hw p)
    · rw [map_mul, hw']
      exact (mul_le_of_le_one_left (apply_nonneg _ _) (le_of_place_lem_102 _ b)).trans_lt
        (hw q)
  rw [h1, map_one] at key
  exact lt_irrefl _ key

private lemma aux_eq_lem_2799 : finsetDef_122 (0 : F) = ∅ := by
  have := aux_lem_27645 (F := F)
  have hinf : ¬ {v : HeightOneSpectrum (𝓞 F) | v.valuation F 0 ≠ 1}.Finite := by
    simpa using Set.infinite_univ (α := HeightOneSpectrum (𝓞 F))
  simp only [finsetDef_122, hinf, ↓reduceDIte]

private lemma aux_sym_7880 {a : WithZero (Multiplicative ℤ)} (h0 : a ≠ 0)
    (h : a < 1) : a ≤ WithZero.exp (-1) := by
  rw [← WithZero.exp_log h0] at h ⊢
  rw [WithZero.exp_lt_one_iff] at h
  rw [WithZero.exp_le_exp]
  omega

private lemma exp_eq_of_nnreal_lem {e : NNReal} (he : e ≠ 0) (k : ℤ) :
    WithZeroMulInt.toNNReal he (WithZero.exp k) = e ^ k := by
  rw [WithZeroMulInt.toNNReal_neg_apply he WithZero.exp_ne_zero]
  rfl

private lemma aux_sym_7228 {x : F} (hx : x ≠ 0) (v : HeightOneSpectrum (𝓞 F)) (m : ℕ)
    (aux_sym_6589 : v.valuation F x ≤ WithZero.exp (-(m : ℤ))) :
    m * Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤ Real.posLog (FinitePlace.mk v x⁻¹) := by
  have hN : (1 : ℝ) < (Ideal.absNorm v.asIdeal : ℝ) := by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v
  have ha : 0 < FinitePlace.mk v x := FinitePlace.pos_iff.mpr hx
  have hle : FinitePlace.mk v x ≤ ((Ideal.absNorm v.asIdeal : ℝ) ^ m)⁻¹ := by
    rw [number_field_place_eq_lem]
    have := (WithZeroMulInt.toNNReal_strictMono
      (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v)).monotone aux_sym_6589
    rw [exp_eq_of_nnreal_lem] at this
    have := NNReal.coe_le_coe.mpr this
    simpa [zpow_neg, zpow_natCast] using this
  have h_step_10881 : (0 : ℝ) < (Ideal.absNorm v.asIdeal : ℝ) ^ m := by positivity
  have aux_sym_1561 : (Ideal.absNorm v.asIdeal : ℝ) ^ m ≤ (FinitePlace.mk v x)⁻¹ :=
    (le_inv_comm₀ ha h_step_10881).mp hle
  rw [map_inv₀, ← Real.log_pow]
  exact (Real.log_le_log h_step_10881 aux_sym_1561).trans (le_max_right _ _)

private lemma sum_le_lem_80 (y : F) (hy : y ≠ 0) (T : Finset (HeightOneSpectrum (𝓞 F))) :
    ∑ v ∈ T, Real.posLog (FinitePlace.mk v y) ≤ Height.logHeight₁ y := by
  classical
  have hfin := place_ne_lem_3 hy
  have hsupp : Function.support (fun v : HeightOneSpectrum (𝓞 F) ↦ Real.posLog (FinitePlace.mk v y))
      ⊆ ↑(T ∪ hfin.toFinset) := by
    intro v aux_sym_6589
    simp only [Finset.coe_union, Set.Finite.coe_toFinset]
    right
    intro h1
    exact aux_sym_6589 (by simp only [h1, Real.posLog_one])
  have aux_sym_6822 : ∑ᶠ w : FinitePlace F, Real.posLog (w y) =
      ∑ v ∈ T ∪ hfin.toFinset, Real.posLog (FinitePlace.mk v y) := by
    rw [← finsum_comp_equiv FinitePlace.equivHeightOneSpectrum.symm]
    exact finsum_eq_sum_of_support_subset _ hsupp
  rw [NumberField.logHeight₁_eq]
  calc ∑ v ∈ T, Real.posLog (FinitePlace.mk v y)
      ≤ ∑ v ∈ T ∪ hfin.toFinset, Real.posLog (FinitePlace.mk v y) :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
          fun _ _ _ ↦ Real.posLog_nonneg
    _ = ∑ᶠ w : FinitePlace F, Real.posLog (w y) := aux_sym_6822.symm
    _ ≤ _ := le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦
        mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg)

theorem le_of_exp_finset_lem {x : F} (hx : x ≠ 0) (T : Finset (HeightOneSpectrum (𝓞 F))) (m : ℕ)
    (hT : ∀ v ∈ T, v.valuation F x ≤ WithZero.exp (-(m : ℤ))) : m * aux_decl_841 T ≤ ht x := by
  rw [aux_decl_841, ht, ← Height.logHeight₁_inv, mul_div_assoc']
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [Finset.mul_sum]
  exact (Finset.sum_le_sum fun v aux_sym_6589 ↦ aux_sym_7228 hx v m (hT v aux_sym_6589)).trans
    (sum_le_lem_80 x⁻¹ (inv_ne_zero hx) T)

theorem aux_sym_8866 (x : F) : aux_decl_841 (finsetDef_122 x) ≤ 2 * ht x := by
  classical
  rcases eq_or_ne x 0 with rfl | hx
  · simp [aux_eq_lem_2799, aux_decl_841]
  set Z := (finsetDef_122 x).filter (fun v ↦ v.valuation F x < 1)
  set P := (finsetDef_122 x).filter (fun v ↦ ¬ v.valuation F x < 1)
  have aux_sym_5944 : (1 : ℕ) * aux_decl_841 Z ≤ ht x := by
    refine le_of_exp_finset_lem hx Z 1 fun v aux_sym_6589 ↦ ?_
    exact aux_sym_7880 (by simpa using hx) (Finset.mem_filter.mp aux_sym_6589).2
  have hP : (1 : ℕ) * aux_decl_841 P ≤ ht x⁻¹ := by
    refine le_of_exp_finset_lem (inv_ne_zero hx) P 1 fun v aux_sym_6589 ↦ ?_
    obtain ⟨hs, hlt⟩ := Finset.mem_filter.mp aux_sym_6589
    have aux_sym_8036 := (aux_iff_lem_416 hx).mp hs
    have hgt : 1 < v.valuation F x := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm aux_sym_8036)
    refine aux_sym_7880 (by simpa using hx) ?_
    rw [map_inv₀]
    exact inv_lt_one_of_one_lt₀ hgt
  rw [aux_lem_7544] at hP
  have hu := le_of_finset_lem_10 Z P
  rw [Finset.filter_union_filter_not_eq] at hu
  push_cast at aux_sym_5944 hP
  linarith

theorem AuxNs6231.aux_lem_363 {S : Finset (HeightOneSpectrum (𝓞 F))} {y : F} {n : ℕ} (hn : 0 < n)
    (h : AuxNs6231 S (y ^ n)) : AuxNs6231 S y := by
  intro v aux_sym_6589
  have := h v aux_sym_6589
  rw [map_pow] at this
  exact (pow_le_one_iff hn.ne').mp this

end AuxNs3019
