import Proofs.CoreArithmetic.CoreArithmeticNs50CoreArithmeticStruct452

namespace Arithmetic2.CoreArithmeticNs50
namespace MatrixLinearFieldNs4
open ArtinGaloisNs1868.V IsLocalRing WithZero
open scoped Classical
variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} {f : L}

theorem sum_eq_lem_1344 (V : Comp2 L W) {ι : Type} (s : Finset ι) (a : ι → W) {e : ι → L} (he : ∀ i, e i ∈ V.V) :
    V.zmodZmodDef (∑ i ∈ s, (a i : K) • e i) = ∑ i ∈ s, residue W (a i) • V.zmodZmodDef (e i) := by
  have m : ∀ i, (a i : K) • e i ∈ V.V := fun i => by
    rw [Algebra.smul_def]; exact mul_mem ((V.above _).2 (a i).2) (he i)
  induction s using Finset.induction_on with
  | empty => simp [V.core_arithmetic_eq_zero_lem_196]
  | insert i s n ih =>
    rw [Finset.sum_insert n, Finset.sum_insert n, V.zmod_le_lem_42 (m i) (sum_mem fun j _ => m j), ih, Algebra.smul_def,
      Algebra.smul_def, V.zmod_le_lem_74 ((V.above _).2 (a i).2) (he i), V.val_iff_lem_208]

section Field
variable [IsAlgClosed K] [CoreArithmeticNs2252 K L]

theorem artin_galois_exists_lem_16 (linear_recurrence_eq_lem_96 : f ≠ 0) (P : CoreArithmeticNs226 K L) : P.1 f ≤ 1 ∧ (val_iff_lem_160 K f)⁻ P = 0 ∨ 1 < P.1 f ∧ exp ((val_iff_lem_160 K f)⁻ P) = P.1 f := by
  have := deg_le_lem_64 (k := K) linear_recurrence_eq_lem_96 P
  refine (le_or_gt (P.1 f) 1).imp (fun h => ⟨h, ?_⟩) fun h => ⟨h, by rwa [max_eq_right h.le] at this⟩
  rwa [max_eq_left h, ← exp_zero, exp_inj] at this

theorem witt_subspace_mem_lem_512 (linear_recurrence_eq_lem_96 : f ≠ 0) : f ∈ matrixDef_200 (val_iff_lem_160 K f)⁻ := artin_galois_iff_lem_392.2 fun P => deg_le_lem_64 (k := K) linear_recurrence_eq_lem_96 P ▸ le_max_right _ _

theorem witt_subspace_prop_lem_2 (linear_recurrence_eq_lem_96 : f ≠ 0) {D : CoreArithmeticNs1746 K L} {y : L} (h : y ∈ matrixDef_200 (D + (val_iff_lem_160 K f)⁻)) (h' : f * y ∈ matrixDef_200 (D + (val_iff_lem_160 K f)⁻)) :
    y ∈ matrixDef_200 D := artin_galois_iff_lem_392.2 fun P => by
  rcases artin_galois_exists_lem_16 linear_recurrence_eq_lem_96 P with ⟨-, e⟩ | ⟨l, e⟩
  · simpa only [Finsupp.add_apply, e, add_zero] using artin_galois_iff_lem_392.1 h P
  · have := artin_galois_iff_lem_392.1 h' P
    rw [Finsupp.add_apply, exp_add, e, map_mul, mul_comm] at this
    exact le_of_mul_le_mul_right this (zero_lt_one.trans l)

theorem bound (linear_recurrence_eq_lem_96 : f ≠ 0) {x : L} (h : ∀ P : CoreArithmeticNs226 K L, P.1 f ≤ 1 → P.1 x ≤ 1) : ∃ n : ℕ, x ∈ matrixDef_200 (n • (val_iff_lem_160 K f)⁻) := by
  obtain ⟨E, -, hE⟩ := abs_le_lem_2122 (k := K) x
  obtain ⟨M, hM⟩ := E.finite_range.bddAbove
  refine ⟨M.toNat, artin_galois_iff_lem_392.2 fun P => ?_⟩
  rw [Finsupp.smul_apply]
  rcases artin_galois_exists_lem_16 linear_recurrence_eq_lem_96 P with ⟨l, e⟩ | ⟨l, e⟩
  · rw [e, smul_zero]; exact h P l
  · rw [← e, ← exp_zero, exp_lt_exp] at l
    refine (artin_galois_iff_lem_392.1 hE P).trans (exp_le_exp.2 ((hM ⟨P, rfl⟩).trans ?_))
    rw [nsmul_eq_mul]
    nlinarith [Int.self_le_toNat M, Int.natCast_nonneg M.toNat]

theorem split [CharZero K] (h : ConvexMeasureNs280) (linear_recurrence_eq_lem_96 : f ≠ 0) {D : CoreArithmeticNs1746 K L} (hD : 2 * (genus K L : ℤ) - 1 ≤ D.degree) {x : L}
    (hx : x ∈ matrixDef_200 (D + (val_iff_lem_160 K f)⁻ + (val_iff_lem_160 K f)⁻)) : ∃ b ∈ matrixDef_200 (D + (val_iff_lem_160 K f)⁻), x - f * b ∈ matrixDef_200 (D + (val_iff_lem_160 K f)⁻) := by
  obtain ⟨b, hb, hα⟩ := (h K L).2 (D + (val_iff_lem_160 K f)⁻) D (le_add_of_nonneg_right (negPart_nonneg _)) hD
    (fun P => if P.1 f ≤ 1 then 0 else x / f) fun P => by
      rcases artin_galois_exists_lem_16 linear_recurrence_eq_lem_96 P with ⟨l, e⟩ | ⟨l, e⟩
      · simp [l]
      · have := artin_galois_iff_lem_392.1 hx P
        rw [Finsupp.add_apply, exp_add, e] at this
        simpa only [l.not_ge, ite_false, map_div₀, div_le_iff₀ (zero_lt_one.trans l)] using this
  refine ⟨b, hb, artin_galois_iff_lem_392.2 fun P => ?_⟩
  rcases artin_galois_exists_lem_16 linear_recurrence_eq_lem_96 P with ⟨l, e⟩ | ⟨l, e⟩
  · refine P.1.map_sub_le (by simpa only [Finsupp.add_apply, e, add_zero] using artin_galois_iff_lem_392.1 hx P) ?_
    simpa using mul_le_mul' l (artin_galois_iff_lem_392.1 hb P)
  · have := hα P
    simp only [Pi.sub_apply, l.not_ge, ite_false] at this
    rw [show x - f * b = (x / f - b) * f by field_simp, map_mul, Finsupp.add_apply, exp_add, e]
    exact mul_le_mul' this le_rfl

end Field

variable [IsAlgClosed K] [CharZero K] [CoreArithmeticNs2252 K L] (h : CoreArithmeticStruct262) (hW : ∀ q : ℚ, (q : K) ∈ W)
include h hW

theorem submodule_lt_lem (hf : Transcendental K f) (E : Submodule K L) [FiniteDimensional K E] (b : L)
    (H : ∀ (l : K), ∀ u ∈ E, W.valuation l < 1 → (∀ V ∈ tot_deg_sum_prod_exists_lem W f, l • (b - u) ∈ V.V) →
      ∃ u' ∈ E, ∀ V ∈ tot_deg_sum_prod_exists_lem W f, u' ∈ V.V ∧ V.zmodZmodDef u' = V.zmodZmodDef (l • (b - u))) :
    ∃ u ∈ E, ∀ V ∈ tot_deg_sum_prod_exists_lem W f, b - u ∈ V.V := by
  by_cases hb : b ∈ E
  · exact ⟨b, hb, fun V _ => by simp⟩
  obtain ⟨l, convexMeasureDef_642, hl⟩ := E.exists_dual_map_eq_bot_of_notMem hb inferInstance
  have hl : ∀ u ∈ E, l u = 0 := fun u hu => hl.le ⟨u, hu, rfl⟩
  obtain ⟨e, -, sp, ind, he⟩ := h.lattice K L W hW f hf (E ⊔ K ∙ b) inferInstance
  have polynomial_rings_mem_lem_312 := fun i => (he (e i)).1 ⟨Pi.single i 1, fun j => by
    rw [Pi.single_apply]; split_ifs; exacts [one_mem _, zero_mem _], by simp [Pi.single_apply]⟩
  have : ∃ j, l (e j) ≠ 0 := by
    by_contra! z
    have : Submodule.span K (Set.range e) ≤ LinearMap.ker l := Submodule.span_le.2 (by rintro _ ⟨j, rfl⟩; exact z j)
    exact convexMeasureDef_642 (this (sp.ge (Submodule.mem_sup_right (Submodule.mem_span_singleton_self b))))
  obtain ⟨j, hj⟩ := this
  obtain ⟨i, -, top⟩ := Finset.univ.exists_max_image (fun i => W.valuation (l (e i))) ⟨j, Finset.mem_univ j⟩
  have i0 : W.valuation (l (e i)) ≠ 0 := fun z => hj (by simpa [z] using top j (Finset.mem_univ j))
  obtain ⟨u, hu, _, hc, eq⟩ := Submodule.mem_sup.1 (polynomial_rings_mem_lem_312 i).1
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hc
  have c0 : c ≠ 0 := fun z => i0 (by simp [← eq, z, hl u hu])
  have m : -(c⁻¹ • u) ∈ E := E.neg_mem (E.smul_mem _ hu)
  have eq' : c • (b - -(c⁻¹ • u)) = e i := by rw [← eq, sub_neg_eq_add, smul_add, smul_inv_smul₀ c0, add_comm]
  rcases lt_or_ge (W.valuation c) 1 with lt | ge
  · obtain ⟨u', hu', r⟩ := H c _ m lt (eq' ▸ (polynomial_rings_mem_lem_312 i).2)
    rw [eq'] at r
    obtain ⟨a, ha, matrix_linear_eq_lem_13958⟩ := (he (e i - u')).2 ⟨sub_mem (polynomial_rings_mem_lem_312 i).1 (Submodule.mem_sup_left hu'),
      fun V matrix_linear_iff_lem_784 => sub_mem ((polynomial_rings_mem_lem_312 i).2 V matrix_linear_iff_lem_784) (r V matrix_linear_iff_lem_784).1⟩
    have z := Fintype.linearIndependent_iff.1 ind (fun j => residue W ⟨a j, ha j⟩) (funext fun V => by
      have := sum_eq_lem_1344 V.1 Finset.univ (fun j => ⟨a j, ha j⟩) fun j => (polynomial_rings_mem_lem_312 j).2 _ V.2
      rw [← matrix_linear_eq_lem_13958, V.1.core_arithmetic_eq_lem_7778 ((polynomial_rings_mem_lem_312 i).2 _ V.2) (r _ V.2).1, (r _ V.2).2, sub_self] at this
      simpa using this.symm)
    have := congrArg l matrix_linear_eq_lem_13958
    rw [map_sub, hl u' hu', sub_zero, map_sum] at this
    refine absurd (congrArg W.valuation this) (ne_of_gt (W.valuation.map_sum_lt i0 fun j _ => ?_))
    have lt := (W.valuation_lt_one_iff _).1 ((residue_eq_zero_iff _).1 (z j))
    rw [map_smul, smul_eq_mul, map_mul]
    exact (mul_le_mul' le_rfl (top j (Finset.mem_univ j))).trans_lt (mul_lt_of_lt_one_left (zero_lt_iff.2 i0) lt)
  · refine ⟨_, m, fun V matrix_linear_iff_lem_784 => ?_⟩
    rw [(eq_inv_smul_iff₀ c0).2 eq', Algebra.smul_def]
    refine mul_mem ((V.above _).2 ((W.valuation_le_one_iff _).1 ?_)) ((polynomial_rings_mem_lem_312 i).2 V matrix_linear_iff_lem_784)
    rw [map_inv₀]; exact inv_le_one_of_one_le₀ ge

theorem matrix_linear_prop_lem_1252 {c c' : MatrixLinearNs1722 W f} (ht : ∀ O, c'.t O = c.t O * if f ∈ O then 1 else f)
    (hE : ∀ V ∈ tot_deg_sum_prod_exists_lem W f, c'.E V = c.E V + (val_iff_lem_160 (ResidueField W) (V.zmodZmodDef f))⁻) {y y' : ∀ V : Comp2 L W, V.PolynomialRingsStruct14}
    (e : ∀ V ∈ tot_deg_sum_prod_exists_lem W f, y' V = V.zmodZmodDef f * y V) (hy : c'.IsPolynomialRingsExistsPred340 y) (hy' : c'.IsPolynomialRingsExistsPred340 y') : c.IsPolynomialRingsExistsPred340 y := by
  obtain ⟨_, _, hV, -⟩ := h.basic K L W hW
  have linear_recurrence_eq_lem_96 : ∀ V ∈ tot_deg_sum_prod_exists_lem W f, V.zmodZmodDef f ≠ 0 := fun V m z => ((hV V).2.2.1 f).1 m (z ▸ isAlgebraic_zero)
  refine ⟨fun V m => ?_, fun b b' m m' q => ?_⟩
  · obtain ⟨_, -⟩ := hV V
    exact witt_subspace_prop_lem_2 (linear_recurrence_eq_lem_96 V m) (hE V m ▸ hy.1 V m) (hE V m ▸ e V m ▸ hy'.1 V m)
  by_cases n : f ∈ b.core_arithmetic_eq_lem_236 f
  · have := hy.2 b b' m m' q
    rwa [ht, ht, ite_eq_left n, ite_eq_left (q ▸ n), mul_one, mul_one] at this
  · have := hy'.2 b b' m m' q
    rwa [ht, ht, ite_eq_right n, ite_eq_right (q ▸ n), e _ m, e _ m', mul_comm _ f, mul_comm _ f,
      b.1.zmod_le_lem_74 m.1 ((b.1.V.valuation_le_one_iff _).1 (c.unit b m).le),
      b'.1.zmod_le_lem_74 m'.1 ((b'.1.V.valuation_le_one_iff _).1 (c.unit b' m').le), mul_div_mul_left _ _ (linear_recurrence_eq_lem_96 _ m),
      mul_div_mul_left _ _ (linear_recurrence_eq_lem_96 _ m')] at this

variable {m : ℕ} {Q : Fin m → CoreArithmeticNs226 K L} (ν : ArtinGaloisNs3152 W f Q)

theorem degree_2 (c : MatrixLinearNs1722 W f) (hc : ∀ V ∈ tot_deg_sum_prod_exists_lem W f, 2 * V.g - 1 + ν.convexMeasureDef_14 V ≤ (c.E V).degree) :
    2 * (genus K L : ℤ) - 1 ≤ c.D.degree := by
  obtain ⟨fin, ne, -⟩ := h.closure K L W hW f ν.tr
  have e := (h.exact K L W hW f m Q ν).2.2.1 c
  have n := ν.count
  rw [finsum_mem_eq_finite_toFinset_sum _ fin] at e n
  have s := Finset.card_eq_sum_card_fiberwise (f := fun b : MatrixLinearNs118 L W => b.1) (s := ν.N) (t := fin.toFinset)
    fun b hb => fin.mem_toFinset.2 (ν.on b hb)
  have : ∑ V ∈ fin.toFinset, (2 * V.g - 2 + ν.convexMeasureDef_14 V) < ∑ V ∈ fin.toFinset, (c.E V).degree :=
    Finset.sum_lt_sum_of_nonempty (fin.toFinset_nonempty.2 ne) fun V m => by
      have := hc V (fin.mem_toFinset.1 m); omega
  rw [Finset.sum_add_distrib] at this
  have : (ν.N.card : ℤ) = ∑ V ∈ fin.toFinset, ν.convexMeasureDef_14 V := by rw [s]; simp [ArtinGaloisNs3152.convexMeasureDef_14]
  omega

theorem matrix_linear_eq_lem_192 (c : MatrixLinearNs1722 W f) (hc : ∀ V ∈ tot_deg_sum_prod_exists_lem W f, 2 * V.g - 1 + ν.convexMeasureDef_14 V ≤ (c.E V).degree) {x : L}
    (hx : x ∈ matrixDef_200 (c.D + (val_iff_lem_160 K f)⁻ + (val_iff_lem_160 K f)⁻)) (IsMatrixLinearLePred76 : ∀ V ∈ tot_deg_sum_prod_exists_lem W f, x ∈ V.V) :
    ∃ b ∈ matrixDef_200 (c.D + (val_iff_lem_160 K f)⁻), x - f * b ∈ matrixDef_200 (c.D + (val_iff_lem_160 K f)⁻) ∧ ∀ V ∈ tot_deg_sum_prod_exists_lem W f, b ∈ V.V := by
  have linear_recurrence_eq_lem_96 : f ≠ 0 := fun z => ν.tr (z ▸ isAlgebraic_zero)
  obtain ⟨sec, ⟨p, pt, coeffDef_22, pE⟩, add⟩ := h.sections K L W hW f ν.tr
  obtain ⟨c', ht, hD, hE⟩ := add c p 1
  simp only [one_smul, zpow_one, pt, coeffDef_22] at ht hD hE
  obtain ⟨b, hb, ha⟩ := split h.IsAbsExistsPred204 linear_recurrence_eq_lem_96 (degree_2 h hW ν c hc) hx
  have m₁ : ∀ u ∈ matrixDef_200 c.D, b - u ∈ matrixDef_200 (c.D + (val_iff_lem_160 K f)⁻) := fun u hu =>
    sub_mem hb (artin_galois_le_lem_3462 (le_add_of_nonneg_right (negPart_nonneg _)) hu)
  have m₂ : ∀ u ∈ matrixDef_200 c.D, x - f * (b - u) ∈ matrixDef_200 (c.D + (val_iff_lem_160 K f)⁻) := fun u hu => by
    convert add_mem ha (artin_galois_mem_lem_690 hu (witt_subspace_mem_lem_512 linear_recurrence_eq_lem_96)) using 1; ring
  obtain ⟨u, hu, r⟩ := submodule_lt_lem h hW ν.tr (matrixDef_200 c.D) b fun l u hu lt r => by
    have artin_galois_le_lem_818 : ∀ V : Comp2 L W, algebraMap K L l ∈ V.V := fun V => (V.above l).2 ((W.valuation_le_one_iff _).1 lt.le)
    refine h.lift K L W hW f m Q ν c ∅ (by simp) (by simp) (fun V matrix_linear_iff_lem_784 _ => hc V matrix_linear_iff_lem_784) _
      (matrix_linear_prop_lem_1252 h hW ht (fun V matrix_linear_iff_lem_784 => pE V matrix_linear_iff_lem_784 ▸ hE V) (fun V matrix_linear_iff_lem_784 => ?_)
        ((sec c').2 _ (hD ▸ Submodule.smul_mem _ l (m₁ u hu)) r).2
        ((sec c').2 (f * l • (b - u) - algebraMap K L l * x) ?_ fun V matrix_linear_iff_lem_784 =>
          sub_mem (mul_mem matrix_linear_iff_lem_784.1 (r V matrix_linear_iff_lem_784)) (mul_mem (artin_galois_le_lem_818 V) (IsMatrixLinearLePred76 V matrix_linear_iff_lem_784))).2)
    · rw [V.core_arithmetic_eq_lem_7778 (mul_mem matrix_linear_iff_lem_784.1 (r V matrix_linear_iff_lem_784)) (mul_mem (artin_galois_le_lem_818 V) (IsMatrixLinearLePred76 V matrix_linear_iff_lem_784)), V.zmod_le_lem_74 matrix_linear_iff_lem_784.1 (r V matrix_linear_iff_lem_784),
        V.zmod_le_lem_74 (artin_galois_le_lem_818 V) (IsMatrixLinearLePred76 V matrix_linear_iff_lem_784), V.val_iff_lem_208 ⟨l, (V.above l).1 (artin_galois_le_lem_818 V)⟩,
        (residue_eq_zero_iff _).2 ((W.valuation_lt_one_iff _).2 lt), map_zero, zero_mul, sub_zero]
    · rw [hD]
      convert Submodule.smul_mem _ (-l) (m₂ u hu) using 1
      simp only [Algebra.smul_def, map_neg]; ring
  exact ⟨_, m₁ u hu, m₂ u hu, r⟩

end MatrixLinearFieldNs4
open MatrixLinearFieldNs4 ArtinGaloisNs1868.V

theorem matrix_linear_ne_zero_lem_782 (h : CoreArithmeticStruct262) : Generate := by
  intro K L _ _ _ _ _ _ W hW f m Q ν hd x hx
  have linear_recurrence_eq_lem_96 : f ≠ 0 := fun z => ν.tr (z ▸ isAlgebraic_zero)
  obtain ⟨-, -, -, top, cl, -⟩ := h.closure K L W hW f ν.tr
  obtain ⟨hx', IsMatrixLinearLePred76⟩ := (cl x).1 hx
  obtain ⟨n, hn⟩ := bound linear_recurrence_eq_lem_96 ((top x).1 hx')
  have pos : 0 ≤ (val_iff_lem_160 K f)⁻ := negPart_nonneg _
  replace hn : x ∈ matrixDef_200 ((n + 2) • (val_iff_lem_160 K f)⁻) := artin_galois_le_lem_3462 (nsmul_le_nsmul_left pos (by omega)) hn
  clear hx hx'
  obtain ⟨-, ⟨p, -, coeffDef_22, pE⟩, add⟩ := h.sections K L W hW f ν.tr
  induction n generalizing x with
  | zero => exact witt_subspace_mem_lem_370 ⟨hn, IsMatrixLinearLePred76⟩
  | succ n ih =>
    obtain ⟨c, -, hD, hE⟩ := add p p n
    have e : c.D + (val_iff_lem_160 K f)⁻ = (n + 2) • (val_iff_lem_160 K f)⁻ := by rw [hD, coeffDef_22, natCast_zsmul, add_smul, two_smul]; abel
    obtain ⟨b, hb, ha, coreArithmeticDef_2492⟩ := matrix_linear_eq_lem_192 h hW ν c (fun V matrix_linear_iff_lem_784 => by
      rw [hE, pE V matrix_linear_iff_lem_784, map_add]
      exact le_add_of_le_of_nonneg (hd V matrix_linear_iff_lem_784) (MatrixLinearNs398.witt_subspace_le_lem_98 (smul_nonneg (by simp) (negPart_nonneg _))))
      (by rw [e, ← succ_nsmul]; exact hn) IsMatrixLinearLePred76
    rw [e] at ha hb
    have supp_coeff_eq_lem_2 : f ∈ matrixDef_200 (2 • (val_iff_lem_160 K f)⁻) := artin_galois_le_lem_3462 (by rw [two_smul]; exact le_add_of_nonneg_right pos) (witt_subspace_mem_lem_512 linear_recurrence_eq_lem_96)
    simpa using add_mem (ih (fun V matrix_linear_iff_lem_784 => sub_mem (IsMatrixLinearLePred76 V matrix_linear_iff_lem_784) (mul_mem matrix_linear_iff_lem_784.1 (coreArithmeticDef_2492 V matrix_linear_iff_lem_784))) ha)
      (mul_mem (witt_subspace_mem_lem_370 (x := f) (by exact ⟨supp_coeff_eq_lem_2, fun V matrix_linear_iff_lem_784 => matrix_linear_iff_lem_784.1⟩)) (ih coreArithmeticDef_2492 hb))

end Arithmetic2.CoreArithmeticNs50
