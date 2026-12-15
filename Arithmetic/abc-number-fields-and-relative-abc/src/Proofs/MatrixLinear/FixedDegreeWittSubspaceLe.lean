import Proofs.WittSubspace.FixedDegreeDefsCoreArithmetic724Part2
import Proofs.MatrixLinear.Subspace2ComplexAnalyticMem

noncomputable section
namespace Arithmetic2.FixedDegree
open NumberField Matrix

namespace WittSubspaceNs126

theorem witt_subspace_le_of_inf_place_matrix_lem_2 {F ι : Type} [Field F] [NumberField F] [Fintype ι] {s : ℕ}
    (V : Matrix ι (Fin s) F) (a : Fin s → F) (w : InfinitePlace F) (l : ι) :
    w ((V *ᵥ a) l) ≤ infPlaceFinPlaceMatrixDef V a :=
  (le_ciSup (Set.finite_range fun l => w ((V *ᵥ a) l)).bddAbove l).trans
    (le_ciSup (Set.finite_range fun w : InfinitePlace F => ⨆ l, w ((V *ᵥ a) l)).bddAbove w)

theorem matrix_eq_of_inj_lem_4 {F ι : Type} [Field F] [Fintype ι] [DecidableEq ι] {s : ℕ}
    (V : Matrix ι (Fin s) F) (hV : Function.Injective V.mulVec) :
    ∃ U : Matrix (Fin s) ι F, ∀ a, U *ᵥ (V *ᵥ a) = a := by
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (Matrix.mulVecLin V)
    (LinearMap.ker_eq_bot.2 hV)
  refine ⟨LinearMap.toMatrix' g, fun a => ?_⟩
  rw [LinearMap.toMatrix'_mulVec]
  exact congrArg (fun f => f a) hg

theorem prime_spectrum_fin_place_ideal_iff_lem_2 {F ι : Type} [Field F] [NumberField F] [Fintype ι] {s : ℕ}
    (V : Matrix ι (Fin s) F) (U : Matrix (Fin s) ι F)
    (hU : ∀ a, U *ᵥ (V *ᵥ a) = a) (a : Fin s → F) (R : ℝ) (ha : infPlaceFinPlaceMatrixDef V a ≤ R)
    (w : InfinitePlace F) (k : Fin s) :
    w (a k) ≤ (∑ l, w (U k l)) * max R 0 := by
  have hk : a k = ∑ l, U k l * (V *ᵥ a) l := by
    conv_lhs => rw [← hU a]
    rfl
  rw [hk, Finset.sum_mul]
  refine (w.1.sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
  rw [map_mul]
  exact mul_le_mul_of_nonneg_left (((witt_subspace_le_of_inf_place_matrix_lem_2 V a w l).trans ha).trans (le_max_left _ _))
    (AbsoluteValue.nonneg _ _)

end WittSubspaceNs126

open WittSubspaceNs126 in
theorem witt_subspace_eq_lem_2604 : WittSubspaceNs126 := by
  intro hden F ι _ _ _ _ s V Φ S hst R
  obtain ⟨N, hN, hint⟩ := hden F ι s V Φ S hst
  obtain ⟨U, hU⟩ := matrix_eq_of_inj_lem_4 V hst.1
  set B : ℝ := N * ∑ k, ∑ φ : F →+* ℂ, (∑ l, InfinitePlace.mk φ (U k l)) * max R 0
  have hfin : (Set.univ.pi fun _ : Fin s =>
      {x : F | IsIntegral ℤ x ∧ ∀ φ : F →+* ℂ, ‖φ x‖ ≤ B}).Finite :=
    Set.Finite.pi fun _ => Embeddings.finite_of_norm_le F ℂ B
  have val_fld_4070 : (N : F) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have hinj : Function.Injective fun a : Fin s → F => fun k => (N : F) * a k := fun a b h =>
    funext fun k => mul_left_cancel₀ val_fld_4070 (congrFun h k)
  refine (hfin.preimage hinj.injOn).subset fun a ⟨hai, h_mem_hyp_1580⟩ => ?_
  simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, Set.mem_ofPred_eq, true_implies]
  intro k
  refine ⟨hint a hai k, fun φ => ?_⟩
  have hnn : ∀ k' (φ' : F →+* ℂ), 0 ≤ (∑ l, InfinitePlace.mk φ' (U k' l)) * max R 0 :=
    fun _ _ => mul_nonneg (Finset.sum_nonneg fun _ _ => AbsoluteValue.nonneg _ _)
      (le_max_right _ _)
  have h1 : ‖φ (a k)‖ ≤ (∑ l, InfinitePlace.mk φ (U k l)) * max R 0 := by
    rw [← InfinitePlace.apply]
    exact prime_spectrum_fin_place_ideal_iff_lem_2 V U hU a R h_mem_hyp_1580 _ k
  have h2 : (∑ l, InfinitePlace.mk φ (U k l)) * max R 0 ≤
      ∑ k', ∑ φ' : F →+* ℂ, (∑ l, InfinitePlace.mk φ' (U k' l)) * max R 0 :=
    (Finset.single_le_sum (f := fun φ' : F →+* ℂ => (∑ l, InfinitePlace.mk φ' (U k l)) * max R 0)
      (fun φ' _ => hnn k φ') (Finset.mem_univ φ)).trans
      (Finset.single_le_sum (f := fun k' => ∑ φ' : F →+* ℂ,
        (∑ l, InfinitePlace.mk φ' (U k' l)) * max R 0)
        (fun k' _ => Finset.sum_nonneg fun φ' _ => hnn k' φ') (Finset.mem_univ k))
  rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left (h1.trans h2) (Nat.cast_nonneg N)

end Arithmetic2.FixedDegree

end

noncomputable section
namespace Arithmetic2.FixedDegree
open NumberField Module Matrix
open Arithmetic2.Roth.Subspace2 (IsFinrankAbsSubmoduleLePred finrank_abs_le_of_submodule_lem abs_le_of_submodule_lem_4)

namespace MatrixLinearNs1308
variable {F ι : Type} [Field F] [NumberField F] [Fintype ι] [DecidableEq ι] {s : ℕ}

theorem matrix_linear_le_of_fin_place_lem_2 (w : FinitePlace F) {x : F} (hx : IsIntegral ℤ x) : w x ≤ 1 := by
  have h := FinitePlace.norm_le_one (K := F) (FinitePlace.maximalIdeal w) (⟨x, hx⟩ : 𝓞 F)
  rw [FinitePlace.norm_embedding_eq] at h
  exact h

theorem fin_place_ne_zero_of_matrix_lem (V : Matrix ι (Fin s) F) (Φ : FinitePlace F → Matrix ι ι F)
    (S : Finset (FinitePlace F)) (hΦ : ∀ w ∉ S, Φ w = 1) :
    ∃ c : ℤ, c ≠ 0 ∧ ∀ (w : FinitePlace F) l j, w ((c : F) * (Φ w * V) l j) ≤ 1 := by
  classical
  let M : Option S → Matrix ι (Fin s) F := fun o => o.elim V fun w => Φ w * V
  obtain ⟨c, hc, hint⟩ := exists_integral_multiples ℤ ℚ
    (Finset.univ.image fun p : Option S × ι × Fin s => M p.1 p.2.1 p.2.2)
  refine ⟨c, hc, fun w l j => ?_⟩
  obtain ⟨o, ho⟩ : ∃ o, Φ w * V = M o := by
    by_cases hw : w ∈ S
    · exact ⟨some ⟨w, hw⟩, rfl⟩
    · exact ⟨none, by simp [M, hΦ w hw]⟩
  rw [ho, ← zsmul_eq_mul]
  exact matrix_linear_le_of_fin_place_lem_2 w (hint _ (Finset.mem_image_of_mem _ (Finset.mem_univ (o, l, j))))

theorem matrix_linear_exists_of_fin_place_submodule_lem (V : Matrix ι (Fin s) F) (Φ : FinitePlace F → Matrix ι ι F)
    (S : Finset (FinitePlace F)) (hΦ : ∀ w ∉ S, Φ w = 1) {W : Submodule F (Fin s → F)}
    (hW : W ≠ ⊤) : ∃ z ∈ coreArithmeticDef_724 V Φ, z ∉ W := by
  obtain ⟨c, hc, polynomial_rings_eq_lem_148⟩ := fin_place_ne_zero_of_matrix_lem V Φ S hΦ
  have hc' : (c : F) ≠ 0 := Int.cast_ne_zero.mpr hc
  obtain ⟨j, hj⟩ : ∃ j : Fin s, (Pi.single j (1 : F) : Fin s → F) ∉ W := by
    by_contra h
    push Not at h
    apply hW
    rw [eq_top_iff, ← (Pi.basisFun F (Fin s)).span_eq, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    simpa using h j
  refine ⟨Pi.single j (c : F), fun w l => ?_, fun h => hj ?_⟩
  · have h1 : ((Φ w * V) *ᵥ Pi.single j (c : F)) l = (c : F) * (Φ w * V) l j := by
      simp [Matrix.mulVec, dotProduct_single, mul_comm]
    rw [h1]
    exact polynomial_rings_eq_lem_148 w l j
  · have h' : (c : F) • (Pi.single j (1 : F) : Fin s → F) ∈ W := by
      rwa [← Pi.single_smul, smul_eq_mul, mul_one]
    exact (Submodule.smul_mem_iff W hc').mp h'

theorem matrix_linear_exists_of_fin_place_submodule_lem_2 (V : Matrix ι (Fin s) F) (Φ : FinitePlace F → Matrix ι ι F)
    (S : Finset (FinitePlace F)) (hΦ : ∀ w ∉ S, Φ w = 1)
    (hfin : ∀ R : ℝ, {a | a ∈ coreArithmeticDef_724 V Φ ∧ infPlaceFinPlaceMatrixDef V a ≤ R}.Finite)
    {W : Submodule F (Fin s → F)} (hW : W ≠ ⊤) :
    ∃ y ∈ coreArithmeticDef_724 V Φ, y ∉ W ∧
      ∀ z ∈ coreArithmeticDef_724 V Φ, z ∉ W → infPlaceFinPlaceMatrixDef V y ≤ infPlaceFinPlaceMatrixDef V z := by
  obtain ⟨z₀, hz₀, h_step_hyp_46318⟩ := matrix_linear_exists_of_fin_place_submodule_lem V Φ S hΦ hW
  have hf : {z | (z ∈ coreArithmeticDef_724 V Φ ∧ z ∉ W) ∧ infPlaceFinPlaceMatrixDef V z ≤ infPlaceFinPlaceMatrixDef V z₀}.Finite :=
    (hfin (infPlaceFinPlaceMatrixDef V z₀)).subset fun z hz => ⟨hz.1.1, hz.2⟩
  obtain ⟨y, ⟨⟨hy, h_step_hyp_4652⟩, h_step_hyp_31726⟩, artin_galois_exists_of_submodule_matrix_lem⟩ :=
    Set.exists_min_image _ (infPlaceFinPlaceMatrixDef V) hf ⟨z₀, ⟨hz₀, h_step_hyp_46318⟩, le_rfl⟩
  refine ⟨y, hy, h_step_hyp_4652, fun z hz h_le_hyp_14420 => ?_⟩
  by_cases h : infPlaceFinPlaceMatrixDef V z ≤ infPlaceFinPlaceMatrixDef V z₀
  · exact artin_galois_exists_of_submodule_matrix_lem z ⟨⟨hz, h_le_hyp_14420⟩, h⟩
  · exact h_step_hyp_31726.trans (not_le.mp h).le

end MatrixLinearNs1308

open MatrixLinearNs1308 in
theorem matrix_linear_eq_lem_1722 : MatrixLinearNs1308 := by
  intro hfin F ι _ _ _ _ s V Φ S hst
  have hΦ : ∀ w ∉ S, Φ w = 1 := fun w hw => (hst.2 w).2.2 hw
  have hex : ∀ U : Submodule F (Fin s → F), U ≠ ⊤ → ∃ y ∈ coreArithmeticDef_724 V Φ, y ∉ U ∧
      ∀ z ∈ coreArithmeticDef_724 V Φ, z ∉ U → infPlaceFinPlaceMatrixDef V y ≤ infPlaceFinPlaceMatrixDef V z :=
    fun U hU => matrix_linear_exists_of_fin_place_submodule_lem_2 V Φ S hΦ (hfin F ι s V Φ S hst) hU
  choose! g hgl hgU h_step_hyp_47678 using hex
  set x : Fin s → Fin s → F := fun i => g (IsFinrankAbsSubmoduleLePred g i.val)
  have hrank := finrank_abs_le_of_submodule_lem g hgU
  have h_eq_hyp_4292 := abs_le_of_submodule_lem_4 g
  have coeff_ne_zero_of_val_lem : ∀ k < s, IsFinrankAbsSubmoduleLePred g k ≠ ⊤ := by
    intro k hk h
    have := hrank k hk.le
    rw [h, finrank_top, Module.finrank_fin_fun] at this
    omega
  have hli : LinearIndependent F x := by
    apply linearIndependent_of_top_le_span_of_card_eq_finrank
    · have htop : IsFinrankAbsSubmoduleLePred g s = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by rw [hrank s le_rfl, Module.finrank_fin_fun])
      have hr : Set.range x = x '' {j : Fin s | j.val < s} := by
        rw [← Set.image_univ]
        congr 1
        ext j
        simp
      rw [hr, ← htop, ← h_eq_hyp_4292 s le_rfl]
      rfl
    · simp
  refine ⟨(Matrix.of x)ᵀ, ?_, fun k => ?_⟩
  · rw [det_transpose]
    exact ((Matrix.linearIndependent_rows_iff_isUnit.mp hli).map detMonoidHom).ne_zero
  · have hk := coeff_ne_zero_of_val_lem k.val k.isLt
    refine ⟨hgl _ hk, fun z hz hzf => h_step_hyp_47678 _ hk z hz ?_⟩
    rw [← h_eq_hyp_4292 k.val k.isLt.le]
    exact hzf

end Arithmetic2.FixedDegree

end

noncomputable section
namespace Arithmetic2.FixedDegree

theorem matrix_linear_eq_lem_3358 : FinPlaceMatrixMonoStruct := by
  intro F ι _ _ _ _ s V Φ C hC k k' hkk'
  obtain ⟨diff_det_eq_of_matrix_lem_6, artin_galois_exists_of_submodule_matrix_lem⟩ := hC
  have hind : LinearIndependent F fun k i => C i k :=
    Matrix.linearIndependent_cols_of_det_ne_zero diff_det_eq_of_matrix_lem_6
  have hout : k' ∉ {k'' : Fin s | k'' < k} := fun h => absurd hkk' (not_le.mpr h)
  exact (artin_galois_exists_of_submodule_matrix_lem k).2 _ (artin_galois_exists_of_submodule_matrix_lem k').1 (hind.notMem_span_image hout)

end Arithmetic2.FixedDegree

end

noncomputable section
namespace Arithmetic2.FixedDegree
open NumberField Module Matrix
open Arithmetic2.AllDegreesForm (finrankLogDef_14 WittSubspaceNs136)
open AbcStatement (ht)

namespace WittSubspaceNs998

variable {F : Type} [Field F] [NumberField F]

theorem fin_place_ideal_le_lem (w : FinitePlace F) (x : 𝓞 F) : w (x : F) ≤ 1 := by
  rw [← FinitePlace.norm_embedding_eq]
  exact FinitePlace.norm_le_one (K := F) (v := FinitePlace.maximalIdeal w) x

theorem sum_le_of_fin_place_lem_14 (w : FinitePlace F) {α : Type} (s : Finset α) (f : α → F)
    (hf : ∀ a ∈ s, w (f a) ≤ 1) : w (∑ a ∈ s, f a) ≤ 1 :=
  Finset.sum_induction f (fun x => w x ≤ 1)
    (fun x y hx hy => (FinitePlace.add_le w x y).trans (max_le hx hy)) (by simp) hf

theorem artin_galois_le_of_inf_place_lem_2 (w : InfinitePlace F) (x : F) : w x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq]
  exact norm_embedding_le_house x _

theorem finrank_exp_le_lem_14 (x : 𝓞 F) : house (x : F) ≤ Real.exp (Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 x) := by
  rw [Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2, Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))]
  exact le_max_right _ _

end WittSubspaceNs998

theorem witt_subspace_eq_lem_1814 : WittSubspaceNs998 := by
  intro hB F ι _ _ _ _ s V Φ S hS C hC k
  obtain ⟨m, y, hm, -, hy⟩ := hB F (ι × Fin s) Finset.univ (fun p => V p.1 p.2)
  have hm' : (m : F) ≠ 0 := by exact_mod_cast hm
  have hsum : ∑ p ∈ (Finset.univ : Finset (ι × Fin s)), ht (V p.1 p.2) =
      ∑ l, ∑ a, ht (V l a) := Fintype.sum_prod_type _
  have hmul : ∀ i, V *ᵥ Pi.single i (m : F) = fun l => (y (l, i) : F) := by
    intro i
    ext l
    rw [(hy (l, i) (Finset.mem_univ _)).1, mulVec_single]
    simp [mul_comm]
  have hint : ∀ i, Pi.single i (m : F) ∈ coreArithmeticDef_724 V Φ := by
    intro i w l
    rw [← mulVec_mulVec, hmul i]
    simp only [mulVec, dotProduct]
    refine WittSubspaceNs998.sum_le_of_fin_place_lem_14 w _ _ (fun j _ => ?_)
    rw [map_mul]
    calc w (Φ w l j) * w (y (j, i) : F) ≤ 1 * 1 :=
          mul_le_mul ((hS.2 w).2.1 l j) (WittSubspaceNs998.fin_place_ideal_le_lem w _)
            (apply_nonneg _ _) zero_le_one
      _ = 1 := one_mul 1
  have hsize : ∀ i, infPlaceFinPlaceMatrixDef V (Pi.single i (m : F)) ≤
      Real.exp (∑ l, ∑ a, ht (V l a) + 2 * finrankLogDef_14 F) := by
    intro i
    rw [infPlaceFinPlaceMatrixDef, hmul i]
    refine Real.iSup_le (fun w => Real.iSup_le (fun l => ?_) (Real.exp_pos _).le)
        (Real.exp_pos _).le
    refine (WittSubspaceNs998.artin_galois_le_of_inf_place_lem_2 w _).trans
      ((WittSubspaceNs998.finrank_exp_le_lem_14 _).trans (Real.exp_le_exp.2 ?_))
    have h := (hy (l, i) (Finset.mem_univ _)).2
    rwa [hsum] at h
  obtain ⟨i, hi⟩ : ∃ i, Pi.single i (m : F) ∉
      Submodule.span F ((fun k' i => C i k') '' {k' | k' < k}) := by
    classical
    by_contra coeff_ne_zero_of_val_lem
    have h : ∀ i, Pi.single i (m : F) ∈
        Submodule.span F ((fun k' i => C i k') '' {k' | k' < k}) :=
      fun i => by_contra fun hi => coeff_ne_zero_of_val_lem ⟨i, hi⟩
    set W := Submodule.span F ((fun k' i => C i k') '' {k' | k' < k})
    have htop : W = ⊤ := by
      rw [eq_top_iff, ← (Pi.basisFun F (Fin s)).span_eq, Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      have e : Pi.basisFun F (Fin s) j = (m : F)⁻¹ • Pi.single j (m : F) := by
        ext l
        by_cases hl : l = j <;> simp [hl, hm']
      rw [e]
      exact W.smul_mem _ (h j)
    have hle : finrank F W ≤ k := by
      have h1 := finrank_span_finset_le_card (R := F)
        ((Finset.Iio k).image (fun k' (i : Fin s) => C i k'))
      have h2 : (((Finset.Iio k).image (fun k' (i : Fin s) => C i k') : Finset (Fin s → F)) :
          Set (Fin s → F)) = (fun k' i => C i k') '' {k' | k' < k} := by
        rw [Finset.coe_image, Finset.coe_Iio]
        rfl
      rw [h2] at h1
      exact h1.trans (Finset.card_image_le.trans (Fin.card_Iio k).le)
    rw [htop, finrank_top, Module.finrank_fin_fun] at hle
    exact absurd k.isLt (not_lt.2 hle)
  exact ((hC.2 k).2 _ (hint i) hi).trans (hsize i)

end Arithmetic2.FixedDegree

end

noncomputable section
namespace Arithmetic2.FixedDegree
open NumberField Module Matrix
open Arithmetic2.One (lead)

namespace CoreArithmeticNs3116
variable {F ι : Type} [Field F] {s : ℕ}

theorem core_arithmetic_eq_of_matrix_lem_230 [Fintype ι] (A : Matrix ι ι F) (V : Matrix ι (Fin s) F)
    (C : Matrix (Fin s) (Fin s) F) (j : Fin (s + 1)) :
    A * matrixMatrixDef_268 V C j = (A * (V * C)).submatrix id (Fin.castLE j.is_le) := by
  ext i k
  simp [matrixMatrixDef_268, Matrix.mul_apply]

theorem convex_measure_nonempty_lem (τ₀ : Fin s → ι) (j : Fin (s + 1)) (τ : Fin j → ι) :
    ∃ τ' : Fin s → ι, τ' ∘ Fin.castLE j.is_le = τ := by
  refine ⟨fun k => if h : k.val < j.val then τ ⟨k.val, h⟩ else τ₀ k, ?_⟩
  funext k
  simp [Fin.castLE, k.isLt]

theorem core_arithmetic_nonempty_of_matrix_inj_lem [Fintype ι] (V : Matrix ι (Fin s) F) (hV : Function.Injective V.mulVec) :
    Nonempty (Fin s → ι) := by
  by_cases hι : Nonempty ι
  · exact ⟨fun _ => hι.some⟩
  · rcases Nat.eq_zero_or_pos s with hs | hs
    · subst hs
      exact ⟨Fin.elim0⟩
    · exfalso
      have coeff_ne_zero_of_val_lem : (Pi.single (⟨0, hs⟩ : Fin s) (1 : F) : Fin s → F) ≠ 0 := by
        intro h
        have := congrFun h ⟨0, hs⟩
        simp at this
      exact coeff_ne_zero_of_val_lem (hV (funext fun i => (hι ⟨i⟩).elim))

theorem core_arithmetic_lt_of_sum_lem_2 (j : Fin (s + 1)) (f : Fin s → ℝ) :
    ∑ k : Fin j, f (Fin.castLE j.is_le k) = ∑ k : Fin s with k.val < j.val, f k := by
  refine Finset.sum_nbij (fun k => Fin.castLE j.is_le k) ?_ ?_ ?_ ?_
  · intro k _
    simp [Fin.castLE, k.isLt]
  · intro a _ b _ h
    exact Fin.castLE_injective _ h
  · intro k hk
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hk
    exact ⟨⟨k.val, hk⟩, by simp, rfl⟩
  · intro k _
    rfl

end CoreArithmeticNs3116

open CoreArithmeticNs3116 in
theorem core_arithmetic_eq_lem_5742 : CoreArithmeticNs3116 := by
  intro h_step_hyp_51402 val_fld_1746 F ι _ _ _ _ s V Φ S hSt C hC j T o o' ho ho'
  obtain ⟨h_step_hyp_61112, val_fld_5000, log_height_finrank_log_le_lem_8⟩ := h_step_hyp_51402 F ι s V Φ S hSt C hC j
  obtain ⟨τ₀⟩ := core_arithmetic_nonempty_of_matrix_inj_lem V hSt.1
  have key := val_fld_1746 F ι j (matrixMatrixDef_268 V C j) Φ S h_step_hyp_61112 val_fld_5000 T o o' ?_ ?_
  · rw [← core_arithmetic_lt_of_sum_lem_2 j (fun k => Real.log (infPlaceFinPlaceMatrixDef V (fun i => C i k)))]
    simpa only [log_height_finrank_log_le_lem_8] using key
  · intro w hw τ
    obtain ⟨τ', hτ'⟩ := convex_measure_nonempty_lem τ₀ j τ
    have h := ho w hw τ'
    rw [core_arithmetic_eq_of_matrix_lem_230, Matrix.submatrix_submatrix, ← hτ']
    simpa [lead] using h
  · intro w τ
    obtain ⟨τ', hτ'⟩ := convex_measure_nonempty_lem τ₀ j τ
    have h := ho' w τ'
    rw [← hτ']
    simpa [lead, matrixMatrixDef_268, Matrix.submatrix_submatrix] using h

end Arithmetic2.FixedDegree

end

namespace Arithmetic2.FixedDegree
open Module Matrix

namespace MatrixLinearNs632

variable {L ι : Type} [Field L] [Fintype ι] {n : ℕ}

theorem submodule_eq_of_matrix_inj_lem (M : Matrix ι (Fin n) L) (h : Function.Injective M.mulVec) :
    Submodule.span L (Set.range M.row) = ⊤ := by
  apply Submodule.eq_top_of_finrank_eq
  rw [← Matrix.rank_eq_finrank_span_row, Matrix.rank]
  exact LinearMap.finrank_range_of_inj (f := M.mulVecLin) h

end MatrixLinearNs632

open MatrixLinearNs632 in
theorem matrix_linear_eq_lem_1516 : MatrixLinearNs632 := by
  intro L ι _ _ _ n M h
  obtain ⟨κ, a, ha, h_mem_hyp_2074, hli⟩ := exists_linearIndependent' L M.row
  rw [submodule_eq_of_matrix_inj_lem M h] at h_mem_hyp_2074
  have : Finite κ := Finite.of_injective a ha
  let _ : Fintype κ := Fintype.ofFinite κ
  let b := Basis.mk hli h_mem_hyp_2074.ge
  have hcard : Fintype.card κ = n := by
    rw [← Module.finrank_eq_card_basis b, Module.finrank_fin_fun]
  let e := Fintype.equivFinOfCardEq hcard
  refine ⟨a ∘ e.symm, ?_⟩
  have hrows : LinearIndependent L (M.submatrix (a ∘ e.symm) id).row :=
    hli.comp e.symm e.symm.injective
  exact (Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.linearIndependent_rows_iff_isUnit.mp hrows) |>.ne_zero

end Arithmetic2.FixedDegree

noncomputable section
namespace Arithmetic2.FixedDegree
open NumberField Matrix

namespace WittSubspaceNs758

variable {F ι : Type} [Field F] [NumberField F] [Fintype ι] {s : ℕ}

theorem witt_subspace_le_of_inf_place_matrix_lem_2 (V : Matrix ι (Fin s) F) (a : Fin s → F) (w : InfinitePlace F) (l : ι) :
    w ((V *ᵥ a) l) ≤ infPlaceFinPlaceMatrixDef V a :=
  (le_ciSup (f := fun l => w ((V *ᵥ a) l)) (Set.finite_range _).bddAbove l).trans
    (le_ciSup (f := fun w : InfinitePlace F => ⨆ l, w ((V *ᵥ a) l))
      (Set.finite_range _).bddAbove w)

theorem witt_subspace_lt_of_matrix_inj_lem (V : Matrix ι (Fin s) F) (a : Fin s → F) (hV : Function.Injective V.mulVec)
    (ha : a ≠ 0) : 0 < infPlaceFinPlaceMatrixDef V a := by
  have polynomial_rings_le_lem_1622 : V *ᵥ a ≠ 0 := fun h => ha (hV (by rw [h, Matrix.mulVec_zero]))
  obtain ⟨l, hl⟩ := Function.ne_iff.mp polynomial_rings_le_lem_1622
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F))
  exact (w.pos_iff.mpr hl).trans_le (witt_subspace_le_of_inf_place_matrix_lem_2 V a w l)

end WittSubspaceNs758

theorem witt_subspace_eq_lem_1282 : WittSubspaceNs758 := fun _ _ _ _ _ _ _ V a =>
  ⟨WittSubspaceNs758.witt_subspace_le_of_inf_place_matrix_lem_2 V a, WittSubspaceNs758.witt_subspace_lt_of_matrix_inj_lem V a⟩

end Arithmetic2.FixedDegree

end
