import Proofs.NumberField.NumberFieldPlaceMatrix57
import Proofs.Convex.ConvexMeasureNumberField2

noncomputable section
namespace aux_sym_5167.AuxNs1036
open NumberField Matrix

namespace AuxNs775

theorem le_of_place_matrix_lem_3 {F ι : Type} [Field F] [NumberField F] [Fintype ι] {s : ℕ}
    (V : Matrix ι (Fin s) F) (a : Fin s → F) (w : InfinitePlace F) (l : ι) :
    w ((V *ᵥ a) l) ≤ placeMatrixISupDef V a :=
  (le_ciSup (Set.finite_range fun l => w ((V *ᵥ a) l)).bddAbove l).trans
    (le_ciSup (Set.finite_range fun w : InfinitePlace F => ⨆ l, w ((V *ᵥ a) l)).bddAbove w)

theorem matrix_eq_lem_83 {F ι : Type} [Field F] [Fintype ι] [DecidableEq ι] {s : ℕ}
    (V : Matrix ι (Fin s) F) (hV : Function.Injective V.mulVec) :
    ∃ U : Matrix (Fin s) ι F, ∀ a, U *ᵥ (V *ᵥ a) = a := by
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (Matrix.mulVecLin V)
    (LinearMap.ker_eq_bot.2 hV)
  refine ⟨LinearMap.toMatrix' g, fun a => ?_⟩
  rw [LinearMap.toMatrix'_mulVec]
  exact congrArg (fun f => f a) hg

theorem aux_lem_18212 {F ι : Type} [Field F] [NumberField F] [Fintype ι] {s : ℕ}
    (V : Matrix ι (Fin s) F) (U : Matrix (Fin s) ι F)
    (hU : ∀ a, U *ᵥ (V *ᵥ a) = a) (a : Fin s → F) (R : ℝ) (ha : placeMatrixISupDef V a ≤ R)
    (w : InfinitePlace F) (k : Fin s) :
    w (a k) ≤ (∑ l, w (U k l)) * max R 0 := by
  have hk : a k = ∑ l, U k l * (V *ᵥ a) l := by
    conv_lhs => rw [← hU a]
    rfl
  rw [hk, Finset.sum_mul]
  refine (w.1.sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
  rw [map_mul]
  exact mul_le_mul_of_nonneg_left (((le_of_place_matrix_lem_3 V a w l).trans ha).trans (le_max_left _ _))
    (AbsoluteValue.nonneg _ _)

end AuxNs775

open AuxNs775 in
theorem aux_lem_24289 : AuxNs775 := by
  intro hden F ι _ _ _ _ s V Φ S hst R
  obtain ⟨N, hN, hint⟩ := hden F ι s V Φ S hst
  obtain ⟨U, hU⟩ := matrix_eq_lem_83 V hst.1
  set B : ℝ := N * ∑ k, ∑ φ : F →+* ℂ, (∑ l, InfinitePlace.mk φ (U k l)) * max R 0
  have hfin : (Set.univ.pi fun _ : Fin s =>
      {x : F | IsIntegral ℤ x ∧ ∀ φ : F →+* ℂ, ‖φ x‖ ≤ B}).Finite :=
    Set.Finite.pi fun _ => Embeddings.finite_of_norm_le F ℂ B
  have aux_sym_6804 : (N : F) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have hinj : Function.Injective fun a : Fin s → F => fun k => (N : F) * a k := fun a b h =>
    funext fun k => mul_left_cancel₀ aux_sym_6804 (congrFun h k)
  refine (hfin.preimage hinj.injOn).subset fun a ⟨hai, h_step_19706⟩ => ?_
  simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, Set.mem_ofPred_eq, true_implies]
  intro k
  refine ⟨hint a hai k, fun φ => ?_⟩
  have hnn : ∀ k' (φ' : F →+* ℂ), 0 ≤ (∑ l, InfinitePlace.mk φ' (U k' l)) * max R 0 :=
    fun _ _ => mul_nonneg (Finset.sum_nonneg fun _ _ => AbsoluteValue.nonneg _ _)
      (le_max_right _ _)
  have h1 : ‖φ (a k)‖ ≤ (∑ l, InfinitePlace.mk φ (U k l)) * max R 0 := by
    rw [← InfinitePlace.apply]
    exact aux_lem_18212 V U hU a R h_step_19706 _ k
  have h2 : (∑ l, InfinitePlace.mk φ (U k l)) * max R 0 ≤
      ∑ k', ∑ φ' : F →+* ℂ, (∑ l, InfinitePlace.mk φ' (U k' l)) * max R 0 :=
    (Finset.single_le_sum (f := fun φ' : F →+* ℂ => (∑ l, InfinitePlace.mk φ' (U k l)) * max R 0)
      (fun φ' _ => hnn k φ') (Finset.mem_univ φ)).trans
      (Finset.single_le_sum (f := fun k' => ∑ φ' : F →+* ℂ,
        (∑ l, InfinitePlace.mk φ' (U k' l)) * max R 0)
        (fun k' _ => Finset.sum_nonneg fun φ' _ => hnn k' φ') (Finset.mem_univ k))
  rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left (h1.trans h2) (Nat.cast_nonneg N)

end aux_sym_5167.AuxNs1036

end

noncomputable section
namespace aux_sym_5167.AuxNs1036
open NumberField Module Matrix
open aux_sym_5167.AuxNs191.AuxNs380 (submoduleDef_6 finrank_le_of_submodule_lem_8 le_of_submodule_lem_62)

namespace AuxNs3289
variable {F ι : Type} [Field F] [NumberField F] [Fintype ι] [DecidableEq ι] {s : ℕ}

theorem aux_le_lem_8623 (w : FinitePlace F) {x : F} (hx : IsIntegral ℤ x) : w x ≤ 1 := by
  have h := FinitePlace.norm_le_one (K := F) (FinitePlace.maximalIdeal w) (⟨x, hx⟩ : 𝓞 F)
  rw [FinitePlace.norm_embedding_eq] at h
  exact h

theorem aux_ne_zero_lem_289 (V : Matrix ι (Fin s) F) (Φ : FinitePlace F → Matrix ι ι F)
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
  exact aux_le_lem_8623 w (hint _ (Finset.mem_image_of_mem _ (Finset.mem_univ (o, l, j))))

theorem mem_of_place_matrix_lem (V : Matrix ι (Fin s) F) (Φ : FinitePlace F → Matrix ι ι F)
    (S : Finset (FinitePlace F)) (hΦ : ∀ w ∉ S, Φ w = 1) {W : Submodule F (Fin s → F)}
    (hW : W ≠ ⊤) : ∃ z ∈ auxDef_3356 V Φ, z ∉ W := by
  obtain ⟨c, hc, aux_sym_446⟩ := aux_ne_zero_lem_289 V Φ S hΦ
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
    exact aux_sym_446 w l j
  · have h' : (c : F) • (Pi.single j (1 : F) : Fin s → F) ∈ W := by
      rwa [← Pi.single_smul, smul_eq_mul, mul_one]
    exact (Submodule.smul_mem_iff W hc').mp h'

theorem le_of_place_matrix_lem_13 (V : Matrix ι (Fin s) F) (Φ : FinitePlace F → Matrix ι ι F)
    (S : Finset (FinitePlace F)) (hΦ : ∀ w ∉ S, Φ w = 1)
    (hfin : ∀ R : ℝ, {a | a ∈ auxDef_3356 V Φ ∧ placeMatrixISupDef V a ≤ R}.Finite)
    {W : Submodule F (Fin s → F)} (hW : W ≠ ⊤) :
    ∃ y ∈ auxDef_3356 V Φ, y ∉ W ∧
      ∀ z ∈ auxDef_3356 V Φ, z ∉ W → placeMatrixISupDef V y ≤ placeMatrixISupDef V z := by
  obtain ⟨z₀, hz₀, h_step_40901⟩ := mem_of_place_matrix_lem V Φ S hΦ hW
  have hf : {z | (z ∈ auxDef_3356 V Φ ∧ z ∉ W) ∧ placeMatrixISupDef V z ≤ placeMatrixISupDef V z₀}.Finite :=
    (hfin (placeMatrixISupDef V z₀)).subset fun z hz => ⟨hz.1.1, hz.2⟩
  obtain ⟨y, ⟨⟨hy, h_step_4077⟩, h_step_27977⟩, aux_sym_2099⟩ :=
    Set.exists_min_image _ (placeMatrixISupDef V) hf ⟨z₀, ⟨hz₀, h_step_40901⟩, le_rfl⟩
  refine ⟨y, hy, h_step_4077, fun z hz h_step_52143 => ?_⟩
  by_cases h : placeMatrixISupDef V z ≤ placeMatrixISupDef V z₀
  · exact aux_sym_2099 z ⟨⟨hz, h_step_52143⟩, h⟩
  · exact h_step_27977.trans (not_le.mp h).le

end AuxNs3289

open AuxNs3289 in
theorem aux_lem_4172 : AuxNs3289 := by
  intro hfin F ι _ _ _ _ s V Φ S hst
  have hΦ : ∀ w ∉ S, Φ w = 1 := fun w hw => (hst.2 w).2.2 hw
  have hex : ∀ U : Submodule F (Fin s → F), U ≠ ⊤ → ∃ y ∈ auxDef_3356 V Φ, y ∉ U ∧
      ∀ z ∈ auxDef_3356 V Φ, z ∉ U → placeMatrixISupDef V y ≤ placeMatrixISupDef V z :=
    fun U hU => le_of_place_matrix_lem_13 V Φ S hΦ (hfin F ι s V Φ S hst) hU
  choose! g hgl hgU h_step_42173 using hex
  set x : Fin s → Fin s → F := fun i => g (submoduleDef_6 g i.val)
  have hrank := finrank_le_of_submodule_lem_8 g hgU
  have h_step_24349 := le_of_submodule_lem_62 g
  have aux_sym_8036 : ∀ k < s, submoduleDef_6 g k ≠ ⊤ := by
    intro k hk h
    have := hrank k hk.le
    rw [h, finrank_top, Module.finrank_fin_fun] at this
    omega
  have hli : LinearIndependent F x := by
    apply linearIndependent_of_top_le_span_of_card_eq_finrank
    · have htop : submoduleDef_6 g s = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by rw [hrank s le_rfl, Module.finrank_fin_fun])
      have hr : Set.range x = x '' {j : Fin s | j.val < s} := by
        rw [← Set.image_univ]
        congr 1
        ext j
        simp
      rw [hr, ← htop, ← h_step_24349 s le_rfl]
      rfl
    · simp
  refine ⟨(Matrix.of x)ᵀ, ?_, fun k => ?_⟩
  · rw [det_transpose]
    exact ((Matrix.linearIndependent_rows_iff_isUnit.mp hli).map detMonoidHom).ne_zero
  · have hk := aux_sym_8036 k.val k.isLt
    refine ⟨hgl _ hk, fun z hz hzf => h_step_42173 _ hk z hz ?_⟩
    rw [← h_step_24349 k.val k.isLt.le]
    exact hzf

end aux_sym_5167.AuxNs1036

end

noncomputable section
namespace aux_sym_5167.AuxNs1036

theorem aux_lem_7947 : numberFieldPlaceMatrixDef_35 := by
  intro F ι _ _ _ _ s V Φ C hC k k' hkk'
  obtain ⟨aux_sym_6395, aux_sym_2099⟩ := hC
  have hind : LinearIndependent F fun k i => C i k :=
    Matrix.linearIndependent_cols_of_det_ne_zero aux_sym_6395
  have hout : k' ∉ {k'' : Fin s | k'' < k} := fun h => absurd hkk' (not_le.mpr h)
  exact (aux_sym_2099 k).2 _ (aux_sym_2099 k').1 (hind.notMem_span_image hout)

end aux_sym_5167.AuxNs1036

end

noncomputable section
namespace aux_sym_5167.AuxNs1036
open NumberField Module Matrix
open aux_sym_5167.aux_sym_10058 (aux_sym_7889 AuxNs866)
open aux_sym_4157 (ht)

namespace AuxNs5682

variable {F : Type} [Field F] [NumberField F]

theorem aux_sym_810 (w : FinitePlace F) (x : 𝓞 F) : w (x : F) ≤ 1 := by
  rw [← FinitePlace.norm_embedding_eq]
  exact FinitePlace.norm_le_one (K := F) (v := FinitePlace.maximalIdeal w) x

theorem sum_le_of_place_finset_lem_6 (w : FinitePlace F) {α : Type} (s : Finset α) (f : α → F)
    (hf : ∀ a ∈ s, w (f a) ≤ 1) : w (∑ a ∈ s, f a) ≤ 1 :=
  Finset.sum_induction f (fun x => w x ≤ 1)
    (fun x y hx hy => (FinitePlace.add_le w x y).trans (max_le hx hy)) (by simp) hf

theorem le_of_place_lem_76 (w : InfinitePlace F) (x : F) : w x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq]
  exact norm_embedding_le_house x _

theorem exp_le_lem_274 (x : 𝓞 F) : house (x : F) ≤ Real.exp (aux_sym_5167.aux_sym_349.aux_sym_2211 x) := by
  rw [aux_sym_5167.aux_sym_349.aux_sym_2211, Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))]
  exact le_max_right _ _

end AuxNs5682

theorem aux_lem_16929 : AuxNs5682 := by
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
  have hint : ∀ i, Pi.single i (m : F) ∈ auxDef_3356 V Φ := by
    intro i w l
    rw [← mulVec_mulVec, hmul i]
    simp only [mulVec, dotProduct]
    refine AuxNs5682.sum_le_of_place_finset_lem_6 w _ _ (fun j _ => ?_)
    rw [map_mul]
    calc w (Φ w l j) * w (y (j, i) : F) ≤ 1 * 1 :=
          mul_le_mul ((hS.2 w).2.1 l j) (AuxNs5682.aux_sym_810 w _)
            (apply_nonneg _ _) zero_le_one
      _ = 1 := one_mul 1
  have hsize : ∀ i, placeMatrixISupDef V (Pi.single i (m : F)) ≤
      Real.exp (∑ l, ∑ a, ht (V l a) + 2 * aux_sym_7889 F) := by
    intro i
    rw [placeMatrixISupDef, hmul i]
    refine Real.iSup_le (fun w => Real.iSup_le (fun l => ?_) (Real.exp_pos _).le)
        (Real.exp_pos _).le
    refine (AuxNs5682.le_of_place_lem_76 w _).trans
      ((AuxNs5682.exp_le_lem_274 _).trans (Real.exp_le_exp.2 ?_))
    have h := (hy (l, i) (Finset.mem_univ _)).2
    rwa [hsum] at h
  obtain ⟨i, hi⟩ : ∃ i, Pi.single i (m : F) ∉
      Submodule.span F ((fun k' i => C i k') '' {k' | k' < k}) := by
    classical
    by_contra aux_sym_8036
    have h : ∀ i, Pi.single i (m : F) ∈
        Submodule.span F ((fun k' i => C i k') '' {k' | k' < k}) :=
      fun i => by_contra fun hi => aux_sym_8036 ⟨i, hi⟩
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

end aux_sym_5167.AuxNs1036

end

noncomputable section
namespace aux_sym_5167.AuxNs1036
open NumberField Module Matrix
open aux_sym_5167.One (lead)

namespace AuxNs5341
variable {F ι : Type} [Field F] {s : ℕ}

theorem eq_of_matrix_lem_246 [Fintype ι] (A : Matrix ι ι F) (V : Matrix ι (Fin s) F)
    (C : Matrix (Fin s) (Fin s) F) (j : Fin (s + 1)) :
    A * matrixDef_315 V C j = (A * (V * C)).submatrix id (Fin.castLE j.is_le) := by
  ext i k
  simp [matrixDef_315, Matrix.mul_apply]

theorem aux_lem_131 (τ₀ : Fin s → ι) (j : Fin (s + 1)) (τ : Fin j → ι) :
    ∃ τ' : Fin s → ι, τ' ∘ Fin.castLE j.is_le = τ := by
  refine ⟨fun k => if h : k.val < j.val then τ ⟨k.val, h⟩ else τ₀ k, ?_⟩
  funext k
  simp [Fin.castLE, k.isLt]

theorem nonempty_of_matrix_lem [Fintype ι] (V : Matrix ι (Fin s) F) (hV : Function.Injective V.mulVec) :
    Nonempty (Fin s → ι) := by
  by_cases hι : Nonempty ι
  · exact ⟨fun _ => hι.some⟩
  · rcases Nat.eq_zero_or_pos s with hs | hs
    · subst hs
      exact ⟨Fin.elim0⟩
    · exfalso
      have aux_sym_8036 : (Pi.single (⟨0, hs⟩ : Fin s) (1 : F) : Fin s → F) ≠ 0 := by
        intro h
        have := congrFun h ⟨0, hs⟩
        simp at this
      exact aux_sym_8036 (hV (funext fun i => (hι ⟨i⟩).elim))

theorem sum_lem_119 (j : Fin (s + 1)) (f : Fin s → ℝ) :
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

end AuxNs5341

open AuxNs5341 in
theorem aux_lem_7418 : AuxNs5341 := by
  intro h_step_45528 aux_sym_3059 F ι _ _ _ _ s V Φ S hSt C hC j T o o' ho ho'
  obtain ⟨h_step_54071, aux_sym_8203, aux_sym_2965⟩ := h_step_45528 F ι s V Φ S hSt C hC j
  obtain ⟨τ₀⟩ := nonempty_of_matrix_lem V hSt.1
  have key := aux_sym_3059 F ι j (matrixDef_315 V C j) Φ S h_step_54071 aux_sym_8203 T o o' ?_ ?_
  · rw [← sum_lem_119 j (fun k => Real.log (placeMatrixISupDef V (fun i => C i k)))]
    simpa only [aux_sym_2965] using key
  · intro w hw τ
    obtain ⟨τ', hτ'⟩ := aux_lem_131 τ₀ j τ
    have h := ho w hw τ'
    rw [eq_of_matrix_lem_246, Matrix.submatrix_submatrix, ← hτ']
    simpa [lead] using h
  · intro w τ
    obtain ⟨τ', hτ'⟩ := aux_lem_131 τ₀ j τ
    have h := ho' w τ'
    rw [← hτ']
    simpa [lead, matrixDef_315, Matrix.submatrix_submatrix] using h

end aux_sym_5167.AuxNs1036

end

namespace aux_sym_5167.AuxNs1036
open Module Matrix

namespace AuxNs1645

variable {L ι : Type} [Field L] [Fintype ι] {n : ℕ}

theorem submodule_eq_of_matrix_lem_2 (M : Matrix ι (Fin n) L) (h : Function.Injective M.mulVec) :
    Submodule.span L (Set.range M.row) = ⊤ := by
  apply Submodule.eq_top_of_finrank_eq
  rw [← Matrix.rank_eq_finrank_span_row, Matrix.rank]
  exact LinearMap.finrank_range_of_inj (f := M.mulVecLin) h

end AuxNs1645

open AuxNs1645 in
theorem aux_lem_3656 : AuxNs1645 := by
  intro L ι _ _ _ n M h
  obtain ⟨κ, a, ha, h_step_26873, hli⟩ := exists_linearIndependent' L M.row
  rw [submodule_eq_of_matrix_lem_2 M h] at h_step_26873
  have : Finite κ := Finite.of_injective a ha
  let _ : Fintype κ := Fintype.ofFinite κ
  let b := Basis.mk hli h_step_26873.ge
  have hcard : Fintype.card κ = n := by
    rw [← Module.finrank_eq_card_basis b, Module.finrank_fin_fun]
  let e := Fintype.equivFinOfCardEq hcard
  refine ⟨a ∘ e.symm, ?_⟩
  have hrows : LinearIndependent L (M.submatrix (a ∘ e.symm) id).row :=
    hli.comp e.symm e.symm.injective
  exact (Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.linearIndependent_rows_iff_isUnit.mp hrows) |>.ne_zero

end aux_sym_5167.AuxNs1036

noncomputable section
namespace aux_sym_5167.AuxNs1036
open NumberField Matrix

namespace AuxNs4426

variable {F ι : Type} [Field F] [NumberField F] [Fintype ι] {s : ℕ}

theorem le_of_place_matrix_lem_3 (V : Matrix ι (Fin s) F) (a : Fin s → F) (w : InfinitePlace F) (l : ι) :
    w ((V *ᵥ a) l) ≤ placeMatrixISupDef V a :=
  (le_ciSup (f := fun l => w ((V *ᵥ a) l)) (Set.finite_range _).bddAbove l).trans
    (le_ciSup (f := fun w : InfinitePlace F => ⨆ l, w ((V *ᵥ a) l))
      (Set.finite_range _).bddAbove w)

theorem lt_of_matrix_lem_3 (V : Matrix ι (Fin s) F) (a : Fin s → F) (hV : Function.Injective V.mulVec)
    (ha : a ≠ 0) : 0 < placeMatrixISupDef V a := by
  have aux_sym_9141 : V *ᵥ a ≠ 0 := fun h => ha (hV (by rw [h, Matrix.mulVec_zero]))
  obtain ⟨l, hl⟩ := Function.ne_iff.mp aux_sym_9141
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F))
  exact (w.pos_iff.mpr hl).trans_le (le_of_place_matrix_lem_3 V a w l)

end AuxNs4426

theorem aux_lem_12372 : AuxNs4426 := fun _ _ _ _ _ _ _ V a =>
  ⟨AuxNs4426.le_of_place_matrix_lem_3 V a, AuxNs4426.lt_of_matrix_lem_3 V a⟩

end aux_sym_5167.AuxNs1036

end
