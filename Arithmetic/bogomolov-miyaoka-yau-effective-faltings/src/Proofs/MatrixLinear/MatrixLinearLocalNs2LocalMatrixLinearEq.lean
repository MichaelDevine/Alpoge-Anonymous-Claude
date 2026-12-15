import Proofs.MatrixLinear.ArtinGaloisNs2MatrixLinearPred16
import Proofs.ArtinGalois.ArtinGaloisNs2Le4

noncomputable section

namespace Arithmetic2.Parshin.ArtinGaloisNs2.MatrixLinearLocalNs2

open Module CoreArithmeticNs3662
open scoped NNReal Matrix

section Local

variable {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V] {b : Valuation Ω ℝ≥0} {ν : V → ℝ≥0}

theorem matrix_linear_eq_lem_10252 {α : Type} {r s : ℕ} (φ : α → ℝ≥0) (f : Fin r → α) (g : Fin s → α) :
    (Finset.univ.sup fun i => φ (Fin.append f g i)) =
      max (Finset.univ.sup fun i => φ (f i)) (Finset.univ.sup fun j => φ (g j)) := by
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    induction i using Fin.addCases with
    | left j =>
      rw [Fin.append_left]
      exact le_max_of_le_left (Finset.le_sup (f := fun i => φ (f i)) (Finset.mem_univ j))
    | right j =>
      rw [Fin.append_right]
      exact le_max_of_le_right (Finset.le_sup (f := fun j => φ (g j)) (Finset.mem_univ j))
  · refine max_le (Finset.sup_le fun j _ => ?_) (Finset.sup_le fun j _ => ?_)
    · have h := Finset.le_sup (f := fun i => φ (Fin.append f g i))
        (Finset.mem_univ (Fin.castAdd s j))
      rwa [Fin.append_left] at h
    · have h := Finset.le_sup (f := fun i => φ (Fin.append f g i))
        (Finset.mem_univ (Fin.natAdd r j))
      rwa [Fin.append_right] at h

theorem matrix_linear_eq_lem_8638 {n : ℕ} (φ : Fin (n + 1) → ℝ≥0) :
    Finset.univ.sup φ = max (Finset.univ.sup fun i => φ (Fin.castSucc i)) (φ (Fin.last n)) := by
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    induction i using Fin.lastCases with
    | last => exact le_max_right _ _
    | cast j =>
      exact le_max_of_le_left (Finset.le_sup (f := fun i => φ (Fin.castSucc i)) (Finset.mem_univ j))
  · exact max_le (Finset.sup_le fun j _ => Finset.le_sup (Finset.mem_univ _))
      (Finset.le_sup (Finset.mem_univ _))

theorem sum_eq_lem_46 {r s : ℕ} (a : Fin r → Ω) (a' : Fin s → Ω) (e : Fin r → V) (e' : Fin s → V) :
    ∑ i, Fin.append a a' i • Fin.append e e' i = ∑ i, a i • e i + ∑ j, a' j • e' j := by
  rw [Fin.sum_univ_add]
  simp

theorem matrix_linear_prop_lem_2400 {r s : ℕ} {e : Fin r → V} {e' : Fin s → V}
    (h : MatrixLinearNs1310 b ν (Fin.append e e')) :
    MatrixLinearNs1310 b ν e := by
  intro a
  have h1 := h (Fin.append a 0)
  rw [sum_eq_lem_46, matrix_linear_eq_lem_10252] at h1
  simpa using h1

theorem matrix_linear_prop_lem_1104 {r n : ℕ} {e : Fin r → V} (h : MatrixLinearNs1310 b ν e) {σ : Fin n → Fin r}
    (hσ : Function.Injective σ) : MatrixLinearNs1310 b ν (e ∘ σ) := by
  classical
  intro a
  set A : Fin r → Ω := Function.extend σ a 0 with hA
  have hA1 : ∀ k, A (σ k) = a k := fun k => hσ.extend_apply a 0 k
  have h_ne_zero_hyp_1368 : ∀ j, j ∉ Finset.univ.image σ → A j = 0 := fun j hj =>
    Function.extend_apply' _ _ _ fun ⟨k, hk⟩ => hj (Finset.mem_image.2 ⟨k, Finset.mem_univ k, hk⟩)
  have hs : ∑ j, A j • e j = ∑ k, a k • (e ∘ σ) k := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image σ))
        fun j _ hj => by rw [h_ne_zero_hyp_1368 j hj, zero_smul],
      Finset.sum_image fun x _ y _ hxy => hσ hxy]
    simp [hA1]
  rw [← hs, h]
  apply le_antisymm
  · refine Finset.sup_le fun j _ => ?_
    by_cases hj : j ∈ Finset.univ.image σ
    · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hj
      rw [hA1]
      exact Finset.le_sup (f := fun k => b (a k)) (Finset.mem_univ k)
    · rw [h_ne_zero_hyp_1368 j hj, map_zero]
      exact zero_le
  · refine Finset.sup_le fun k _ => ?_
    rw [← hA1]
    exact Finset.le_sup (f := fun j => b (A j)) (Finset.mem_univ _)

theorem matrix_abs_eq_zero_of_lin_indep_submodule_lem (matrixLinearDef_216 : IsContCompactNormExistsPred Ω V V b) {W : Submodule Ω V} (hW : AbelianHeightsNs22 b ν W) :
    ∀ (n : ℕ) (ε : Fin n → V), LinearIndependent Ω ε → Submodule.span Ω (Set.range ε) ≤ W →
      ∃ M : Matrix (Fin n) (Fin n) Ω, (∀ i j, i < j → M i j = 0) ∧
        MatrixLinearNs1310 b ν fun i => ∑ j, M i j • ε j
  | 0, ε, _, _ => by
    obtain ⟨r, e, -, he⟩ := hW
    refine ⟨0, fun i => i.elim0, fun a => ?_⟩
    simpa using he.core_arithmetic_eq_zero_lem_6
  | n + 1, ε, hi, hs => by
    obtain ⟨r₁, s₁, e₁, e₁', h₁, -, he₁⟩ := matrixLinearDef_216.sub ν W _ hW hs
    have hL : AbelianHeightsNs22 b ν (Submodule.span Ω (Set.range ε)) := ⟨r₁, e₁, h₁, matrix_linear_prop_lem_2400 he₁⟩
    have hsub : Set.range (Fin.init ε) ⊆ Set.range ε := Set.range_subset_iff.2 fun i => ⟨_, rfl⟩
    have hi' : LinearIndependent Ω (Fin.init ε) := hi.comp _ (Fin.castSucc_injective n)
    obtain ⟨M, hM, hF⟩ := matrix_abs_eq_zero_of_lin_indep_submodule_lem matrixLinearDef_216 hW n (Fin.init ε) hi' ((Submodule.span_mono hsub).trans hs)
    obtain ⟨r, s, e, e', h, h', he⟩ := matrixLinearDef_216.sub ν _ _ hL (Submodule.span_mono hsub)
    have hr : r = n := by
      have h2 := AbelianHeightsNs22.finrank_matrix_eq_lem (matrix_linear_prop_lem_2400 he) h
      rw [finrank_span_eq_card hi', Fintype.card_fin] at h2
      exact h2.symm
    have hrs : r + s = n + 1 := by
      have h2 := AbelianHeightsNs22.finrank_matrix_eq_lem he h'
      rw [finrank_span_eq_card hi, Fintype.card_fin] at h2
      exact h2.symm
    obtain rfl : s = 1 := by omega
    subst hr
    have hmem : Fin.append e e' (Fin.natAdd r 0) ∈ Submodule.span Ω (Set.range ε) :=
      h' ▸ Submodule.subset_span ⟨_, rfl⟩
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 hmem
    rw [Fin.append_right] at hc
    refine ⟨Matrix.of fun i j =>
        Fin.lastCases (c j) (fun i' => Fin.lastCases 0 (fun j' => M i' j') j) i,
      fun i j hij => ?_, fun a => ?_⟩
    · induction i using Fin.lastCases with
      | last => exact absurd hij (not_lt.2 (Fin.le_last j))
      | cast i' =>
        induction j using Fin.lastCases with
        | last => simp
        | cast j' => simpa using hM i' j' (Fin.castSucc_lt_castSucc_iff.1 hij)
    have artin_galois_le_lem_3434 : ∀ i', ∑ j, (Matrix.of fun i j => Fin.lastCases (c j)
        (fun i' => Fin.lastCases 0 (fun j' => M i' j') j) i : Matrix (Fin (r + 1)) (Fin (r + 1)) Ω)
          (Fin.castSucc i') j • ε j = ∑ j', M i' j' • Fin.init ε j' := fun i' => by
      simp [Fin.sum_univ_castSucc, Fin.init]
    have hlast : ∑ j, (Matrix.of fun i j => Fin.lastCases (c j)
        (fun i' => Fin.lastCases 0 (fun j' => M i' j') j) i : Matrix (Fin (r + 1)) (Fin (r + 1)) Ω)
          (Fin.last r) j • ε j = e' 0 := by
      simpa using hc
    rw [Fin.sum_univ_castSucc]
    simp only [artin_galois_le_lem_3434, hlast]
    set v := ∑ i', a (Fin.castSucc i') • ∑ j', M i' j' • Fin.init ε j' with core_arithmetic_eq_lem_15176
    have hvm : v ∈ Submodule.span Ω (Set.range e) := by
      rw [h]
      exact Submodule.sum_mem _ fun i' _ => Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j' _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨j', rfl⟩))
    obtain ⟨c', hc'⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 hvm
    have key := he (Fin.append c' fun _ => a (Fin.last r))
    rw [sum_eq_lem_46, matrix_linear_eq_lem_10252, hc'] at key
    have hv1 : ν v = Finset.univ.sup fun i => b (c' i) := by
      rw [← hc']
      exact matrix_linear_prop_lem_2400 he c'
    have matrix_linear_eq_lem_4296 : ν v = Finset.univ.sup fun i' => b (a (Fin.castSucc i')) := hF _
    rw [matrix_linear_eq_lem_8638 (fun i => b (a i)), ← matrix_linear_eq_lem_4296, hv1]
    simpa using key

end Local


section Coord

variable {Ω : Type} [Field Ω] {b : Valuation Ω ℝ≥0} {r : ℕ} {ν : (Fin r → Ω) → ℝ≥0}

theorem sum_eq_of_matrix_lem_216 (M ε : Matrix (Fin r) (Fin r) Ω) :
    (M * ε : Fin r → Fin r → Ω) = fun i => ∑ j, M i j • ε j := by
  funext i k
  simp [Matrix.mul_apply, Finset.sum_apply]

theorem matrix_det_ne_zero_lem_84 {M ε : Matrix (Fin r) (Fin r) Ω} (hM : ∀ i j, i < j → M i j = 0)
    (h_step_hyp_2712 : MatrixLinearNs1310 b ν (M * ε)) (i : Fin r) : M i i ≠ 0 := by
  have hu : IsUnit (M * ε) := Matrix.linearIndependent_rows_iff_isUnit.1 h_step_hyp_2712.nat_deg_eq_of_lin_indep_deriv_lem
  have hd := ((Matrix.isUnit_iff_isUnit_det _).1 hu).ne_zero
  rw [Matrix.det_mul, Matrix.det_of_isLowerTriangular M fun k l artin_galois_exists_lem_838 => hM k l artin_galois_exists_lem_838] at hd
  exact Finset.prod_ne_zero_iff.1 (left_ne_zero_of_mul hd) i (Finset.mem_univ i)

theorem core_arithmetic_lt_of_sum_lem_2 {V : Type} [AddCommMonoid V] {n : ℕ} (h : n ≤ r) (g : Fin r → V)
    (hg : ∀ j : Fin r, n ≤ (j : ℕ) → g j = 0) : ∑ j, g j = ∑ l : Fin n, g (Fin.castLE h l) := by
  classical
  rw [← Finset.sum_image (s := Finset.univ) (g := Fin.castLE h)
    fun x _ y _ hxy => Fin.castLE_injective h hxy]
  refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj => hg j ?_).symm
  by_contra hlt
  exact hj (Finset.mem_image.2 ⟨⟨j, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)

theorem prod_eq_of_matrix_sum_lem_4 (matrixLinearDef_216 : IsContCompactNormExistsPred Ω (Fin r → Ω) (Fin r → Ω) b) {M ε : Matrix (Fin r) (Fin r) Ω}
    (hM : ∀ i j, i < j → M i j = 0) (h_step_hyp_2712 : MatrixLinearNs1310 b ν fun i => ∑ j, M i j • ε j) (hd : ∀ i, M i i ≠ 0)
    {n : ℕ} (h : n ≤ r) : convex_measure_eq_lem_7024 Ω ν (fun k : Fin n => ε (Fin.castLE h k)) =
      (∏ k : Fin n, b (M (Fin.castLE h k) (Fin.castLE h k)))⁻¹ := by
  set MatrixLinearNs2886 : Matrix (Fin n) (Fin n) Ω := Matrix.of fun k l => M (Fin.castLE h k) (Fin.castLE h l)
  have diff_det_eq_of_matrix_lem_6 : MatrixLinearNs2886.det = ∏ k, M (Fin.castLE h k) (Fin.castLE h k) :=
    Matrix.det_of_isLowerTriangular MatrixLinearNs2886 fun k l artin_galois_exists_lem_838 => hM _ _ ((Fin.castLE_lt_castLE_iff h).2 artin_galois_exists_lem_838)
  have h_matrix_det_eq_zero_hyp : MatrixLinearNs2886.det ≠ 0 := diff_det_eq_of_matrix_lem_6 ▸ Finset.prod_ne_zero_iff.2 fun k _ => hd _
  have hF : MatrixLinearNs1310 b ν fun k : Fin n => ∑ j, M (Fin.castLE h k) j • ε j :=
    matrix_linear_prop_lem_1104 h_step_hyp_2712 (σ := Fin.castLE h) (Fin.castLE_injective h)
  have artin_galois_le_lem_3434 : ∀ k, ∑ j, M (Fin.castLE h k) j • ε j = ∑ l, MatrixLinearNs2886 k l • ε (Fin.castLE h l) := fun k => by
    rw [core_arithmetic_lt_of_sum_lem_2 h]
    · rfl
    · intro j hj
      rw [hM _ _ (show Fin.castLE h k < j from Fin.lt_def.2 (by simp; omega)), zero_smul]
  have hpre : (fun k : Fin n => ε (Fin.castLE h k)) =
      fun k => ∑ l, MatrixLinearNs2886⁻¹ k l • ∑ j, M (Fin.castLE h l) j • ε j := by
    funext k
    simp_rw [artin_galois_le_lem_3434, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_smul, ← Matrix.mul_apply,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 h_matrix_det_eq_zero_hyp),
      Matrix.one_apply, ite_smul, one_smul, zero_smul]
    simp
  rw [hpre, matrixLinearDef_216.matrix_prod_eq_lem_10 ν n _ MatrixLinearNs2886⁻¹ hF, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', map_inv₀, diff_det_eq_of_matrix_lem_6,
    map_prod]

theorem matrix_linear_prop_of_matrix_sum_lem_12 (matrixLinearDef_216 : IsContCompactNormExistsPred Ω (Fin r → Ω) (Fin r → Ω) b) {M ε : Matrix (Fin r) (Fin r) Ω}
    (hM : ∀ i j, i < j → M i j = 0) (h_step_hyp_2712 : MatrixLinearNs1310 b ν fun i => ∑ j, M i j • ε j) (hd : ∀ i, M i i ≠ 0)
    {n : ℕ} (h : n ≤ r) : matrixLinearDef_900 (convex_measure_eq_lem_7024 Ω ν (fun k : Fin n => ε (Fin.castLE h k))) =
      ∑ k : Fin n, -matrixLinearDef_900 (b (M (Fin.castLE h k) (Fin.castLE h k))) := by
  rw [prod_eq_of_matrix_sum_lem_4 matrixLinearDef_216 hM h_step_hyp_2712 hd h, log_le_lem_40, sum_prod_mem_lem_42 _ _ fun k _ => (Valuation.ne_zero_iff b).2 (hd _),
    Finset.sum_neg_distrib]

theorem convex_measure_eq_lem_6322 (matrixLinearDef_216 : IsContCompactNormExistsPred Ω (Fin r → Ω) (Fin r → Ω) b) {M ε : Matrix (Fin r) (Fin r) Ω}
    (hM : ∀ i j, i < j → M i j = 0) (h_step_hyp_2712 : MatrixLinearNs1310 b ν fun i => ∑ j, M i j • ε j) (hd : ∀ i, M i i ≠ 0)
    (i : Fin r) : matrixLinearDef_900 (convex_measure_eq_lem_7024 Ω ν (fun k : Fin (i + 1) => ε (Fin.castLE i.2 k))) -
      matrixLinearDef_900 (convex_measure_eq_lem_7024 Ω ν (fun k : Fin i => ε (Fin.castLE i.2.le k))) = -matrixLinearDef_900 (b (M i i)) := by
  rw [matrix_linear_prop_of_matrix_sum_lem_12 matrixLinearDef_216 hM h_step_hyp_2712 hd, matrix_linear_prop_of_matrix_sum_lem_12 matrixLinearDef_216 hM h_step_hyp_2712 hd, Fin.sum_univ_castSucc]
  have e1 : ∀ k : Fin i, Fin.castLE i.2 (Fin.castSucc k) = Fin.castLE i.2.le k :=
    fun k => Fin.ext rfl
  have e2 : Fin.castLE i.2 (Fin.last i) = i := Fin.ext rfl
  simp only [e1, e2]
  ring

end Coord

end Arithmetic2.Parshin.ArtinGaloisNs2.MatrixLinearLocalNs2

namespace Arithmetic2.Parshin.ArtinGaloisNs2

open Module CoreArithmeticNs3662 MatrixLinearLocalNs2
open scoped NNReal Matrix

theorem matrix_linear_eq_lem_5836 : IsMatrixLinearEqPred396 := by
  intro k L Ω _ _ _ t h r ν hν ε hε
  have matrixLinearDef_216 : ∀ b : ArtinGaloisDefsNs6 L t, IsContCompactNormExistsPred Ω (Fin r → Ω) (Fin r → Ω) b.1 := fun b =>
    k.val_fld_1726.norm Ω (Fin r → Ω) (Fin r → Ω) b.1
  have dl := k.val_fld_1726.degree L Ω t h (Fin r → Ω) (Fin r → Ω) (Fin r → Ω)
  have mvpolyPolySumDef_62 := k.artin_galois_eq_lem_4804 h
  have hli : LinearIndependent Ω ε := Matrix.linearIndependent_rows_of_det_ne_zero hε
  have hpre : ∀ n (hn : n ≤ r), LinearIndependent Ω fun k : Fin n => ε (Fin.castLE hn k) :=
    fun n hn =>
    hli.comp _ (Fin.castLE_injective hn)
  have h_mem_hyp_2074 : ∀ n (hn : n ≤ r), Submodule.span Ω (Set.range fun k : Fin n => ε (Fin.castLE hn k)) =
      Submodule.span Ω (ε '' {j | (j : ℕ) < n}) := fun n hn => by
    congr 1
    ext v
    simp only [Set.mem_range]
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨Fin.castLE hn k, k.2, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨⟨j, hj⟩, rfl⟩
  have IsPolyCoeffNatDegLePred6 : ∀ n (hn : n ≤ r),
      ConvexMeasureNs18 (fun b : ArtinGaloisDefsNs6 L t => matrixLinearDef_900 (convex_measure_eq_lem_7024 Ω (ν b) fun k : Fin n => ε (Fin.castLE hn k))) ∧
      submoduleDef_78 ν (Submodule.span Ω (ε '' {j | (j : ℕ) < n})) =
        integrable_integral_eq_of_tendsto_lem fun b : ArtinGaloisDefsNs6 L t => matrixLinearDef_900 (convex_measure_eq_lem_7024 Ω (ν b) fun k : Fin n => ε (Fin.castLE hn k)) :=
    fun n hn => by
    obtain ⟨h1, h2, -⟩ := dl.basis ν n _ (dl.sub ν ⊤ _ hν le_top) (hpre n hn)
    exact ⟨h1, h_mem_hyp_2074 n hn ▸ h2⟩
  have core_arithmetic_exists_lem_630 : ∀ i : Fin r, matrix_linear_eq_lem_192 (Ω := Ω) ν ε i =
      submoduleDef_78 ν (Submodule.span Ω (ε '' {j | (j : ℕ) < i + 1})) -
        submoduleDef_78 ν (Submodule.span Ω (ε '' {j | (j : ℕ) < i})) := by
    intro i
    have e1 : {j | j ≤ i} = {j : Fin r | (j : ℕ) < i + 1} := by
      ext j
      exact Fin.le_def.trans Nat.lt_succ_iff.symm
    have e2 : {j | j < i} = {j : Fin r | (j : ℕ) < i} := by
      ext j
      exact Fin.lt_def
    simp only [matrix_linear_eq_lem_192, e1, e2]
  refine ⟨⟨fun b => (matrix_abs_eq_zero_of_lin_indep_submodule_lem (matrixLinearDef_216 b) (hν.1 b) r ε hli le_top).choose, fun b => ?_⟩, ?_, ?_⟩
  · obtain ⟨hm, hon⟩ := (matrix_abs_eq_zero_of_lin_indep_submodule_lem (matrixLinearDef_216 b) (hν.1 b) r ε hli le_top).choose_spec
    exact ⟨hm, (sum_eq_of_matrix_lem_216 _ ε) ▸ hon⟩
  · rw [Finset.sum_congr rfl fun i _ => core_arithmetic_exists_lem_630 i,
      Fin.sum_univ_eq_sum_range (fun n => submoduleDef_78 ν (Submodule.span Ω (ε '' {j | (j : ℕ) < n + 1})) -
        submoduleDef_78 ν (Submodule.span Ω (ε '' {j | (j : ℕ) < n}))) r,
      Finset.sum_range_sub (fun n => submoduleDef_78 ν (Submodule.span Ω (ε '' {j : Fin r | (j : ℕ) < n})))]
    have htop : Submodule.span Ω (ε '' {j : Fin r | (j : ℕ) < r}) = ⊤ := by
      rw [← h_mem_hyp_2074 r le_rfl]
      exact (hpre r le_rfl).span_eq_top_of_card_eq_finrank' (by simp)
    have hbot : submoduleDef_78 ν (Submodule.span Ω (ε '' {j : Fin r | (j : ℕ) < 0})) = 0 := by
      rw [(IsPolyCoeffNatDegLePred6 0 (Nat.zero_le r)).2]
      have e : (fun b : ArtinGaloisDefsNs6 L t =>
          matrixLinearDef_900 (convex_measure_eq_lem_7024 Ω (ν b) fun k : Fin 0 => ε (Fin.castLE (Nat.zero_le r) k))) = 0 := by
        funext b
        simp [convex_measure_eq_lem_7024, matrixLinearDef_900]
      rw [e]
      exact mvpolyPolySumDef_62.val_fld_2324.mvpoly_poly_eq_lem_20
    rw [htop, hbot, sub_zero]
  · intro m hm i
    have h_step_hyp_2712 : ∀ b : ArtinGaloisDefsNs6 L t, MatrixLinearNs1310 b.1 (ν b) fun i => ∑ j, m b i j • ε j := fun b =>
      (sum_eq_of_matrix_lem_216 (m b) ε) ▸ (hm b).2
    have hd : ∀ (b : ArtinGaloisDefsNs6 L t) j, m b j j ≠ 0 := fun b => matrix_det_ne_zero_lem_84 (hm b).1 (hm b).2
    have hφ : (fun b : ArtinGaloisDefsNs6 L t => -matrixLinearDef_900 (b.1 (m b i i))) = fun b =>
        matrixLinearDef_900 (convex_measure_eq_lem_7024 Ω (ν b) fun k : Fin (i + 1) => ε (Fin.castLE i.2 k)) -
          matrixLinearDef_900 (convex_measure_eq_lem_7024 Ω (ν b) fun k : Fin i => ε (Fin.castLE i.2.le k)) := by
      funext b
      exact (convex_measure_eq_lem_6322 (matrixLinearDef_216 b) (hm b).1 (h_step_hyp_2712 b) (hd b) i).symm
    have h1 := IsPolyCoeffNatDegLePred6 (i + 1) i.2
    have h0 := IsPolyCoeffNatDegLePred6 i i.2.le
    refine ⟨fun b => hd b i, ?_, ?_⟩
    · rw [hφ]
      exact mvpolyPolySumDef_62.map₂ (fun x y => x - y) _ _ (by simp) h1.1 h0.1
    · rw [hφ, core_arithmetic_exists_lem_630, h1.2, h0.2]
      exact MatrixLinearLocalNs12.core_arithmetic_prop_lem_12 mvpolyPolySumDef_62.val_fld_2324 mvpolyPolySumDef_62.both h1.1 h0.1

end Arithmetic2.Parshin.ArtinGaloisNs2
