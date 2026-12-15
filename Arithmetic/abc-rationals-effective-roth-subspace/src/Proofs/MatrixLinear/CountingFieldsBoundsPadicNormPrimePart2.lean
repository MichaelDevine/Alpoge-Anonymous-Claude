import Proofs.WittSubspace.WittSubspaceNs878MvpolyPolyMvpoly
import Proofs.WittSubspace.WittSubspaceNs360LogSuppSumPart2

section

noncomputable section
open Matrix

namespace ExplicitBounds.CountingFieldsBounds
open Arithmetic2 Arithmetic2.V Arithmetic2.V.WittSubspaceNs878
namespace MatrixLinearNs2508

variable {s : ℕ} {Φ : Type} [Fintype Φ]

theorem padic_norm_prime_iff_lem (q : Nat.Primes) (r : ℚ) : WittSubspaceNs430.padicNormAbsPrimeDef (some q) r = (padicNorm (q : ℕ) r :
    ℝ) := rfl

theorem matrix_linear_mem_lem_1096 (z : Fin s → ℤ) :
    (fun a => (z a : ℚ)) ∈ AddSubgroup.closure (Set.range (Pi.basisFun ℚ (Fin s))) := by
  have h : (fun a => (z a : ℚ)) = ∑ a, z a • Pi.basisFun ℚ (Fin s) a := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  rw [h]
  exact AddSubgroup.sum_mem _ fun a _ => AddSubgroup.zsmul_mem _
      (AddSubgroup.subset_closure (Set.mem_range_self a)) _

theorem log_prime_abs_eq_lem {x : ℚ} (hx : x ≠ 0) :
    (Function.support fun q : Nat.Primes => Real.log (WittSubspaceNs430.padicNormAbsPrimeDef (some q) x)).Finite ∧
      ∑ᶠ q : Nat.Primes, Real.log (WittSubspaceNs430.padicNormAbsPrimeDef (some q) x) = - Real.log |(x : ℝ)| := by
  obtain ⟨hfin, hsum, -⟩ := WittSubspaceNs430.MatrixLinearNs12.prime_abs_eq_lem.2.2 x hx
  have hf : (Function.support
      fun q : Nat.Primes => Real.log (WittSubspaceNs430.padicNormAbsPrimeDef (some q) x)).Finite :=
    Set.Finite.preimage (Option.some_injective _).injOn hfin
  refine ⟨hf, ?_⟩
  rw [finsum_option (f := fun w => Real.log (WittSubspaceNs430.padicNormAbsPrimeDef w x)) hf] at hsum
  have h0 : WittSubspaceNs430.padicNormAbsPrimeDef none x = |(x : ℝ)| := rfl
  rw [h0] at hsum
  linarith

theorem sum_prod_eq_of_matrix_det_lem [DecidableEq Φ] (ν : Φ → Fin s → ℚ) (P : Fin s → Φ → ℤ) :
    (Matrix.of fun a k => ∑ φ, (P k φ : ℚ) * ν φ a).det =
      ∑ I : Fin s → Φ, (∏ k, (P k (I k) : ℚ)) * mvpolyPolyMvpolyDef ν I := by
  rw [← Matrix.det_transpose]
  have h : (Matrix.of fun a k => ∑ φ, (P k φ : ℚ) * ν φ a)ᵀ = fun k => ∑ φ, (P k φ : ℚ) • ν φ := by
    ext k a
    simp [Finset.sum_apply]
  rw [h]
  change (Matrix.detRowAlternating : (Fin s → ℚ) [⋀^Fin s]→ₗ[ℚ] ℚ).toMultilinearMap
    (fun k => ∑ φ, (P k φ : ℚ) • ν φ) = _
  rw [MultilinearMap.map_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [MultilinearMap.map_smul_univ, smul_eq_mul]
  congr 1
  unfold mvpolyPolyMvpolyDef
  rw [← Matrix.det_transpose]
  rfl

end ExplicitBounds.CountingFieldsBounds.MatrixLinearNs2508

namespace ExplicitBounds.CountingFieldsBounds
open Arithmetic2 Arithmetic2.V Arithmetic2.V.WittSubspaceNs878
open ExplicitBounds.CountingFieldsBounds.MatrixLinearNs2508

theorem submodule_eq_lem_228 : MatrixLinearNs2508 := by
  classical
  intro s Φ _ ν V h1 h2
  set M : Submodule ℤ (Fin s → ℚ) := Submodule.span ℤ (Set.range ν) with hM
  have hν : ∀ φ, ν φ ∈ M := fun φ => Submodule.subset_span ⟨φ, rfl⟩
  have h_step_hyp_7594 : M.IsLattice ℚ := by
    refine ⟨Submodule.fg_span (Set.finite_range ν), eq_top_iff.2 fun x _ => ?_⟩
    rw [← Finset.univ_sum_single x]
    refine Submodule.sum_mem _ fun a _ => ?_
    have h : Pi.single a (x a) = x a • (Pi.single a (1 : ℚ) : Fin s → ℚ) := by
      ext i
      by_cases hi : i = a
      · subst hi; simp
      · simp [hi]
    rw [h]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (h1 a))
  let h_eq_hyp_5126 := Module.Free.chooseBasis ℤ M
  let bQ := h_eq_hyp_5126.extendOfIsLattice ℚ
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ M) = s := by
    have h := Module.finrank_eq_card_basis bQ
    simpa using h.symm
  let e := Fintype.equivFinOfCardEq hcard
  let b : Fin s → Fin s → ℚ := fun k => (h_eq_hyp_5126 (e.symm k) : Fin s → ℚ)
  have hb : ∀ k, b k ∈ M := fun k => (h_eq_hyp_5126 (e.symm k)).2
  have h_step_hyp_46074 : ∀ m (hm : m ∈ M) a', ∑ k,
      ((h_eq_hyp_5126.repr ⟨m, hm⟩ (e.symm k) : ℤ) : ℚ) * b k a' = m a' := by
    intro m hm a'
    have h := congrArg (fun y : M => (y : Fin s → ℚ) a') (h_eq_hyp_5126.sum_repr ⟨m, hm⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, zsmul_eq_mul] at h
    rw [← h]
    exact Equiv.sum_comp e.symm (fun i => ((h_eq_hyp_5126.repr ⟨m, hm⟩ i : ℤ) : ℚ) * (h_eq_hyp_5126 i : Fin s → ℚ) a')
  let c : Fin s → Fin s → ℤ := fun a k => h_eq_hyp_5126.repr ⟨Pi.single a 1, h1 a⟩ (e.symm k)
  let r : Φ → Fin s → ℤ := fun φ k => h_eq_hyp_5126.repr ⟨ν φ, hν φ⟩ (e.symm k)
  choose P hP using fun k => (Submodule.mem_span_range_iff_exists_fun ℤ).1 (hb k)
  let MatrixLinearNs540 : Matrix (Fin s) (Fin s) ℚ := Matrix.of fun a k => b k a
  let IsZmodLePred10 : Matrix (Fin s) (Fin s) ℚ := Matrix.of fun a k => (c a k : ℚ)
  have h_eq_hyp_5226 : IsZmodLePred10 * MatrixLinearNs540ᵀ = 1 := by
    ext a a'
    have h := h_step_hyp_46074 _ (h1 a) a'
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, MatrixLinearNs540, IsZmodLePred10, c,
        Matrix.one_apply]
    rw [h, Pi.single_apply]
    by_cases ha : a = a'
    · subst ha; simp
    · simp [ha, Ne.symm ha]
  have hBc : MatrixLinearNs540ᵀ * IsZmodLePred10 = 1 := mul_eq_one_comm.1 h_eq_hyp_5226
  have hentry : ∀ k j, ∑ a, b k a * (c a j : ℚ) = if k = j then 1 else 0 := by
    intro k j
    have h := congrFun (congrFun hBc k) j
    simpa [Matrix.mul_apply, Matrix.one_apply, MatrixLinearNs540, IsZmodLePred10] using h
  have diff_det_eq_of_matrix_lem_6 : IsZmodLePred10.det * MatrixLinearNs540.det = 1 := by
    have h := congrArg Matrix.det h_eq_hyp_5226
    rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
  set x := MatrixLinearNs540.det with hx
  have hx0 : x ≠ 0 := fun h => by rw [h, mul_zero] at diff_det_eq_of_matrix_lem_6; exact zero_ne_one diff_det_eq_of_matrix_lem_6
  have hgen : ∀ j φ, (fun a => (c a j : ℚ)) ⬝ᵥ ν φ = r φ j := by
    intro j φ
    have h_le_hyp_9968 : ∀ a, ∑ k, (r φ k : ℚ) * b k a = ν φ a := h_step_hyp_46074 _ (hν φ)
    calc (fun a => (c a j : ℚ)) ⬝ᵥ ν φ = ∑ a, (c a j : ℚ) * ∑ k, (r φ k : ℚ) * b k a := by
          simp only [dotProduct, h_le_hyp_9968]
      _ = ∑ k, (r φ k : ℚ) * ∑ a, b k a * (c a j : ℚ) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ => by ring
      _ = r φ j := by simp [hentry]
  have hli : LinearIndependent ℚ fun j => IsZmodLePred10ᵀ j :=
    Matrix.linearIndependent_rows_of_det_ne_zero
        (by rw [Matrix.det_transpose]; exact left_ne_zero_of_mul_eq_one diff_det_eq_of_matrix_lem_6)
  let b₁ := Module.Basis.mk hli (hli.span_eq_top_of_card_eq_finrank' (by simp)).ge
  have hb₁ : ∀ j, b₁ j = fun a => (c a j : ℚ) := fun j => by
    simp only [b₁, Module.Basis.coe_mk]
    rfl
  let L₁ := AddSubgroup.closure (Set.range b₁)
  let L₂ := AddSubgroup.closure (Set.range (Pi.basisFun ℚ (Fin s)))
  have hL₁ : ∀ y ∈ L₁, ∀ φ, ∃ t : ℤ, y ⬝ᵥ ν φ = t := by
    intro y hy
    induction hy using AddSubgroup.closure_induction with
    | mem y hy =>
      obtain ⟨j, rfl⟩ := hy
      intro φ
      exact ⟨r φ j, by rw [hb₁, hgen]⟩
    | zero => exact fun φ => ⟨0, by simp⟩
    | add y z _ _ hy hz =>
      intro φ
      obtain ⟨t, ht⟩ := hy φ
      obtain ⟨u, hu⟩ := hz φ
      exact ⟨t + u, by rw [add_dotProduct, ht, hu]; push_cast; ring⟩
    | neg y _ hy =>
      intro φ
      obtain ⟨t, ht⟩ := hy φ
      exact ⟨-t, by rw [neg_dotProduct, ht]; push_cast; ring⟩
  have H : L₁ ≤ L₂ := by
    rw [AddSubgroup.closure_le]
    rintro _ ⟨j, rfl⟩
    rw [hb₁]
    exact matrix_linear_mem_lem_1096 fun a => c a j
  have hidx := AddSubgroup.relIndex_eq_abs_det L₁ L₂ H b₁ (Pi.basisFun ℚ (Fin s)) rfl rfl
  have hdb : (Pi.basisFun ℚ (Fin s)).det b₁ = IsZmodLePred10.det := by
    rw [Pi.basisFun_det_apply, ← Matrix.det_transpose IsZmodLePred10]
    congr 1
    ext j a
    simp [hb₁, IsZmodLePred10]
  rw [hdb, eq_inv_of_mul_eq_one_left diff_det_eq_of_matrix_lem_6] at hidx
  have hR : ((L₁.relIndex L₂ : ℕ) : ℝ) = |(x : ℝ)|⁻¹ := by
    have h := congrArg (fun t : ℚ => (t : ℝ)) hidx
    push_cast at h
    rw [h, abs_inv]
  have val_fld_5594 : L₁.relIndex L₂ ≠ 0 := by
    intro h
    rw [h] at hR
    simp at hR
    exact hx0 (abs_eq_zero.1 (by exact_mod_cast hR.symm))
  let ι₂ : (Fin s → ℤ) → L₂ := fun y => ⟨fun a => (y a : ℚ), matrix_linear_mem_lem_1096 y⟩
  let Q := L₂ ⧸ L₁.addSubgroupOf L₂
  have : Finite Q := Nat.finite_of_card_ne_zero val_fld_5594
  refine ⟨Nat.card Q, fun y => Finite.equivFin Q (QuotientAddGroup.mk (ι₂ y)), ?_, ?_⟩
  · show ((L₁.relIndex L₂ : ℕ) : ℝ) ≤ Real.exp V
    rw [← Real.log_le_iff_le_exp (Nat.cast_pos.2 (Nat.pos_of_ne_zero val_fld_5594)), hR, Real.log_inv,
      ← (log_prime_abs_eq_lem hx0).2]
    have h_step_hyp_44132 : x = ∑ I : Fin s → Φ, (∏ k, (P k (I k) : ℚ)) * mvpolyPolyMvpolyDef ν I := by
      rw [hx, ← sum_prod_eq_of_matrix_det_lem ν P]
      congr 1
      ext a k
      show b k a = _
      rw [← hP k]
      simp [Finset.sum_apply]
    let S := Finset.univ.filter fun I : Fin s → Φ => mvpolyPolyMvpolyDef ν I ≠ 0
    have hS : S.Nonempty := by
      by_contra coeff_ne_zero_of_val_lem
      rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at coeff_ne_zero_of_val_lem
      apply hx0
      rw [h_step_hyp_44132]
      exact Finset.sum_eq_zero fun I _ => by rw [not_not.1 (coeff_ne_zero_of_val_lem (Finset.mem_univ I)), mul_zero]
    choose sumProdDef_16 h_step_hyp_32396 h_step_hyp_28140 using fun q : Nat.Primes => S.exists_max_image
        (fun I => padicNorm (q : ℕ) (mvpolyPolyMvpolyDef ν I)) hS
    have h_step_hyp_7740 : ∀ q, mvpolyPolyMvpolyDef ν (sumProdDef_16 q) ≠ 0 := fun q => (Finset.mem_filter.1 (h_step_hyp_32396 q)).2
    have matrix_linear_exists_lem_288 : ∀ q : Nat.Primes,
        Real.log (WittSubspaceNs430.padicNormAbsPrimeDef (some q) x) ≤ Real.log (WittSubspaceNs430.padicNormAbsPrimeDef (some q) (mvpolyPolyMvpolyDef ν
            (sumProdDef_16 q))) := by
      intro q
      have := Fact.mk q.2
      rw [padic_norm_prime_iff_lem, padic_norm_prime_iff_lem]
      have hle : padicNorm (q : ℕ) x ≤ padicNorm (q : ℕ) (mvpolyPolyMvpolyDef ν (sumProdDef_16 q)) := by
        rw [h_step_hyp_44132]
        refine padicNorm.sum_le' (fun I _ => ?_) (padicNorm.nonneg _)
        rw [padicNorm.mul]
        have ha : padicNorm (q : ℕ) (∏ k, (P k (I k) : ℚ)) ≤ 1 := by
          rw [← Int.cast_prod]
          exact padicNorm.of_int _
        have hb' : padicNorm (q : ℕ) (mvpolyPolyMvpolyDef ν I) ≤ padicNorm (q : ℕ) (mvpolyPolyMvpolyDef ν (sumProdDef_16 q)) := by
          by_cases hI : mvpolyPolyMvpolyDef ν I = 0
          · rw [hI, padicNorm.zero]
            exact padicNorm.nonneg _
          · exact h_step_hyp_28140 q I (Finset.mem_filter.2 ⟨Finset.mem_univ _, hI⟩)
        calc _ ≤ 1 * padicNorm (q : ℕ) (mvpolyPolyMvpolyDef ν (sumProdDef_16 q)) :=
              mul_le_mul ha hb' (padicNorm.nonneg _) zero_le_one
          _ = _ := one_mul _
      have hpos : 0 < padicNorm (q : ℕ) x :=
        lt_of_le_of_ne (padicNorm.nonneg _) fun h => hx0
            (padicNorm.zero_of_padicNorm_eq_zero h.symm)
      exact Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hle)
    have h_sum_hyp_234 : (Function.support fun q : Nat.Primes => Real.log
        (WittSubspaceNs430.padicNormAbsPrimeDef (some q) (mvpolyPolyMvpolyDef ν (sumProdDef_16 q)))).Finite := by
      refine (S.finite_toSet.biUnion fun I hI
          => (log_prime_abs_eq_lem (Finset.mem_filter.1 hI).2).1).subset ?_
      intro q hq
      exact Set.mem_iUnion₂.2 ⟨sumProdDef_16 q, h_step_hyp_32396 q, hq⟩
    calc _ ≤ ∑ᶠ q : Nat.Primes, Real.log (WittSubspaceNs430.padicNormAbsPrimeDef (some q) (mvpolyPolyMvpolyDef ν (sumProdDef_16 q))) :=
          finsum_le_finsum (log_prime_abs_eq_lem hx0).1 h_sum_hyp_234 matrix_linear_exists_lem_288
      _ ≤ V := h2 sumProdDef_16 h_step_hyp_7740
  · intro y y' h_step_hyp_19990 φ
    have hq := (Finite.equivFin Q).injective h_step_hyp_19990
    rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf] at hq
    obtain ⟨t, ht⟩ := hL₁ _ hq φ
    have key : ((-(ι₂ y) + ι₂ y' : L₂) : Fin s → ℚ) = -fun a => ((y a - y' a : ℤ) : ℚ) := by
      ext a
      simp [ι₂]
      ring
    rw [key, neg_dotProduct] at ht
    exact ⟨-t, by rw [← neg_neg ((fun a => ((y a - y' a : ℤ) : ℚ)) ⬝ᵥ ν φ), ht]; push_cast; ring⟩

end ExplicitBounds.CountingFieldsBounds
