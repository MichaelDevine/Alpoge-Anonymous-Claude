import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace98
import Proofs.Prime.PrimeLogFinsetEqZero2

section

noncomputable section
open Matrix

namespace aux_sym_4781.aux_sym_2335
open aux_sym_5167 aux_sym_5167.V aux_sym_5167.V.AuxNs5038
namespace AuxNs5916

variable {s : ℕ} {Φ : Type} [Fintype Φ]

theorem aux_lem_1010 (q : Nat.Primes) (r : ℚ) : AuxNs2616.aux_sym_5179 (some q) r = (padicNorm (q : ℕ) r :
    ℝ) := rfl

theorem aux_mem_lem_1092 (z : Fin s → ℤ) :
    (fun a => (z a : ℚ)) ∈ AddSubgroup.closure (Set.range (Pi.basisFun ℚ (Fin s))) := by
  have h : (fun a => (z a : ℚ)) = ∑ a, z a • Pi.basisFun ℚ (Fin s) a := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  rw [h]
  exact AddSubgroup.sum_mem _ fun a _ => AddSubgroup.zsmul_mem _
      (AddSubgroup.subset_closure (Set.mem_range_self a)) _

theorem log_sum_eq_lem_17 {x : ℚ} (hx : x ≠ 0) :
    (Function.support fun q : Nat.Primes => Real.log (AuxNs2616.aux_sym_5179 (some q) x)).Finite ∧
      ∑ᶠ q : Nat.Primes, Real.log (AuxNs2616.aux_sym_5179 (some q) x) = - Real.log |(x : ℝ)| := by
  obtain ⟨hfin, hsum, -⟩ := AuxNs2616.aux_sym_66.aux_sym_2113.2.2 x hx
  have hf : (Function.support
      fun q : Nat.Primes => Real.log (AuxNs2616.aux_sym_5179 (some q) x)).Finite :=
    Set.Finite.preimage (Option.some_injective _).injOn hfin
  refine ⟨hf, ?_⟩
  rw [finsum_option (f := fun w => Real.log (AuxNs2616.aux_sym_5179 w x)) hf] at hsum
  have h0 : AuxNs2616.aux_sym_5179 none x = |(x : ℝ)| := rfl
  rw [h0] at hsum
  linarith

theorem det_sum_lem_5 [DecidableEq Φ] (ν : Φ → Fin s → ℚ) (P : Fin s → Φ → ℤ) :
    (Matrix.of fun a k => ∑ φ, (P k φ : ℚ) * ν φ a).det =
      ∑ I : Fin s → Φ, (∏ k, (P k (I k) : ℚ)) * aux_sym_14 ν I := by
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
  unfold aux_sym_14
  rw [← Matrix.det_transpose]
  rfl

end aux_sym_4781.aux_sym_2335.AuxNs5916

namespace aux_sym_4781.aux_sym_2335
open aux_sym_5167 aux_sym_5167.V aux_sym_5167.V.AuxNs5038
open aux_sym_4781.aux_sym_2335.AuxNs5916

theorem aux_lem_15356 : AuxNs5916 := by
  classical
  intro s Φ _ ν V h1 h2
  set M : Submodule ℤ (Fin s → ℚ) := Submodule.span ℤ (Set.range ν) with hM
  have hν : ∀ φ, ν φ ∈ M := fun φ => Submodule.subset_span ⟨φ, rfl⟩
  have h_step_6662 : M.IsLattice ℚ := by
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
  let h_step_29746 := Module.Free.chooseBasis ℤ M
  let bQ := h_step_29746.extendOfIsLattice ℚ
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ M) = s := by
    have h := Module.finrank_eq_card_basis bQ
    simpa using h.symm
  let e := Fintype.equivFinOfCardEq hcard
  let b : Fin s → Fin s → ℚ := fun k => (h_step_29746 (e.symm k) : Fin s → ℚ)
  have hb : ∀ k, b k ∈ M := fun k => (h_step_29746 (e.symm k)).2
  have h_step_40667 : ∀ m (hm : m ∈ M) a', ∑ k,
      ((h_step_29746.repr ⟨m, hm⟩ (e.symm k) : ℤ) : ℚ) * b k a' = m a' := by
    intro m hm a'
    have h := congrArg (fun y : M => (y : Fin s → ℚ) a') (h_step_29746.sum_repr ⟨m, hm⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, zsmul_eq_mul] at h
    rw [← h]
    exact Equiv.sum_comp e.symm (fun i => ((h_step_29746.repr ⟨m, hm⟩ i : ℤ) : ℚ) * (h_step_29746 i : Fin s → ℚ) a')
  let c : Fin s → Fin s → ℤ := fun a k => h_step_29746.repr ⟨Pi.single a 1, h1 a⟩ (e.symm k)
  let r : Φ → Fin s → ℤ := fun φ k => h_step_29746.repr ⟨ν φ, hν φ⟩ (e.symm k)
  choose P hP using fun k => (Submodule.mem_span_range_iff_exists_fun ℤ).1 (hb k)
  let aux_sym_1872 : Matrix (Fin s) (Fin s) ℚ := Matrix.of fun a k => b k a
  let aux_sym_5078 : Matrix (Fin s) (Fin s) ℚ := Matrix.of fun a k => (c a k : ℚ)
  have h_step_30259 : aux_sym_5078 * aux_sym_1872ᵀ = 1 := by
    ext a a'
    have h := h_step_40667 _ (h1 a) a'
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, aux_sym_1872, aux_sym_5078, c,
        Matrix.one_apply]
    rw [h, Pi.single_apply]
    by_cases ha : a = a'
    · subst ha; simp
    · simp [ha, Ne.symm ha]
  have hBc : aux_sym_1872ᵀ * aux_sym_5078 = 1 := mul_eq_one_comm.1 h_step_30259
  have hentry : ∀ k j, ∑ a, b k a * (c a j : ℚ) = if k = j then 1 else 0 := by
    intro k j
    have h := congrFun (congrFun hBc k) j
    simpa [Matrix.mul_apply, Matrix.one_apply, aux_sym_1872, aux_sym_5078] using h
  have aux_sym_6395 : aux_sym_5078.det * aux_sym_1872.det = 1 := by
    have h := congrArg Matrix.det h_step_30259
    rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
  set x := aux_sym_1872.det with hx
  have hx0 : x ≠ 0 := fun h => by rw [h, mul_zero] at aux_sym_6395; exact zero_ne_one aux_sym_6395
  have hgen : ∀ j φ, (fun a => (c a j : ℚ)) ⬝ᵥ ν φ = r φ j := by
    intro j φ
    have h_step_35533 : ∀ a, ∑ k, (r φ k : ℚ) * b k a = ν φ a := h_step_40667 _ (hν φ)
    calc (fun a => (c a j : ℚ)) ⬝ᵥ ν φ = ∑ a, (c a j : ℚ) * ∑ k, (r φ k : ℚ) * b k a := by
          simp only [dotProduct, h_step_35533]
      _ = ∑ k, (r φ k : ℚ) * ∑ a, b k a * (c a j : ℚ) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ => by ring
      _ = r φ j := by simp [hentry]
  have hli : LinearIndependent ℚ fun j => aux_sym_5078ᵀ j :=
    Matrix.linearIndependent_rows_of_det_ne_zero
        (by rw [Matrix.det_transpose]; exact left_ne_zero_of_mul_eq_one aux_sym_6395)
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
    exact aux_mem_lem_1092 fun a => c a j
  have hidx := AddSubgroup.relIndex_eq_abs_det L₁ L₂ H b₁ (Pi.basisFun ℚ (Fin s)) rfl rfl
  have hdb : (Pi.basisFun ℚ (Fin s)).det b₁ = aux_sym_5078.det := by
    rw [Pi.basisFun_det_apply, ← Matrix.det_transpose aux_sym_5078]
    congr 1
    ext j a
    simp [hb₁, aux_sym_5078]
  rw [hdb, eq_inv_of_mul_eq_one_left aux_sym_6395] at hidx
  have hR : ((L₁.relIndex L₂ : ℕ) : ℝ) = |(x : ℝ)|⁻¹ := by
    have h := congrArg (fun t : ℚ => (t : ℝ)) hidx
    push_cast at h
    rw [h, abs_inv]
  have aux_sym_9176 : L₁.relIndex L₂ ≠ 0 := by
    intro h
    rw [h] at hR
    simp at hR
    exact hx0 (abs_eq_zero.1 (by exact_mod_cast hR.symm))
  let ι₂ : (Fin s → ℤ) → L₂ := fun y => ⟨fun a => (y a : ℚ), aux_mem_lem_1092 y⟩
  let Q := L₂ ⧸ L₁.addSubgroupOf L₂
  have : Finite Q := Nat.finite_of_card_ne_zero aux_sym_9176
  refine ⟨Nat.card Q, fun y => Finite.equivFin Q (QuotientAddGroup.mk (ι₂ y)), ?_, ?_⟩
  · show ((L₁.relIndex L₂ : ℕ) : ℝ) ≤ Real.exp V
    rw [← Real.log_le_iff_le_exp (Nat.cast_pos.2 (Nat.pos_of_ne_zero aux_sym_9176)), hR, Real.log_inv,
      ← (log_sum_eq_lem_17 hx0).2]
    have h_step_38987 : x = ∑ I : Fin s → Φ, (∏ k, (P k (I k) : ℚ)) * aux_sym_14 ν I := by
      rw [hx, ← det_sum_lem_5 ν P]
      congr 1
      ext a k
      show b k a = _
      rw [← hP k]
      simp [Finset.sum_apply]
    let S := Finset.univ.filter fun I : Fin s → Φ => aux_sym_14 ν I ≠ 0
    have hS : S.Nonempty := by
      by_contra aux_sym_8036
      rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at aux_sym_8036
      apply hx0
      rw [h_step_38987]
      exact Finset.sum_eq_zero fun I _ => by rw [not_not.1 (aux_sym_8036 (Finset.mem_univ I)), mul_zero]
    choose aux_sym_9084 h_step_28556 h_step_24881 using fun q : Nat.Primes => S.exists_max_image
        (fun I => padicNorm (q : ℕ) (aux_sym_14 ν I)) hS
    have h_step_6806 : ∀ q, aux_sym_14 ν (aux_sym_9084 q) ≠ 0 := fun q => (Finset.mem_filter.1 (h_step_28556 q)).2
    have aux_sym_2202 : ∀ q : Nat.Primes,
        Real.log (AuxNs2616.aux_sym_5179 (some q) x) ≤ Real.log (AuxNs2616.aux_sym_5179 (some q) (aux_sym_14 ν
            (aux_sym_9084 q))) := by
      intro q
      have := Fact.mk q.2
      rw [aux_lem_1010, aux_lem_1010]
      have hle : padicNorm (q : ℕ) x ≤ padicNorm (q : ℕ) (aux_sym_14 ν (aux_sym_9084 q)) := by
        rw [h_step_38987]
        refine padicNorm.sum_le' (fun I _ => ?_) (padicNorm.nonneg _)
        rw [padicNorm.mul]
        have ha : padicNorm (q : ℕ) (∏ k, (P k (I k) : ℚ)) ≤ 1 := by
          rw [← Int.cast_prod]
          exact padicNorm.of_int _
        have hb' : padicNorm (q : ℕ) (aux_sym_14 ν I) ≤ padicNorm (q : ℕ) (aux_sym_14 ν (aux_sym_9084 q)) := by
          by_cases hI : aux_sym_14 ν I = 0
          · rw [hI, padicNorm.zero]
            exact padicNorm.nonneg _
          · exact h_step_24881 q I (Finset.mem_filter.2 ⟨Finset.mem_univ _, hI⟩)
        calc _ ≤ 1 * padicNorm (q : ℕ) (aux_sym_14 ν (aux_sym_9084 q)) :=
              mul_le_mul ha hb' (padicNorm.nonneg _) zero_le_one
          _ = _ := one_mul _
      have hpos : 0 < padicNorm (q : ℕ) x :=
        lt_of_le_of_ne (padicNorm.nonneg _) fun h => hx0
            (padicNorm.zero_of_padicNorm_eq_zero h.symm)
      exact Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hle)
    have h_step_37835 : (Function.support fun q : Nat.Primes => Real.log
        (AuxNs2616.aux_sym_5179 (some q) (aux_sym_14 ν (aux_sym_9084 q)))).Finite := by
      refine (S.finite_toSet.biUnion fun I hI
          => (log_sum_eq_lem_17 (Finset.mem_filter.1 hI).2).1).subset ?_
      intro q hq
      exact Set.mem_iUnion₂.2 ⟨aux_sym_9084 q, h_step_28556 q, hq⟩
    calc _ ≤ ∑ᶠ q : Nat.Primes, Real.log (AuxNs2616.aux_sym_5179 (some q) (aux_sym_14 ν (aux_sym_9084 q))) :=
          finsum_le_finsum (log_sum_eq_lem_17 hx0).1 h_step_37835 aux_sym_2202
      _ ≤ V := h2 aux_sym_9084 h_step_6806
  · intro y y' h_step_17688 φ
    have hq := (Finite.equivFin Q).injective h_step_17688
    rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf] at hq
    obtain ⟨t, ht⟩ := hL₁ _ hq φ
    have key : ((-(ι₂ y) + ι₂ y' : L₂) : Fin s → ℚ) = -fun a => ((y a - y' a : ℤ) : ℚ) := by
      ext a
      simp [ι₂]
      ring
    rw [key, neg_dotProduct] at ht
    exact ⟨-t, by rw [← neg_neg ((fun a => ((y a - y' a : ℤ) : ℚ)) ⬝ᵥ ν φ), ht]; push_cast; ring⟩

end aux_sym_4781.aux_sym_2335
