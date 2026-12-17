import Proofs.Matrix.MatrixDetTrace39
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix72
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [aux_sym_4729.aux_sym_10314.Sc]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6529.AuxStruct26
open Matrix Finset Pointwise
variable {m a b : ℕ} {T : ℝ} {x y : M m ℝ}
section
variable (h : 2 ≤ T)
include h
end
theorem aux_sym_3918 (m : ℕ) : aux_sym_4729.aux_sym_10314.aux_sym_2678 (aux_sym_4729.aux_sym_10314.aux_sym_10453 m) (aux_sym_4729.aux_sym_10314.aux_sym_326 3) aux_sym_4729.aux_sym_10314.aux_sym_10453 fun c => ∀ (s : Set (M m ℝ)) (π : M m ℝ →ₐ[ℝ] M m ℝ) (T : ℝ), 2 ≤ T → 1 ∈ s → (∀ x, (π x).trace = x.trace) →
    (∀ x ∈ s, x ∈ aux_sym_833.range ∧ aux_sym_5701 T 1 (π x)) → (∀ x ∈ Algebra.adjoin ℝ s, (∀ y ∈ Algebra.adjoin ℝ s, (x * y).trace = 0) → x = 0) →
    ∃ N w w' Δ, aux_sym_7815 (N := N) (Algebra.adjoin ℝ s) (Submodule.span ℤ s ^ (m * m + 1)) π T c w w' Δ := by
  obtain ⟨k, hk⟩ : ∃ k, k = (1 + m) * (m * m + 1) := ⟨_, rfl⟩
  try have h_step_33965 := aux_sym_4729.aux_sym_10314.aux_sym_6738.eq hk
  obtain ⟨l, hl⟩ : ∃ l, l = (m * m).factorial + (k + k + m + m) * (m * m) := ⟨_, rfl⟩
  try have h_step_33965 := aux_sym_4729.aux_sym_10314.aux_sym_6738.eq hl
  refine ⟨l + k + m * m, fun s π T h o tr b nd => ?_⟩
  have aux_sym_1403 : Monotone fun j => Submodule.span ℝ (s ^ j) := fun i j l => Submodule.span_mono (Set.pow_subset_pow_right o l)
  have fr : ∀ V : Submodule ℝ (M m ℝ), Module.finrank ℝ V ≤ m * m := fun V => V.finrank_le.trans_eq (by simp [Module.finrank_matrix])
  have wd : ∀ j, ∀ x ∈ s ^ j, x ∈ Algebra.adjoin ℝ s ∧ x ∈ aux_sym_833.range ∧ aux_sym_5701 T ((1 + m) * j) (π x) := fun j => by
    induction j with
    | zero =>
      rintro _ rfl
      exact ⟨one_mem _, one_mem _, fun i j => by rw [map_one, one_apply]; split_ifs <;> simp⟩
    | succ j ih =>
      rintro _ ⟨x, u, y, v, rfl⟩
      exact ⟨mul_mem (ih x u).1 (Algebra.subset_adjoin v), mul_mem (ih x u).2.1 (b y v).1,
        map_mul π x y ▸ ((ih x u).2.2.mul h (b y v).2).mono h (by grind)⟩
  have top : ∀ x ∈ Algebra.adjoin ℝ s, x ∈ Submodule.span ℝ (s ^ (m * m + 1)) := by
    obtain ⟨j, l, e⟩ : ∃ j < m * m + 1, Submodule.span ℝ (s ^ j) = Submodule.span ℝ (s ^ (j + 1)) := by
      by_contra! n
      have : ∀ j ≤ m * m + 1, j ≤ Module.finrank ℝ (Submodule.span ℝ (s ^ j)) := fun j => j.rec (fun _ => Nat.zero_le _)
        fun j ih l => (ih (by omega)).trans_lt (Submodule.finrank_lt_finrank_of_lt ((aux_sym_1403 j.le_succ).lt_of_ne (n j l)))
      exact absurd ((this _ le_rfl).trans (fr _)) (by omega)
    refine fun x u => aux_sym_1403 l.le ((Algebra.adjoin_eq_span ℝ s).le.trans (Submodule.span_le.2 fun x u => ?_) u)
    induction u using Submonoid.closure_induction_right with
    | one => exact aux_sym_1403 j.zero_le (Submodule.subset_span rfl)
    | mul_right x _ y v ih =>
      refine e.ge ?_
      rw [pow_succ, ← Submodule.span_mul_span]
      exact Submodule.mul_mem_mul ih (Submodule.subset_span v)
  obtain ⟨w, aux_sym_3055, aux_sym_2416, aux_sym_9490⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ (s ^ (m * m + 1))
  have aux_sym_10678 := fr (Submodule.span ℝ (s ^ (m * m + 1)))
  rw [← aux_sym_2416] at top
  clear aux_sym_2416
  generalize Module.finrank ℝ (Submodule.span ℝ (s ^ (m * m + 1))) = N at w aux_sym_3055 aux_sym_9490 aux_sym_10678 top
  choose W hW using fun i => (wd _ _ (aux_sym_3055 i)).2.1
  obtain ⟨G, hG⟩ : ∃ G : M N ℤ, ∀ i j, (w i * w j).trace = aux_sym_833 G i j :=
    ⟨of fun i j => (W i * W j).trace, fun i j => by rw [← hW, ← hW, ← map_mul, trace_eq_lem_80]; rfl⟩
  have aux_sym_4960 : (aux_sym_833 G)ᵀ = aux_sym_833 G := Matrix.ext fun i j => by rw [transpose_apply, ← hG, ← hG, trace_mul_comm]
  have aux_sym_8407 : ∀ i, aux_sym_5701 T k (π (w i)) := fun i => hk ▸ (wd _ _ (aux_sym_3055 i)).2.2
  have aux_sym_6691 : aux_sym_5701 T (k + k + m + m) (aux_sym_833 G) := fun i j => by
    rw [← hG, ← tr, map_mul]
    exact aux_sym_1767 h fun p => (aux_sym_8407 i).mul h (aux_sym_8407 j) p p
  have aux_sym_5404 : ∀ x : M N ℝ, aux_sym_5701 T (k + k + m + m) x → |x.det| ≤ T ^ l := fun x u =>
    (u.det h).trans (aux_sym_5684 h (hl ▸ add_le_add (Nat.factorial_le aux_sym_10678) (Nat.mul_le_mul_left _ aux_sym_10678)))
  have d : (G.det : ℝ) = (aux_sym_833 G).det := (Int.castRingHom ℝ).map_det G
  have ad : ∀ i j, (G.adjugate i j : ℝ) = (aux_sym_833 G).adjugate i j := congrFun₂ ((Int.castRingHom ℝ).map_adjugate G)
  have t1 : ∀ (c : Fin N → ℝ) j, ((∑ i, c i • w i) * w j).trace = (c ᵥ* aux_sym_833 G) j := fun c j => by
    simp [sum_mul, hG, vecMul, dotProduct]
  have t2 : ∀ (x : M m ℝ) i, (x * ∑ j, G.adjugate i j • w j).trace = ((aux_sym_833 G).adjugate *ᵥ fun j => (x * w j).trace) i := fun x i => by
    simp only [mul_sum, mul_smul_comm, trace_sum, trace_smul, zsmul_eq_mul (_ : ℝ), ad]
    rfl
  have aux_sym_4542 : ∀ i, w i ∈ Submodule.span ℤ s ^ (m * m + 1) := fun i => Submodule.span_pow (R := ℤ) s _ ▸ Submodule.subset_span (aux_sym_3055 i)
  refine ⟨N, w, fun i => ∑ j, G.adjugate i j • w j, G.det, ⟨by omega, fun z => ?_, d ▸ (aux_sym_5404 _ aux_sym_6691).trans (aux_sym_5684 h (by omega))⟩,
    fun i => ⟨aux_sym_4542 i, sum_mem fun j _ => Submodule.smul_mem _ _ (aux_sym_4542 j), (aux_sym_8407 i).mono h (by omega), ?_, ?_⟩, fun x u => ?_⟩
  · obtain ⟨c, c0, e⟩ := exists_vecMul_eq_zero_iff.2 (d.symm.trans (Int.cast_eq_zero.2 z))
    refine c0 (funext (Fintype.linearIndependent_iff.1 aux_sym_9490 c (nd _ (sum_mem fun i _ => Subalgebra.smul_mem _ (wd _ _ (aux_sym_3055 i)).1 _)
      fun y u => ?_)))
    obtain ⟨c', rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 (top y u)
    simp [mul_sum, t1, e]
  · rw [map_sum]
    refine (aux_sym_5701.aux_sym_39 (a := l + k) h fun j p q => ?_).mono h (by omega)
    rw [map_zsmul, Matrix.smul_apply, zsmul_eq_mul, ad, adjugate_apply]
    refine aux_le_lem_7401 h (aux_sym_5404 _ fun u v => ?_) (aux_sym_8407 j p q)
    rw [updateRow_apply, Pi.single_apply]
    split_ifs
    exacts [abs_one.trans_le (one_le_pow₀ (one_le_two.trans h)), abs_zero.trans_le (by positivity), aux_sym_6691 u v]
  · simp only [t2, hG, d]
    exact (congrFun₂ ((congrArg _ aux_sym_4960).trans (adjugate_mul _)) i i).trans (by simp)
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 (top x u)
  simp only [t2, t1]
  simp only [← Int.cast_smul_eq_zsmul ℝ, d, ad, smul_sum, smul_smul]
  refine ⟨sum_congr rfl fun i _ => ?_, Eq.trans (sum_congr rfl fun i _ => ?_) sum_comm⟩
  · rw [show (fun j => (c ᵥ* aux_sym_833 G) j) = aux_sym_833 G *ᵥ c by rw [← vecMul_transpose, aux_sym_4960], mulVec_mulVec, adjugate_mul]
    simp [smul_mulVec]
  · rw [← sum_smul]
    exact congrArg (· • w i) ((congrFun (vecMul_vecMul c (aux_sym_833 G) (aux_sym_833 G).adjugate) i).trans (by simp [mul_adjugate, vecMul_smul])).symm
end aux_sym_6671.aux_sym_6529.AuxStruct26
