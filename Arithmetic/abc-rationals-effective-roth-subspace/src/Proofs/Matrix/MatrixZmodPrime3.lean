module

public import Proofs.Measure.MeasurePolyZmodEq3
import Proofs.Matrix.MatrixDetZmodEq5

@[expose] public section

open scoped NNReal BigOperators OnePoint
noncomputable section
namespace aux_sym_4249.aux_sym_1256
namespace AuxNs968
open aux_sym_10020 aux_sym_10033 Classical
variable {K : Type} [Field K] [Infinite K] {M : aux_sym_3844.{0} K}

abbrev aux_sym_5246 (K : Type) [Field K] : Finset (OnePoint K) := {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), ∞}

section h_step_42693
variable {p : ℕ} [Fact p.Prime] [CharP K p] [PerfectRing K p]

theorem eq_of_finset_lem_84 (γ : GL (Fin 2) K) {N : Finset (OnePoint K)} (hN : N.image (γ • ·) = N)
    {z w : OnePoint K → M.F} (h : ∀ v ∈ N, w (γ • v) = z v) (s : OnePoint K) :
    aux_sym_2804 (aux_sym_10283 p N w s) = aux_sym_2804 (aux_sym_10283 p N z s) := by
  rw [← aux_eq_lem_11481 p N z s γ, aux_eq_lem_14450 p N w s (γ • s), hN]
  refine congrArg aux_sym_2804 (aux_eq_lem_12947 p N _ _ _ fun v aux_sym_6589 => ?_)
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 (hN.symm ▸ aux_sym_6589)
  rw [inv_smul_smul, h u hu]

variable {z w : OnePoint K → M.F}

theorem aux_eq_lem_6521 (h₀ : w (1 : K) = z (0 : K)) (h₁ : w (0 : K) = z (1 : K)) (h : w ∞ = z ∞) (s : OnePoint K) :
    aux_sym_2804 (aux_sym_10283 p (aux_sym_5246 K) w s) = aux_sym_2804 (aux_sym_10283 p (aux_sym_5246 K) z s) := by
  let γ : GL (Fin 2) K := Matrix.GeneralLinearGroup.mkOfDetNeZero !![-1, 1; 0, 1] (by simp)
  have e₀ : γ • ((0 : K) : OnePoint K) = (1 : K) := by simp [γ, OnePoint.smul_some_eq_ite]
  have e₁ : γ • ((1 : K) : OnePoint K) = (0 : K) := by simp [γ, OnePoint.smul_some_eq_ite]
  have e : γ • (∞ : OnePoint K) = ∞ := by simp [γ, OnePoint.smul_infty_eq_ite]
  refine eq_of_finset_lem_84 γ ?_ ?_ s
  · simp only [Finset.image_insert, Finset.image_singleton, e₀, e₁, e]
    exact Finset.insert_comm ..
  · simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq, e₀, e₁, e, h₀, h₁, h, and_self]

theorem aux_eq_lem_8797 (h₀ : w (0 : K) = z (0 : K)) (h₁ : w ∞ = z (1 : K)) (h : w (1 : K) = z ∞) (s : OnePoint K) :
    aux_sym_2804 (aux_sym_10283 p (aux_sym_5246 K) w s) = aux_sym_2804 (aux_sym_10283 p (aux_sym_5246 K) z s) := by
  let γ : GL (Fin 2) K := Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, 0; 1, -1] (by simp)
  have e₀ : γ • ((0 : K) : OnePoint K) = (0 : K) := by simp [γ, OnePoint.smul_some_eq_ite]
  have e₁ : γ • ((1 : K) : OnePoint K) = ∞ := by simp [γ, OnePoint.smul_some_eq_ite]
  have e : γ • (∞ : OnePoint K) = (1 : K) := by simp [γ, OnePoint.smul_infty_eq_ite]
  refine eq_of_finset_lem_84 γ ?_ ?_ s
  · simp only [Finset.image_insert, Finset.image_singleton, e₀, e₁, e]
    rw [Finset.pair_comm]
  · simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq, e₀, e₁, e, h₀, h₁, h, and_self]
end h_step_42693

section Two
variable [Algebra (ZMod 2) K]

omit [Infinite K] in
theorem zmod_eq_lem_103 : aux_sym_138 2 ((0 : ZMod 2) : OnePoint (ZMod 2)) = ((0 : K) : OnePoint K) ∧
    aux_sym_138 2 ((1 : ZMod 2) : OnePoint (ZMod 2)) = ((1 : K) : OnePoint K) ∧ aux_sym_138 (K := K) 2 ∞ = ∞ :=
  ⟨congrArg _ (map_zero _), congrArg _ (map_one _), rfl⟩

omit [Infinite K] in
theorem aux_eq_lem_4320 : zmodFinsetDef_31 2 K = aux_sym_5246 K := by
  have univ : (Finset.univ : Finset (OnePoint (ZMod 2))) =
      {((0 : ZMod 2) : OnePoint _), ((1 : ZMod 2) : OnePoint _), ∞} := by
    have two : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    ext t
    cases t with
    | infty => simp
    | coe a => simpa using two a
  rw [zmodFinsetDef_31, univ, Finset.map_insert, Finset.map_insert, Finset.map_singleton, zmod_eq_lem_103.1, zmod_eq_lem_103.2.1, zmod_eq_lem_103.2.2]

variable [CharP K 2] [PerfectRing K 2]

theorem eq_of_zmod_lem_194 {y : OnePoint (ZMod 2) → M.F} {w : OnePoint K → M.F} (h₀ : w (0 : K) = y (0 : ZMod 2))
    (h₁ : w (1 : K) = y (1 : ZMod 2)) (h : w ∞ = y ∞) (s : OnePoint K) :
    aux_sym_10283 2 (zmodFinsetDef_31 2 K) (zmodDef_95 2 y) s = aux_sym_10283 2 (aux_sym_5246 K) w s := by
  rw [aux_eq_lem_4320]
  refine aux_eq_lem_12947 2 _ _ _ s ?_
  simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq, h₀, h₁, h]
  exact ⟨zmod_eq_lem_103 (K := K).1 ▸ eq_of_zmod_lem_214 y _, zmod_eq_lem_103 (K := K).2.1 ▸ eq_of_zmod_lem_214 y _, eq_of_zmod_lem_214 y ∞⟩

theorem eq_of_zmod_lem_259 (z : OnePoint (ZMod 2) → ZMod 2 → M.F) (j : OnePoint (ZMod 2)) (s : OnePoint K) :
    aux_sym_10283 2 (zmodFinsetDef_31 2 K) (zmodDef_238 0 z j) s = z j 0 ⊞₂ z j 1 := by
  have ne : ((0 : K) : OnePoint K) ≠ (1 : K) := by simp
  rw [zmodDef_238, eq_of_zmod_lem_194 (w := fun v => v.elim 0 fun a => if a = 0 then z j 0 else z j 1) (by simp) (by simp) rfl,
    eq_of_finset_lem_73 2 _ s (N := {((0 : K) : OnePoint K), ((1 : K) : OnePoint K)}) (by simp [Finset.subset_iff])
      (by simp), aux_eq_lem_6162 2 _ s ne]
  simp

theorem zmod_sum_le_lem_8 (T : M.F → M.F → M.F → M.F)
    (hT : ∀ x y u, ∃ w : OnePoint K → M.F, w (0 : K) = x ∧ w (1 : K) = y ∧ w ∞ = u ∧ T x y u = aux_sym_10283 2 (aux_sym_5246 K) w ∞)
    (z : OnePoint (ZMod 2) → ZMod 2 → M.F) :
    ∑ j, aux_sym_2804 (z j 0 ⊞₂ z j 1) ^ 2 + ∑ a, ∑ b, aux_sym_2804 (T (z (0 : ZMod 2) a) (z (1 : ZMod 2) (a + b)) (z ∞ b)) ^ 2 -
        2 * ∑ j, ∑ a, aux_sym_2804 (z j a) ^ 2 ≤
      aux_sym_2804 (T (z (0 : ZMod 2) 0 ⊞₂ z (0 : ZMod 2) 1) (z (1 : ZMod 2) 0 ⊞₂ z (1 : ZMod 2) 1) (z ∞ 0 ⊞₂ z ∞ 1)) ^ 2 := by
  have three : ∀ y : OnePoint (ZMod 2) → M.F,
      aux_sym_10283 2 (zmodFinsetDef_31 2 K) (zmodDef_95 2 y) ∞ = T (y (0 : ZMod 2)) (y (1 : ZMod 2)) (y ∞) := fun y => by
    obtain ⟨w, h₀, h₁, h, e⟩ := hT (y (0 : ZMod 2)) (y (1 : ZMod 2)) (y ∞)
    rw [e, eq_of_zmod_lem_194 h₀ h₁ h]
  let c : AuxNs66 M := ⟨0, 0, 0, aux_sym_4274 0, AuxNs2652.aux_sym_256⟩
  have count := aux_sym_3472 (p := 2) 0 c z ∞
  simp only [c, aux_sym_10020.eq_zero_of_nnreal_lem, aux_sym_4274, aux_eq_zero_lem_2150, AuxNs4528.aux_lem_27911 _ _ _ c rfl, aux_eq_lem_14502, aux_eq_lem_12179 2 _ _ ∞, eq_of_zmod_lem_259,
    zmodDef_60, three] at count
  simpa using count
end Two

end AuxNs968
end aux_sym_4249.aux_sym_1256
