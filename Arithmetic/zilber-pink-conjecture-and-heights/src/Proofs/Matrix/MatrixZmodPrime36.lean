module
public import Proofs.Measure.MeasurePolyZmodEq6
import Proofs.Matrix.MatrixDetZmodEq23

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
  have aux_sym_6589 : ∀ v ∈ N, w v = z (γ⁻¹ • v) := by
    intro v aux_sym_6589
    rw [← hN] at aux_sym_6589
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 aux_sym_6589
    rw [inv_smul_smul, h u hu]
  have e := aux_eq_lem_11481 p N z s γ
  rw [hN] at e
  rw [aux_eq_lem_14450 p N w s (γ • s), aux_eq_lem_12947 p N w _ _ aux_sym_6589, e]

variable {z w : OnePoint K → M.F}

theorem aux_eq_lem_6521 (h₀ : w (1 : K) = z (0 : K)) (h₁ : w (0 : K) = z (1 : K)) (h : w ∞ = z ∞) (s : OnePoint K) :
    aux_sym_2804 (aux_sym_10283 p (aux_sym_5246 K) w s) = aux_sym_2804 (aux_sym_10283 p (aux_sym_5246 K) z s) := by
  obtain ⟨γ, h0, h1, hi⟩ : ∃ γ : GL (Fin 2) K, γ • ((0 : K) : OnePoint K) = ((1 : K) : OnePoint K) ∧
      γ • ((1 : K) : OnePoint K) = ((0 : K) : OnePoint K) ∧ γ • (∞ : OnePoint K) = ∞ :=
    ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero !![-1, 1; 0, 1] (by simp [Matrix.det_fin_two]),
      by simp [OnePoint.smul_some_eq_ite], by simp [OnePoint.smul_some_eq_ite],
      by simp [OnePoint.smul_infty_eq_ite]⟩
  refine eq_of_finset_lem_84 γ ?_ ?_ s
  · simp only [aux_sym_5246, Finset.image_insert, Finset.image_singleton, h0, h1, hi]
    exact Finset.insert_comm _ _ _
  · intro v aux_sym_6589
    simp only [aux_sym_5246, Finset.mem_insert, Finset.mem_singleton] at aux_sym_6589
    rcases aux_sym_6589 with rfl | rfl | rfl <;> simp only [h0, h1, hi, h₀, h₁, h]

theorem aux_eq_lem_8797 (h₀ : w (0 : K) = z (0 : K)) (h₁ : w ∞ = z (1 : K)) (h : w (1 : K) = z ∞) (s : OnePoint K) :
    aux_sym_2804 (aux_sym_10283 p (aux_sym_5246 K) w s) = aux_sym_2804 (aux_sym_10283 p (aux_sym_5246 K) z s) := by
  obtain ⟨γ, h0, h1, hi⟩ : ∃ γ : GL (Fin 2) K, γ • ((0 : K) : OnePoint K) = ((0 : K) : OnePoint K) ∧
      γ • ((1 : K) : OnePoint K) = ∞ ∧ γ • (∞ : OnePoint K) = ((1 : K) : OnePoint K) :=
    ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, 0; 1, -1] (by simp [Matrix.det_fin_two]),
      by simp [OnePoint.smul_some_eq_ite], by simp [OnePoint.smul_some_eq_ite],
      by simp [OnePoint.smul_infty_eq_ite]⟩
  refine eq_of_finset_lem_84 γ ?_ ?_ s
  · ext v
    simp only [aux_sym_5246, Finset.image_insert, Finset.image_singleton, h0, h1, hi, Finset.mem_insert,
      Finset.mem_singleton]
    tauto
  · intro v aux_sym_6589
    simp only [aux_sym_5246, Finset.mem_insert, Finset.mem_singleton] at aux_sym_6589
    rcases aux_sym_6589 with rfl | rfl | rfl <;> simp only [h0, h1, hi, h₀, h₁, h]
end h_step_42693

section Two
variable [Algebra (ZMod 2) K]

omit [Infinite K] in
theorem zmod_eq_lem_103 : aux_sym_138 2 ((0 : ZMod 2) : OnePoint (ZMod 2)) = ((0 : K) : OnePoint K) ∧
    aux_sym_138 2 ((1 : ZMod 2) : OnePoint (ZMod 2)) = ((1 : K) : OnePoint K) ∧ aux_sym_138 (K := K) 2 ∞ = ∞ := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [aux_sym_138]

omit [Infinite K] in
theorem aux_eq_lem_4320 : zmodFinsetDef_31 2 K = aux_sym_5246 K := by
  obtain ⟨e0, e1, aux_sym_1143⟩ := zmod_eq_lem_103 (K := K)
  ext v
  simp only [zmodFinsetDef_31, aux_sym_5246, Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨t, rfl⟩
    induction t using OnePoint.rec with
    | infty => exact Or.inr (Or.inr aux_sym_1143)
    | coe a =>
      obtain rfl | rfl : a = 0 ∨ a = 1 := by revert a; decide
      exacts [Or.inl e0, Or.inr (Or.inl e1)]
  · rintro (rfl | rfl | rfl)
    exacts [⟨_, e0⟩, ⟨_, e1⟩, ⟨_, aux_sym_1143⟩]

variable [CharP K 2] [PerfectRing K 2]

theorem eq_of_zmod_lem_194 {y : OnePoint (ZMod 2) → M.F} {w : OnePoint K → M.F} (h₀ : w (0 : K) = y (0 : ZMod 2))
    (h₁ : w (1 : K) = y (1 : ZMod 2)) (h : w ∞ = y ∞) (s : OnePoint K) :
    aux_sym_10283 2 (zmodFinsetDef_31 2 K) (zmodDef_95 2 y) s = aux_sym_10283 2 (aux_sym_5246 K) w s := by
  obtain ⟨e0, e1, aux_sym_1143⟩ := zmod_eq_lem_103 (K := K)
  rw [aux_eq_lem_4320]
  refine aux_eq_lem_12947 2 _ _ _ s fun v aux_sym_6589 => ?_
  simp only [aux_sym_5246, Finset.mem_insert, Finset.mem_singleton] at aux_sym_6589
  rcases aux_sym_6589 with rfl | rfl | rfl
  exacts [by rw [h₀, ← e0, eq_of_zmod_lem_214], by rw [h₁, ← e1, eq_of_zmod_lem_214], by rw [h, ← aux_sym_1143, eq_of_zmod_lem_214]]

theorem eq_of_zmod_lem_259 (z : OnePoint (ZMod 2) → ZMod 2 → M.F) (j : OnePoint (ZMod 2)) (s : OnePoint K) :
    aux_sym_10283 2 (zmodFinsetDef_31 2 K) (zmodDef_238 0 z j) s = z j 0 ⊞₂ z j 1 := by
  obtain ⟨e0, e1, aux_sym_1143⟩ := zmod_eq_lem_103 (K := K)
  have aux_sym_5829 (t : OnePoint (ZMod 2)) : zmodDef_238 (K := K) 0 z j (aux_sym_138 2 t) = t.elim 0 (z j) := eq_of_zmod_lem_214 _ t
  have aux_sym_3145 : ((0 : K) : OnePoint K) ≠ ((1 : K) : OnePoint K) := by simp
  rw [aux_eq_lem_4320, eq_of_finset_lem_73 2 _ s (N := {((0 : K) : OnePoint K), ((1 : K) : OnePoint K)}), aux_eq_lem_6162 2 _ s aux_sym_3145,
    ← e0, ← e1, aux_sym_5829, aux_sym_5829]
  · rfl
  · intro v
    simp only [aux_sym_5246, Finset.mem_insert, Finset.mem_singleton]
    tauto
  · intro v aux_sym_6589 hv'
    simp only [aux_sym_5246, Finset.mem_insert, Finset.mem_singleton] at aux_sym_6589 hv'
    obtain rfl : v = ∞ := by tauto
    rw [← aux_sym_1143, aux_sym_5829]
    rfl

theorem zmod_sum_le_lem_8 (T : M.F → M.F → M.F → M.F)
    (hT : ∀ x y u, ∃ w : OnePoint K → M.F, w (0 : K) = x ∧ w (1 : K) = y ∧ w ∞ = u ∧ T x y u = aux_sym_10283 2 (aux_sym_5246 K) w ∞)
    (z : OnePoint (ZMod 2) → ZMod 2 → M.F) :
    ∑ j, aux_sym_2804 (z j 0 ⊞₂ z j 1) ^ 2 + ∑ a, ∑ b, aux_sym_2804 (T (z (0 : ZMod 2) a) (z (1 : ZMod 2) (a + b)) (z ∞ b)) ^ 2 -
        2 * ∑ j, ∑ a, aux_sym_2804 (z j a) ^ 2 ≤
      aux_sym_2804 (T (z (0 : ZMod 2) 0 ⊞₂ z (0 : ZMod 2) 1) (z (1 : ZMod 2) 0 ⊞₂ z (1 : ZMod 2) 1) (z ∞ 0 ⊞₂ z ∞ 1)) ^ 2 := by
  have key (y : OnePoint (ZMod 2) → M.F) :
      aux_sym_10283 2 (zmodFinsetDef_31 2 K) (zmodDef_95 2 y) ∞ = T (y (0 : ZMod 2)) (y (1 : ZMod 2)) (y ∞) := by
    obtain ⟨w, h0, h1, hi, hw⟩ := hT (y (0 : ZMod 2)) (y (1 : ZMod 2)) (y ∞)
    rw [hw, eq_of_zmod_lem_194 h0 h1 hi]
  obtain ⟨c, hc, hc'⟩ : ∃ c : AuxNs66 M, c.z = 0 ∧ c.z' = 0 := ⟨⟨0, 0, 0, aux_sym_4274 0, AuxNs2652.aux_sym_256⟩, rfl, rfl⟩
  have hp := aux_sym_3472 0 c z ∞
  simp only [hc, hc', aux_sym_10020.eq_zero_of_nnreal_lem] at hp
  have star (j : OnePoint (ZMod 2)) : (aux_sym_48 2 (zmodFinsetDef_31 2 K) (zmodDef_238 0 z j)).auxDef_6872 0 ∞ c = z j 0 ⊞₂ z j 1 := by
    rw [AuxNs4528.aux_lem_27911 (hz := hc), aux_eq_lem_14502, eq_of_zmod_lem_259]
  simp only [star, aux_eq_lem_12179 _ _ _ ∞, eq_of_zmod_lem_259, aux_sym_4274, aux_eq_zero_lem_2150] at hp
  rw [key] at hp
  have off (a b : ZMod 2) : aux_sym_2804 (aux_sym_10283 2 (zmodFinsetDef_31 2 K) (zmodDef_60 z a b) ∞) =
      aux_sym_2804 (T (z (0 : ZMod 2) a) (z (1 : ZMod 2) (a + b)) (z ∞ b)) := by
    rw [zmodDef_60, key]
    simp
  simp only [off] at hp
  simpa using hp
end Two

end AuxNs968
end aux_sym_4249.aux_sym_1256
