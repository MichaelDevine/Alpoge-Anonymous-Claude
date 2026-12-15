module

public import Proofs.CombinatoricsGraph.CoreArithmeticNs3410CombinatoricsGraphNs1100

@[expose] public section

noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs3410

open Algebra

variable {M : Type*} [AddCommMonoid M]

def MatrixLinearNs100 (q : M → ℝ) (a b : M) (c : ℝ) : Prop := ∀ u, q (a + u) ≤ q (b + u) + c

variable {q : M → ℝ} {a b a' b' : M} {c c' : ℝ}

theorem MatrixLinearNs100.core_arithmetic_eq_lem_114 (q : M → ℝ) (a : M) : MatrixLinearNs100 q a a 0 := fun u => by simp

theorem MatrixLinearNs100.add (h : MatrixLinearNs100 q a b c) (h' : MatrixLinearNs100 q a' b' c') : MatrixLinearNs100 q (a + a') (b + b') (c + c') := fun u => by
  have h₁ := h (a' + u)
  have h₂ := h' (b + u)
  rw [add_left_comm a', add_left_comm b'] at h₂
  rw [add_assoc, add_assoc]
  linarith

theorem MatrixLinearNs100.core_arithmetic_prop_lem_10 (h : MatrixLinearNs100 q a b c) (z : M) : MatrixLinearNs100 q (z + a) (z + b) c := by
  simpa using (MatrixLinearNs100.core_arithmetic_eq_lem_114 q z).add h

theorem core_arithmetic_iff_lem_1042 : GrothendieckAddGroup.of a = GrothendieckAddGroup.of b ↔ ∃ z, z + a = z + b :=
  ((AddLocalization.addMonoidOf (⊤ : AddSubmonoid M)).eq_iff_exists (x := a) (y := b)).trans (by simp)

theorem core_arithmetic_exists_lem_872 (ξ : GrothendieckAddGroup M) :
    ∃ a b, ξ + GrothendieckAddGroup.of b = GrothendieckAddGroup.of a := by
  obtain ⟨⟨a, b⟩, h⟩ := (AddLocalization.addMonoidOf (⊤ : AddSubmonoid M)).surj ξ
  exact ⟨a, b, h⟩

theorem core_arithmetic_le_lem_5142 (h_le_hyp_15274 : ∀ a, 2 * q a ≤ q (a + a)) {w : M} {r : ℝ} (hw : ∀ u, q u + r ≤ q (w + u))
    (h : MatrixLinearNs100 q (a + w) w c) : q a ≤ c := by
  have iter : ∀ n : ℕ, q (w + n • a) ≤ q w + n * c := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      have := h (n • a)
      rw [succ_nsmul', ← add_assoc, add_comm w a]
      push_cast
      linarith
  have pow : ∀ k : ℕ, 2 ^ k * q a ≤ q (2 ^ k • a) := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      have := h_le_hyp_15274 (2 ^ k • a)
      rw [pow_succ' 2 k, pow_succ' 2 k, mul_smul, two_smul]
      linarith
  by_contra hlt
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ((q w - r) / (q a - c)) (one_lt_two (α := ℝ))
  rw [div_lt_iff₀ (by linarith)] at hk
  have h₁ := iter (2 ^ k)
  push_cast at h₁
  linarith [pow k, hw (2 ^ k • a)]

theorem core_arithmetic_le_lem_2054 (hsub : ∀ a b, q (a + b) ≤ q a + q b) (h_le_hyp_15274 : ∀ a, 2 * q a ≤ q (a + a))
    (polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ b, ∃ r, ∀ u, q u + r ≤ q (b + u)) :
    ∃ p : GrothendieckAddGroup M → ℝ, CombinatoricsGraphNs1100 p ∧
      (∀ a b c, MatrixLinearNs100 q a b c → p (GrothendieckAddGroup.of a - GrothendieckAddGroup.of b) ≤ c) ∧
      ∀ a, q a ≤ p (GrothendieckAddGroup.of a) := by
  let S : GrothendieckAddGroup M → Set ℝ := fun ξ =>
    {c | ∃ a b, ξ + GrothendieckAddGroup.of b = GrothendieckAddGroup.of a ∧ MatrixLinearNs100 q a b c}
  have coeff_ne_zero_of_val_lem : ∀ ξ, (S ξ).Nonempty := fun ξ => by
    obtain ⟨a, b, h⟩ := core_arithmetic_exists_lem_872 ξ
    obtain ⟨r, hr⟩ := polynomial_rings_le_of_mvpoly_poly_lem_152 b
    exact ⟨q a - r, a, b, h, fun u => by linarith [hsub a u, hr u]⟩
  have matrix_linear_le_lem_250 : ∀ ξ η, ∀ c ∈ S ξ, ∀ c' ∈ S η, c + c' ∈ S (ξ + η) := by
    rintro ξ η c ⟨a, b, h, hr⟩ c' ⟨a', b', h', hr'⟩
    exact ⟨a + a', b + b', by rw [map_add, map_add, ← h, ← h', add_add_add_comm], hr.add hr'⟩
  have witt_subspace_eq_zero_lem_174 : ∀ c ∈ S 0, 0 ≤ c := by
    rintro c ⟨a, b, h, hr⟩
    obtain ⟨z, hz⟩ := core_arithmetic_iff_lem_1042.1 ((zero_add _).symm.trans h)
    have := hr.core_arithmetic_prop_lem_10 z 0
    rw [hz] at this
    linarith
  have hb : ∀ ξ, BddBelow (S ξ) := fun ξ => by
    obtain ⟨c', hc'⟩ := coeff_ne_zero_of_val_lem (-ξ)
    refine ⟨-c', fun c hc => ?_⟩
    have := matrix_linear_le_lem_250 _ _ c hc c' hc'
    rw [add_neg_cancel] at this
    linarith [witt_subspace_eq_zero_lem_174 _ this]
  refine ⟨fun ξ => sInf (S ξ), fun ξ η => ?_, fun a b c h => ?_, fun a => ?_⟩
  · have h : ∀ c ∈ S ξ, sInf (S (ξ + η)) - c ≤ sInf (S η) := fun c hc =>
      le_csInf (coeff_ne_zero_of_val_lem _) fun c' hc' => by linarith [csInf_le (hb _) (matrix_linear_le_lem_250 _ _ c hc c' hc')]
    have : sInf (S (ξ + η)) - sInf (S η) ≤ sInf (S ξ) := le_csInf (coeff_ne_zero_of_val_lem _) fun c hc => by linarith [h c hc]
    linarith
  · exact csInf_le (hb _) ⟨a, b, sub_add_cancel _ _, h⟩
  · refine le_csInf (coeff_ne_zero_of_val_lem _) ?_
    rintro c ⟨a', b, h, hr⟩
    rw [← map_add] at h
    obtain ⟨z, hz⟩ := core_arithmetic_iff_lem_1042.1 h
    obtain ⟨r, hw⟩ := polynomial_rings_le_of_mvpoly_poly_lem_152 (z + b)
    refine core_arithmetic_le_lem_5142 h_le_hyp_15274 hw ?_
    rw [add_left_comm, hz]
    exact hr.core_arithmetic_prop_lem_10 z

def artin_galois_exists_of_submodule_lem (X : AddSubmonoid (M × ℝ)) (q : M → ℝ) (a : M) : ℝ := ⨅ x : X, (q (a + x.1.1) - x.1.2)

section artin_galois_exists_of_submodule_lem
variable {X : AddSubmonoid (M × ℝ)} (hb : ∀ a, BddBelow (Set.range fun x : X => q (a + x.1.1) - x.1.2))
include hb

theorem core_arithmetic_le_lem_2888 (a : M) {x : M × ℝ} (hx : x ∈ X) : artin_galois_exists_of_submodule_lem X q a ≤ q (a + x.1) - x.2 :=
  ciInf_le (hb a) ⟨x, hx⟩

theorem MatrixLinearNs100.artin_galois_exists_of_submodule_lem (h : MatrixLinearNs100 q a b c) : MatrixLinearNs100 (artin_galois_exists_of_submodule_lem X q) a b c := fun u => by
  rw [← sub_le_iff_le_add]
  refine le_ciInf fun x => ?_
  have h₁ := core_arithmetic_le_lem_2888 hb (a + u) x.2
  have h₂ := h (u + x.1.1)
  rw [← add_assoc, ← add_assoc] at h₂
  linarith

theorem core_arithmetic_le_lem_1200 (hsub : ∀ a b, q (a + b) ≤ q a + q b) (a b : M) :
    artin_galois_exists_of_submodule_lem X q (a + b) ≤ artin_galois_exists_of_submodule_lem X q a + artin_galois_exists_of_submodule_lem X q b := by
  refine le_ciInf_add_ciInf fun x y => (core_arithmetic_le_lem_2888 hb _ (X.add_mem x.2 y.2)).trans ?_
  have := hsub (a + x.1.1) (b + y.1.1)
  rw [Prod.fst_add, Prod.snd_add, add_add_add_comm]
  linarith

theorem core_arithmetic_le_lem_4926 (hsub : ∀ a b, q (a + b) ≤ q a + q b) (h_le_hyp_15274 : ∀ a, 2 * q a ≤ q (a + a))
    (hX : ∀ x ∈ X, q x.1 ≤ x.2) (a : M) : 2 * artin_galois_exists_of_submodule_lem X q a ≤ artin_galois_exists_of_submodule_lem X q (a + a) := by
  refine le_ciInf fun x => ?_
  have h₁ := core_arithmetic_le_lem_2888 hb a x.2
  have h₂ := h_le_hyp_15274 (a + x.1.1)
  have h₃ := hsub (a + a + x.1.1) x.1.1
  rw [add_add_add_comm, ← add_assoc] at h₂
  linarith [hX _ x.2]

theorem core_arithmetic_le_lem_3162 {x : M × ℝ} (hx : x ∈ X) (u : M) : artin_galois_exists_of_submodule_lem X q u + x.2 ≤ artin_galois_exists_of_submodule_lem X q (x.1 + u) := by
  refine le_ciInf fun y => ?_
  have := core_arithmetic_le_lem_2888 hb u (X.add_mem hx y.2)
  rw [Prod.fst_add, Prod.snd_add, ← add_assoc, add_comm u] at this
  linarith

end artin_galois_exists_of_submodule_lem

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs3410
