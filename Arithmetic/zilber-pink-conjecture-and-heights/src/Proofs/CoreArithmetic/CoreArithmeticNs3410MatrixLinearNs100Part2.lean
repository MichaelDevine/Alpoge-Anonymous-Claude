module

public import Proofs.CombinatoricsGraph.CoreArithmeticNs3410CombinatoricsGraphNs1100Part2

@[expose] public section

noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs3410

open Algebra

variable {M : Type*} [AddCommMonoid M]

def MatrixLinearNs100 (q : M → ℝ) (a b : M) (c : ℝ) : Prop := ∀ u, q (a + u) ≤ q (b + u) + c

variable {q : M → ℝ} {a b a' b' : M} {c c' : ℝ}

theorem MatrixLinearNs100.core_arithmetic_eq_lem_114 (q : M → ℝ) (a : M) : MatrixLinearNs100 q a a 0 := fun u => by rw [add_zero]

theorem MatrixLinearNs100.add (h : MatrixLinearNs100 q a b c) (h' : MatrixLinearNs100 q a' b' c') :
    MatrixLinearNs100 q (a + a') (b + b') (c + c') := fun u => by
  have := h (a' + u)
  have := h' (b + u)
  abel_nf at *
  linarith

theorem MatrixLinearNs100.core_arithmetic_prop_lem_10 (h : MatrixLinearNs100 q a b c) (z : M) : MatrixLinearNs100 q (z + a) (z + b) c := fun u => by
  have := h (z + u)
  abel_nf at *
  linarith

theorem core_arithmetic_iff_lem_1042 :
    GrothendieckAddGroup.of a = GrothendieckAddGroup.of b ↔ ∃ z, z + a = z + b :=
  (AddLocalization.addMonoidOf ⊤).eq_iff_exists.trans
    ⟨fun ⟨z, h⟩ => ⟨z, h⟩, fun ⟨z, h⟩ => ⟨⟨z, trivial⟩, h⟩⟩

theorem core_arithmetic_exists_lem_872 (ξ : GrothendieckAddGroup M) :
    ∃ a b, ξ + GrothendieckAddGroup.of b = GrothendieckAddGroup.of a := by
  obtain ⟨x, hx⟩ := (AddLocalization.addMonoidOf ⊤).surj ξ
  exact ⟨x.1, x.2, hx⟩

theorem core_arithmetic_le_lem_5142 (h_le_hyp_15274 : ∀ a, 2 * q a ≤ q (a + a)) {w : M} {r : ℝ}
    (hw : ∀ u, q u + r ≤ q (w + u)) (h : MatrixLinearNs100 q (a + w) w c) : q a ≤ c := by
  have hn (n : ℕ) : q (w + n • a) ≤ q w + n * c := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [succ_nsmul', add_left_comm, ← add_assoc]
      push_cast
      linarith [h (n • a)]
  have hk (k : ℕ) : 2 ^ k * q a ≤ q (2 ^ k • a) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, pow_succ, mul_two, mul_two, add_nsmul]
      linarith [h_le_hyp_15274 (2 ^ k • a)]
  by_contra! hlt
  obtain ⟨k, hk'⟩ := pow_unbounded_of_one_lt ((q w - r) / (q a - c)) one_lt_two
  rw [div_lt_iff₀ (sub_pos.2 hlt)] at hk'
  have := hn (2 ^ k)
  push_cast at this
  linarith [hw (2 ^ k • a), hk k]

theorem core_arithmetic_le_lem_2054 (hsub : ∀ a b, q (a + b) ≤ q a + q b)
    (h_le_hyp_15274 : ∀ a, 2 * q a ≤ q (a + a)) (polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ b, ∃ r, ∀ u, q u + r ≤ q (b + u)) :
    ∃ p : GrothendieckAddGroup M → ℝ, CombinatoricsGraphNs1100 p ∧
      (∀ a b c, MatrixLinearNs100 q a b c → p (GrothendieckAddGroup.of a - GrothendieckAddGroup.of b) ≤ c) ∧
      ∀ a, q a ≤ p (GrothendieckAddGroup.of a) := by
  obtain ⟨S, hS⟩ : ∃ S : GrothendieckAddGroup M → Set ℝ, ∀ ξ c, c ∈ S ξ ↔
      ∃ a b, ξ + GrothendieckAddGroup.of b = GrothendieckAddGroup.of a ∧ MatrixLinearNs100 q a b c :=
    ⟨fun ξ c => ∃ a b, ξ + GrothendieckAddGroup.of b = GrothendieckAddGroup.of a ∧ MatrixLinearNs100 q a b c,
      fun _ _ => Iff.rfl⟩
  have coeff_ne_zero_of_val_lem (ξ) : (S ξ).Nonempty := by
    obtain ⟨a, b, hab⟩ := core_arithmetic_exists_lem_872 ξ
    obtain ⟨r, hr⟩ := polynomial_rings_le_of_mvpoly_poly_lem_152 b
    exact ⟨q a - r, (hS _ _).2 ⟨a, b, hab, fun u => by linarith [hsub a u, hr u]⟩⟩
  have matrix_linear_le_lem_250 {ξ η c c'} (hc : c ∈ S ξ) (hc' : c' ∈ S η) : c + c' ∈ S (ξ + η) := by
    obtain ⟨a, b, hab, h⟩ := (hS _ _).1 hc
    obtain ⟨a', b', hab', h'⟩ := (hS _ _).1 hc'
    exact (hS _ _).2 ⟨_, _, by rw [map_add, map_add, ← hab, ← hab']; abel, h.add h'⟩
  have hbdd (ξ) : BddBelow (S ξ) := by
    obtain ⟨c', hc'⟩ := coeff_ne_zero_of_val_lem (-ξ)
    refine ⟨-c', fun c hc => ?_⟩
    have := matrix_linear_le_lem_250 hc hc'
    rw [add_neg_cancel, hS] at this
    obtain ⟨a, b, hab, h⟩ := this
    rw [zero_add, eq_comm, core_arithmetic_iff_lem_1042] at hab
    obtain ⟨z, hz⟩ := hab
    have := h.core_arithmetic_prop_lem_10 z 0
    rw [hz] at this
    linarith
  refine ⟨fun ξ => sInf (S ξ), fun ξ η => ?_,
    fun a b c h => csInf_le (hbdd _) ((hS _ _).2 ⟨a, b, sub_add_cancel _ _, h⟩),
    fun a => le_csInf (coeff_ne_zero_of_val_lem _) fun c hc => ?_⟩
  · exact sub_le_iff_le_add.1 (le_csInf (coeff_ne_zero_of_val_lem ξ) fun c hc => sub_le_comm.1
      (le_csInf (coeff_ne_zero_of_val_lem η) fun c' hc' => sub_le_iff_le_add'.2 (csInf_le (hbdd _) (matrix_linear_le_lem_250 hc hc'))))
  · obtain ⟨a', b, hab, h⟩ := (hS _ _).1 hc
    obtain ⟨z, hz⟩ := core_arithmetic_iff_lem_1042.1 ((map_add _ _ _).trans hab)
    obtain ⟨r, hr⟩ := polynomial_rings_le_of_mvpoly_poly_lem_152 (z + b)
    refine core_arithmetic_le_lem_5142 h_le_hyp_15274 hr fun u => ?_
    have := h.core_arithmetic_prop_lem_10 z u
    rw [← hz] at this
    abel_nf at this ⊢
    linarith

def artin_galois_exists_of_submodule_lem (X : AddSubmonoid (M × ℝ)) (q : M → ℝ) (a : M) : ℝ := ⨅ x : X, (q (a + x.1.1) - x.1.2)

section artin_galois_exists_of_submodule_lem
variable {X : AddSubmonoid (M × ℝ)}
  (hb : ∀ a, BddBelow (Set.range fun x : X => q (a + x.1.1) - x.1.2))
include hb

theorem core_arithmetic_le_lem_2888 (a : M) {x : M × ℝ} (hx : x ∈ X) : artin_galois_exists_of_submodule_lem X q a ≤ q (a + x.1) - x.2 :=
  ciInf_le (hb a) ⟨x, hx⟩

theorem MatrixLinearNs100.artin_galois_exists_of_submodule_lem (h : MatrixLinearNs100 q a b c) : MatrixLinearNs100 (artin_galois_exists_of_submodule_lem X q) a b c := fun u =>
  sub_le_iff_le_add.1 (le_ciInf fun x => by
    have := h (u + x.1.1)
    simp only [← add_assoc] at this
    linarith [core_arithmetic_le_lem_2888 hb (a + u) x.2])

theorem core_arithmetic_le_lem_1200 (hsub : ∀ a b, q (a + b) ≤ q a + q b) (a b : M) :
    artin_galois_exists_of_submodule_lem X q (a + b) ≤ artin_galois_exists_of_submodule_lem X q a + artin_galois_exists_of_submodule_lem X q b :=
  sub_le_iff_le_add.1 (le_ciInf fun x => sub_le_comm.1 (le_ciInf fun y => by
    have h1 := core_arithmetic_le_lem_2888 hb (a + b) (add_mem x.2 y.2)
    have := hsub (a + x.1.1) (b + y.1.1)
    rw [add_add_add_comm] at this
    simp only [Prod.fst_add, Prod.snd_add] at h1
    linarith))

theorem core_arithmetic_le_lem_4926 (hsub : ∀ a b, q (a + b) ≤ q a + q b) (h_le_hyp_15274 : ∀ a, 2 * q a ≤ q (a + a))
    (hX : ∀ x ∈ X, q x.1 ≤ x.2) (a : M) : 2 * artin_galois_exists_of_submodule_lem X q a ≤ artin_galois_exists_of_submodule_lem X q (a + a) :=
  le_ciInf fun x => by
    have := h_le_hyp_15274 (a + x.1.1)
    rw [add_add_add_comm, ← add_assoc] at this
    linarith [hsub (a + a + x.1.1) x.1.1, hX _ x.2, core_arithmetic_le_lem_2888 hb a x.2]

theorem core_arithmetic_le_lem_3162 {x : M × ℝ} (hx : x ∈ X) (u : M) : artin_galois_exists_of_submodule_lem X q u + x.2 ≤ artin_galois_exists_of_submodule_lem X q (x.1 + u) :=
  le_ciInf fun y => by
    have := core_arithmetic_le_lem_2888 hb u (add_mem hx y.2)
    simp only [Prod.fst_add, Prod.snd_add, ← add_assoc] at this
    rw [add_comm u] at this
    linarith

end artin_galois_exists_of_submodule_lem

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs3410
