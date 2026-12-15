import Proofs.ArtinGalois.ArtinGaloisNs790JacobianConvexMeasureCone
import Proofs.AbelianHeights.ArtinGaloisNs2322UltraNormLe964
import Proofs.CoreArithmetic.CoreArithmeticNs3146NormLe662

namespace ArtinGaloisNs790.SchemesCurvesNs456

open Filter ArtinGaloisNs2322 Algebra.TensorProduct
open scoped TensorProduct

def CoreArithmeticNs3750 (Φ : ∀ (p : ℕ) [Fact p.Prime], (AlgebraicNumbers →+* PadicAlgCl p) → Prop) : Prop :=
  ∀ᶠ m in atTop, ∀ (p : ℕ) [Fact p.Prime], m < p → ∀ e, Φ p e

variable {Φ Ψ : ∀ (p : ℕ) [Fact p.Prime], (AlgebraicNumbers →+* PadicAlgCl p) → Prop}

theorem CoreArithmeticNs3750.mono (h : CoreArithmeticNs3750 Φ) (k : ∀ p [Fact p.Prime] e, Φ p e → Ψ p e) : CoreArithmeticNs3750 Ψ :=
  Eventually.mono h fun _ h p _ hp e => k p e (h p hp e)

theorem CoreArithmeticNs3750.core_arithmetic_eq_lem_264 (h : CoreArithmeticNs3750 Φ) (k : CoreArithmeticNs3750 Ψ) : CoreArithmeticNs3750 fun p _ e => Φ p e ∧ Ψ p e :=
  (Eventually.and h k).mono fun _ h p _ hp e => ⟨h.1 p hp e, h.2 p hp e⟩

theorem CoreArithmeticNs3750.convexMeasureDef_16 (k : ∀ p [Fact p.Prime] e, Ψ p e) : CoreArithmeticNs3750 Ψ := .of_forall fun _ p _ _ e => k p e

theorem CoreArithmeticNs3750.all {J : Type} [Finite J] {Φ : J → ∀ (p : ℕ) [Fact p.Prime], (AlgebraicNumbers →+* PadicAlgCl p) → Prop}
    (h : ∀ j, CoreArithmeticNs3750 (Φ j)) : CoreArithmeticNs3750 fun p _ e => ∀ j, Φ j p e :=
  (eventually_all.2 h).mono fun _ h p _ hp e j => h j p hp e

variable {M : AlgClosureLoc10} [NumberField M]

theorem prime_norm_le_lem_18 (z : M) : CoreArithmeticNs3750 fun _ _ e => ‖e (algebraMap M AlgebraicNumbers z)‖ ≤ 1 :=
  (CoreArithmeticNs3146.norm_le_of_prime_lem_94 z).mono fun _ h p _ hp e => h p hp (e.comp (algebraMap M AlgebraicNumbers))

variable {R : Type} [CommRing R] [Algebra M R] {n : ℕ} (x : Fin n → R)

structure CoreArithmeticNs3040 {p : ℕ} [Fact p.Prime] (e : AlgebraicNumbers →+* PadicAlgCl p) (r : ℝ) (w w' : R →ₐ[M] AlgebraicNumbers) :
    Prop where
  left : ∀ l, ‖e (w (x l))‖ ≤ 1
  right : ∀ l, ‖e (w' (x l))‖ ≤ 1
  sub : ∀ l, ‖e (w (x l)) - e (w' (x l))‖ ≤ r

section
variable {x} {p : ℕ} [Fact p.Prime] {e : AlgebraicNumbers →+* PadicAlgCl p} {r : ℝ} {w w' w'' : R →ₐ[M] AlgebraicNumbers}

omit [NumberField M] in
theorem CoreArithmeticNs3040.symm (h : CoreArithmeticNs3040 x e r w w') : CoreArithmeticNs3040 x e r w' w :=
  ⟨h.right, h.left, fun l => (norm_sub_rev _ _).trans_le (h.sub l)⟩

omit [NumberField M] in
theorem CoreArithmeticNs3040.trans (h : CoreArithmeticNs3040 x e r w w') (k : CoreArithmeticNs3040 x e r w' w'') : CoreArithmeticNs3040 x e r w w'' :=
  ⟨h.left, k.right, fun l => by simpa using log_le_lem_14 (h.sub l) (k.sub l)⟩

omit [NumberField M] in
theorem CoreArithmeticNs3040.core_arithmetic_eq_lem_114 (h : CoreArithmeticNs3040 x e r w w') (hr : 0 ≤ r) : CoreArithmeticNs3040 x e r w w :=
  ⟨h.left, h.left, fun l => by simpa using hr⟩

theorem mul_le' {a b : PadicAlgCl p} {s t : ℝ} (h : ‖a‖ ≤ s) (k : ‖b‖ ≤ t) : ‖a * b‖ ≤ s * t :=
  (norm_mul _ _).trans_le (mul_le_mul h k (norm_nonneg _) ((norm_nonneg _).trans h))

theorem combinatorics_graph_le_lem_3074 {a a' b b' : PadicAlgCl p} (h1 : ‖a‖ ≤ 1) (h2 : ‖b'‖ ≤ 1) (h3 : ‖a - a'‖ ≤ r)
    (h4 : ‖b - b'‖ ≤ r) : ‖a * b - a' * b'‖ ≤ r := by
  rw [show a * b - a' * b' = a * (b - b') + (a - a') * b' by ring]
  exact log_le_lem_14 (by simpa using mul_le' h1 h4) (by simpa using mul_le' h3 h2)

end

theorem IsSumZmodLePred8 (hx : Algebra.adjoin M (Set.range x) = ⊤) (a : R) : CoreArithmeticNs3750 fun _ _ e =>
    ∀ r, 0 ≤ r → ∀ w w' : R →ₐ[M] AlgebraicNumbers, CoreArithmeticNs3040 x e r w w' →
      ‖e (w a)‖ ≤ 1 ∧ ‖e (w a) - e (w' a)‖ ≤ r := by
  have ha : a ∈ Algebra.adjoin M (Set.range x) := hx ▸ trivial
  induction ha using Algebra.adjoin_induction with
  | mem _ h =>
    obtain ⟨l, rfl⟩ := h
    exact .convexMeasureDef_16 fun _ _ _ _ _ _ _ h => ⟨h.left l, h.sub l⟩
  | algebraMap c =>
    exact (prime_norm_le_lem_18 c).mono fun _ _ _ h r hr w w' _ => by simpa [hr] using h
  | add a b _ _ ha hb =>
    refine (ha.core_arithmetic_eq_lem_264 hb).mono fun _ _ _ h r hr w w' k => ?_
    simp only [map_add]
    exact ⟨log_le_lem_14 (h.1 r hr w w' k).1 (h.2 r hr w w' k).1, by
      rw [add_sub_add_comm]
      exact log_le_lem_14 (h.1 r hr w w' k).2 (h.2 r hr w w' k).2⟩
  | mul a b _ _ ha hb =>
    refine (ha.core_arithmetic_eq_lem_264 hb).mono fun _ _ _ h r hr w w' k => ?_
    simp only [map_mul]
    exact ⟨by simpa using mul_le' (h.1 r hr w w' k).1 (h.2 r hr w w' k).1,
      combinatorics_graph_le_lem_3074 (h.1 r hr w w' k).1 (h.2 r hr w' w k.symm).1 (h.1 r hr w w' k).2
        (h.2 r hr w w' k).2⟩

theorem norm_le_lem_1112 (hx : Algebra.adjoin M (Set.range x) = ⊤) (s : R ⊗[M] R) : CoreArithmeticNs3750 fun _ _ e =>
    ∀ r, 0 ≤ r → ∀ u u' w w' : R →ₐ[M] AlgebraicNumbers, CoreArithmeticNs3040 x e r u u' → CoreArithmeticNs3040 x e r w w' →
      ‖e (productMap u w s)‖ ≤ 1 ∧ ‖e (productMap u w s) - e (productMap u' w' s)‖ ≤ r ∧
      ‖e (productMap u w s) - e (productMap u' w s) -
        (e (productMap u w' s) - e (productMap u' w' s))‖ ≤ r * r := by
  induction s using TensorProduct.induction_on with
  | zero => exact .convexMeasureDef_16 fun _ _ _ r hr _ _ _ _ _ _ => by simp [hr, mul_nonneg]
  | tmul a b =>
    refine ((IsSumZmodLePred8 x hx a).core_arithmetic_eq_lem_264 (IsSumZmodLePred8 x hx b)).mono fun _ _ e h r hr u u' w w' k k' => ?_
    simp only [productMap_apply_tmul, map_mul]
    refine ⟨by simpa using mul_le' (h.1 r hr _ _ k).1 (h.2 r hr _ _ k').1,
      combinatorics_graph_le_lem_3074 (h.1 r hr _ _ k).1 (h.2 r hr _ _ k'.symm).1 (h.1 r hr _ _ k).2
        (h.2 r hr _ _ k').2, ?_⟩
    convert mul_le' (h.1 r hr _ _ k).2 (h.2 r hr _ _ k').2 using 2
    ring
  | add a b ha hb =>
    refine (ha.core_arithmetic_eq_lem_264 hb).mono fun _ _ _ h r hr u u' w w' k k' => ?_
    obtain ⟨a1, a2, a3⟩ := h.1 r hr _ _ _ _ k k'
    obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := h.2 r hr _ _ _ _ k k'
    simp only [map_add]
    refine ⟨log_le_lem_14 a1 mvpoly_poly_eq_lem_1986, ?_, ?_⟩
    · convert log_le_lem_14 a2 polynomial_rings_eq_lem_4406 using 2
      ring
    · convert log_le_lem_14 a3 polynomial_rings_eq_lem_3516 using 2
      ring

end ArtinGaloisNs790.SchemesCurvesNs456
