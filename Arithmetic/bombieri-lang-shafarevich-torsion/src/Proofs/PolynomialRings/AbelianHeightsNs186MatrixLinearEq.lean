import Proofs.PolynomialRings.WittSubspaceNs904PolynomialRingsPred14
import Proofs.PolynomialRings.WittSubspaceNs894PolynomialRingsMem
import Proofs.ArtinGalois.ArtinGaloisHomogeneousNsHomogeneousMatrixLinearEq

noncomputable section

open MvPolynomial Arithmetic2.V Arithmetic2.V.SchemeSetting NumberField Module Height

namespace Arithmetic2.WittSubspaceNs904.AbelianHeightsNs186

open Arithmetic2.WittSubspaceNs904.WittSubspaceNs894

section IsArtinGaloisIffPred50

variable {K F E : Type} [Field K] [Field F] [Field E]

theorem matrix_linear_eq_zero_lem_688 (z : CoreArithmeticNs62 K F) : z.val 0 = 0 := by
  rw [polynomial_rings_eq_lem_4206 z (zero_mem _)]
  exact map_zero z.φ

theorem val_neg' (z : CoreArithmeticNs62 K F) {a : K} (ha : a ∈ z.A) : z.val (-a) = -z.val a := by
  rw [eq_neg_iff_add_eq_zero, ← artin_galois_mem_lem_22 z (neg_mem ha) ha, neg_add_cancel, matrix_linear_eq_zero_lem_688]

def polynomialRingsDef_822 (π : CoreArithmeticNs62 F E) (s : CoreArithmeticNs62 K F) : Subring K where
  carrier := {a | a ∈ s.A ∧ s.val a ∈ π.A}
  mul_mem' {a b} ha hb := ⟨mul_mem ha.1 hb.1, by rw [artin_galois_mem_lem_24 s ha.1 hb.1]; exact mul_mem ha.2 hb.2⟩
  one_mem' := ⟨one_mem _, by rw [tensor_liouville_eq_zero_lem_2]; exact one_mem _⟩
  add_mem' {a b} ha hb := ⟨add_mem ha.1 hb.1, by rw [artin_galois_mem_lem_22 s ha.1 hb.1]; exact add_mem ha.2 hb.2⟩
  zero_mem' := ⟨zero_mem _, by rw [matrix_linear_eq_zero_lem_688]; exact zero_mem _⟩
  neg_mem' {a} ha := ⟨neg_mem ha.1, by rw [val_neg' s ha.1]; exact neg_mem ha.2⟩

def comp (π : CoreArithmeticNs62 F E) (s : CoreArithmeticNs62 K F) : CoreArithmeticNs62 K E where
  A := polynomialRingsDef_822 π s
  φ := { toFun := fun a => π.val (s.val a)
         map_one' := by simp only [OneMemClass.coe_one, tensor_liouville_eq_zero_lem_2]
         map_mul' := fun a b => by
           simp only [MulMemClass.coe_mul]
           rw [artin_galois_mem_lem_24 s a.2.1 b.2.1, artin_galois_mem_lem_24 π a.2.2 b.2.2]
         map_zero' := by simp only [ZeroMemClass.coe_zero, matrix_linear_eq_zero_lem_688]
         map_add' := fun a b => by
           simp only [AddMemClass.coe_add]
           rw [artin_galois_mem_lem_22 s a.2.1 b.2.1, artin_galois_mem_lem_22 π a.2.2 b.2.2] }


theorem polynomial_rings_eq_zero_lem_168 (z : CoreArithmeticNs62 K F) {a : K} (ha : a ∉ z.A) : z.val a = 0 := by
  simp [CoreArithmeticNs62.val, ha]

theorem polynomial_rings_iff_lem_426 (z : CoreArithmeticNs62 K F) (n : ℤ) : z.val (n : K) = n := by
  rw [polynomial_rings_eq_lem_4206 z (intCast_mem _ n)]
  exact map_intCast z.φ n

theorem polynomial_rings_iff_lem_332 {π : CoreArithmeticNs62 F E} {s : CoreArithmeticNs62 K F} {a : K} : a ∈ (comp π s).A ↔ a ∈ s.A ∧ s.val a ∈ π.A := Iff.rfl

theorem polynomial_rings_mem_lem_616 (π : CoreArithmeticNs62 F E) (s : CoreArithmeticNs62 K F) (a : K) : (comp π s).val a = π.val (s.val a) := by
  by_cases ha : a ∈ s.A
  · by_cases hb : s.val a ∈ π.A
    · rw [polynomial_rings_eq_lem_4206 (comp π s) (polynomial_rings_iff_lem_332.2 ⟨ha, hb⟩)]
      rfl
    · rw [polynomial_rings_eq_zero_lem_168 (comp π s) (fun h => hb (polynomial_rings_iff_lem_332.1 h).2), polynomial_rings_eq_zero_lem_168 π hb]
  · rw [polynomial_rings_eq_zero_lem_168 (comp π s) (fun h => ha (polynomial_rings_iff_lem_332.1 h).1), polynomial_rings_eq_zero_lem_168 s ha, matrix_linear_eq_zero_lem_688]

theorem polynomial_rings_eq_zero_lem_102 {π : CoreArithmeticNs62 F E} (hπ : CoreArithmeticNs1794 π) {s : CoreArithmeticNs62 K F} {a : K} (ha : a ∈ s.A) (ha' : a⁻¹ ∈ s.A) :
    a ∈ (comp π s).A ∨ (a⁻¹ ∈ (comp π s).A ∧ (comp π s).val a⁻¹ = 0) := by
  rcases hπ (s.val a) with h | ⟨h1, h2⟩
  · exact Or.inl (polynomial_rings_iff_lem_332.2 ⟨ha, h⟩)
  · right
    have core_arithmetic_eq_lem_15176 : s.val a⁻¹ = (s.val a)⁻¹ := abs_ne_zero_lem s ha ha'
    exact ⟨polynomial_rings_iff_lem_332.2 ⟨ha', core_arithmetic_eq_lem_15176 ▸ h1⟩, by rw [polynomial_rings_mem_lem_616, core_arithmetic_eq_lem_15176, h2]⟩

theorem polynomial_rings_mem_lem_474 [CharZero E] {k : Type} [Field k] [Algebra k K] [Algebra k F] {π : CoreArithmeticNs62 F E}
    (hπ : CoreArithmeticNs1794 π) {s : CoreArithmeticNs62 K F} (hk : ∀ a : k, s.val (algebraMap k K a) = algebraMap k F a) (q : ℚ) :
    (q : K) ∈ (comp π s).A := by
  have hq : (q : K) = algebraMap k K (q : k) := (map_ratCast (algebraMap k K) q).symm
  have hmem : (q : K) ∈ s.A := hq ▸ coeff_mem_lem s hk (q : k)
  refine polynomial_rings_iff_lem_332.2 ⟨hmem, ?_⟩
  rw [hq, hk, map_ratCast]
  rcases hπ ((q.den : ℕ) : F)⁻¹ with h | ⟨h1, h2⟩
  · rw [Rat.cast_def, div_eq_mul_inv]
    exact mul_mem (intCast_mem _ _) h
  · exfalso
    rw [inv_inv] at h1 h2
    rw [show (((q.den : ℕ) : F)) = ((q.den : ℤ) : F) by push_cast; rfl] at h2
    have := polynomial_rings_iff_lem_426 π (q.den : ℤ)
    rw [h2] at this
    exact (Nat.cast_ne_zero.2 q.den_nz) (by exact_mod_cast this.symm)

theorem polynomial_rings_mem_of_mvpoly_poly_lem_146 {k : Type} [Field k] [Algebra k K] [Algebra k F] {M : ℕ} (s : CoreArithmeticNs62 K F)
    (hk : ∀ a : k, s.val (algebraMap k K a) = algebraMap k F a) (x : Fin (M + 1) → K) (y : Fin (M + 1) → F)
    (hx : ∀ i, x i ∈ s.A ∧ y i = y 0 * s.val (x i)) {Q : MvPolynomial (Fin (M + 1)) k} {n : ℕ}
    (hQ : Q.IsHomogeneous n) : aeval x Q ∈ s.A ∧ aeval y Q = y 0 ^ n * s.val (aeval x Q) := by
  obtain ⟨hmem, zmodDef_48⟩ := polynomial_rings_mem_of_mvpoly_poly_lem_140 s hk x (fun i => (hx i).1) Q
  refine ⟨hmem, ?_⟩
  have hy : y = fun i => y 0 * s.val (x i) := funext fun i => (hx i).2
  rw [zmodDef_48]
  conv_lhs => rw [hy]
  exact ArtinGaloisHomogeneousNs.matrix_linear_eq_of_mvpoly_poly_lem_186 hQ _ _

end IsArtinGaloisIffPred50

end Arithmetic2.WittSubspaceNs904.AbelianHeightsNs186
