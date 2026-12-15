import Proofs.MatrixLinear.MatrixLinearNs2048MatrixLinearNs186
import Proofs.ArtinGalois.CombinatoricsGraphNs618InjEq352
import Proofs.ArtinGalois.CoreArithmeticNs170SubmoduleLe214

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs2048.CoreArithmeticNs3976
open ArtinGaloisNs1350 (CombinatoricsGraphNs618 ArtinGaloisNs300 Is AlgebraicNumbers)
variable {T : CombinatoricsGraphNs618} {D : PolynomialRingsNs280}

theorem artin_galois_mem_lem_454 (m : T.MatrixLinearNs1644) {x : T.X} (h : ∀ i, T.ev x (m.z i) ∈ AlgebraicNumbers) (f : T.R) : T.ev x f ∈ AlgebraicNumbers := by
  have hA : ∀ a ∈ m.A ⊤ ⊤, T.ev x a ∈ AlgebraicNumbers := fun a ha =>
    m.core_arithmetic_le_lem_2526 (S := AlgebraicNumbers.toSubalgebra.toSubring.comap (T.ev x : T.R →+* ℂ))
      (fun c _ => show T.ev x (algebraMap AlgebraicNumbers T.R c) ∈ AlgebraicNumbers from by rw [AlgHom.commutes]; exact c.2) h ha
  let φ : m.A ⊤ ⊤ →+* AlgebraicNumbers := ((T.ev x : T.R →+* ℂ).comp (m.A ⊤ ⊤).subtype).codRestrict AlgebraicNumbers fun a => hA a a.2
  have i : IsIntegral AlgebraicNumbers (T.ev x f) := (m.artin_galois_mem_lem_254 f).map_of_comp_eq φ (T.ev x : T.R →+* ℂ) (by ext; rfl)
  have : Algebra.IsIntegral ℚ AlgebraicNumbers := Algebra.IsAlgebraic.isIntegral
  exact mem_algebraicClosure_iff'.2 (isIntegral_trans _ i)

theorem sum_iff_lem (artinGaloisDef_260 : MatrixLinearNs2372.F.IsAbsExistsPred170) (abs_subset_lem : F.IsAbsMemPred16) (matrix_linear_eq_lem_12148 : F.CoreArithmeticNs2540) {o : ArtinGaloisNs300 T D} {C : D.LinearRecurrenceNs6} {M : ℕ} {m : T.MatrixLinearNs1644} (p : 0 < M) (d : 3 ∣ M)
    (hm : Is o 1 C M m) (x : T.X) (h : D.CombinatoricsGraphNs366 (o.pr x)) : WittSubspaceNs1056 x := by
  obtain ⟨a, e, hz, -⟩ := hm.prodDef_104
  obtain ⟨s, hs⟩ := hz x
  obtain ⟨I, hI, -⟩ := m.core_arithmetic_eq_lem_19028 x
  have h0 : T.ev x (m.z (I 0)) ≠ 0 := by rw [map_mul] at hI; exact left_ne_zero_of_mul hI
  have t : CoreArithmeticNs3762.mvpoly_poly_eq_lem_4 (D := D) (D' := D) 1 (o.pr x) = o.pr x := by simp [CoreArithmeticNs3762.mvpoly_poly_eq_lem_4]
  rw [t] at hs
  obtain ⟨u, hu⟩ : ∃ u : ℂˣ, u.1 = (T.ev x (m.z (I 0)))⁻¹ := ⟨.mk0 _ (inv_ne_zero h0), rfl⟩
  have hq : ∀ i, T.ev (u • x) (m.z i) ∈ AlgebraicNumbers := fun i => by
    have : T.ev (u • x) (m.z i) = ∏ j, (C.θ M (o.pr x) (e i j) / C.θ M (o.pr x) (e (I 0) j)) := by
      rw [show T.ev (u • x) (m.z i) = u.1 ^ 1 * T.ev x (m.z i) from m.matrix_linear_mem_lem_1776 i u x, Finset.prod_div_distrib, hu, hs, hs]
      rw [hs] at h0
      have := left_ne_zero_of_mul h0
      have := right_ne_zero_of_mul h0
      field_simp
    rw [this]
    exact prod_mem fun j _ => MatrixLinearNs806.CoreArithmeticNs170.matrix_linear_exists_lem_312 artinGaloisDef_260 abs_subset_lem matrix_linear_eq_lem_12148 C p d h _ _
  rintro a c ⟨j, f, -, g, -, hf, hg, n, -, k⟩
  have : c = T.ev (u • x) f / T.ev (u • x) g := by
    rw [show T.ev (u • x) f = u.1 ^ j * T.ev x f from hf u x, show T.ev (u • x) g = u.1 ^ j * T.ev x g from hg u x, ← k]
    have := u.ne_zero
    field_simp
  rw [this]
  exact mem_algebraicClosure_iff.1 (div_mem (artin_galois_mem_lem_454 m hq f) (artin_galois_mem_lem_454 m hq g))

end PureShimura.MatrixLinearNs2048.CoreArithmeticNs3976
