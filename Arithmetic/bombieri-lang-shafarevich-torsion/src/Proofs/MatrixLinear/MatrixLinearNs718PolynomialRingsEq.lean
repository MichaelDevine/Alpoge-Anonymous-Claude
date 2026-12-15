import Proofs.ArtinGalois.MatrixLinearNs718SumProdMem
import Proofs.SchemesCurves.JSchemesCurvesEq
import Proofs.MatrixLinear.ValIff160
set_option autoImplicit false

namespace MatrixLinearNs2160.MatrixLinearNs718
open Submodule
theorem polynomial_rings_eq_lem_48 (k : Type) [Field k] [CharZero k] : J.TM k := fun L _ K _ _ _ _ _ _ v θ o h c hc => by
  have := charZero_of_injective_algebraMap (algebraMap k L).injective
  have e : ∀ c, Val.matrixDef_2 (fun _ : Unit => θ) c ∈ (1 : Submodule v.valuationSubring L).comap (LinearMap.proj (φ := fun _ : Unit => L) ()) ↔
      v (θ c / c) ≤ 1 := fun c => Submodule.mem_one.trans ⟨fun ⟨y, e⟩ => (congrArg v e).ge.trans y.2, fun h => ⟨⟨_, h⟩, rfl⟩⟩
  exact (e c).1 (Val.core_arithmetic_prop_of_prime_lem_8 (fun m => show v _ ≤ 1 by simpa only [map_inv₀ (algebraMap k L), map_natCast] using o (m : k)⁻¹)
    (fun a => (e _).2 (h a)) hc)
theorem matrix_linear_eq_lem_8048 : MatrixLinearNs84 := fun _ _ _ _ _ _ O _ z _ _ f d =>
  have := f.fin
  (J.prod_le_of_mvpoly_poly_lem_16 (polynomial_rings_eq_lem_48 ℚ) O.valuation f.dual f.ind (fun c => (O.valuation_le_one_iff _).2 (d.1 c)) d.2.1 d.2.2 z).imp_right
    fun h m => h fun j => (O.valuation_le_one_iff _).2 (m j)
variable {ν : MatrixLinearNs1586} {k Ω Y R : Type} [Field k] [Field Ω] [Field Y] [Field R] [Algebra Ω R] [Algebra Ω Y] [Algebra Y R] [Algebra k Ω]
  [Algebra k Y] [Algebra k R] {S : ArtinGaloisNs818 ν Ω Y R} [CharZero k]
theorem ArtinGaloisNs818.ConvexMeasureSitesNs2.core_arithmetic_lt_lem_330 (h : S.ConvexMeasureSitesNs2 k) {i n a : ℕ} {g : R} (l : ν.κ + 1 ≤ a) (m : g ∈ S.V ^ i * S.E n a) : artinGaloisDef_682 Y g ∈ S.P ^ (i + a) := by
  obtain ⟨_, _, _⟩ := h.tow
  have := h.absDef_436
  obtain ⟨⟨D₁, f1⟩, ⟨D₀, linear_recurrence_eq_lem_96⟩, D, f, ideal_zmod_eventually_lem, e⟩ := h.fr
  have := f1.sep
  have := f.sep
  refine J.bound (polynomial_rings_eq_lem_48 k) f1.dual linear_recurrence_eq_lem_96.dual h.top (z := S.z) rfl f.dual (x := S.x) (V := S.V) (P := S.P) rfl rfl h.artin_galois_le_lem_2812 h.int.1 S.φ ideal_zmod_eventually_lem h.matrix_linear_eq_of_mvpoly_poly_lem_274.1
    h.matrix_linear_eq_of_mvpoly_poly_lem_274.2.2.2 fun B mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 polynomial_rings_eq_lem_3516 => polynomial_rings_eq_lem_4406 i a (mul_le_mul_right (?_ : S.E n a ≤ B a) _ m)
  rw [Fintype.card_fin] at mvpoly_poly_eq_lem_1986
  have matrix_linear_eq_lem_4104 : ∀ a, ν.κ + 1 ≤ a → S.V ^ (a - (ν.κ + 1)) ≤ B a := fun a l g m => by
    have := polynomial_rings_eq_lem_4406 _ _ (mul_mem_mul m mvpoly_poly_eq_lem_1986)
    rwa [mul_one, Nat.sub_add_cancel l] at this
  clear m
  induction n generalizing a with
  | zero => exact matrix_linear_eq_lem_4104 a l
  | succ n ih =>
    refine sup_le (matrix_linear_eq_lem_4104 a l) (map_le_iff_le_comap.2 fun g m => ?_)
    show S.τ (S.lam⁻¹ ^ a * g) ∈ B a
    rw [e]
    exact polynomial_rings_eq_lem_3516 a g (ih (l.trans (Nat.le_mul_of_pos_right _ (two_pos.trans_le h.two))) m)
theorem ArtinGaloisNs818.ConvexMeasureSitesNs2.den (h : S.ConvexMeasureSitesNs2 k) : ∃ e, ∃ Δ ∈ S.V ^ e, Δ ≠ 0 ∧
    ∀ n a, ν.κ + 1 ≤ a → ∀ g ∈ S.E n a, Δ * g ∈ S.V ^ (e + a - (ν.κ + 1)) := by
  obtain ⟨N, p, q, r⟩ := h.sumDef (i := 0) (ρ := 1) (Submodule.one_le.1 (pow_zero S.V).ge) one_ne_zero
  refine ⟨_, N, h.mono (Nat.le_add_right _ (ν.κ + 1)) (pow_le_pow_left' h.artin_galois_le_lem_2812 _ p), q, fun n a l g m => ?_⟩
  obtain ⟨θ, s, t⟩ := r g a fun j => by
    rw [add_comm, mul_comm]
    exact h.core_arithmetic_lt_lem_330 l (mul_mem_mul (h.bas.2.2 j) m)
  rwa [t, one_mul, Nat.add_right_comm, Nat.add_sub_cancel]
end MatrixLinearNs2160.MatrixLinearNs718
