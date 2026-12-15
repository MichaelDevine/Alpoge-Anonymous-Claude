module
public import Proofs.PolynomialRings.LogCotangentPolynomialRingsNs54
public import Proofs.MatrixLinear.MatrixLinearNs708ConvexMeasureEq
public import Proofs.MatrixLinear.MatrixLinearNs1930MvpolyPolyEq

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.PolynomialRingsNs174
open MvPolynomial Arithmetic2.V.EffectiveForm PolynomialRingsNs1216

variable (S : MatrixLinearNs708) {Ω : Type} [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E
    Ω]

private theorem mvpoly_poly_eq_lem_2476 {ι L : Type} [Field L] [Algebra S.k L] [Algebra S.E L]
    [IsScalarTower S.k S.E L]
    (v : ι → L) (a : Fin (S.r + 1) ⊕ Fin (S.r + 1) → MvPolynomial ι S.E)
    (f : MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k) :
    aeval v (aeval a f) = aeval (fun i => aeval v (a i)) f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [← IsScalarTower.algebraMap_apply]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, hp, aeval_X]

theorem mvpoly_poly_eq_lem_552 {ι : Type} {ξ : ι → Ω} {y : ι → S.E} (hs : PolynomialRingsNs808 S.E ξ y) {P Q :
    S.G.CoreArithmeticNs62 Ω}
    {p q : S.G.CoreArithmeticNs62 S.E} {a b : Fin (S.r + 1) → MvPolynomial ι S.E} (hP : P.ConvexMeasureNs74 fun l => aeval ξ (a
        l))
    (hQ : Q.ConvexMeasureNs74 fun l => aeval ξ (b l)) (hp : p.ConvexMeasureNs74 fun l => aeval y (a l)) (hq : q.ConvexMeasureNs74 fun l =>
        aeval y (b l)) :
    ∃ c : Fin (S.r + 1) → MvPolynomial ι S.E,
      (P - Q).ConvexMeasureNs74 (fun l => aeval ξ (c l)) ∧ (p - q).ConvexMeasureNs74 fun l => aeval y (c l) := by
  obtain ⟨j, l₀, hj⟩ := S.G.complete S.E p q _ _ hp hq
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L] (v : ι
      → L) l,
      aeval v (aeval (Sum.elim a b) (S.G.law j l)) =
        aeval (Sum.elim (fun l => aeval v (a l)) fun l => aeval v (b l)) (S.G.law j l) := by
    intro L _ _ _ _ v l
    rw [mvpoly_poly_eq_lem_2476]
    exact congrArg (fun w => aeval w (S.G.law j l)) (funext fun i => by rcases i with i | i <;> rfl)
  have hy0 : aeval y (aeval (Sum.elim a b) (S.G.law j l₀)) ≠ 0 := by rw [matrix_linear_eq_of_mvpoly_poly_lem_12]; exact hj
  have h_ne_zero_hyp_416 : aeval ξ (aeval (Sum.elim a b) (S.G.law j l₀)) ≠ 0 := fun h => hy0 (hs _ h)
  refine ⟨fun l => aeval (Sum.elim a b) (S.G.law j l), ?_, ?_⟩
  · have h := S.G.sound Ω P Q _ _ hP hQ j l₀ (by rw [← matrix_linear_eq_of_mvpoly_poly_lem_12]; exact h_ne_zero_hyp_416)
    simp only [← matrix_linear_eq_of_mvpoly_poly_lem_12] at h
    exact h
  · have h := S.G.sound S.E p q _ _ hp hq j l₀ hj
    simp only [← matrix_linear_eq_of_mvpoly_poly_lem_12] at h
    exact h

theorem mvpoly_poly_eq_lem_2052 {ι : Type} {ξ : ι → Ω} {y : ι → S.E} (hs : PolynomialRingsNs808 S.E ξ y) {P :
    S.G.CoreArithmeticNs62 Ω}
    {p : S.G.CoreArithmeticNs62 S.E} {a : Fin (S.r + 1) → MvPolynomial ι S.E} (hP : P.ConvexMeasureNs74 fun l => aeval ξ (a l))
    (hp : p.ConvexMeasureNs74 fun l => aeval y (a l)) (n : ℕ) :
    ∃ c : Fin (S.r + 1) → MvPolynomial ι S.E,
      (n • P).ConvexMeasureNs74 (fun l => aeval ξ (c l)) ∧ (n • p).ConvexMeasureNs74 fun l => aeval y (c l) := by
  obtain ⟨z, hz, hz'⟩ := mvpoly_poly_eq_lem_552 S hs hP hP hp hp
  rw [sub_self] at hz hz'
  induction n with
  | zero => exact ⟨z, by simpa using hz, by simpa using hz'⟩
  | succ n ih =>
    obtain ⟨c, hc, hc'⟩ := ih
    obtain ⟨d, hd, hd'⟩ := mvpoly_poly_eq_lem_552 S hs hz hc hz' hc'
    obtain ⟨e, he, matrix_linear_eq_zero_lem_1192⟩ := mvpoly_poly_eq_lem_552 S hs hP hd hp hd'
    refine ⟨e, ?_, ?_⟩
    · rwa [zero_sub, sub_neg_eq_add, ← succ_nsmul'] at he
    · rwa [zero_sub, sub_neg_eq_add, ← succ_nsmul'] at matrix_linear_eq_zero_lem_1192

theorem polynomial_rings_eq_lem_1312 {x : Fin (S.r + 1) → Ω} {o : Fin (S.r + 1)} (hx : (0 : S.G.CoreArithmeticNs62
    Ω).ConvexMeasureNs74 x)
    (ho : x o = 1) : ∃ e : Fin (S.r + 1) → S.E, ∀ l, algebraMap S.E Ω (e l) = x l := by
  obtain ⟨-, e, -, he⟩ := CoreArithmeticNs62.polynomial_rings_exists_lem_808 S.homogeneous (0 : S.G.CoreArithmeticNs62 S.E)
  have h0 : (0 : S.G.CoreArithmeticNs62 Ω).ConvexMeasureNs74 fun l => algebraMap S.E Ω (e l) := by
    have h := S.G.polynomial_rings_eq_lem_3870 S.homogeneous (IsScalarTower.toAlgHom S.k S.E Ω) he
    rw [map_zero] at h
    exact h
  obtain ⟨u, hu, h_step_hyp_61118⟩ := hx.artin_galois_ne_zero_lem_280 h0
  have h_supp_eq_hyp_58 : algebraMap S.E Ω (e o) = u := by simpa [ho] using congrFun h_step_hyp_61118 o
  have h_ne_hyp_284 : e o ≠ 0 := fun h => hu (by rw [← h_supp_eq_hyp_58, h, map_zero])
  refine ⟨fun l => e l / e o, fun l => ?_⟩
  have hl : algebraMap S.E Ω (e l) = u * x l := by simpa using congrFun h_step_hyp_61118 l
  rw [map_div₀, hl, h_supp_eq_hyp_58]
  field_simp

theorem polynomial_rings_eq_zero_lem_498 {η : S.G.CoreArithmeticNs62 Ω} (h : (0 : S.G.CoreArithmeticNs62 Ω).Specialises S.E η) : η = 0
    := by
  obtain ⟨o, x, hx, h_le_hyp_13594⟩ := CoreArithmeticNs62.polynomial_rings_exists_lem_808 S.homogeneous η
  obtain ⟨-, c, -, h_step_hyp_32024⟩ := CoreArithmeticNs62.polynomial_rings_exists_lem_808 S.homogeneous (0 : S.G.CoreArithmeticNs62 Ω)
  have hc0 : c o ≠ 0 := CoreArithmeticNs62.Specialises.matrix_linear_ne_zero_lem_18 h h_step_hyp_32024 h_le_hyp_13594 (by rw [hx.2.1]; exact one_ne_zero)
  have h_eq_hyp_9266 : (0 : S.G.CoreArithmeticNs62 Ω).ConvexMeasureNs74 ((c o)⁻¹ • c) := h_step_hyp_32024.smul (inv_ne_zero hc0)
  have h_eq_hyp_5918 : ((c o)⁻¹ • c) o = 1 := by simp [hc0]
  obtain ⟨e, he⟩ := polynomial_rings_eq_lem_1312 S h_eq_hyp_9266 h_eq_hyp_5918
  have mvpoly_poly_submodule_exists_lem_6 := (CoreArithmeticNs62.mvpoly_poly_eq_zero_lem_170 h_eq_hyp_9266 h_le_hyp_13594 h_eq_hyp_5918 hx.2.1).1 h
  have hxe : x = (c o)⁻¹ • c := funext fun l => by
    have h1 := mvpoly_poly_submodule_exists_lem_6 (X l - C (e l)) (by simp [he])
    rw [map_sub, aeval_X, aeval_C, sub_eq_zero, he] at h1
    exact h1
  rw [hxe] at h_le_hyp_13594
  exact h_le_hyp_13594.ext h_eq_hyp_9266

theorem polynomial_rings_mem_lem_366 : (0 : S.G.CoreArithmeticNs62 S.E) ∈ S.abelianHeightsDef_224 (0 : S.G.CoreArithmeticNs62 Ω) := by
  have h := S.matrix_linear_eq_lem_944 (Algebra.ofId S.E Ω) (0 : S.G.CoreArithmeticNs62 S.E)
  rw [map_zero] at h
  rw [h]
  exact fun _ _ _ h0 => h0

theorem polynomial_rings_prop_lem_482 [CharZero Ω] {P : S.G.CoreArithmeticNs62 Ω} {o : Fin (S.r + 1)} {ξ : Fin
    (S.r + 1) → Ω}
    (hP : P.ConvexMeasureNs74 ξ) (hIn : S.ω.IsAbelianHeightsEqZeroPred8 o ξ) {n : ℕ} (hn : n ≠ 0) (h_le_hyp_10786 : n • P = 0) (l : Fin (S.r +
        1)) :
    IsAlgebraic S.E (ξ l) := by
  have : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  refine MatrixLinearNs1930.matrix_linear_prop_lem_2136 fun D => ?_
  have zmodDef_48 : ∀ a, S.ω.value_2 a o ξ (D.restrictScalars S.k) = 0 := by
    intro a
    have h2 : S.G.sum_eq_lem_32 S.homogeneous a (D.restrictScalars S.k) (n • P) =
        n • S.G.sum_eq_lem_32 S.homogeneous a (D.restrictScalars S.k) P := map_nsmul _ _ _
    rw [h_le_hyp_10786, map_zero] at h2
    rw [← S.G.zmod_eq_lem_400 S.homogeneous a _ hP hIn]
    have h3 : (n : Ω) * S.G.sum_eq_lem_32 S.homogeneous a (D.restrictScalars S.k) P = 0 := by
      rw [← nsmul_eq_mul]; exact h2.symm
    exact (mul_eq_zero.1 h3).resolve_left (Nat.cast_ne_zero.2 hn)
  exact S.spanning Ω o ξ hIn (D.restrictScalars S.k) zmodDef_48 l

end Corollaries.LogCotangent.PolynomialRingsNs174
