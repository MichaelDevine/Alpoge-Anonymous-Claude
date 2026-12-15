import Proofs.MatrixLinear.MatrixLinearNs2538SubmoduleAbsExists
import Proofs.MatrixLinear.PolynomialRingsNs1360MatrixEq724
import Proofs.PolynomialRings.UMatrixLinear486

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.U
open PureShimura PureShimura.AbelianHeightsNs16 PureShimura.MatrixLinearNs806 PureShimura.MatrixLinearNs806.MatrixLinearNs1610 PureShimura.MatrixLinearNs2538 Matrix

theorem core_arithmetic_eq_lem_18728 {n n' m : ℕ} (e : Fin n ⊕ Fin n' ≃ Fin m) {α : Type} (x : Fin n → α) (y : Fin n' → α) :
    tendstoDef_18 ((Equiv.sumComm _ _).trans e) y x = tendstoDef_18 e x y :=
  core_arithmetic_eq_lem_20350 e (fun a => (core_arithmetic_eq_lem_24196 y x (.inr a)).trans (core_arithmetic_eq_lem_24196 x y (.inl a)).symm) fun a => (core_arithmetic_eq_lem_24196 y x (.inl a)).trans (core_arithmetic_eq_lem_24196 x y (.inr a)).symm
theorem core_arithmetic_eq_lem_23006 {D D' E : PolynomialRingsNs280} {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n} (h : MatrixLinearStruct24 e) : MatrixLinearStruct24 ((Equiv.sumComm _ _).trans e) :=
  ⟨fun R _ y x => ext_iff_mulVec.2 fun z => by
    obtain ⟨b, a, rfl⟩ := core_arithmetic_iff_lem_196 ((Equiv.sumComm _ _).trans e) z
    rw [supp_sum_mem_lem, core_arithmetic_eq_lem_2506, inj_lt_lem_12, core_arithmetic_eq_lem_18728, core_arithmetic_eq_lem_18728, core_arithmetic_eq_lem_18728, core_arithmetic_eq_lem_24304 h], fun y x => by rw [supp_sum_mem_lem, core_arithmetic_eq_lem_18728, core_arithmetic_iff_lem_788 h, and_comm],
    (core_arithmetic_iff_lem_954 h).trans (core_arithmetic_eq_lem_18728 e _ _).symm⟩
theorem low (v : ConvexMeasureNs1330) : IsMatrixLinearLePred112 := fun D E j e C h V p k w m l => by
  have a' := norm_abs_le_lem_8 v (C.base 3 three_pos dvd_rfl).1
  induction j generalizing E with
  | zero => exact fun _ => (Nat.zero_mul k).trans_le (Nat.zero_le _)
  | succ j ih =>
    intro t
    obtain ⟨E₀, e₀, h₀⟩ := PolynomialRingsNs1360.tensorPower D j
    have s := core_arithmetic_eq_lem_23006 (h₀.card_prod_le_lem_40.2 h)
    have b := polynomial_rings_prop_lem_952 v (artin_galois_eq_lem_3910 v.lv ((v.primeDef_258 E).1 3 three_pos))
    have c : ∀ q : Fin (j + 1) → IsPolynomialRingsEqPred490 D.n ℝ, matrixLinearDef_486 e q = tendstoDef_18 ((Equiv.sumComm _ _).trans ((PolynomialRingsNs1360.core_arithmetic_le_lem e₀).trans e)) (matrixLinearDef_486 e₀ (Fin.tail q)) (q 0) :=
      fun q => (PolynomialRingsNs1360.matrix_linear_eq_lem_9378 e₀ e q).trans (core_arithmetic_eq_lem_18728 _ _ _).symm
    have z := (h.2.1 p).2 fun i => CoreArithmeticNs192.PolynomialRingsNs1144.core_arithmetic_subset_lem_24 w.1 (m i)
    simp only [c] at t z ⊢
    have f := L.matrix_linear_eq_lem_13516 z
    obtain ⟨G, g1, g2, coreArithmeticDef_2204⟩ := sum_eq_lem_20 s v (matrix_linear_exists_lem_814 s v) a' b (polynomial_rings_eq_lem_6584 f) w
      (fun y u => t (Fin.cons y (Fin.tail p)) (Fin.cases u fun i => m i.succ)) (m 0)
    have linear_recurrence_eq_lem_486 : E.sd _ = _ := (b.mvpoly_poly_le_of_submodule_lem _ _ (L.abelian_heights_eq_lem_404 f)).2.symm.trans ((congrArg _ g2).trans ((b.mvpoly_poly_le_of_submodule_lem _ _ (L.abelian_heights_eq_lem_404 g1)).2.trans (matrix_linear_eq_lem_12734 s g1)))
    have linear_recurrence_eq_lem_500 : E₀.sd _ ≤ _ := finrank_submodule_le_lem_26 (matrix_linear_le_lem_1848 (matrix_linear_eq_lem_7956 s g1))
    have linear_recurrence_eq_lem_320 := l _ _ (matrix_linear_eq_lem_9980 s g1).1 coreArithmeticDef_2204
    obtain ⟨x1, core_arithmetic_le_lem_5742⟩ := (core_arithmetic_iff_lem_788 s _ _).1 z
    have linear_recurrence_eq_lem_844 := matrix_linear_le_lem_1848 (U := ((E₀.submoduleDef_14 (matrixLinearDef_486 e₀ (Fin.tail p))).prod ⊤).map (coreArithmeticDef_2656 ℚ _)) ⟨z, by
      rintro _ ⟨a, u, rfl⟩ _ ⟨a', u', rfl⟩
      exact ⟨(_, _), ⟨(L.matrix_linear_eq_lem_13516 x1).2.1 _ u.1 _ u'.1, trivial⟩, (core_arithmetic_eq_lem_24304 s _ _ _ _).symm⟩,
      L.matrix_linear_iff_lem_1258.2 fun φ => ⟨(_, _), ⟨L.matrix_linear_iff_lem_1258.1 (L.matrix_linear_eq_lem_13516 x1).2.2 φ, trivial⟩, (matrix_linear_iff_lem_416 φ).symm⟩⟩
    have linear_recurrence_eq_lem_372 := ih E₀ e₀ h₀ (Fin.tail p) (fun i => m i.succ) fun q u => by
      obtain ⟨γ, i, y, o, r⟩ := t (Fin.cons (p 0) q) (Fin.cases (m 0) u)
      obtain ⟨α, i', β, -, rfl⟩ := (matrix_linear_exists_lem_814 s v γ).1 i
      obtain ⟨y, y', rfl⟩ := core_arithmetic_iff_lem_196 ((Equiv.sumComm _ _).trans ((PolynomialRingsNs1360.core_arithmetic_le_lem e₀).trans e)) y
      rw [core_arithmetic_iff_lem_100] at r
      exact ⟨α, i', y, ⟨((core_arithmetic_iff_lem_788 s _ _).1 o.1).1, L.matrix_linear_iff_lem_238.2 (fun a u => (artin_galois_iff_lem_76.1 u).elim fun _ u => (linear_recurrence_eq_lem_844 u).elim fun _ u =>
        ((core_arithmetic_iff_lem_662 _ _ _ _).1 u.2).1 ▸ u.1.1) (matrix_linear_iff_lem_256.2 ⟨_, (congrArg (· ∈ matrixLinearDef_666 _) (core_arithmetic_eq_lem_4378 _ _ _ _)).mp o.2⟩)⟩, ((core_arithmetic_iff_lem_662 _ _ _ _).1 r).1⟩
    exact (add_one_mul j k).trans_le ((add_le_add (linear_recurrence_eq_lem_372.trans linear_recurrence_eq_lem_500) linear_recurrence_eq_lem_320).trans linear_recurrence_eq_lem_486.ge)

end PureShimuraBounds.U
