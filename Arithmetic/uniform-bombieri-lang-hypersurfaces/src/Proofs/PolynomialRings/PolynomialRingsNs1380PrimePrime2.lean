import Proofs.MatrixLinear.UniformBoundsArtinGaloisNs1316
import Proofs.MatrixLinear.MatrixLinearNs1344ExistsMvpolyPoly
import Proofs.MatrixLinear.PolynomialRingsNs818ExistsMvpolyPoly
import Proofs.MatrixLinear.CoreArithmeticNs3056MatrixLinearNs2886
set_option autoImplicit false

namespace UniformBounds.MatrixLinearNs1384.PolynomialRingsNs1380
open MvPolynomial IntermediateField Set MatrixLinearNs2160.MatrixLinearNs718.J MatrixLinearNs2160.Val ArtinGaloisNs3042 UniformBounds.MatrixLinearNs176.PolynomialRingsNs818
open UniformBounds.CoreArithmeticNs3056 (MatrixLinearNs2886)
variable {k K L : Type} [Field k] [CharZero k] [Field K] [Field L] [Algebra k K] [Algebra k L] {n m : ℕ} {g : K}

theorem primePrimeDef_2 (m : ℕ) : m + 1 - (m + 1) ⌈/⌉ (m + 1) = m := by
  rw [Nat.ceilDiv_eq_add_pred_div, show m + 1 + (m + 1) - 1 = m + (m + 1) by omega, Nat.add_div_right _ m.succ_pos,
    Nat.div_eq_of_lt m.lt_succ_self]
  omega
theorem abelian_heights_le_lem_14 {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {G P J T : Γ} (h : G * P ^ m ≤ (J * T) ^ (m + 1)) (l : T ≤ P) (p1 : P < 1)
    (p0 : 0 < P) (matrixLinearDef_936 : 0 < G) : G < J ^ (m + 1) := by
  have a := h.trans (pow_le_pow_left' (mul_le_mul_right l J) _)
  rw [mul_pow, pow_succ' P, ← mul_assoc] at a
  have b := le_of_mul_le_mul_right a (pow_pos p0 m)
  exact b.trans_lt (mul_lt_of_lt_one_right (zero_lt_iff.2 (left_ne_zero_of_mul (matrixLinearDef_936.trans_le b).ne')) p1)
theorem deriv_norm_eventually_lem {O : ValuationSubring K} (d : IsDiscreteValuationRing O) : ∃ π, MatrixLinearNs1134 O π := by
  obtain ⟨π, h⟩ := IsDiscreteValuationRing.exists_irreducible O
  refine ⟨π, fun e => h.ne_zero (Subtype.ext e), (O.valuation_lt_one_iff π).1 h.not_isUnit, fun a l => ?_⟩
  have := (O.valuation_lt_one_iff ⟨a, (O.valuation_le_one_iff _).1 l.le⟩).2 l
  rw [h.maximalIdeal_eq, Ideal.mem_span_singleton] at this
  obtain ⟨c, e⟩ := this
  rw [show a = π * c from congrArg Subtype.val e, map_mul]
  exact mul_le_of_le_one_right' (O.valuation_le_one c)
theorem core_arithmetic_eq_lem_236 {z : Fin n → K} {D : Fin n → Derivation k K K} (f : ArtinGaloisNs1316 z D)
    (G : ∀ O, MatrixLinearRingNs4 k O → ∀ π, MatrixLinearNs1134 O π → ArtinGaloisNs1958 D O (m + 1) (g * π ^ m) 1) {O : ValuationSubring K} (d : MatrixLinearRingNs4 k O) :
    ∃ (h : Fin n → K) (π : K), π ≠ 0 ∧ O.valuation π < 1 ∧ O.valuation (g * π ^ m) ≤ O.valuation (IsDerivExistsPred14 D h ^ (m + 1)) ∧
      O.valuation (∏ j, h j) ≤ O.valuation π := by
  obtain ⟨π, u⟩ := deriv_norm_eventually_lem d.1
  obtain ⟨w, h_mem_hyp_434, h⟩ := G O d π u
  obtain ⟨Q, i, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := CoreArithmeticNs3056.rel f.tb d.2 (fun t => u.2.1.not_ge ((map_one _).symm.trans_le
    ((val_le_lem_4 O u.1).2 (t.ge (ValuationSubring.mem_top _))))) h_mem_hyp_434
  refine ⟨Function.update w i (aeval w Q), π, u.1, u.2.1, h.trans_eq ?_, ?_⟩
  · rw [map_pow, CoreArithmeticNs3056.matrix_det_ne_zero_of_mvpoly_poly_lem_4, map_mul, core_arithmetic_exists_lem_182, one_mul, one_mul]
  · rw [Finset.prod_update_of_mem (Finset.mem_univ i), map_mul]
    exact (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (prod_mem fun i _ => h_mem_hyp_434 i))).trans (u.2.2 _ witt_subspace_eq_lem_336)

theorem matrixDef_8 (matrixLinearDef_1116 : MvpolyPolyCoeffStruct60) (val_abs_ne_zero_lem_4 : IsMatrixLinearExistsPred558) [Algebra K L] [IsScalarTower k K L] [Algebra.IsAlgebraic K L] {z : Fin (n + 1) → K} {D : Fin (n + 1) → Derivation k K K}
    (f : ArtinGaloisNs1316 z D) {D' : Fin (n + 1) → Derivation k L L} (c : ∀ b a, D' b (algebraMap K L a) = algebraMap K L (D b a)) (matrixLinearDef_936 : g ≠ 0)
    (G : ∀ O, MatrixLinearRingNs4 k O → ∀ π, MatrixLinearNs1134 O π → ArtinGaloisNs1958 D O (m + 1) (g * π ^ m) 1) (U : ValuationSubring L) (u : Fin (n + 1) → L) (u0 : u 0 ≠ 0)
    (p : U.valuation (u 0) < 1) (q : ∀ P : MvPolynomial (Fin n) k, P ≠ 0 → U.valuation (aeval (fun i => u i.succ) P) = 1) :
    U.valuation (algebraMap K L g) < U.valuation (matrix_det_prod_eq_lem_42 D' u) ^ (m + 1) := by
  obtain ⟨R, artinGaloisDef_1580, submodule_iff_lem_122⟩ : ∃ R : IntermediateField K L, FiniteDimensional K R ∧ ∀ i, u i ∈ R :=
    ⟨adjoin K (range u), finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x, fun i => subset_adjoin K _ ⟨i, rfl⟩⟩
  have := IsScalarTower.of_algebraMap_eq (R := k) (S := R) (A := L) fun _ => rfl
  obtain ⟨v, rfl⟩ : ∃ v : Fin (n + 1) → R, IsScalarTower.toAlgHom k R L ∘ v = u := ⟨fun i => ⟨_, submodule_iff_lem_122 i⟩, rfl⟩
  have := fg_top_iff.1 f.fg
  have fg : ArtinGaloisNs k R := fg_top_iff.2 (.comp k K R)
  have e := val_mem_lem_58 (algebraMap R L) U
  have p' := (e.lt_one_iff_lt_one (x := v 0)).2 p
  obtain ⟨a, b⟩ := propIndicator (k := k) _ (fun h => u0 (congrArg Subtype.val h)) p' fun P h =>
    e.eq_one_iff_eq_one.2 ((congrArg _ (comp_aeval_apply _ (IsScalarTower.toAlgHom k R L) P)).trans (q P h))
  have tb := a.isTranscendenceBasis_of_trdeg_le_of_finite (f.tb.algebraMap_comp (A := R)).cardinalMk_eq_trdeg.ge
  obtain ⟨IsConvexMeasureLePred102, -, -, -, j, -⟩ := val_abs_ne_zero_lem_4 k R fg _ _ v 0 ⟨tb, p', b⟩
  obtain ⟨E, d⟩ := (matrixLinearDef_1116 k R fg _ v tb).1.exists
  obtain ⟨w, π, p0, p1, h, hp⟩ := core_arithmetic_eq_lem_236 f G ⟨GT.MatrixLinearNs1344.val_exists_of_mvpoly_poly_lem (K := K) _ IsConvexMeasureLePred102.1,
    fun c => show algebraMap K R _ ∈ U.comap _ from IsScalarTower.algebraMap_apply k K R c ▸ IsConvexMeasureLePred102.2 c⟩
  have h' : U.valuation (algebraMap K L (g * π ^ m)) ≤ U.valuation (algebraMap K L (IsDerivExistsPred14 D w ^ (m + 1))) :=
    (e _ _).1 ((val_mem_lem_58 (algebraMap K R) _ _ _).1 h)
  have p2 : U.valuation (algebraMap K L π) < 1 := e.lt_one_iff_lt_one.1 ((val_mem_lem_58 (algebraMap K R) _).lt_one_iff_lt_one.1 p1)
  have l1 : (U.comap (algebraMap R L)).valuation (algebraMap K R (∏ j, w j)) ≤ (U.comap (algebraMap R L)).valuation (algebraMap K R π) :=
    (val_mem_lem_58 (algebraMap K R) _ _ _).1 hp
  rw [map_prod, map_prod] at l1
  have l : U.valuation (IsScalarTower.toAlgHom k R L (IsDerivExistsPred14 E (algebraMap K R ∘ w) * v 0)) ≤ U.valuation (algebraMap K L π) :=
    (e _ _).1 ((j E d (algebraMap K R ∘ w)).1.trans l1)
  have := tb.isAlgebraic_field
  have := charZero_of_injective_algebraMap (algebraMap k R).injective
  have s : ∀ i : Fin n, U.valuation ((IsScalarTower.toAlgHom k R L ∘ v) i.succ) = 1 := fun i => (congrArg _ (aeval_X _ i).symm).trans (q _ (X_ne_zero i))
  have t : U.valuation (algebraMap K L (IsDerivExistsPred14 D w)) = U.valuation (matrix_det_prod_eq_lem_42 D' (IsScalarTower.toAlgHom k R L ∘ v)) *
      U.valuation (IsScalarTower.toAlgHom k R L (IsDerivExistsPred14 E (algebraMap K R ∘ w) * v 0)) := by
    rw [(schemes_curves_eq_lem_1144 c w).symm.trans (matrix_det_eq_lem_118 d.dual (IsScalarTower.toAlgHom k R L) D' (algebraMap K R ∘ w)), matrix_det_prod_ne_zero_lem (Fin.forall_fin_succ.2 ⟨u0, fun i =>
      (Valuation.pos_iff _).1 (one_pos.trans_eq (s i).symm)⟩), Fin.prod_univ_succ, map_mul, map_mul, map_mul, map_prod, Finset.prod_eq_one fun i _ => s i,
      mul_one, map_mul, map_mul]
    exact (mul_assoc _ _ _).trans ((mul_comm _ _).trans (mul_assoc _ _ _))
  simp only [map_mul, map_pow] at h'
  rw [t] at h'
  exact abelian_heights_le_lem_14 h' l p2 (matrix_linear_iff_lem_1166 ((map_ne_zero _).2 p0)) (matrix_linear_iff_lem_1166 ((map_ne_zero _).2 matrixLinearDef_936))

omit [CharZero k] in
theorem fin {z : Fin n → K} {D : Fin n → Derivation k K K} (f : ArtinGaloisNs1316 z D) (matrixLinearDef_936 : g ≠ 0)
    (st : ∀ O : ValuationSubring K, Over k O → O ≠ ⊤ → ∃ h, O.valuation g < O.valuation (matrix_det_prod_eq_lem_42 D h ^ (m + 1))) (O : ValuationSubring K)
    (o : Over k O) : ∃ (ι : Type) (_ : Fintype ι) (e : ι → K) (h : Fin n → K), (∀ j, e j ≠ 0 ∧ e j ∈ O) ∧ (∀ i, MatrixLinearNs2886 e (h i)) ∧
      g = (∏ j, e j) * (IsDerivExistsPred14 D h / ∏ c, h c) ^ (m + 1) := by
  classical
  by_cases ne : O = ⊤
  · subst ne
    have p0 : ∏ j, z j ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => f.tb.1.ne_zero j
    have matrixDetDef_42 : IsDerivExistsPred14 D z ≠ 0 := ((congrArg Matrix.det (Matrix.ext f.dual)).trans Matrix.det_one).trans_ne one_ne_zero
    have q0 := pow_ne_zero (m + 1) (div_ne_zero matrixDetDef_42 p0)
    refine ⟨Option (Fin n), inferInstance, fun o => o.elim (g / (IsDerivExistsPred14 D z / ∏ j, z j) ^ (m + 1) / ∏ j, z j) z, z,
      Option.forall.2 ⟨⟨div_ne_zero (div_ne_zero matrixLinearDef_936 q0) p0, trivial⟩, fun i => ⟨f.tb.1.ne_zero i, trivial⟩⟩,
      fun i => MatrixLinearNs2886.gen (e := fun o : Option (Fin n) => o.elim _ z) (some i), ?_⟩
    simp only [Fintype.prod_option, Option.elim]
    rw [div_mul_cancel₀ _ p0, div_mul_cancel₀ _ q0]
  obtain ⟨_, t⟩ := matrix_linear_exists_lem_8 f.tb o ne
  obtain ⟨V, le, mvpoly_poly_eq_lem_1152, submoduleDef_184⟩ := t.matrix_linear_exists_lem_612
  obtain ⟨h, l⟩ := st V (fun c => le (o c)) mvpoly_poly_eq_lem_1152
  have z0 := zero_le.trans_lt l
  have n0 := (Valuation.pos_iff _).1 z0
  have h0 : ∀ j, h j ≠ 0 := fun j e => ne_zero_pow m.succ_ne_zero n0 (Matrix.det_eq_zero_of_row_eq_zero j fun a => by simp [matrixDef_2, e])
  obtain ⟨ι, _, e, p, q, r⟩ := CoreArithmeticNs3056.split (submoduleDef_184 _ (div_ne_zero matrixLinearDef_936 n0) (by rwa [map_div₀, div_lt_one₀ z0])) (Finset.univ.image h)
    (Finset.forall_mem_image.2 fun i _ => h0 i)
  refine ⟨ι, inferInstance, e, h, p, fun i => r _ (Finset.mem_image_of_mem h (Finset.mem_univ i)), ?_⟩
  rw [q, matrix_det_prod_ne_zero_lem h0, mul_div_cancel_left₀ _ (Finset.prod_ne_zero_iff.2 fun j _ => h0 j), div_mul_cancel₀ _ n0]

theorem polynomial_rings_prop_of_mvpoly_poly_lem_698 (matrixLinearDef_1116 : MvpolyPolyCoeffStruct60) (val_abs_ne_zero_lem_4 : IsMatrixLinearExistsPred558) (matrixLinearDef_184 : ∀ (k L : Type) [Field k] [CharZero k] [Field L] [IsAlgClosed L] [Algebra k L] (n m : ℕ)
    (D : Fin (n + 1) → Derivation k L L) (y : Fin (n + 1) → L) (g : L), IsTranscendenceBasis k y → (∀ a b, D a (y b) = if a = b then 1 else 0) → 0 < m →
    (∀ (U : ValuationSubring L) (u : Fin (n + 1) → L), u 0 ≠ 0 → U.valuation (u 0) < 1 → (∀ P : MvPolynomial (Fin n) k, P ≠ 0 →
      U.valuation (aeval (fun i => u i.succ) P) = 1) → U.valuation g < U.valuation (matrix_det_prod_eq_lem_42 D u) ^ m) →
    ∀ U : ValuationSubring L, Over k U → U ≠ ⊤ → ∃ ζ, matrix_det_prod_eq_lem_42 D ζ ≠ 0 ∧ U.valuation g < U.valuation (matrix_det_prod_eq_lem_42 D ζ) ^ m)
    {σ : Type} [Fintype σ] [DecidableEq σ] {z : σ → K} {D : σ → Derivation k K K} (f : ArtinGaloisNs1316 z D) (matrixLinearDef_936 : g ≠ 0)
    (G : ∀ O, MatrixLinearRingNs4 k O → ∀ π, MatrixLinearNs1134 O π → ArtinGaloisNs1958 D O (m + 1) (g * π ^ m) 1) (O : ValuationSubring K) (o : Over k O) :
    ∃ (l : ℕ) (e : Fin l → K) (h : σ → K), (∀ j, e j ∈ O) ∧ (∀ i, MatrixLinearNs2886 e (h i)) ∧ g = (∏ j, e j) * (IsDerivExistsPred14 D h / ∏ c, h c) ^ (m + 1) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin σ
  have j : ∀ u, IsDerivExistsPred14 (D ∘ e.symm) (u ∘ e.symm) = IsDerivExistsPred14 D u := fun u => Matrix.det_submatrix_equiv_self e.symm (.of fun a b => D a (u b))
  have f' : ArtinGaloisNs1316 (z ∘ e.symm) (D ∘ e.symm) := ⟨f.fg, f.tb.comp_equiv _, fun a b => (f.dual _ _).trans (if_congr e.symm.apply_eq_iff_eq rfl rfl)⟩
  have G' : ∀ O, MatrixLinearRingNs4 k O → ∀ π, MatrixLinearNs1134 O π → ArtinGaloisNs1958 (D ∘ e.symm) O (m + 1) (g * π ^ m) 1 := fun O d π u =>
    (G O d π u).elim fun u h => ⟨u ∘ e.symm, fun _ => h.1 _, (j u).symm ▸ h.2⟩
  obtain ⟨ι, _, ε, h, p, r, s⟩ := fin (m := m) f' matrixLinearDef_936 (fun V o ne => by
    cases n with
    | zero => exact (ne (eq_top_iff.2 fun x _ => mvpoly_poly_exists_of_ideal_prime_lem V o ((f'.tb.isEmpty_iff_isAlgebraic.1 inferInstance).1 x))).elim
    | succ n =>
      have := charZero_of_injective_algebraMap (algebraMap k K).injective
      choose D' c using fun b => schemes_curves_eq_of_separable_lem (L := AlgebraicClosure K) ((D ∘ e.symm) b)
      exact ideal_prime_eq_zero_lem c (matrixLinearDef_184 k _ n (m + 1) D' _ _ f'.tb.algebraMap_comp (fun a b => (c a _).trans (by rw [f'.dual]; split_ifs <;> simp))
        m.succ_pos (matrixDef_8 matrixLinearDef_1116 val_abs_ne_zero_lem_4 f' c matrixLinearDef_936 G')) o ne) O o
  have a : ∀ i, MatrixLinearNs2886 (ε ∘ (Fintype.equivFin ι).symm) (ε i) := fun i => by
    simpa using MatrixLinearNs2886.gen (e := ε ∘ (Fintype.equivFin ι).symm) (Fintype.equivFin ι i)
  refine ⟨_, ε ∘ (Fintype.equivFin ι).symm, h ∘ e, fun j => (p _).2, fun i => (r _).mvpoly_poly_eq_lem_4 (fun j => (p _).1) a, ?_⟩
  rw [← j, Function.comp_assoc, e.self_comp_symm, show ∏ c, (h ∘ e) c = _ from e.prod_comp h,
    show ∏ j, (ε ∘ (Fintype.equivFin ι).symm) j = _ from (Fintype.equivFin ι).symm.prod_comp ε]
  exact s

end UniformBounds.MatrixLinearNs1384.PolynomialRingsNs1380
