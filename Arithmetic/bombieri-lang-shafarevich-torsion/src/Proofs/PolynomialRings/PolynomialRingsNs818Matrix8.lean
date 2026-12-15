import Proofs.MatrixLinear.UniformBoundsArtinGaloisNs1316
import Proofs.MatrixLinear.MatrixLinearNs1344ExistsMvpolyPoly
import Proofs.MatrixLinear.PolynomialRingsNs818ExistsMvpolyPoly
set_option autoImplicit false

namespace UniformBounds.MatrixLinearNs176.PolynomialRingsNs818
open MvPolynomial IntermediateField Set MatrixLinearNs2160.MatrixLinearNs718.J MatrixLinearNs2160.Val ArtinGaloisNs3042
variable {k K L : Type} [Field k] [CharZero k] [Field K] [Field L] [Algebra k K] [Algebra k L] {n m : ℕ} {g : K}

theorem matrixDef_8 (matrixLinearDef_1116 : MvpolyPolyCoeffStruct60) (val_abs_ne_zero_lem_4 : IsMatrixLinearExistsPred558) [Algebra K L] [IsScalarTower k K L] [Algebra.IsAlgebraic K L] {z : Fin (n + 1) → K} {D : Fin (n + 1) → Derivation k K K}
    (f : ArtinGaloisNs1316 z D) {D' : Fin (n + 1) → Derivation k L L} (c : ∀ b a, D' b (algebraMap K L a) = algebraMap K L (D b a)) (m0 : 0 < m) (matrixLinearDef_936 : g ≠ 0)
    (G : ArtinGaloisNs636 D m (fun _ => 1) g) (U : ValuationSubring L) (u : Fin (n + 1) → L) (u0 : u 0 ≠ 0) (p : U.valuation (u 0) < 1)
    (q : ∀ P : MvPolynomial (Fin n) k, P ≠ 0 → U.valuation (aeval (fun i => u i.succ) P) = 1) : U.valuation (algebraMap K L g) < U.valuation (matrix_det_prod_eq_lem_42 D' u) ^ m := by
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
  obtain ⟨w, h_mem_hyp_434, h⟩ := G _ ⟨GT.MatrixLinearNs1344.val_exists_of_mvpoly_poly_lem (K := K) _ IsConvexMeasureLePred102.1, fun c => show algebraMap K R _ ∈ U.comap _ from IsScalarTower.algebraMap_apply k K R c ▸ IsConvexMeasureLePred102.2 c⟩
  rw [one_mul, ← map_pow] at h
  have h' : U.valuation (algebraMap K L g) ≤ U.valuation (algebraMap K L (IsDerivExistsPred14 D w ^ m)) := (e _ _).1 ((val_mem_lem_58 (algebraMap K R) _ _ _).1 h)
  have l : U.valuation (IsScalarTower.toAlgHom k R L (IsDerivExistsPred14 E (algebraMap K R ∘ w) * v 0)) < 1 := e.lt_one_iff_lt_one.1 ((j E d _).2 h_mem_hyp_434)
  have := tb.isAlgebraic_field
  have := charZero_of_injective_algebraMap (algebraMap k R).injective
  have s : ∀ i : Fin n, U.valuation ((IsScalarTower.toAlgHom k R L ∘ v) i.succ) = 1 := fun i => (congrArg _ (aeval_X _ i).symm).trans (q _ (X_ne_zero i))
  have t : U.valuation (algebraMap K L (IsDerivExistsPred14 D w)) = U.valuation (matrix_det_prod_eq_lem_42 D' (IsScalarTower.toAlgHom k R L ∘ v)) *
      U.valuation (IsScalarTower.toAlgHom k R L (IsDerivExistsPred14 E (algebraMap K R ∘ w) * v 0)) := by
    rw [(schemes_curves_eq_lem_1144 c w).symm.trans (matrix_det_eq_lem_118 d.dual (IsScalarTower.toAlgHom k R L) D' (algebraMap K R ∘ w)), matrix_det_prod_ne_zero_lem (Fin.forall_fin_succ.2 ⟨u0, fun i =>
      (Valuation.pos_iff _).1 (one_pos.trans_eq (s i).symm)⟩), Fin.prod_univ_succ, map_mul, map_mul, map_mul, map_prod, Finset.prod_eq_one fun i _ => s i,
      mul_one, map_mul, map_mul]
    exact (mul_assoc _ _ _).trans ((mul_comm _ _).trans (mul_assoc _ _ _))
  rw [map_pow, map_pow, t] at h'
  exact h'.trans_lt (pow_lt_pow_left₀ (mul_lt_of_lt_one_right (zero_lt_iff.2 (left_ne_zero_of_mul (ne_zero_pow m0.ne'
    ((matrix_linear_iff_lem_1166 ((map_ne_zero _).2 matrixLinearDef_936)).trans_le h').ne'))) l) zero_le m0.ne')

theorem fin (val_abs_ne_zero_lem_4 : IsMatrixLinearExistsPred558) (val_iff_lem_404 : IsMatrixLinearExistsPred654) (val_exists_lem_172 : IsCardValIffPred) {z : Fin n → K} {D : Fin n → Derivation k K K} (f : ArtinGaloisNs1316 z D) (m0 : 0 < m) (G : ArtinGaloisNs636 D m (fun _ => 1) g)
    (st : g ≠ 0 → ∀ O : ValuationSubring K, Over k O → O ≠ ⊤ → ∃ h, O.valuation g < O.valuation (matrix_det_prod_eq_lem_42 D h ^ m)) (O : ValuationSubring K) (o : Over k O) : ArtinGaloisNs1958 D O m g 1 := by
  by_cases matrixLinearDef_936 : g = 0
  · exact ⟨0, fun _ => zero_mem O, by simp [matrixLinearDef_936]⟩
  by_cases ne : O = ⊤
  · refine ⟨z, fun _ => ne.ge (ValuationSubring.mem_top _), ?_⟩
    rw [show IsDerivExistsPred14 D z = 1 from (congrArg _ (Matrix.ext f.dual)).trans Matrix.det_one, map_one, one_pow, mul_one, O.valuation_le_one_iff]
    exact ne.ge (ValuationSubring.mem_top _)
  obtain ⟨_, t⟩ := matrix_linear_exists_lem_8 f.tb o ne
  obtain ⟨V, le, mvpoly_poly_eq_lem_1152, submoduleDef_184⟩ := t.matrix_linear_exists_lem_612
  have o' : Over k V := fun c => le (o c)
  suffices h : ∃ a h, V.valuation a < 1 ∧ V.valuation g ≤ V.valuation (a * matrix_det_prod_eq_lem_42 D h) ^ m from h.elim fun a h => h.elim fun h l => coreArithmeticDef_826 submoduleDef_184 m0 matrixLinearDef_936 l.1 l.2
  by_cases c : ∃ π, MatrixLinearNs1134 V π
  · obtain ⟨π, p0, p1, p2⟩ := c
    have IsConvexMeasureLePred102 : MatrixLinearRingNs4 k V := ⟨val_exists_of_mvpoly_poly_lem V (π := ⟨π, (V.valuation_le_one_iff _).1 p1.le⟩) (fun e => p0 (congrArg Subtype.val e))
      (fun u => p1.ne ((V.valuation_eq_one_iff _).1 u)) fun x x0 => ((submoduleDef_184 π p0 p1).2.2 x fun e => x0 (Subtype.ext e)).elim fun M l =>
        tensorPower V p0 p2 M x x.2 ((map_pow _ _ _).symm.trans_le ((val_le_lem_4 V fun e => x0 (Subtype.ext e)).2 (le ((val_le_lem_4 O fun e => x0 (Subtype.ext e)).1
          ((map_pow _ _ _).trans_le l))))), o'⟩
    obtain h | ⟨u, i, val_iff_lem_160, un⟩ := val_iff_lem_404 k K f.fg _ z D f V IsConvexMeasureLePred102
    · obtain ⟨b, hb⟩ := V.valuation_surjective (max 1 (V.valuation g))
      obtain ⟨u, artinGaloisDef_1218, h⟩ := h (b / π)
      rw [one_mul, pow_one, map_div₀, hb, div_le_iff₀' (matrix_linear_iff_lem_1166 p0)] at h
      rw [matrix_det_prod_ne_zero_lem (tendstoDef_18 ((Valuation.ne_zero_iff _).1 (right_ne_zero_of_mul ((one_pos.trans_le (le_max_left _ _)).trans_le h).ne'))), map_mul] at h
      replace h := max_le_iff.1 (h.trans ((mul_le_mul_right (mul_le_of_le_one_left' ((V.valuation_le_one_iff _).2 (prod_mem fun i _ => artinGaloisDef_1218 i))) _).trans_eq
        (map_mul _ _ _).symm))
      exact ⟨π, u, p1, h.2.trans (le_self_pow₀ h.1 m0.ne')⟩
    · have h := ((val_exists_lem_172 k K f.fg _ z D f V IsConvexMeasureLePred102).2.1 u i m g 1 val_iff_lem_160 un).1 (G V IsConvexMeasureLePred102)
      rw [one_mul, matrix_det_prod_ne_zero_lem val_iff_lem_160.1.1.ne_zero] at h
      refine ⟨_, u, ?_, h⟩
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), map_mul]
      exact mul_lt_one_of_lt_of_le val_iff_lem_160.2.1 ((V.valuation_le_one_iff _).2 (prod_mem fun j _ => (val_abs_ne_zero_lem_4 k K f.fg _ V u i val_iff_lem_160).2.1 j))
  · obtain ⟨h, l⟩ := st matrixLinearDef_936 V o' mvpoly_poly_eq_lem_1152
    have z0 := zero_le.trans_lt l
    obtain ⟨a, -, a1, e⟩ := artin_galois_exists_lem_8 V (fun π p0 p1 => by_contra fun x => c ⟨π, p0, p1, fun a a1 => not_lt.1 fun y => x ⟨a, a1, y⟩⟩) m
      (div_ne_zero matrixLinearDef_936 ((Valuation.pos_iff _).1 z0)) (by rwa [map_div₀, div_lt_one₀ z0])
    exact ⟨a, h, a1, by rwa [map_div₀, div_le_iff₀ z0, map_pow, ← mul_pow, ← map_mul] at e⟩

theorem polynomial_rings_prop_of_mvpoly_poly_lem_362 (matrixLinearDef_1116 : MvpolyPolyCoeffStruct60) (val_abs_ne_zero_lem_4 : IsMatrixLinearExistsPred558) (val_iff_lem_404 : IsMatrixLinearExistsPred654) (val_exists_lem_172 : IsCardValIffPred) (matrixLinearDef_184 : ∀ (k L : Type) [Field k] [CharZero k] [Field L] [IsAlgClosed L] [Algebra k L] (n m : ℕ)
    (D : Fin (n + 1) → Derivation k L L) (y : Fin (n + 1) → L) (g : L), IsTranscendenceBasis k y → (∀ a b, D a (y b) = if a = b then 1 else 0) → 0 < m →
    (∀ (U : ValuationSubring L) (u : Fin (n + 1) → L), u 0 ≠ 0 → U.valuation (u 0) < 1 → (∀ P : MvPolynomial (Fin n) k, P ≠ 0 →
      U.valuation (aeval (fun i => u i.succ) P) = 1) → U.valuation g < U.valuation (matrix_det_prod_eq_lem_42 D u) ^ m) →
    ∀ U : ValuationSubring L, Over k U → U ≠ ⊤ → ∃ ζ, matrix_det_prod_eq_lem_42 D ζ ≠ 0 ∧ U.valuation g < U.valuation (matrix_det_prod_eq_lem_42 D ζ) ^ m) : IsMatrixLinearEqPred1546 := by
  intro k K _ _ _ _ fg σ _ _ z D f m m0 g G O o
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin σ
  have j : ∀ u, IsDerivExistsPred14 (D ∘ e.symm) (u ∘ e.symm) = IsDerivExistsPred14 D u := fun u => Matrix.det_submatrix_equiv_self e.symm (.of fun a b => D a (u b))
  have f' : ArtinGaloisNs1316 (z ∘ e.symm) (D ∘ e.symm) := ⟨fg, f.tb.comp_equiv _, fun a b => (f.dual _ _).trans (if_congr e.symm.apply_eq_iff_eq rfl rfl)⟩
  have G' : ArtinGaloisNs636 (D ∘ e.symm) m (fun _ => 1) g := fun O d => (G O d).elim fun u h => ⟨u ∘ e.symm, fun _ => h.1 _, (j u).symm ▸ h.2⟩
  obtain ⟨u, a, b⟩ := fin val_abs_ne_zero_lem_4 val_iff_lem_404 val_exists_lem_172 f' m0 G' (fun matrixLinearDef_936 V o ne => by
    cases n with
    | zero => exact (ne (eq_top_iff.2 fun x _ => mvpoly_poly_exists_of_ideal_prime_lem V o ((f'.tb.isEmpty_iff_isAlgebraic.1 inferInstance).1 x))).elim
    | succ n =>
      have := charZero_of_injective_algebraMap (algebraMap k K).injective
      choose D' c using fun b => schemes_curves_eq_of_separable_lem (L := AlgebraicClosure K) ((D ∘ e.symm) b)
      exact ideal_prime_eq_zero_lem c (matrixLinearDef_184 k _ n m D' _ _ f'.tb.algebraMap_comp (fun a b => (c a _).trans (by rw [f'.dual]; split_ifs <;> simp)) m0
        (matrixDef_8 matrixLinearDef_1116 val_abs_ne_zero_lem_4 f' c m0 matrixLinearDef_936 G')) o ne) O o
  exact ⟨u ∘ e, fun _ => a _, by rwa [← j, Function.comp_assoc, e.self_comp_symm]⟩

end UniformBounds.MatrixLinearNs176.PolynomialRingsNs818
