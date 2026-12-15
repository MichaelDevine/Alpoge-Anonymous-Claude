import Proofs.PolynomialRings.PolynomialRingsNs1528CoreArithmetic12
import Proofs.PolynomialRings.CoreArithmeticNs1970PolynomialRingsExists
import Proofs.PolynomialRings.PolynomialRingsNs1528MvpolyPolyExists
set_option autoImplicit false

open MvPolynomial Matrix CanonicalHeights.P.PolynomialRingsNs1528 in
open ArtinGaloisNs3042 (polyIdealPrimeDef affineHeight WittSubspaceNs70) in
open MatrixLinearNs2160 (matrix_linear_exists_lem_20) in
theorem CanonicalHeights.P.artin_galois_eq_lem_5610 (det_eq_lem_278 : CoreArithmeticNs1970.IsDetExistsPred32) (he : CanonicalHeights.wittDef) (hk : CanonicalHeights.IsMatrixLinearExistsPred430) (ql : CanonicalHeights.ArtinGaloisRelNs) (mod : CanonicalHeights.ArtinGaloisStruct8) (core_arithmetic_eq_lem_8388 : CanonicalHeights.IsMatrixLinearLePred122) : CanonicalHeights.IsDiscrFinrankMatrixExistsPred10 := by
  intro ι T D _ _ _ k R β x ξ τ m g k₁ _ F κ ω h_eq_hyp_9304 MatrixLinearNs2412 hF dg deriv_norm_integral_le_lem_2 lo
  classical
  obtain ⟨L, G, E, -⟩ := mod ι T D k R β x ξ τ m
  obtain ⟨core_arithmetic_eq_lem_23704, up⟩ := core_arithmetic_eq_lem_8388 ι T D k R β x ξ τ m L G E
  obtain ⟨l1, -, sqrtNormIntegralDef⟩ := m.le
  obtain ⟨M, hM⟩ : ∃ M, Fintype.card ι = M + 1 := ⟨Fintype.card ι - 1, by omega⟩
  have n1 : 1 ≤ M := by omega
  have polynomial_rings_not_lem_24 : M + 4 ≤ κ := by omega
  have convexMeasureDef_106 : β ≤ κ := by omega
  have polynomial_rings_le_lem_1608 : 2 ≤ κ := by omega
  obtain ⟨ε⟩ : Nonempty (ι ≃ Fin (M + 1)) := ⟨Fintype.equivFinOfCardEq hM⟩
  obtain ⟨A, hA⟩ : ∃ A : (ι → Q) ≃ₗ[Q] Fin (M + 1) → Q, ∀ v, A v = g v ∘ ε.symm := ⟨g.trans (LinearEquiv.funCongrLeft Q Q ε.symm), fun _ => rfl⟩
  have hh : ∀ z : Fin (M + 1) → Q, affineHeight z = ht z := fun z =>
    (ArtinGaloisNs3042.matrix_linear_exists_lem_724 (WittSubspaceNs70.gen z) fun i => ⟨z i, WittSubspaceNs70.witt_subspace_mem_lem_370 z i⟩).trans (he _ _ (algebraMap (WittSubspaceNs70.gen z).F Q) fun i => ⟨z i, WittSubspaceNs70.witt_subspace_mem_lem_370 z i⟩).symm
  obtain ⟨F', f1, f2, linear_recurrence_eq_lem_228⟩ := matrix_linear_eq_lem_14106 ε (y := fun a => g (x a)) MatrixLinearNs2412 hF
  simp only [← hA] at f2
  replace f2 : ∀ a, ∃ c' ≠ (0 : Q), ∀ c : Q, matrix_linear_exists_lem_20 F' (c • A (x a)) = (c ^ 4 * c') • A (x (2 • a)) := f2
  have sumDef_200 : ∀ a, A (x a) ≠ 0 := fun a => A.map_ne_zero_iff.2 (E.convexMeasureDef_696.ne a)
  obtain ⟨p1, p2, core_arithmetic_ne_zero_lem_70⟩ := matrix_linear_eq_of_mvpoly_poly_lem_274 A m.matrix_linear_eq_of_mvpoly_poly_lem_274
  obtain ⟨I, hI, v⟩ : ∃ I : Ideal (MatrixLinearNs2160.ArtinGaloisNs1316 M Q), ArtinGaloisNs3042.Hom I ∧ ∀ P, P ∈ I ↔ PolynomialRingsNs2168 (A ∘ x) P :=
    ⟨MatrixLinearNs2160.PolynomialRingsNs6.matrix_det_eq_lem_252 (Set.range (A ∘ x)), MatrixLinearNs2160.PolynomialRingsNs6.poly_tot_deg_sum_eq_zero_lem _, fun P => MatrixLinearNs2160.PolynomialRingsNs6.mvpoly_poly_submodule_eq_zero_lem.trans Set.forall_mem_range⟩
  have matrix_linear_le_lem_2040 : ∀ a (c : Q), I ≤ polyIdealPrimeDef Q (c • A (x a)) := fun a c P b => (v P).1 b a c
  have polynomial_rings_le_lem_1078 : ∀ z, (∀ P ∈ I, P.totalDegree ≤ κ → eval z P = 0) → ∃ a, ∃ c : Q, z = c • A (x a) := fun z h =>
    core_arithmetic_prop_lem_2 A m.cut 0 z fun P a b => h P ((v P).2 a) (b.totalDegree_le.trans convexMeasureDef_106)
  have core_arithmetic_le_lem_1400 : ∀ z, I ≤ polyIdealPrimeDef Q z → ∃ a, ∃ c : Q, z = c • A (x a) := fun z h => polynomial_rings_le_lem_1078 z fun P a _ => h a
  have li : ∀ P ∈ I, P.IsHomogeneous 1 → P = 0 := fun P a => p2 P ((v P).1 a)
  have pr : I.IsPrime := ⟨fun t => X_ne_zero 0 (li _ (t.ge trivial) (isHomogeneous_X _ _)), fun a => by simp only [v] at a ⊢; exact p1 _ _ a⟩
  obtain ⟨d, d0, matrixLinearDef_510⟩ := polynomial_rings_lt_of_ideal_prime_lem_2 hI n1 li fun P a => (v P).2 fun z c => a _ (matrix_linear_le_lem_2040 z c)
  have nd : ∀ z : MatrixLinearNs2554.MatrixLinearStruct196 M, I ≤ polyIdealPrimeDef Q z → matrix_linear_exists_lem_20 F' z = 0 → z = 0 := fun z h u => by
    obtain ⟨a, c, rfl⟩ := core_arithmetic_le_lem_1400 z h
    obtain ⟨c', c0, e⟩ := f2 a
    rw [e, smul_eq_zero, mul_eq_zero] at u
    rw [(pow_eq_zero_iff four_ne_zero).1 ((u.resolve_right (sumDef_200 _)).resolve_right c0), zero_smul]
  obtain ⟨S, rfl, rfl⟩ : ∃ S : CoreArithmeticNs1970.PolynomialRingsNs2078 M d 4, S.I = I ∧ S.F = F' := ⟨⟨by decide, d0, I, pr, hI, matrixLinearDef_510, F', f1, fun P a => (v _).2 fun z c => by
    obtain ⟨c', -, e⟩ := f2 z
    exact (aeval_bind₁ (c • A (x z)) F' P).trans ((congrArg (aeval · P) (e c)).trans (matrix_linear_le_lem_2040 _ _ a)), nd⟩, rfl, rfl⟩
  have IsMatrixLinearLePred76 : S.CombinatoricsGraphNs978 := ⟨li, fun L _ _ x φ V hx t _ b _ a m => by
    obtain ⟨n, c, c1, c2⟩ := CanonicalHeights.P.PolynomialRingsNs1528.mvpoly_poly_exists_of_val_lem (b a m)
    obtain ⟨P, Q, rfl⟩ := (IntermediateField.mem_adjoin_range_iff _ _ _).1 (t.ge (IntermediateField.mem_top (x := a)))
    by_cases CoreArithmeticNs3418 : aeval x Q = 0
    · rw [CoreArithmeticNs3418, div_zero]; exact zero_mem _
    obtain ⟨T, t1, t2⟩ := core_arithmetic_ne_zero_lem_70 P Q n c (fun u => CoreArithmeticNs3418 (hx.ge ((v Q).2 u))) c1 ((v _).1 (hx.le (by
      rw [polyIdealPrimeDef, RingHom.mem_ker, ← zero_mul (aeval x Q ^ n), ← c2, add_mul, Finset.sum_mul, ← mul_pow, div_mul_cancel₀ _ CoreArithmeticNs3418]
      simp only [map_add, map_pow, map_sum, map_mul]
      refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
      rw [← pow_mul_pow_sub (aeval x Q) i.2.le, mul_assoc (aeval x (c i)) ((_ / _) ^ _), ← mul_assoc ((_ / _) ^ i.1), ← mul_pow,
        div_mul_cancel₀ _ CoreArithmeticNs3418, ← mul_assoc])))
    rw [(div_eq_iff CoreArithmeticNs3418).2 (show _ = aeval x T * _ by simpa [sub_eq_zero] using RingHom.mem_ker.1 (hx.ge ((v _).2 t2)))]
    exact MatrixLinearNs2160.MatrixLinearNs70.submodule_mem_of_mvpoly_poly_lem_2 t1 x⟩
  let π : CoreArithmeticNs1970.MatrixLinearNs16 := ⟨⟨k₁, inferInstance⟩, ω, PolynomialRingsNs1528.mvpoly_poly_eq_lem k₁ dg⟩
  have H := @det_eq_lem_278 π M d 4 κ S polynomial_rings_le_lem_1608
  generalize ack 7 κ = B at H deriv_norm_integral_le_lem_2 lo ⊢
  have s : ∀ a {c : Q}, c ≠ 0 → ∀ l : ℕ, CoreArithmeticNs1970.PolynomialRingsNs1906 (matrix_linear_exists_lem_20 S.F) 4 l (c • A (x a)) ↔ l * coeff_sum_mem_lem_80 (ht ∘ x) a ≤ ω := fun a c c0 l => by
    rw [← idealIdealDef A hk ql core_arithmetic_eq_lem_23704 up f2 a c0 l ω]
    exact exists_congr fun C => forall_congr' fun n => (congrArg (fun t => (l : ℝ) * t ≤ ω * (4 : ℕ) ^ n + C) (hh _)).to_iff
  have pt : ∀ a (l : ℕ), ArtinGaloisNs2824 k₁ (g (x a)) → l * coeff_sum_mem_lem_80 (ht ∘ x) a ≤ ω → ∃ c ≠ (0 : Q), c • A (x a) ∈ S.P l := fun a l ⟨y, hy, c, c0, e⟩ h =>
    ⟨c⁻¹, inv_ne_zero c0, smul_ne_zero (inv_ne_zero c0) (sumDef_200 a), matrix_linear_le_lem_2040 _ _, fun j => ⟨⟨_, hy (ε.symm j)⟩, by
      rw [hA, e]
      exact inv_mul_cancel_left₀ c0 _⟩, (s a (inv_ne_zero c0) l).2 h⟩
  obtain ⟨u, u0, hu⟩ := H ⟨polynomial_rings_not_lem_24, fun z h => by obtain ⟨a, c, rfl⟩ := polynomial_rings_le_lem_1078 z h; exact matrix_linear_le_lem_2040 a c, fun z a => ⟨1, by
      rw [one_smul]
      exact ⟨mt (nd z a.2.1) a.1, MatrixLinearNs2160.ArtinGaloisNs2846.artin_galois_le_lem_2412 S.maps a.2.1, fun j => ⟨⟨_, linear_recurrence_eq_lem_228 z (fun i => (a.2.2.1 i).elim fun q e => e ▸ q.2) j⟩, rfl⟩, CoreArithmeticNs1970.PolynomialRingsNs1906.mvpoly_poly_eq_lem_20⟩⟩,
    fun P ⟨a, e, b, c⟩ => by
      by_contra! n
      have sc : ∀ (t : Q) z, eval (t • z) P = t ^ e * eval z P := fun t z => MatrixLinearNs2160.PolynomialRingsNs6.polynomial_rings_eq_of_mvpoly_poly_lem_856 c t z
      refine a ((v P).2 fun z t => (sc t _).trans (mul_eq_zero_of_right _ (den A E.convexMeasureDef_696.ne deriv_norm_integral_le_lem_2 b c (fun w o => ?_) z)))
      obtain ⟨t, t0, h⟩ := pt w B o.1 o.2
      exact (mul_eq_zero.1 ((sc t _).symm.trans (n _ h))).resolve_left (pow_ne_zero _ t0), dg⟩ IsMatrixLinearLePred76 fun z a => by
    obtain ⟨b, c, rfl⟩ := core_arithmetic_le_lem_1400 z a.2.1
    have c0 := left_ne_zero_of_smul a.1
    rw [one_mulVec, ArtinGaloisNs3042.witt_subspace_eq_lem_554 _ c0, hh, hA, PolynomialRingsNs1528.linear_recurrence_eq_of_computable_lem hk]
    exact lo b (by simpa only [Nat.cast_one, one_mul] using (s b c0 1).1 a.2.2.2)
  obtain ⟨g', hg⟩ := abs_le_of_sum_lem A hk ε u0
  refine ⟨g', fun a o h => ?_⟩
  obtain ⟨c, c0, w⟩ := pt a 1 o (by rwa [Nat.cast_one, one_mul])
  rw [hg _ c c0, ← hh]
  exact hu _ w
