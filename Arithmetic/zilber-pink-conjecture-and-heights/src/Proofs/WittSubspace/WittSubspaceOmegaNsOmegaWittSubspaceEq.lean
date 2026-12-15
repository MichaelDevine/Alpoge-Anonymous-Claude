import Proofs.CoreArithmetic.CoreArithmeticNs2430CoreArithmetic1952
import Proofs.MatrixLinear.MatrixLinearNs2708Zmod206Part2

open Filter
open scoped NNReal BigOperators OnePoint
noncomputable section
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs1650 PlacedTensorLiouville.MatrixLinearNs370

namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702.CoreArithmeticNs2430.WittSubspaceOmegaNs

section Omega
variable {p m : ℕ} [Fact p.Prime] {Ω : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} {κ : ℝ} (X : MatrixLinearNs850 m Ω κ)

private theorem witt_subspace_eq_lem_2068 {n : ConvexMeasureCellNs8 Ω} {y : Ω.F} (h : n.WittSubspacePointsNs4 y) (D : ℕ) (t : (AlgClosureLoc6 p)ˣ) : convexMeasureDef_274 (n.tor p D t) • y = y :=
  convex_measure_eq_lem_7458 fun a => ConvexMeasureCellNs8.convex_measure_iff_lem_206 (h a) _

theorem witt_subspace_eq_lem_1222 {M : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} {φ : Ω.toCoreArithmeticNs170.Hom M.toCoreArithmeticNs170} (h : ConvexMeasureNs826.ConvexMeasureNs748 φ) (D : ℕ) (x : WittSubspaceNs46 p) (y : Ω.F) :
    artin_galois_eq_lem_1890 h (convexMeasureDef_274 (coeffZmodWittDef X.CombinatoricsGraphNs350 D x) • y) = convexMeasureDef_274 (coeffZmodWittDef (fun z => (X.CombinatoricsGraphNs350 z).map h) D x) • artin_galois_eq_lem_1890 h y := by
  rw [convex_measure_eq_lem_1438]
  congr 2
  rw [coeffZmodWittDef, coeffZmodWittDef, map_list_prod, List.map_ofFn]
  exact congrArg (fun f => (List.ofFn f).prod) (funext fun j => witt_subspace_eq_of_zmod_lem_34 X.CombinatoricsGraphNs350 D h _ _)

private theorem witt_teichmuller_eq_lem_46 (hp : p ≠ 2) : WittVector.teichmuller p (-1 : AlgClosureLoc6 p) = -1 := by
  have sq : WittVector.teichmuller p (-1 : AlgClosureLoc6 p) * WittVector.teichmuller p (-1 : AlgClosureLoc6 p) = 1 := by
    rw [← map_mul, neg_one_mul, neg_neg, map_one]
  have h2 : (WittVector.teichmuller p (-1 : AlgClosureLoc6 p) - 1) * (WittVector.teichmuller p (-1 : AlgClosureLoc6 p) + 1) = 0 := by
    rw [mul_add, sub_mul, sub_mul, sq]; ring
  rcases mul_eq_zero.1 h2 with h | h
  · exfalso
    have c := congrArg (fun x : WittSubspaceNs46 p => x.coeff 0) (sub_eq_zero.1 h)
    simp only [WittVector.teichmuller_coeff_zero, WittVector.one_coeff_zero] at c
    have two : (2 : AlgClosureLoc6 p) = 0 := by linear_combination -c
    have core_arithmetic_eq_lem_9458 : ((2 : ℕ) : AlgClosureLoc6 p) = 0 := by exact_mod_cast two
    rw [CharP.cast_eq_zero_iff (AlgClosureLoc6 p) p] at core_arithmetic_eq_lem_9458
    exact hp ((Nat.prime_dvd_prime_iff_eq (Fact.out) Nat.prime_two).1 core_arithmetic_eq_lem_9458)
  · exact eq_neg_of_add_eq_zero_left h

theorem witt_teichmuller_eq_lem_42 (hp : p ≠ 2) (t : AlgClosureLoc6 p) :
    WittVector.teichmuller p (-t) = -WittVector.teichmuller p t := by
  rw [← neg_one_mul, map_mul, witt_teichmuller_eq_lem_46 hp, neg_one_mul]

theorem witt_subspace_eq_lem_72 (D k : ℕ) (t : AlgClosureLoc6 p) : wittSubspaceDef_1002 (D + k) t ^ p ^ k = wittSubspaceDef_1002 D t := by
  apply (iterateFrobeniusEquiv (AlgClosureLoc6 p) p D).injective
  rw [wittSubspaceDef_1002, wittSubspaceDef_1002, RingEquiv.apply_symm_apply, iterateFrobeniusEquiv_apply, iterateFrobenius_def,
    ← pow_mul, ← pow_add, add_comm k D, ← iterateFrobenius_def, ← iterateFrobeniusEquiv_apply,
    RingEquiv.apply_symm_apply]

theorem witt_teichmuller_eq_lem_40 (D : ℕ) (t : AlgClosureLoc6 p) : wittSubspaceDef_1002 D t ^ p ^ D = t := by
  rw [wittSubspaceDef_1002, ← iterateFrobenius_def, ← iterateFrobeniusEquiv_apply, RingEquiv.apply_symm_apply]

theorem witt_teichmuller_eq_lem_34 (D : ℕ) (t : AlgClosureLoc6 p) :
    coeffZmodWittDef X.CombinatoricsGraphNs350 D (WittVector.teichmuller p (wittSubspaceDef_1002 (D + m) t)) = wittZmodDef X.CombinatoricsGraphNs350 D 1 (wittSubspaceDef_1002 D t) := by
  rw [coeffZmodWittDef, List.ofFn_succ, List.prod_cons, List.prod_eq_one, mul_one]
  · simp only [Fin.val_zero, pow_zero, WittVector.teichmuller_coeff_zero, Nat.add_sub_cancel, Nat.sub_zero,
      witt_subspace_eq_lem_72]
  · intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
    rw [Fin.val_succ, WittVector.teichmuller_coeff_pos _ _ _ (Nat.succ_pos _),
      zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero), zmod_eq_lem_292]

theorem zmod_eq_lem_1108 (D : ℕ) (τ : AlgClosureLoc6 p) :
    X.tensorPower D [((2⁻¹ : ZMod (p ^ (m + 1))) • convexMeasureDef_40 1, τ), (-((2⁻¹ : ZMod (p ^ (m + 1))) • convexMeasureDef_40 1), -τ)] =
      convexMeasureDef_274 (wittZmodDef X.CombinatoricsGraphNs350 D 1 τ) • X.ζ (coreArithmeticDef_62 (convexMeasureDef_40 0)) := by
  rw [MatrixLinearNs850.witt_subspace_eq_of_zmod_lem_8, one_mul, MatrixLinearNs850.tensorPower, MatrixLinearNs850.convexMeasureDef_860]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]

theorem witt_subspace_eq_lem_2754 (D : ℕ) (t : (AlgClosureLoc6 p)ˣ) :
    X.tensorPower D [(convexMeasureDef_40 1, (t : AlgClosureLoc6 p))] = convexMeasureDef_274 ((X.matrixLinearDef_216 0).tor p D t)⁻¹ • X.ζ (coreArithmeticDef_62 (convexMeasureDef_40 0 + convexMeasureDef_40 1)) := by
  have hk : (X.matrixLinearDef_216 0).WittSubspacePointsNs4 (X.matrixLinearDef_216 0).up := (X.abs_ne_zero_lem_298 _ _).1
  rw [MatrixLinearNs850.tensorPower, MatrixLinearNs850.convexMeasureDef_860]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rw [MatrixLinearNs850.artinGaloisDef_1432, dite_eq_right t.ne_zero]
  simp only [Units.mk0_val, mul_smul]
  rw [← X.matrix_linear_eq_lem_11110, witt_subspace_eq_lem_2068 hk, X.matrix_linear_eq_lem_11110, X.matrix_linear_eq_lem_3236 _ (.inl (Submodule.fg_span_singleton _)), submodule_eq_lem_302, matrix_linear_eq_lem_12624]
  congr 3
  simp

private theorem zmod_dvd_lem_18 {k : ℕ} {x y z : ZMod (p ^ k)} (h : x - y - z = 0) :
    (p : WittSubspaceNs46 p) ^ k ∣ (x.val : WittSubspaceNs46 p) - y.val - z.val := by
  have hz : (((x.val : ℤ) - y.val - z.val : ℤ) : ZMod (p ^ k)) = 0 := by
    push_cast
    simpa only [ZMod.natCast_val, ZMod.cast_id', id] using h
  obtain ⟨c, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ k)).1 hz
  refine ⟨(c : WittSubspaceNs46 p), ?_⟩
  have e := congrArg (Int.cast : ℤ → WittSubspaceNs46 p) hc
  push_cast at e
  exact e

theorem zmod_prop_lem_60 (hp : p ≠ 2) (t : AlgClosureLoc6 p) :
    (wittTeichmullerDef_2 [((2⁻¹ : ZMod (p ^ (m + 1))) • (convexMeasureDef_40 1 : IsSubmoduleIffPred42 p m), t), (-((2⁻¹ : ZMod (p ^ (m + 1))) • convexMeasureDef_40 1), -t)]).IsAbsEqPred2
      (m + 1) (wittTeichmullerDef_2 [((convexMeasureDef_40 1 : IsSubmoduleIffPred42 p m), t)]) := by
  have two : (2 : ZMod (p ^ (m + 1))) * 2⁻¹ = 1 := by
    have core_arithmetic_eq_of_prime_lem_4 : Nat.Coprime 2 (p ^ (m + 1)) :=
      Nat.Coprime.pow_right _ ((Nat.coprime_primes Nat.prime_two Fact.out).2 (Ne.symm hp))
    exact ZMod.mul_inv_of_unit _ (ZMod.unitOfCoprime 2 core_arithmetic_eq_of_prime_lem_4).isUnit
  intro l
  simp only [wittTeichmullerDef_2, mvpolyPolyMvpolyDef_18, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, Finsupp.mapRange_apply, smul_eq_mul,
    witt_teichmuller_eq_lem_42 hp, neg_mul]
  have d := zmod_dvd_lem_18 (p := p) (x := ((2⁻¹ : ZMod (p ^ (m + 1))) • convexMeasureDef_40 1 : IsSubmoduleIffPred42 p m) l)
    (y := (-((2⁻¹ : ZMod (p ^ (m + 1))) • convexMeasureDef_40 1) : IsSubmoduleIffPred42 p m) l) (z := (convexMeasureDef_40 1 : IsSubmoduleIffPred42 p m) l) (by
      simp only [Finsupp.smul_apply, Finsupp.coe_neg, Pi.neg_apply, smul_eq_mul, sub_neg_eq_add]
      linear_combination (convexMeasureDef_40 1 : IsSubmoduleIffPred42 p m) l * two)
  convert dvd_mul_of_dvd_right d (WittVector.teichmuller p t) using 1
  simp only [Finsupp.smul_apply, smul_eq_mul]
  ring

omit [Fact p.Prime] in
private theorem submodule_eq_lem_382 {u v : IsSubmoduleIffPred42 p m} {i : ℕ} (hu : u i = 1) (core_arithmetic_eq_lem_15176 : v i = 0) : coreArithmeticDef_62 u ⊓ coreArithmeticDef_62 v = ⊥ := by
  rw [Submodule.eq_bot_iff]
  rintro x ⟨hx, hx'⟩
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
  obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.1 hx'
  have e := congrArg (· i) hd
  simp only [Finsupp.smul_apply, hu, core_arithmetic_eq_lem_15176, smul_eq_mul, mul_zero, mul_one] at e
  rw [← e, zero_smul]

private theorem witt_subspace_eq_lem_1744 {u v : IsSubmoduleIffPred42 p m} {i : ℕ} (hu : u i = 1) (core_arithmetic_eq_lem_15176 : v i = 0) :
    X.ζ (coreArithmeticDef_62 u ⊔ coreArithmeticDef_62 v) = X.ζ (coreArithmeticDef_62 u) ⊞₂ X.ζ (coreArithmeticDef_62 v) := by
  rw [X.witt_subspace_eq_of_mvpoly_poly_lem_350.mod _ _ (.inl (Submodule.fg_span_singleton _)) (.inl (Submodule.fg_span_singleton _)),
    submodule_eq_lem_382 hu core_arithmetic_eq_lem_15176, X.witt_subspace_eq_of_mvpoly_poly_lem_350.bot, convex_measure_eq_lem_2852]

theorem zmod_eq_lem_268 {a b : ℕ} (h : a ≠ b) (s : ZMod (p ^ (m + 1))) :
    MatrixLinearNs2708.MatrixLinearNs1182 X a b s = X.ζ (coreArithmeticDef_62 (convexMeasureDef_40 a + s • convexMeasureDef_40 b)) ⊞₂ X.ζ (coreArithmeticDef_62 ((p : ZMod (p ^ (m + 1))) • convexMeasureDef_40 b)) := by
  rw [MatrixLinearNs2708.MatrixLinearNs1182, absDef_232, pow_zero, one_smul, zero_add, pow_one, ← Nat.cast_smul_eq_nsmul (ZMod (p ^ (m + 1)))]
  exact witt_subspace_eq_lem_1744 X (i := a) (by simp [h.symm]) (by simp [h.symm])

private theorem witt_subspace_eq_lem_2058 {a b : ℕ} (h : a ≠ b) : MatrixLinearNs2708.coreArithmeticDef_20 X a b ((0 : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p)) =
    MatrixLinearNs2708.MatrixLinearNs1182 X a b 0 ⊞₂ (MatrixLinearNs2708.zmodDef_206 X a b).up := by
  obtain ⟨g, h₀, h₁⟩ := matrix_linear_ne_zero_lem_24 (p := p) (m := m) h
  have fib := X.witt_subspace_eq_of_mvpoly_poly_lem_350.zmod_fld_6 g 0
  rw [MatrixLinearNs2708.matrix_linear_eq_of_zmod_lem_14 h₀ h₁, MatrixLinearNs2708.matrix_linear_eq_of_zmod_lem_14 h₀ h₁, h₀, h₁, ZMod.val_zero, Nat.cast_zero, convex_measure_eq_lem_5090,
    ← MatrixLinearNs2708.zmod_eq_lem_656 X h] at fib
  have zero : linear_recurrence_le_lem (K := AlgClosureLoc6 p) p ((0 : ZMod p) : OnePoint (ZMod p)) = (0 : AlgClosureLoc6 p) :=
    congrArg OnePoint.some (map_zero (algebraMap (ZMod p) (AlgClosureLoc6 p)))
  rwa [zero] at fib

theorem zmod_eq_lem_756 : MatrixLinearNs2708.matrixLinearDef X 0 1 ((0 : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p)) =
    X.ζ (coreArithmeticDef_62 (convexMeasureDef_40 0)) ⊞₂ X.ζ (coreArithmeticDef_62 ((p : ZMod (p ^ (m + 1))) • convexMeasureDef_40 1)) := by
  have e := (MatrixLinearNs2708.zmodDef_206 X 0 1).matrix_linear_eq_lem_3368.witt_subspace_prop_lem_2 (MatrixLinearNs2708.matrix_linear_eq_lem_13240 X zero_ne_one _)
    (MatrixLinearNs2708.matrix_linear_eq_of_zmod_lem_120 X zero_ne_one 0) ((MatrixLinearNs2708.matrix_linear_eq_lem_8898 X zero_ne_one _).symm.trans (witt_subspace_eq_lem_2058 X zero_ne_one))
  rw [e, zmod_eq_lem_268 X zero_ne_one, zero_smul, add_zero]

omit [Fact p.Prime] in
private theorem witt_subspace_le_lem_16 : (absDef_232 0 0 1 1 : CoreArithmeticNs3798 p m) = absDef_232 0 1 0 1 := by
  have key : ∀ a b : ℕ, (absDef_232 0 a b 1 : CoreArithmeticNs3798 p m) ≤ absDef_232 0 b a 1 := fun a b => by
    simp only [absDef_232, pow_zero, one_smul, zero_add, pow_one]
    have e : (convexMeasureDef_40 a + convexMeasureDef_40 b : IsSubmoduleIffPred42 p m) = convexMeasureDef_40 b + convexMeasureDef_40 a := add_comm _ _
    have hm : (p • convexMeasureDef_40 b : IsSubmoduleIffPred42 p m) = p • (convexMeasureDef_40 b + convexMeasureDef_40 a) + -(p • convexMeasureDef_40 a) := by rw [smul_add]; abel
    refine sup_le ((Submodule.span_singleton_le_iff_mem _ _).2 (Submodule.mem_sup_left
      (e ▸ Submodule.mem_span_singleton_self _)))
      ((Submodule.span_singleton_le_iff_mem _ _).2 (hm ▸ Submodule.add_mem _
        (Submodule.mem_sup_left (nsmul_mem (Submodule.mem_span_singleton_self _) p))
        (Submodule.mem_sup_right (neg_mem (Submodule.mem_span_singleton_self _)))))
  exact le_antisymm (key 0 1) (key 1 0)

private theorem witt_subspace_eq_lem_2298 : MatrixLinearNs2708.MatrixLinearNs1182 X 0 1 1 = MatrixLinearNs2708.MatrixLinearNs1182 X 1 0 1 := by
  rw [MatrixLinearNs2708.MatrixLinearNs1182, MatrixLinearNs2708.MatrixLinearNs1182, witt_subspace_le_lem_16]

private theorem witt_subspace_eq_lem_906 : MatrixLinearNs2708.coreArithmeticDef_20 X 0 1 ∞ = MatrixLinearNs2708.coreArithmeticDef_20 X 1 0 ((0 : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p)) := by
  classical
  let γ : GL (Fin 2) (AlgClosureLoc6 p) := Matrix.GeneralLinearGroup.mkOfDetNeZero !![0, 1; 1, 0] (by simp)
  have e₀ : γ • ((0 : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p)) = ∞ := by simp [γ, OnePoint.smul_some_eq_ite]
  have e₁ : γ • ((1 : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p)) = (1 : AlgClosureLoc6 p) := by simp [γ, OnePoint.smul_some_eq_ite]
  have e : γ • (∞ : OnePoint (AlgClosureLoc6 p)) = (0 : AlgClosureLoc6 p) := by simp [γ, OnePoint.smul_infty_eq_ite]
  have nodes : (primeDef_168 p).image (γ • ·) = primeDef_168 p := by
    simp only [primeDef_168, Finset.image_insert, Finset.image_singleton, e₀, e₁, e]
    ext v; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  rw [MatrixLinearNs2708.coreArithmeticDef_20, MatrixLinearNs2708.coreArithmeticDef_20, MatrixLinearNs2708.coreArithmeticDef_844, MatrixLinearNs2708.coreArithmeticDef_844,
    ← convex_measure_eq_lem_5206 p _ (primeDef_210 _ _ _) ∞ γ, nodes, e]
  refine convex_measure_eq_zero_lem_892 p _ _ _ _ (MatrixLinearNs2708.core_arithmetic_iff_lem_1050.2 ⟨?_, ?_, ?_⟩)
  · rw [inv_smul_eq_iff.2 e.symm, MatrixLinearNs2708.core_arithmetic_eq_lem_1450, MatrixLinearNs2708.core_arithmetic_eq_lem_8316]
  · rw [inv_smul_eq_iff.2 e₁.symm, MatrixLinearNs2708.core_arithmetic_eq_lem_11588, MatrixLinearNs2708.core_arithmetic_eq_lem_11588, witt_subspace_eq_lem_2298]
  · rw [inv_smul_eq_iff.2 e₀.symm, MatrixLinearNs2708.core_arithmetic_eq_lem_8316, MatrixLinearNs2708.core_arithmetic_eq_lem_1450]

theorem zmod_eq_lem_248 : MatrixLinearNs2708.matrixLinearDef X 0 1 ∞ = X.ζ (coreArithmeticDef_62 (convexMeasureDef_40 1)) ⊞₂ X.ζ (coreArithmeticDef_62 ((p : ZMod (p ^ (m + 1))) • convexMeasureDef_40 0)) := by
  have core_arithmetic_eq_lem_15176 : MatrixLinearNs2708.zmodDef_206 X 1 0 = MatrixLinearNs2708.zmodDef_206 X 0 1 := by
    simp only [MatrixLinearNs2708.zmodDef_206, MatrixLinearNs2708.convexMeasureDef_372, add_comm]
  have keep := MatrixLinearNs2708.matrix_linear_eq_of_zmod_lem_120 X one_ne_zero 0
  have matrix_linear_eq_lem_2540 := witt_subspace_eq_lem_2058 X one_ne_zero
  rw [core_arithmetic_eq_lem_15176] at keep matrix_linear_eq_lem_2540
  have e := (MatrixLinearNs2708.zmodDef_206 X 0 1).matrix_linear_eq_lem_3368.witt_subspace_prop_lem_2 (MatrixLinearNs2708.matrix_linear_eq_lem_13240 X zero_ne_one _) keep
    ((MatrixLinearNs2708.matrix_linear_eq_lem_8898 X zero_ne_one _).symm.trans ((witt_subspace_eq_lem_906 X).trans matrix_linear_eq_lem_2540))
  rw [e, zmod_eq_lem_268 X one_ne_zero, zero_smul, add_zero]

private theorem witt_subspace_eq_lem_376 {n : ConvexMeasureCellNs8 Ω} {y : Ω.F} (h : n.WittSubspacePointsNs4 y) (D : ℕ) (t : (AlgClosureLoc6 p)ˣ) :
    convexMeasureDef_274 (n.tor p D t)⁻¹ • y = y := by
  rw [map_inv, inv_smul_eq_iff, witt_subspace_eq_lem_2068 h]

theorem witt_teichmuller_zmod_eq_lem (hp : p ≠ 2) (hX : IsWittSubspaceEventuallyPred4 X) (t : (AlgClosureLoc6 p)ˣ) :
    IsPrimeEventuallyPred8 p (fun D => convexMeasureDef_274 (coeffZmodWittDef X.CombinatoricsGraphNs350 D (WittVector.teichmuller p (wittSubspaceDef_1002 (D + m) (t : AlgClosureLoc6 p)))) •
        X.ζ (coreArithmeticDef_62 (convexMeasureDef_40 0)) ⊞₂ X.ζ (coreArithmeticDef_62 ((p : ZMod (p ^ (m + 1))) • convexMeasureDef_40 1))) (MatrixLinearNs2708.matrixLinearDef X 0 1 (t : AlgClosureLoc6 p)) := by
  have h_zmod_hyp_30 : (X.matrixLinearDef_216 0).WittSubspacePointsNs4 (X.ζ (coreArithmeticDef_62 ((p : ZMod (p ^ (m + 1))) • convexMeasureDef_40 1))) := by
    rw [← X.matrix_linear_eq_lem_8248]
    exact X.submodule_eq_lem_84 0 (.inl (Submodule.fg_span_singleton _))
      ((Submodule.span_singleton_le_iff_mem _ _).2 (zmod_iff_lem_72.2 (by simp)))
  obtain ⟨c, hc⟩ := hX [((2⁻¹ : ZMod (p ^ (m + 1))) • (convexMeasureDef_40 1 : IsSubmoduleIffPred42 p m), (t : AlgClosureLoc6 p)),
    (-((2⁻¹ : ZMod (p ^ (m + 1))) • convexMeasureDef_40 1), -(t : AlgClosureLoc6 p))] [((convexMeasureDef_40 1 : IsSubmoduleIffPred42 p m), (t : AlgClosureLoc6 p))] (by simp) (by simp)
    (zmod_prop_lem_60 hp t)
  refine ⟨c + 3, hc.mono fun D hD => ?_⟩
  have sum_ne_zero_of_abs_lem := convex_measure_prop_lem_1634 (MatrixLinearNs2708.matrix_linear_eq_zero_lem_1416 X 0) (MatrixLinearNs2708.matrix_linear_eq_lem_9832 X zero_ne_one) D (wittSubspaceDef_788 D t)
  have e : ((wittSubspaceDef_788 D t : (AlgClosureLoc6 p)ˣ) : AlgClosureLoc6 p) = wittSubspaceDef_1002 D t := rfl
  have hR : convexMeasureDef_274 ((X.matrixLinearDef_216 0).tor p D (wittSubspaceDef_788 D t))⁻¹ • MatrixLinearNs2708.MatrixLinearNs1182 X 0 1 1 =
      X.tensorPower D [((convexMeasureDef_40 1 : IsSubmoduleIffPred42 p m), ((wittSubspaceDef_788 D t : (AlgClosureLoc6 p)ˣ) : AlgClosureLoc6 p))] ⊞₂ X.ζ (coreArithmeticDef_62 ((p : ZMod (p ^ (m + 1))) • convexMeasureDef_40 1)) := by
    rw [zmod_eq_lem_268 X zero_ne_one, one_smul, ConvexMeasureLatticeNs.convex_measure_eq_lem_5054, witt_subspace_eq_lem_376 h_zmod_hyp_30, witt_subspace_eq_lem_2754]
  rw [e, witt_teichmuller_eq_lem_40, hR] at sum_ne_zero_of_abs_lem
  have hw : X.tensorPower D (wittSubspaceDef_346 D [((2⁻¹ : ZMod (p ^ (m + 1))) • (convexMeasureDef_40 1 : IsSubmoduleIffPred42 p m), (t : AlgClosureLoc6 p)),
      (-((2⁻¹ : ZMod (p ^ (m + 1))) • convexMeasureDef_40 1), -(t : AlgClosureLoc6 p))]) =
      convexMeasureDef_274 (coeffZmodWittDef X.CombinatoricsGraphNs350 D (WittVector.teichmuller p (wittSubspaceDef_1002 (D + m) (t : AlgClosureLoc6 p)))) • X.ζ (coreArithmeticDef_62 (convexMeasureDef_40 0)) := by
    rw [witt_teichmuller_eq_lem_34, ← zmod_eq_lem_1108]
    simp [wittSubspaceDef_346, wittSubspaceDef_1002]
  rw [hw] at hD
  have key := (hD.box (MatrixLinearExpansionNs.core_arithmetic_eq_lem_114 (X.ζ (coreArithmeticDef_62 ((p : ZMod (p ^ (m + 1))) • convexMeasureDef_40 1))) le_rfl)).trans sum_ne_zero_of_abs_lem.symm
  refine key.mono (le_of_eq ?_)
  simp only [add_zero, add_div]

end Omega
end Arithmetic2.AllDegreesForm.WittSubspaceNs702.CoreArithmeticNs2430.WittSubspaceOmegaNs
