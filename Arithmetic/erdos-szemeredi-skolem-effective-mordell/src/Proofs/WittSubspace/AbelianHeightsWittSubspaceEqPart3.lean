module
public import Proofs.WittSubspace.AbelianHeightsWittSubspaceStruct322
public import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticStruct348
public import Proofs.MatrixLinear.AbelianHeightsSchemesCurvesEq
public import Proofs.CoreArithmetic.MatrixLinearNs88CoreArithmetic690

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial Arithmetic2.PolynomialRingsNs260 Arithmetic2.MatrixLinearNs88 TensorProduct

section h_step_hyp_32834

variable {B K ι : Type} [CommRing B] [Field K] [Algebra B K]

instance (h : B) : CommRing (matrixLinearDef_4 K h) := Subalgebra.toCommRing _
instance (h : B) : Algebra B (matrixLinearDef_4 K h) := Subalgebra.algebra _
instance (h : B) : Algebra (matrixLinearDef_4 K h) K := Subalgebra.toAlgebra _
instance [CharZero K] : CommRing (coreArithmeticDef_690 B K) := Subalgebra.toCommRing _
instance [CharZero K] : Algebra B (coreArithmeticDef_690 B K) := Subalgebra.algebra _
instance [CharZero K] : Algebra (coreArithmeticDef_690 B K) K := Subalgebra.toAlgebra _
instance (y : ι → K) (c : ι) : CommRing (artin_galois_eq_lem_7100 B y c) := Subalgebra.toCommRing _
instance (y : ι → K) (c : ι) : Algebra B (artin_galois_eq_lem_7100 B y c) := Subalgebra.algebra _

variable (B) in
def IsWittSubspaceEqPred300 (y : ι → K) : Prop := ∀ c, Algebra.Smooth B (artin_galois_eq_lem_7100 B y c)

end h_step_hyp_32834

variable {g M : ℕ}



def wittSubspaceDef_446 (g : ℕ) : WittSubspaceStruct322 g →+* CoreArithmeticStruct348 g := coreArithmeticDef_1292 g

theorem witt_subspace_eq_lem_2104 (F : combinatoricsGraphDef_64 g) :
    wittSubspaceDef_446 g (algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) F) = injDef_124 g F := by
  change coreArithmeticDef_1292 g (algebraMap (combinatoricsGraphDef_64 g) (FractionRing (combinatoricsGraphDef_64 g)) F) = _
  rw [coreArithmeticDef_1292, IsFractionRing.lift_algebraMap]
  rfl

theorem witt_subspace_eq_lem_1216 (z : ℂ) :
    wittSubspaceDef_446 g (algebraMap ℂ (WittSubspaceStruct322 g) z) = algebraMap ℂ (CoreArithmeticStruct348 g) z := by
  change wittSubspaceDef_446 g (algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) (algebraMap ℂ (combinatoricsGraphDef_64 g) z)) = _
  rw [witt_subspace_eq_lem_2104, AlgHom.commutes]

def wittSubspaceDef_954 {O B B' : Type} [CommRing O] [CommRing B] [CommRing B'] [Algebra O B] [Algebra O B']
    (e : B ≃ₐ[O] B') (D : Derivation O B B) : Derivation O B' B' where
  toFun b := e (D (e.symm b))
  map_add' a b := by simp
  map_smul' r b := by simp
  map_one_eq_zero' := by simp
  leibniz' a b := by
    change e (D (e.symm (a * b))) = a * e (D (e.symm b)) + b * e (D (e.symm a))
    rw [map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
      AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]

def wittSubspaceDef_360 {O B B' σ : Type} [CommRing O] [CommRing B] [CommRing B'] [Algebra O B] [Algebra O B']
    [Fintype σ] [DecidableEq σ] {f : σ → B} {W : B} (e : B ≃ₐ[O] B') (F : MatrixLinearNs24.SchemesCurvesNs160 O f W)
    {f' : σ → B'} {W' : B'} (hf : ∀ i, e (f i) = f' i) (hW : e W = W') : MatrixLinearNs24.SchemesCurvesNs160 O f' W' := by
  letI : Algebra B B' := e.toRingHom.toAlgebra
  haveI : IsScalarTower O B B' := IsScalarTower.of_algebraMap_eq fun o => (e.commutes o).symm
  refine
    { part := fun i => wittSubspaceDef_954 e (F.part i)
      prop_fld_942 := fun i j => ?_
      expand := fun b => ?_ }
  · change e (F.part i (e.symm (f' j))) = _
    rw [← hf j, AlgEquiv.symm_apply_apply, F.prop_fld_942]
    split_ifs <;> simp [hW]
  · have h := congrArg (KaehlerDifferential.map O O B B') (F.expand (e.symm b))
    rw [LinearMap.map_smul, KaehlerDifferential.map_D, map_sum] at h
    simp only [LinearMap.map_smul, KaehlerDifferential.map_D] at h
    have hb : algebraMap B B' (e.symm b) = b := e.apply_symm_apply b
    rw [hb] at h
    rw [← hW]
    refine (algebraMap_smul B' W _).trans (h.trans (Finset.sum_congr rfl fun i _ => ?_))
    rw [← hf i, ← algebraMap_smul B' (F.part i (e.symm b))]
    rfl

theorem sum_eq_zero_lem_184 {K : Type} [Field K] [CharZero K] (σ : K →+* K) (S : Finset ℕ) :
    ∀ v : ℕ → K, (∀ m ∈ S, σ (v m) = 2 ^ m * v m) → ∑ m ∈ S, v m = 0 → ∀ m ∈ S, v m = 0 := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    intro v core_arithmetic_eq_lem_15176 hs
    rw [Finset.sum_insert ha] at hs
    have hS : ∑ m ∈ S, v m = -v a := by linear_combination hs
    have hu := ih (fun m => ((2 : K) ^ m - 2 ^ a) * v m) (fun m hm => by
        rw [map_mul, core_arithmetic_eq_lem_15176 m (Finset.mem_insert_of_mem hm)]
        simp only [map_sub, map_pow, map_ofNat]
        ring) (by
        have h1 : σ (∑ m ∈ S, v m) = ∑ m ∈ S, 2 ^ m * v m := by
          rw [map_sum]
          exact Finset.sum_congr rfl fun m hm => core_arithmetic_eq_lem_15176 m (Finset.mem_insert_of_mem hm)
        have h2 : σ (v a) = 2 ^ a * v a := core_arithmetic_eq_lem_15176 a (Finset.mem_insert_self a S)
        simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, ← h1, hS, map_neg, h2]
        ring)
    have hS0 : ∀ m ∈ S, v m = 0 := fun m hm => by
      have matrix_linear_mem_lem_2736 : m ≠ a := fun h => ha (h ▸ hm)
      have h2 : (2 : K) ^ m - 2 ^ a ≠ 0 := by
        rw [sub_ne_zero]
        intro h
        exact matrix_linear_mem_lem_2736 (Nat.pow_right_injective le_rfl (by exact_mod_cast h))
      exact (mul_eq_zero.1 (hu m hm)).resolve_left h2
    have hva : v a = 0 := by
      rw [Finset.sum_eq_zero hS0] at hS
      linear_combination hS
    intro m hm
    rcases Finset.mem_insert.1 hm with rfl | hm
    · exact hva
    · exact hS0 m hm

theorem ideal_eq_lem_278 {R A A' ι : Type} [CommRing R] [CommRing A] [CommRing A'] [Algebra R A]
    [Algebra R A'] (e : A ≃ₐ[R] A') (v : ι → R)
    (h : Ideal.span (Set.range fun i => algebraMap R A (v i)) = ⊤) :
    Ideal.span (Set.range fun i => algebraMap R A' (v i)) = ⊤ := by
  have h' := congrArg (Ideal.map e) h
  rw [Ideal.map_span, Ideal.map_top, ← Set.range_comp] at h'
  simpa [Function.comp_def, AlgEquiv.commutes] using h'

def MatrixLinearNs1776.wittSubspaceDef_872 {c : ℕ} {B : Type} [CommRing B] [Algebra B (CoreArithmeticStruct348 g)] (b : MatrixLinearNs1776 g M c B) :
    MatrixLinearNs1776 g M c (coreArithmeticDef_690 B (CoreArithmeticStruct348 g)) where
  injective := Subtype.val_injective
  mem_range x := by
    obtain ⟨n, y, hn, hy⟩ := (core_arithmetic_iff_lem_768 B (CoreArithmeticStruct348 g)).1 x.2
    obtain ⟨z, hz⟩ := b.mem_range y
    refine ⟨z / (n : FractionRing (combinatoricsGraphDef_64 g)), ?_⟩
    have hn' : (n : CoreArithmeticStruct348 g) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    rw [map_div₀, map_natCast, hz, ← hy]
    change _ = x.1
    field_simp
  core_arithmetic_prop_of_prime_lem_32 := by
    have h := b.core_arithmetic_prop_of_prime_lem_32.map (algebraMap B (coreArithmeticDef_690 B (CoreArithmeticStruct348 g)))
    rwa [map_ofNat] at h
  root := algebraMap B _ b.root
  prop_fld_46 := b.prop_fld_46
  null a := algebraMap B _ (b.null a)
  prop_fld_788 a := b.prop_fld_788 a
  minor E := algebraMap B _ (b.minor E)
  matrix_det_eq_fld E := b.matrix_det_eq_fld E
  ideal_eq_fld := by
    rw [show Set.range (fun E => algebraMap B (coreArithmeticDef_690 B (CoreArithmeticStruct348 g)) (b.minor E)) =
      algebraMap B _ '' Set.range b.minor from Set.range_comp _ _, ← Ideal.map_span, b.ideal_eq_fld, Ideal.map_top]
  ideal_abs_eq_fld s := by
    rw [show (fun a => algebraMap B (coreArithmeticDef_690 B (CoreArithmeticStruct348 g)) (b.null a)) '' {a | IsMatrixLinearEqPred618 a s} =
      algebraMap B _ '' (b.null '' {a | IsMatrixLinearEqPred618 a s}) from Set.image_comp _ _ _, ← Ideal.map_span,
      b.ideal_abs_eq_fld s, Ideal.map_top]

namespace PolynomialRingsNs1592

variable (T : PolynomialRingsNs1592 g M)

def idealDef_64 : T.cone.MvpolyPolyStruct298 →+* CoreArithmeticStruct348 g :=
  Ideal.Quotient.lift T.cone.I ((coreArithmeticDef_1292 g).comp T.ρ) fun G hG => by
    rw [← T.prop_fld_1078, RingHom.mem_ker] at hG
    exact (congrArg (coreArithmeticDef_1292 g) hG).trans (map_zero _)

instance : Algebra T.cone.MvpolyPolyStruct298 (CoreArithmeticStruct348 g) := T.idealDef_64.toAlgebra

theorem witt_subspace_eq_of_mvpoly_poly_lem_474 (G : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ) :
    algebraMap T.cone.MvpolyPolyStruct298 (CoreArithmeticStruct348 g) (T.cone.zmodDef_152 G) = coreArithmeticDef_1292 g (T.ρ G) := rfl

theorem mvpoly_poly_inj_eq_lem : Function.Injective (algebraMap T.cone.MvpolyPolyStruct298 (CoreArithmeticStruct348 g)) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  obtain ⟨G, rfl⟩ := Ideal.Quotient.mk_surjective x
  have hx' : coreArithmeticDef_1292 g (T.ρ G) = 0 := hx
  have hG : T.ρ G = 0 := (map_eq_zero_iff _ (coreArithmeticDef_1292 g).injective).1 hx'
  exact Ideal.Quotient.eq_zero_iff_mem.2 (T.prop_fld_1078 ▸ RingHom.mem_ker.2 hG)

theorem witt_subspace_eq_of_mvpoly_poly_lem_310 (G : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ) :
    algebraMap T.cone.MvpolyPolyStruct298 (CoreArithmeticStruct348 g) (T.cone.zmodDef_152 G) = wittSubspaceDef_446 g (T.ρ G) := rfl

theorem witt_subspace_eq_of_mvpoly_poly_lem_330 (G : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ) :
    wittSubspaceDef_446 g (T.ρ G) = algebraMap T.cone.MvpolyPolyStruct298 (CoreArithmeticStruct348 g) (T.cone.zmodDef_152 G) := rfl

theorem witt_subspace_ne_zero_lem_56 (k : Fin T.r) :
    algebraMap T.cone.MvpolyPolyStruct298 (CoreArithmeticStruct348 g) (T.cone.zmodDef_152 (T.ch k)) ≠ 0 :=
  (map_ne_zero_iff _ T.mvpoly_poly_inj_eq_lem).2 fun h => T.prop_fld_1976 k (Ideal.Quotient.eq_zero_iff_mem.1 h)

def mvpolyPolyDerivDef_4 (N : ℕ) (k : Fin T.r) : T.cone.MvpolyPolyStruct298 := T.cone.zmodDef_152 (C (N : ℤ) * T.ch k)

theorem witt_subspace_eq_lem_2588 (N : ℕ) (k : Fin T.r) :
    algebraMap T.cone.MvpolyPolyStruct298 (CoreArithmeticStruct348 g) (T.mvpolyPolyDerivDef_4 N k) =
      (N : CoreArithmeticStruct348 g) * algebraMap T.cone.MvpolyPolyStruct298 (CoreArithmeticStruct348 g) (T.cone.zmodDef_152 (T.ch k)) := by
  rw [mvpolyPolyDerivDef_4, show T.cone.zmodDef_152 (C (N : ℤ) * T.ch k) = T.cone.zmodDef_152 (C (N : ℤ)) * T.cone.zmodDef_152 (T.ch k)
    from map_mul _ _ _, map_mul]
  congr 1
  have h := eq_intCast ((algebraMap T.cone.MvpolyPolyStruct298 (CoreArithmeticStruct348 g)).comp
    ((Ideal.Quotient.mk T.cone.I).comp (C : ℤ →+* MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ))) (N : ℤ)
  rw [RingHom.comp_apply, RingHom.comp_apply, Int.cast_natCast] at h
  exact h

theorem witt_subspace_ne_zero_lem_2 {N : ℕ} (hN : 0 < N) (k : Fin T.r) : T.mvpolyPolyDerivDef_4 N k ≠ 0 := by
  intro h
  have h' := congrArg (algebraMap T.cone.MvpolyPolyStruct298 (CoreArithmeticStruct348 g)) h
  rw [witt_subspace_eq_lem_2588, map_zero] at h'
  exact mul_ne_zero (Nat.cast_ne_zero.2 hN.ne') (T.witt_subspace_ne_zero_lem_56 k) h'

abbrev WittSubspaceStruct212 (N : ℕ) (k : Fin T.r) : Type := matrixLinearDef_4 (CoreArithmeticStruct348 g) (T.mvpolyPolyDerivDef_4 N k)

abbrev WittSubspaceStruct10 (N : ℕ) (k : Fin T.r) : Type := coreArithmeticDef_690 (T.WittSubspaceStruct212 N k) (CoreArithmeticStruct348 g)

theorem witt_subspace_prop_lem_98 {N : ℕ} (hN : 0 < N) (k : Fin T.r) :
    IsLocalization.Away (T.mvpolyPolyDerivDef_4 N k) (T.WittSubspaceStruct212 N k) :=
  schemes_curves_eq_of_irred_lem T.mvpoly_poly_inj_eq_lem (T.witt_subspace_ne_zero_lem_2 hN k)

def wittSubspaceDef_36 {N : ℕ} (hN : 0 < N) (k : Fin T.r) :
    T.cone.MvpolyPolyIdealStruct (C (N : ℤ) * T.ch k) ≃ₐ[T.cone.MvpolyPolyStruct298] T.WittSubspaceStruct212 N k :=
  haveI : IsLocalization.Away (T.cone.zmodDef_152 (C (N : ℤ) * T.ch k)) (T.WittSubspaceStruct212 N k) :=
    T.witt_subspace_prop_lem_98 hN k
  IsLocalization.algEquiv (Submonoid.powers (T.cone.zmodDef_152 (C (N : ℤ) * T.ch k))) _ _

theorem witt_subspace_eq_lem_700 (N : ℕ) (k : Fin T.r) (x : T.cone.MvpolyPolyStruct298) :
    algebraMap (T.WittSubspaceStruct212 N k) (CoreArithmeticStruct348 g) (algebraMap T.cone.MvpolyPolyStruct298 (T.WittSubspaceStruct212 N k) x) =
      algebraMap T.cone.MvpolyPolyStruct298 (CoreArithmeticStruct348 g) x := rfl

theorem inj_prop_lem_126 (N : ℕ) (k : Fin T.r) :
    Function.Injective (algebraMap (T.WittSubspaceStruct212 N k) (CoreArithmeticStruct348 g)) := Subtype.val_injective

theorem witt_subspace_prop_lem_132 {N : ℕ} (hN : 0 < N) (k : Fin T.r) :
    IsUnit (algebraMap T.cone.MvpolyPolyStruct298 (T.WittSubspaceStruct212 N k) (T.cone.zmodDef_152 (T.ch k))) := by
  have : IsLocalization.Away (T.cone.zmodDef_152 (C (N : ℤ) * T.ch k)) (T.WittSubspaceStruct212 N k) :=
    T.witt_subspace_prop_lem_98 hN k
  have h := IsLocalization.Away.algebraMap_isUnit (S := T.WittSubspaceStruct212 N k) (T.cone.zmodDef_152 (C (N : ℤ) * T.ch k))
  rw [show T.cone.zmodDef_152 (C (N : ℤ) * T.ch k) = T.cone.zmodDef_152 (C (N : ℤ)) * T.cone.zmodDef_152 (T.ch k)
    from map_mul _ _ _, map_mul] at h
  exact isUnit_of_mul_isUnit_right h

theorem witt_subspace_mem_lem_664 {N : ℕ} (k : Fin T.r) (b : T.WittSubspaceStruct212 N k) :
    algebraMap (T.WittSubspaceStruct212 N k) (CoreArithmeticStruct348 g) b ∈ (coreArithmeticDef_1292 g).range := by
  obtain ⟨x, hx⟩ := b
  change x ∈ (coreArithmeticDef_1292 g).range
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact ⟨(T.ρ (C (N : ℤ) * T.ch k))⁻¹, map_inv₀ _ _⟩
  | algebraMap r =>
    obtain ⟨G, rfl⟩ := Ideal.Quotient.mk_surjective r
    exact ⟨T.ρ G, rfl⟩
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

theorem witt_subspace_eq_lem_3552 {N : ℕ} (hN : 0 < N) (h : 2 * T.N₀ ∣ N) (k : Fin T.r) :
    ∃ B : MatrixLinearNs1776 g M T.c (T.WittSubspaceStruct212 N k),
      (∀ E, B.minor E = algebraMap _ _ (T.cone.zmodDef_152 (T.D E))) ∧
      ∀ a, B.null a = algebraMap _ _ (T.cone.zmodDef_152 (X (.inl (T.val_fld_4770.symm a)))) := by
  have hN₀ : T.N₀ ∣ N := (dvd_mul_left T.N₀ 2).trans h
  obtain ⟨m, hm⟩ := (dvd_mul_right 2 T.N₀).trans h
  have := T.witt_subspace_prop_lem_98 hN k
  let null : CoreArithmeticNs3768 g M → T.WittSubspaceStruct212 N k :=
    fun a => algebraMap _ _ (T.cone.zmodDef_152 (X (.inl (T.val_fld_4770.symm a))))
  have h_step_hyp_34084 : ∀ a, algebraMap (T.WittSubspaceStruct212 N k) (CoreArithmeticStruct348 g) (null a) = injDef_124 g (matrixSumMatrixDef_10 M a) := by
    intro a
    rw [witt_subspace_eq_lem_700, witt_subspace_eq_of_mvpoly_poly_lem_310, T.prop_fld_1262, Equiv.apply_symm_apply, witt_subspace_eq_lem_2104]
  refine ⟨{
    injective := T.inj_prop_lem_126 N k
    mem_range := T.witt_subspace_mem_lem_664 k
    core_arithmetic_prop_of_prime_lem_32 := ?_
    root := algebraMap _ _ (T.cone.zmodDef_152 T.root)
    prop_fld_46 := ?_
    null := null
    prop_fld_788 := h_step_hyp_34084
    minor := fun E => algebraMap _ _ (T.cone.zmodDef_152 (T.D E))
    matrix_det_eq_fld := ?_
    ideal_eq_fld := ideal_eq_lem_278 (T.wittSubspaceDef_36 hN k) _ (T.submodule_eq_lem_356 N hN₀ k)
    ideal_abs_eq_fld := ?_ }, fun E => rfl, fun a => rfl⟩
  · have hu := IsLocalization.Away.algebraMap_isUnit (S := T.WittSubspaceStruct212 N k) (T.mvpolyPolyDerivDef_4 N k)
    have h2 : T.mvpolyPolyDerivDef_4 N k = 2 * T.cone.zmodDef_152 (C (m : ℤ) * T.ch k) := by
      rw [mvpolyPolyDerivDef_4, hm, ← map_ofNat (Ideal.Quotient.mk T.cone.I) 2, ← map_mul]
      congr 1
      rw [← mul_assoc, ← map_ofNat (C : ℤ →+* MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ) 2, ← map_mul]
      push_cast
      rfl
    have h3 := congrArg (algebraMap T.cone.MvpolyPolyStruct298 (T.WittSubspaceStruct212 N k)) h2
    rw [map_mul, map_ofNat] at h3
    rw [h3] at hu
    exact isUnit_of_mul_isUnit_left hu
  · rw [witt_subspace_eq_lem_700, witt_subspace_eq_of_mvpoly_poly_lem_310, T.prop_fld_2170, witt_subspace_eq_lem_1216]
  · intro E
    rw [witt_subspace_eq_lem_700, witt_subspace_eq_of_mvpoly_poly_lem_310, T.prop_fld_230, map_mul, map_natCast, witt_subspace_eq_lem_2104]
  · intro s
    obtain ⟨n, hn, hρ⟩ := T.prop_fld_122 k
    have hch : algebraMap T.cone.MvpolyPolyStruct298 (T.WittSubspaceStruct212 N k) (T.cone.zmodDef_152 (T.ch k)) =
        ∑ σ, (n σ : T.WittSubspaceStruct212 N k) * ∏ t, null (σ t) := by
      apply T.inj_prop_lem_126 N k
      rw [witt_subspace_eq_lem_700, witt_subspace_eq_of_mvpoly_poly_lem_310, hρ, map_sum, map_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [map_mul, map_mul, map_intCast, map_intCast, map_prod, witt_subspace_eq_lem_2104, IsProdIffPred4]
      simp only [h_step_hyp_34084, SubmonoidClass.coe_finsetProd, map_prod]
    refine Ideal.eq_top_of_isUnit_mem _ ?_ (T.witt_subspace_prop_lem_132 hN k)
    rw [hch]
    refine Ideal.sum_mem _ fun σ _ => ?_
    by_cases hσ : n σ = 0
    · simp [hσ]
    have coreArithmeticDef_1500 := hn σ hσ
    let t : CoreArithmeticNs3768 g 2 :=
      (fun j => ⟨(s.1 j : ℕ) % 2, Nat.mod_lt _ two_pos⟩, fun j => ⟨(s.2 j : ℕ) % 2, Nat.mod_lt _ two_pos⟩)
    have hst : IsMatrixLinearEqPred618 (σ t) s := fun j => ⟨(coreArithmeticDef_1500 t j).1, (coreArithmeticDef_1500 t j).2⟩
    refine Ideal.mul_mem_left _ _ (Ideal.mem_of_dvd _ (Finset.dvd_prod_of_mem _ (Finset.mem_univ t)) ?_)
    exact Ideal.subset_span ⟨σ t, hst, rfl⟩

theorem witt_subspace_nonempty_lem_6 {N : ℕ} (hN : 0 < N) (h : 2 * T.N₀ ∣ N) (k : Fin T.r) :
    Nonempty (MatrixLinearNs1776 g M T.c (T.WittSubspaceStruct10 N k)) :=
  ⟨(T.witt_subspace_eq_lem_3552 hN h k).choose.wittSubspaceDef_872⟩

theorem witt_subspace_iff_lem_62 {N : ℕ} (hN : 0 < N) (k : Fin T.r) {x : CoreArithmeticStruct348 g} :
    x ∈ coreArithmeticDef_690 (T.WittSubspaceStruct212 N k) (CoreArithmeticStruct348 g) ↔ ∃ (m : ℕ) (F : combinatoricsGraphDef_64 g), F ∈ IsAbsMemPred30 g M ∧
      x * coreArithmeticDef_1292 g (T.ρ (T.ch k)) ^ m = injDef_124 g F := by
  have := T.witt_subspace_prop_lem_98 hN k
  have hch := T.witt_subspace_ne_zero_lem_56 k
  have hN' : (N : CoreArithmeticStruct348 g) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  change _ ↔ ∃ (m : ℕ) (F : combinatoricsGraphDef_64 g), F ∈ IsAbsMemPred30 g M ∧
    x * algebraMap T.cone.MvpolyPolyStruct298 (CoreArithmeticStruct348 g) (T.cone.zmodDef_152 (T.ch k)) ^ m = injDef_124 g F
  constructor
  · intro hx
    obtain ⟨n, b, hn, hb⟩ := (core_arithmetic_iff_lem_768 _ _).1 hx
    obtain ⟨j, r, hr⟩ := IsLocalization.Away.surj (T.mvpolyPolyDerivDef_4 N k) b
    obtain ⟨G, rfl⟩ := Ideal.Quotient.mk_surjective r
    have hr' := congrArg (algebraMap (T.WittSubspaceStruct212 N k) (CoreArithmeticStruct348 g)) hr
    rw [map_mul, map_pow, witt_subspace_eq_lem_700, witt_subspace_eq_lem_700, witt_subspace_eq_lem_2588] at hr'
    obtain ⟨m', F, hF, h_le_hyp_14450⟩ := T.artin_galois_mem_of_ideal_prime_lem_22 G k
    have h_eq_hyp_7910 := congrArg (wittSubspaceDef_446 g) h_le_hyp_14450
    rw [map_mul, map_pow, witt_subspace_eq_lem_2104, witt_subspace_eq_of_mvpoly_poly_lem_330, witt_subspace_eq_of_mvpoly_poly_lem_330] at h_eq_hyp_7910
    have hn' : (n : CoreArithmeticStruct348 g) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    refine ⟨j + m', ((n : ℚ) * N ^ j)⁻¹ • F, Subalgebra.smul_mem _ hF _, ?_⟩
    rw [map_rat_smul, Rat.smul_def]
    push_cast
    field_simp
    linear_combination (↑N * algebraMap T.cone.MvpolyPolyStruct298 (CoreArithmeticStruct348 g) (T.cone.zmodDef_152 (T.ch k))) ^ j *
      algebraMap T.cone.MvpolyPolyStruct298 (CoreArithmeticStruct348 g) (T.cone.zmodDef_152 (T.ch k)) ^ m' * hb +
      algebraMap T.cone.MvpolyPolyStruct298 (CoreArithmeticStruct348 g) (T.cone.zmodDef_152 (T.ch k)) ^ m' * hr' + h_eq_hyp_7910
  · rintro ⟨m, F, hF, hx⟩
    obtain ⟨n, G, hn, hG⟩ := T.mvpoly_poly_exists_fld F hF
    have hG' : algebraMap T.cone.MvpolyPolyStruct298 (CoreArithmeticStruct348 g) (T.cone.zmodDef_152 G) = n * injDef_124 g F := by
      rw [witt_subspace_eq_of_mvpoly_poly_lem_310, hG, map_mul, map_natCast, witt_subspace_eq_lem_2104]
    have hn' : (n : CoreArithmeticStruct348 g) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    let has_deriv_eq_lem_26 : T.WittSubspaceStruct212 N k :=
      ⟨(algebraMap T.cone.MvpolyPolyStruct298 (CoreArithmeticStruct348 g) (T.mvpolyPolyDerivDef_4 N k))⁻¹, Algebra.subset_adjoin rfl⟩
    have hmem : (n : CoreArithmeticStruct348 g)⁻¹ * algebraMap (T.WittSubspaceStruct212 N k) (CoreArithmeticStruct348 g)
        (algebraMap _ _ (T.cone.zmodDef_152 G) * ((N : T.WittSubspaceStruct212 N k) * has_deriv_eq_lem_26) ^ m) ∈
          coreArithmeticDef_690 (T.WittSubspaceStruct212 N k) (CoreArithmeticStruct348 g) :=
      mul_mem (Algebra.subset_adjoin ⟨n, rfl⟩) (Subalgebra.algebraMap_mem _ _)
    convert hmem using 1
    have hd : algebraMap (T.WittSubspaceStruct212 N k) (CoreArithmeticStruct348 g) has_deriv_eq_lem_26 =
        ((N : CoreArithmeticStruct348 g) * algebraMap T.cone.MvpolyPolyStruct298 (CoreArithmeticStruct348 g) (T.cone.zmodDef_152 (T.ch k)))⁻¹ := by
      change (algebraMap T.cone.MvpolyPolyStruct298 (CoreArithmeticStruct348 g) (T.mvpolyPolyDerivDef_4 N k))⁻¹ = _
      rw [witt_subspace_eq_lem_2588]
    rw [map_mul, map_pow, map_mul, map_natCast, hd, witt_subspace_eq_lem_700, hG']
    have h_step_hyp_62530 : (N : CoreArithmeticStruct348 g) * ((N : CoreArithmeticStruct348 g) *
        algebraMap T.cone.MvpolyPolyStruct298 (CoreArithmeticStruct348 g) (T.cone.zmodDef_152 (T.ch k)))⁻¹ =
        (algebraMap T.cone.MvpolyPolyStruct298 (CoreArithmeticStruct348 g) (T.cone.zmodDef_152 (T.ch k)))⁻¹ := by
      field_simp
    rw [h_step_hyp_62530, ← hx, inv_pow]
    field_simp

theorem ideal_eq_lem_472 {N : ℕ} (hN : 0 < N) (h : T.N₀ ∣ N) (k : Fin T.r) :
    Ideal.span (Set.range fun f => algebraMap _ (T.WittSubspaceStruct212 N k) (T.cone.zmodDef_152 (T.cone.W f))) = ⊤ :=
  ideal_eq_lem_278 (T.wittSubspaceDef_36 hN k) _ (T.abelian_heights_eq_of_sum_lem_4 N h k)

theorem witt_subspace_prop_lem_692 {N : ℕ} (hN : 0 < N) (h : T.N₀ ∣ N) (k : Fin T.r) :
    Algebra.FormallySmooth ℤ (T.WittSubspaceStruct212 N k) :=
  haveI := T.smooth N h k
  Algebra.FormallySmooth.of_equiv ((T.wittSubspaceDef_36 hN k).restrictScalars ℤ)

theorem witt_subspace_eq_lem_2898 {N : ℕ} (hN : 0 < N) (h : T.N₀ ∣ N) (k : Fin T.r) {f : T.cone.Φ}
    (hf : T.cone.W f ∉ T.cone.I) : Nonempty (MatrixLinearNs24.SchemesCurvesNs160 ℤ
      (fun s => algebraMap _ (T.WittSubspaceStruct212 N k) (T.cone.zmodDef_152 (X (.inl (T.val_fld_4770.symm (T.val_fld_2292 f s))))))
      (algebraMap _ (T.WittSubspaceStruct212 N k) (T.cone.zmodDef_152 (T.cone.W f)))) :=
  ⟨wittSubspaceDef_360 ((T.wittSubspaceDef_36 hN k).restrictScalars ℤ) (T.schemesCurvesDef_726 N h k f hf)
    (fun _ => (T.wittSubspaceDef_36 hN k).commutes _) ((T.wittSubspaceDef_36 hN k).commutes _)⟩

theorem witt_subspace_eq_of_mvpoly_poly_lem_126 {σ : CoreArithmeticStruct348 g →+* CoreArithmeticStruct348 g}
    (hσ : ∀ (d : ℕ) (F : combinatoricsGraphDef_64 g), WittSubspaceNs1122 d F → σ (injDef_124 g F) = 2 ^ d * injDef_124 g F)
    {d : ℕ} {G : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ} (hG : G.IsWeightedHomogeneous T.cone.mvpolyPolyIdealDef d) :
    σ (algebraMap _ (CoreArithmeticStruct348 g) (T.cone.zmodDef_152 G)) = 2 ^ d * algebraMap _ (CoreArithmeticStruct348 g) (T.cone.zmodDef_152 G) := by
  obtain ⟨e, P, Q, hQ, hP, hQf, hPQ⟩ := T.mvpoly_poly_fld_14 G d hG
  have h1 := congrArg (wittSubspaceDef_446 g) hPQ
  rw [map_mul, witt_subspace_eq_lem_2104, witt_subspace_eq_lem_2104] at h1
  have hQ' : injDef_124 g Q ≠ 0 := fun h0 => hQ (inj_eq_lem_94 (h0.trans (map_zero _).symm))
  have h2 := congrArg σ h1
  rw [map_mul, hσ _ _ hQf, hσ _ _ hP] at h2
  rw [witt_subspace_eq_of_mvpoly_poly_lem_310]
  have h3 : (σ (wittSubspaceDef_446 g (T.ρ G)) - 2 ^ d * wittSubspaceDef_446 g (T.ρ G)) * (2 ^ e * injDef_124 g Q) = 0 := by
    rw [pow_add] at h2
    linear_combination h2 - 2 ^ d * 2 ^ e * h1
  rcases mul_eq_zero.1 h3 with h4 | h4
  · exact sub_eq_zero.1 h4
  · exact absurd h4 (mul_ne_zero (pow_ne_zero _ two_ne_zero) hQ')

theorem mvpoly_poly_weighted_homog_eq_lem {σ : CoreArithmeticStruct348 g →+* CoreArithmeticStruct348 g}
    (hσ : ∀ (d : ℕ) (F : combinatoricsGraphDef_64 g), WittSubspaceNs1122 d F → σ (injDef_124 g F) = 2 ^ d * injDef_124 g F)
    {d : ℕ} {r : T.cone.MvpolyPolyStruct298}
    (hr : σ (algebraMap _ (CoreArithmeticStruct348 g) r) = 2 ^ d * algebraMap _ (CoreArithmeticStruct348 g) r) :
    ∃ G : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ, G.IsWeightedHomogeneous T.cone.mvpolyPolyIdealDef d ∧ T.cone.zmodDef_152 G = r := by
  obtain ⟨G₀, rfl⟩ := Ideal.Quotient.mk_surjective r
  set D := max (weightedTotalDegree T.cone.mvpolyPolyIdealDef G₀) d
  have hsum : G₀ = ∑ m ∈ Finset.range (D + 1), weightedHomogeneousComponent T.cone.mvpolyPolyIdealDef m G₀ := by
    conv_lhs => rw [← sum_weightedHomogeneousComponent T.cone.mvpolyPolyIdealDef G₀]
    refine finsum_eq_sum_of_support_subset _ fun m hm => ?_
    rw [Finset.coe_range, Set.mem_Iio]
    by_contra h'
    exact hm (weightedHomogeneousComponent_eq_zero _ _ (by omega))
  refine ⟨weightedHomogeneousComponent T.cone.mvpolyPolyIdealDef d G₀,
    weightedHomogeneousComponent_isWeightedHomogeneous _ _, T.mvpoly_poly_inj_eq_lem ?_⟩
  let y : ℕ → CoreArithmeticStruct348 g := fun m =>
    algebraMap _ _ (T.cone.zmodDef_152 (weightedHomogeneousComponent T.cone.mvpolyPolyIdealDef m G₀))
  have hy : ∀ m, σ (y m) = 2 ^ m * y m := fun m =>
    T.witt_subspace_eq_of_mvpoly_poly_lem_126 hσ (weightedHomogeneousComponent_isWeightedHomogeneous _ _)
  have hx : algebraMap T.cone.MvpolyPolyStruct298 (CoreArithmeticStruct348 g) (Ideal.Quotient.mk T.cone.I G₀) =
      ∑ m ∈ Finset.range (D + 1), y m := by
    conv_lhs => rw [hsum]
    simp only [y, map_sum]
  have h_step_hyp_20084 : d ∈ Finset.range (D + 1) := Finset.mem_range.2 (by omega)
  have h0 := sum_eq_zero_lem_184 σ (Finset.range (D + 1))
    (fun m => y m - if m = d then algebraMap _ _ (Ideal.Quotient.mk T.cone.I G₀) else 0)
    (fun m _ => by
      split_ifs with h_finrank_le_hyp_74
      · subst h_finrank_le_hyp_74
        rw [map_sub, hy, hr]
        ring
      · simpa using hy m)
    (by simp [Finset.sum_sub_distrib, h_step_hyp_20084, ← hx])
    d h_step_hyp_20084
  simpa [sub_eq_zero] using h0

end PolynomialRingsNs1592

end Arithmetic2.AbelianHeights
