module
public import Proofs.PolynomialRings.CoreArithmeticNs758InjStruct24

public section

noncomputable section

namespace Arithmetic2.AbelianHeights.CoreArithmeticNs758

open Arithmetic2.MatrixLinearNs88

variable {A B K ι ν : Type} [CommRing A] [CommRing B] [Field K] [Algebra A B] [Algebra A K]
  [Algebra B K] [IsScalarTower A B K] (M : Submonoid A) [IsLocalization M B] {g : ℕ}

include B M in
private theorem schemes_curves_eq_zero_lem_32 {s : A} (hs : s ∈ M) : IsUnit (algebraMap A K s) := by
  rw [IsScalarTower.algebraMap_apply A B K]
  exact (IsLocalization.map_units B ⟨s, hs⟩).map _

include M in
private theorem schemes_curves_eq_zero_lem_48 (D : Derivation A K K) (b : B) :
    D (algebraMap B K b) = 0 := by
  obtain ⟨⟨a, s⟩, h⟩ := IsLocalization.surj M b
  have h' := congrArg (fun x => D (algebraMap B K x)) h
  simp only [map_mul, ← IsScalarTower.algebraMap_apply, Derivation.map_algebraMap,
    Derivation.leibniz, smul_eq_mul, mul_zero, zero_add] at h'
  exact ((schemes_curves_eq_zero_lem_32 (B := B) M s.2).mul_right_eq_zero).mp h'

private def schemesCurvesDef_722 (D : Derivation A K K) : Derivation B K K :=
  Derivation.mk'
    { toFun := D
      map_add' := D.map_add
      map_smul' := fun b f => by
        rw [Algebra.smul_def, Derivation.leibniz, schemes_curves_eq_zero_lem_48 M, smul_zero,
          add_zero, RingHom.id_apply, smul_eq_mul, Algebra.smul_def] }
    fun f f' => D.leibniz f f'

private theorem schemes_curves_prop_lem_698 (D : Derivation A K K) (f : K) :
    schemesCurvesDef_722 (B := B) M D f = D f :=
  rfl

private theorem schemes_curves_le_lem_430 (y : ι → K) (m : ℕ) :
    abs_exists_lem_108 A y m ≤ (abs_exists_lem_108 B y m).restrictScalars A := by
  rw [abs_exists_lem_108, abs_exists_lem_108, Submodule.span_pow, Submodule.span_pow]
  exact Submodule.span_le_restrictScalars A B _

private theorem schemes_curves_le_lem_114 (y : ι → K) (c : ι) :
    artin_galois_eq_lem_7100 A y c ≤ (artin_galois_eq_lem_7100 B y c).restrictScalars A :=
  Algebra.adjoin_le <| Set.range_subset_iff.2 fun a =>
    (Subalgebra.mem_restrictScalars A).2 (submodule_abs_mem_lem_46 y a c)

private theorem core_arithmetic_exists_lem_1342 (y : ι → K) (c : ι) {t : K} (ht : t ∈ artin_galois_eq_lem_7100 B y c) :
    ∃ s ∈ M, algebraMap A K s * t ∈ artin_galois_eq_lem_7100 A y c := by
  induction ht using Algebra.adjoin_induction with
  | mem x hx => exact ⟨1, M.one_mem, by rw [map_one, one_mul]; exact Algebra.subset_adjoin hx⟩
  | algebraMap b =>
    obtain ⟨⟨a, s⟩, h⟩ := IsLocalization.surj M b
    refine ⟨s, s.2, ?_⟩
    rw [IsScalarTower.algebraMap_apply A B K, ← map_mul, mul_comm, h,
      ← IsScalarTower.algebraMap_apply]
    exact Subalgebra.algebraMap_mem _ a
  | add x x' _ _ hx hx' =>
    obtain ⟨s, hs, h⟩ := hx
    obtain ⟨s', hs', h'⟩ := hx'
    refine ⟨s * s', M.mul_mem hs hs', ?_⟩
    convert add_mem (mul_mem (Subalgebra.algebraMap_mem (artin_galois_eq_lem_7100 A y c) s') h)
      (mul_mem (Subalgebra.algebraMap_mem _ s) h') using 1
    rw [map_mul]
    ring
  | mul x x' _ _ hx hx' =>
    obtain ⟨s, hs, h⟩ := hx
    obtain ⟨s', hs', h'⟩ := hx'
    refine ⟨s * s', M.mul_mem hs hs', ?_⟩
    convert mul_mem h h' using 1
    rw [map_mul]
    ring

private theorem schemes_curves_exists_lem_128 {α : Type} [Finite α] (y : ι → K) (c : ι)
    {f : α → K} (hf : ∀ i, f i ∈ artin_galois_eq_lem_7100 B y c) :
    ∃ s ∈ M, ∀ i, algebraMap A K s * f i ∈ artin_galois_eq_lem_7100 A y c := by
  have := Fintype.ofFinite α
  choose s hs h using fun i => core_arithmetic_exists_lem_1342 M y c (hf i)
  refine ⟨∏ i, s i, prod_mem fun i _ => hs i, fun i => ?_⟩
  obtain ⟨r, hr⟩ := Finset.dvd_prod_of_mem s (Finset.mem_univ i)
  rw [hr, map_mul, mul_comm (algebraMap A K (s i)), mul_assoc]
  exact mul_mem (Subalgebra.algebraMap_mem _ r) (h i)

omit [IsLocalization M B] in
private def schemesCurvesDef_778 (y : ι → K) (c : ι) : artin_galois_eq_lem_7100 A y c →+* artin_galois_eq_lem_7100 B y c :=
  RingHom.codRestrict (artin_galois_eq_lem_7100 A y c).val.toRingHom (artin_galois_eq_lem_7100 B y c) fun t =>
    (Subalgebra.mem_restrictScalars A).1 (schemes_curves_le_lem_114 y c t.2)

variable {y : ι → K}

private def derivDef_78 (P : SchemesCurvesNs168 A ν g y) : SchemesCurvesNs168 B ν g y where
  deriv j := schemesCurvesDef_722 M (P.deriv j)
  val_fld_3646 := P.val_fld_3646
  volume := P.volume
  minor E := algebraMap A B (P.minor E)
  matrix_det_eq_fld E := by rw [← IsScalarTower.algebraMap_apply, P.matrix_det_eq_fld]
  ideal_eq_fld := by
    change Ideal.span (Set.range (algebraMap A B ∘ P.minor)) = ⊤
    rw [Set.range_comp, ← Ideal.map_span, P.ideal_eq_fld, Ideal.map_top]
  wronskian a b := by
    simp only [schemes_curves_prop_lem_698]
    refine Submodule.span_le_restrictScalars A B _ (Submodule.span_mono ?_ (P.wronskian a b))
    rintro _ ⟨w, hw, e, rfl⟩
    exact ⟨w, schemes_curves_le_lem_430 (A := A) (B := B) y 2 hw, e, rfl⟩
  gradient c e := by
    simp only [schemes_curves_prop_lem_698]
    refine Submodule.span_le_restrictScalars A B _ (Submodule.span_mono ?_ (P.gradient c e))
    rintro _ ⟨w, hw, a, b, rfl⟩
    exact ⟨w, schemes_curves_le_lem_430 (A := A) (B := B) y 2 hw, a, b, rfl⟩

private theorem schemes_curves_prop_lem_1630 (P : SchemesCurvesNs168 A ν g y) {c : ι}
    (hP : P.IsDerivSumEqZeroPred c) : (derivDef_78 (B := B) M P).IsDerivSumEqZeroPred c := by
  intro m u v huv
  obtain ⟨s, hs, h⟩ := schemes_curves_exists_lem_128 (B := B) M y c
    (f := Sum.elim (fun i => (u i : K)) fun i => (v i : K)) (by rintro (i | i) <;> simp)
  set σ := algebraMap A K s with hσ
  let u' : Fin m → artin_galois_eq_lem_7100 A y c := fun i => ⟨σ * u i, h (.inl i)⟩
  let v' : Fin m → artin_galois_eq_lem_7100 A y c := fun i => ⟨σ * v i, h (.inr i)⟩
  have h0 := hP m u' v' fun j => by
    have hj := huv j
    simp only [derivDef_78, schemes_curves_prop_lem_698] at hj
    simp only [u', v', Derivation.leibniz, hσ, Derivation.map_algebraMap, smul_eq_mul,
      mul_zero, add_zero]
    rw [← hσ]
    calc ∑ i, σ * (u i : K) * (σ * P.deriv j (v i))
        = σ * σ * ∑ i, (u i : K) * P.deriv j (v i) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ = 0 := by rw [hj, mul_zero]
  let _ : Algebra (artin_galois_eq_lem_7100 A y c) (artin_galois_eq_lem_7100 B y c) := (schemesCurvesDef_778 y c).toAlgebra
  have : IsScalarTower A (artin_galois_eq_lem_7100 A y c) (artin_galois_eq_lem_7100 B y c) :=
    IsScalarTower.of_algebraMap_eq fun a => Subtype.ext rfl
  have : SMulCommClass B (artin_galois_eq_lem_7100 A y c) (artin_galois_eq_lem_7100 B y c) :=
    ⟨fun b a x => by simp only [Algebra.smul_def]; ring⟩
  have h1 := congrArg (KaehlerDifferential.map A B (artin_galois_eq_lem_7100 A y c) (artin_galois_eq_lem_7100 B y c)) h0
  simp only [map_sum, map_smul, KaehlerDifferential.map_D, map_zero] at h1
  set t : artin_galois_eq_lem_7100 B y c := algebraMap B (artin_galois_eq_lem_7100 B y c) (algebraMap A B s)
  have ht : IsUnit (t * t) :=
    have h := (IsLocalization.map_units B ⟨s, hs⟩).map (algebraMap B (artin_galois_eq_lem_7100 B y c))
    h.mul h
  have hcoe (x : artin_galois_eq_lem_7100 A y c) : (algebraMap (artin_galois_eq_lem_7100 A y c) (artin_galois_eq_lem_7100 B y c) x : K) = x := rfl
  have hu : ∀ i, algebraMap (artin_galois_eq_lem_7100 A y c) (artin_galois_eq_lem_7100 B y c) (u' i) = t * u i := fun i =>
    Subtype.ext (by simp [t, u', σ, hcoe, ← IsScalarTower.algebraMap_apply])
  have core_arithmetic_eq_lem_15176 : ∀ i, algebraMap (artin_galois_eq_lem_7100 A y c) (artin_galois_eq_lem_7100 B y c) (v' i) = t * v i := fun i =>
    Subtype.ext (by simp [t, v', σ, hcoe, ← IsScalarTower.algebraMap_apply])
  rw [← ht.smul_left_cancel, smul_zero, ← h1, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← algebraMap_smul (artin_galois_eq_lem_7100 B y c) (u' i), hu, core_arithmetic_eq_lem_15176, Derivation.leibniz,
    Derivation.map_algebraMap, smul_zero, add_zero, smul_smul, smul_smul]
  congr 1
  ring

theorem schemes_curves_eq_lem_1024 : IsDerivExistsPred2 := by
  intro A B K ι ν _ _ _ _ _ _ _ M _ g y P
  exact ⟨derivDef_78 M P, fun _ _ => rfl, rfl, rfl, fun _ => rfl,
    fun _ => schemes_curves_prop_lem_1630 M P⟩

end Arithmetic2.AbelianHeights.CoreArithmeticNs758
