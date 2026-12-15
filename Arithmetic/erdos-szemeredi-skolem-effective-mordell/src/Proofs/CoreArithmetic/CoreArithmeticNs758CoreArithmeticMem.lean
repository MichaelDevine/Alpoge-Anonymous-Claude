module
public import Proofs.PolynomialRings.CoreArithmeticNs758InjStruct24
public import Mathlib.RingTheory.Localization.BaseChange

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.CoreArithmeticNs758

open Arithmetic2.MatrixLinearNs88 TensorProduct

variable {A B K ι : Type} [CommRing A] [CommRing B] [Field K] [Algebra A B] [Algebra A K]
  [Algebra B K] [IsScalarTower A B K] (M : Submonoid A) [IsLocalization M B] (y : ι → K) (c : ι)

private theorem core_arithmetic_mem_lem_306 {t : K} (ht : t ∈ artin_galois_eq_lem_7100 A y c) : t ∈ artin_galois_eq_lem_7100 B y c := by
  refine (Subalgebra.mem_restrictScalars A).1 (Algebra.adjoin_le ?_ ht)
  rintro _ ⟨a, rfl⟩
  exact (Subalgebra.mem_restrictScalars _).2 (submodule_abs_mem_lem_46 y a c)

private abbrev coreArithmeticDef_510 : Algebra (artin_galois_eq_lem_7100 A y c) (artin_galois_eq_lem_7100 B y c) :=
  ((artin_galois_eq_lem_7100 A y c).val.toRingHom.codRestrict (artin_galois_eq_lem_7100 B y c)
    fun t => core_arithmetic_mem_lem_306 y c t.2).toAlgebra

attribute [local instance] coreArithmeticDef_510

private theorem core_arithmetic_eq_lem_1864 (t : artin_galois_eq_lem_7100 A y c) :
    ((algebraMap (artin_galois_eq_lem_7100 A y c) (artin_galois_eq_lem_7100 B y c) t : artin_galois_eq_lem_7100 B y c) : K) = t :=
  RingHom.codRestrict_apply _ _ _ t

private instance : IsScalarTower A (artin_galois_eq_lem_7100 A y c) (artin_galois_eq_lem_7100 B y c) :=
  IsScalarTower.of_algebraMap_eq fun _ => Subtype.ext (by simp [core_arithmetic_eq_lem_1864])

private theorem core_arithmetic_exists_lem_1342 {z : K} (hz : z ∈ artin_galois_eq_lem_7100 B y c) :
    ∃ m ∈ M, algebraMap A K m * z ∈ artin_galois_eq_lem_7100 A y c := by
  induction hz using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    exact ⟨1, M.one_mem, by simpa using submodule_abs_mem_lem_46 y a c⟩
  | algebraMap b =>
    obtain ⟨⟨a, m⟩, h⟩ := IsLocalization.surj M b
    refine ⟨m, m.2, ?_⟩
    rw [IsScalarTower.algebraMap_apply A B K, ← map_mul, mul_comm, h,
      ← IsScalarTower.algebraMap_apply]
    exact Subalgebra.algebraMap_mem _ a
  | add x z _ _ hx hz =>
    obtain ⟨m, hm, hx⟩ := hx
    obtain ⟨n, hn, hz⟩ := hz
    refine ⟨m * n, M.mul_mem hm hn, ?_⟩
    have h : algebraMap A K (m * n) * (x + z) =
        algebraMap A K n * (algebraMap A K m * x) + algebraMap A K m * (algebraMap A K n * z) := by
      rw [map_mul]; ring
    rw [h]
    exact add_mem (mul_mem (Subalgebra.algebraMap_mem _ n) hx)
      (mul_mem (Subalgebra.algebraMap_mem _ m) hz)
  | mul x z _ _ hx hz =>
    obtain ⟨m, hm, hx⟩ := hx
    obtain ⟨n, hn, hz⟩ := hz
    refine ⟨m * n, M.mul_mem hm hn, ?_⟩
    have h : algebraMap A K (m * n) * (x * z) = algebraMap A K m * x * (algebraMap A K n * z) := by
      rw [map_mul]; ring
    rw [h]
    exact mul_mem hx hz

private theorem core_arithmetic_prop_lem_3740 :
    IsLocalization (Algebra.algebraMapSubmonoid (artin_galois_eq_lem_7100 A y c) M) (artin_galois_eq_lem_7100 B y c) := by
  refine (isLocalization_iff _ _).mpr ⟨?_, fun z => ?_, fun {s t} h => ⟨1, ?_⟩⟩
  · rintro ⟨_, m, hm, rfl⟩
    rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply A B]
    exact (IsLocalization.map_units B ⟨m, hm⟩).map _
  · obtain ⟨m, hm, h⟩ := core_arithmetic_exists_lem_1342 M y c z.2
    exact ⟨⟨⟨_, h⟩, ⟨_, m, hm, rfl⟩⟩, Subtype.ext (by simp [core_arithmetic_eq_lem_1864, mul_comm])⟩
  · have h' := congrArg Subtype.val h
    rw [core_arithmetic_eq_lem_1864, core_arithmetic_eq_lem_1864] at h'
    rw [OneMemClass.coe_one, one_mul, one_mul]
    exact Subtype.ext h'

theorem core_arithmetic_eq_lem_17268 : IsPolynomialRingsExistsPred86 := by
  intro A B K ι _ _ _ _ _ _ _ M _ y c
  have := core_arithmetic_prop_lem_3740 (B := B) M y c
  have : Algebra.IsPushout A B (artin_galois_eq_lem_7100 A y c) (artin_galois_eq_lem_7100 B y c) :=
    (Algebra.isPushout_of_isLocalization M B _ _).symm
  exact ⟨Algebra.IsPushout.equiv _ _ _ _, fun t => by
    simp [Algebra.IsPushout.equiv_tmul, core_arithmetic_eq_lem_1864]⟩

end Arithmetic2.AbelianHeights.CoreArithmeticNs758
