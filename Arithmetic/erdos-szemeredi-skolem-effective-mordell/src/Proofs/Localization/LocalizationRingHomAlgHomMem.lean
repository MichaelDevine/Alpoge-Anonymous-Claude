module
public import Proofs.Measure.MeasureMvpolyFinrank
public import Mathlib.RingTheory.Localization.BaseChange

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs1443

open aux_sym_5167.AuxNs256 TensorProduct

variable {A B K ι : Type} [CommRing A] [CommRing B] [Field K] [Algebra A B] [Algebra A K]
  [Algebra B K] [IsScalarTower A B K] (M : Submonoid A) [IsLocalization M B] (y : ι → K) (c : ι)

private theorem aux_mem_lem_595 {t : K} (ht : t ∈ aux_sym_7565 A y c) : t ∈ aux_sym_7565 B y c := by
  refine (Subalgebra.mem_restrictScalars A).1 (Algebra.adjoin_le ?_ ht)
  rintro _ ⟨a, rfl⟩
  exact (Subalgebra.mem_restrictScalars _).2 (aux_mem_lem_2352 y a c)

private abbrev auxDef_2330 : Algebra (aux_sym_7565 A y c) (aux_sym_7565 B y c) :=
  ((aux_sym_7565 A y c).val.toRingHom.codRestrict (aux_sym_7565 B y c)
    fun t => aux_mem_lem_595 y c t.2).toAlgebra

attribute [local instance] auxDef_2330

private theorem alg_hom_eq_lem_34 (t : aux_sym_7565 A y c) :
    ((algebraMap (aux_sym_7565 A y c) (aux_sym_7565 B y c) t : aux_sym_7565 B y c) : K) = t :=
  RingHom.codRestrict_apply _ _ _ t

private instance : IsScalarTower A (aux_sym_7565 A y c) (aux_sym_7565 B y c) :=
  IsScalarTower.of_algebraMap_eq fun _ => Subtype.ext (by simp [alg_hom_eq_lem_34])

private theorem aux_mem_lem_2714 {z : K} (hz : z ∈ aux_sym_7565 B y c) :
    ∃ m ∈ M, algebraMap A K m * z ∈ aux_sym_7565 A y c := by
  induction hz using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    exact ⟨1, M.one_mem, by simpa using aux_mem_lem_2352 y a c⟩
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

private theorem localization_lem_9 :
    IsLocalization (Algebra.algebraMapSubmonoid (aux_sym_7565 A y c) M) (aux_sym_7565 B y c) := by
  refine (isLocalization_iff _ _).mpr ⟨?_, fun z => ?_, fun {s t} h => ⟨1, ?_⟩⟩
  · rintro ⟨_, m, hm, rfl⟩
    rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply A B]
    exact (IsLocalization.map_units B ⟨m, hm⟩).map _
  · obtain ⟨m, hm, h⟩ := aux_mem_lem_2714 M y c z.2
    exact ⟨⟨⟨_, h⟩, ⟨_, m, hm, rfl⟩⟩, Subtype.ext (by simp [alg_hom_eq_lem_34, mul_comm])⟩
  · have h' := congrArg Subtype.val h
    rw [alg_hom_eq_lem_34, alg_hom_eq_lem_34] at h'
    rw [OneMemClass.coe_one, one_mul, one_mul]
    exact Subtype.ext h'

theorem aux_lem_22375 : localizationAlgHomSubmonoidDef_3 := by
  intro A B K ι _ _ _ _ _ _ _ M _ y c
  have := localization_lem_9 (B := B) M y c
  have : Algebra.IsPushout A B (aux_sym_7565 A y c) (aux_sym_7565 B y c) :=
    (Algebra.isPushout_of_isLocalization M B _ _).symm
  exact ⟨Algebra.IsPushout.equiv _ _ _ _, fun t => by
    simp [Algebra.IsPushout.equiv_tmul, alg_hom_eq_lem_34]⟩

end aux_sym_5167.aux_sym_6953.AuxNs1443
