import Proofs.SchemesCurves.HyperbolicHyperbolicFinite

noncomputable section

open DirectSum HomogeneousLocalization Arithmetic2.V.SchemeSetting

namespace Arithmetic2.Hyperbolic.MatrixLinearNs414

variable {k K : Type} [Field k] [Field K] [Algebra k K]

def submoduleDef_288 (Y : ArtinGaloisNs80 k K) : Submodule k K := Submodule.span k (Set.range Y.x)

abbrev SubmoduleStruct (Y : ArtinGaloisNs80 k K) : Type := ⨁ d : ℕ, ↥(submoduleDef_288 Y ^ d)

def submoduleDef_10 (Y : ArtinGaloisNs80 k K) (d : ℕ) : Submodule k (SubmoduleStruct Y) :=
  LinearMap.range (DirectSum.lof k ℕ (fun d => ↥(submoduleDef_288 Y ^ d)) d)

variable (Y : ArtinGaloisNs80 k K)

lemma matrix_linear_mem_lem_420 (d : ℕ) (v : ↥(submoduleDef_288 Y ^ d)) : DirectSum.of _ d v ∈ submoduleDef_10 Y d :=
  ⟨v, rfl⟩

instance h_step_hyp_18924 : SetLike.GradedMonoid (submoduleDef_10 Y) where
  one_mem := ⟨1, rfl⟩
  mul_mem := by
    rintro i j _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨⟨(a : K) * b, SetLike.mul_mem_graded a.2 b.2⟩,
      (DirectSum.of_mul_of (A := fun d => ↥(submoduleDef_288 Y ^ d)) a b).symm⟩

def sum_eq_lem_1494 : SubmoduleStruct Y →+ ⨁ d, submoduleDef_10 Y d :=
  DirectSum.toAddMonoid fun d =>
    (DirectSum.of (fun d => ↥(submoduleDef_10 Y d)) d).comp
      (LinearMap.rangeRestrict (DirectSum.lof k ℕ (fun d => ↥(submoduleDef_288 Y ^ d)) d)).toAddMonoidHom

lemma matrix_linear_eq_lem_4554 (d : ℕ) (v : ↥(submoduleDef_288 Y ^ d)) :
    sum_eq_lem_1494 Y (DirectSum.of _ d v) =
      DirectSum.of (fun d => ↥(submoduleDef_10 Y d)) d ⟨_, matrix_linear_mem_lem_420 Y d v⟩ := by
  simp [sum_eq_lem_1494]
  rfl

instance polynomial_rings_eq_lem_52 : DirectSum.Decomposition (submoduleDef_10 Y) where
  decompose' := sum_eq_lem_1494 Y
  left_inv a := by
    induction a using DirectSum.induction_on with
    | zero => simp
    | of d v => rw [matrix_linear_eq_lem_4554]; simp
    | add a b ha hb => rw [map_add, map_add, ha, hb]
  right_inv a := by
    induction a using DirectSum.induction_on with
    | zero => simp
    | of d v =>
      obtain ⟨v, w, rfl⟩ := v
      rw [DirectSum.coeAddMonoidHom_of]
      exact matrix_linear_eq_lem_4554 Y d w
    | add a b ha hb => rw [map_add, map_add, ha, hb]

instance h_step_hyp_52854 : GradedRing (submoduleDef_10 Y) where

lemma matrix_linear_exists_lem_1022 {d : ℕ} {a : SubmoduleStruct Y} (ha : a ∈ submoduleDef_10 Y d) :
    ∃ v, a = DirectSum.of _ d v := by
  obtain ⟨v, rfl⟩ := ha
  exact ⟨v, rfl⟩

def value_2 : SubmoduleStruct Y →ₐ[k] K := DirectSum.coeAlgHom (fun d => submoduleDef_288 Y ^ d)

@[simp] lemma matrix_linear_eq_zero_lem (d : ℕ) (v : ↥(submoduleDef_288 Y ^ d)) : value_2 Y (DirectSum.of _ d v) = v :=
  DirectSum.coeAlgHom_of _ _ _

lemma matrix_linear_eq_zero_lem_866 {d : ℕ} {a : SubmoduleStruct Y} (ha : a ∈ submoduleDef_10 Y d) (h : value_2 Y a = 0) :
    a = 0 := by
  obtain ⟨v, rfl⟩ := matrix_linear_exists_lem_1022 Y ha
  rw [matrix_linear_eq_zero_lem] at h
  rw [show v = 0 from Subtype.ext h, map_zero]

lemma submodule_mem_lem_144 (b : Fin (Y.M + 1)) : Y.x b ∈ submoduleDef_288 Y ^ 1 := by
  rw [pow_one]
  exact Submodule.subset_span ⟨b, rfl⟩

def artinGaloisDef_50 (b : Fin (Y.M + 1)) : SubmoduleStruct Y := DirectSum.of _ 1 ⟨Y.x b, submodule_mem_lem_144 Y b⟩

lemma matrix_linear_mem_lem_1166 (b : Fin (Y.M + 1)) : artinGaloisDef_50 Y b ∈ submoduleDef_10 Y 1 := matrix_linear_mem_lem_420 Y 1 _

@[simp] lemma matrix_linear_eq_lem_12618 (b : Fin (Y.M + 1)) : value_2 Y (artinGaloisDef_50 Y b) = Y.x b := matrix_linear_eq_zero_lem Y 1 _

end Arithmetic2.Hyperbolic.MatrixLinearNs414
