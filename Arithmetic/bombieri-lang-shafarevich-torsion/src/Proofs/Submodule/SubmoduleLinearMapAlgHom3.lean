import Proofs.Scheme.SchemeSheafIntermediateField2

noncomputable section

open DirectSum HomogeneousLocalization aux_sym_5167.V.aux_sym_956

namespace aux_sym_5167.AuxNs5459.AuxNs1160

variable {k K : Type} [Field k] [Field K] [Algebra k K]

def submoduleDef_130 (Y : AuxNs400 k K) : Submodule k K := Submodule.span k (Set.range Y.x)

abbrev auxDef_49 (Y : AuxNs400 k K) : Type := ⨁ d : ℕ, ↥(submoduleDef_130 Y ^ d)

def aux_decl_237 (Y : AuxNs400 k K) (d : ℕ) : Submodule k (auxDef_49 Y) :=
  LinearMap.range (DirectSum.lof k ℕ (fun d => ↥(submoduleDef_130 Y ^ d)) d)

variable (Y : AuxNs400 k K)

lemma aux_mem_lem_449 (d : ℕ) (v : ↥(submoduleDef_130 Y ^ d)) : DirectSum.of _ d v ∈ aux_decl_237 Y d :=
  ⟨v, rfl⟩

instance h_step_16716 : SetLike.GradedMonoid (aux_decl_237 Y) where
  one_mem := ⟨1, rfl⟩
  mul_mem := by
    rintro i j _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨⟨(a : K) * b, SetLike.mul_mem_graded a.2 b.2⟩,
      (DirectSum.of_mul_of (A := fun d => ↥(submoduleDef_130 Y ^ d)) a b).symm⟩

def aux_decl_758 : auxDef_49 Y →+ ⨁ d, aux_decl_237 Y d :=
  DirectSum.toAddMonoid fun d =>
    (DirectSum.of (fun d => ↥(aux_decl_237 Y d)) d).comp
      (LinearMap.rangeRestrict (DirectSum.lof k ℕ (fun d => ↥(submoduleDef_130 Y ^ d)) d)).toAddMonoidHom

lemma aux_lem_10878 (d : ℕ) (v : ↥(submoduleDef_130 Y ^ d)) :
    aux_decl_758 Y (DirectSum.of _ d v) =
      DirectSum.of (fun d => ↥(aux_decl_237 Y d)) d ⟨_, aux_mem_lem_449 Y d v⟩ := by
  simp [aux_decl_758]
  rfl

instance aux_lem_268 : DirectSum.Decomposition (aux_decl_237 Y) where
  decompose' := aux_decl_758 Y
  left_inv a := by
    induction a using DirectSum.induction_on with
    | zero => simp
    | of d v => rw [aux_lem_10878]; simp
    | add a b ha hb => rw [map_add, map_add, ha, hb]
  right_inv a := by
    induction a using DirectSum.induction_on with
    | zero => simp
    | of d v =>
      obtain ⟨v, w, rfl⟩ := v
      rw [DirectSum.coeAddMonoidHom_of]
      exact aux_lem_10878 Y d w
    | add a b ha hb => rw [map_add, map_add, ha, hb]

instance h_step_46788 : GradedRing (aux_decl_237 Y) where

lemma aux_eq_lem_11238 {d : ℕ} {a : auxDef_49 Y} (ha : a ∈ aux_decl_237 Y d) :
    ∃ v, a = DirectSum.of _ d v := by
  obtain ⟨v, rfl⟩ := ha
  exact ⟨v, rfl⟩

def aux_sym_42 : auxDef_49 Y →ₐ[k] K := DirectSum.coeAlgHom (fun d => submoduleDef_130 Y ^ d)

@[simp] lemma aux_eq_lem_9 (d : ℕ) (v : ↥(submoduleDef_130 Y ^ d)) : aux_sym_42 Y (DirectSum.of _ d v) = v :=
  DirectSum.coeAlgHom_of _ _ _

lemma aux_eq_zero_lem_1143 {d : ℕ} {a : auxDef_49 Y} (ha : a ∈ aux_decl_237 Y d) (h : aux_sym_42 Y a = 0) :
    a = 0 := by
  obtain ⟨v, rfl⟩ := aux_eq_lem_11238 Y ha
  rw [aux_eq_lem_9] at h
  rw [show v = 0 from Subtype.ext h, map_zero]

lemma aux_mem_lem_882 (b : Fin (Y.M + 1)) : Y.x b ∈ submoduleDef_130 Y ^ 1 := by
  rw [pow_one]
  exact Submodule.subset_span ⟨b, rfl⟩

def aux_sym_271 (b : Fin (Y.M + 1)) : auxDef_49 Y := DirectSum.of _ 1 ⟨Y.x b, aux_mem_lem_882 Y b⟩

lemma aux_sym_4821 (b : Fin (Y.M + 1)) : aux_sym_271 Y b ∈ aux_decl_237 Y 1 := aux_mem_lem_449 Y 1 _

@[simp] lemma aux_eq_lem_14896 (b : Fin (Y.M + 1)) : aux_sym_42 Y (aux_sym_271 Y b) = Y.x b := aux_eq_lem_9 Y 1 _

end aux_sym_5167.AuxNs5459.AuxNs1160
