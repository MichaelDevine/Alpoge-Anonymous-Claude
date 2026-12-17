import Proofs.Matrix.MatrixFinrankSubmoduleDefs
import Proofs.LinearMap.LinearMapComplexInnerProdEq

set_option autoImplicit false
noncomputable section
open Complex Polynomial
open aux_sym_4033 aux_sym_4033.aux_sym_8701

namespace aux_sym_7646.aux_sym_8701
namespace aux_sym_10729

def algHomComplexDef_17 (S : Type) [NormedAddCommGroup S] [InnerProductSpace ℂ S] : (S →L[ℂ] S) →ₐ[ℂ] Module.End ℂ S :=
  AlgHom.mk' ContinuousLinearMap.toLinearMapRingHom fun _ _ => rfl

variable {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S]

theorem eq_of_complex_lem_890 (n : ℕ) (T : S →L[ℂ] S) : aux_sym_178 n (aux_sym_261 T) = aux_sym_261 (aux_sym_178 n T) := by
  show aux_sym_178 n (algHomComplexDef_17 S T) = algHomComplexDef_17 S (aux_sym_178 n T)
  simp only [aux_sym_178, aux_sym_297, map_sum, map_smul, aeval_algHom_apply]
theorem of_complex_lem_16 {n : ℕ} {T : S →L[ℂ] S} (h : finsetAevalDef_2 n T) : finsetAevalDef_2 n (aux_sym_261 T) :=
  (aeval_algHom_apply (algHomComplexDef_17 S) T _).trans ((congrArg (algHomComplexDef_17 S) h).trans (map_zero _))
theorem of_complex_lem_17 {T X : S →L[ℂ] S} {c : ℂ} (h : aux_sym_7418 T X c) : aux_sym_7418 (aux_sym_261 T) (aux_sym_261 X) c := by
  have a : algHomComplexDef_17 S (T * X - X * T) = algHomComplexDef_17 S (c • X) := congrArg (algHomComplexDef_17 S) h
  rw [map_sub, map_mul, map_mul, map_smul] at a
  exact a
theorem of_complex_lem_399 {L Λ h : S →L[ℂ] S} (s : AuxStruct301 L Λ h) : AuxStruct301 (aux_sym_261 L) (aux_sym_261 Λ) (aux_sym_261 h) := by
  have a := congrArg (algHomComplexDef_17 S) s.aux_sym_10223
  rw [map_sub, map_mul, map_mul] at a
  exact ⟨a, of_complex_lem_17 s.hL, of_complex_lem_17 s.hΛ, s.nil.map (algHomComplexDef_17 S)⟩
theorem aux_eq_lem_14955 (P : AuxNs1780 S) : aux_sym_261 P.T = aux_sym_261 P.N + I • (aux_sym_261 P.L - aux_sym_261 P.Λ) := by
  show algHomComplexDef_17 S (P.N + I • (P.L - P.Λ)) = algHomComplexDef_17 S P.N + I • (algHomComplexDef_17 S P.L - algHomComplexDef_17 S P.Λ)
  rw [map_add, map_smul, map_sub]
theorem aux_sym_3639 {x x' y y' : S →L[ℂ] S} (a : AuxStruct17 (aux_sym_261 x) (aux_sym_261 x')) (b : AuxStruct17 (aux_sym_261 y) (aux_sym_261 y')) :
    AuxStruct17 (aux_sym_261 (x + y)) (aux_sym_261 (x' + y')) := fun u v => aux_lem_3450 a b u v
theorem aux_sym_1083 {x x' y y' : S →L[ℂ] S} (a : AuxStruct17 (aux_sym_261 x) (aux_sym_261 x')) (b : AuxStruct17 (aux_sym_261 y) (aux_sym_261 y')) :
    AuxStruct17 (aux_sym_261 (x * y)) (aux_sym_261 (y' * x')) := fun u v => aux_lem_16729 a b u v

end aux_sym_10729

open aux_sym_10729 in
theorem aux_lem_17633 : algHomComplexListDef → complexDef_524 → normDef_6 := by
  intro A1 A2 S _ _ P h
  have aux_sym_1412 : P.N ∈ P.aux_sym_299 := Algebra.subset_adjoin (by simp)
  have aux_sym_3102 : P.L ∈ P.aux_sym_299 := Algebra.subset_adjoin (by simp)
  have h_step_23467 : P.Λ ∈ P.aux_sym_299 := Algebra.subset_adjoin (by simp)
  have aux_sym_4469 : P.T ∈ P.aux_sym_299 := add_mem aux_sym_1412 (P.aux_sym_299.smul_mem (sub_mem aux_sym_3102 h_step_23467) I)
  have aux_sym_442 : P.h ∈ P.aux_sym_299 := h.sl.aux_sym_10223 ▸ sub_mem (mul_mem aux_sym_3102 h_step_23467) (mul_mem h_step_23467 aux_sym_3102)
  have aux_sym_6784 : AuxStruct17 (aux_sym_261 P.T) (aux_sym_261 P.T) := by
    rw [aux_eq_lem_14955]; exact of_complex_lem_428 h.fld_627 h.fld_244
  obtain ⟨h_step_28114, -, h_step_47035⟩ := ((A1 (S →L[ℂ] S) P.n P.T).2.1 (fun x x' => x ∈ P.aux_sym_299 ∧ x' ∈ P.aux_sym_299 ∧ AuxStruct17 (aux_sym_261 x) (aux_sym_261 x')) P.T
    ⟨one_mem _, one_mem _, fun _ _ => rfl⟩ ⟨aux_sym_4469, aux_sym_4469, aux_sym_6784⟩
    (fun x x' y y' a b => ⟨⟨add_mem a.1 b.1, add_mem a.2.1 b.2.1, aux_sym_3639 a.2.2 b.2.2⟩,
      ⟨mul_mem a.1 b.1, mul_mem b.2.1 a.2.1, aux_sym_1083 a.2.2 b.2.2⟩⟩)
    fun c x x' a => ⟨P.aux_sym_299.smul_mem a.1 _, P.aux_sym_299.smul_mem a.2.1 _, fun u v => complex_lem_63 c a.2.2 u v⟩).2
  have aux_sym_9323 : P.σ * P.σ = 1 := ((A1 (S →L[ℂ] S) P.n P.T).2.2.1 h.aux_sym_8744).2.2.2.2.1
  obtain ⟨aux_sym_10280, -, E2, -⟩ := A1 (Module.End ℂ S) P.n (aux_sym_261 P.T)
  obtain ⟨-, -, -, -, s, -, s2, s1, -⟩ := E2 (of_complex_lem_16 h.aux_sym_8744)
  have s0 := fun X c => (aux_sym_10280 (aux_sym_261 P.T) X c).2
  have h_step_5853 : aux_sym_178 P.n (aux_sym_261 P.T) = aux_sym_261 P.σ := eq_of_complex_lem_890 _ _
  rw [h_step_5853] at s s2 s1 s0
  have sl := of_complex_lem_399 h.sl
  obtain ⟨⟨r1, r2, aux_sym_1252⟩, ⟨aux_sym_3055, aux_sym_2416, aux_sym_9490, aux_sym_4648, h_step_39768, aux_sym_2875⟩, aux_sym_8663, aux_sym_1726, aux_sym_9842⟩ := aux_decl_21 (c := P.aux_sym_7769) (p := P.aux_sym_310) (q := P.aux_sym_2528) (d' := P.d')
    (p' := P.complexDef_409) (q' := P.complexDef_181) sl.aux_sym_10223 sl.hΛ (h.aux_sym_1420.map (algHomComplexDef_17 S)) (h.aux_sym_6417.map (algHomComplexDef_17 S)) h.sq h.aux_sym_5268 h.hd rfl h.aux_sym_10849 rfl rfl (aux_eq_lem_14955 P)
    rfl rfl rfl (fun Z c w => A2 _ _ _ _ Z 2 sl c (w.trans (congrArg (fun t : ℂ => t • Z) (by norm_num)))) s s0
    (fun X w => (s1 X w).2.2) (fun X w => (s2 X w).2.2) h.fld_627 h.aux_sym_9194
  refine ⟨r1, r2, aux_sym_1252, h_step_47035, aux_sym_9323, h_step_28114, aux_sym_442, aux_sym_3055, aux_sym_2416, aux_sym_9490, aux_sym_4648, h_step_39768, aux_sym_2875, aux_sym_8663, aux_sym_1726, fun y hy => ?_, aux_sym_9842⟩
  refine Algebra.adjoin_induction (p := fun y _ => ∃ y' ∈ P.aux_sym_299, AuxStruct17 (aux_sym_261 y) (aux_sym_261 y')) (fun x hx => ?_) (fun r => ?_)
    (fun x y _ _ a b => ?_) (fun x y _ _ a b => ?_) hy
  · rcases hx with rfl | rfl | rfl
    exacts [⟨_, aux_sym_1412, h.fld_627⟩, ⟨_, h_step_23467, h.fld_244⟩, ⟨_, aux_sym_3102, h.fld_244.symm⟩]
  · rw [Algebra.algebraMap_eq_smul_one]
    exact ⟨(starRingEnd ℂ r) • 1, P.aux_sym_299.smul_mem (one_mem _) _, fun u v => complex_lem_161 r aux_lem_10833 u v⟩
  · obtain ⟨x', m, a⟩ := a
    obtain ⟨y', m', b⟩ := b
    exact ⟨x' + y', add_mem m m', aux_sym_3639 a b⟩
  · obtain ⟨x', m, a⟩ := a
    obtain ⟨y', m', b⟩ := b
    exact ⟨y' * x', mul_mem m' m, aux_sym_1083 a b⟩

end aux_sym_7646.aux_sym_8701
