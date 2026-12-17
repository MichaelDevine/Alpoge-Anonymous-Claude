import Proofs.NumberField.NumberFieldMatrixFinrank29
import Proofs.Matrix.MatrixSubmoduleAlgHomExists
import Proofs.Matrix.MatrixSubmoduleRingHom2
import Proofs.Convex.ConvexMatrixRingHomMem

namespace AuxNs4304.AuxNs98.AuxNs6016

open AuxNs2092.K SchemeGaloisNs Matrix CategoryTheory AlgebraicGeometry
open scoped ComplexOrder

variable {K : AuxStruct297} {A : AuxNs4256 K} {σ : K →+* ℂ} {m g : ℕ} {U : A.X.left.Opens}

theorem of_complex_lem_70 {t : Fin (dim A) → Γ(A.X.left, U)} {u : (Fin (dim A) → ℂ) →+ aux_sym_3628 A σ} (hu : RingHomComplexDerivStruct t u) :
    aux_sym_2950.T.AuxNs420 u.ker :=
  AuxNs372.aux_lem_14224 K (aux_sym_4240.aux_sym_7528.aux_sym_3836 A) U t σ u ⟨hu.1, hu.2, hu.3, hu.4⟩

theorem aux_lem_24918 {t : Fin g → Γ(A.X.left, U)} {u : (Fin g → ℂ) →+ aux_sym_3628 A σ} (c : AuxNs6103 A.X (Fin m))
    (hu : RingHomComplexDerivStruct t u) (hΛ : aux_sym_2950.T.AuxNs420 u.ker) :
    ∃ (H : Matrix (Fin g) (Fin g) ℂ) (ϑ : (Fin g → ℂ) → Fin m → ℂ), aux_sym_2950.T.aux_sym_3548 u.ker H ϑ ∧
      ∀ z, c.AuxNs2941 (u z).aux_decl_92 (ϑ z) := by
  classical
  have aux_sym_3901 : ∀ z j, ⊤ ≤ (u z).aux_decl_92 ⁻¹ᵁ c.domain j → ev (u z).aux_decl_92 (c.domain j) (c.ratio j j) = 1 := by
    intro z j h
    rw [c.aux_sym_6992 j]
    simp [ev, h]
  let R : Set (Fin g → ℂ) → ((Fin g → ℂ) → Fin m → ℂ) → Prop := fun W q => ∃ j,
    W = {z | ⊤ ≤ (u z).aux_decl_92 ⁻¹ᵁ c.domain j} ∧ q = fun z i => ev (u z).aux_decl_92 (c.domain j) (c.ratio j i)
  let co : aux_sym_1701.AuxStruct9 A.X (Fin m) := ⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩
  have h_step_15082 : ∀ x, ∃ j, ⊤ ≤ (u x).aux_decl_92 ⁻¹ᵁ c.domain j := fun x => by
    obtain ⟨y, j, hj, -⟩ := co.aux_sym_4273 (u x).aux_decl_92
    exact ⟨j, hj⟩
  have aux_sym_1771 : aux_sym_2950.T.AuxStruct67 u.ker R := by
    refine ⟨fun x => ?_, fun W q k => ?_, fun W q W' q' k k' => ?_, fun l hl W q k => ?_⟩
    · obtain ⟨j, hj⟩ := h_step_15082 x
      exact ⟨_, _, hj, j, rfl, rfl⟩
    · obtain ⟨j, rfl, rfl⟩ := k
      refine ⟨(hu.aux_sym_5811 _ (c.ratio j j)).1, differentiableOn_pi.2 fun i => (hu.aux_sym_5811 _ (c.ratio j i)).2,
        fun z hz => Filter.Eventually.frequently ?_⟩
      filter_upwards [(hu.aux_sym_5811 _ (c.ratio j j)).1.mem_nhds hz] with y hy e
      have := congrFun e j
      rw [aux_sym_3901 y j hy] at this
      exact one_ne_zero this
    · obtain ⟨j, rfl, rfl⟩ := k
      obtain ⟨j', rfl, rfl⟩ := k'
      refine ⟨fun z => ev (u z).aux_decl_92 (c.domain j') (c.ratio j' j),
        (hu.aux_sym_5811 _ (c.ratio j' j)).2.mono Set.inter_subset_right, fun z hz => funext fun i => ?_⟩
      rw [Pi.smul_apply, smul_eq_mul]
      exact c.ratio_mul ℂ (u z).aux_decl_92 j j' i hz.1 hz.2
    · obtain ⟨j, rfl, rfl⟩ := k
      have e : ∀ z, u (z + l) = u z := fun z => by
        rw [map_add, (AddMonoidHom.mem_ker).1 hl, add_zero]
      exact ⟨j, by ext z; simp only [Set.mem_preimage, Set.mem_ofPred_eq, e], by funext z; simp only [e]⟩
  obtain ⟨H, ϑ, aux_sym_6746, aux_sym_4395⟩ := aux_sym_1771.aux_sym_153 hΛ
  refine ⟨H, ϑ, aux_sym_6746, fun z => ?_⟩
  obtain ⟨j, hj⟩ := h_step_15082 z
  obtain ⟨d, d0, hd⟩ := aux_sym_4395 _ _ ⟨j, rfl, rfl⟩ z hj
  have e : ϑ z j = d := by
    rw [hd, Pi.smul_apply, smul_eq_mul, aux_sym_3901 z j hj, mul_one]
  refine ⟨j, hj, e ▸ d0.isUnit, fun i => ?_⟩
  rw [e, hd, Pi.smul_apply, smul_eq_mul]

end AuxNs4304.AuxNs98.AuxNs6016
