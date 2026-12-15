module

public import Proofs.ArtinGalois.ArtinGaloisNs2714DiffLt

@[expose] public section

namespace ArtinDedekindLSeries.ArtinGaloisNs2714

noncomputable section

open NumberField IsDedekindDomain

variable {G : Type} [Group G] [Fintype G]

namespace ArtinGaloisNs1434

variable {H : Subgroup G} {V : Type} [AddCommGroup V] [Module ℂ V] {τ : Representation ℂ G V}

def matrixZmodDef_34 (w : V) (hw : w ∈ Representation.invariants (τ.comp H.subtype)) : G ⧸ H → V :=
  Quotient.lift (s := QuotientGroup.leftRel H) (fun g => τ g w) (by
    intro a b hab
    have hab' : a⁻¹ * b ∈ H := QuotientGroup.leftRel_apply.mp hab
    have hfix : τ (a⁻¹ * b) w = w :=
      (Representation.mem_invariants (τ.comp H.subtype) w).1 hw ⟨_, hab'⟩
    calc τ a w = τ a (τ (a⁻¹ * b) w) := by rw [hfix]
      _ = τ b w := by rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left])

theorem artin_galois_eq_of_rep_lem_18 (w : V) (hw : w ∈ Representation.invariants (τ.comp H.subtype)) (a : G) :
    matrixZmodDef_34 w hw (a : G ⧸ H) = τ a w :=
  rfl

theorem artin_galois_eq_of_rep_lem_4 (w : V) (hw : w ∈ Representation.invariants (τ.comp H.subtype)) (g : G) (q : G ⧸ H) :
    matrixZmodDef_34 w hw (g • q) = τ g (matrixZmodDef_34 w hw q) := by
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
  rw [MulAction.Quotient.smul_coe, smul_eq_mul, artin_galois_eq_of_rep_lem_18, artin_galois_eq_of_rep_lem_18, map_mul,
    Module.End.mul_apply]

def extend_2 (w : V) (hw : w ∈ Representation.invariants (τ.comp H.subtype)) :
    MonoidAlgebra ℂ (G ⧸ H) →ₗ[ℂ] V :=
  Finsupp.linearCombination ℂ (matrixZmodDef_34 w hw) ∘ₗ (MonoidAlgebra.coeffLinearEquiv ℂ).toLinearMap

theorem combinatorics_graph_eq_lem_5012 (w : V) (hw : w ∈ Representation.invariants (τ.comp H.subtype)) (q : G ⧸ H) (c : ℂ) :
    extend_2 w hw (MonoidAlgebra.single q c) = c • matrixZmodDef_34 w hw q := by
  simp [extend_2, MonoidAlgebra.coeff_single]

theorem rep_eq_lem (f : MonoidAlgebra ℂ (G ⧸ H) →ₗ[ℂ] V)
    (hf : f ∈ ((Representation.ofMulAction ℂ G (G ⧸ H)).linHom τ).invariants) (g : G)
    (x : MonoidAlgebra ℂ (G ⧸ H)) :
    f (Representation.ofMulAction ℂ G (G ⧸ H) g x) = τ g (f x) := by
  have h1 : Representation.ofMulAction ℂ G (G ⧸ H) g⁻¹
      (Representation.ofMulAction ℂ G (G ⧸ H) g x) = x := by
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
  have h2 := LinearMap.congr_fun ((Representation.mem_invariants _ f).1 hf g)
    (Representation.ofMulAction ℂ G (G ⧸ H) g x)
  rw [Representation.linHom_apply] at h2
  simp only [LinearMap.comp_apply, h1] at h2
  exact h2.symm

theorem convex_measure_exists_of_log_lem_4 (w : V) (hw : w ∈ Representation.invariants (τ.comp H.subtype)) :
    extend_2 w hw ∈ ((Representation.ofMulAction ℂ G (G ⧸ H)).linHom τ).invariants := by
  rw [Representation.mem_invariants]
  intro g
  apply MonoidAlgebra.lhom_ext'
  intro q
  apply LinearMap.ext
  intro c
  simp only [LinearMap.comp_apply, MonoidAlgebra.lsingle_apply, Representation.linHom_apply,
    Representation.ofMulAction_single, combinatorics_graph_eq_lem_5012, map_smul]
  rw [← artin_galois_eq_of_rep_lem_4, smul_inv_smul]

variable (H τ) in
def absDef_28 : ((Representation.ofMulAction ℂ G (G ⧸ H)).linHom τ).invariants ≃ₗ[ℂ]
    Representation.invariants (τ.comp H.subtype) where
  toFun f := ⟨f.1 (MonoidAlgebra.single ((1 : G) : G ⧸ H) 1), by
    rw [Representation.mem_invariants]
    intro h
    have hh : ((h : G) : G ⧸ H) = ((1 : G) : G ⧸ H) := QuotientGroup.eq.2 (by simp)
    show τ (h : G) (f.1 _) = _
    rw [← rep_eq_lem f.1 f.2, Representation.ofMulAction_single, MulAction.Quotient.smul_coe,
      smul_eq_mul, mul_one, hh]⟩
  map_add' f g := by
    apply Subtype.ext
    simp
  map_smul' c f := by
    apply Subtype.ext
    simp
  invFun w := ⟨extend_2 w.1 w.2, convex_measure_exists_of_log_lem_4 w.1 w.2⟩
  left_inv f := by
    apply Subtype.ext
    dsimp only
    apply MonoidAlgebra.lhom_ext'
    intro q
    apply LinearMap.ext
    intro c
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
    simp only [LinearMap.comp_apply, MonoidAlgebra.lsingle_apply, combinatorics_graph_eq_lem_5012, artin_galois_eq_of_rep_lem_18]
    rw [← rep_eq_lem f.1 f.2, Representation.ofMulAction_single, MulAction.Quotient.smul_coe,
      smul_eq_mul, mul_one, ← map_smul, MonoidAlgebra.smul_single', mul_one]
  right_inv w := by
    apply Subtype.ext
    dsimp only
    rw [combinatorics_graph_eq_lem_5012, artin_galois_eq_of_rep_lem_18, map_one, Module.End.one_apply, one_smul]

end ArtinGaloisNs1434

theorem rep_finrank_eq_lem (H : Subgroup G) {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (τ : Representation ℂ G V) :
    Module.finrank ℂ ((Representation.ofMulAction ℂ G (G ⧸ H)).linHom τ).invariants =
      Module.finrank ℂ (Representation.invariants (τ.comp H.subtype)) :=
  (ArtinGaloisNs1434.absDef_28 H τ).finrank_eq

end

end ArtinDedekindLSeries.ArtinGaloisNs2714
