module
public import Proofs.Kaehler.KaehlerMvpolyMatrix

public section

namespace aux_sym_5167.aux_sym_6953.AuxNs1443

open DirectSum

variable {A K : Type} [CommRing A] [Field K]

private def aux_sym_4475 (i : A →+* K) (σ : K →+* K) (d : ℤ) : Submodule ℤ A :=
  (AddMonoidHom.eqLocus (σ.toAddMonoidHom.comp i.toAddMonoidHom)
    ((AddMonoidHom.mulLeft ((2 : K) ^ d)).comp i.toAddMonoidHom)).toIntSubmodule

private theorem iff_of_ring_hom_lem_20 {i : A →+* K} {σ : K →+* K} {d : ℤ} {v : A} :
    v ∈ aux_sym_4475 i σ d ↔ σ (i v) = 2 ^ d * i v := Iff.rfl

private theorem of_ring_hom_lem_170 [CharZero K] (i : A →+* K) (σ : K →+* K) :
    SetLike.GradedMonoid (aux_sym_4475 i σ) where
  one_mem := by simp [iff_of_ring_hom_lem_20]
  mul_mem := by
    intro d e a b ha hb
    rw [iff_of_ring_hom_lem_20] at ha hb ⊢
    rw [map_mul, map_mul, ha, hb, zpow_add₀ two_ne_zero]
    ring

private theorem of_ring_hom_lem_47 [CharZero K] {i : A →+* K} (hi : Function.Injective i)
    (σ : K →+* K) : iSupIndep (aux_sym_4475 i σ) := by
  let E : ℤ → Submodule ℚ K := fun d ↦
    Module.End.eigenspace σ.toRatAlgHom.toLinearMap ((2 : ℚ) ^ d)
  have hE : iSupIndep E := (Module.End.eigenspaces_iSupIndep _).comp
    (zpow_right_injective₀ two_pos (by norm_num))
  have hmem : ∀ d, ∀ v ∈ aux_sym_4475 i σ d, i v ∈ E d := fun d v aux_sym_6589 ↦ by
    simp [E, iff_of_ring_hom_lem_20.1 aux_sym_6589, Rat.smul_def]
  intro d
  rw [Submodule.disjoint_def]
  intro v aux_sym_6589 hv'
  have hsup : ⨆ e, ⨆ (_ : e ≠ d), aux_sym_4475 i σ e ≤
      ((⨆ e, ⨆ (_ : e ≠ d), E e).restrictScalars ℤ).comap i.toIntAlgHom.toLinearMap :=
    iSup₂_le fun e he w hw ↦ le_iSup₂ (f := fun e (_ : e ≠ d) ↦ E e) e he (hmem e w hw)
  exact hi ((Submodule.disjoint_def.1 (hE d) _ (hmem d v aux_sym_6589) (hsup hv')).trans (map_zero i).symm)

theorem aux_lem_20504 : AuxNs3 := by
  intro A K _ _ _ i σ hi hA V _ ξ τ
  have htop : iSup (aux_sym_4475 i σ) = ⊤ := by
    rw [eq_top_iff, ← Submodule.toAddSubgroup_le, Submodule.top_toAddSubgroup, ← hA]
    exact (AddSubgroup.closure_le _).2 <|
      Set.iUnion_subset fun d w hw ↦ Submodule.mem_iSup_of_mem d hw
  let := of_ring_hom_lem_170 i σ
  let := (isInternal_submodule_of_iSupIndep_of_iSup_eq_top (of_ring_hom_lem_47 hi σ)
    htop).chooseDecomposition
  let : GradedRing (aux_sym_4475 i σ) := {}
  let f : ∀ d, aux_sym_4475 i σ d →+ V := fun d ↦
    (AddMonoidHom.mulLeft ((τ ^ d : Vˣ) : V)).comp
      (ξ.toAddMonoidHom.comp (aux_sym_4475 i σ d).subtype.toAddMonoidHom)
  have aux_sym_3753 : f 0 (GradedMonoid.GOne.one (A := fun n ↦ aux_sym_4475 i σ n)) = 1 := by
    simp [f]
  have hmul : ∀ {d e : ℤ} (a : aux_sym_4475 i σ d) (b : aux_sym_4475 i σ e),
      f (d + e) (GradedMonoid.GMul.mul (A := fun n ↦ aux_sym_4475 i σ n) a b) = f d a * f e b := by
    intro d e a b
    simp [f, zpow_add]
    ring
  refine ⟨(toSemiring f aux_sym_3753 hmul).comp (decomposeRingEquiv (aux_sym_4475 i σ)).toRingHom,
    fun d v aux_sym_6589 ↦ ?_⟩
  change toSemiring f aux_sym_3753 hmul (decompose (aux_sym_4475 i σ) v) = _
  rw [decompose_of_mem _ (iff_of_ring_hom_lem_20.2 aux_sym_6589), toSemiring_of]
  rfl

end aux_sym_5167.aux_sym_6953.AuxNs1443
