module
public import Proofs.MvPolynomial.MvpolyLinIndepIdeal2

public section

namespace aux_sym_5167.aux_sym_6953.AuxNs1443

open aux_sym_5167.AuxNs256

variable {R K : Type} [CommRing R] [Field K] [Algebra R K]

private theorem of_localization_subalgebra_lem {A : Subalgebra R K} {h : R}
    [IsLocalization.Away h (aux_decl_45 K h)] (hle : A ≤ aux_decl_45 K h) :
    letI := (Subalgebra.inclusion hle).toAlgebra
    IsLocalization.Away (algebraMap R A h) (aux_decl_45 K h) := by
  let := (Subalgebra.inclusion hle).toAlgebra
  have aux_sym_5060 : ∀ r : R, algebraMap A (aux_decl_45 K h) (algebraMap R A r) = algebraMap R (aux_decl_45 K h) r :=
    fun _ ↦ rfl
  refine IsLocalization.Away.mk _ ?_ (fun z ↦ ?_) (fun a b hab ↦ ⟨0, ?_⟩)
  · rw [aux_sym_5060]
    exact IsLocalization.Away.algebraMap_isUnit h
  · obtain ⟨⟨a, -, n, rfl⟩, hz⟩ := IsLocalization.surj (Submonoid.powers h) z
    exact ⟨n, algebraMap R A a, by simpa [aux_sym_5060] using hz⟩
  · simpa using (Subalgebra.inclusion_injective hle) hab

theorem aux_lem_14178 : auxDef_6654 := by
  intro hloc h_step_53332 R K _ _ _ g F k _ ρ i h L _ _ _ _ hh hd hL
  obtain ⟨_, hmono⟩ := hloc R K F.injective h hh
  have hle : aux_decl_45 K (F.den i) ≤ aux_decl_45 K h := hmono _ hd
  let : Algebra (aux_decl_45 K (F.den i)) (aux_decl_45 K h) := (Subalgebra.inclusion hle).toAlgebra
  have : IsScalarTower (aux_decl_45 K (F.den i)) (aux_decl_45 K h) K :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let : Algebra (aux_decl_45 K (F.den i)) L :=
    ((algebraMap (aux_decl_45 K h) L).comp (algebraMap (aux_decl_45 K (F.den i)) (aux_decl_45 K h))).toAlgebra
  have : IsScalarTower (aux_decl_45 K (F.den i)) (aux_decl_45 K h) L :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have := of_localization_subalgebra_lem hle
  exact (h_step_53332 _ _ K _ (Submonoid.powers (algebraMap R _ h)) F.coord).2.1 L
    (ρ.regular i L hL)

end aux_sym_5167.aux_sym_6953.AuxNs1443
