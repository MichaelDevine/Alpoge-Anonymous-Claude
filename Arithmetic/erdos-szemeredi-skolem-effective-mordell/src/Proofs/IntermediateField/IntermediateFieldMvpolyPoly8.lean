module
public import Proofs.MvPolynomial.MvpolyPolyMatrix18

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs2876
open MvPolynomial aux_sym_5167.V.aux_sym_7037 AuxNs523

variable {E : AuxNs1828} {ι : Type} {w : ι → E.K} {g : ℕ}

namespace AuxNs400
variable (M : AuxNs400 g w)

attribute [local instance] mvpolyAevalDef_96 mvpolyLocalizationDef_7

def mvpolySubmoduleSubalgebraDef (m : ℕ) (O : Subalgebra (MvPolynomial (Fin M.dim) ℚ) (gen w)) : Prop :=
  ∃ z : Fin m → gen w, Subalgebra.toSubmodule O = Submodule.span (MvPolynomial (Fin M.dim) ℚ) (Set.range z) ∧
    M.auxDef_8051.AuxStruct302 m fun i => (z i : E.K)

theorem of_mvpoly_alg_hom_lem_8 (G : ℕ → ℕ) (h_step_30401 : mvpolySubmoduleSubringDef G) {m : ℕ} (hm : aux_sym_388 m M.aux_sym_8326)
    {O O' : Subalgebra (MvPolynomial (Fin M.dim) ℚ) (gen w)} (hO : M.mvpolySubmoduleSubalgebraDef m O) (h_step_26703 : M.order ≤ O)
    (h_step_27837 : (O' : Set (gen w)) = aux_decl_480 (mvpolySubalgebraDef O (map (algebraMap ℤ ℚ) M.aux_sym_8326))) :
    M.mvpolySubmoduleSubalgebraDef (G m) O' := by
  obtain ⟨z, hz, aux_sym_9871⟩ := hO
  let aux_sym_7050 : Subring E.K := O.toSubring.map (gen w).val.toRingHom
  have h_step_22432 : (aux_sym_7050 : Set E.K) = Subtype.val '' (O : Set (gen w)) := Subring.coe_map _ _
  have h_step_26873 : (aux_sym_7050 : Set E.K) = Submodule.span (subalgebraDef_35 M.auxDef_4476) (Set.range fun i => (z i : E.K)) := by
    rw [h_step_22432, M.mvpoly_submodule_lem z, ← hz]
    rfl
  have hint : ∀ x ∈ gen (Sum.elim M.auxDef_4476 fun i => (z i : E.K)), IsIntegral (subalgebraDef_35 M.auxDef_4476) x →
      aeval (R := ℤ) M.auxDef_4476 M.aux_sym_8326 * x ∈ aux_sym_7050 := by
    intro x hx hxi
    have hle : gen (Sum.elim M.auxDef_4476 fun i => (z i : E.K)) ≤ gen w := by
      refine IntermediateField.adjoin_le_iff.mpr ?_
      rintro _ ⟨k | i, rfl⟩
      · rw [Sum.elim_inl, ← aux_eq_lem_1155]; exact (M.aux_decl_824 k).2
      · exact (z i).2
    let xl : gen w := ⟨x, hle hx⟩
    have hmem : map (algebraMap ℤ ℚ) M.aux_sym_8326 • xl ∈ O := h_step_26703 (M.alg_hom_mem_of_mvpoly_lem_2 (M.mvpoly_lem_184 (x := xl) hxi))
    rw [← SetLike.mem_coe, h_step_22432]
    refine ⟨_, hmem, ?_⟩
    rw [Algebra.smul_def, IntermediateField.coe_mul, alg_hom_aeval_eq_lem, aeval_map_algebraMap]
  obtain ⟨z₁, h_step_33306, hz'⟩ := h_step_30401 M.auxDef_8051 m (fun i => (z i : E.K)) M.aux_sym_8326 aux_sym_7050 aux_sym_9871 hm M.aux_ne_zero_lem_217 h_step_26873 hint
  let z' : Fin (G m) → E.K := z₁
  have h_step_10179 : (Submodule.span (subalgebraDef_35 M.auxDef_4476) (Set.range z') : Set E.K) = Subtype.val '' (O' : Set (gen w)) := by
    rw [h_step_27837, ← M.alg_hom_aeval_eq_of_mvpoly_lem_6 O M.aux_sym_8326 M.aux_ne_zero_lem_217]
    exact hz'
  have hex : ∀ i, ∃ y ∈ O', (y : E.K) = z' i := fun i => by
    have : z' i ∈ Submodule.span (subalgebraDef_35 M.auxDef_4476) (Set.range z') := Submodule.subset_span (Set.mem_range_self i)
    rw [← SetLike.mem_coe, h_step_10179] at this
    exact this
  choose aux_sym_10578 h_step_8231 h_step_6087 using hex
  have h_step_45611 : (fun i => (aux_sym_10578 i : E.K)) = z' := funext h_step_6087
  refine ⟨aux_sym_10578, ?_, h_step_45611 ▸ (h_step_33306 : M.auxDef_8051.AuxStruct302 (G m) z')⟩
  apply SetLike.coe_injective
  apply Set.image_injective.mpr Subtype.val_injective
  rw [Subalgebra.coe_toSubmodule, ← h_step_10179, ← M.mvpoly_submodule_lem aux_sym_10578, h_step_45611]

theorem of_poly_lem_88 (G : ℕ → ℕ) (hR : AuxNs32.aux_sym_309 G) {m : ℕ} (hdim : M.dim ≤ m)
    (aux_sym_8921 : M.minimal.natDegree ≤ m) (hsize : G (2 * g + 1) ≤ m) : M.mvpolySubmoduleSubalgebraDef m M.order := by
  have hpos : 0 < M.mvpolyLocalizationDef.dim := M.mvpolyLocalizationDef.dim_pos
  have h_step_302 : M.mvpolyLocalizationDef.dim ≤ m := M.poly_eq_lem ▸ aux_sym_8921
  have h_step_13311 : M.mvpolyLocalizationDef.dim ≤ g := M.poly_eq_lem ▸ M.size.2.2.2.2.2.1.1
  let z : Fin m → gen w := fun i => M.mvpolyLocalizationDef.basis ⟨i % M.mvpolyLocalizationDef.dim, Nat.mod_lt _ hpos⟩
  refine ⟨z, ?_, ?_, ?_, fun i => ?_⟩
  · rw [mvpoly_submodule_lem_2]
    congr 1
    apply Set.Subset.antisymm
    · rintro _ ⟨j, rfl⟩
      exact ⟨⟨j, by omega⟩, by simp only [z, Nat.mod_eq_of_lt j.2]⟩
    · rintro _ ⟨i, rfl⟩
      exact ⟨_, rfl⟩
  · show Fintype.card (Fin M.dim) ≤ m
    rw [Fintype.card_fin]; exact hdim
  · show Fintype.card (Fin m) ≤ m
    rw [Fintype.card_fin]
  · have hcoe : (z i : E.K) = M.aevalDef_3 ^ (i % M.mvpolyLocalizationDef.dim) := by
      simp only [z, PowerBasis.coe_basis, aux_eq_lem_39, IntermediateField.coe_pow, aux_eq_lem_13692]
    have hi : i % M.mvpolyLocalizationDef.dim ≤ 2 * g + 1 := by
      have := Nat.mod_lt (i : ℕ) hpos; omega
    have h := aux_lem_3156 hsize (M.aux_lem_18507 G hR hi)
    rw [← hcoe] at h
    exact h

theorem mvpoly_alg_hom_le_lem : (map (algebraMap ℤ ℚ) M.aux_sym_8326).totalDegree ≤ 8 * g ^ 2 :=
  (Finset.sup_mono (support_map_subset _ _)).trans M.aux_lem_8658.1

theorem aux_le_lem_4920 : subalgebraDef_35 M.auxDef_4476 ≤ subalgebraDef_35 w := by
  refine Algebra.adjoin_le ?_
  rintro _ ⟨k, rfl⟩
  show M.auxDef_4476 k ∈ Algebra.adjoin ℚ (Set.range w)
  rw [Algebra.adjoin_range_eq_range_aeval]
  exact ⟨map (algebraMap ℤ ℚ) (M.base k), by
    show aeval w (map (algebraMap ℤ ℚ) (M.base k)) = M.auxDef_4476 k
    rw [aeval_map_algebraMap]; rfl⟩

theorem aux_lem_22692 {x : E.K} (hx : IsIntegral (subalgebraDef_35 M.auxDef_4476) x) :
    IsIntegral (subalgebraDef_35 w) x := by
  simpa using IsIntegral.map_of_comp_eq (Subalgebra.inclusion M.aux_le_lem_4920).toRingHom (RingHom.id E.K)
    (RingHom.ext fun _ => rfl) hx

theorem aux_sym_4478 (l : ι) : IsIntegral (subalgebraDef_35 M.auxDef_4476) (w l) := by
  have h1 : IsIntegral (subalgebraDef_35 M.auxDef_4476) ((M.lead : E.K) * w l) := by
    refine ⟨(M.eqn l).map ((M.algHomDef_169 : MvPolynomial (Fin M.dim) ℚ →+* subalgebraDef_35 M.auxDef_4476).comp
      (map (algebraMap ℤ ℚ))), (M.poly_fld_4 l).map _, ?_⟩
    rw [Polynomial.eval₂_map]
    have hc : (algebraMap (subalgebraDef_35 M.auxDef_4476) E.K).comp ((M.algHomDef_169 : MvPolynomial (Fin M.dim) ℚ →+*
        subalgebraDef_35 M.auxDef_4476).comp (map (algebraMap ℤ ℚ))) = (aeval (R := ℤ) M.auxDef_4476).toRingHom :=
      RingHom.ext fun p => by
        show ((M.algHomDef_169 (map (algebraMap ℤ ℚ) p) : subalgebraDef_35 M.auxDef_4476) : E.K) = aeval M.auxDef_4476 p
        rw [aeval_eq_of_mvpoly_lem_211, aeval_map_algebraMap]
    rw [hc]
    have := (M.aeval_eval_iff_of_mvpoly_lem_3 (M.eqn l) _).mp (M.aeval_eval_fld_3 l)
    simpa [nsmul_eq_mul] using this
  have h3 := (isIntegral_algebraMap (R := subalgebraDef_35 M.auxDef_4476) (A := E.K)
    (x := algebraMap ℚ (subalgebraDef_35 M.auxDef_4476) ((M.lead : ℚ)⁻¹))).mul h1
  have aux_sym_8036 : (M.lead : E.K) ≠ 0 := by exact_mod_cast M.fld_1134.ne'
  have heq : algebraMap (subalgebraDef_35 M.auxDef_4476) E.K (algebraMap ℚ (subalgebraDef_35 M.auxDef_4476) ((M.lead : ℚ)⁻¹)) *
      ((M.lead : E.K) * w l) = w l := by
    rw [← IsScalarTower.algebraMap_apply, map_inv₀, map_natCast, ← mul_assoc, inv_mul_cancel₀ aux_sym_8036, one_mul]
  rwa [heq] at h3

theorem aux_lem_9531 {x : E.K} (hx : IsIntegral (subalgebraDef_35 w) x) :
    IsIntegral (subalgebraDef_35 M.auxDef_4476) x := by
  let T : Subalgebra (subalgebraDef_35 M.auxDef_4476) E.K := Algebra.adjoin (subalgebraDef_35 M.auxDef_4476) (Set.range w)
  have : Algebra.IsIntegral (subalgebraDef_35 M.auxDef_4476) T :=
    Algebra.IsIntegral.adjoin (by rintro _ ⟨l, rfl⟩; exact M.aux_sym_4478 l)
  have hle : ∀ a ∈ subalgebraDef_35 w, a ∈ T := by
    intro a ha
    induction ha using Algebra.adjoin_induction with
    | mem x hx => exact Algebra.subset_adjoin hx
    | algebraMap q =>
      rw [IsScalarTower.algebraMap_apply ℚ (subalgebraDef_35 M.auxDef_4476) E.K]
      exact T.algebraMap_mem _
    | add x y _ _ hx hy => exact T.add_mem hx hy
    | mul x y _ _ hx hy => exact T.mul_mem hx hy
  let φ : subalgebraDef_35 w →+* T :=
    { toFun := fun a => ⟨a, hle a a.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl,
      map_add' := fun _ _ => rfl }
  have h_step_14262 : IsIntegral T x := IsIntegral.map_of_comp_eq φ (RingHom.id E.K) (RingHom.ext fun _ => rfl) hx
  exact isIntegral_trans x h_step_14262

end AuxNs400
end aux_sym_5167.AuxNs2876
