module
public import Proofs.PolynomialRings.ArtinGaloisNs1256BoundedMvpolyPolyLe

@[expose] public section

noncomputable section
namespace Arithmetic2.ArtinGaloisNs1256
open MvPolynomial Arithmetic2.V.EffectiveForm MatrixLinearNs158

variable {E : ArtinGaloisNs758} {ι : Type} {w : ι → E.K} {g : ℕ}

namespace ArtinGaloisNs80
variable (M : ArtinGaloisNs80 g w)

attribute [local instance] mvpolyPolyDef_1236 mvpolyPolyDef_1294

def IsMvpolyPolySubmoduleExistsPred12 (m : ℕ) (O : Subalgebra (MvPolynomial (Fin M.dim) ℚ) (gen w)) : Prop :=
  ∃ z : Fin m → gen w, Subalgebra.toSubmodule O = Submodule.span (MvPolynomial (Fin M.dim) ℚ) (Set.range z) ∧
    M.artinGaloisDef_956.ConvexMeasureNs1988 m fun i => (z i : E.K)

theorem artin_galois_prop_of_mvpoly_poly_lem_160 (G : ℕ → ℕ) (h_step_hyp_34482 : IsMvpolyPolySubmoduleExistsPred2 G) {m : ℕ} (hm : Bounded2 m M.matrix_linear_eq_lem_10600)
    {O O' : Subalgebra (MvPolynomial (Fin M.dim) ℚ) (gen w)} (hO : M.IsMvpolyPolySubmoduleExistsPred12 m O) (h_le_hyp_7466 : M.order ≤ O)
    (h_eq_hyp_4800 : (O' : Set (gen w)) = convexMeasureDef_76 (IsAbsMvpolyPolyExistsPred O (map (algebraMap ℤ ℚ) M.matrix_linear_eq_lem_10600))) :
    M.IsMvpolyPolySubmoduleExistsPred12 (G m) O' := by
  obtain ⟨z, hz, sumDef_588⟩ := hO
  let MatrixLinearNs1792 : Subring E.K := O.toSubring.map (gen w).val.toRingHom
  have h_eq_hyp_3968 : (MatrixLinearNs1792 : Set E.K) = Subtype.val '' (O : Set (gen w)) := Subring.coe_map _ _
  have h_mem_hyp_2074 : (MatrixLinearNs1792 : Set E.K) = Submodule.span (matrixLinearDef_1596 M.artinGaloisDef_538) (Set.range fun i => (z i : E.K)) := by
    rw [h_eq_hyp_3968, M.mvpoly_poly_submodule_eq_lem_2 z, ← hz]
    rfl
  have hint : ∀ x ∈ gen (Sum.elim M.artinGaloisDef_538 fun i => (z i : E.K)), IsIntegral (matrixLinearDef_1596 M.artinGaloisDef_538) x →
      aeval (R := ℤ) M.artinGaloisDef_538 M.matrix_linear_eq_lem_10600 * x ∈ MatrixLinearNs1792 := by
    intro x hx hxi
    have hle : gen (Sum.elim M.artinGaloisDef_538 fun i => (z i : E.K)) ≤ gen w := by
      refine IntermediateField.adjoin_le_iff.mpr ?_
      rintro _ ⟨k | i, rfl⟩
      · rw [Sum.elim_inl, ← artin_galois_eq_lem_666]; exact (M.artinGaloisDef_1120 k).2
      · exact (z i).2
    let xl : gen w := ⟨x, hle hx⟩
    have hmem : map (algebraMap ℤ ℚ) M.matrix_linear_eq_lem_10600 • xl ∈ O := h_le_hyp_7466 (M.linear_recurrence_mem_of_mvpoly_poly_lem_2 (M.mvpoly_poly_prop_lem_228 (x := xl) hxi))
    rw [← SetLike.mem_coe, h_eq_hyp_3968]
    refine ⟨_, hmem, ?_⟩
    rw [Algebra.smul_def, IntermediateField.coe_mul, mvpoly_poly_eq_lem_24, aeval_map_algebraMap]
  obtain ⟨z₁, h_step_hyp_37716, hz'⟩ := h_step_hyp_34482 M.artinGaloisDef_956 m (fun i => (z i : E.K)) M.matrix_linear_eq_lem_10600 MatrixLinearNs1792 sumDef_588 hm M.polynomial_rings_ne_zero_of_mvpoly_poly_lem_18 h_mem_hyp_2074 hint
  let z' : Fin (G m) → E.K := z₁
  have h_closed_hyp_32 : (Submodule.span (matrixLinearDef_1596 M.artinGaloisDef_538) (Set.range z') : Set E.K) = Subtype.val '' (O' : Set (gen w)) := by
    rw [h_eq_hyp_4800, ← M.abs_exists_of_mvpoly_poly_lem_4 O M.matrix_linear_eq_lem_10600 M.polynomial_rings_ne_zero_of_mvpoly_poly_lem_18]
    exact hz'
  have hex : ∀ i, ∃ y ∈ O', (y : E.K) = z' i := fun i => by
    have : z' i ∈ Submodule.span (matrixLinearDef_1596 M.artinGaloisDef_538) (Set.range z') := Submodule.subset_span (Set.mem_range_self i)
    rw [← SetLike.mem_coe, h_closed_hyp_32] at this
    exact this
  choose matrixLinearDef_1552 h_log_height_finrank_le_hyp h_val_hyp_38 using hex
  have h_eq_hyp_7932 : (fun i => (matrixLinearDef_1552 i : E.K)) = z' := funext h_val_hyp_38
  refine ⟨matrixLinearDef_1552, ?_, h_eq_hyp_7932 ▸ (h_step_hyp_37716 : M.artinGaloisDef_956.ConvexMeasureNs1988 (G m) z')⟩
  apply SetLike.coe_injective
  apply Set.image_injective.mpr Subtype.val_injective
  rw [Subalgebra.coe_toSubmodule, ← h_closed_hyp_32, ← M.mvpoly_poly_submodule_eq_lem_2 matrixLinearDef_1552, h_eq_hyp_7932]

theorem artin_galois_prop_of_nat_deg_lem_16 (G : ℕ → ℕ) (hR : PolynomialRingsNs10.WittSubspaceNs60 G) {m : ℕ} (hdim : M.dim ≤ m)
    (IsPolyCoeffNatDegLePred6 : M.minimal.natDegree ≤ m) (hsize : G (2 * g + 1) ≤ m) : M.IsMvpolyPolySubmoduleExistsPred12 m M.order := by
  have hpos : 0 < M.mvpolyPolyDef_8.dim := M.mvpolyPolyDef_8.dim_pos
  have h_le_hyp_68 : M.mvpolyPolyDef_8.dim ≤ m := M.mvpoly_poly_nat_deg_eq_lem ▸ IsPolyCoeffNatDegLePred6
  have h_finrank_le_hyp_42 : M.mvpolyPolyDef_8.dim ≤ g := M.mvpoly_poly_nat_deg_eq_lem ▸ M.size.2.2.2.2.2.1.1
  let z : Fin m → gen w := fun i => M.mvpolyPolyDef_8.basis ⟨i % M.mvpolyPolyDef_8.dim, Nat.mod_lt _ hpos⟩
  refine ⟨z, ?_, ?_, ?_, fun i => ?_⟩
  · rw [mvpoly_poly_submodule_eq_lem_8]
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
  · have hcoe : (z i : E.K) = M.artinGaloisDef_148 ^ (i % M.mvpolyPolyDef_8.dim) := by
      simp only [z, PowerBasis.coe_basis, mvpoly_poly_eq_lem_2, IntermediateField.coe_pow, artin_galois_eq_lem_8714]
    have hi : i % M.mvpolyPolyDef_8.dim ≤ 2 * g + 1 := by
      have := Nat.mod_lt (i : ℕ) hpos; omega
    have h := artin_galois_prop_lem_278 hsize (M.polynomial_rings_prop_lem_1142 G hR hi)
    rw [← hcoe] at h
    exact h

theorem supp_tot_deg_le_lem : (map (algebraMap ℤ ℚ) M.matrix_linear_eq_lem_10600).totalDegree ≤ 8 * g ^ 2 :=
  (Finset.sup_mono (support_map_subset _ _)).trans M.nat_deg_le_lem_74.1

theorem artin_galois_le_lem_1692 : matrixLinearDef_1596 M.artinGaloisDef_538 ≤ matrixLinearDef_1596 w := by
  refine Algebra.adjoin_le ?_
  rintro _ ⟨k, rfl⟩
  show M.artinGaloisDef_538 k ∈ Algebra.adjoin ℚ (Set.range w)
  rw [Algebra.adjoin_range_eq_range_aeval]
  exact ⟨map (algebraMap ℤ ℚ) (M.base k), by
    show aeval w (map (algebraMap ℤ ℚ) (M.base k)) = M.artinGaloisDef_538 k
    rw [aeval_map_algebraMap]; rfl⟩

theorem artin_galois_prop_lem_2126 {x : E.K} (hx : IsIntegral (matrixLinearDef_1596 M.artinGaloisDef_538) x) :
    IsIntegral (matrixLinearDef_1596 w) x := by
  simpa using IsIntegral.map_of_comp_eq (Subalgebra.inclusion M.artin_galois_le_lem_1692).toRingHom (RingHom.id E.K)
    (RingHom.ext fun _ => rfl) hx

theorem artin_galois_eq_lem_4050 (l : ι) : IsIntegral (matrixLinearDef_1596 M.artinGaloisDef_538) (w l) := by
  have h1 : IsIntegral (matrixLinearDef_1596 M.artinGaloisDef_538) ((M.lead : E.K) * w l) := by
    refine ⟨(M.eqn l).map ((M.mvpolyPolyDef_940 : MvPolynomial (Fin M.dim) ℚ →+* matrixLinearDef_1596 M.artinGaloisDef_538).comp
      (map (algebraMap ℤ ℚ))), (M.prop_fld_388 l).map _, ?_⟩
    rw [Polynomial.eval₂_map]
    have hc : (algebraMap (matrixLinearDef_1596 M.artinGaloisDef_538) E.K).comp ((M.mvpolyPolyDef_940 : MvPolynomial (Fin M.dim) ℚ →+*
        matrixLinearDef_1596 M.artinGaloisDef_538).comp (map (algebraMap ℤ ℚ))) = (aeval (R := ℤ) M.artinGaloisDef_538).toRingHom :=
      RingHom.ext fun p => by
        show ((M.mvpolyPolyDef_940 (map (algebraMap ℤ ℚ) p) : matrixLinearDef_1596 M.artinGaloisDef_538) : E.K) = aeval M.artinGaloisDef_538 p
        rw [mvpoly_poly_submodule_eq_lem_12, aeval_map_algebraMap]
    rw [hc]
    have := (M.artin_galois_prop_of_mvpoly_poly_lem_392 (M.eqn l) _).mp (M.mvpoly_poly_mem_fld l)
    simpa [nsmul_eq_mul] using this
  have h3 := (isIntegral_algebraMap (R := matrixLinearDef_1596 M.artinGaloisDef_538) (A := E.K)
    (x := algebraMap ℚ (matrixLinearDef_1596 M.artinGaloisDef_538) ((M.lead : ℚ)⁻¹))).mul h1
  have coeff_ne_zero_of_val_lem : (M.lead : E.K) ≠ 0 := by exact_mod_cast M.val_fld_2552.ne'
  have heq : algebraMap (matrixLinearDef_1596 M.artinGaloisDef_538) E.K (algebraMap ℚ (matrixLinearDef_1596 M.artinGaloisDef_538) ((M.lead : ℚ)⁻¹)) *
      ((M.lead : E.K) * w l) = w l := by
    rw [← IsScalarTower.algebraMap_apply, map_inv₀, map_natCast, ← mul_assoc, inv_mul_cancel₀ coeff_ne_zero_of_val_lem, one_mul]
  rwa [heq] at h3

theorem artin_galois_prop_lem_954 {x : E.K} (hx : IsIntegral (matrixLinearDef_1596 w) x) :
    IsIntegral (matrixLinearDef_1596 M.artinGaloisDef_538) x := by
  let T : Subalgebra (matrixLinearDef_1596 M.artinGaloisDef_538) E.K := Algebra.adjoin (matrixLinearDef_1596 M.artinGaloisDef_538) (Set.range w)
  have : Algebra.IsIntegral (matrixLinearDef_1596 M.artinGaloisDef_538) T :=
    Algebra.IsIntegral.adjoin (by rintro _ ⟨l, rfl⟩; exact M.artin_galois_eq_lem_4050 l)
  have hle : ∀ a ∈ matrixLinearDef_1596 w, a ∈ T := by
    intro a ha
    induction ha using Algebra.adjoin_induction with
    | mem x hx => exact Algebra.subset_adjoin hx
    | algebraMap q =>
      rw [IsScalarTower.algebraMap_apply ℚ (matrixLinearDef_1596 M.artinGaloisDef_538) E.K]
      exact T.algebraMap_mem _
    | add x y _ _ hx hy => exact T.add_mem hx hy
    | mul x y _ _ hx hy => exact T.mul_mem hx hy
  let φ : matrixLinearDef_1596 w →+* T :=
    { toFun := fun a => ⟨a, hle a a.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl,
      map_add' := fun _ _ => rfl }
  have h_step_hyp_16180 : IsIntegral T x := IsIntegral.map_of_comp_eq φ (RingHom.id E.K) (RingHom.ext fun _ => rfl) hx
  exact isIntegral_trans x h_step_hyp_16180

end ArtinGaloisNs80
end Arithmetic2.ArtinGaloisNs1256
