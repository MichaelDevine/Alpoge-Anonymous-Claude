module
public import Proofs.ArtinGalois.LogCotangentMatrixLinearNs902
public import Proofs.ArtinGalois.ArtinGaloisNs2518ArtinGaloisEq
public import Proofs.ArtinGalois.ArtinGaloisNs2518ArtinGaloisLe

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open MvPolynomial

namespace ArtinGaloisNs2518
variable (S : MatrixLinearNs708) {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]

theorem artin_galois_eq_lem_4148 (D : Derivation S.E L L) {P : S.G.CoreArithmeticNs62 L} {o x} (h : P.ConvexMeasureNs74 x) (ho : S.ω.IsAbelianHeightsEqZeroPred8 o x)
    (a : Fin S.ω.g) : S.artinGaloisDef_1510 D P a = S.ω.value_2 a o x D :=
  PolynomialRingsNs1216.PolynomialRingsNs1508.zmod_eq_lem_400 S.G S.homogeneous a _ h ho

theorem artin_galois_eq_lem_9202 (D D' : Derivation S.E L L) (P : S.G.CoreArithmeticNs62 L) (a : Fin S.ω.g) :
    S.artinGaloisDef_1510 (D + D') P a = S.artinGaloisDef_1510 D P a + S.artinGaloisDef_1510 D' P a := by
  obtain ⟨o, x, ho, hx⟩ := PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_exists_lem_808 S.homogeneous P
  simp only [artin_galois_eq_lem_4148 S _ hx ho, PolynomialRingsNs1216.value_2, Derivation.coe_add, Pi.add_apply, mul_add,
    Finset.sum_add_distrib]

theorem artin_galois_eq_lem_9604 (f : L) (D : Derivation S.E L L) (P : S.G.CoreArithmeticNs62 L) (a : Fin S.ω.g) :
    S.artinGaloisDef_1510 (f • D) P a = f * S.artinGaloisDef_1510 D P a := by
  obtain ⟨o, x, ho, hx⟩ := PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_exists_lem_808 S.homogeneous P
  simp only [artin_galois_eq_lem_4148 S _ hx ho, PolynomialRingsNs1216.value_2, Derivation.coe_smul, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by ring

theorem artin_galois_eq_lem_3650 (t u : Derivation S.E L L) (P : S.G.CoreArithmeticNs62 L) (a : Fin S.ω.g) :
    t (S.artinGaloisDef_1510 u P a) - u (S.artinGaloisDef_1510 t P a) = S.artinGaloisDef_1510 ⁅t, u⁆ P a := by
  obtain ⟨o, x, ho, hx⟩ := PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_exists_lem_808 S.homogeneous P
  have hb : (⇑(⁅t.restrictScalars S.k, u.restrictScalars S.k⁆ : Derivation S.k L L)) =
      ⇑(⁅t, u⁆ : Derivation S.E L L) := by
    funext y
    simp [Derivation.commutator_apply, Derivation.coe_restrictScalars]
  have h := S.closed L o x ho a (t.restrictScalars S.k) (u.restrictScalars S.k)
  rw [hb] at h
  rw [artin_galois_eq_lem_4148 S _ hx ho, artin_galois_eq_lem_4148 S _ hx ho, artin_galois_eq_lem_4148 S _ hx ho]
  exact h

def artinGaloisDef_696 (n p : ℕ) (η : Fin n → S.G.CoreArithmeticNs62 L) (lam : Fin p → Fin S.ω.g → S.E) :
    Derivation S.E L L →ₗ[L] (Fin (n * p) → L) where
  toFun D i := ∑ a, lam (finProdFinEquiv.symm i).2 a • S.artinGaloisDef_1510 D (η (finProdFinEquiv.symm i).1) a
  map_add' D D' := by
    funext i
    simp only [artin_galois_eq_lem_9202, smul_add, Finset.sum_add_distrib, Pi.add_apply]
  map_smul' f D := by
    funext i
    simp only [artin_galois_eq_lem_9604, RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [Algebra.smul_def, Algebra.smul_def]; ring

theorem artin_galois_eq_lem_964 (n p : ℕ) (η : Fin n → S.G.CoreArithmeticNs62 L) (lam : Fin p → Fin S.ω.g → S.E)
    (t u : Derivation S.E L L) (i : Fin (n * p)) :
    t (artinGaloisDef_696 S n p η lam u i) - u (artinGaloisDef_696 S n p η lam t i) = artinGaloisDef_696 S n p η lam ⁅t, u⁆ i := by
  simp only [artinGaloisDef_696, LinearMap.coe_mk, AddHom.coe_mk, map_sum, Derivation.map_smul, ← Finset.sum_sub_distrib,
    ← smul_sub, artin_galois_eq_lem_3650]

theorem artin_galois_eq_zero_of_sum_lem (n p : ℕ) (η : Fin n → S.G.CoreArithmeticNs62 L) (lam : Fin p → Fin S.ω.g → S.E)
    (C : IntermediateField S.E L) (s : L) (μ : Fin (n * p) → C)
    (hs : ∀ v : Derivation C L L, v s = ∑ i, μ i • artinGaloisDef_696 S n p η lam (v.restrictScalars S.E) i)
    (v : Derivation C L L) : v s = 0 := by
  classical
  haveI : IsScalarTower S.k C L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  choose o x hx h_le_hyp_5432 using fun j => PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_exists_lem_808 S.homogeneous (η j)
  refine artin_galois_prop_of_mvpoly_poly_lem_348 S.homogeneous S.ω (E := C) o x hx s
    (fun j a => ∑ b, μ (finProdFinEquiv (j, b)) * algebraMap S.E C (lam b a)) (fun v' => ?_) v
  rw [hs v']
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [artinGaloisDef_696, LinearMap.coe_mk, AddHom.coe_mk, Equiv.symm_apply_apply,
    artin_galois_eq_lem_4148 S _ (h_le_hyp_5432 j) (hx j), Finset.smul_sum, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  simp only [Algebra.smul_def, IsScalarTower.algebraMap_apply S.E C L, map_mul]
  rw [mul_assoc]
  rfl

end ArtinGaloisNs2518

theorem artin_galois_eq_lem_4428 : ArtinGaloisNs2518 := by
  intro S L _ _ _ _ n p η lam w
  classical
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  haveI : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  obtain ⟨Y, h_le_hyp_11368, h_mem_hyp_2592⟩ := ArtinGaloisNs2518.artin_galois_exists_of_sum_lem (ArtinGaloisNs2518.artinGaloisDef_696 S n p η lam)
    (ArtinGaloisNs2518.artin_galois_eq_lem_964 S n p η lam) (ArtinGaloisNs2518.artin_galois_eq_zero_of_sum_lem S n p η lam)
  have hT : ∀ D i, ArtinGaloisNs2518.artinGaloisDef_696 S n p η lam D i = w D (finProdFinEquiv.symm i) := fun _ _ => rfl
  refine ⟨Y, fun s hs => h_le_hyp_11368 s fun D => ?_, fun μ hμ => ?_⟩
  · obtain ⟨D', hD'⟩ := hs D
    exact ⟨D', funext fun i => by rw [hT, hT]; exact congrFun hD' _⟩
  · obtain ⟨N, t, y, halg, hrep⟩ := h_mem_hyp_2592 (fun i => μ (finProdFinEquiv.symm i)) fun v' ⟨D, hD⟩ => by
      have core_arithmetic_eq_lem_15176 : w D = fun matrix_eq_lem_2552 => algebraMap S.E L (v' (finProdFinEquiv matrix_eq_lem_2552)) := funext fun matrix_eq_lem_2552 => by
        have := congrFun hD (finProdFinEquiv matrix_eq_lem_2552)
        rw [hT, Equiv.symm_apply_apply] at this
        exact this
      have h := hμ _ ⟨D, core_arithmetic_eq_lem_15176⟩
      rw [← h]
      exact Fintype.sum_equiv finProdFinEquiv.symm _ _ fun i => by simp only [Equiv.apply_symm_apply]
    refine ⟨N, t, y, halg, fun D => ?_⟩
    rw [← hrep D]
    exact Fintype.sum_equiv finProdFinEquiv _ _ fun matrix_eq_lem_2552 => by simp only [hT, Equiv.symm_apply_apply]

end Corollaries.LogCotangent
