module
public import Proofs.ArtinGalois.TensorLiouvilleNs90Conj

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.MatrixLinearNs1844
open MvPolynomial TensorLiouvilleNs90

theorem matrix_linear_prop_of_poly_nat_deg_lem_4 (S : MatrixLinearNs708) {Ω₁ : Type} [Field Ω₁] [CharZero Ω₁] [Algebra S.k Ω₁] [Algebra S.E Ω₁]
    [IsScalarTower S.k S.E Ω₁] {p : ℕ} (lam : Fin p → Fin S.ω.g → S.E) (Φ : Polynomial ℤ) (hn : 1 ≤ Φ.natDegree)
    (ArtinGaloisNs1088 : Fin (Φ.natDegree + 1) → S.G.CoreArithmeticNs62 Ω₁) (s : Ω₁ ≃ₐ[S.k] Ω₁) (τ : S.E ≃+* S.E)
    (hs : ∀ a, s (algebraMap S.E Ω₁ a) = algebraMap S.E Ω₁ (τ a)) (hτ : ∀ b a, τ (lam b a) = lam b a)
    (hshift : ∀ i : Fin Φ.natDegree, S.G.map S.homogeneous (s : Ω₁ →ₐ[S.k] Ω₁) (ArtinGaloisNs1088 i.castSucc) = ArtinGaloisNs1088 i.succ)
    (hrel : ∀ (D : Derivation S.E Ω₁ Ω₁) (b : Fin p),
      ∑ i : Fin (Φ.natDegree + 1), (Φ.coeff i : Ω₁) * ∑ a, lam b a • S.artinGaloisDef_1510 D (ArtinGaloisNs1088 i) a = 0) :
    ∀ v ∈ Submodule.span Ω₁ (Set.range fun (D : Derivation S.E Ω₁ Ω₁) (ib : Fin Φ.natDegree × Fin p) =>
        ∑ a, lam ib.2 a • S.artinGaloisDef_1510 D (ArtinGaloisNs1088 ib.1.castSucc) a),
      ∃ u ∈ Submodule.span Ω₁ (Set.range fun (D : Derivation S.E Ω₁ Ω₁) (ib : Fin Φ.natDegree × Fin p) =>
        ∑ a, lam ib.2 a • S.artinGaloisDef_1510 D (ArtinGaloisNs1088 ib.1.castSucc) a),
        (fun i => s (v i)) = ((polyMatrixCoeffDef_2 Φ p).map (algebraMap ℚ Ω₁)).mulVec u := by
  classical
  let W : Derivation S.E Ω₁ Ω₁ →ₗ[Ω₁] (Fin Φ.natDegree × Fin p → Ω₁) :=
    { toFun := fun D ib => ∑ a, lam ib.2 a • S.artinGaloisDef_1510 D (ArtinGaloisNs1088 ib.1.castSucc) a
      map_add' := fun D D' => by
        funext ib
        simp only [artin_galois_eq_lem_9202, Pi.add_apply, smul_add, Finset.sum_add_distrib]
      map_smul' := fun c D => by
        funext ib
        simp only [artin_galois_eq_lem_9604, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, RingHom.id_apply]
        exact Finset.sum_congr rfl fun a _ => by rw [Algebra.smul_def, Algebra.smul_def]; ring }
  have h_step_hyp_1960 : ∀ b a (x : Ω₁), s (lam b a • x) = lam b a • s x := by
    intro b a x
    rw [Algebra.smul_def, map_mul, hs, hτ, ← Algebra.smul_def]
  have hvs : ∀ D (i : Fin Φ.natDegree) a, s (S.artinGaloisDef_1510 D (ArtinGaloisNs1088 i.castSucc) a) =
      S.artinGaloisDef_1510 (conj S s.toRingEquiv τ hs D) (ArtinGaloisNs1088 i.succ) a := by
    intro D i a
    rw [← hshift i, artin_galois_eq_lem_7784 S s τ hs]
  have hlead : (Φ.leadingCoeff : Ω₁) ≠ 0 := by
    have : Φ ≠ 0 := by
      rintro rfl
      simp at hn
    exact_mod_cast Polynomial.leadingCoeff_ne_zero.2 this
  have core_arithmetic_exists_lem_630 : ∀ D, (fun ib => s (W D ib)) =
      ((polyMatrixCoeffDef_2 Φ p).map (algebraMap ℚ Ω₁)).mulVec (W (conj S s.toRingEquiv τ hs D)) := by
    intro D
    funext ib
    rw [nat_deg_eq_of_poly_lem]
    simp only [W, LinearMap.coe_mk, AddHom.coe_mk, map_sum, h_step_hyp_1960, hvs]
    split_ifs with h
    · have e : ib.1.succ = (⟨(ib.1 : ℕ) + 1, h⟩ : Fin Φ.natDegree).castSucc := Fin.ext (by simp)
      rw [e]
    · have hi : (ib.1 : ℕ) + 1 = Φ.natDegree := by omega
      have e : ib.1.succ = Fin.last Φ.natDegree := Fin.ext (by simp [hi])
      have hr := hrel (conj S s.toRingEquiv τ hs D) ib.2
      rw [Fin.sum_univ_castSucc] at hr
      simp only [Fin.val_castSucc, Fin.val_last, Polynomial.coeff_natDegree] at hr
      rw [e, eq_div_iff hlead]
      linear_combination hr
  intro v core_arithmetic_eq_lem_15176
  change v ∈ Submodule.span Ω₁ (Set.range W) at core_arithmetic_eq_lem_15176
  rw [← LinearMap.coe_range, Submodule.span_eq] at core_arithmetic_eq_lem_15176
  obtain ⟨D, rfl⟩ := core_arithmetic_eq_lem_15176
  exact ⟨W (conj S s.toRingEquiv τ hs D), Submodule.subset_span ⟨conj S s.toRingEquiv τ hs D, rfl⟩, core_arithmetic_exists_lem_630 D⟩

end Corollaries.LogCotangent.MatrixLinearNs1844
