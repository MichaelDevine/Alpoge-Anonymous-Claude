import Mathlib
import Proofs.ArtinGalois.ArtinGaloisNs1714PolynomialRingsNs756
import Proofs.PolynomialRings.BDerivSumEq

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinGaloisNs1714.B

open Filter Topology MvPolynomial
open TensorLiouvilleNs66.Z (CombinatoricsGraphNs1064 ArtinGaloisStruct74)

noncomputable section

abbrev MatrixLinearNs1568 (n : ℕ) : Type := (Fin n × Fin 4) ⊕ ((Fin n × Fin 4) ⊕ Unit)

def IsArtinGaloisLtPred22 {n : ℕ} (z : Fin n → CombinatoricsGraphNs1064) (core_arithmetic_eq_of_has_deriv_lem : ∀ i s, 0 < ((z i : ArtinGaloisStruct74 → ℂ) s).im) (i : Fin n) : Fin 4 → CombinatoricsGraphNs1064 :=
  ![IsPolynomialRingsLtPred126 (z i) (core_arithmetic_eq_of_has_deriv_lem i), IsPolynomialRingsLtPred14 (z i) (core_arithmetic_eq_of_has_deriv_lem i), IsPolynomialRingsLtPred104 (z i) (core_arithmetic_eq_of_has_deriv_lem i), polynomialRingsDef_900 (z i) (core_arithmetic_eq_of_has_deriv_lem i)]

def artinGaloisDef_1050 [IsDomain CombinatoricsGraphNs1064] {n : ℕ} (z : Fin n → CombinatoricsGraphNs1064) (core_arithmetic_eq_of_has_deriv_lem : ∀ i s, 0 < ((z i : ArtinGaloisStruct74 → ℂ) s).im)
    (matrixLinearDef_1624 : Fin n → Fin 4 → ℂ) : MatrixLinearNs1568 n → FractionRing CombinatoricsGraphNs1064 :=
  Sum.elim (fun p => algebraMap CombinatoricsGraphNs1064 _ (IsArtinGaloisLtPred22 z core_arithmetic_eq_of_has_deriv_lem p.1 p.2))
    (Sum.elim (fun p => algebraMap ℂ _ (matrixLinearDef_1624 p.1 p.2)) fun _ => algebraMap CombinatoricsGraphNs1064 _ IsPolynomialRingsLtPred56)

def IsArtinGaloisLtPred72 {n : ℕ} (q : Option (Fin n)) : MatrixLinearNs1568 n := q.elim (.inr (.inr ())) fun b => .inl (b, 0)

def IsArtinGaloisLtPred90 {n : ℕ} (z : Fin n → CombinatoricsGraphNs1064) (core_arithmetic_eq_of_has_deriv_lem : ∀ i s, 0 < ((z i : ArtinGaloisStruct74 → ℂ) s).im) (q : Option (Fin n)) : CombinatoricsGraphNs1064 :=
  q.elim IsPolynomialRingsLtPred56 fun b => IsPolynomialRingsLtPred126 (z b) (core_arithmetic_eq_of_has_deriv_lem b)

theorem artin_galois_eq_lem_4060 [IsDomain CombinatoricsGraphNs1064] {n : ℕ} (z : Fin n → CombinatoricsGraphNs1064) (core_arithmetic_eq_of_has_deriv_lem : ∀ i s, 0 < ((z i : ArtinGaloisStruct74 → ℂ) s).im)
    (matrixLinearDef_1624 : Fin n → Fin 4 → ℂ) (q : Option (Fin n)) :
    artinGaloisDef_1050 z core_arithmetic_eq_of_has_deriv_lem matrixLinearDef_1624 (IsArtinGaloisLtPred72 q) = algebraMap CombinatoricsGraphNs1064 _ (IsArtinGaloisLtPred90 z core_arithmetic_eq_of_has_deriv_lem q) := by cases q <;> rfl

theorem artin_galois_eq_lem_4122 {n : ℕ} (z : Fin n → CombinatoricsGraphNs1064) (core_arithmetic_eq_of_has_deriv_lem : ∀ i s, 0 < ((z i : ArtinGaloisStruct74 → ℂ) s).im) (s : ArtinGaloisStruct74)
    (q : Option (Fin n)) : polynomialRingsDef_1188 s (IsArtinGaloisLtPred90 z core_arithmetic_eq_of_has_deriv_lem q) = CoreArithmeticNs2938 z q s := by cases q <;> rfl

theorem artin_galois_ne_zero_lem_132 (s : ArtinGaloisStruct74) (c : ℂ) : polynomialRingsDef_1188 s (algebraMap ℂ CombinatoricsGraphNs1064 c) = c := rfl

theorem artin_galois_ne_zero_lem_866 [IsDomain CombinatoricsGraphNs1064] {k : IntermediateField ℚ ℂ} {E : IntermediateField k (FractionRing CombinatoricsGraphNs1064)}
    (φ : E →ₐ[k] ℂ) {u : E} (h : (u : FractionRing CombinatoricsGraphNs1064) ≠ 0) : φ u ≠ 0 := fun h' =>
  h (by simp [(map_eq_zero φ).1 h'])

variable [IsDomain CombinatoricsGraphNs1064] {n : ℕ} {k : IntermediateField ℚ ℂ}

set_option maxHeartbeats 800000 in
theorem artin_galois_prop_lem_1650 (z : Fin n → CombinatoricsGraphNs1064) (core_arithmetic_eq_of_has_deriv_lem : ∀ i s, 0 < ((z i : ArtinGaloisStruct74 → ℂ) s).im) (matrixLinearDef_1624 : Fin n → Fin 4 → ℂ)
    (CoreArithmeticNs646 : Derivation ℂ (FractionRing CombinatoricsGraphNs1064) (FractionRing CombinatoricsGraphNs1064))
    (hD0 : ∀ f : CombinatoricsGraphNs1064, ∃ g : CombinatoricsGraphNs1064, (g : ArtinGaloisStruct74 → ℂ) = TensorLiouvilleNs66.Z.matrix_det_sum_eq_lem f ∧
      CoreArithmeticNs646 (algebraMap CombinatoricsGraphNs1064 (FractionRing CombinatoricsGraphNs1064) f) = algebraMap CombinatoricsGraphNs1064 (FractionRing CombinatoricsGraphNs1064) g)
    {E : IntermediateField k (FractionRing CombinatoricsGraphNs1064)} (φ : E →ₐ[k] ℂ) (D : Derivation k ℂ ℂ) (y' l' : MatrixLinearNs1568 n → E)
    (hy1 : ∀ j, (y' j : FractionRing CombinatoricsGraphNs1064) = artinGaloisDef_1050 z core_arithmetic_eq_of_has_deriv_lem matrixLinearDef_1624 j)
    (val_fld_1682 : ∀ j, (l' j : FractionRing CombinatoricsGraphNs1064) = CoreArithmeticNs646 (artinGaloisDef_1050 z core_arithmetic_eq_of_has_deriv_lem matrixLinearDef_1624 j)) (hD : ∀ j, D (φ (y' j)) = φ (l' j))
    (s0 : ArtinGaloisStruct74) (i : Fin n) :
    IsArtinGaloisEqPred166 D (φ (y' (.inl (i, 0)))) (φ (y' (.inl (i, 1)))) (φ (y' (.inl (i, 2)))) (φ (y' (.inl (i, 3)))) := by
  show _ ∧ _ ∧ _ ∧ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Ne, ← sub_eq_zero, ← map_pow, ← map_pow, ← map_sub]
    refine artin_galois_ne_zero_lem_866 φ ?_
    push_cast [hy1]
    exact polynomial_rings_ne_zero_lem_368 (z i) (core_arithmetic_eq_of_has_deriv_lem i) s0
  · rw [hD, hD]
    have := congrArg φ (Subtype.ext (show (l' (.inl (i, 1)) : FractionRing CombinatoricsGraphNs1064) =
      ((l' (.inl (i, 0)) * (y' (.inl (i, 1)) ^ 2 - y' (.inl (i, 2))) : E) : FractionRing CombinatoricsGraphNs1064) by
        push_cast [val_fld_1682, hy1]; exact (polynomial_rings_eq_lem_4758 CoreArithmeticNs646 hD0 (z i) (core_arithmetic_eq_of_has_deriv_lem i)).1))
    simpa only [map_mul, map_sub, map_pow] using this
  · rw [hD, hD]
    have := congrArg φ (Subtype.ext (show (l' (.inl (i, 2)) : FractionRing CombinatoricsGraphNs1064) =
      ((l' (.inl (i, 0)) * (4 * (y' (.inl (i, 1)) * y' (.inl (i, 2)) - y' (.inl (i, 3)))) : E) :
        FractionRing CombinatoricsGraphNs1064) by
        push_cast [val_fld_1682, hy1]; exact (polynomial_rings_eq_lem_4758 CoreArithmeticNs646 hD0 (z i) (core_arithmetic_eq_of_has_deriv_lem i)).2.1))
    simpa only [map_mul, map_sub, map_ofNat] using this
  · rw [hD, hD]
    have := congrArg φ (Subtype.ext (show (l' (.inl (i, 3)) : FractionRing CombinatoricsGraphNs1064) =
      ((l' (.inl (i, 0)) * (6 * (y' (.inl (i, 1)) * y' (.inl (i, 3)) - y' (.inl (i, 2)) ^ 2)) : E) :
        FractionRing CombinatoricsGraphNs1064) by
        push_cast [val_fld_1682, hy1]; exact (polynomial_rings_eq_lem_4758 CoreArithmeticNs646 hD0 (z i) (core_arithmetic_eq_of_has_deriv_lem i)).2.2))
    simpa only [map_mul, map_sub, map_ofNat, map_pow] using this

set_option synthInstance.maxHeartbeats 200000 in
theorem artin_galois_prop_lem_1466 (z : Fin n → CombinatoricsGraphNs1064) (core_arithmetic_eq_of_has_deriv_lem : ∀ i s, 0 < ((z i : ArtinGaloisStruct74 → ℂ) s).im) (matrixLinearDef_1624 : Fin n → Fin 4 → ℂ)
    (CoreArithmeticNs646 : Derivation ℂ (FractionRing CombinatoricsGraphNs1064) (FractionRing CombinatoricsGraphNs1064))
    (det_exists_lem_30 : ∀ u : FractionRing CombinatoricsGraphNs1064, CoreArithmeticNs646 u = 0 → ∃ c : ℂ, algebraMap ℂ (FractionRing CombinatoricsGraphNs1064) c = u)
    {E : IntermediateField k (FractionRing CombinatoricsGraphNs1064)} (φ : E →ₐ[k] ℂ) (D : Derivation k ℂ ℂ) (y' l' : MatrixLinearNs1568 n → E)
    (val_fld_1682 : ∀ j, (l' j : FractionRing CombinatoricsGraphNs1064) = CoreArithmeticNs646 (artinGaloisDef_1050 z core_arithmetic_eq_of_has_deriv_lem matrixLinearDef_1624 j)) (hD : ∀ j, D (φ (y' j)) = φ (l' j))
    (i : Fin n) : D (φ (y' (.inl (i, 0)))) = 0 ↔ ∃ c, ∀ s, (z i : ArtinGaloisStruct74 → ℂ) s = c := by
  rw [hD, map_eq_zero, ← ZeroMemClass.coe_eq_zero, val_fld_1682]
  show CoreArithmeticNs646 (algebraMap CombinatoricsGraphNs1064 (FractionRing CombinatoricsGraphNs1064) (IsPolynomialRingsLtPred126 (z i) (core_arithmetic_eq_of_has_deriv_lem i))) = 0 ↔ _
  have hκ : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero]
  constructor
  · intro h
    obtain ⟨d, hd⟩ := det_exists_lem_30 _ h
    rw [IsScalarTower.algebraMap_apply ℂ CombinatoricsGraphNs1064 (FractionRing CombinatoricsGraphNs1064)] at hd
    have h2 := IsFractionRing.injective CombinatoricsGraphNs1064 (FractionRing CombinatoricsGraphNs1064) hd
    refine ⟨12 * d / (2 * Real.pi * Complex.I), fun s => ?_⟩
    have h3 := congrArg (polynomialRingsDef_1188 s) h2
    rw [artin_galois_ne_zero_lem_132, polynomial_rings_eq_lem_3700] at h3
    rw [eq_div_iff hκ, h3]
    simp only [artinGaloisDef_970]
    ring
  · rintro ⟨c, hc⟩
    have e : IsPolynomialRingsLtPred126 (z i) (core_arithmetic_eq_of_has_deriv_lem i) = algebraMap ℂ CombinatoricsGraphNs1064 (2 * Real.pi * Complex.I * c / 12) := polynomial_rings_ne_zero_lem_304 fun s => by
      rw [artin_galois_ne_zero_lem_132, polynomial_rings_eq_lem_3700]
      simp only [artinGaloisDef_970, hc s]
    rw [e, ← IsScalarTower.algebraMap_apply, CoreArithmeticNs646.map_algebraMap]

theorem artin_galois_eq_zero_lem_262 (z : Fin n → CombinatoricsGraphNs1064) (core_arithmetic_eq_of_has_deriv_lem : ∀ i s, 0 < ((z i : ArtinGaloisStruct74 → ℂ) s).im) (matrixLinearDef_1624 : Fin n → Fin 4 → ℂ)
    (CoreArithmeticNs646 : Derivation ℂ (FractionRing CombinatoricsGraphNs1064) (FractionRing CombinatoricsGraphNs1064))
    {E : IntermediateField k (FractionRing CombinatoricsGraphNs1064)} (φ : E →ₐ[k] ℂ) (D : Derivation k ℂ ℂ) (y' l' : MatrixLinearNs1568 n → E)
    (val_fld_1682 : ∀ j, (l' j : FractionRing CombinatoricsGraphNs1064) = CoreArithmeticNs646 (artinGaloisDef_1050 z core_arithmetic_eq_of_has_deriv_lem matrixLinearDef_1624 j)) (hD : ∀ j, D (φ (y' j)) = φ (l' j))
    (i : Fin n) (e : Fin 4) : D (φ (y' (.inr (.inl (i, e))))) = 0 := by
  rw [hD]
  have : l' (.inr (.inl (i, e))) = 0 := Subtype.ext (by
    rw [val_fld_1682, ZeroMemClass.coe_zero]
    exact CoreArithmeticNs646.map_algebraMap _)
  rw [this, map_zero]

theorem artin_galois_prop_lem_904 (z : Fin n → CombinatoricsGraphNs1064) (core_arithmetic_eq_of_has_deriv_lem : ∀ i s, 0 < ((z i : ArtinGaloisStruct74 → ℂ) s).im) (matrixLinearDef_1624 : Fin n → Fin 4 → ℂ)
    {E : IntermediateField k (FractionRing CombinatoricsGraphNs1064)} (φ : E →ₐ[k] ℂ) (y' : MatrixLinearNs1568 n → E)
    (hy1 : ∀ j, (y' j : FractionRing CombinatoricsGraphNs1064) = artinGaloisDef_1050 z core_arithmetic_eq_of_has_deriv_lem matrixLinearDef_1624 j) (s0 : ArtinGaloisStruct74) (i : Fin n) (o : Option (Fin n))
    (hmo : ∀ s, matrixLinearDef_1624 i 2 * CoreArithmeticNs2938 z o s + matrixLinearDef_1624 i 3 ≠ 0 ∧
      artinGaloisDef_970 (z i) s * (matrixLinearDef_1624 i 2 * CoreArithmeticNs2938 z o s + matrixLinearDef_1624 i 3) = matrixLinearDef_1624 i 0 * CoreArithmeticNs2938 z o s + matrixLinearDef_1624 i 1) :
    φ (y' (.inr (.inl (i, 2)))) * φ (y' (IsArtinGaloisLtPred72 o)) + φ (y' (.inr (.inl (i, 3)))) ≠ 0 ∧
      φ (y' (.inl (i, 0))) * (φ (y' (.inr (.inl (i, 2)))) * φ (y' (IsArtinGaloisLtPred72 o)) + φ (y' (.inr (.inl (i, 3))))) =
        φ (y' (.inr (.inl (i, 0)))) * φ (y' (IsArtinGaloisLtPred72 o)) + φ (y' (.inr (.inl (i, 1)))) := by
  have hAn : IsPolynomialRingsLtPred126 (z i) (core_arithmetic_eq_of_has_deriv_lem i) * (algebraMap ℂ CombinatoricsGraphNs1064 (matrixLinearDef_1624 i 2) * IsArtinGaloisLtPred90 z core_arithmetic_eq_of_has_deriv_lem o + algebraMap ℂ CombinatoricsGraphNs1064 (matrixLinearDef_1624 i 3)) =
      algebraMap ℂ CombinatoricsGraphNs1064 (matrixLinearDef_1624 i 0) * IsArtinGaloisLtPred90 z core_arithmetic_eq_of_has_deriv_lem o + algebraMap ℂ CombinatoricsGraphNs1064 (matrixLinearDef_1624 i 1) := polynomial_rings_ne_zero_lem_304 fun s => by
    simp only [map_mul, map_add, artin_galois_ne_zero_lem_132, artin_galois_eq_lem_4122, polynomial_rings_eq_lem_3700]
    exact (hmo s).2
  refine ⟨?_, ?_⟩
  · rw [← map_mul, ← map_add]
    refine artin_galois_ne_zero_lem_866 φ ?_
    push_cast [hy1]
    rw [artin_galois_eq_lem_4060]
    show algebraMap ℂ (FractionRing CombinatoricsGraphNs1064) (matrixLinearDef_1624 i 2) * _ + algebraMap ℂ (FractionRing CombinatoricsGraphNs1064) (matrixLinearDef_1624 i 3) ≠ 0
    rw [IsScalarTower.algebraMap_apply ℂ CombinatoricsGraphNs1064 (FractionRing CombinatoricsGraphNs1064) (matrixLinearDef_1624 i 2),
      IsScalarTower.algebraMap_apply ℂ CombinatoricsGraphNs1064 (FractionRing CombinatoricsGraphNs1064) (matrixLinearDef_1624 i 3), ← map_mul, ← map_add]
    refine polynomial_rings_ne_zero_lem_326 s0 ?_
    simp only [map_mul, map_add, artin_galois_ne_zero_lem_132, artin_galois_eq_lem_4122]
    exact (hmo s0).1
  · have := congrArg φ (Subtype.ext (show
      ((y' (.inl (i, 0)) * (y' (.inr (.inl (i, 2))) * y' (IsArtinGaloisLtPred72 o) + y' (.inr (.inl (i, 3)))) : E) : FractionRing CombinatoricsGraphNs1064) =
      ((y' (.inr (.inl (i, 0))) * y' (IsArtinGaloisLtPred72 o) + y' (.inr (.inl (i, 1))) : E) : FractionRing CombinatoricsGraphNs1064) by
        push_cast [hy1]
        rw [artin_galois_eq_lem_4060]
        have h := congrArg (algebraMap CombinatoricsGraphNs1064 (FractionRing CombinatoricsGraphNs1064)) hAn
        simp only [map_mul, map_add, ← IsScalarTower.algebraMap_apply ℂ CombinatoricsGraphNs1064 (FractionRing CombinatoricsGraphNs1064)] at h
        exact h))
    simpa only [map_mul, map_add] using this

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem artin_galois_iff_of_mvpoly_poly_lem_40 (z : Fin n → CombinatoricsGraphNs1064) (core_arithmetic_eq_of_has_deriv_lem : ∀ i s, 0 < ((z i : ArtinGaloisStruct74 → ℂ) s).im) (matrixLinearDef_1624 : Fin n → Fin 4 → ℂ)
    (hj : ∀ i, (fun s => TensorLiouvilleNs66.artinGaloisDef_834 ((z i : ArtinGaloisStruct74 → ℂ) s)) ∈ CombinatoricsGraphNs1064)
    {E : IntermediateField k (FractionRing CombinatoricsGraphNs1064)} (φ : E →ₐ[k] ℂ) (y' : MatrixLinearNs1568 n → E)
    (hy1 : ∀ j, (y' j : FractionRing CombinatoricsGraphNs1064) = artinGaloisDef_1050 z core_arithmetic_eq_of_has_deriv_lem matrixLinearDef_1624 j) (s0 : ArtinGaloisStruct74) (G : MvPolynomial (Fin n) k) :
    aeval (TensorLiouvilleNs66.mvpolyPolyDef_302 (fun i => φ (y' (.inl (i, 2)))) (fun i => φ (y' (.inl (i, 3))))) G = 0 ↔
      ∀ s, aeval (fun i => TensorLiouvilleNs66.artinGaloisDef_834 ((z i : ArtinGaloisStruct74 → ℂ) s)) G = 0 := by
  let h_step_hyp_35028 : Fin n → CombinatoricsGraphNs1064 := fun i => ⟨_, hj i⟩
  let h_step_hyp_17430 : Fin n → E := fun i => 1728 * y' (.inl (i, 2)) ^ 3 / (y' (.inl (i, 2)) ^ 3 - y' (.inl (i, 3)) ^ 2)
  have e1 : TensorLiouvilleNs66.mvpolyPolyDef_302 (fun i => φ (y' (.inl (i, 2)))) (fun i => φ (y' (.inl (i, 3)))) = fun i => φ (h_step_hyp_17430 i) := by
    funext i; simp only [TensorLiouvilleNs66.mvpolyPolyDef_302, h_step_hyp_17430, map_div₀, map_mul, map_pow, map_sub, map_ofNat]
  have e2 : (fun i => E.val (h_step_hyp_17430 i)) = fun i => IsScalarTower.toAlgHom k CombinatoricsGraphNs1064 (FractionRing CombinatoricsGraphNs1064) (h_step_hyp_35028 i) := by
    funext i
    show ((h_step_hyp_17430 i : E) : FractionRing CombinatoricsGraphNs1064) = algebraMap CombinatoricsGraphNs1064 (FractionRing CombinatoricsGraphNs1064) (h_step_hyp_35028 i)
    simp only [h_step_hyp_17430]
    push_cast [hy1]
    exact polynomial_rings_eq_lem_7034 (z i) (core_arithmetic_eq_of_has_deriv_lem i) s0 (h_step_hyp_35028 i) fun s => rfl
  rw [e1, ← comp_aeval_apply, map_eq_zero, ← map_eq_zero E.val, comp_aeval_apply, e2, ← comp_aeval_apply,
    map_eq_zero_iff _ (by exact IsFractionRing.injective CombinatoricsGraphNs1064 (FractionRing CombinatoricsGraphNs1064))]
  exact ⟨fun h s => by
      have := congrArg ((polynomialRingsDef_1188 s).restrictScalars k) h
      rwa [map_zero, comp_aeval_apply] at this,
    fun h => polynomial_rings_ne_zero_lem_304 fun s => by
      have := comp_aeval_apply h_step_hyp_35028 ((polynomialRingsDef_1188 s).restrictScalars k) G
      rw [AlgHom.restrictScalars_apply] at this
      rw [this, map_zero]
      exact h s⟩

end

end ArtinGaloisNs1714.B
