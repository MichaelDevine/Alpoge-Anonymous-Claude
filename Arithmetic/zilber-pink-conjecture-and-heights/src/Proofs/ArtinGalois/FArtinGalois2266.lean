import Mathlib
import Proofs.ArtinGalois.MatrixLinearNs2372Closed2
set_option autoImplicit false

namespace MatrixLinearNs2372.F

open IntermediateField Cardinal

private theorem artin_galois_prop_lem_2266 (E : Subfield ℂ) (hE : Countable E) (s : Set ℂ) (hs : s.Countable) :
    Countable (adjoin E s) := by
  rw [← Cardinal.mk_le_aleph0_iff]
  refine (cardinalMk_adjoin_le E s).trans (max_le (max_le ?_ hs.le_aleph0) le_rfl)
  exact Cardinal.mk_le_aleph0_iff.mpr hE

private theorem polynomial_rings_eq_lem_386 (hA : IsArtinGaloisExistsPred448) {E : Subfield ℂ} (F : IntermediateField E ℂ)
    (hF : Countable F) (φ : F →ₐ[E] ℂ) :
    ∃ σ : ℂ ≃+* ℂ, (∀ y ∈ E, σ y = y) ∧ ∀ y : F, σ y = φ y := by
  obtain ⟨σ, hσ⟩ := (hA F.toSubfield hF).1 φ.toRingHom
  refine ⟨σ, fun y hy => ?_, hσ⟩
  exact (hσ ⟨y, F.algebraMap_mem ⟨y, hy⟩⟩).trans (φ.commutes ⟨y, hy⟩)

private theorem artin_galois_mem_lem_1106 (hA : IsArtinGaloisExistsPred448) {E : Subfield ℂ}
    (hE : Countable E) {r : ℕ} {b t : Fin r → ℂ} (hb : AlgebraicIndependent E b)
    (ht : AlgebraicIndependent E t) :
    ∃ σ : ℂ ≃+* ℂ, (∀ y ∈ E, σ y = y) ∧ ∀ i, σ (b i) = t i := by
  let φ : adjoin E (Set.range b) →ₐ[E] ℂ :=
    (adjoin E (Set.range t)).val.comp
      (ht.aevalEquivField.toAlgHom.comp hb.aevalEquivField.symm.toAlgHom)
  obtain ⟨σ, h_val_hyp_156, hσ⟩ :=
    polynomial_rings_eq_lem_386 hA _ (artin_galois_prop_lem_2266 E hE _ (Set.countable_range b)) φ
  refine ⟨σ, h_val_hyp_156, fun i => ?_⟩
  have matrix_linear_eq_lem_7622 : hb.aevalEquivField (algebraMap _ _ (MvPolynomial.X i : MvPolynomial (Fin r) E)) =
      ⟨b i, subset_adjoin _ _ ⟨i, rfl⟩⟩ := by
    ext
    simp [hb.aevalEquivField_algebraMap_apply_coe]
  rw [hσ ⟨b i, subset_adjoin _ _ ⟨i, rfl⟩⟩]
  simp [φ, ← matrix_linear_eq_lem_7622, ht.aevalEquivField_algebraMap_apply_coe]

private theorem artin_galois_prop_of_abs_lem_8 (hA : IsArtinGaloisExistsPred448) {E : Subfield ℂ} (hE : Countable E)
    (x : ℂ) (hx : {y | ∃ σ : ℂ ≃+* ℂ, (∀ e ∈ E, σ e = e) ∧ y = σ x}.Countable) :
    IsAlgebraic E x := by
  by_contra hxa
  have polynomial_rings_eq_lem_148 : (algebraicClosure E ℂ : Set ℂ).Countable := by
    have h := Algebra.IsAlgebraic.cardinalMk_le_max E (algebraicClosure E ℂ)
    rw [max_eq_right (Cardinal.mk_le_aleph0_iff.mpr hE)] at h
    exact Set.countable_coe_iff.mp (Cardinal.mk_le_aleph0_iff.mp h)
  obtain ⟨y, hy⟩ : ∃ y, y ∉ {y | ∃ σ : ℂ ≃+* ℂ, (∀ e ∈ E, σ e = e) ∧ y = σ x} ∪
      (algebraicClosure E ℂ : Set ℂ) := by
    by_contra h
    push Not at h
    exact not_countable_complex ((hx.union polynomial_rings_eq_lem_148).mono fun y _ => h y)
  simp only [Set.mem_union, Set.mem_ofPred_eq, SetLike.mem_coe, mem_algebraicClosure_iff,
    not_or] at hy
  obtain ⟨σ, h_val_hyp_156, hσ⟩ := artin_galois_mem_lem_1106 hA hE
    (b := fun _ : Fin 1 => x) (t := fun _ => y)
    (algebraicIndependent_unique_type_iff.mpr hxa) (algebraicIndependent_unique_type_iff.mpr hy.2)
  exact hy.1 ⟨σ, h_val_hyp_156, (hσ 0).symm⟩

private theorem artin_galois_eq_lem_5682 {κ : Type} {E : Subfield ℂ} {d : ℕ} {x : κ → ℂ} (hx : PolynomialRingsDegreesNs E d x)
    (σ : ℂ ≃+* ℂ) (hσ : ∀ y ∈ E, σ y = y) : PolynomialRingsDegreesNs E d fun c => σ (x c) := by
  obtain ⟨L, hfin, hrank, hL⟩ := hx
  let f : ℂ →ₐ[E] ℂ := { σ.toRingHom with commutes' := fun e => hσ e e.2 }
  let e := L.equivMap f
  refine ⟨L.map f, LinearEquiv.finiteDimensional e.toLinearEquiv, ?_, fun c₀ c => ?_⟩
  · rw [← e.toLinearEquiv.finrank_eq]
    exact hrank
  · rw [← map_div₀]
    exact (mem_map L).mpr ⟨_, hL c₀ c, rfl⟩

private theorem GaloisFinrankStruct (hA : IsArtinGaloisExistsPred448) {E : Subfield ℂ} (hE : Countable E) {κ : Type}
    [Fintype κ] (x : κ → ℂ) (halg : ∀ c₀ c, IsAlgebraic E (x c / x c₀)) :
    ∃ (d : ℕ) (σ : Fin d → ℂ ≃+* ℂ), (∀ i, ∀ y ∈ E, σ i y = y) ∧
      (∀ i, PolynomialRingsDegreesNs E d fun c => σ i (x c)) ∧ PolynomialRingsDegreesNs E d x ∧
        ∀ i i', ConvexMeasureNs1122 (fun c => σ i (x c)) (fun c => σ i' (x c)) → i = i' := by
  let s : Set ℂ := Set.range fun p : κ × κ => x p.2 / x p.1
  have hint : ∀ y ∈ s, IsIntegral E y := by
    rintro _ ⟨p, rfl⟩
    exact (halg p.1 p.2).isIntegral
  have : FiniteDimensional E (adjoin E s) := finiteDimensional_adjoin hint
  have hF : Countable (adjoin E s) := artin_galois_prop_lem_2266 E hE s (Set.countable_range _)
  have IsPolyCoeffNatDegLePred6 : PolynomialRingsDegreesNs E (Module.finrank E (adjoin E s)) x :=
    ⟨adjoin E s, inferInstance, le_rfl, fun c₀ c => subset_adjoin _ _ ⟨(c₀, c), rfl⟩⟩
  let e : Fin (Module.finrank E (adjoin E s)) ≃ (adjoin E s →ₐ[E] ℂ) :=
    (Fintype.equivFinOfCardEq (AlgHom.card E (adjoin E s) ℂ)).symm
  choose σ h_val_hyp_156 hσ using fun i => polynomial_rings_eq_lem_386 hA (adjoin E s) hF (e i)
  refine ⟨_, σ, h_val_hyp_156, fun i => artin_galois_eq_lem_5682 IsPolyCoeffNatDegLePred6 (σ i) (h_val_hyp_156 i), IsPolyCoeffNatDegLePred6, fun i i' coreArithmeticDef_1500 => e.injective ?_⟩
  obtain ⟨a, ha, hxa⟩ := coreArithmeticDef_1500
  have h1 : ∀ c, σ i' (x c) = a * σ i (x c) := fun c => by simpa using congrFun hxa c
  refine adjoin_algHom_ext E fun y hy => ?_
  obtain ⟨⟨c₀, c⟩, rfl⟩ := hy
  rw [← hσ i, ← hσ i']
  simp only [map_div₀, h1]
  exact (mul_div_mul_left _ _ ha).symm

end MatrixLinearNs2372.F

theorem MatrixLinearNs2372.F.artin_galois_eq_lem_8254 : MatrixLinearNs2372.F.IsArtinGaloisExistsPred448 → MatrixLinearNs2372.F.IsAbsExistsPred170 := fun hA _ hE =>
  ⟨fun _ _ _ hb ht => MatrixLinearNs2372.F.artin_galois_mem_lem_1106 hA hE hb ht,
    fun x hx => MatrixLinearNs2372.F.artin_galois_prop_of_abs_lem_8 hA hE x hx,
    fun _ _ x _ halg => MatrixLinearNs2372.F.GaloisFinrankStruct hA hE x halg⟩
