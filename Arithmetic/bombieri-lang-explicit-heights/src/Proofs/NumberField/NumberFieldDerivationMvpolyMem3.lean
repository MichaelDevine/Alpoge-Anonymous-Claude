import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation77
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.Localization.Integral

noncomputable section

namespace aux_sym_5167.AuxNs5782

open MvPolynomial Module aux_sym_5167.V.aux_sym_956

namespace AuxNs876

theorem aux_mem_lem_1840 {K : Type} [Field K] [CharZero K] (O : ValuationSubring K)
    (hO : ∀ q : ℚ, (q : K) ∈ O) {x : K} (hx : IsIntegral ℚ x) : x ∈ O := by
  obtain ⟨⟨m, hm⟩, h_step_54988⟩ :=
    IsIntegral.exists_multiple_integral_of_isLocalization (nonZeroDivisors ℤ) x hx
  have h1 : IsIntegral O ((m : K) * x) := by
    have := h_step_54988.tower_top (A := O)
    simpa [Submonoid.smul_def, zsmul_eq_mul] using this
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp h1
  have hm0 : (m : K) ≠ 0 := by exact_mod_cast nonZeroDivisors.ne_zero hm
  have hx' : x = ((m : K) * x) * (((m : ℚ)⁻¹ : ℚ) : K) := by
    push_cast
    field_simp
  rw [hx', ← hz]
  exact mul_mem z.2 (hO _)

theorem of_number_field_lem_61 (hT : numberFieldDef_217) (hD : derivationDef_58)
    (hF : numberFieldDerivationMatrixDef_2) (k K : Type) [Field k] [NumberField k] [Field K] [CharZero K]
    [Algebra k K] (n : ℕ) (hK : HasTrdeg2 k K n) (hG : 0 < n → algHomDef_167 k K n) :
    AuxNs1889 K := by
  intro n' δ hn'
  obtain ⟨δ₀⟩ := hD K n (hT k K n hK)
  have hnn : n' = n := Fin.equiv_iff_eq.mp ⟨δ.indexEquiv δ₀⟩
  subst hnn
  obtain ⟨-, m, ω, ⟨h_step_2164, g, hg, h_step_39204⟩, hreg⟩ := hG hn'
  obtain ⟨ev, hinj, aux_sym_398⟩ := hF k K n' m δ
  have h0 : ev (ω 0) ≠ 0 := fun h => h_step_2164 (hinj (h.trans (map_zero ev).symm))
  refine ⟨m, fun i => ev (ω i), ?_, ?_⟩
  · have h_step_28292 : (fun i : Fin n' => ev (ω i.succ) / ev (ω 0)) = g := by
      funext i
      rw [h_step_39204, map_smul, smul_eq_mul, mul_div_assoc, div_self h0, mul_one]
    rw [h_step_28292]
    exact hg.restrictScalars (algebraMap ℚ k).injective
  · intro i O hO
    have hk : ∀ a : k, algebraMap k K a ∈ O := fun a =>
      aux_mem_lem_1840 O hO (by
        simpa using (Algebra.IsIntegral.isIntegral (R := ℚ) a).map (IsScalarTower.toAlgHom ℚ k K))
    obtain ⟨t, c, z, hc, hz, h_step_11255⟩ := hreg i O hk
    simp only [h_step_11255, map_sum, map_smul, aux_sym_398]
    refine Submodule.sum_mem _ fun a _ => ?_
    have hmem : (∏ e, (Matrix.of fun i j => δ j (z a e i)).det) ∈
        Submodule.span O {w | ∃ z : Fin m → Fin n' → O, w = ∏ e, aux_sym_343 δ fun a => z e a} :=
      Submodule.subset_span ⟨fun e b => ⟨z a e b, hz a e b⟩, rfl⟩
    have := Submodule.smul_mem _ (⟨c a, hc a⟩ : O) hmem
    simpa [Algebra.smul_def] using this


variable {K L : Type} [Field K] [CharZero K] [Field L] [CharZero L]

def derivationRingHomDef_3 (e : K ≃+* L) (D : Derivation ℚ L L) : Derivation ℚ K K where
  toFun x := e.symm (D (e x))
  map_add' x y := by simp
  map_smul' q x := by simp [map_rat_smul]
  map_one_eq_zero' := by simp
  leibniz' x y := by simp [smul_eq_mul]

theorem eq_of_derivation_ring_hom_lem_18 (e : K ≃+* L) (D : Derivation ℚ L L) (x : K) :
    derivationRingHomDef_3 e D x = e.symm (D (e x)) := rfl

theorem eq_of_derivation_ring_hom_lem_5 (e : K ≃+* L) (D : Derivation ℚ K K) :
    derivationRingHomDef_3 e (derivationRingHomDef_3 e.symm D) = D := by
  ext x
  simp [eq_of_derivation_ring_hom_lem_18]

theorem sum_eq_of_derivation_ring_hom_lem_3 (e : K ≃+* L) {n : ℕ} (c : Fin n → L) (D : Fin n → Derivation ℚ L L) :
    derivationRingHomDef_3 e (∑ i, c i • D i) = ∑ i, e.symm (c i) • derivationRingHomDef_3 e (D i) := by
  ext x
  simp [eq_of_derivation_ring_hom_lem_18, map_sum, smul_eq_mul]

def derivationSubmoduleRingHomDef (e : K ≃+* L) {n : ℕ} (δ : Basis (Fin n) L (Derivation ℚ L L)) :
    Basis (Fin n) K (Derivation ℚ K K) :=
  Basis.mk (v := fun j => derivationRingHomDef_3 e (δ j))
    (by
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      have hL : ∑ j, e (g j) • δ j = 0 := by
        ext y
        have := congrArg (fun D : Derivation ℚ K K => e (D (e.symm y))) hg
        simpa [eq_of_derivation_ring_hom_lem_18, Derivation.coe_sum_linearMap, map_sum, smul_eq_mul] using this
      have := Fintype.linearIndependent_iff.mp δ.linearIndependent _ hL i
      simpa using this)
    (by
      rintro D -
      have h := δ.sum_repr (derivationRingHomDef_3 e.symm D)
      rw [← eq_of_derivation_ring_hom_lem_5 e D, ← h, sum_eq_of_derivation_ring_hom_lem_3]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))

theorem eq_of_derivation_ring_hom_lem_2 (e : K ≃+* L) {n : ℕ} (δ : Basis (Fin n) L (Derivation ℚ L L)) (j : Fin n)
    (x : K) : derivationSubmoduleRingHomDef e δ j x = e.symm (δ j (e x)) := by
  simp [derivationSubmoduleRingHomDef, eq_of_derivation_ring_hom_lem_18]

theorem eq_of_derivation_ring_hom_lem_15 (e : K ≃+* L) {n : ℕ} (δ : Basis (Fin n) L (Derivation ℚ L L))
    (z : Fin n → K) : e (aux_sym_343 (derivationSubmoduleRingHomDef e δ) z) = aux_sym_343 δ fun a => e (z a) := by
  have h : (Matrix.of fun i j => derivationSubmoduleRingHomDef e δ j (z i)) =
      (e.symm : L →+* K).mapMatrix (Matrix.of fun i j => δ j (e (z i))) := by
    ext i j
    simp [eq_of_derivation_ring_hom_lem_2]
  simp only [aux_sym_343]
  rw [h, ← RingHom.map_det]
  simp

theorem of_ring_hom_lem_131 (e : K ≃+* L) (hK : AuxNs1889 K) : AuxNs1889 L := by
  intro n δ hn
  obtain ⟨m, f, hind, h_step_26873⟩ := hK n (derivationSubmoduleRingHomDef e δ) hn
  refine ⟨m, fun i => e (f i), ?_, ?_⟩
  · convert hind.map' (f := (e : K →+* L).toRatAlgHom) e.injective using 1
    funext i
    simp [map_div₀]
  · intro i O hO
    have h_step_27837 : ∀ q : ℚ, (q : K) ∈ O.comap (e : K →+* L) := fun q => by
      simpa [ValuationSubring.mem_comap] using hO q
    refine Submodule.span_induction
      (p := fun x _ => e x ∈ Submodule.span O
        {w | ∃ z : Fin m → Fin n → O, w = ∏ e, aux_sym_343 δ fun a => z e a}) ?_ ?_ ?_ ?_
      (h_step_26873 i _ h_step_27837)
    · rintro _ ⟨z, rfl⟩
      refine Submodule.subset_span ⟨fun b a => ⟨e (z b a), ValuationSubring.mem_comap.mp (z b a).2⟩, ?_⟩
      simp [map_prod, eq_of_derivation_ring_hom_lem_15]
    · simp
    · intro x y _ _ hx hy
      rw [map_add]
      exact Submodule.add_mem _ hx hy
    · intro a x _ hx
      have h := Submodule.smul_mem _ (⟨e a, ValuationSubring.mem_comap.mp a.2⟩ : O) hx
      simpa [Algebra.smul_def] using h

end AuxNs876

theorem aux_lem_20840 : AuxNs876 := by
  intro hT hD hF
  refine ⟨?_, ?_⟩
  · intro k K _ _ _ _ _ n hK hG
    exact AuxNs876.of_number_field_lem_61 hT hD hF k K n hK hG
  · intro K L _ _ _ _ e hK
    exact AuxNs876.of_ring_hom_lem_131 e hK

end aux_sym_5167.AuxNs5782
