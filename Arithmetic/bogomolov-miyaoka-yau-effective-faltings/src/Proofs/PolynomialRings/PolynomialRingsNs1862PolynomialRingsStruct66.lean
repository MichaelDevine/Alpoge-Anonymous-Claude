import Proofs.ArtinGalois.EffectiveFormCoreArithmeticNs156
noncomputable section
namespace Arithmetic2.EffectiveForm.PolynomialRingsNs1862
open MvPolynomial V.SchemeSetting SearchHeights

theorem PolynomialRingsStruct66 {ι K K' : Type} [Field K] [Field K'] (w : ι → K) (w' : ι → K') (h : EffectiveForm.CombinatoricsGraphNs772 w w') :
    ∃ (K0 : Type) (_ : Field K0) (φ : K0 →+* K) (ψ : K0 →+* K') (g : ι → K0), φ ∘ g = w ∧ ψ ∘ g = w' := by
  let f : MvPolynomial ι ℤ →+* K := (aeval w : MvPolynomial ι ℤ →ₐ[ℤ] K).toRingHom
  let I := RingHom.ker f
  have hI : ∀ q ∈ I, (aeval w' : MvPolynomial ι ℤ →ₐ[ℤ] K').toRingHom q = 0 := fun q hq =>
    (h q).1 (RingHom.mem_ker.1 hq)
  let mvpolyPolyDef_950 : MvPolynomial ι ℤ ⧸ I →+* K := RingHom.kerLift f
  have h1 : Function.Injective mvpolyPolyDef_950 := RingHom.kerLift_injective f
  let core_arithmetic_eq_lem_9840 : MvPolynomial ι ℤ ⧸ I →+* K' := Ideal.Quotient.lift I _ hI
  have h2 : Function.Injective core_arithmetic_eq_lem_9840 := by
    refine (injective_iff_map_eq_zero core_arithmetic_eq_lem_9840).2 fun a ha => ?_
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective a
    have hq : aeval w' q = 0 := ha
    exact Ideal.Quotient.eq_zero_iff_mem.2 (RingHom.mem_ker.2 ((h q).2 hq))
  let _ : IsDomain (MvPolynomial ι ℤ ⧸ I) := h1.isDomain mvpolyPolyDef_950
  refine ⟨FractionRing (MvPolynomial ι ℤ ⧸ I), inferInstance, IsFractionRing.lift h1, IsFractionRing.lift h2,
    fun i => algebraMap _ _ (Ideal.Quotient.mk I (X i)), ?_, ?_⟩
  · funext i
    show IsFractionRing.lift h1 (algebraMap _ _ (Ideal.Quotient.mk I (X i))) = w i
    rw [IsFractionRing.lift_algebraMap]
    exact (RingHom.kerLift_mk f (X i)).trans (aeval_X w i)
  · funext i
    show IsFractionRing.lift h2 (algebraMap _ _ (Ideal.Quotient.mk I (X i))) = w' i
    rw [IsFractionRing.lift_algebraMap]
    exact (Ideal.Quotient.lift_mk I _ hI).trans (aeval_X w' i)

theorem artin_galois_eq_lem_8756 {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (x : ℕ → R) (p : SearchProcedure) :
    φ (p.val x) = p.val (φ ∘ x) := by
  unfold SearchProcedure.val
  rw [map_list_sum]
  simp [List.map_map, map_list_prod, Function.comp_def, apply_ite]

theorem mvpoly_poly_lt_lem_28 {R S : Type} (φ : R → S) (a : R) (x : ℕ → R) : φ ∘ computable_eq_lem_6 a x = computable_eq_lem_6 (φ a) (φ ∘ x) := by
  funext i
  cases i <;> rfl

theorem artin_galois_eq_lem_5788 {ι R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (a : ι → R) (q : MvPolynomial ι ℤ) :
    aeval (φ ∘ a) q = φ (aeval a q) := by
  simp only [aeval_def, MvPolynomial.eval₂_comp_left, Function.comp_def]
  congr 1
  exact RingHom.ext_int _ _

def convexMeasureDef_676 {k : Type} [Field k] (r n N : ℕ) (x γ : ℕ → k) (τ f : k) : Prop :=
  ∀ l < r, ∀ i < r, ∀ e ≤ 1, x (2 * l + 1) = 0 ∨ EffectiveForm.CoreArithmeticNs156 N (f * x (2 * i) ^ n * τ ^ e / x (2 * l + 1) ^ n)
    fun u => if u % 2 = 0 then γ (u / 2) else EffectiveForm.core_arithmetic_prop_lem_2 r x u / x (2 * l + 1)

theorem core_arithmetic_iff_lem_20 {k : Type} [Field k] (r : ℕ) (x : ℕ → k) (n N : ℕ) (γ : ℕ → k) (τ : k) :
    EffectiveForm.IsArtinGaloisExistsPred4 r x n N γ τ ↔ ∃ f, f ≠ 0 ∧ convexMeasureDef_676 r n N x γ τ f := Iff.rfl

theorem polynomial_rings_iff_lem_478 (CoreArithmeticNs2082 : EffectiveForm.ArtinGaloisStruct430) {k k' : Type} [Field k] [Field k'] (φ : k →+* k') (r n N : ℕ)
    (x γ : ℕ → k) (τ f : k) : convexMeasureDef_676 r n N (φ ∘ x) (φ ∘ γ) (φ τ) (φ f) ↔ convexMeasureDef_676 r n N x γ τ f := by
  have key : ∀ l i e : ℕ, ((φ ∘ x) (2 * l + 1) = 0 ∨ EffectiveForm.CoreArithmeticNs156 N (φ f * (φ ∘ x) (2 * i) ^ n * φ τ ^ e /
      (φ ∘ x) (2 * l + 1) ^ n) fun u => if u % 2 = 0 then (φ ∘ γ) (u / 2) else
        EffectiveForm.core_arithmetic_prop_lem_2 r (φ ∘ x) u / (φ ∘ x) (2 * l + 1)) ↔ (x (2 * l + 1) = 0 ∨ EffectiveForm.CoreArithmeticNs156 N
          (f * x (2 * i) ^ n * τ ^ e / x (2 * l + 1) ^ n) fun u => if u % 2 = 0 then γ (u / 2) else
            EffectiveForm.core_arithmetic_prop_lem_2 r x u / x (2 * l + 1)) := by
    intro l i e
    have hy : φ f * (φ ∘ x) (2 * i) ^ n * φ τ ^ e / (φ ∘ x) (2 * l + 1) ^ n =
        φ (f * x (2 * i) ^ n * τ ^ e / x (2 * l + 1) ^ n) := by simp [map_div₀]
    have hz : (fun u => if u % 2 = 0 then (φ ∘ γ) (u / 2) else EffectiveForm.core_arithmetic_prop_lem_2 r (φ ∘ x) u / (φ ∘ x) (2 * l + 1)) =
        φ ∘ fun u => if u % 2 = 0 then γ (u / 2) else EffectiveForm.core_arithmetic_prop_lem_2 r x u / x (2 * l + 1) := by
      funext u
      simp only [Function.comp_apply, EffectiveForm.core_arithmetic_prop_lem_2]
      split_ifs <;> simp [map_div₀]
    rw [hy, hz, CoreArithmeticNs2082.map, Function.comp_apply, map_eq_zero]
  unfold convexMeasureDef_676
  simp only [key]

theorem polynomial_rings_prop_lem_1266 (CoreArithmeticNs2082 : EffectiveForm.ArtinGaloisStruct430) {k : Type} [Field k] {r n N N' : ℕ} {x γ : ℕ → k} {τ : k} (h : N ≤ N')
    (hn : EffectiveForm.IsArtinGaloisExistsPred4 r x n N γ τ) : EffectiveForm.IsArtinGaloisExistsPred4 r x n N' γ τ := by
  obtain ⟨f, hf, hb⟩ := hn
  exact ⟨f, hf, fun l hl i hi e he => (hb l hl i hi e he).imp_right (CoreArithmeticNs2082.mono h)⟩

theorem polynomial_rings_iff_lem_226 (E : List SearchProcedure) (r : ℕ) (x : ℕ → ℂ) : EffectiveForm.Proj E r (EffectiveForm.core_arithmetic_prop_lem_2 r x) ↔ EffectiveForm.Proj E r x := by
  show (∃ y, _) ↔ ∃ y, _
  refine exists_congr fun y => ?_
  have e : (fun i => if i < 2 * r then EffectiveForm.core_arithmetic_prop_lem_2 r x i else y i) = fun i => if i < 2 * r then x i else y i := by
    funext i
    unfold EffectiveForm.core_arithmetic_prop_lem_2
    split_ifs <;> rfl
  rw [e]

end Arithmetic2.EffectiveForm.PolynomialRingsNs1862
