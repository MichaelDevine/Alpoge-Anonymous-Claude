import Proofs.MatrixLinear.EffectiveFormCoreArithmeticNs3454
noncomputable section
namespace Arithmetic2.EffectiveForm
namespace PolynomialRingsNs414
open MvPolynomial CoreArithmeticNs3662
open scoped Classical

theorem abs_exists_lem_312 {K : Type} [Field K] (a : K) (n : ℤ) : a ^ n = a ^ n.toNat * (a ^ (-n).toNat)⁻¹ := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · simp
  · simp [zpow_neg]

section
variable (hD : ArtinGaloisStruct68) (hT : ArtinGaloisStruct208) (hK : MatrixLinearStruct204)
variable {Γ : ComplexAnalyticNs64} {C : ∀ π, Γ.X π → ArtinGaloisNs1732}

theorem polynomial_rings_le_lem_1234 (h_step_hyp_56208 : IsMvpolyPolyTotDegExistsPred34) (hC : ConvexMeasureNs1422 Γ C) : ∃ g : Γ.P → ℕ, ArtinGaloisNs2378 g ∧ ∀ π x, genus ℂ (C π x).K ≤ g π := by
  obtain ⟨n, mkPlacedTensor, hn⟩ := hC.1
  refine ⟨fun π => n π ^ 2, mkPlacedTensor.pow (ArtinGaloisNs2378.const 2), fun π x => ?_⟩
  obtain ⟨G, hG, hd, hz⟩ := hn π x
  exact (h_step_hyp_56208 ℂ (C π x).K (C π x).z G (n π) (C π x).top hG hd hz).2.1

include hT hK

theorem polynomial_rings_eq_lem_4240 (hC : ConvexMeasureNs1422 Γ C) : ArtinGaloisNs1644 Γ C fun _ _ => 0 :=
  ArtinGaloisNs1644.congr (hK.const hC hT.zero) fun _ _ => (map_zero _).symm

theorem core_arithmetic_eq_lem_12084 (hC : ConvexMeasureNs1422 Γ C) : ArtinGaloisNs1644 Γ C fun _ _ => 1 :=
  ArtinGaloisNs1644.congr (hK.const hC hT.one) fun _ _ => (map_one _).symm

theorem polynomial_rings_eq_lem_4682 (hC : ConvexMeasureNs1422 Γ C) {n : Γ.P → ℕ} (mkPlacedTensor : ArtinGaloisNs2378 n) : ArtinGaloisNs1644 Γ C fun π _ => (n π : (C π _).K) :=
  ArtinGaloisNs1644.congr (hK.const hC (hT.nat mkPlacedTensor)) fun _ _ => (map_natCast _ _).symm

theorem polynomial_rings_eq_lem_2054 (hC : ConvexMeasureNs1422 Γ C) {φ ψ : ∀ π x, (C π x).K} (hφ : ArtinGaloisNs1644 Γ C φ) (hψ : ArtinGaloisNs1644 Γ C ψ) :
    ArtinGaloisNs1644 Γ C fun π x => φ π x - ψ π x :=
  ArtinGaloisNs1644.congr (hK.add hC hφ (hK.mul hC (hK.const hC (hT.neg hT.one)) hψ)) fun _ _ => by simp [sub_eq_add_neg]

theorem polynomial_rings_eq_lem_1412 (hC : ConvexMeasureNs1422 Γ C) {φ ψ : ∀ π x, (C π x).K} (hφ : ArtinGaloisNs1644 Γ C φ) (hψ : ArtinGaloisNs1644 Γ C ψ) :
    ArtinGaloisNs1644 Γ C fun π x => φ π x / ψ π x :=
  ArtinGaloisNs1644.congr (hK.mul hC hφ (hK.inv hC hψ)) fun _ _ => div_eq_mul_inv _ _

theorem polynomial_rings_eq_lem_7238 (hC : ConvexMeasureNs1422 Γ C) {a : ∀ π, Γ.X π → ℂ} {φ : ∀ π x, (C π x).K} (ha : PolynomialRingsNs1346 Γ a) (hφ : ArtinGaloisNs1644 Γ C φ) :
    ArtinGaloisNs1644 Γ C fun π x => a π x • φ π x :=
  ArtinGaloisNs1644.congr (hK.mul hC (hK.const hC ha) hφ) fun _ _ => Algebra.smul_def _ _

omit hT in
theorem polynomial_rings_exists_lem_328 {R : ∀ π x, (C π x).K → Prop} (e : Γ.P → ℕ) (hC : ConvexMeasureNs1422 Γ C) (core_arithmetic_eq_lem_17194 : ArtinGaloisNs2378 e)
    (hb : ∀ π x f, R π x f → ∃ f', mvpolyPolyDef_1002 ℂ f' ≤ e π ∧ R π x f') (hR : ∀ (Γ' : ComplexAnalyticNs64) (ρ : Hom Γ' Γ) f,
      ArtinGaloisNs1644 Γ' (ρ.sumDef_12 C) f → PolynomialRingsNs30 Γ' fun π x => R (ρ.par π) (ρ.pt x) (f π x)) : PolynomialRingsNs30 Γ fun π x => ∃ f, R π x f :=
  PolynomialRingsNs30.congr (hK.ex (W := fun _ => Unit) (R := fun π x f => R π x (f ())) e hC core_arithmetic_eq_lem_17194
    (fun π x f h => let ⟨f', h1, h2⟩ := hb π x _ h; ⟨fun _ => f', fun _ => h1, h2⟩)
    fun Γ' ρ f hf => hR Γ' ρ (fun π x => f π x ()) (ArtinGaloisNs2468.core_arithmetic_exists_lem_24 hf (Hom.core_arithmetic_eq_lem_114 Γ') fun _ => ()))
    fun _ _ => ⟨fun ⟨f, h⟩ => ⟨fun _ => f, h⟩, fun ⟨_, h⟩ => ⟨_, h⟩⟩

omit hT in
include hD in
theorem polynomial_rings_eq_lem_2334 {R : ∀ π x, (C π x).K → Prop} (e : Γ.P → ℕ) (hC : ConvexMeasureNs1422 Γ C) (core_arithmetic_eq_lem_17194 : ArtinGaloisNs2378 e)
    (hb : ∀ π x, (∀ f, mvpolyPolyDef_1002 ℂ f ≤ e π → R π x f) → ∀ f, R π x f) (hR : ∀ (Γ' : ComplexAnalyticNs64) (ρ : Hom Γ' Γ) f,
      ArtinGaloisNs1644 Γ' (ρ.sumDef_12 C) f → PolynomialRingsNs30 Γ' fun π x => R (ρ.par π) (ρ.pt x) (f π x)) : PolynomialRingsNs30 Γ fun π x => ∀ f, R π x f :=
  PolynomialRingsNs30.congr (hD.not (polynomial_rings_exists_lem_328 hK (R := fun π x f => ¬R π x f) e hC core_arithmetic_eq_lem_17194
    (fun π x f h => by_contra fun hn => h (hb π x (fun f' hf' => by_contra fun h' => hn ⟨f', hf', h'⟩) f))
    fun Γ' ρ f hf => hD.not (hR Γ' ρ f hf))) fun _ _ => not_exists_not.symm

end
end PolynomialRingsNs414
end Arithmetic2.EffectiveForm

