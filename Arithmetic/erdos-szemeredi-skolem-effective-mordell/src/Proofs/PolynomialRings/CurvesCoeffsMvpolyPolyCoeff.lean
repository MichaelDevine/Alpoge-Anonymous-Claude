module
public import Proofs.ArtinGalois.CurvesDefsMvpolyPoly18

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open Finset

namespace PolynomialRingsCoeffsNs

section Coeffs
variable {E M : Type} [CommRing E]

def IsMvpolyPolyCoeffMemPred6 (A : Subring E) (g : MvPolynomial M E) : Prop := ∀ β, g.coeff β ∈ A

variable {A : Subring E}

theorem polynomial_rings_prop_of_mvpoly_poly_lem_276 {g h : MvPolynomial M E} (hg : IsMvpolyPolyCoeffMemPred6 A g) (hh : IsMvpolyPolyCoeffMemPred6 A h) :
    IsMvpolyPolyCoeffMemPred6 A (g + h) :=
  fun β => by simpa using A.add_mem (hg β) (hh β)

theorem witt_subspace_mem_of_mvpoly_poly_lem {g h : MvPolynomial M E} (hg : IsMvpolyPolyCoeffMemPred6 A g) (hh : IsMvpolyPolyCoeffMemPred6 A h) :
    IsMvpolyPolyCoeffMemPred6 A (g * h) := by
  classical
  intro β
  rw [MvPolynomial.coeff_mul]
  exact A.sum_mem fun x _ => A.mul_mem (hg _) (hh _)

theorem mvpoly_poly_coeff_eq_lem_10 {a : E} (ha : a ∈ A) : IsMvpolyPolyCoeffMemPred6 A (MvPolynomial.C a : MvPolynomial M E) := by
  classical
  intro β
  rw [MvPolynomial.coeff_C]
  split_ifs
  · exact ha
  · exact A.zero_mem

theorem mvpoly_poly_eq_lem_1566 : IsMvpolyPolyCoeffMemPred6 A (1 : MvPolynomial M E) := by
  rw [← MvPolynomial.C_1]
  exact mvpoly_poly_coeff_eq_lem_10 A.one_mem

theorem mvpoly_poly_prop_lem_254 {g : MvPolynomial M E} (i : M) (hg : IsMvpolyPolyCoeffMemPred6 A g) :
    IsMvpolyPolyCoeffMemPred6 A (MvPolynomial.X i * g) := by
  classical
  intro β
  rw [MvPolynomial.coeff_X_mul']
  split_ifs
  · exact hg _
  · exact A.zero_mem

theorem sum_mem_of_mvpoly_poly_lem_86 {N : Type} {s : Finset N} {g : N → MvPolynomial M E}
    (h : ∀ x ∈ s, IsMvpolyPolyCoeffMemPred6 A (g x)) : IsMvpolyPolyCoeffMemPred6 A (∑ x ∈ s, g x) := by
  intro β
  rw [MvPolynomial.coeff_sum]
  exact A.sum_mem fun x hx => h x hx β

theorem polynomial_rings_prop_of_mvpoly_poly_lem_68 [Algebra ℚ E] (hq : ∀ (q : ℚ), ∀ a ∈ A, q • a ∈ A) (q : ℚ) {g : MvPolynomial M E}
    (hg : IsMvpolyPolyCoeffMemPred6 A g) : IsMvpolyPolyCoeffMemPred6 A (q • g) := by
  intro β
  rw [MvPolynomial.coeff_smul]
  exact hq q _ (hg β)

theorem polynomial_rings_prop_of_mvpoly_poly_lem_188 [Fintype M] {D : M → E → E} (hD : ∀ i, ∀ a ∈ A, D i a ∈ A)
    {g : MvPolynomial M E} (hg : IsMvpolyPolyCoeffMemPred6 A g) : IsMvpolyPolyCoeffMemPred6 A (mvpolyPolySuppDef_60 D g) := by
  classical
  unfold mvpolyPolySuppDef_60
  refine sum_mem_of_mvpoly_poly_lem_86 fun i _ => mvpoly_poly_prop_lem_254 i (sum_mem_of_mvpoly_poly_lem_86 fun β _ => ?_)
  intro γ
  rw [MvPolynomial.coeff_monomial]
  split_ifs
  · exact hD i _ (hg β)
  · exact A.zero_mem

theorem polynomial_rings_prop_of_mvpoly_poly_lem_782 {δ : MvPolynomial M E → MvPolynomial M E}
    (hδ : ∀ g, IsMvpolyPolyCoeffMemPred6 A g → IsMvpolyPolyCoeffMemPred6 A (δ g)) (m : ℕ) {g : MvPolynomial M E} (hg : IsMvpolyPolyCoeffMemPred6 A g) :
    IsMvpolyPolyCoeffMemPred6 A (δ^[m] g) := by
  induction m with
  | zero => exact hg
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact hδ _ ih

theorem coeff_prop_of_mvpoly_poly_lem_26 [Algebra ℚ E] (hq : ∀ (q : ℚ), ∀ a ∈ A, q • a ∈ A) {δ : MvPolynomial M E → MvPolynomial M E}
    (hδ : ∀ g, IsMvpolyPolyCoeffMemPred6 A g → IsMvpolyPolyCoeffMemPred6 A (δ g)) {f : MvPolynomial M E} (hf : IsMvpolyPolyCoeffMemPred6 A f) (m : ℕ) :
    IsMvpolyPolyCoeffMemPred6 A (PowerSeries.coeff m (mvpolyPolyDef_18 δ f)) := by
  unfold mvpolyPolyDef_18
  rw [PowerSeries.coeff_mk]
  exact polynomial_rings_prop_of_mvpoly_poly_lem_68 hq _
    (polynomial_rings_prop_of_mvpoly_poly_lem_782 (fun g hg => polynomial_rings_prop_of_mvpoly_poly_lem_276 (hδ g hg) (witt_subspace_mem_of_mvpoly_poly_lem hf hg)) m mvpoly_poly_eq_lem_1566)

theorem polynomial_rings_eq_zero_of_mvpoly_poly_lem_108 [Fintype M] {D : M → E → E} {g : MvPolynomial M E}
    (h : ∀ i β, D i (g.coeff β) = 0) : mvpolyPolySuppDef_60 D g = 0 := by
  unfold mvpolyPolySuppDef_60
  simp [h]

theorem mvpoly_poly_sum_eq_lem_54 [Fintype M] {D : M → E → E} (hD : ∀ i, D i 0 = 0) (a : E) :
    mvpolyPolySuppDef_60 D (MvPolynomial.C a) = ∑ i, MvPolynomial.X i * MvPolynomial.C (D i a) := by
  classical
  unfold mvpolyPolySuppDef_60
  refine sum_congr rfl fun i _ => ?_
  by_cases ha : a = 0
  · subst ha
    simp [hD]
  · rw [MvPolynomial.C_apply, MvPolynomial.support_monomial]
    simp only [ha, ↓reduceIte, sum_singleton, MvPolynomial.coeff_monomial]
    rfl

end Coeffs

section CoreArithmeticNs2430
variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : CombinatoricsGraphNs10 k K} {ι : Type}
  [DecidableEq ι] {P : MatrixLinearDefsNs2 𝓑.D (𝓑.WittSubspaceNs16 ⊕ ι)} (Y : ArtinGaloisDefsNs P)

theorem core_arithmetic_eq_zero_lem_630 (j j' : 𝓑.WittSubspaceNs16) :
    Y.pd (.inl j') (Y.polynomial_rings_exists_lem_18 (.inl j)) = -(if j' = j then 1 else 0) := by
  rw [ArtinGaloisDefsNs.polynomial_rings_exists_lem_18, map_sub, Y.prop_fld_666, Y.prop_fld_2092, P.prop_fld_2364]
  split_ifs with h h' h'
  · rw [𝓑.prop_fld_716, map_one, map_one, zero_sub]
  · exact absurd (Sum.inl_injective h) h'
  · subst h'
    exact absurd rfl h
  · simp

theorem polynomial_rings_eq_zero_lem_138 (j : 𝓑.WittSubspaceNs16) (l : ι) : Y.pd (.inl j) (Y.polynomial_rings_exists_lem_18 (.inr l))⁻¹ = 0 := by
  rw [Derivation.leibniz_inv, ArtinGaloisDefsNs.polynomial_rings_exists_lem_18, map_sub, Y.prop_fld_666, Y.prop_fld_2092, P.prop_fld_2364]
  simp

theorem sum_ne_lem_6 (S : Subalgebra P.L Y.E) (q : ℚ) {a : Y.E} (ha : a ∈ S) : q • a ∈ S := by
  rw [Rat.smul_def, ← map_ratCast (algebraMap P.L Y.E)]
  exact S.mul_mem (S.algebraMap_mem _) ha

variable {M : Type} [Fintype M]

theorem mvpoly_poly_sum_prop_lem_4 (𝒪 : WittSubspaceNs360 Y) (p : M ↪ ι)
    (hreg : ∀ l n i, Y.artinGaloisDef_366 l n i ∈ 𝒪.O (𝒪.pt (.inr i)))
    (hoff : ∀ l n v, v ∉ Set.range 𝒪.pt → Y.artin_galois_exists_lem_16 l n ∈ 𝒪.O v) (v : 𝒪.Λ)
    (hj : ∀ j, v ≠ 𝒪.pt (.inl j)) (hi : ∀ i, v ≠ 𝒪.pt (.inr (p i))) :
    IsMvpolyPolyCoeffMemPred6 (𝒪.O v).toSubring (∑ i, MvPolynomial.X i * MvPolynomial.C (Y.artin_galois_exists_lem_16 (p i) 0)) := by
  refine sum_mem_of_mvpoly_poly_lem_86 fun i _ => mvpoly_poly_prop_lem_254 i (mvpoly_poly_coeff_eq_lem_10 ?_)
  by_cases core_arithmetic_eq_lem_15176 : v ∈ Set.range 𝒪.pt
  · obtain ⟨q, rfl⟩ := core_arithmetic_eq_lem_15176
    cases q with
    | inl j => exact absurd rfl (hj j)
    | inr l =>
      have coeff_ne_zero_of_val_lem : p i ≠ l := fun h => hi i (h ▸ rfl)
      simpa [ArtinGaloisDefsNs.artinGaloisDef_366, coeff_ne_zero_of_val_lem] using hreg (p i) 0 l
  · exact hoff _ _ _ core_arithmetic_eq_lem_15176

variable [CharZero k]

def sumDef_252 (s : 𝓑.WittSubspaceNs16 → P.L) : Derivation ℚ Y.E Y.E :=
  (∑ j, algebraMap P.L Y.E (s j) • Y.pd (.inl j)).restrictScalars ℚ

theorem sum_eq_lem_136 (s : 𝓑.WittSubspaceNs16 → P.L) (g : Y.E) :
    sumDef_252 Y s g = ∑ j, s j • Y.pd (.inl j) g := by
  simp [sumDef_252, Algebra.smul_def]

theorem polynomial_rings_mem_lem_210 (𝒪 : WittSubspaceNs360 Y) (s : 𝓑.WittSubspaceNs16 → P.L) (l : 𝒪.Λ) {a : Y.E} (ha : a ∈ 𝒪.O l) :
    sumDef_252 Y s a ∈ 𝒪.O l := by
  rw [sum_eq_lem_136]
  exact Subalgebra.sum_mem _ fun j _ => Subalgebra.smul_mem _ (𝒪.schemes_curves_eq_lem_248 _ l a ha) _

theorem mvpoly_poly_sum_eq_lem_16 (p : M → ι) {δ : Derivation ℚ (MvPolynomial M Y.E) (MvPolynomial M Y.E)}
    (hδ : ∀ g, δ g = mvpolyPolySuppDef_60 (fun i => ⇑(sumDef_252 Y (sumDef_20 P (p i)))) g) :
    Y.mvpolyPolySumDef_88 p = mvpolyPolyDef_18 δ (∑ i, MvPolynomial.X i * MvPolynomial.C (Y.artin_galois_exists_lem_16 (p i) 0)) := by
  unfold ArtinGaloisDefsNs.mvpolyPolySumDef_88
  congr 1
  funext g
  rw [hδ]
  congr 1
  funext i a
  rw [sum_eq_lem_136]

theorem coeff_prop_of_mvpoly_poly_lem_50 (𝒪 : WittSubspaceNs360 Y) (p : M → ι)
    {δ : Derivation ℚ (MvPolynomial M Y.E) (MvPolynomial M Y.E)}
    (hδ : ∀ g, δ g = mvpolyPolySuppDef_60 (fun i => ⇑(sumDef_252 Y (sumDef_20 P (p i)))) g) (l : 𝒪.Λ)
    {f : MvPolynomial M Y.E} (hf : IsMvpolyPolyCoeffMemPred6 (𝒪.O l).toSubring f) (m : ℕ) :
    IsMvpolyPolyCoeffMemPred6 (𝒪.O l).toSubring (PowerSeries.coeff m (mvpolyPolyDef_18 δ f)) :=
  coeff_prop_of_mvpoly_poly_lem_26 (fun q _ ha => sum_ne_lem_6 Y _ q ha)
    (fun g hg => (hδ g).symm ▸ polynomial_rings_prop_of_mvpoly_poly_lem_188 (fun _ _ ha => polynomial_rings_mem_lem_210 Y 𝒪 _ l ha) hg) hf m

theorem polynomial_rings_prop_of_mvpoly_poly_lem_22 (𝒪 : WittSubspaceNs360 Y) (p : M → ι)
    {δ : Derivation ℚ (MvPolynomial M Y.E) (MvPolynomial M Y.E)}
    (hδ : ∀ g, δ g = mvpolyPolySuppDef_60 (fun i => ⇑(sumDef_252 Y (sumDef_20 P (p i)))) g) (l : 𝒪.Λ) (m : ℕ)
    {g : MvPolynomial M Y.E} (hg : IsMvpolyPolyCoeffMemPred6 (𝒪.O l).toSubring g) :
    IsMvpolyPolyCoeffMemPred6 (𝒪.O l).toSubring ((⇑δ)^[m] g) :=
  polynomial_rings_prop_of_mvpoly_poly_lem_782
    (fun g hg => (hδ g).symm ▸ polynomial_rings_prop_of_mvpoly_poly_lem_188 (fun _ _ ha => polynomial_rings_mem_lem_210 Y 𝒪 _ l ha) hg) m hg

theorem mvpoly_poly_coeff_mem_lem_8 (hT : LogPrimeAbsStruct) (𝒪 : WittSubspaceNs360 Y) (p : M → ι)
    {δ : Derivation ℚ (MvPolynomial M Y.E) (MvPolynomial M Y.E)}
    (hδ : ∀ g, δ g = mvpolyPolySuppDef_60 (fun i => ⇑(sumDef_252 Y (sumDef_20 P (p i)))) g)
    (hq : ∀ l j, Y.artin_galois_exists_lem_16 l 0 + sumDef_20 P l j • (Y.polynomial_rings_exists_lem_18 (.inl j))⁻¹ ∈ 𝒪.O (𝒪.pt (.inl j)))
    (j : 𝓑.WittSubspaceNs16) (m : ℕ) (β : M →₀ ℕ) :
    Y.polynomial_rings_exists_lem_18 (.inl j) * (PowerSeries.coeff m
      (mvpolyPolyDef_18 δ (∑ i, MvPolynomial.X i * MvPolynomial.C (Y.artin_galois_exists_lem_16 (p i) 0)))).coeff β ∈ 𝒪.O (𝒪.pt (.inl j)) := by
  set z := Y.polynomial_rings_exists_lem_18 (.inl j)
  set f : MvPolynomial M Y.E := ∑ i, MvPolynomial.X i * MvPolynomial.C (Y.artin_galois_exists_lem_16 (p i) 0)
  set g : MvPolynomial M Y.E := ∑ i, MvPolynomial.X i * MvPolynomial.C (-(sumDef_20 P (p i) j • z⁻¹))
  have hz : z ≠ 0 := 𝒪.prop_fld_988 _
  have h_ne_zero_hyp_66 : δ (MvPolynomial.C z) = g * MvPolynomial.C z := by
    rw [hδ, mvpoly_poly_sum_eq_lem_54 (fun i => map_zero _), Finset.sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_assoc, ← map_mul, sum_eq_lem_136]
    congr 2
    simp only [z, core_arithmetic_eq_zero_lem_630, smul_neg, smul_ite, smul_zero, sum_neg_distrib, sum_ite_eq', mem_univ,
      ↓reduceIte, neg_mul, smul_mul_assoc, inv_mul_cancel₀ hz]
  have hfg : f - g = ∑ i, MvPolynomial.X i * MvPolynomial.C (Y.artin_galois_exists_lem_16 (p i) 0 + sumDef_20 P (p i) j • z⁻¹) := by
    simp only [f, g, ← sum_sub_distrib, map_add, map_neg]
    refine sum_congr rfl fun i _ => ?_
    ring
  have hA : IsMvpolyPolyCoeffMemPred6 (𝒪.O (𝒪.pt (.inl j))).toSubring (f - g) := by
    rw [hfg]
    exact sum_mem_of_mvpoly_poly_lem_86 fun i _ => mvpoly_poly_prop_lem_254 i (mvpoly_poly_coeff_eq_lem_10 (hq (p i) j))
  rw [← MvPolynomial.coeff_C_mul, show f = g + (f - g) by ring, (hT (MvPolynomial M Y.E) δ).1, PowerSeries.coeff_mul, mul_sum]
  refine sum_mem_of_mvpoly_poly_lem_86 (A := (𝒪.O (𝒪.pt (.inl j))).toSubring) (fun x _ => ?_) β
  rw [← mul_assoc, (hT (MvPolynomial M Y.E) δ).2.2.1 g (MvPolynomial.C z) x.1 h_ne_zero_hyp_66]
  exact witt_subspace_mem_of_mvpoly_poly_lem (polynomial_rings_prop_of_mvpoly_poly_lem_68 (fun q _ ha => sum_ne_lem_6 Y _ q ha) _
    (polynomial_rings_prop_of_mvpoly_poly_lem_22 Y 𝒪 p hδ _ _ (mvpoly_poly_coeff_eq_lem_10 (𝒪.combinatorics_graph_mem_of_prime_lem_14 _))))
    (coeff_prop_of_mvpoly_poly_lem_50 Y 𝒪 p hδ _ hA _)

theorem mvpoly_poly_exists_of_ideal_prime_lem_4 (hT : LogPrimeAbsStruct) (𝒪 : WittSubspaceNs360 Y) (p : M ↪ ι)
    {δ : Derivation ℚ (MvPolynomial M Y.E) (MvPolynomial M Y.E)}
    (hδ : ∀ g, δ g = mvpolyPolySuppDef_60 (fun i => ⇑(sumDef_252 Y (sumDef_20 P (p i)))) g)
    (hreg : ∀ l n i, Y.artinGaloisDef_366 l n i ∈ 𝒪.O (𝒪.pt (.inr i))) (i : M) :
    ∃ χ : PowerSeries (MvPolynomial M Y.E),
      (∀ m β, (PowerSeries.coeff m χ).coeff β ∈ 𝒪.O (𝒪.pt (.inr (p i)))) ∧
      mvpolyPolyDef_18 δ (∑ l, MvPolynomial.X l * MvPolynomial.C (Y.artin_galois_exists_lem_16 (p l) 0)) =
        matrixLinearDef_1572 (MvPolynomial.X i * MvPolynomial.C (Y.polynomial_rings_exists_lem_18 (.inr (p i)))⁻¹) * χ := by
  classical
  set w := (Y.polynomial_rings_exists_lem_18 (.inr (p i)))⁻¹
  set f : MvPolynomial M Y.E := ∑ l, MvPolynomial.X l * MvPolynomial.C (Y.artin_galois_exists_lem_16 (p l) 0)
  have hr : f - MvPolynomial.X i * MvPolynomial.C w =
      ∑ l, MvPolynomial.X l * MvPolynomial.C (Y.artinGaloisDef_366 (p l) 0 (p i)) := by
    simp only [f, ArtinGaloisDefsNs.artinGaloisDef_366, map_sub, mul_sub, sum_sub_distrib, p.injective.eq_iff, zero_add,
      pow_one, apply_ite MvPolynomial.C, map_zero, mul_ite, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte, w]
  have h0 : δ (MvPolynomial.X i * MvPolynomial.C w) = 0 := by
    rw [hδ]
    refine polynomial_rings_eq_zero_of_mvpoly_poly_lem_108 fun l β => ?_
    rw [mul_comm, MvPolynomial.C_mul_X_eq_monomial, MvPolynomial.coeff_monomial]
    split_ifs
    · rw [sum_eq_lem_136]
      simp [w, polynomial_rings_eq_zero_lem_138]
    · exact map_zero _
  refine ⟨mvpolyPolyDef_18 δ (f - MvPolynomial.X i * MvPolynomial.C w), fun m β => ?_, ?_⟩
  · refine coeff_prop_of_mvpoly_poly_lem_50 Y 𝒪 p hδ _ ?_ m β
    rw [hr]
    exact sum_mem_of_mvpoly_poly_lem_86 fun l _ => mvpoly_poly_prop_lem_254 l (mvpoly_poly_coeff_eq_lem_10 (hreg _ _ _))
  · rw [← (hT (MvPolynomial M Y.E) δ).2.1 _ h0, ← (hT (MvPolynomial M Y.E) δ).1, add_sub_cancel]

end CoreArithmeticNs2430

end PolynomialRingsCoeffsNs

open PolynomialRingsCoeffsNs in
theorem polynomial_rings_eq_lem_3512 : PolynomialRingsCoeffsNs := by
  intro hT hP h_eq_hyp_7050 k K _ _ _ _ 𝓑 ι M _ _ P Y 𝒪 p
  obtain ⟨hreg, hoff, hq, -⟩ := h_eq_hyp_7050 k K 𝓑 ι P Y 𝒪
  obtain ⟨δ, hδ⟩ := (hP Y.E M fun i => sumDef_252 Y (sumDef_20 P (p i))).1
  rw [mvpoly_poly_sum_eq_lem_16 Y p hδ]
  exact ⟨fun m β v hj hi => coeff_prop_of_mvpoly_poly_lem_50 Y 𝒪 p hδ v (mvpoly_poly_sum_prop_lem_4 Y 𝒪 p hreg hoff v hj hi) m β,
    fun m β j => mvpoly_poly_coeff_mem_lem_8 Y hT 𝒪 p hδ hq j m β, mvpoly_poly_exists_of_ideal_prime_lem_4 Y hT 𝒪 p hδ hreg⟩

end Corollaries.Curves
