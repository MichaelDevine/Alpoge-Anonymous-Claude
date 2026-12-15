module
public import Proofs.ArtinGalois.PolynomialRingsNs74PolynomialRingsNs1412

@[expose] public section


noncomputable section
namespace Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs74
open MvPolynomial Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.WittSubspaceNs66
open Fintype (card)

namespace PolynomialRingsNs1924

theorem sum_mem_lem_590 {K : Type} [Field K] [CharZero K] {ι : Type} (u : Finset ι) (g : ι → K)
    (δ : ι → Derivation ℚ K K) (x : K) : (∑ i ∈ u, g i • δ i) x = ∑ i ∈ u, g i * δ i x := by
  classical
  induction u using Finset.induction_on with
  | empty => simp
  | insert a u ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, ih,
      Derivation.smul_apply, smul_eq_mul]

theorem artin_galois_eq_lem_4860 (core_arithmetic_eq_lem_14346 : MatrixLinearNs2526.PolynomialRingsStruct130) (schemes_curves_eq_lem_3492 : MatrixLinearNs2526.PolynomialRingsStruct226)
    {Ω L : Type} [Field Ω] [CharZero Ω] [Field L] [CharZero L] [Algebra Ω L] {ι : Type} (T : ι → L)
    (hT : AlgebraicIndependent Ω T) (κ : IntermediateField ℚ Ω) (hfg : κ.FG) (D : Derivation ℚ κ κ) :
    ∃ D' : Derivation ℚ L L, (∀ x : κ, D' (algebraMap κ L x) = algebraMap κ L (D x)) ∧ ∀ j, D' (T j) = 0 := by
  classical
  have : Algebra.EssFiniteType ℚ κ := IntermediateField.essFiniteType_iff.2 hfg
  obtain ⟨B, hB⟩ := exists_finset_isTranscendenceBasis ℚ κ
  have h_le_hyp_14848 : AlgebraicIndependent κ T := hT.restrictScalars (algebraMap κ Ω).injective
  have hind : AlgebraicIndependent ℚ (Sum.elim T (algebraMap κ L ∘ (Subtype.val : B → κ))) :=
    hB.1.sumElim_comp h_le_hyp_14848
  set f := Sum.elim T (algebraMap κ L ∘ (Subtype.val : B → κ)) with hf
  have hfinj : Function.Injective f := hind.injective
  obtain ⟨U, hU, h_step_hyp_39754⟩ := exists_isTranscendenceBasis_superset hind.to_subtype_range
  have hbot : IsTranscendenceBasis (⊥ : IntermediateField ℚ L) (Subtype.val : U → L) :=
    (Algebra.IsIntegral.isTranscendenceBasis_iff ℚ _).1 h_step_hyp_39754
  obtain ⟨δ, -, hδ⟩ := core_arithmetic_eq_lem_14346 L ⊥ U Subtype.val hbot
  have hfU : ∀ a, f a ∈ U := fun a => hU ⟨a, rfl⟩
  let D' : Derivation ℚ L L := ∑ b : B, algebraMap κ L (D b) • δ ⟨f (Sum.inr b), hfU _⟩
  have hD' : ∀ a, D' (f a) = ∑ b : B, algebraMap κ L (D b) * if Sum.inr b = a then 1 else 0 := by
    intro a
    simp only [D', sum_mem_lem_590]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [show f a = ((⟨f a, hfU a⟩ : U) : L) from rfl, hδ]
    congr 1
    exact if_congr (by rw [Subtype.mk.injEq, hfinj.eq_iff]) rfl rfl
  have hκ : ∀ b : B, D' (algebraMap κ L b) = algebraMap κ L (D b) := by
    intro b
    simpa [hf] using hD' (Sum.inr b)
  refine ⟨D', ?_, fun j => by simpa [hf] using hD' (Sum.inl j)⟩
  let d₁ : Derivation ℚ κ L := Derivation.mk' (D'.toLinearMap ∘ₗ (IsScalarTower.toAlgHom ℚ κ L).toLinearMap)
    (fun a b => by simp [Algebra.smul_def, Derivation.leibniz])
  let d₂ : Derivation ℚ κ L := (Algebra.linearMap κ L).compDer D
  have witt_subspace_eq_zero_lem_174 : d₁ - d₂ = 0 := by
    refine schemes_curves_eq_lem_3492 κ ⊥ L B Subtype.val ((Algebra.IsIntegral.isTranscendenceBasis_iff ℚ _).1 hB) _ (fun x hx => ?_)
      (fun b => ?_)
    · obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 hx
      exact Derivation.map_algebraMap _ q
    · simpa [d₁, d₂, sub_eq_zero] using hκ b
  intro x
  simpa [d₁, d₂, sub_eq_zero] using congrArg (fun d : Derivation ℚ κ L => d x) witt_subspace_eq_zero_lem_174

end PolynomialRingsNs1924

namespace PolynomialRingsNs1924

theorem deriv_eq_of_mvpoly_poly_lem_214 {L ι : Type} [Field L] [CharZero L] [Fintype ι] [DecidableEq ι] (d : Derivation ℚ L L)
    (x : ι → L) (q : MvPolynomial ι ℤ) : d (aeval x q) = ∑ l, aeval x (pderiv l q) * d (x l) := by
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq, Finset.sum_add_distrib, add_mul]
  | mul_X p i hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, hp, pderiv_X, map_add,
      add_mul, Finset.sum_add_distrib, smul_eq_mul, Finset.mul_sum]
    simp [Pi.single_apply, mul_comm, mul_left_comm, mul_assoc]

theorem polynomial_rings_prop_of_mvpoly_poly_lem_430 (h_step_hyp_49996 : PolynomialRingsNs1412) {γ σ L : Type} [Fintype γ] [Fintype σ] [DecidableEq σ]
    [Field L] [CharZero L] {s r : ℕ} (𝒮 : MatrixLinearNs598 γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ)
    (c : γ → L) (t : Fin s → L) (ϑ : L) (z : γ → L) (d : Derivation ℚ L L) (hc : ∀ k, d (c k) = z k)
    (ht : ∀ j, d (t j) = 0) (hreg : 𝒮.Regular2 c t ϑ) (hρ : ∀ i, aeval (𝒮.artinGaloisDef_50 c t ϑ) (ρ i) = 0) :
    𝒮.IsDerivSumEqZeroPred2 ρ c t ϑ z := by
  obtain ⟨hW, hW', hx⟩ := hreg
  have matrix_linear_mem_of_ideal_lem_42 : Sum.elim (d.restrictScalars ℤ ∘ c) (d.restrictScalars ℤ ∘ t) = Sum.elim z 0 := by
    funext k
    cases k with
    | inl k => simp [hc]
    | inr j => simp [ht]
  have hs : ∀ f, d (mvpolyPolyDef_1352 c t ϑ f) = 𝒮.MatrixLinearNs108 c t ϑ (Sum.elim z 0) f := fun f => by
    simpa [matrix_linear_mem_of_ideal_lem_42] using h_step_hyp_49996 γ σ L s r 𝒮 (d.restrictScalars ℤ) c t ϑ f hW hW'
  have h_step_hyp_46074 : ∀ l, d (𝒮.artinGaloisDef_50 c t ϑ l) = 𝒮.artinGaloisDef_50 c t ϑ l * 𝒮.polynomialRingsDef_630 c t ϑ (Sum.elim z 0) l := by
    intro l
    obtain ⟨hA, hB⟩ := div_ne_zero_iff.1 (hx l)
    simp only [MatrixLinearNs598.artinGaloisDef_50, MatrixLinearNs598.polynomialRingsDef_630, Derivation.leibniz_div, hs, smul_eq_mul]
    field_simp
  intro i
  have h := congrArg d (hρ i)
  rw [deriv_eq_of_mvpoly_poly_lem_214, map_zero] at h
  simpa [h_step_hyp_46074] using h

end PolynomialRingsNs1924

namespace PolynomialRingsNs1924
variable {Ω : Type} [Field Ω] {s : ℕ}

def specialise {S : Type} [Field S] [Algebra Ω S] (t : Fin s → S) (ϑ : S) :
    Polynomial (MvPolynomial (Fin s) Ω) →+* S :=
  Polynomial.eval₂RingHom (aeval t).toRingHom ϑ

variable (Ω s) in
abbrev MvpolyPolyStruct56 : Type 1 := ∀ (S : Type) [Field S] [Algebra Ω S], (Fin s → S) → S → S

def CombinatoricsGraphNs942 (u : Polynomial (MvPolynomial (Fin s) Ω)) (e : MvpolyPolyStruct56 Ω s) : Prop :=
  ∃ (n : ℕ) (p : Polynomial (MvPolynomial (Fin s) Ω)), ∀ (S : Type) [Field S] [Algebra Ω S] (t : Fin s → S) (ϑ : S),
    specialise t ϑ u ≠ 0 → specialise t ϑ u ^ n * e S t ϑ = specialise t ϑ p

namespace CombinatoricsGraphNs942
variable {u : Polynomial (MvPolynomial (Fin s) Ω)} {e e' : MvpolyPolyStruct56 Ω s}

theorem specialise (p : Polynomial (MvPolynomial (Fin s) Ω)) :
    CombinatoricsGraphNs942 u fun _ _ _ t ϑ => PolynomialRingsNs1924.specialise t ϑ p :=
  ⟨0, p, fun _ _ _ _ _ _ => by simp⟩

theorem congr (h : CombinatoricsGraphNs942 u e) (h' : ∀ (S : Type) [Field S] [Algebra Ω S] (t : Fin s → S) (ϑ : S),
    PolynomialRingsNs1924.specialise t ϑ u ≠ 0 → e' S t ϑ = e S t ϑ) : CombinatoricsGraphNs942 u e' := by
  obtain ⟨n, p, hp⟩ := h
  exact ⟨n, p, fun S _ _ t ϑ hu => by rw [h' S t ϑ hu, hp S t ϑ hu]⟩

theorem combinatorics_graph_eq_lem_22 (a : ℤ) : CombinatoricsGraphNs942 u fun S _ _ _ _ => (a : S) :=
  (CombinatoricsGraphNs942.specialise (a : Polynomial (MvPolynomial (Fin s) Ω))).congr fun S _ _ t ϑ _ => by simp

theorem add (h : CombinatoricsGraphNs942 u e) (h' : CombinatoricsGraphNs942 u e') : CombinatoricsGraphNs942 u fun S _ _ t ϑ => e S t ϑ + e' S t ϑ := by
  obtain ⟨n, p, hp⟩ := h
  obtain ⟨n', p', hp'⟩ := h'
  refine ⟨n + n', p * u ^ n' + p' * u ^ n, fun S _ _ t ϑ hu => ?_⟩
  rw [map_add, map_mul, map_mul, map_pow, map_pow, ← hp S t ϑ hu, ← hp' S t ϑ hu]
  ring

theorem core_arithmetic_prop_lem_12 (h : CombinatoricsGraphNs942 u e) (h' : CombinatoricsGraphNs942 u e') : CombinatoricsGraphNs942 u fun S _ _ t ϑ => e S t ϑ - e' S t ϑ := by
  obtain ⟨n, p, hp⟩ := h
  obtain ⟨n', p', hp'⟩ := h'
  refine ⟨n + n', p * u ^ n' - p' * u ^ n, fun S _ _ t ϑ hu => ?_⟩
  rw [map_sub, map_mul, map_mul, map_pow, map_pow, ← hp S t ϑ hu, ← hp' S t ϑ hu]
  ring

theorem mul (h : CombinatoricsGraphNs942 u e) (h' : CombinatoricsGraphNs942 u e') : CombinatoricsGraphNs942 u fun S _ _ t ϑ => e S t ϑ * e' S t ϑ := by
  obtain ⟨n, p, hp⟩ := h
  obtain ⟨n', p', hp'⟩ := h'
  refine ⟨n + n', p * p', fun S _ _ t ϑ hu => ?_⟩
  rw [map_mul, ← hp S t ϑ hu, ← hp' S t ϑ hu]
  ring

theorem core_arithmetic_eq_lem_300 (h : CombinatoricsGraphNs942 u e) (v : Polynomial (MvPolynomial (Fin s) Ω)) (hvu : v ∣ u) :
    CombinatoricsGraphNs942 u fun S _ _ t ϑ => e S t ϑ / PolynomialRingsNs1924.specialise t ϑ v := by
  obtain ⟨n, p, hp⟩ := h
  obtain ⟨w, hu⟩ := hvu
  refine ⟨n + 1, p * w, fun S _ _ t ϑ hu' => ?_⟩
  have core_arithmetic_eq_lem_15176 : PolynomialRingsNs1924.specialise t ϑ v ≠ 0 := by
    rw [hu, map_mul] at hu'
    exact left_ne_zero_of_mul hu'
  rw [map_mul, ← hp S t ϑ hu', hu, map_mul]
  field_simp
  ring

theorem core_arithmetic_prop_lem_8 {ι : Type} (F : Finset ι) (e : ι → MvpolyPolyStruct56 Ω s) (h : ∀ i, CombinatoricsGraphNs942 u (e i)) :
    CombinatoricsGraphNs942 u fun S _ _ t ϑ => ∑ i ∈ F, e i S t ϑ := by
  classical
  induction F using Finset.induction_on with
  | empty => simpa using combinatorics_graph_eq_lem_22 (u := u) 0
  | insert a F ha ih => simpa [Finset.sum_insert ha] using (h a).add ih

theorem aeval {ι : Type} (q : MvPolynomial ι ℤ) (x : ι → MvpolyPolyStruct56 Ω s) (h : ∀ l, CombinatoricsGraphNs942 u (x l)) :
    CombinatoricsGraphNs942 u fun S _ _ t ϑ => MvPolynomial.aeval (fun l => x l S t ϑ) q := by
  induction q using MvPolynomial.induction_on with
  | C a => simpa using combinatorics_graph_eq_lem_22 (u := u) a
  | add p q hp hq => simpa using hp.add hq
  | mul_X p l hp => simpa using hp.mul (h l)

end CombinatoricsGraphNs942
end PolynomialRingsNs1924

namespace PolynomialRingsNs1924
variable {γ σ Ω : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] [Field Ω] {s r : ℕ}

def mvpolyPolyMatrixDef_66 (c : γ → Ω) : MvPolynomial (γ ⊕ Fin s) ℤ →+* MvPolynomial (Fin s) Ω :=
  eval₂Hom (Int.castRingHom _) (Sum.elim (fun k => C (c k)) X)

omit [Fintype γ] in
theorem polynomial_rings_eq_of_mvpoly_poly_lem_750 (c : γ → Ω) {S : Type} [Field S] [Algebra Ω S] (t : Fin s → S) (ϑ : S)
    (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    specialise t ϑ (h.map (mvpolyPolyMatrixDef_66 c)) = mvpolyPolyDef_1352 (algebraMap Ω S ∘ c) t ϑ h := by
  simp only [specialise, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_map, mvpolyPolyDef_1352]
  congr 1
  refine MvPolynomial.ringHom_ext (fun a => by simp) (fun k => ?_)
  cases k <;> simp [mvpolyPolyMatrixDef_66, abelianHeightsDef_36]

def mvpolyPolyDerivDef_4 (𝒮 : MatrixLinearNs598 γ s (σ ⊕ Fin r)) (c : γ → Ω) : Polynomial (MvPolynomial (Fin s) Ω) :=
  (Polynomial.derivative 𝒮.W).map (mvpolyPolyMatrixDef_66 c) * ∏ l, ((𝒮.A l).map (mvpolyPolyMatrixDef_66 c) * 𝒮.B.map (mvpolyPolyMatrixDef_66 c))

omit [Fintype γ] [DecidableEq σ] in
theorem polynomial_rings_iff_lem_222 (𝒮 : MatrixLinearNs598 γ s (σ ⊕ Fin r)) (c : γ → Ω) {S : Type} [Field S] [Algebra Ω S] (t : Fin s → S)
    (ϑ : S) : 𝒮.Regular2 (algebraMap Ω S ∘ c) t ϑ ↔
      specialise t ϑ (𝒮.W.map (mvpolyPolyMatrixDef_66 c)) = 0 ∧ specialise t ϑ (mvpolyPolyDerivDef_4 𝒮 c) ≠ 0 := by
  simp [MatrixLinearNs598.Regular2, MatrixLinearNs598.artinGaloisDef_50, mvpolyPolyDerivDef_4, polynomial_rings_eq_of_mvpoly_poly_lem_750, Finset.prod_ne_zero_iff]

def wittMvpolyDef_48 (𝒮 : MatrixLinearNs598 γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (c z : γ → Ω) (i : Fin r) :
    MvpolyPolyStruct56 Ω s := fun S _ _ t ϑ => ∑ l, MvPolynomial.aeval (𝒮.artinGaloisDef_50 (algebraMap Ω S ∘ c) t ϑ) (pderiv l (ρ i)) *
      (𝒮.artinGaloisDef_50 (algebraMap Ω S ∘ c) t ϑ l * 𝒮.polynomialRingsDef_630 (algebraMap Ω S ∘ c) t ϑ (Sum.elim (algebraMap Ω S ∘ z) 0) l)

omit [Fintype γ] [DecidableEq σ] in
theorem polynomial_rings_eq_of_mvpoly_poly_lem_704 (𝒮 : MatrixLinearNs598 γ s (σ ⊕ Fin r)) (c : γ → Ω) (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    CombinatoricsGraphNs942 (mvpolyPolyDerivDef_4 𝒮 c) fun S _ _ t ϑ => mvpolyPolyDef_1352 (algebraMap Ω S ∘ c) t ϑ h :=
  (CombinatoricsGraphNs942.specialise (h.map (mvpolyPolyMatrixDef_66 c))).congr fun _ _ _ t ϑ _ => (polynomial_rings_eq_of_mvpoly_poly_lem_750 c t ϑ h).symm

omit [Fintype γ] [DecidableEq σ] in
theorem polynomial_rings_dvd_lem_32 (𝒮 : MatrixLinearNs598 γ s (σ ⊕ Fin r)) (c : γ → Ω) (l : σ ⊕ Fin r) :
    (𝒮.A l).map (mvpolyPolyMatrixDef_66 c) ∣ mvpolyPolyDerivDef_4 𝒮 c ∧ 𝒮.B.map (mvpolyPolyMatrixDef_66 c) ∣ mvpolyPolyDerivDef_4 𝒮 c := by
  have h := Finset.dvd_prod_of_mem (fun l => (𝒮.A l).map (mvpolyPolyMatrixDef_66 c) * 𝒮.B.map (mvpolyPolyMatrixDef_66 c))
    (Finset.mem_univ l)
  exact ⟨((dvd_mul_right _ _).trans h).trans (dvd_mul_left _ _),
    ((dvd_mul_left _ _).trans h).trans (dvd_mul_left _ _)⟩

omit [Fintype γ] [DecidableEq σ] in
theorem polynomial_rings_eq_lem_4076 (𝒮 : MatrixLinearNs598 γ s (σ ⊕ Fin r)) (c : γ → Ω) (l : σ ⊕ Fin r) :
    CombinatoricsGraphNs942 (mvpolyPolyDerivDef_4 𝒮 c) fun S _ _ t ϑ => 𝒮.artinGaloisDef_50 (algebraMap Ω S ∘ c) t ϑ l :=
  ((polynomial_rings_eq_of_mvpoly_poly_lem_704 𝒮 c (𝒮.A l)).core_arithmetic_eq_lem_300 _ (polynomial_rings_dvd_lem_32 𝒮 c l).2).congr fun _ _ _ t ϑ _ => by
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_750]; rfl

omit [DecidableEq σ] in
theorem polynomial_rings_eq_of_mvpoly_poly_lem_800 (𝒮 : MatrixLinearNs598 γ s (σ ⊕ Fin r)) (c z : γ → Ω) (f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    CombinatoricsGraphNs942 (mvpolyPolyDerivDef_4 𝒮 c) fun S _ _ t ϑ =>
      𝒮.MatrixLinearNs108 (algebraMap Ω S ∘ c) t ϑ (Sum.elim (algebraMap Ω S ∘ z) 0) f := by
  have hz : ∀ k : γ ⊕ Fin s, CombinatoricsGraphNs942 (mvpolyPolyDerivDef_4 𝒮 c) fun S _ _ _ _ => Sum.elim (algebraMap Ω S ∘ z) 0 k := fun k =>
    (CombinatoricsGraphNs942.specialise (Polynomial.C (MvPolynomial.C (Sum.elim z 0 k)))).congr fun _ _ _ t ϑ _ => by
      cases k <;> simp [specialise]
  have hd : ∀ h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ), CombinatoricsGraphNs942 (mvpolyPolyDerivDef_4 𝒮 c) fun S _ _ t ϑ =>
      ∑ k : γ ⊕ Fin s, Sum.elim (algebraMap Ω S ∘ z) 0 k *
        mvpolyPolyDef_1352 (algebraMap Ω S ∘ c) t ϑ (h.sum fun n b => Polynomial.monomial n (pderiv k b)) := fun h =>
    CombinatoricsGraphNs942.core_arithmetic_prop_lem_8 _ _ fun k => (hz k).mul (polynomial_rings_eq_of_mvpoly_poly_lem_704 𝒮 c _)
  have hW' := (dvd_mul_right ((Polynomial.derivative 𝒮.W).map (mvpolyPolyMatrixDef_66 c)) _ : _ ∣ mvpolyPolyDerivDef_4 𝒮 c)
  refine ((hd f).core_arithmetic_prop_lem_12 (((polynomial_rings_eq_of_mvpoly_poly_lem_704 𝒮 c (Polynomial.derivative f)).mul (hd 𝒮.W)).core_arithmetic_eq_lem_300 _ hW')).congr
    fun _ _ _ t ϑ _ => ?_
  simp only [MatrixLinearNs598.MatrixLinearNs108, polynomial_rings_eq_of_mvpoly_poly_lem_750]

omit [DecidableEq σ] in
theorem polynomial_rings_eq_lem_7386 (𝒮 : MatrixLinearNs598 γ s (σ ⊕ Fin r)) (c z : γ → Ω) (l : σ ⊕ Fin r) :
    CombinatoricsGraphNs942 (mvpolyPolyDerivDef_4 𝒮 c) fun S _ _ t ϑ =>
      𝒮.polynomialRingsDef_630 (algebraMap Ω S ∘ c) t ϑ (Sum.elim (algebraMap Ω S ∘ z) 0) l :=
  (((polynomial_rings_eq_of_mvpoly_poly_lem_800 𝒮 c z (𝒮.A l)).core_arithmetic_eq_lem_300 _ (polynomial_rings_dvd_lem_32 𝒮 c l).1).core_arithmetic_prop_lem_12
    ((polynomial_rings_eq_of_mvpoly_poly_lem_800 𝒮 c z 𝒮.B).core_arithmetic_eq_lem_300 _ (polynomial_rings_dvd_lem_32 𝒮 c l).2)).congr fun _ _ _ t ϑ _ => by
      simp only [MatrixLinearNs598.polynomialRingsDef_630, polynomial_rings_eq_of_mvpoly_poly_lem_750]

omit [DecidableEq σ] in
theorem polynomial_rings_prop_of_mvpoly_poly_lem_500 (𝒮 : MatrixLinearNs598 γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (c z : γ → Ω)
    (i : Fin r) : CombinatoricsGraphNs942 (mvpolyPolyDerivDef_4 𝒮 c) (wittMvpolyDef_48 𝒮 ρ c z i) :=
  CombinatoricsGraphNs942.core_arithmetic_prop_lem_8 _ _ fun l => (CombinatoricsGraphNs942.aeval _ _ (polynomial_rings_eq_lem_4076 𝒮 c)).mul
    ((polynomial_rings_eq_lem_4076 𝒮 c l).mul (polynomial_rings_eq_lem_7386 𝒮 c z l))

end PolynomialRingsNs1924

namespace PolynomialRingsNs1924

theorem mvpoly_poly_eq_lem_1008 {Ω : Type} [Field Ω] {s : ℕ} (ϑ : AlgebraicClosure (FractionRing (MvPolynomial (Fin s) Ω)))
    (p : Polynomial (MvPolynomial (Fin s) Ω)) :
    specialise (fun j => algebraMap (MvPolynomial (Fin s) Ω) _ (X j)) ϑ p = Polynomial.aeval ϑ p := by
  rw [Polynomial.aeval_def, specialise, Polynomial.coe_eval₂RingHom]
  congr 1
  exact congrArg AlgHom.toRingHom
    (MvPolynomial.aeval_unique (IsScalarTower.toAlgHom Ω (MvPolynomial (Fin s) Ω) _)).symm

theorem mvpoly_poly_eq_lem_1740 (Ω : Type) [Field Ω] (s : ℕ) : AlgebraicIndependent Ω
    fun j : Fin s => algebraMap (MvPolynomial (Fin s) Ω) (AlgebraicClosure (FractionRing (MvPolynomial (Fin s) Ω)))
      (X j) := by
  have hinj : Function.Injective (algebraMap (MvPolynomial (Fin s) Ω)
      (AlgebraicClosure (FractionRing (MvPolynomial (Fin s) Ω)))) := by
    rw [IsScalarTower.algebraMap_eq (MvPolynomial (Fin s) Ω) (FractionRing (MvPolynomial (Fin s) Ω)), RingHom.coe_comp]
    exact (algebraMap (FractionRing (MvPolynomial (Fin s) Ω))
      (AlgebraicClosure (FractionRing (MvPolynomial (Fin s) Ω)))).injective.comp (IsFractionRing.injective _ _)
  exact (MvPolynomial.algebraicIndependent_X (Fin s) Ω).map'
    (f := IsScalarTower.toAlgHom Ω (MvPolynomial (Fin s) Ω) (AlgebraicClosure (FractionRing (MvPolynomial (Fin s) Ω))))
    hinj

end PolynomialRingsNs1924

open PolynomialRingsNs1924 in
theorem polynomial_rings_eq_lem_2304 : IsArtinGaloisEqPred1314 := by
  intro core_arithmetic_eq_lem_14346 schemes_curves_eq_lem_3492 h_step_hyp_49996 hroots γ σ Ω _ _ _ _ _ _ s r 𝒮 ρ e c κ hc D hfg hvalid S' _ _ t ϑ hreg i
  let z : γ → Ω := fun k => (D ⟨c k, hc k⟩ : Ω)
  obtain ⟨n, p, hp⟩ := polynomial_rings_prop_of_mvpoly_poly_lem_500 𝒮 ρ c z i
  let L := AlgebraicClosure (FractionRing (MvPolynomial (Fin s) Ω))
  let T : Fin s → L := fun j => algebraMap (MvPolynomial (Fin s) Ω) L (X j)
  obtain ⟨d, h_le_hyp_12952, h_step_hyp_60940⟩ := artin_galois_eq_lem_4860 core_arithmetic_eq_lem_14346 schemes_curves_eq_lem_3492 T (mvpoly_poly_eq_lem_1740 Ω s) κ hfg D
  have hgen : ∀ h_step_hyp_49074 : L, Polynomial.aeval h_step_hyp_49074 (𝒮.W.map (mvpolyPolyMatrixDef_66 c)) = 0 →
      Polynomial.aeval h_step_hyp_49074 (p * mvpolyPolyDerivDef_4 𝒮 c) = 0 := by
    intro h_step_hyp_49074 hW
    rw [← mvpoly_poly_eq_lem_1008] at hW ⊢
    by_cases hu : specialise T h_step_hyp_49074 (mvpolyPolyDerivDef_4 𝒮 c) = 0
    · rw [map_mul, hu, mul_zero]
    have h_step_hyp_34394 := (polynomial_rings_iff_lem_222 𝒮 c T h_step_hyp_49074).2 ⟨hW, hu⟩
    have htan := polynomial_rings_prop_of_mvpoly_poly_lem_430 h_step_hyp_49996 𝒮 ρ (algebraMap Ω L ∘ c) T h_step_hyp_49074 (algebraMap Ω L ∘ z) d
      (fun k => by
        simpa [IsScalarTower.algebraMap_apply κ Ω L] using h_le_hyp_12952 ⟨c k, hc k⟩)
      h_step_hyp_60940 h_step_hyp_34394 (hvalid L T h_step_hyp_49074 h_step_hyp_34394).1 i
    have h := hp L T h_step_hyp_49074 hu
    rw [show wittMvpolyDef_48 𝒮 ρ c z i L T h_step_hyp_49074 = 0 from htan, mul_zero] at h
    rw [map_mul, ← h, zero_mul]
  obtain ⟨hW, hu⟩ := (polynomial_rings_iff_lem_222 𝒮 c t ϑ).1 hreg
  have hP := hroots Ω s _ _ (𝒮.monic.map _) hgen S' t ϑ hW
  have hp0 : specialise t ϑ p = 0 := by
    have : specialise t ϑ (p * mvpolyPolyDerivDef_4 𝒮 c) = 0 := hP
    simpa [hu] using this
  have h := hp S' t ϑ hu
  rw [hp0] at h
  exact (mul_eq_zero.1 h).resolve_left (pow_ne_zero _ hu)

end Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs74
