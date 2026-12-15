module
public import Proofs.PolynomialRings.WittSubspaceNs66MatrixLinearNs598
public import Proofs.PolynomialRings.PolynomialRingsNs1806Sized2

@[expose] public section

noncomputable section
namespace Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs74.PolynomialRingsLinearNs
open Polynomial Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.WittSubspaceNs66 Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs74.PolynomialRingsNs1806
open Arithmetic2.AbelianHeightsNs198.ExplicitInequalities.Sized2 (IsMvpolyPolySuppLePred22 supp_subset_lem_44)

section Linear
variable {γ σ S : Type} [Fintype γ] [Field S] {s r : ℕ}
  (𝒮 : MatrixLinearNs598 γ s (σ ⊕ Fin r)) (c : γ → S) (t : Fin s → S) (ϑ : S)

def mvpolyPolyDerivDef_12 (z : γ ⊕ Fin s → S) (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) : S :=
  ∑ k, z k * mvpolyPolyDef_1352 c t ϑ (h.sum fun n b => Polynomial.monomial n (MvPolynomial.pderiv k b))

theorem deriv_eq_of_mvpoly_poly_lem_192 (z : γ ⊕ Fin s → S) (f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    𝒮.MatrixLinearNs108 c t ϑ z f = mvpolyPolyDerivDef_12 c t ϑ z f -
      mvpolyPolyDef_1352 c t ϑ (derivative f) * mvpolyPolyDerivDef_12 c t ϑ z 𝒮.W / mvpolyPolyDef_1352 c t ϑ (derivative 𝒮.W) := rfl

theorem polynomial_rings_eq_of_mvpoly_poly_lem_90 (z z' : γ ⊕ Fin s → S) (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    mvpolyPolyDerivDef_12 c t ϑ (z + z') h = mvpolyPolyDerivDef_12 c t ϑ z h + mvpolyPolyDerivDef_12 c t ϑ z' h := by
  simp only [mvpolyPolyDerivDef_12, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem polynomial_rings_eq_of_mvpoly_poly_lem_838 (a : S) (z : γ ⊕ Fin s → S) (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    mvpolyPolyDerivDef_12 c t ϑ (a • z) h = a * mvpolyPolyDerivDef_12 c t ϑ z h := by
  simp only [mvpolyPolyDerivDef_12, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

theorem polynomial_rings_eq_zero_of_mvpoly_poly_lem_158 (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) : mvpolyPolyDerivDef_12 c t ϑ 0 h = 0 := by
  simp [mvpolyPolyDerivDef_12]

theorem polynomial_rings_eq_lem_868 (z z' : γ ⊕ Fin s → S) (l : σ ⊕ Fin r) :
    𝒮.polynomialRingsDef_630 c t ϑ (z + z') l = 𝒮.polynomialRingsDef_630 c t ϑ z l + 𝒮.polynomialRingsDef_630 c t ϑ z' l := by
  simp only [MatrixLinearNs598.polynomialRingsDef_630, deriv_eq_of_mvpoly_poly_lem_192, polynomial_rings_eq_of_mvpoly_poly_lem_90]
  ring

theorem polynomial_rings_eq_lem_3566 (a : S) (z : γ ⊕ Fin s → S) (l : σ ⊕ Fin r) :
    𝒮.polynomialRingsDef_630 c t ϑ (a • z) l = a * 𝒮.polynomialRingsDef_630 c t ϑ z l := by
  simp only [MatrixLinearNs598.polynomialRingsDef_630, deriv_eq_of_mvpoly_poly_lem_192, polynomial_rings_eq_of_mvpoly_poly_lem_838]
  ring

theorem sum_eq_zero_lem_120 (l : σ ⊕ Fin r) : 𝒮.polynomialRingsDef_630 c t ϑ 0 l = 0 := by
  simp [MatrixLinearNs598.polynomialRingsDef_630, deriv_eq_of_mvpoly_poly_lem_192, polynomial_rings_eq_zero_of_mvpoly_poly_lem_158]

theorem sum_eq_lem_660 {β : Type} (u : Finset β) (a : β → S) (z : β → γ ⊕ Fin s → S) (l : σ ⊕ Fin r) :
    𝒮.polynomialRingsDef_630 c t ϑ (∑ b ∈ u, a b • z b) l = ∑ b ∈ u, a b * 𝒮.polynomialRingsDef_630 c t ϑ (z b) l := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using sum_eq_zero_lem_120 𝒮 c t ϑ l
  | insert b u hb ih => rw [Finset.sum_insert hb, Finset.sum_insert hb, polynomial_rings_eq_lem_868, polynomial_rings_eq_lem_3566, ih]

theorem sum_eq_lem_2286 (z : γ → S) (y : Fin s → S) (l : σ ⊕ Fin r) :
    𝒮.polynomialRingsDef_630 c t ϑ (Sum.elim z y) l = 𝒮.polynomialRingsDef_630 c t ϑ (Sum.elim z 0) l +
      ∑ j, y j * 𝒮.polynomialRingsDef_630 c t ϑ (Sum.elim 0 (Pi.single j 1)) l := by
  have h : Sum.elim z y = Sum.elim z 0 + ∑ j ∈ Finset.univ, y j • Sum.elim (0 : γ → S) (Pi.single j 1) := by
    funext k
    cases k with
    | inl k => simp [Finset.sum_apply]
    | inr k => simp [Finset.sum_apply, Pi.single_apply]
  rw [h, polynomial_rings_eq_lem_868, sum_eq_lem_660]

theorem sum_eq_lem_1832 {β : Type} [Fintype β] (y' : β → S) (z : β → γ → S) (l : σ ⊕ Fin r) :
    𝒮.polynomialRingsDef_630 c t ϑ (Sum.elim (∑ b, y' b • z b) 0) l = ∑ b, y' b * 𝒮.polynomialRingsDef_630 c t ϑ (Sum.elim (z b) 0) l := by
  have h : Sum.elim (∑ b, y' b • z b) (0 : Fin s → S) = ∑ b ∈ Finset.univ, y' b • Sum.elim (z b) 0 := by
    funext k
    cases k with
    | inl k => simp [Finset.sum_apply]
    | inr k => simp [Finset.sum_apply]
  rw [h, sum_eq_lem_660]

end Linear

section ArtinGaloisNs1996
variable {γ σ π : Type} [Fintype γ] {s r : ℕ} (𝒮 : MatrixLinearNs598 γ s (σ ⊕ Fin r)) (emb : γ → π)

def lift (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) : Polynomial (MvPolynomial (π ⊕ Fin s) ℤ) :=
  h.map (MvPolynomial.rename (Sum.map emb id)).toRingHom

def mvpolyPolyMvpolyDef_254 (Z : γ ⊕ Fin s → MvPolynomial (π ⊕ Fin s) ℤ) (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    Polynomial (MvPolynomial (π ⊕ Fin s) ℤ) :=
  ∑ k, C (Z k) * lift emb (h.sum fun n b => Polynomial.monomial n (MvPolynomial.pderiv k b))

def mvpolyPolyMvpolyDef_386 (Z : γ ⊕ Fin s → MvPolynomial (π ⊕ Fin s) ℤ) (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    Polynomial (MvPolynomial (π ⊕ Fin s) ℤ) :=
  mvpolyPolyMvpolyDef_254 emb Z h * lift emb (derivative 𝒮.W) - lift emb (derivative h) * mvpolyPolyMvpolyDef_254 emb Z 𝒮.W

def mvpolyPolyMvpolyDef_30 (Z : γ ⊕ Fin s → MvPolynomial (π ⊕ Fin s) ℤ) (l : σ ⊕ Fin r) : Polynomial (MvPolynomial (π ⊕ Fin s) ℤ) :=
  mvpolyPolyMvpolyDef_386 𝒮 emb Z (𝒮.A l) * lift emb 𝒮.B - mvpolyPolyMvpolyDef_386 𝒮 emb Z 𝒮.B * lift emb (𝒮.A l)

variable {K : Type} [Field K] (p : π → K) (t : Fin s → K) (θ : K)

omit [Fintype γ] in
theorem polynomial_rings_eq_of_mvpoly_poly_lem_1118 (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    mvpolyPolyDef_1352 p t θ (lift emb h) = mvpolyPolyDef_1352 (p ∘ emb) t θ h := by
  unfold mvpolyPolyDef_1352 lift
  rw [eval₂_map]
  congr 1
  refine MvPolynomial.ringHom_ext (fun n => ?_) (fun i => ?_)
  · simp [abelianHeightsDef_36]
  · cases i <;> simp [abelianHeightsDef_36]

theorem polynomial_rings_eq_of_mvpoly_poly_lem_396 (Z : γ ⊕ Fin s → MvPolynomial (π ⊕ Fin s) ℤ) (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    mvpolyPolyDef_1352 p t θ (mvpolyPolyMvpolyDef_254 emb Z h) = mvpolyPolyDerivDef_12 (p ∘ emb) t θ (fun k => abelianHeightsDef_36 p t (Z k)) h := by
  unfold mvpolyPolyMvpolyDef_254 mvpolyPolyDerivDef_12
  rw [show mvpolyPolyDef_1352 p t θ = fun a => a.eval₂ (abelianHeightsDef_36 p t) θ from rfl]
  simp only [eval₂_finsetSum, eval₂_mul, eval₂_C]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← polynomial_rings_eq_of_mvpoly_poly_lem_1118 emb p t θ]
  rfl

theorem deriv_eq_of_mvpoly_poly_lem_140 (Z : γ ⊕ Fin s → MvPolynomial (π ⊕ Fin s) ℤ) (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ))
    (hW : mvpolyPolyDef_1352 (p ∘ emb) t θ (derivative 𝒮.W) ≠ 0) :
    mvpolyPolyDef_1352 p t θ (mvpolyPolyMvpolyDef_386 𝒮 emb Z h) =
      𝒮.MatrixLinearNs108 (p ∘ emb) t θ (fun k => abelianHeightsDef_36 p t (Z k)) h * mvpolyPolyDef_1352 (p ∘ emb) t θ (derivative 𝒮.W) := by
  have e : ∀ a b : Polynomial (MvPolynomial (π ⊕ Fin s) ℤ), mvpolyPolyDef_1352 p t θ (a * b) = mvpolyPolyDef_1352 p t θ a * mvpolyPolyDef_1352 p t θ b :=
    fun a b => eval₂_mul _ _
  have e' : ∀ a b : Polynomial (MvPolynomial (π ⊕ Fin s) ℤ), mvpolyPolyDef_1352 p t θ (a - b) = mvpolyPolyDef_1352 p t θ a - mvpolyPolyDef_1352 p t θ b :=
    fun a b => eval₂_sub _
  rw [mvpolyPolyMvpolyDef_386, e', e, e, polynomial_rings_eq_of_mvpoly_poly_lem_396, polynomial_rings_eq_of_mvpoly_poly_lem_396, polynomial_rings_eq_of_mvpoly_poly_lem_1118, polynomial_rings_eq_of_mvpoly_poly_lem_1118, deriv_eq_of_mvpoly_poly_lem_192]
  field_simp

theorem deriv_eq_of_mvpoly_poly_lem_224 (Z : γ ⊕ Fin s → MvPolynomial (π ⊕ Fin s) ℤ) (l : σ ⊕ Fin r)
    (hW : mvpolyPolyDef_1352 (p ∘ emb) t θ (derivative 𝒮.W) ≠ 0) (hA : mvpolyPolyDef_1352 (p ∘ emb) t θ (𝒮.A l) ≠ 0)
    (hB : mvpolyPolyDef_1352 (p ∘ emb) t θ 𝒮.B ≠ 0) :
    mvpolyPolyDef_1352 p t θ (mvpolyPolyMvpolyDef_30 𝒮 emb Z l) = 𝒮.polynomialRingsDef_630 (p ∘ emb) t θ (fun k => abelianHeightsDef_36 p t (Z k)) l *
      (mvpolyPolyDef_1352 (p ∘ emb) t θ (derivative 𝒮.W) * mvpolyPolyDef_1352 (p ∘ emb) t θ (𝒮.A l) * mvpolyPolyDef_1352 (p ∘ emb) t θ 𝒮.B) := by
  have e : ∀ a b : Polynomial (MvPolynomial (π ⊕ Fin s) ℤ), mvpolyPolyDef_1352 p t θ (a * b) = mvpolyPolyDef_1352 p t θ a * mvpolyPolyDef_1352 p t θ b :=
    fun a b => eval₂_mul _ _
  have e' : ∀ a b : Polynomial (MvPolynomial (π ⊕ Fin s) ℤ), mvpolyPolyDef_1352 p t θ (a - b) = mvpolyPolyDef_1352 p t θ a - mvpolyPolyDef_1352 p t θ b :=
    fun a b => eval₂_sub _
  rw [mvpolyPolyMvpolyDef_30, e', e, e, deriv_eq_of_mvpoly_poly_lem_140 𝒮 emb p t θ Z _ hW, deriv_eq_of_mvpoly_poly_lem_140 𝒮 emb p t θ Z _ hW,
    polynomial_rings_eq_of_mvpoly_poly_lem_1118, polynomial_rings_eq_of_mvpoly_poly_lem_1118, MatrixLinearNs598.polynomialRingsDef_630]
  field_simp

end ArtinGaloisNs1996

section ConvexMeasureNs2232

theorem polynomial_rings_prop_of_mvpoly_poly_lem_1018 {α β : Type} {f : α → β} (hf : Function.Injective f) {b : ℕ}
    {P : MvPolynomial α ℤ} (hP : Bounded2 b P) : Bounded2 b (MvPolynomial.rename f P) := by
  classical
  refine ⟨(MvPolynomial.totalDegree_rename_le f P).trans hP.1, ?_⟩
  rw [MvPolynomial.support_rename_of_injective hf,
    Finset.sum_image fun a _ b _ h => Finsupp.mapDomain_injective hf h]
  simp_rw [MvPolynomial.coeff_rename_mapDomain f hf]
  exact hP.2

private theorem sum_le_of_mvpoly_poly_lem_34 {α ι : Type} (u : Finset ι) (f : ι → MvPolynomial α ℤ) :
    IsMvpolyPolySuppLePred22 (∑ i ∈ u, f i) ≤ ∑ i ∈ u, IsMvpolyPolySuppLePred22 (f i) := by
  classical
  induction u using Finset.induction_on with
  | empty => simp [IsMvpolyPolySuppLePred22]
  | insert a u ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (supp_subset_lem_44 _ _).trans (Nat.add_le_add_left ih _)

private theorem abs_le_lem_2406 {α : Type} (m : α →₀ ℕ) (x : ℤ) :
    IsMvpolyPolySuppLePred22 (MvPolynomial.monomial m x) ≤ x.natAbs := by
  classical
  unfold IsMvpolyPolySuppLePred22
  rw [MvPolynomial.support_monomial]
  split_ifs with hx
  · simp
  · simp

private theorem polynomial_rings_eq_zero_lem_248 {α : Type} (m : α →₀ ℕ) (k : α) : m k ≤ m.sum fun _ e => e := by
  by_cases hk : k ∈ m.support
  · exact Finset.single_le_sum (f := fun i => m i) (fun i _ => Nat.zero_le _) hk
  · rw [Finsupp.notMem_support_iff.mp hk]
    exact Nat.zero_le _

theorem deriv_prop_of_mvpoly_poly_lem_30 {α : Type} {b : ℕ} {P : MvPolynomial α ℤ} (hP : Bounded2 b P) (k : α) :
    Bounded2 (2 * b) (MvPolynomial.pderiv k P) := by
  classical
  have hsplit : MvPolynomial.pderiv k P = ∑ m ∈ P.support,
      MvPolynomial.monomial (m - Finsupp.single k 1) (P.coeff m * (m k : ℤ)) := by
    conv_lhs => rw [← P.support_sum_monomial_coeff]
    rw [map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [MvPolynomial.pderiv_monomial]
  rw [hsplit]
  refine ⟨?_, ?_⟩
  · refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
    refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
    have h1 : (m - Finsupp.single k 1).degree ≤ m.degree := Finsupp.degree_mono tsub_le_self
    have h2 := MvPolynomial.le_totalDegree hm
    have h3 : (m.sum fun _ e => e) = m.degree := rfl
    have h4 : ((m - Finsupp.single k 1).sum fun _ => id) = (m - Finsupp.single k 1).degree := rfl
    have := hP.1
    omega
  · show IsMvpolyPolySuppLePred22 _ ≤ _
    have hP2 : IsMvpolyPolySuppLePred22 P ≤ 2 ^ b := hP.2
    have hb : b ≤ 2 ^ b := (Nat.lt_two_pow_self).le
    calc IsMvpolyPolySuppLePred22 (∑ m ∈ P.support, MvPolynomial.monomial (m - Finsupp.single k 1) (P.coeff m * (m k : ℤ)))
        ≤ ∑ m ∈ P.support, (P.coeff m).natAbs * b := by
          refine (sum_le_of_mvpoly_poly_lem_34 _ _).trans (Finset.sum_le_sum fun m hm => ?_)
          refine (abs_le_lem_2406 _ _).trans ?_
          rw [Int.natAbs_mul, Int.natAbs_natCast]
          refine Nat.mul_le_mul_left _ ?_
          exact (polynomial_rings_eq_zero_lem_248 m k).trans ((MvPolynomial.le_totalDegree hm).trans hP.1)
      _ = IsMvpolyPolySuppLePred22 P * b := by rw [IsMvpolyPolySuppLePred22, Finset.sum_mul]
      _ ≤ 2 ^ b * 2 ^ b := Nat.mul_le_mul hP2 hb
      _ = 2 ^ (2 * b) := by rw [← pow_add, two_mul]

theorem mvpoly_poly_deriv_eq_lem_214 {α : Type} (h : Polynomial (MvPolynomial α ℤ)) (k : α) (j : ℕ) :
    (h.sum fun n b => Polynomial.monomial n (MvPolynomial.pderiv k b)).coeff j =
      MvPolynomial.pderiv k (h.coeff j) := by
  classical
  rw [Polynomial.sum_def, finsetSum_coeff]
  simp only [coeff_monomial, Finset.sum_ite_eq', Polynomial.mem_support_iff]
  split_ifs with hj <;> simp_all

theorem mvpoly_poly_deriv_eq_lem_276 {α : Type} {d b : ℕ} {h : Polynomial (MvPolynomial α ℤ)} (hh : Sized2 d b h) (k : α) :
    Sized2 d (2 * b) (h.sum fun n b => Polynomial.monomial n (MvPolynomial.pderiv k b)) := by
  refine ⟨?_, fun j => by rw [mvpoly_poly_deriv_eq_lem_214]; exact deriv_prop_of_mvpoly_poly_lem_30 (hh.2 j) k⟩
  refine (natDegree_le_iff_coeff_eq_zero).2 fun j hj => ?_
  rw [mvpoly_poly_deriv_eq_lem_214, coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hh.1 hj), map_zero]

variable {γ σ π : Type} [Fintype γ] {s r : ℕ} (𝒮 : MatrixLinearNs598 γ s (σ ⊕ Fin r)) {emb : γ → π}

omit [Fintype γ] in
theorem polynomial_rings_prop_of_mvpoly_poly_lem_876 (h_eq_hyp_2418 : Function.Injective emb) {d b : ℕ} {h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)}
    (hh : Sized2 d b h) : Sized2 d b (lift (s := s) emb h) :=
  ⟨(natDegree_map_le).trans hh.1, fun j => by
    rw [lift, coeff_map]
    exact polynomial_rings_prop_of_mvpoly_poly_lem_1018 (h_eq_hyp_2418.sumMap Function.injective_id) (hh.2 j)⟩

theorem card_prop_of_mvpoly_poly_lem_6 (h_eq_hyp_2418 : Function.Injective emb) {g d : ℕ} {Z : γ ⊕ Fin s → MvPolynomial (π ⊕ Fin s) ℤ}
    (IsConvexMeasureExistsPred82 : ∀ k, Bounded2 g (Z k)) {h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)} (hh : Sized2 d g h) :
    Sized2 d (3 * g + 1 + (Fintype.card γ + s)) (mvpolyPolyMvpolyDef_254 emb Z h) := by
  have h_abs_hyp_36 : ∀ k ∈ (Finset.univ : Finset (γ ⊕ Fin s)), Sized2 d (3 * g + 1)
      (C (Z k) * lift emb (h.sum fun n b => Polynomial.monomial n (MvPolynomial.pderiv k b))) := by
    intro k _
    exact polynomial_rings_prop_lem_1226 (polynomial_rings_prop_of_mvpoly_poly_lem_874 (poly_prop_of_mvpoly_lem_16 (IsConvexMeasureExistsPred82 k)) (polynomial_rings_prop_of_mvpoly_poly_lem_876 h_eq_hyp_2418 (mvpoly_poly_deriv_eq_lem_276 hh k))) (by omega) (by omega)
  have := card_sum_mem_of_mvpoly_poly_lem_2 _ _ h_abs_hyp_36
  rwa [Finset.card_univ, Fintype.card_sum, Fintype.card_fin] at this

theorem card_prop_of_mvpoly_poly_lem_4 (h_eq_hyp_2418 : Function.Injective emb) {g : ℕ} {Z : γ ⊕ Fin s → MvPolynomial (π ⊕ Fin s) ℤ}
    (IsConvexMeasureExistsPred82 : ∀ k, Bounded2 g (Z k)) (hW : Sized2 g g 𝒮.W) (hB : Sized2 g g 𝒮.B) (l : σ ⊕ Fin r)
    (hA : Sized2 g g (𝒮.A l)) : Sized2 (3 * g) (9 * g + 5 + (Fintype.card γ + s)) (mvpolyPolyMvpolyDef_30 𝒮 emb Z l) := by
  have hS : ∀ h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ), Sized2 g g h →
      Sized2 (2 * g) (6 * g + 3 + (Fintype.card γ + s)) (mvpolyPolyMvpolyDef_386 𝒮 emb Z h) := by
    intro h hh
    have h1 := polynomial_rings_prop_of_mvpoly_poly_lem_874 (card_prop_of_mvpoly_poly_lem_6 h_eq_hyp_2418 IsConvexMeasureExistsPred82 hh) (polynomial_rings_prop_of_mvpoly_poly_lem_876 h_eq_hyp_2418 (deriv_prop_of_mvpoly_poly_lem_20 hW))
    have h2 := polynomial_rings_prop_of_mvpoly_poly_lem_874 (polynomial_rings_prop_of_mvpoly_poly_lem_876 h_eq_hyp_2418 (deriv_prop_of_mvpoly_poly_lem_20 hh)) (card_prop_of_mvpoly_poly_lem_6 h_eq_hyp_2418 IsConvexMeasureExistsPred82 hW)
    have h_eq_hyp_8490 : Sized2 (2 * g) (6 * g + 2 + (Fintype.card γ + s)) _ := polynomial_rings_prop_lem_1226 h1 (by omega) (by omega)
    have h2' : Sized2 (2 * g) (6 * g + 2 + (Fintype.card γ + s)) _ := polynomial_rings_prop_lem_1226 h2 (by omega) (by omega)
    exact polynomial_rings_prop_lem_1226 (polynomial_rings_prop_of_mvpoly_poly_lem_156 h_eq_hyp_8490 h2') le_rfl (by omega)
  have h1 := polynomial_rings_prop_of_mvpoly_poly_lem_874 (hS _ hA) (polynomial_rings_prop_of_mvpoly_poly_lem_876 h_eq_hyp_2418 hB)
  have h2 := polynomial_rings_prop_of_mvpoly_poly_lem_874 (hS _ hB) (polynomial_rings_prop_of_mvpoly_poly_lem_876 h_eq_hyp_2418 hA)
  have h_eq_hyp_8490 : Sized2 (3 * g) (9 * g + 4 + (Fintype.card γ + s)) _ := polynomial_rings_prop_lem_1226 h1 (by omega) (by omega)
  have h2' : Sized2 (3 * g) (9 * g + 4 + (Fintype.card γ + s)) _ := polynomial_rings_prop_lem_1226 h2 (by omega) (by omega)
  exact polynomial_rings_prop_lem_1226 (polynomial_rings_prop_of_mvpoly_poly_lem_156 h_eq_hyp_8490 h2') le_rfl (by omega)

end ConvexMeasureNs2232

end Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs74.PolynomialRingsLinearNs
