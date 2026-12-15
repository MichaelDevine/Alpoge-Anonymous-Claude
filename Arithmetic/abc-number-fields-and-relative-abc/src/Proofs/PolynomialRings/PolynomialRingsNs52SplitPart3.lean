import Proofs.PolynomialRings.PolynomialRingsNs52LawsMvpolyPolyEq
import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySuppPart7

section

noncomputable section
namespace Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs52
open MvPolynomial Arithmetic2.V.EffectiveForm Arithmetic2.V.EffectiveForm.CombinatoricsGraphNs518
open Fintype (card)

namespace PolynomialRingsNs906

variable {τ Ψ : Type}

def split (P : MvPolynomial (τ ⊕ Ψ) ℤ) : MvPolynomial Ψ (MvPolynomial τ ℤ) :=
  sumAlgEquiv ℤ Ψ τ (rename Sum.swap P)

def IsMvpolyPolySuppNeZeroPred [Fintype Ψ] (g : ℕ) (num den : Ψ → MvPolynomial τ ℤ) (P : MvPolynomial (τ ⊕ Ψ) ℤ) :
    MvPolynomial τ ℤ :=
  ∑ β ∈ (split P).support, (split P).coeff β * ∏ f, num f ^ β f * den f ^ (g - β f)

theorem mvpoly_poly_eq_lem_1472 {K : Type} [CommRing K] (w : τ → K) (q : Ψ → K) (P : MvPolynomial (τ ⊕ Ψ) ℤ) :
    eval₂ (aeval w : MvPolynomial τ ℤ →ₐ[ℤ] K).toRingHom q (split P) = aeval (Sum.elim w q) P := by
  have key : (eval₂Hom (aeval w : MvPolynomial τ ℤ →ₐ[ℤ] K).toRingHom q).comp
      ((sumAlgEquiv ℤ Ψ τ).toRingHom.comp (rename Sum.swap).toRingHom) =
      (aeval (Sum.elim w q) : MvPolynomial (τ ⊕ Ψ) ℤ →ₐ[ℤ] K).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) ?_
    · simp
    · rintro (t | f) <;> simp [sumAlgEquiv_X_inl, sumAlgEquiv_X_inr]
  exact RingHom.congr_fun key P

theorem core_arithmetic_le_lem_6780 {P : MvPolynomial (τ ⊕ Ψ) ℤ} {β : Ψ →₀ ℕ} (hβ : β ∈ (split P).support) (f : Ψ) :
    β f ≤ P.totalDegree := by
  obtain ⟨γ, hγ⟩ := MvPolynomial.ne_zero_iff.mp (mem_support_iff.mp hβ)
  rw [split, coeff_eq_of_mvpoly_poly_lem_292] at hγ
  have h := tot_deg_le_of_mvpoly_poly_lem_256 _ (mem_support_iff.mpr hγ) (Sum.inl f)
  simp only [Finsupp.sumElim_apply, Sum.elim_inl] at h
  exact h.trans (totalDegree_rename_le _ _)

theorem supp_coeff_le_of_mvpoly_poly_lem_72 (P : MvPolynomial (τ ⊕ Ψ) ℤ) :
    ∑ β ∈ (split P).support, mvpolyPolySuppDef_48 ((split P).coeff β) ≤ mvpolyPolySuppDef_48 P := by
  classical
  set R := rename Sum.swap P
  have hinj : Set.InjOn (fun x : (_ : Ψ →₀ ℕ) × (τ →₀ ℕ) => Finsupp.sumElim x.1 x.2)
      ((split P).support.sigma fun β => ((split P).coeff β).support) := by
    rintro ⟨a, b⟩ - ⟨a', b'⟩ - h
    have h1 : a = a' := by ext i; simpa using DFunLike.congr_fun h (Sum.inl i)
    have h2 : b = b' := by ext i; simpa using DFunLike.congr_fun h (Sum.inr i)
    subst h1 h2
    rfl
  refine le_trans ?_ (mvpoly_poly_supp_le_lem_30 Sum.swap P)
  unfold mvpolyPolySuppDef_48
  rw [Finset.sum_sigma']
  calc _ = ∑ x ∈ (split P).support.sigma (fun β => ((split P).coeff β).support),
        (R.coeff (Finsupp.sumElim x.1 x.2)).natAbs :=
        Finset.sum_congr rfl fun x _ => by rw [split, coeff_eq_of_mvpoly_poly_lem_292]
    _ = ∑ y ∈ ((split P).support.sigma (fun β => ((split P).coeff β).support)).image
        (fun x => Finsupp.sumElim x.1 x.2), (R.coeff y).natAbs :=
            (Finset.sum_image (f := fun y => (R.coeff y).natAbs) hinj).symm
    _ ≤ ∑ y ∈ R.support, (R.coeff y).natAbs := by
        refine Finset.sum_le_sum_of_subset (Finset.image_subset_iff.mpr fun x hx => ?_)
        rw [Finset.mem_sigma] at hx
        have h := mem_support_iff.mp hx.2
        rw [split, coeff_eq_of_mvpoly_poly_lem_292] at h
        exact mem_support_iff.mpr h

theorem polynomial_rings_prop_of_mvpoly_poly_lem_370 [Fintype Ψ] {g e : ℕ} {num den : Ψ → MvPolynomial τ ℤ}
    (hnd : ∀ f, Bounded2 e (num f) ∧ Bounded2 e (den f)) {P : MvPolynomial (τ ⊕ Ψ) ℤ}
    (hP : Bounded2 g P) :
    Bounded2 (g + card Ψ * (g * e)) (IsMvpolyPolySuppNeZeroPred g num den P) := by
  have h_abs_hyp_36 : ∀ β ∈ (split P).support,
      Bounded2 (card Ψ * (g * e)) (∏ f, num f ^ β f * den f ^ (g - β f)) := by
    intro β hβ
    have h := prod_mem_of_mvpoly_poly_lem_12 Finset.univ (fun f => num f ^ β f * den f ^ (g - β f))
        (g := g * e) fun f _ => by
      have hb := polynomial_rings_prop_of_mvpoly_poly_lem_300 (polynomial_rings_prop_of_mvpoly_poly_lem_318 (hnd f).1 (β f)) (polynomial_rings_prop_of_mvpoly_poly_lem_318 (hnd f).2 (g - β f))
      rwa [← add_mul, Nat.add_sub_cancel' ((core_arithmetic_le_lem_6780 hβ f).trans hP.1)] at hb
    simpa [Finset.card_univ] using h
  have hcoeff : ∀ β, Bounded2 g ((split P).coeff β) := fun β =>
    coeff_prop_of_mvpoly_poly_lem_66 (polynomial_rings_prop_of_mvpoly_poly_lem_1020 hP Sum.swap) β
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun β hβ => ?_), ?_⟩
  · exact (totalDegree_mul _ _).trans (Nat.add_le_add (hcoeff β).1 (h_abs_hyp_36 β hβ).1)
  · change mvpolyPolySuppDef_48 _ ≤ _
    calc mvpolyPolySuppDef_48 (IsMvpolyPolySuppNeZeroPred g num den P)
        ≤ ∑ β ∈ (split P).support, mvpolyPolySuppDef_48 ((split P).coeff β) * 2 ^ (card Ψ * (g * e)) :=
          (sum_le_of_mvpoly_poly_lem_54 _ _).trans (Finset.sum_le_sum fun β hβ =>
            (mvpoly_poly_le_lem_272 _ _).trans (Nat.mul_le_mul_left _ (h_abs_hyp_36 β hβ).2))
      _ ≤ mvpolyPolySuppDef_48 P * 2 ^ (card Ψ * (g * e)) := by
          rw [← Finset.sum_mul]; exact Nat.mul_le_mul_right _ (supp_coeff_le_of_mvpoly_poly_lem_72 P)
      _ ≤ 2 ^ g * 2 ^ (card Ψ * (g * e)) := Nat.mul_le_mul_right _ hP.2
      _ = 2 ^ (g + card Ψ * (g * e)) := (pow_add _ _ _).symm

theorem prod_eq_of_mvpoly_poly_lem_8 [Fintype Ψ] {K : Type} [CommRing K] (w : τ → K) (q : Ψ → K) {g : ℕ}
    {num den : Ψ → MvPolynomial τ ℤ}
    (hq : ∀ f, aeval w (den f) * q f = aeval w (num f)) {P : MvPolynomial (τ ⊕ Ψ) ℤ}
    (hP : P.totalDegree ≤ g) :
    aeval w (IsMvpolyPolySuppNeZeroPred g num den P) = (∏ f, aeval w (den f)) ^ g * aeval (Sum.elim w q) P := by
  rw [← mvpoly_poly_eq_lem_1472, eval₂_eq', IsMvpolyPolySuppNeZeroPred, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun β hβ => ?_
  rw [map_mul, map_prod, ← Finset.prod_pow, mul_left_comm, ← Finset.prod_mul_distrib]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  congr 1
  refine Finset.prod_congr rfl fun f _ => ?_
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le ((core_arithmetic_le_lem_6780 hβ f).trans hP)
  rw [map_mul, map_pow, map_pow, ← hq f, hm, Nat.add_sub_cancel_left]
  ring

end PolynomialRingsNs906

open PolynomialRingsNs906 in
theorem polynomial_rings_eq_lem_7290 : PolynomialRingsNs906 := by
  intro _ g e τ Ψ K _ _ w q P Q hq hP hQ h_ne_zero_hyp_604
  choose num den hnum hden coeff_ne_zero_of_val_lem hrel using hq
  have hnd : ∀ f, Bounded2 e (num f) ∧ Bounded2 e (den f) := fun f => ⟨hnum f, hden f⟩
  have hsize : g + card Ψ * (g * e) ≤ 2 * (g + 1) * (card Ψ * e + 1) := by
    nlinarith [Nat.zero_le (card Ψ * e), Nat.zero_le g]
  have hD : (∏ f, aeval w (den f)) ^ g ≠ 0 :=
    pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun f _ => coeff_ne_zero_of_val_lem f)
  refine ⟨IsMvpolyPolySuppNeZeroPred g num den P, IsMvpolyPolySuppNeZeroPred g num den Q, witt_subspace_prop_of_mvpoly_poly_lem_190 hsize (polynomial_rings_prop_of_mvpoly_poly_lem_370 hnd hP),
    witt_subspace_prop_of_mvpoly_poly_lem_190 hsize (polynomial_rings_prop_of_mvpoly_poly_lem_370 hnd hQ), ?_, ?_⟩
  · rw [prod_eq_of_mvpoly_poly_lem_8 w q hrel hQ.1]
    exact mul_ne_zero hD h_ne_zero_hyp_604
  · rw [prod_eq_of_mvpoly_poly_lem_8 w q hrel hQ.1, prod_eq_of_mvpoly_poly_lem_8 w q hrel hP.1]
    field_simp

end Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs52

end

end

section

noncomputable section
namespace Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs52
open MvPolynomial Arithmetic2.V.EffectiveForm Arithmetic2.V.EffectiveForm.CombinatoricsGraphNs518
open Fintype (card)

namespace PolynomialRingsNs1898

variable {τ Ψ : Type} [Fintype Ψ]

def IsMvpolyPolySuppNeZeroPred (g : ℕ) (num den : Ψ → MvPolynomial τ ℤ) (h : MvPolynomial (τ ⊕ Ψ) ℤ) :
    MvPolynomial τ ℤ :=
  ∑ a ∈ h.support, C (h.coeff a) * (monomial (Finsupp.sumFinsuppEquivProdFinsupp a).1 1 *
    ∏ f, num f ^ a (Sum.inr f) * den f ^ (g - a (Sum.inr f)))

theorem matrix_linear_exists_of_submodule_lem_36 {R : Type} [CommRing R] (a : τ ⊕ Ψ →₀ ℕ) (x : τ ⊕ Ψ → R) :
    ∏ i ∈ a.support, x i ^ a i =
      ((Finsupp.sumFinsuppEquivProdFinsupp a).1.prod fun i k => x (Sum.inl i) ^ k) *
        ∏ f, x (Sum.inr f) ^ a (Sum.inr f) := by
  change a.prod (fun i k => x i ^ k) = _
  obtain ⟨p, rfl⟩ := Finsupp.sumFinsuppEquivProdFinsupp.symm.surjective a
  rw [Equiv.apply_symm_apply, Finsupp.sumFinsuppEquivProdFinsupp_symm_apply, Finsupp.prod_sumElim]
  simp only [Function.comp_def, Finsupp.sumElim_inr]
  rw [Finsupp.prod_fintype p.2 _ fun _ => pow_zero _]

theorem prod_eq_of_mvpoly_poly_lem_8 {R : Type} [CommRing R] {g : ℕ} (num den : Ψ → MvPolynomial τ ℤ)
    {h : MvPolynomial (τ ⊕ Ψ) ℤ} (hg : h.totalDegree ≤ g) (u : τ → R) (z : Ψ → R)
    (hz : ∀ f, aeval u (den f) * z f = aeval u (num f)) :
    aeval u (IsMvpolyPolySuppNeZeroPred g num den h) = (∏ f, aeval u (den f)) ^ g * aeval (Sum.elim u z) h := by
  classical
  conv_rhs => rw [h.as_sum]
  rw [IsMvpolyPolySuppNeZeroPred, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hle : ∀ f, a (Sum.inr f) ≤ g := fun f => (tot_deg_le_of_mvpoly_poly_lem_256 h ha _).trans hg
  have hf : ∀ f, aeval u (num f) ^ a (Sum.inr f) * aeval u (den f) ^ (g - a (Sum.inr f)) =
      z f ^ a (Sum.inr f) * aeval u (den f) ^ g := fun f => by
    rw [← hz, mul_pow, mul_right_comm, ← pow_add, Nat.add_sub_cancel' (hle f), mul_comm]
  simp only [map_mul, map_prod, map_pow, aeval_C, aeval_monomial, map_one, one_mul, hf]
  change _ = _ * (_ * ∏ i ∈ a.support, Sum.elim u z i ^ a i)
  rw [matrix_linear_exists_of_submodule_lem_36, Finset.prod_mul_distrib, Finset.prod_pow]
  simp only [Sum.elim_inl, Sum.elim_inr]
  ring

omit [Fintype Ψ] in
theorem polynomial_rings_prop_of_mvpoly_poly_lem_272 {g : ℕ} {h : MvPolynomial (τ ⊕ Ψ) ℤ} (hg : h.totalDegree ≤ g)
    {a : τ ⊕ Ψ →₀ ℕ}
    (ha : a ∈ h.support) : Bounded2 g (monomial (Finsupp.sumFinsuppEquivProdFinsupp a).1
        (1 : ℤ)) := by
  refine ⟨?_, ?_⟩
  · rw [totalDegree_monomial _ one_ne_zero]
    refine le_trans ?_ ((le_totalDegree ha).trans hg)
    obtain ⟨p, rfl⟩ := Finsupp.sumFinsuppEquivProdFinsupp.symm.surjective a
    rw [Equiv.apply_symm_apply, Finsupp.sumFinsuppEquivProdFinsupp_symm_apply, Finsupp.sum_sumElim]
    exact Nat.le_add_right _ _
  · change mvpolyPolySuppDef_48 _ ≤ _
    rw [mvpoly_poly_supp_eq_zero_lem_6]
    simpa using Nat.one_le_two_pow

theorem polynomial_rings_prop_of_mvpoly_poly_lem_72 {g e k : ℕ} {num den : MvPolynomial τ ℤ} (hn : Bounded2 e num)
    (hd : Bounded2 e den)
    (hk : k ≤ g) : Bounded2 (g * e) (num ^ k * den ^ (g - k)) := by
  have := polynomial_rings_prop_of_mvpoly_poly_lem_300 (polynomial_rings_prop_of_mvpoly_poly_lem_318 hn k) (polynomial_rings_prop_of_mvpoly_poly_lem_318 hd (g - k))
  rwa [← add_mul, Nat.add_sub_cancel' hk] at this

theorem sum_mem_of_mvpoly_poly_lem_74 {ι σ : Type} {g G : ℕ} (s : Finset ι) (c : ι → ℤ)
    (T : ι → MvPolynomial σ ℤ)
    (hc : ∑ a ∈ s, (c a).natAbs ≤ 2 ^ g) (hT : ∀ a ∈ s, Bounded2 G (T a)) :
    Bounded2 (g + G) (∑ a ∈ s, C (c a) * T a) := by
  constructor
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a ha => ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact (hT a ha).1.trans (Nat.le_add_left _ _)
  · change mvpolyPolySuppDef_48 _ ≤ _
    have h_abs_hyp_36 : ∀ a ∈ s, mvpolyPolySuppDef_48 (C (c a) * T a) ≤ (c a).natAbs * 2 ^ G := fun a ha => by
      refine (mvpoly_poly_le_lem_272 _ _).trans ?_
      rw [C_apply, mvpoly_poly_supp_eq_zero_lem_6]
      exact Nat.mul_le_mul_left _ (hT a ha).2
    calc mvpolyPolySuppDef_48 (∑ a ∈ s, C (c a) * T a) ≤ ∑ a ∈ s, (c a).natAbs * 2 ^ G :=
          (sum_le_of_mvpoly_poly_lem_54 _ _).trans (Finset.sum_le_sum h_abs_hyp_36)
      _ = (∑ a ∈ s, (c a).natAbs) * 2 ^ G := (Finset.sum_mul _ _ _).symm
      _ ≤ 2 ^ g * 2 ^ G := Nat.mul_le_mul_right _ hc
      _ = 2 ^ (g + G) := (pow_add _ _ _).symm

theorem polynomial_rings_prop_of_mvpoly_poly_lem_370 {g e : ℕ} (num den : Ψ → MvPolynomial τ ℤ)
    (hnd : ∀ f, Bounded2 e (num f) ∧ Bounded2 e (den f)) {h : MvPolynomial (τ ⊕ Ψ) ℤ}
    (hh : Bounded2 g h) :
    Bounded2 (g + (g + card Ψ * (g * e))) (IsMvpolyPolySuppNeZeroPred g num den h) := by
  refine sum_mem_of_mvpoly_poly_lem_74 h.support (fun a => h.coeff a) _ hh.2 fun a ha =>
    polynomial_rings_prop_of_mvpoly_poly_lem_300 (polynomial_rings_prop_of_mvpoly_poly_lem_272 hh.1 ha) ?_
  have := prod_mem_of_mvpoly_poly_lem_12 (Finset.univ : Finset Ψ)
    (fun f => num f ^ a (Sum.inr f) * den f ^ (g - a (Sum.inr f))) fun f _ =>
      polynomial_rings_prop_of_mvpoly_poly_lem_72 (hnd f).1 (hnd f).2 ((tot_deg_le_of_mvpoly_poly_lem_256 h ha _).trans hh.1)
  rwa [Finset.card_univ] at this

end PolynomialRingsNs1898

theorem polynomial_rings_eq_lem_3374 : PolynomialRingsNs1898 := by
  intro _ g e τ Ψ K S _ _ _ y w num den q q' hnd hy hw h_step_hyp_38046 h hh h0
  have hK := PolynomialRingsNs1898.prod_eq_of_mvpoly_poly_lem_8 num den hh.1 y q fun f => (hy f).2
  have hS := PolynomialRingsNs1898.prod_eq_of_mvpoly_poly_lem_8 num den hh.1 w q' fun f => (hw f).2
  have hB : Bounded2 (2 * (g + 1) * (card Ψ * e + 1)) (PolynomialRingsNs1898.IsMvpolyPolySuppNeZeroPred g num den h) :=
    witt_subspace_prop_of_mvpoly_poly_lem_190 (by nlinarith [Nat.zero_le (card Ψ * e), Nat.zero_le (card Ψ * g * e)])
      (PolynomialRingsNs1898.polynomial_rings_prop_of_mvpoly_poly_lem_370 num den hnd hh)
  have h1 := h_step_hyp_38046 _ hB (by rw [hK, h0, mul_zero])
  rw [hS] at h1
  exact ((IsUnit.prod_iff.mpr fun f _ => (hw f).1).pow g).mul_right_eq_zero.mp h1

end Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs52

end

end

section

noncomputable section
namespace Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs52
open Arithmetic2.One

namespace CoreArithmeticNs2590
variable {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S')

theorem polynomial_rings_prop_of_mvpoly_poly_lem_858 {ι : Type} {n : ℕ} (M : Matrix ι (Fin n) S) (τ : Fin n → ι) (i : Fin (n + 1)) :
    lead (M.map f) τ i = f (lead M τ i) := by
  unfold lead
  rw [RingHom.map_det]
  rfl

theorem matrix_linear_eq_lem_3638 {ι : Type} {n : ℕ} (M : Matrix ι (Fin n) S) (τ : Fin n → ι) (i : Fin n) (l : ι) :
    mvpolyPolyMvpolyDef (M.map f) τ i l = f (mvpolyPolyMvpolyDef M τ i l) :=
  polynomial_rings_prop_of_mvpoly_poly_lem_858 f M _ _

variable {σ : Type} [Fintype σ] [DecidableEq σ] {s s' r r' : ℕ} (κ : ComplexAnalyticNs64 σ s s' r)
  (z : WittSubspaceNs788 (σ ⊕ Fin r) s s' r' S)

omit [Fintype σ] in
theorem matrix_lt_lem_110 : κ.forms (z.map f) = (κ.forms z).map f := by
  ext l c
  refine Fin.addCases (fun c => ?_) (fun c => ?_) c <;>
    simp only [ComplexAnalyticNs64.forms, WittSubspaceNs788.map, Matrix.map_apply, Fin.append_left, Fin.append_right] <;>
    split_ifs <;> simp

omit [Fintype σ] in
theorem core_arithmetic_eq_lem_15486 (i : Fin (s + r + 1)) : κ.wittSubspaceDef_14 (z.map f) i = f (κ.wittSubspaceDef_14 z i) := by
  unfold ComplexAnalyticNs64.wittSubspaceDef_14
  rw [matrix_lt_lem_110, polynomial_rings_prop_of_mvpoly_poly_lem_858]

omit [Fintype σ] [DecidableEq σ] in
theorem polynomial_rings_prop_lem_1152 : κ.ArtinGaloisStruct12 (z.map f) = f (κ.ArtinGaloisStruct12 z) := by
  unfold ComplexAnalyticNs64.ArtinGaloisStruct12
  rw [RingHom.map_det]
  rfl

omit [Fintype σ] [DecidableEq σ] in
theorem matrix_eq_lem_446 (l : σ ⊕ Fin r) : (z.map f).x l = f (z.x l) := rfl

omit [Fintype σ] [DecidableEq σ] in
theorem matrix_eq_lem_582 (a : Fin r') : (Matrix.of fun l' =>
    Fin.snoc (α := fun _ => S') ((z.map f).A l') ((z.map f).ν l' a)) =
    (Matrix.of fun l' => Fin.snoc (α := fun _ => S) (z.A l') (z.ν l' a)).map f := by
  ext l c
  refine Fin.lastCases ?_ (fun c => ?_) c <;> simp [WittSubspaceNs788.map]

end CoreArithmeticNs2590

open CoreArithmeticNs2590 in
theorem abs_lt_lem_194 : CoreArithmeticNs2590 := by
  intro σ _ _ s s' r r' D W l' κ S S' _ _ f z
  refine ⟨core_arithmetic_eq_lem_15486 f κ z, polynomial_rings_prop_lem_1152 f κ z, ?_, ?_⟩
  · rintro ((((_ | l) | l) | ⟨(_ | l), (a | j)⟩) | (_ | j)) <;>
      simp [ComplexAnalyticNs64.wittSubspaceDef_20, matrix_eq_lem_446, core_arithmetic_eq_lem_15486, polynomial_rings_prop_lem_1152, matrix_lt_lem_110, matrix_linear_eq_lem_3638, matrix_eq_lem_582, polynomial_rings_prop_of_mvpoly_poly_lem_858,
          apply_ite f, map_ofNat]
  · simp [ComplexAnalyticNs64.wittSubspaceDef_534, matrix_eq_lem_446, core_arithmetic_eq_lem_15486, map_prod]

end Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs52

end

end

namespace Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs52
open Arithmetic2.One
open Fintype (card)

namespace CombinatoricsGraphNs156

variable {σ : Type} [Fintype σ] [DecidableEq σ] {s s' r : ℕ}

def combinatoricsGraphDef_8 (κ : ComplexAnalyticNs64 σ s s' r) :
    Fin 3 × Bool × (σ ⊕ Fin r → ℤ) × (σ ⊕ Fin r) × (Fin (s + r) ≃ σ ⊕ Fin r) ×
        (Fin s' → σ ⊕ Fin r) :=
  (κ.kind, κ.real, κ.e, κ.i₀, κ.τ, κ.B)

omit [Fintype σ] [DecidableEq σ] in
theorem inj_eq_lem_314 : Function.Injective (combinatoricsGraphDef_8 : ComplexAnalyticNs64 σ s s' r → _) := by
  rintro ⟨_, _, _, _, _, _⟩ ⟨_, _, _, _, _, _⟩ h
  simp only [combinatoricsGraphDef_8, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
  rfl

def combinatoricsGraphDef_316 (σ : Type) [Fintype σ] [DecidableEq σ] (s s' r W : ℕ) :
    Finset (Fin 3 × Bool × (σ ⊕ Fin r → ℤ) × (σ ⊕ Fin r) × (Fin (s + r) ≃ σ ⊕ Fin r) ×
        (Fin s' → σ ⊕ Fin r)) :=
  Finset.univ ×ˢ Finset.univ ×ˢ Fintype.piFinset (fun _ => Finset.Icc (-(W : ℤ)) W) ×ˢ
    Finset.univ ×ˢ Finset.univ ×ˢ Finset.univ

theorem combinatorics_graph_mem_lem_366 {W : ℕ} {κ : ComplexAnalyticNs64 σ s s' r} (h : κ.IsLinearRecurrenceEqZeroPred W) :
    combinatoricsGraphDef_8 κ ∈ combinatoricsGraphDef_316 σ s s' r W := by
  simp only [combinatoricsGraphDef_316, combinatoricsGraphDef_8, Finset.mem_product, Finset.mem_univ, Fintype.mem_piFinset,
      Finset.mem_Icc, true_and,
    and_true]
  intro l
  have := h.1 l
  omega

theorem card_abs_le_lem_24 : card (Fin (s + r) ≃ σ ⊕ Fin r) ≤ (card σ + r).factorial := by
  rcases isEmpty_or_nonempty (Fin (s + r) ≃ σ ⊕ Fin r) with _ | ⟨⟨τ⟩⟩
  · simp
  · rw [Fintype.card_equiv τ, Fintype.card_congr τ, Fintype.card_sum, Fintype.card_fin]

theorem card_le_lem_648 (W : ℕ) : (combinatoricsGraphDef_316 σ s s' r W).card ≤ polynomialRingsDef_552 (card σ + r) s' W := by
  set N := card σ + r
  have hN : card (σ ⊕ Fin r) = N := by simp [N]
  have h_card_eq_hyp_50 : (Finset.Icc (-(W : ℤ)) W).card = 2 * W + 1 := by
    rw [Int.card_Icc]; omega
  have hpi : (Fintype.piFinset fun _ : σ ⊕ Fin r => Finset.Icc (-(W : ℤ)) W).card =
      (2 * W + 1) ^ N := by
    rw [Fintype.card_piFinset, h_card_eq_hyp_50, Finset.prod_const, Finset.card_univ, hN]
  simp only [combinatoricsGraphDef_316, Finset.card_product, Finset.card_univ, hpi, Fintype.card_fin,
      Fintype.card_bool,
    Fintype.card_fun, hN]
  have hf : N.factorial ≤ (N + 1) ^ N :=
    (Nat.factorial_le_pow N).trans (Nat.pow_le_pow_left (Nat.le_succ N) N)
  have hs : N ^ s' ≤ (N + 1) ^ s' := Nat.pow_le_pow_left (Nat.le_succ N) s'
  have he := card_abs_le_lem_24 (σ := σ) (s := s) (r := r)
  have key : N * card (Fin (s + r) ≃ σ ⊕ Fin r) * N ^ s' ≤ (N + 1) ^ (N + s' + 1) := by
    calc N * card (Fin (s + r) ≃ σ ⊕ Fin r) * N ^ s' ≤ (N + 1) * (N + 1) ^ N * (N + 1) ^ s' := by
          gcongr
          · exact Nat.le_succ N
          · exact he.trans hf
      _ = (N + 1) ^ (N + s' + 1) := by ring
  unfold polynomialRingsDef_552
  calc 3 * (2 * ((2 * W + 1) ^ N * (N * (card (Fin (s + r) ≃ σ ⊕ Fin r) * N ^ s'))))
      = 6 * (2 * W + 1) ^ N * (N * card (Fin (s + r) ≃ σ ⊕ Fin r) * N ^ s') := by ring
    _ ≤ 6 * (2 * W + 1) ^ N * (N + 1) ^ (N + s' + 1) := by gcongr

end CombinatoricsGraphNs156

open CombinatoricsGraphNs156 in
theorem abs_subset_lem_2 : CombinatoricsGraphNs156 := by
  intro σ _ _ s s' r W
  have hsub : combinatoricsGraphDef_8 '' {κ : ComplexAnalyticNs64 σ s s' r | κ.IsLinearRecurrenceEqZeroPred W} ⊆ ↑(combinatoricsGraphDef_316 σ s s' r W) := by
    rintro _ ⟨κ, hκ, rfl⟩
    exact combinatorics_graph_mem_lem_366 hκ
  have hinj : Set.InjOn combinatoricsGraphDef_8 {κ : ComplexAnalyticNs64 σ s s' r | κ.IsLinearRecurrenceEqZeroPred W} := inj_eq_lem_314.injOn
  refine ⟨Set.Finite.of_finite_image ((Finset.finite_toSet _).subset hsub) hinj, ?_⟩
  rw [← hinj.ncard_image]
  calc (combinatoricsGraphDef_8 '' {κ : ComplexAnalyticNs64 σ s s' r | κ.IsLinearRecurrenceEqZeroPred W}).ncard ≤
        (↑(combinatoricsGraphDef_316 σ s s' r W) : Set _).ncard :=
        Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = (combinatoricsGraphDef_316 σ s s' r W).card := Set.ncard_coe_finset _
    _ ≤ polynomialRingsDef_552 (card σ + r) s' W := card_le_lem_648 W

end Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs52
