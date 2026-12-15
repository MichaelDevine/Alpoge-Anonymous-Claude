module
public import Proofs.WittSubspace.PolynomialRingsNs52CoversWittTeichmullerDeriv
public import Proofs.PolynomialRings.CombinatoricsGraphNs30AlgebraPolynomialRingsEq
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe
public import Proofs.PolynomialRings.ArtinGaloisNs2960PolynomialRingsLePart3

@[expose] public section

noncomputable section
namespace Arithmetic2.V.EffectiveForm.PolynomialRingsNs52
open PlacedTensorLiouville Arithmetic2.V Arithmetic2.V.CombinatoricsGraphNs30 Arithmetic2.V.CombinatoricsGraphNs30.PolynomialRingsAlgebraNs MvPolynomial
open Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960 (mvpolyPolySuppDef_48 mvpoly_poly_le_lem_272 mvpoly_poly_le_lem_182 prod_le_of_mvpoly_poly_lem_6 sum_le_of_mvpoly_poly_lem_54 mvpoly_poly_supp_eq_zero_lem_6
  mvpoly_poly_eq_zero_lem_252 mvpoly_poly_supp_le_lem_90)
open Fintype (card)

namespace CombinatoricsGraphNs44

variable {κ : Type}

theorem mvpoly_poly_le_lem_296 {g g' : ℕ} {P : MvPolynomial κ ℤ} (h : g ≤ g') (hP : Bounded2 g P) : Bounded2 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem polynomial_rings_prop_of_mvpoly_poly_lem_300 {a b : ℕ} {P Q : MvPolynomial κ ℤ} (hP : Bounded2 a P) (hQ : Bounded2 b Q) :
    Bounded2 (a + b) (P * Q) :=
  ⟨(totalDegree_mul P Q).trans (add_le_add hP.1 hQ.1),
    (mvpoly_poly_le_lem_272 P Q).trans (by rw [pow_add]; exact Nat.mul_le_mul hP.2 hQ.2)⟩

theorem polynomial_rings_prop_of_mvpoly_poly_lem_318 {a : ℕ} {P : MvPolynomial κ ℤ} (hP : Bounded2 a P) (k : ℕ) : Bounded2 (k * a) (P ^ k) :=
  ⟨(totalDegree_pow P k).trans (Nat.mul_le_mul_left k hP.1),
    (mvpoly_poly_le_lem_182 P k).trans (by rw [mul_comm, pow_mul]; exact Nat.pow_le_pow_left hP.2 k)⟩

theorem prod_mem_of_mvpoly_poly_lem_12 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial κ ℤ) (h : ι → ℕ)
    (hf : ∀ i ∈ s, Bounded2 (h i) (f i)) : Bounded2 (∑ i ∈ s, h i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, by simp⟩
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact polynomial_rings_prop_of_mvpoly_poly_lem_300 (hf a (Finset.mem_insert_self a s)) (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem card_sum_mem_of_mvpoly_poly_lem_10 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial κ ℤ) {k : ℕ} (hf : ∀ i ∈ s, Bounded2 k (f i)) :
    Bounded2 (k + s.card) (∑ i ∈ s, f i) := by
  refine ⟨(totalDegree_finsetSum s f).trans (Finset.sup_le fun i hi => (hf i hi).1.trans (Nat.le_add_right _ _)),
    (sum_le_of_mvpoly_poly_lem_54 s f).trans ?_⟩
  calc ∑ i ∈ s, mvpolyPolySuppDef_48 (f i) ≤ ∑ _i ∈ s, 2 ^ k := Finset.sum_le_sum fun i hi => (hf i hi).2
    _ = s.card * 2 ^ k := by simp
    _ ≤ 2 ^ k * 2 ^ s.card := by rw [mul_comm]; exact Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
    _ = 2 ^ (k + s.card) := (pow_add _ _ _).symm

theorem mvpoly_poly_tot_deg_le_lem_60 {a : ℕ} {m : ℤ} (h : m.natAbs ≤ 2 ^ a) : Bounded2 a (C m : MvPolynomial κ ℤ) :=
  ⟨(totalDegree_C m).le.trans (Nat.zero_le _), by show mvpolyPolySuppDef_48 (C m : MvPolynomial κ ℤ) ≤ _; rw [C_apply, mvpoly_poly_supp_eq_zero_lem_6]; exact h⟩

theorem mvpoly_poly_le_lem_90 {a : ℕ} : Bounded2 a (0 : MvPolynomial κ ℤ) := by
  simpa using mvpoly_poly_tot_deg_le_lem_60 (κ := κ) (a := a) (m := 0) (by simp)

theorem mvpoly_poly_eq_lem_34 {a : ℕ} : Bounded2 a (1 : MvPolynomial κ ℤ) := by
  simpa using mvpoly_poly_tot_deg_le_lem_60 (κ := κ) (a := a) (m := 1) (by simpa using Nat.one_le_two_pow)

theorem mvpoly_poly_inj_le_lem_8 (i : κ) : Bounded2 1 (X i : MvPolynomial κ ℤ) :=
  ⟨(totalDegree_X i).le, by show mvpolyPolySuppDef_48 (X i : MvPolynomial κ ℤ) ≤ _; rw [X, mvpoly_poly_supp_eq_zero_lem_6]; norm_num⟩

theorem mvpoly_poly_tot_deg_eq_lem_20 {a : ℕ} {P : MvPolynomial κ ℤ} (hP : Bounded2 a P) : Bounded2 a (-P) :=
  ⟨(totalDegree_neg P).le.trans hP.1, by show mvpolyPolySuppDef_48 (-P) ≤ _; rw [mvpoly_poly_supp_le_lem_90]; exact hP.2⟩

theorem polynomial_rings_prop_of_mvpoly_poly_lem_1020 {τ : Type} (f : κ → τ) {a : ℕ} {P : MvPolynomial κ ℤ} (hP : Bounded2 a P) :
    Bounded2 a (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans hP.1, ?_⟩
  show mvpolyPolySuppDef_48 (rename f P) ≤ _
  refine le_trans ?_ hP.2
  conv_lhs => rw [P.as_sum, map_sum]
  refine (sum_le_of_mvpoly_poly_lem_54 _ _).trans (le_of_eq (Finset.sum_congr rfl fun m _ => ?_))
  rw [rename_monomial, mvpoly_poly_supp_eq_zero_lem_6]


theorem poly_prop_of_mvpoly_lem_2 {b : ℕ} {a : Polynomial (MvPolynomial κ ℤ)} (ha : PolynomialRingsNs1488 b a) (j : ℕ) :
    PolynomialRingsNs1488 (b + b) (Polynomial.hasseDeriv j a) := by
  refine ⟨(Polynomial.natDegree_hasseDeriv_le a j).trans (by have := ha.1; omega), fun k => ?_⟩
  rw [Polynomial.hasseDeriv_coeff]
  by_cases hk : k + j ≤ b
  · have hc : (((k + j).choose j : ℕ) : MvPolynomial κ ℤ) = C (((k + j).choose j : ℕ) : ℤ) := by simp
    rw [hc]
    refine polynomial_rings_prop_of_mvpoly_poly_lem_300 (mvpoly_poly_tot_deg_le_lem_60 ?_) (ha.2 _)
    rw [Int.natAbs_natCast]
    exact (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by norm_num) hk)
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by have := ha.1; omega), mul_zero]
    exact mvpoly_poly_le_lem_90

theorem mvpoly_poly_coeff_le_lem_94 {a : ℕ} {P : MvPolynomial κ ℤ} (hP : Bounded2 a P) : PolynomialRingsNs1488 a (Polynomial.C P) :=
  ⟨by simp, fun k => by rw [Polynomial.coeff_C]; split_ifs; exacts [hP, mvpoly_poly_le_lem_90]⟩

theorem mvpoly_poly_prop_lem_186 {a : ℕ} (ha : 1 ≤ a) : PolynomialRingsNs1488 a (Polynomial.X : Polynomial (MvPolynomial κ ℤ)) :=
  ⟨Polynomial.natDegree_X_le.trans ha, fun k => by
    rw [Polynomial.coeff_X]; split_ifs; exacts [mvpoly_poly_eq_lem_34, mvpoly_poly_le_lem_90]⟩

theorem polynomial_rings_prop_of_mvpoly_poly_lem_250 {a a' : ℕ} (h : a ≤ a') {p : Polynomial (MvPolynomial κ ℤ)} (hp : PolynomialRingsNs1488 a p) :
    PolynomialRingsNs1488 a' p :=
  ⟨hp.1.trans h, fun k => mvpoly_poly_le_lem_296 h (hp.2 k)⟩

theorem witt_subspace_prop_lem_654 {a a' : ℕ} {α ι ω ψ : Type} {𝒞 : CombinatoricsGraphNs30 α ι ω ψ} (h : a ≤ a') (hC : PolynomialRingsNs1084 a 𝒞) :
    PolynomialRingsNs1084 a' 𝒞 :=
  ⟨mvpoly_poly_le_lem_296 h hC.1, polynomial_rings_prop_of_mvpoly_poly_lem_250 h hC.2.1, fun f i => polynomial_rings_prop_of_mvpoly_poly_lem_250 h (hC.2.2.1 f i),
    fun f => polynomial_rings_prop_of_mvpoly_poly_lem_250 h (hC.2.2.2 f)⟩

variable {γ σ ν : Type}

theorem combinatorics_graph_prop_of_mvpoly_poly_lem_10 {a : Polynomial (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ)} {b d : ℕ} (hd : a.natDegree ≤ d)
    (ha : ∀ k, Bounded2 b (a.coeff k)) : Bounded2 (b + d + (d + 1)) (mvpolyPolyMvpolyDef_134 a : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ) := by
  rw [mvpolyPolyMvpolyDef_134, Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hd)]
  have h := card_sum_mem_of_mvpoly_poly_lem_10 (Finset.range (d + 1))
    (fun k => IsTensorLiouvilleEqPred10 γ σ ν (a.coeff k) * (X (.inr (.inr none)) : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ) ^ k)
    (k := b + d) fun k hk => by
      have hk' := Finset.mem_range.1 hk
      refine mvpoly_poly_le_lem_296 ?_ (polynomial_rings_prop_of_mvpoly_poly_lem_300 (polynomial_rings_prop_of_mvpoly_poly_lem_1020 _ (ha k)) (polynomial_rings_prop_of_mvpoly_poly_lem_318 (mvpoly_poly_inj_le_lem_8 _) k))
      omega
  simpa using h

theorem mvpoly_poly_prop_lem_6 {a : Polynomial (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ)} {b : ℕ} (ha : PolynomialRingsNs1488 b a) :
    Bounded2 (4 * b + 1) (mvpolyPolyMvpolyDef_134 a : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ) :=
  mvpoly_poly_le_lem_296 (by omega) (combinatorics_graph_prop_of_mvpoly_poly_lem_10 ha.1 fun k => mvpoly_poly_le_lem_296 (Nat.le_add_right b b) (ha.2 k))

theorem mvpoly_poly_prop_lem_364 {a : Polynomial (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ)} {b : ℕ} (ha : PolynomialRingsNs1488 b a)
    (j : ℕ) : Bounded2 (4 * b + 1) (mvpolyPolyMvpolyDef_134 (Polynomial.hasseDeriv j a) : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ) :=
  mvpoly_poly_le_lem_296 (by omega) (combinatorics_graph_prop_of_mvpoly_poly_lem_10 (d := b) ((Polynomial.natDegree_hasseDeriv_le a j).trans
    (by have := ha.1; omega)) (poly_prop_of_mvpoly_lem_2 ha j).2)

theorem combinatorics_graph_prop_lem_616 {ζ φ : Type} (𝒜 : CombinatoricsGraphNs30 γ (σ ⊕ ν) ζ φ) {b : ℕ} (hW : PolynomialRingsNs1488 b 𝒜.W) :
    Bounded2 (4 * b + 1) (polynomialRingsDef_338 𝒜) := by
  have h := mvpoly_poly_prop_lem_364 (γ := γ) (σ := σ) (ν := ν) hW 1
  rwa [Polynomial.hasseDeriv_one'] at h

theorem combinatorics_graph_prop_of_mvpoly_poly_lem_26 {a : ℕ} {P : MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ} (hP : Bounded2 a P) : Bounded2 a (IsTensorLiouvilleEqPred10 γ σ ν P) :=
  polynomial_rings_prop_of_mvpoly_poly_lem_1020 _ hP


theorem mvpoly_poly_supp_mem_lem_92 {ι : Type} [Fintype ι] (τ : MvPolynomial ι ℤ) (y : ι → MvPolynomial κ ℤ) :
    (MvPolynomial.aeval (fun j => Polynomial.C (y j) * Polynomial.X) τ : Polynomial (MvPolynomial κ ℤ)) =
      ∑ α ∈ τ.support, Polynomial.C (C (τ.coeff α) * ∏ j, y j ^ α j) * Polynomial.X ^ (∑ j, α j) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Polynomial.C_mul, map_prod]
  simp only [Polynomial.C_pow, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have h : (algebraMap ℤ (Polynomial (MvPolynomial κ ℤ))) (τ.coeff α) = Polynomial.C (C (τ.coeff α)) := by simp
  rw [h]
  ring

theorem sum_le_of_mvpoly_poly_lem_58 {ι : Type} [Fintype ι] {τ : MvPolynomial ι ℤ} {b : ℕ} (hτ : Bounded2 b τ)
    {α : ι →₀ ℕ} (hα : α ∈ τ.support) : ∑ j, α j ≤ b := by
  have h := le_totalDegree hα
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h
  exact h.trans hτ.1

theorem nat_deg_tot_deg_le_of_mvpoly_poly_lem_8 {ι : Type} [Fintype ι] {τ : MvPolynomial ι ℤ} (y : ι → MvPolynomial κ ℤ) {b : ℕ}
    (hτ : Bounded2 b τ) :
    (MvPolynomial.aeval (fun j => Polynomial.C (y j) * Polynomial.X) τ : Polynomial (MvPolynomial κ ℤ)).natDegree ≤ b := by
  rw [mvpoly_poly_supp_mem_lem_92]
  exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun α hα =>
    (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (sum_le_of_mvpoly_poly_lem_58 hτ hα)

theorem mvpoly_poly_coeff_eq_lem_90 {ι : Type} [Fintype ι] {τ : MvPolynomial ι ℤ} {y : ι → MvPolynomial κ ℤ} {b Y : ℕ}
    (hτ : Bounded2 b τ) (hy : ∀ j, Bounded2 Y (y j)) (k : ℕ) :
    Bounded2 (b + b * Y) ((MvPolynomial.aeval (fun j => Polynomial.C (y j) * Polynomial.X) τ :
      Polynomial (MvPolynomial κ ℤ)).coeff k) := by
  have hq : ∀ α ∈ τ.support, Bounded2 (b * Y) (∏ j, y j ^ α j) := fun α hα => by
    refine mvpoly_poly_le_lem_296 ?_ (prod_mem_of_mvpoly_poly_lem_12 Finset.univ _ (fun j => α j * Y) fun j _ => polynomial_rings_prop_of_mvpoly_poly_lem_318 (hy j) _)
    rw [← Finset.sum_mul]
    exact Nat.mul_le_mul_right _ (sum_le_of_mvpoly_poly_lem_58 hτ hα)
  rw [mvpoly_poly_supp_mem_lem_92, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun α hα => ?_), (sum_le_of_mvpoly_poly_lem_54 _ _).trans ?_⟩
  · split_ifs
    · refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add]
      exact (hq α hα).1.trans (Nat.le_add_left _ _)
    · simp
  · calc ∑ α ∈ τ.support, mvpolyPolySuppDef_48 (if k = ∑ j, α j then C (τ.coeff α) * ∏ j, y j ^ α j else 0)
        ≤ ∑ α ∈ τ.support, (τ.coeff α).natAbs * 2 ^ (b * Y) := Finset.sum_le_sum fun α hα => by
          split_ifs
          · refine (mvpoly_poly_le_lem_272 _ _).trans (Nat.mul_le_mul (le_of_eq ?_) (hq α hα).2)
            rw [C_apply, mvpoly_poly_supp_eq_zero_lem_6]
          · simp [mvpoly_poly_eq_zero_lem_252]
      _ = mvpolyPolySuppDef_48 τ * 2 ^ (b * Y) := by rw [← Finset.sum_mul]; rfl
      _ ≤ 2 ^ b * 2 ^ (b * Y) := Nat.mul_le_mul_right _ hτ.2
      _ = 2 ^ (b + b * Y) := (pow_add _ _ _).symm

variable {ζ φ : Type} (𝒜 : CombinatoricsGraphNs30 γ (σ ⊕ ν) ζ φ) (M : ℕ) (τ : MvPolynomial (Fin 𝒜.W.natDegree) ℤ)

theorem nat_deg_prop_lem_14 {b : ℕ} (hW : PolynomialRingsNs1488 b 𝒜.W) (j : Fin 𝒜.W.natDegree) :
    Bounded2 ((𝒜.W.natDegree - j) * (4 * b + 1)) (mvpolyPolyNatDegDef_2 𝒜 j) := by
  have h := polynomial_rings_prop_of_mvpoly_poly_lem_300 (polynomial_rings_prop_of_mvpoly_poly_lem_300 (polynomial_rings_prop_of_mvpoly_poly_lem_318 (mvpoly_poly_tot_deg_eq_lem_20 (mvpoly_poly_eq_lem_34 (κ := γ ⊕ (σ ⊕ Option ν)) (a := 0)))
    (𝒜.W.natDegree - j)) (mvpoly_poly_prop_lem_364 hW (𝒜.W.natDegree - j)))
    (polynomial_rings_prop_of_mvpoly_poly_lem_318 (mvpoly_poly_prop_lem_6 (ν := ν) hW) (𝒜.W.natDegree - j - 1))
  refine mvpoly_poly_le_lem_296 (le_of_eq ?_) h
  have hj := j.isLt
  calc _ = (1 + (𝒜.W.natDegree - j - 1)) * (4 * b + 1) := by ring
    _ = _ := by rw [show 1 + (𝒜.W.natDegree - j - 1) = 𝒜.W.natDegree - j by omega]

theorem nat_deg_prop_lem_2 {b : ℕ} (hW : PolynomialRingsNs1488 b 𝒜.W) (j : Fin 𝒜.W.natDegree) :
    Bounded2 (𝒜.W.natDegree * (4 * b + 1)) (mvpolyPolyNatDegDef_2 𝒜 j * polynomialRingsDef_338 𝒜 ^ (j : ℕ)) := by
  refine mvpoly_poly_le_lem_296 (le_of_eq ?_) (polynomial_rings_prop_of_mvpoly_poly_lem_300 (nat_deg_prop_lem_14 𝒜 hW j) (polynomial_rings_prop_of_mvpoly_poly_lem_318 (combinatorics_graph_prop_lem_616 𝒜 hW) j))
  have hj := j.isLt
  rw [← add_mul, Nat.sub_add_cancel hj.le]

theorem nat_deg_prop_lem_20 {b Y A : ℕ} (hτ : Bounded2 b τ) (hy : ∀ j, Bounded2 Y (mvpolyPolyNatDegDef_2 𝒜 j * polynomialRingsDef_338 𝒜 ^ (j : ℕ)))
    (hw : Bounded2 A (polynomialRingsDef_338 𝒜)) :
    Bounded2 (b + b * Y + b * (𝒜.W.natDegree * A) + (b + 1)) (mvpolyPolyCoeffDef_24 𝒜 τ) := by
  have hm : (mvpolyPolyDef_1080 𝒜 τ).natDegree ≤ b := nat_deg_tot_deg_le_of_mvpoly_poly_lem_8 _ hτ
  have h := card_sum_mem_of_mvpoly_poly_lem_10 (Finset.range ((mvpolyPolyDef_1080 𝒜 τ).natDegree + 1))
    (fun k => (mvpolyPolyDef_1080 𝒜 τ).coeff k * (polynomialRingsDef_338 𝒜 ^ 𝒜.W.natDegree) ^ ((mvpolyPolyDef_1080 𝒜 τ).natDegree - k))
    (k := b + b * Y + b * (𝒜.W.natDegree * A)) fun k _ => by
      refine mvpoly_poly_le_lem_296 ?_ (polynomial_rings_prop_of_mvpoly_poly_lem_300 (mvpoly_poly_coeff_eq_lem_90 hτ hy k) (polynomial_rings_prop_of_mvpoly_poly_lem_318 (polynomial_rings_prop_of_mvpoly_poly_lem_318 hw _) _))
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ ((Nat.sub_le _ k).trans hm)) _
  rw [Finset.card_range] at h
  exact mvpoly_poly_le_lem_296 (by omega) h

theorem card_prod_mem_lem_58 {b : ℕ} (hβ : ∀ f, PolynomialRingsNs1488 b (𝒜.β f)) (s : Finset φ) :
    Bounded2 (s.card * (4 * b + 1)) (∏ f ∈ s, mvpolyPolyMvpolyDef_134 (𝒜.β f)) := by
  have h := prod_mem_of_mvpoly_poly_lem_12 s (fun f => mvpolyPolyMvpolyDef_134 (𝒜.β f)) (fun _ => 4 * b + 1) fun f _ => mvpoly_poly_prop_lem_6 (hβ f)
  simpa using h

theorem polynomial_rings_le_lem_68 (g : ℕ) :
    g + (2 * g + 1) * (4 * g + 1) + g * (4 * g + 1) + (g + g * (g * (4 * g + 1)) + g * (g * (4 * g + 1)) + (g + 1)) +
      (4 * g + 1) + g * (4 * g + 1) ≤ 32 * (g + 1) ^ 3 := by
  nlinarith [Nat.zero_le g, Nat.zero_le (g * g), Nat.zero_le (g * g * g)]

variable [Fintype φ]

theorem combinatorics_graph_prop_of_mvpoly_poly_lem_56 {g : ℕ} (hg : M + card φ ≤ g) (hS : PolynomialRingsNs1084 g 𝒜) (hτ : Bounded2 g τ) :
    PolynomialRingsNs1084 (32 * (g + 1) ^ 3) (ArtinGaloisStruct12 𝒜 M τ) := by
  have hN : 𝒜.W.natDegree ≤ g := hS.2.1.1
  have hex : polynomialRingsDef_1234 𝒜 M ≤ 2 * g + 1 := by unfold polynomialRingsDef_1234; omega
  have hw := combinatorics_graph_prop_lem_616 𝒜 hS.2.1
  have hD : Bounded2 g (IsTensorLiouvilleEqPred10 γ σ ν 𝒜.D) := combinatorics_graph_prop_of_mvpoly_poly_lem_26 hS.1
  have hW : ∀ e ≤ polynomialRingsDef_1234 𝒜 M, Bounded2 ((2 * g + 1) * (4 * g + 1)) (polynomialRingsDef_338 𝒜 ^ e) := fun e he =>
    mvpoly_poly_le_lem_296 (Nat.mul_le_mul_right _ (he.trans hex)) (polynomial_rings_prop_of_mvpoly_poly_lem_318 hw e)
  have hB : ∀ s : Finset φ, Bounded2 (g * (4 * g + 1)) (∏ f ∈ s, mvpolyPolyMvpolyDef_134 (𝒜.β f)) := fun s => by
    refine mvpoly_poly_le_lem_296 (Nat.mul_le_mul_right _ ?_) (card_prod_mem_lem_58 𝒜 hS.2.2.2 s)
    have := Finset.card_le_univ s
    omega
  have hT : Bounded2 (g + g * (g * (4 * g + 1)) + g * (g * (4 * g + 1)) + (g + 1)) (mvpolyPolyCoeffDef_24 𝒜 τ) := by
    refine mvpoly_poly_le_lem_296 ?_ (nat_deg_prop_lem_20 𝒜 τ hτ (nat_deg_prop_lem_2 𝒜 hS.2.1) hw)
    have h1 : 𝒜.W.natDegree * (4 * g + 1) ≤ g * (4 * g + 1) := Nat.mul_le_mul_right _ hN
    have h2 := Nat.mul_le_mul_left g h1
    omega
  have hU : Bounded2 (g * (g * (4 * g + 1))) ((polynomialRingsDef_338 𝒜 ^ 𝒜.W.natDegree) ^ (mvpolyPolyDef_1080 𝒜 τ).natDegree) := by
    refine mvpoly_poly_le_lem_296 ?_ (polynomial_rings_prop_of_mvpoly_poly_lem_318 (polynomial_rings_prop_of_mvpoly_poly_lem_318 hw _) _)
    have hm : (mvpolyPolyDef_1080 𝒜 τ).natDegree ≤ g := nat_deg_tot_deg_le_of_mvpoly_poly_lem_8 _ hτ
    exact Nat.mul_le_mul hm (Nat.mul_le_mul_right _ hN)
  have hV : ∀ j ≤ M, Bounded2 (g * (4 * g + 1)) ((-mvpolyPolyMvpolyDef_134 𝒜.W) ^ j) := fun j hj => by
    refine mvpoly_poly_le_lem_296 (Nat.mul_le_mul_right _ ?_) (polynomial_rings_prop_of_mvpoly_poly_lem_318 (mvpoly_poly_tot_deg_eq_lem_20 (mvpoly_poly_prop_lem_6 hS.2.1)) j)
    omega
  have hC : ∀ j, Bounded2 (g * (4 * g + 1)) (mvpolyPolyNatDegDef_2 𝒜 j) := fun j => by
    refine mvpoly_poly_le_lem_296 (Nat.mul_le_mul_right _ ?_) (nat_deg_prop_lem_14 𝒜 hS.2.1 j)
    omega
  refine witt_subspace_prop_lem_654 (polynomial_rings_le_lem_68 g) ⟨?_, mvpoly_poly_prop_lem_186 (by omega), fun f w => mvpoly_poly_coeff_le_lem_94 ?_,
    fun f => mvpoly_poly_coeff_le_lem_94 ?_⟩
  · refine mvpoly_poly_le_lem_296 ?_ (polynomial_rings_prop_of_mvpoly_poly_lem_300 (polynomial_rings_prop_of_mvpoly_poly_lem_300 (polynomial_rings_prop_of_mvpoly_poly_lem_300 hD (hW _ le_rfl)) (hB _)) hT)
    omega
  · rcases w with j | ⟨_ | i, j⟩ | u
    · refine mvpoly_poly_le_lem_296 ?_
        (polynomial_rings_prop_of_mvpoly_poly_lem_300 (polynomial_rings_prop_of_mvpoly_poly_lem_300 (polynomial_rings_prop_of_mvpoly_poly_lem_300 (polynomial_rings_prop_of_mvpoly_poly_lem_300 hD (hW _ (Nat.sub_le _ _))) (hB _)) hT) (hC j))
      omega
    · refine mvpoly_poly_le_lem_296 ?_ (polynomial_rings_prop_of_mvpoly_poly_lem_300 (polynomial_rings_prop_of_mvpoly_poly_lem_300 (polynomial_rings_prop_of_mvpoly_poly_lem_300 (polynomial_rings_prop_of_mvpoly_poly_lem_300 (polynomial_rings_prop_of_mvpoly_poly_lem_300 hD
        (hW _ (Nat.sub_le _ _))) (hB _)) hT) (mvpoly_poly_prop_lem_364 (hS.2.2.2 f) j))
        (hV j (Nat.lt_succ_iff.mp j.isLt)))
      omega
    · refine mvpoly_poly_le_lem_296 ?_ (polynomial_rings_prop_of_mvpoly_poly_lem_300 (polynomial_rings_prop_of_mvpoly_poly_lem_300 (polynomial_rings_prop_of_mvpoly_poly_lem_300 (polynomial_rings_prop_of_mvpoly_poly_lem_300 (hW _ (Nat.sub_le _ _))
        (hB _)) hT) (mvpoly_poly_prop_lem_364 (hS.2.2.1 f i) j)) (hV j (Nat.lt_succ_iff.mp j.isLt)))
      omega
    · refine mvpoly_poly_le_lem_296 ?_ (polynomial_rings_prop_of_mvpoly_poly_lem_300 (polynomial_rings_prop_of_mvpoly_poly_lem_300 (polynomial_rings_prop_of_mvpoly_poly_lem_300 hD (hW _ le_rfl)) (hB _)) hU)
      omega
  · refine mvpoly_poly_le_lem_296 ?_
      (polynomial_rings_prop_of_mvpoly_poly_lem_300 (polynomial_rings_prop_of_mvpoly_poly_lem_300 (polynomial_rings_prop_of_mvpoly_poly_lem_300 (hW _ le_rfl) (hB _)) hT) (mvpoly_poly_prop_lem_6 (hS.2.2.2 f)))
    omega


theorem abelian_heights_le_lem_152 {G G' : ℕ → ℕ} (hL : Lift G G') (g : ℕ) : 32 * (g + 1) ^ 3 ≤ G' g := by
  have hG := hL.1
  have h1 : g + 1 ≤ G^[2] g := hG.up (i := 1) (by simpa using hG.core_arithmetic_le_lem_36 g) (by norm_num)
  have h3 : 3 ≤ G^[2] g := le_trans (by norm_num) (hG.core_arithmetic_le_lem_2840 g)
  have h32 : 32 ≤ G^[3] g := hG.up (le_trans (by norm_num) (hG.core_arithmetic_le_lem_2840 g)) (by norm_num)
  have hp : (g + 1) ^ 3 ≤ G^[3] g := hG.artin_galois_le_of_nat_deg_lem h1 h3
  exact hL.le (hG.tensor_liouville_le_lem_8 h32 hp) (by norm_num)

end CombinatoricsGraphNs44

theorem combinatorics_graph_eq_lem_5748 : CombinatoricsGraphNs44 := by
  intro G G' hL γ σ ν ζ φ _ _ 𝒜 M g τ hg hS hτ
  exact ⟨PolynomialRingsAlgebraNs.ArtinGaloisStruct12 𝒜 M τ, CombinatoricsGraphNs44.witt_subspace_prop_lem_654 (CombinatoricsGraphNs44.abelian_heights_le_lem_152 hL g)
    (CombinatoricsGraphNs44.combinatorics_graph_prop_of_mvpoly_poly_lem_56 𝒜 M τ (by omega) hS hτ), PolynomialRingsAlgebraNs.polynomial_rings_prop_lem_340 𝒜 M τ⟩

end Arithmetic2.V.EffectiveForm.PolynomialRingsNs52
