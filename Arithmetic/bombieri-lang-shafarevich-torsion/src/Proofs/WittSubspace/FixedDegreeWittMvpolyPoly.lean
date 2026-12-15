import Proofs.WittSubspace.FixedDegreeDefsIndex
import Proofs.CoreArithmetic.WittSubspaceNs66CoreArithmeticEqPart5
import Proofs.WittSubspace.IsValidWittAuxiliaryPolyWittSubspaceMono
import Proofs.WittSubspace.WittSubspaceWeightNsWeightMvpolyPoly600

noncomputable section
namespace Arithmetic2.FixedDegree
open MvPolynomial WittJetPolynomials PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 Arithmetic2.WittSubspaceWeightNs10.IsValidWittAuxiliaryPolynomial Arithmetic2.V.WittSubspaceNs66
open Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 (MatrixLinearNs166 wittMvpolyPolyDef_6)

def wittMvpolyPolyDef {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} (hn : 0 < n) (a : Fin n → ℕ)
    (i : Fin n) : MvPolynomial (Fin n) (WittVector p K) :=
  if i = ⟨0, hn⟩ then X i
  else C (a ⟨0, hn⟩ : WittVector p K) * X i - C (a i : WittVector p K) * X ⟨0, hn⟩

private lemma matrix_deriv_eq_of_prime_lem {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} (hn : 0 < n)
    (a : Fin n → ℕ) :
    (Matrix.of fun i j => pderiv j (wittMvpolyPolyDef (p := p) (K := K) hn a i)).det =
      C (a ⟨0, hn⟩ : WittVector p K) ^ (n - 1) := by
  classical
  set z : Fin n := ⟨0, hn⟩ with hz
  have hM : ∀ i j, (Matrix.of fun i j => pderiv j (wittMvpolyPolyDef (p := p) (K := K) hn a i)) i j =
      if i = z then (if j = z then 1 else 0) else
        C (a z : WittVector p K) * (if j = i then 1 else 0) -
          C (a i : WittVector p K) * (if j = z then 1 else 0) := by
    intro i j
    simp only [Matrix.of_apply, wittMvpolyPolyDef, ← hz]
    split_ifs <;> simp_all [pderiv_X, eq_comm]
  rw [Matrix.det_of_isLowerTriangular]
  · rw [Finset.prod_congr rfl fun i _ => hM i i]
    have : ∀ i : Fin n, (if i = z then
        (if i = z then (1 : MvPolynomial (Fin n) (WittVector p K)) else 0)
        else C (a z : WittVector p K) * (if i = i then 1 else 0) -
          C (a i : WittVector p K) * (if i = z then 1 else 0)) =
        if i = z then 1 else C (a z : WittVector p K) := by
      intro i; split_ifs <;> simp_all
    rw [Finset.prod_congr rfl fun i _ => this i, Finset.prod_ite, Finset.prod_const_one, one_mul,
      Finset.prod_const]
    congr 1
    rw [Finset.filter_ne' Finset.univ z, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin]
  · intro i j hij
    rw [hM]
    have hj : j ≠ z := by
      intro h; subst h; exact absurd hij (Nat.not_lt_zero _)
    have hji : j ≠ i := fun h => by subst h; exact lt_irrefl _ hij
    simp [hj, hji]

theorem witt_subspace_prop_of_prime_lem_76 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}
    (hn : 0 < n) (a : Fin n → ℕ) :
    mvpolyPolyWittDef_2 (p := p) (wittMvpolyPolyDef (K := K) hn a) = C ((a ⟨0, hn⟩ : K) ^ (n - 1)) := by
  unfold mvpolyPolyWittDef_2
  rw [matrix_deriv_eq_of_prime_lem, map_pow, map_C]
  simp


section h_step_hyp_17188
variable {σ R : Type} [CommRing R] (w : σ → ℕ)

private def mvpolyPolyDef_848 (x : ℤ) : AddSubgroup (MvPolynomial σ R) where
  carrier := {P | ∀ b ∈ P.support, -x ≤ (Finsupp.weight w b : ℤ)}
  add_mem' := by
    classical
    intro P Q hP hQ b hb
    rcases Finset.mem_union.mp (support_add hb) with h | h
    exacts [hP b h, hQ b h]
  zero_mem' := fun b hb => by simp at hb
  neg_mem' := fun {P} hP b hb => hP b (by rwa [support_neg] at hb)

private def mvpolyPolyDef_876 : FilteredRingGrading (MvPolynomial σ R) where
  F := mvpolyPolyDef_848 w
  one := by
    intro b hb
    rw [← C_1, C_apply] at hb
    rw [Finset.mem_singleton.mp (support_monomial_subset hb)]
    simp
  mul := by
    classical
    intro x y P Q hP hQ b hb
    obtain ⟨c, hc, d, hd, rfl⟩ := Finset.mem_add.mp (support_mul P Q hb)
    have h1 := hP c hc
    have h2 := hQ d hd
    rw [map_add, Nat.cast_add]
    linarith

private lemma mvpoly_poly_mono_eq_zero_lem : Monotone (mvpolyPolyDef_876 (R := R) w).F := fun x y hxy P hP b hb =>
  le_trans (by linarith) (hP b hb)

private lemma witt_subspace_eq_zero_of_mvpoly_poly_lem_16 {N : ℤ} {P : MvPolynomial σ R} (h1 : P ∈ WittSubspaceWeightNs.mvpolyPolyDef_600 w N)
    (h2 : P ∈ mvpolyPolyDef_848 w (-(N + 1))) : P = 0 := by
  by_contra hP
  obtain ⟨b, hb⟩ := Finset.nonempty_of_ne_empty (mt support_eq_empty.1 hP)
  have a1 := h1 b hb
  have a2 := h2 b hb
  linarith

end h_step_hyp_17188

private lemma witt_subspace_mem_lem_392 {A α : Type} [CommRing A] (Ψ : FilteredRingGrading A) (f : α → A) (ω : α → ℤ)
    (hf : ∀ i, f i ∈ Ψ.F (ω i)) (c : α →₀ ℕ) :
    (c.prod fun i e => f i ^ e) ∈ Ψ.F (c.sum fun i e => (e : ℤ) * ω i) := by
  classical
  unfold Finsupp.prod Finsupp.sum
  induction c.support using Finset.induction_on with
  | empty => simpa using Ψ.one
  | insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact Ψ.mul (WittSubspaceWeightNs.witt_subspace_mem_lem_530 Ψ (hf i) (c i)) ih

private lemma witt_subspace_mem_lem_90 {n m : ℕ} {K A : Type} [Field K] [CommRing A] [Algebra K A]
    (Ψ : FilteredRingGrading A) (hK : ∀ k : K, algebraMap K A k ∈ Ψ.F 0)
    (u : Fin n → A) (g : Fin n × Fin m → A) (s : ℤ) (ω : Fin n × Fin m → ℤ)
    (hu : ∀ i, u i ∈ Ψ.F s) (hg : ∀ v, g v ∈ Ψ.F (ω v))
    (b : Fin n × Fin m →₀ ℕ) (c : Fin n →₀ ℕ) (k : K) :
    eval₂ (aeval u).toRingHom g (monomial b (monomial c k)) ∈
      Ψ.F ((c.sum fun _ e => (e : ℤ) * s) + b.sum fun v e => (e : ℤ) * ω v) := by
  rw [eval₂_monomial]
  refine Ψ.mul ?_ (witt_subspace_mem_lem_392 Ψ g ω hg b)
  change aeval u (monomial c k) ∈ _
  rw [aeval_monomial]
  simpa using Ψ.mul (hK k) (witt_subspace_mem_lem_392 Ψ u (fun _ => s) hu c)

private def mvpolyPolyMvpolyDef_316 {n m : ℕ} {K : Type} [Field K]
    (keep : (Fin n × Fin m →₀ ℕ) → (Fin n →₀ ℕ) → Prop) [∀ b c, Decidable (keep b c)]
    (R : ArtinGaloisNs2104 (MvPolynomial (Fin n) K) n m) : ArtinGaloisNs2104 (MvPolynomial (Fin n) K) n m :=
  ∑ b ∈ R.support, monomial b (∑ c ∈ (R.coeff b).support with keep b c,
    monomial c ((R.coeff b).coeff c))

private lemma witt_subspace_eq_of_mvpoly_poly_lem_110 {n m : ℕ} {K : Type} [Field K]
    (keep : (Fin n × Fin m →₀ ℕ) → (Fin n →₀ ℕ) → Prop) [∀ b c, Decidable (keep b c)]
    (R : ArtinGaloisNs2104 (MvPolynomial (Fin n) K) n m) :
    R = mvpolyPolyMvpolyDef_316 keep R + mvpolyPolyMvpolyDef_316 (fun b c => ¬ keep b c) R := by
  unfold mvpolyPolyMvpolyDef_316
  rw [← Finset.sum_add_distrib]
  conv_lhs => rw [R.as_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← map_add, Finset.sum_filter_add_sum_filter_not, ← (R.coeff b).as_sum]

private lemma witt_subspace_prop_of_mvpoly_poly_lem_92 {n m : ℕ} {K A : Type} [Field K] [CommRing A] [Algebra K A]
    (Ψ : FilteredRingGrading A) (hΨ : Monotone Ψ.F) (hK : ∀ k : K, algebraMap K A k ∈ Ψ.F 0)
    (u : Fin n → A) (g : Fin n × Fin m → A) (s : ℤ) (ω : Fin n × Fin m → ℤ)
    (hu : ∀ i, u i ∈ Ψ.F s) (hg : ∀ v, g v ∈ Ψ.F (ω v))
    (keep : (Fin n × Fin m →₀ ℕ) → (Fin n →₀ ℕ) → Prop) [∀ b c, Decidable (keep b c)]
    (R : ArtinGaloisNs2104 (MvPolynomial (Fin n) K) n m) (X : ℤ)
    (hX : ∀ b ∈ R.support, ∀ c ∈ (R.coeff b).support, keep b c →
      ((c.sum fun _ e => (e : ℤ) * s) + b.sum fun v e => (e : ℤ) * ω v) ≤ X) :
    eval₂ (aeval u).toRingHom g (mvpolyPolyMvpolyDef_316 keep R) ∈ Ψ.F X := by
  unfold mvpolyPolyMvpolyDef_316
  rw [eval₂_sum]
  refine AddSubgroup.sum_mem _ fun b hb => ?_
  rw [map_sum, eval₂_sum]
  refine AddSubgroup.sum_mem _ fun c hc => ?_
  obtain ⟨hc, hk⟩ := Finset.mem_filter.1 hc
  exact hΨ (hX b hb c hc hk) (witt_subspace_mem_lem_90 Ψ hK u g s ω hu hg b c _)

private lemma witt_prop_of_prime_mono_lem {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] (Ψ : FilteredRingGrading A)
    (hΨ : Monotone Ψ.F) (m k : ℕ) : WittSubspaceNs514 p Ψ 0 0 m (k : WittVector p A) := by
  induction k with
  | zero => simpa using (WittSubspaceNs514.mvpoly_poly_eq_lem_20 : WittSubspaceNs514 p Ψ 0 0 m (0 : WittVector p A))
  | succ k ih =>
    rw [Nat.cast_succ]
    refine ih.add hΨ fun j _ => ?_
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simpa using Ψ.one
    · rw [WittVector.one_coeff_eq_of_pos _ _ _ hj]
      exact zero_mem _

private lemma witt_subspace_prop_of_witt_prime_lem_24 {p : ℕ} [Fact p.Prime] {K A : Type} [Field K] [CommRing A]
    [CharP A p] [Algebra K A] (Ψ : FilteredRingGrading A) (hΨ : Monotone Ψ.F) {n m : ℕ} (hn : 0 < n)
    (a : Fin n → ℕ) (γ : ℤ) (y : Fin n → WittVector p A) (hy : ∀ i, WittSubspaceNs514 p Ψ 0 γ m (y i))
    (i : Fin n) : WittSubspaceNs514 p Ψ 0 γ m (wittMvpolyPolyDef_6 p K y (wittMvpolyPolyDef hn a i)) := by
  unfold wittMvpolyPolyDef
  split_ifs
  · simpa [wittMvpolyPolyDef_6] using hy i
  · have h1 := (witt_prop_of_prime_mono_lem Ψ hΨ m (a ⟨0, hn⟩)).mul hΨ (hy i)
    have h2 := (witt_prop_of_prime_mono_lem Ψ hΨ m (a i)).mul hΨ (hy ⟨0, hn⟩)
    rw [zero_add] at h1 h2
    simpa [wittMvpolyPolyDef_6, sub_eq_add_neg] using h1.add hΨ (h2.mvpoly_poly_eq_lem_14 hΨ)

private lemma coeff_eq_lem_846 {p : ℕ} {K ι : Type} [CommRing K] (m : ℕ) (l : ι) {j : ℕ}
    (hj : j < m + 1) :
    (threeSiteGhzOrWittVar p (fun _ : ι => m + 1) K l).coeff j = X (⟨(l, j), hj⟩ : ConvexMeasureNs106 fun _ : ι => m + 1) := by
  simp only [PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.threeSiteGhzOrWittVar, WittVector.coeff_mk, hj, ↓reduceDIte]
  rfl

private lemma witt_subspace_eq_lem_1172 {p : ℕ} {K ι : Type} [Field K] (m : ℕ)
    (Q : MatrixLinearNs166 K (m + 1) ι) :
    PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.ev (p := p) K (fun _ : ι => m + 1)
      (threeSiteGhzOrWittVar p (fun _ : ι => m + 1) K) Q = Q := by
  have h : (fun v : ConvexMeasureNs106 (fun _ : ι => m + 1) => (threeSiteGhzOrWittVar p (fun _ : ι => m + 1) K v.1.1).coeff v.1.2) =
      X := funext fun v => coeff_eq_lem_846 m v.1.1 v.2
  simp only [PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.ev, h, aeval_X_left, AlgHom.coe_id, id_eq]

private lemma witt_eq_of_mvpoly_lem_58 {p : ℕ} [Fact p.Prime] {K A B σ : Type} [Field K] [CommRing A]
    [Algebra K A] [CommRing B] [Algebra K B] (φ : A →ₐ[K] B) (y : σ → WittVector p A)
    (P : MvPolynomial σ (WittVector p K)) :
    WittVector.map φ.toRingHom (wittMvpolyPolyDef_6 p K y P) =
      wittMvpolyPolyDef_6 p K (fun i => WittVector.map φ.toRingHom (y i)) P := by
  have h : (WittVector.map (p := p) φ.toRingHom).comp (WittVector.map (algebraMap K A)) =
      WittVector.map (p := p) (algebraMap K B) := by
    ext x j
    simp [WittVector.map_coeff]
  change ((WittVector.map (p := p) φ.toRingHom).comp (eval₂Hom _ y)) P = _
  rw [comp_eval₂Hom, h]
  rfl

private lemma coeff_eq_of_witt_mvpoly_lem_16 {p : ℕ} [Fact p.Prime] {K A σ : Type} [Field K] [CommRing A]
    [Algebra K A] (m : ℕ) (y y' : σ → WittVector p A)
    (h : ∀ i, ∀ j ≤ m, (y i).coeff j = (y' i).coeff j) (P : MvPolynomial σ (WittVector p K))
    (j : ℕ) (hj : j ≤ m) : (wittMvpolyPolyDef_6 p K y P).coeff j = (wittMvpolyPolyDef_6 p K y' P).coeff j := by
  have ht : ∀ z : σ → WittVector p A, WittVector.truncate (m + 1) (wittMvpolyPolyDef_6 p K z P) =
      eval₂Hom ((WittVector.truncate (m + 1)).comp (WittVector.map (algebraMap K A)))
        (fun i => WittVector.truncate (m + 1) (z i)) P := by
    intro z
    change ((WittVector.truncate (m + 1)).comp (eval₂Hom _ z)) P = _
    rw [comp_eval₂Hom]
  have h_step_hyp_19990 : (fun i => WittVector.truncate (m + 1) (y i)) =
      fun i => WittVector.truncate (m + 1) (y' i) := by
    funext i
    ext k
    simp only [WittVector.coeff_truncate]
    exact h i k (by omega)
  have := congrArg (TruncatedWittVector.coeff ⟨j, by omega⟩) ((ht y).trans (h_step_hyp_19990 ▸ (ht y').symm))
  simpa [WittVector.coeff_truncate] using this

private lemma witt_coeff_eq_of_mvpoly_lem_6 {p : ℕ} [Fact p.Prime] {K S α : Type} [Field K]
    [CommRing S] [Algebra K S] (x : α → WittVector p S) (P : MvPolynomial α (WittVector p K)) :
    aeval (fun l => (x l).coeff 0) (P.map (WittVector.constantCoeff (p := p) (R := K))) =
      (wittMvpolyPolyDef_6 p K x P).coeff 0 := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [wittMvpolyPolyDef_6, WittVector.map_coeff]
  | add P Q hP hQ => simp only [map_add, hP, hQ, WittVector.add_coeff_zero]
  | mul_X P i h => simp only [map_X, map_mul, aeval_X, h,
      WittVector.mul_coeff_zero, wittMvpolyPolyDef_6, coe_eval₂Hom, eval₂_X]

private lemma witt_subspace_eq_of_mvpoly_poly_lem_38 {p : ℕ} {K A : Type} [Field K] [CommRing A]
    [Algebra K A] {n M : ℕ} (D w : ℕ) (Δ : MvPolynomial (Fin n) K)
    (η : Fin n × Fin M → ArtinGaloisNs2104 (MvPolynomial (Fin n) K) n M) (q : ArtinGaloisNs2104 (MvPolynomial (Fin n) K) n M)
    (x₀ : Fin n → A) (g y : Fin n × Fin M → A)
    (hη : ∀ v, aeval x₀ Δ ^ (2 * wittMvpolyPolyDef_78 p v) * y v = eval₂ (aeval x₀).toRingHom g (η v))
    (hw : WittJetPolynomials.PolynomialRingsNs1934 (wittMvpolyPolyDef_78 p) w q) :
    eval₂ (aeval x₀).toRingHom g (mvpolyPolyMvpolyDef_190 p K D w Δ η q) = aeval x₀ Δ ^ (2 * w) *
      ∑ b ∈ q.support, aeval x₀ (q.coeff b) *
        (∏ i, x₀ i ^ (D * p ^ M - Finsupp.weight (wittSubspaceDef_192 p i) b)) * ∏ v ∈ b.support, y v ^ b v := by
  unfold mvpolyPolyMvpolyDef_190
  rw [eval₂_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  have val_fld_128 : ∀ v, eval₂ ((aeval x₀ : MvPolynomial (Fin n) K →ₐ[K] A) : _ →+* A) g (η v) =
      aeval x₀ Δ ^ (2 * wittMvpolyPolyDef_78 p v) * y v := fun v => (hη v).symm
  simp only [eval₂_mul, eval₂_C, eval₂_prod, eval₂_pow, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, map_mul, map_prod, map_pow, aeval_X, val_fld_128]
  have mvpoly_poly_tot_deg_le_lem_206 : ∏ v ∈ b.support, (aeval x₀ Δ ^ (2 * wittMvpolyPolyDef_78 p v) * y v) ^ b v =
      aeval x₀ Δ ^ (2 * Finsupp.weight (wittMvpolyPolyDef_78 p) b) * ∏ v ∈ b.support, y v ^ b v := by
    rw [Finset.prod_congr rfl fun v _ => by rw [mul_pow, ← pow_mul], Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum]
    congr 2
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [smul_eq_mul]
    ring
  have deriv_coeff_nat_deg_le_lem_6 : aeval x₀ Δ ^ (2 * w - 2 * Finsupp.weight (wittMvpolyPolyDef_78 p) b) *
      aeval x₀ Δ ^ (2 * Finsupp.weight (wittMvpolyPolyDef_78 p) b) = aeval x₀ Δ ^ (2 * w) := by
    rw [← pow_add, Nat.sub_add_cancel (by have := hw b hb; omega)]
  rw [mvpoly_poly_tot_deg_le_lem_206, ← deriv_coeff_nat_deg_le_lem_6]
  ring

private lemma sum_eq_lem_500 {p : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ)
    (a : CombinatoricsGraphNs4 fun _ : ι => m + 1) :
    Finsupp.weight (fun v : ConvexMeasureNs106 (fun _ : ι => m + 1) => p ^ v.1.2) a = ∑ l, absDef_436 p a l := by
  simp only [absDef_436, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.mul_sum, Finset.sum_ite_eq]
  simp

private lemma mvpoly_poly_mem_lem_200 {σ R : Type} [CommRing R] (w : σ → ℕ) (v : σ) :
    (X v : MvPolynomial σ R) ∈ mvpolyPolyDef_848 w (-(w v : ℤ)) := by
  intro b hb
  change b ∈ (monomial (Finsupp.single v 1) (1 : R)).support at hb
  rw [Finset.mem_singleton.mp (support_monomial_subset hb)]
  simp [Finsupp.weight_apply, Finsupp.sum_single_index]

private lemma mvpoly_poly_mem_lem_208 {σ R : Type} [CommRing R] (w : σ → ℕ) (k : R) :
    (C k : MvPolynomial σ R) ∈ mvpolyPolyDef_848 w 0 := by
  intro b hb
  simp

private lemma sum_eq_lem_1254 {p n m : ℕ} (b : Fin n × Fin m →₀ ℕ) :
    (∑ i, (Finsupp.weight (wittSubspaceDef_192 p i) b : ℤ)) =
      b.sum fun v e => (e : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1) := by
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, Nat.cast_sum, Nat.cast_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.mul_sum]
  simp [wittSubspaceDef_192]

private lemma witt_subspace_prop_of_sum_lem_12 {p n m : ℕ} (b : Fin n × Fin m →₀ ℕ) (z : Fin n) :
    (Finsupp.weight (wittSubspaceDef_192 p z) b : ℤ) =
      b.sum fun v e => (e : ℤ) * (if v.1 = z then (p : ℤ) ^ ((v.2 : ℕ) + 1) else 0) := by
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, Nat.cast_sum, Nat.cast_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [wittSubspaceDef_192]
  split_ifs <;> simp

theorem witt_subspace_prop_of_mvpoly_poly_lem_10 (p : ℕ) [Fact p.Prime] (K ι : Type) [Field K] [CharP K p]
    {n : ℕ} (hn : 0 < n) (e : ι ≃ Fin n) (m D w L : ℕ) (a : ι → ℕ)
    (ha : (a (e.symm ⟨0, hn⟩) : K) ≠ 0) (η : Fin n × Fin m → ArtinGaloisNs2104 (MvPolynomial (Fin n) K) n m)
    (hη : ∀ (A : Type) [CommRing A] [Algebra K A] (x : ArtinGaloisNs1088 p (Fin n) A) (v : Fin n × Fin m),
      (wittMvpolyPolyDef_6 p K x (Matrix.of fun i j =>
          pderiv j (wittMvpolyPolyDef hn (a ∘ e.symm) i)).det).coeff 0 ^ (2 * wittMvpolyPolyDef_78 p v) *
          (x v.1).coeff (v.2 + 1) =
        eval₂ (aeval fun l => (x l).coeff 0).toRingHom
          (fun v' => (wittMvpolyPolyDef_6 p K x (wittMvpolyPolyDef hn (a ∘ e.symm) v'.1)).coeff (v'.2 + 1))
          (η v))
    (q : ArtinGaloisNs2104 (MvPolynomial (Fin n) K) n m) (hq : ∀ b, q.coeff b ∈ IsWittMvpolyPolyLePred30 p K n m)
    (h_step_hyp_57022 : ∀ b ∈ q.support, ∀ i, Finsupp.weight (wittSubspaceDef_192 p i) b ≤ D * p ^ m) (hw : PolynomialRingsNs1934 (wittMvpolyPolyDef_78 p) w q)
    (h_mem_hyp_1406 : ∀ b, (∃ i, Finsupp.weight (wittSubspaceDef_192 p i) b < L * p ^ m) →
      (mvpolyPolyMvpolyDef_190 p K D w (mvpolyPolyWittDef_2 (p := p) (wittMvpolyPolyDef hn (a ∘ e.symm))) η
        q).coeff b = 0) :
    ∀ I ∈ (mvpolyPolyDerivDef_50 p m (threeSiteGhzOrWittVar p (fun _ : ι => m + 1) K)
      (Matrix.of fun l (_ : Unit) => (a l : WittVector p _)) (mvpolyPolyDef_234 p K e m D q)).support,
      absDef_436 p I () + (n - 1) * (L * p ^ m) ≤ n * ((D + 1) * p ^ m) := by
  classical
  have : Fintype ι := Fintype.ofEquiv _ e.symm
  set z : Fin n := ⟨0, hn⟩ with hz
  set f := wittMvpolyPolyDef (p := p) (K := K) hn (a ∘ e.symm) with hf
  set R := mvpolyPolyMvpolyDef_190 p K D w (mvpolyPolyWittDef_2 (p := p) f) η q with hR
  set c : K := (a (e.symm z) : K) ^ (n - 1) with hc
  have hc0 : c ≠ 0 := pow_ne_zero _ ha
  set Q := mvpolyPolyDef_234 p K e m D q with hQ
  have key : ∀ (A : Type) [CommRing A] [Algebra K A] (y : ArtinGaloisNs1088 p ι A),
      algebraMap K A c ^ (2 * w) * PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.ev (p := p) K _ y Q =
        eval₂ (aeval fun i => (y (e.symm i)).coeff 0).toRingHom
          (fun v => (wittMvpolyPolyDef_6 p K (fun i => y (e.symm i)) (f v.1)).coeff (v.2 + 1)) R := by
    intro A _ _ y
    have hΔ : aeval (fun i => (y (e.symm i)).coeff 0) (mvpolyPolyWittDef_2 (p := p) f) =
        algebraMap K A c := by
      rw [hf, witt_subspace_prop_of_prime_lem_76, aeval_C]
      rfl
    have diff_det_eq_of_matrix_lem_6 : (wittMvpolyPolyDef_6 p K (fun i => y (e.symm i))
        (Matrix.of fun i j => pderiv j (f i)).det).coeff 0 = algebraMap K A c := by
      rw [← witt_coeff_eq_of_mvpoly_lem_6]
      exact hΔ
    rw [hR, witt_subspace_eq_of_mvpoly_poly_lem_38 D w _ η q _ _ (fun v => (y (e.symm v.1)).coeff (v.2 + 1))
      (fun v => by rw [hΔ, ← diff_det_eq_of_matrix_lem_6]; exact hη A _ v) hw, hΔ]
    congr 1
    rw [hQ]
    unfold mvpolyPolyDef_234
    rw [map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have h_eq_hyp_9790 : ∀ P : MvPolynomial (Fin n) K,
        PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.ev (p := p) K (fun _ : ι => m + 1) y
          (rename (fun i => polyDef_94 m (e.symm i)) P) =
          aeval (fun i => (y (e.symm i)).coeff 0) P := by
      intro P
      rw [PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.ev, aeval_rename]
      rfl
    have h0 : ∀ i, PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.ev (p := p) K (fun _ : ι => m + 1) y
        (X (polyDef_94 m i)) = (y i).coeff 0 := fun i => by
      rw [PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.ev, aeval_X]
      rfl
    have h1 : ∀ v : ι × Fin m, PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.ev (p := p) K (fun _ : ι => m + 1) y
        (X (mvpolyPolyDef_342 m v)) = (y v.1).coeff (v.2 + 1) := fun v => by
      rw [PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.ev, aeval_X]
      rfl
    rw [map_mul, map_mul, map_prod, map_prod, h_eq_hyp_9790]
    congr 1
    · congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [map_pow, h0]
    · refine Finset.prod_congr rfl fun v _ => ?_
      rw [map_pow, h1]
  set N : ℤ := ((n * ((D + 1) * p ^ m) : ℕ) : ℤ) with hN
  set μ : (Fin n × Fin m →₀ ℕ) → (Fin n →₀ ℕ) → ℤ := fun b c' =>
    (c'.sum fun _ e => (e : ℤ) * 1) + b.sum fun v e => (e : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1)
    with hμ
  set h_le_hyp_11540 := mvpolyPolyMvpolyDef_316 (fun b c' => μ b c' ≤ N) R with h_step_hyp_35234
  set h_le_hyp_11390 := mvpolyPolyMvpolyDef_316 (fun b c' => ¬ μ b c' ≤ N) R with h_step_hyp_22960
  have hsplit : R = h_le_hyp_11540 + h_le_hyp_11390 := witt_subspace_eq_of_mvpoly_poly_lem_110 _ R
  set U := threeSiteGhzOrWittVar p (fun _ : ι => m + 1) K with hU
  set ω : ConvexMeasureNs106 (fun _ : ι => m + 1) → ℕ := fun v => p ^ v.1.2 with hω
  set u : Fin n → MatrixLinearNs166 K (m + 1) ι := fun i => (U (e.symm i)).coeff 0 with hu
  set g : Fin n × Fin m → MatrixLinearNs166 K (m + 1) ι :=
    fun v => (wittMvpolyPolyDef_6 p K (fun i => U (e.symm i)) (f v.1)).coeff (v.2 + 1) with hg
  have h_step_hyp_39754 : ∀ i, WittSubspaceNs514 p (WittSubspaceWeightNs.mvpolyPolyDef_1304 ω) 0 1 m (U (e.symm i)) ∧
      WittSubspaceNs514 p (mvpolyPolyDef_876 ω) 0 (-1) m (U (e.symm i)) := by
    intro i
    constructor <;> intro j hj <;> rw [hU, coeff_eq_lem_846 m _ (by omega)]
    · exact WittSubspaceWeightNs.mvpoly_poly_mono_iff_lem_2 ω (le_of_eq (by simp [hω]))
        (WittSubspaceWeightNs.mvpoly_poly_supp_mem_lem_96 (R := K) ω ⟨(e.symm i, j), (show j < m + 1 by omega)⟩)
    · exact mvpoly_poly_mono_eq_zero_lem ω (le_of_eq (by simp [hω]))
        (mvpoly_poly_mem_lem_200 (R := K) ω ⟨(e.symm i, j), (show j < m + 1 by omega)⟩)
  have h_step_hyp_57480 : ∀ i, WittSubspaceNs514 p (WittSubspaceWeightNs.mvpolyPolyDef_1304 ω) 0 1 m
      (wittMvpolyPolyDef_6 p K (fun i => U (e.symm i)) (f i)) := fun i =>
    witt_subspace_prop_of_witt_prime_lem_24 _ (WittSubspaceWeightNs.mvpoly_poly_mono_iff_lem_2 ω) hn _ 1 _ (fun i => (h_step_hyp_39754 i).1) i
  have h_step_hyp_60494 : ∀ i, WittSubspaceNs514 p (mvpolyPolyDef_876 ω) 0 (-1) m
      (wittMvpolyPolyDef_6 p K (fun i => U (e.symm i)) (f i)) := fun i =>
    witt_subspace_prop_of_witt_prime_lem_24 _ (mvpoly_poly_mono_eq_zero_lem ω) hn _ (-1) _ (fun i => (h_step_hyp_39754 i).2) i
  have hg1 : ∀ v, g v ∈ (WittSubspaceWeightNs.mvpolyPolyDef_1304 (R := K) ω).F ((p : ℤ) ^ ((v.2 : ℕ) + 1)) := fun v => by
    simpa using h_step_hyp_57480 v.1 ((v.2 : ℕ) + 1) (by omega)
  have hg2 : ∀ v, g v ∈ (mvpolyPolyDef_876 (R := K) ω).F (-(p : ℤ) ^ ((v.2 : ℕ) + 1)) := fun v => by
    simpa using h_step_hyp_60494 v.1 ((v.2 : ℕ) + 1) (by omega)
  have hu1 : ∀ i, u i ∈ (WittSubspaceWeightNs.mvpolyPolyDef_1304 (R := K) ω).F 1 := fun i => by
    simpa using (h_step_hyp_39754 i).1 0 (Nat.zero_le _)
  have hu2 : ∀ i, u i ∈ (mvpolyPolyDef_876 (R := K) ω).F (-1) := fun i => by
    simpa using (h_step_hyp_39754 i).2 0 (Nat.zero_le _)
  have hK1 : ∀ k : K, algebraMap K (MatrixLinearNs166 K (m + 1) ι) k ∈ (WittSubspaceWeightNs.mvpolyPolyDef_1304 (R := K) ω).F 0 :=
    fun k => WittSubspaceWeightNs.mvpoly_poly_supp_mem_lem_88 ω k
  have hK2 : ∀ k : K, algebraMap K (MatrixLinearNs166 K (m + 1) ι) k ∈ (mvpolyPolyDef_876 (R := K) ω).F 0 :=
    fun k => mvpoly_poly_mem_lem_208 ω k
  have h_le_hyp_4876 : Q ∈ WittSubspaceWeightNs.mvpolyPolyDef_600 (R := K) ω N := by
    intro b hb
    have h1 := witt_subspace_eq_lem_2078 p K ι n e m D q hq h_step_hyp_57022 b hb
    have h2 : Finsupp.weight ω b ≤ n * ((D + 1) * p ^ m) := by
      rw [hω, sum_eq_lem_500]
      calc ∑ l, absDef_436 p b l ≤ ∑ _l : ι, (D + 1) * p ^ m := Finset.sum_le_sum fun l _ => h1 l
        _ = n * ((D + 1) * p ^ m) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_congr e, Fintype.card_fin,
            smul_eq_mul]
    rw [hN]
    exact_mod_cast h2
  have h_step_hyp_14068 : eval₂ (aeval u).toRingHom g R = algebraMap K _ c ^ (2 * w) * Q := by
    rw [← key _ U, hU, witt_subspace_eq_lem_1172]
  have hle : eval₂ (aeval u).toRingHom g h_le_hyp_11540 ∈ (WittSubspaceWeightNs.mvpolyPolyDef_1304 (R := K) ω).F N :=
    witt_subspace_prop_of_mvpoly_poly_lem_92 _ (WittSubspaceWeightNs.mvpoly_poly_mono_iff_lem_2 ω) hK1 u g 1 _ hu1 hg1 _ R N
      fun b _ c' _ hk => hk
  have h_step_hyp_35860 : eval₂ (aeval u).toRingHom g h_le_hyp_11390 ∈ (WittSubspaceWeightNs.mvpolyPolyDef_1304 (R := K) ω).F N := by
    have h : eval₂ (aeval u).toRingHom g h_le_hyp_11390 =
        algebraMap K _ c ^ (2 * w) * Q - eval₂ (aeval u).toRingHom g h_le_hyp_11540 := by
      rw [← h_step_hyp_14068, hsplit, eval₂_add]
      ring
    rw [h]
    refine sub_mem ?_ hle
    have := (WittSubspaceWeightNs.mvpolyPolyDef_1304 (R := K) ω).mul (hK1 (c ^ (2 * w))) h_le_hyp_4876
    rw [zero_add, map_pow] at this
    exact this
  have h_step_hyp_51184 : eval₂ (aeval u).toRingHom g h_le_hyp_11390 ∈ (mvpolyPolyDef_876 (R := K) ω).F (-(N + 1)) := by
    refine witt_subspace_prop_of_mvpoly_poly_lem_92 _ (mvpoly_poly_mono_eq_zero_lem ω) hK2 u g (-1) _ hu2 hg2 _ R _
      fun b _ c' _ hk => ?_
    have h : ((c'.sum fun _ e => (e : ℤ) * -1) +
        b.sum fun v e => (e : ℤ) * -(p : ℤ) ^ ((v.2 : ℕ) + 1)) = -μ b c' := by
      simp only [hμ, Finsupp.sum, mul_neg, mul_one, Finset.sum_neg_distrib]
      ring
    rw [h]
    rw [not_le] at hk
    linarith
  have h_step_hyp_21316 : eval₂ (aeval u).toRingHom g h_le_hyp_11390 = 0 := witt_subspace_eq_zero_of_mvpoly_poly_lem_16 ω h_step_hyp_35860 h_step_hyp_51184
  set P : ArtinGaloisNs1088 p ι (CoreArithmeticNs16 (MatrixLinearNs166 K (m + 1) ι) fun _ : Unit => m + 1) := fun l =>
    WittVector.map C (U l) + ∑ k : Unit, WittVector.map C ((Matrix.of fun l (_ : Unit) =>
      (a l : WittVector p (MatrixLinearNs166 K (m + 1) ι))) l k) *
        threeSiteGhzOrWittVar p (fun _ : Unit => m + 1) (MatrixLinearNs166 K (m + 1) ι) k with hP
  set τ := PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.ev (p := p) K (fun _ : ι => m + 1) P with hτ
  have h_step_hyp_15906 : mvpolyPolyDerivDef_50 p m U (Matrix.of fun l (_ : Unit) => (a l : WittVector p _)) Q = τ Q := rfl
  set h_eq_hyp_318 : Fin n → CoreArithmeticNs16 (MatrixLinearNs166 K (m + 1) ι) (fun _ : Unit => m + 1) :=
    fun i => (P (e.symm i)).coeff 0 with h_eq_hyp_2704
  set h_step_hyp_26452 : Fin n × Fin m → CoreArithmeticNs16 (MatrixLinearNs166 K (m + 1) ι) (fun _ : Unit => m + 1) :=
    fun v => (wittMvpolyPolyDef_6 p K (fun i => P (e.symm i)) (f v.1)).coeff (v.2 + 1) with h_lt_hyp_1080
  have h_step_hyp_56442 : ∀ v : ConvexMeasureNs106 (fun _ : ι => m + 1), τ (X v) = (P v.1.1).coeff v.1.2 := fun v => by
    rw [hτ, PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.ev, aeval_X]
  have hcomp : ∀ X', τ (eval₂ (aeval (R := K) u).toRingHom g X') =
      eval₂ (aeval (R := K) h_eq_hyp_318).toRingHom h_step_hyp_26452 X' := by
    intro X'
    have h := MvPolynomial.eval₂_comp_left τ.toRingHom (aeval (R := K) u).toRingHom g X'
    rw [show τ (eval₂ (aeval (R := K) u).toRingHom g X') =
      τ.toRingHom (eval₂ (aeval (R := K) u).toRingHom g X') from rfl, h]
    congr 1
    · refine RingHom.ext fun P' => ?_
      change τ (aeval u P') = aeval h_eq_hyp_318 P'
      rw [← AlgHom.comp_apply, comp_aeval]
      congr 2
      funext i
      change τ ((threeSiteGhzOrWittVar p (fun _ : ι => m + 1) K (e.symm i)).coeff 0) = (P (e.symm i)).coeff 0
      rw [coeff_eq_lem_846 m _ (Nat.succ_pos m)]
      exact h_step_hyp_56442 ⟨(e.symm i, 0), Nat.succ_pos m⟩
    · funext v
      change τ.toRingHom ((wittMvpolyPolyDef_6 p K (fun i => U (e.symm i)) (f v.1)).coeff (v.2 + 1)) = _
      rw [← WittVector.map_coeff, witt_eq_of_mvpoly_lem_58 τ]
      refine coeff_eq_of_witt_mvpoly_lem_16 m _ _ (fun i j hj => ?_) _ _ (by omega)
      rw [WittVector.map_coeff, hU, coeff_eq_lem_846 m _ (by omega)]
      exact h_step_hyp_56442 _
  have h_step_hyp_52556 : eval₂ (aeval (R := K) h_eq_hyp_318).toRingHom h_step_hyp_26452 h_le_hyp_11390 = 0 := by rw [← hcomp, h_step_hyp_21316, map_zero]
  have hε : algebraMap K _ c ^ (2 * w) * τ Q = eval₂ (aeval (R := K) h_eq_hyp_318).toRingHom h_step_hyp_26452 h_le_hyp_11540 := by
    rw [key _ P, hsplit, eval₂_add, h_step_hyp_52556, add_zero]
  set h_step_hyp_19216 : ConvexMeasureNs106 (fun _ : Unit => m + 1) → ℕ := fun v => p ^ v.1.2 with h_step_hyp_44956
  set Ψ := WittSubspaceWeightNs.mvpolyPolyDef_1304 (R := MatrixLinearNs166 K (m + 1) ι) h_step_hyp_19216 with hΨ
  have h_mono_hyp_14 : Monotone Ψ.F := WittSubspaceWeightNs.mvpoly_poly_mono_iff_lem_2 h_step_hyp_19216
  have hPb : ∀ l, WittSubspaceNs514 p Ψ 0 1 m (P l) := by
    intro l
    refine WittSubspaceNs514.add h_mono_hyp_14 (fun j _ => ?_) (WittSubspaceNs514.core_arithmetic_prop_lem_8 h_mono_hyp_14 fun k _ => ?_)
    · rw [WittVector.map_coeff]
      exact h_mono_hyp_14 (by positivity) (WittSubspaceWeightNs.mvpoly_poly_supp_mem_lem_88 h_step_hyp_19216 _)
    · have h1 : WittSubspaceNs514 p Ψ 0 1 m (threeSiteGhzOrWittVar p (fun _ : Unit => m + 1) (MatrixLinearNs166 K (m + 1) ι) k) := by
        intro j hj
        rw [coeff_eq_lem_846 m _ (show j < m + 1 by omega)]
        exact h_mono_hyp_14 (le_of_eq (by simp [h_step_hyp_44956]))
          (WittSubspaceWeightNs.mvpoly_poly_supp_mem_lem_96 h_step_hyp_19216 ⟨(k, j), (show j < m + 1 by omega)⟩)
      have h0 := (witt_prop_of_prime_mono_lem Ψ h_mono_hyp_14 m (a l)).mul h_mono_hyp_14 h1
      rw [zero_add] at h0
      simpa [Matrix.of_apply, map_natCast] using h0
  have h_mem_hyp_3148 : ∀ i, h_eq_hyp_318 i ∈ Ψ.F 1 := fun i => by simpa using hPb (e.symm i) 0 (Nat.zero_le _)
  have h_step_hyp_48708 : ∀ k : K, algebraMap K (CoreArithmeticNs16 (MatrixLinearNs166 K (m + 1) ι) fun _ : Unit => m + 1) k ∈ Ψ.F 0 :=
    fun k => by rw [MvPolynomial.algebraMap_apply]; exact WittSubspaceWeightNs.mvpoly_poly_supp_mem_lem_88 h_step_hyp_19216 _
  have h_mem_hyp_1412 : ∀ v, h_step_hyp_26452 v ∈ Ψ.F (if v.1 = z then (p : ℤ) ^ ((v.2 : ℕ) + 1) else 0) := by
    intro v
    split_ifs with core_arithmetic_eq_lem_15176
    · have h : wittMvpolyPolyDef_6 p K (fun i => P (e.symm i)) (f v.1) = P (e.symm z) := by
        rw [core_arithmetic_eq_lem_15176, hf]
        simp [wittMvpolyPolyDef, wittMvpolyPolyDef_6, hz]
      change (wittMvpolyPolyDef_6 p K (fun i => P (e.symm i)) (f v.1)).coeff (v.2 + 1) ∈ _
      rw [h]
      simpa using hPb (e.symm z) ((v.2 : ℕ) + 1) (by omega)
    · have h : wittMvpolyPolyDef_6 p K (fun i => P (e.symm i)) (f v.1) = WittVector.map C
          ((a (e.symm z) : WittVector p (MatrixLinearNs166 K (m + 1) ι)) * U (e.symm v.1) -
            (a (e.symm v.1) : WittVector p (MatrixLinearNs166 K (m + 1) ι)) * U (e.symm z)) := by
        rw [hf]
        simp only [wittMvpolyPolyDef, ← hz, core_arithmetic_eq_lem_15176, ite_false, wittMvpolyPolyDef_6, coe_eval₂Hom, eval₂_X,
          map_natCast, hP, map_sub, map_mul, Function.comp_apply, Finset.univ_unique,
          Finset.sum_singleton, Matrix.of_apply]
        ring
      change (wittMvpolyPolyDef_6 p K (fun i => P (e.symm i)) (f v.1)).coeff (v.2 + 1) ∈ _
      rw [h, WittVector.map_coeff]
      exact WittSubspaceWeightNs.mvpoly_poly_supp_mem_lem_88 h_step_hyp_19216 _
  have hbound : eval₂ (aeval (R := K) h_eq_hyp_318).toRingHom h_step_hyp_26452 h_le_hyp_11540 ∈
      Ψ.F (N - ((n - 1) * (L * p ^ m) : ℕ)) := by
    refine witt_subspace_prop_of_mvpoly_poly_lem_92 Ψ h_mono_hyp_14 h_step_hyp_48708 h_eq_hyp_318 h_step_hyp_26452 1 _ h_mem_hyp_3148 h_mem_hyp_1412 _ R _ fun b hb c' _ hk => ?_
    have core_arithmetic_eq_lem_7230 : ∀ i, L * p ^ m ≤ Finsupp.weight (wittSubspaceDef_192 p i) b := by
      intro i
      by_contra hlt
      exact (mem_support_iff.1 hb) (h_mem_hyp_1406 b ⟨i, not_le.1 hlt⟩)
    have hsum : Finsupp.weight (wittSubspaceDef_192 p z) b + (n - 1) * (L * p ^ m) ≤
        ∑ i, Finsupp.weight (wittSubspaceDef_192 p i) b := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z)]
      refine Nat.add_le_add_left ?_ _
      calc (n - 1) * (L * p ^ m) = ∑ _i ∈ Finset.univ.erase z, L * p ^ m := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
              Fintype.card_fin, smul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum fun i _ => core_arithmetic_eq_lem_7230 i
    have hsum' : (Finsupp.weight (wittSubspaceDef_192 p z) b : ℤ) + ((n - 1) * (L * p ^ m) : ℕ) ≤
        ∑ i, (Finsupp.weight (wittSubspaceDef_192 p i) b : ℤ) := by exact_mod_cast hsum
    rw [← witt_subspace_prop_of_sum_lem_12]
    rw [hμ] at hk
    simp only at hk
    rw [← sum_eq_lem_1254] at hk
    linarith
  intro I hI
  rw [h_step_hyp_15906] at hI
  have coeff_ne_zero_of_val_lem : (eval₂ (aeval (R := K) h_eq_hyp_318).toRingHom h_step_hyp_26452 h_le_hyp_11540).coeff I ≠ 0 := by
    rw [← hε, MvPolynomial.algebraMap_apply, ← map_pow, coeff_C_mul]
    refine mul_ne_zero (pow_ne_zero _ ?_) (mem_support_iff.1 hI)
    exact (map_ne_zero_iff _ (algebraMap K (MatrixLinearNs166 K (m + 1) ι)).injective).2 hc0
  have hmem := hbound I (mem_support_iff.2 coeff_ne_zero_of_val_lem)
  have h_eq_hyp_9288 : Finsupp.weight h_step_hyp_19216 I = absDef_436 p I () := by
    rw [h_step_hyp_44956, sum_eq_lem_500]
    simp
  rw [h_eq_hyp_9288, hN] at hmem
  push_cast at hmem ⊢
  linarith

end Arithmetic2.FixedDegree
