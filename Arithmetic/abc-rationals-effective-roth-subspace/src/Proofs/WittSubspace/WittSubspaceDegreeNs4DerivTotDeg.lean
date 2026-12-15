import Proofs.WittSubspace.WittSubspaceDegreeNs4DegreeAbsSumProd
import Proofs.WittSubspace.ExplicitBoundsVanishingWittSubspaceWitt

noncomputable section

namespace ExplicitBounds.WittSubspaceDegreeNs4

open MvPolynomial WittJetPolynomials

theorem deriv_tot_deg_le_of_mvpoly_poly_lem_30 {σ R : Type} [CommRing R] (i : σ) (P : MvPolynomial σ R) :
    (pderiv i P).totalDegree ≤ P.totalDegree := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
  rw [pderiv_monomial]
  refine (totalDegree_monomial_le _ _).trans ((?_ : _ ≤ _).trans (le_totalDegree hd))
  exact Finsupp.sum_le_sum_index tsub_le_self (fun _ _ => monotone_id) (fun _ _ => rfl)

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {R : Type} [CommRing R]
  [Algebra K R] {s H : ℕ}

omit [CharP K p] in
theorem coeff_eq_of_witt_mvpoly_lem_8 {A σ : Type} [CommRing A] [Algebra K A] (f : R →ₐ[K] A)
    (z : σ → WittVector p A) (w : σ → R) (hz : ∀ i, (z i).coeff 0 = f (w i))
    (Q : MvPolynomial σ (WittVector p K)) :
    (WittSubspaceNs940.wittWittMvpolyDef_12 p K z Q).coeff 0 = f (WittSubspaceNs940.wittMvpolyDef_24 p K w Q) := by
  change WittVector.constantCoeff (WittSubspaceNs940.wittWittMvpolyDef_12 p K z Q) = f.toRingHom
      (WittSubspaceNs940.wittMvpolyDef_24 p K w Q)
  rw [WittSubspaceNs940.wittWittMvpolyDef_12, eval₂_comp_left, WittSubspaceNs940.wittMvpolyDef_24, eval₂_comp_left]
  congr 1
  · ext c
    simp [IsAbelianHeightsLePred24, WittVector.map_coeff]
  · funext i
    simp [hz]

omit [CharP K p] in
private theorem witt_eq_of_mvpoly_lem_16 {A B σ : Type} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    (φ : A →+* B) (hφ : ∀ c, φ (algebraMap K A c) = algebraMap K B c) (z : σ → WittVector p A)
    (Q : MvPolynomial σ (WittVector p K)) :
    WittVector.map φ (WittSubspaceNs940.wittWittMvpolyDef_12 p K z Q) = WittSubspaceNs940.wittWittMvpolyDef_12 p K
        (fun i => WittVector.map φ (z i)) Q := by
  rw [WittSubspaceNs940.wittWittMvpolyDef_12, eval₂_comp_left, WittSubspaceNs940.wittWittMvpolyDef_12]
  congr 1
  ext c n
  simp [IsAbelianHeightsLePred24, WittVector.map_coeff, hφ]

variable (p) (m : ℕ)

def wittDef_62 {S : Type} [CommRing S] (x₀ : S) (v : ℕ → S) : WittVector p S :=
  WittVector.mk p fun k => Nat.casesOn k x₀ v

def IsWittSubspaceLtPred30 {S : Type} [Zero S] (n : ℕ) (v : ℕ → S) : ℕ → S := fun k => if k < n then v k else 0

def IsWittLtPred (R : Type) [CommRing R] (i : Fin s) (n : ℕ) : WittSubspaceNs940.mvpolyPolyDef_128 R s m :=
  if h : n < m then X (i, ⟨n, h⟩) else 0

variable {Φ : WittSubspaceNs940.FinrankSubmoduleMonoStruct K R s H} {g : ℕ} {y : R} {ξ : Fin s → R}

def wittDef_28 (y : R) (ξ : Fin s → R) (n : ℕ) (v : ℕ → WittSubspaceNs940.mvpolyPolyDef_128 R s m) :
    Option (Fin s) → WittVector p (WittSubspaceNs940.mvpolyPolyDef_128 R s m) :=
  fun o => o.elim (wittDef_62 p (C y) (IsWittSubspaceLtPred30 n v)) fun i =>
    wittDef_62 p (C (ξ i)) (IsWittSubspaceLtPred30 n (IsWittLtPred m R i))

def mvpolyPolyDerivDef_40 (E : WittSubspaceNs940.WittSubspaceNs896 p K Φ g y ξ) (o : Option (Fin s)) : R :=
  WittSubspaceNs940.wittMvpolyDef_24 p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv o E.P)

def coeffAbsSumDef_2 (E : WittSubspaceNs940.WittSubspaceNs896 p K Φ g y ξ) (n : ℕ) (v : ℕ → WittSubspaceNs940.mvpolyPolyDef_128 R s m) :
    WittSubspaceNs940.mvpolyPolyDef_128 R s m :=
  -C (E.u ^ p ^ (n + 1)) * (∑ i, C (mvpolyPolyDerivDef_40 p E (some i) ^ p ^ (n + 1)) * IsWittLtPred m R i n +
    (WittSubspaceNs940.wittWittMvpolyDef_12 p K (wittDef_28 p m y ξ n v) E.P).coeff (n + 1))

def absDef_400 (E : WittSubspaceNs940.WittSubspaceNs896 p K Φ g y ξ) : ℕ → ℕ → WittSubspaceNs940.mvpolyPolyDef_128 R s m
  | 0 => fun _ => 0
  | n + 1 => fun k => if k = n then coeffAbsSumDef_2 p m E n (absDef_400 E n) else absDef_400 E n k

def primeCoeffDef_2 (E : WittSubspaceNs940.WittSubspaceNs896 p K Φ g y ξ) (k : ℕ) : WittSubspaceNs940.mvpolyPolyDef_128 R s m :=
  absDef_400 p m E (k + 1) k

variable {p m}

omit [Fact p.Prime] in
theorem prime_coeff_eq_lem_4 {S : Type} [CommRing S] (x₀ : S) (v : ℕ → S) :
    (wittDef_62 p x₀ v).coeff 0 = x₀ :=
  rfl

omit [Fact p.Prime] in
theorem coeff_eq_lem_166 {S : Type} [CommRing S] (x₀ : S) (v : ℕ → S) (k : ℕ) :
    (wittDef_62 p x₀ v).coeff (k + 1) = v k :=
  rfl

private theorem witt_subspace_lt_lem_178 {S : Type} [Zero S] (n : ℕ) (v : ℕ → S) :
    IsWittSubspaceLtPred30 n (IsWittSubspaceLtPred30 n v) = IsWittSubspaceLtPred30 n v := by
  funext k
  simp only [IsWittSubspaceLtPred30]
  split_ifs <;> rfl

omit [CharP K p] in
private theorem witt_subspace_eq_lem_1660 (E : WittSubspaceNs940.WittSubspaceNs896 p K Φ g y ξ) (n : ℕ)
    (v : ℕ → WittSubspaceNs940.mvpolyPolyDef_128 R s m) :
    coeffAbsSumDef_2 p m E n (IsWittSubspaceLtPred30 n v) = coeffAbsSumDef_2 p m E n v := by
  have e : wittDef_28 p m y ξ n (IsWittSubspaceLtPred30 n v) = wittDef_28 p m y ξ n v := by
    funext o
    simp only [wittDef_28, witt_subspace_lt_lem_178]
  simp only [coeffAbsSumDef_2, e]

omit [CharP K p] in
private theorem abs_eq_lem_1188 (E : WittSubspaceNs940.WittSubspaceNs896 p K Φ g y ξ) (n : ℕ) :
    absDef_400 p m E n = IsWittSubspaceLtPred30 n (primeCoeffDef_2 p m E) := by
  induction n with
  | zero => funext k; simp [absDef_400, IsWittSubspaceLtPred30]
  | succ n ih =>
    funext k
    rcases lt_trichotomy k n with h | rfl | h
    · simp [absDef_400, ih, IsWittSubspaceLtPred30, h, h.ne, h.trans n.lt_succ_self]
    · simp [absDef_400, IsWittSubspaceLtPred30, primeCoeffDef_2]
    · simp [absDef_400, ih, IsWittSubspaceLtPred30, h.ne', show ¬k < n by omega, show ¬k < n + 1 by omega]

omit [CharP K p] in
theorem witt_subspace_eq_lem_898 (E : WittSubspaceNs940.WittSubspaceNs896 p K Φ g y ξ) (n : ℕ) :
    primeCoeffDef_2 p m E n = coeffAbsSumDef_2 p m E n (primeCoeffDef_2 p m E) := by
  rw [← witt_subspace_eq_lem_1660, ← abs_eq_lem_1188]
  simp [primeCoeffDef_2, absDef_400]

theorem coeff_le_of_witt_lem_2 (E : WittSubspaceNs940.WittSubspaceNs896 p K Φ g y ξ) {A : Type} [CommRing A]
    [Algebra K A] (f : R →ₐ[K] A) (Y : WittVector p A) (x : Fin s → WittVector p A)
    (hY : Y.coeff 0 = f y) (hx : ∀ i, (x i).coeff 0 = f (ξ i))
    (hP : ∀ j ≤ m,
      (WittSubspaceNs940.wittWittMvpolyDef_12 p K (fun o : Option (Fin s) => o.elim Y x) E.P).coeff j = 0) :
    ∀ n ≤ m, ∀ k < n, Y.coeff (k + 1) =
      eval₂ f.toRingHom (fun v : Fin s × Fin m => (x v.1).coeff (v.2 + 1)) (primeCoeffDef_2 p m E k) := by
  rcases subsingleton_or_nontrivial A with hA | hA
  · intros
    exact Subsingleton.elim _ _
  have : CharP A p := charP_of_injective_algebraMap (algebraMap K A).injective p
  set z : Option (Fin s) → WittVector p A := fun o => o.elim Y x
  set φ : WittSubspaceNs940.mvpolyPolyDef_128 R s m →+* A :=
    eval₂Hom f.toRingHom fun v : Fin s × Fin m => (x v.1).coeff (v.2 + 1)
  have h_step_hyp_47476 : ∀ r, φ (C r) = f r := fun r => by simp [φ]
  have h_step_hyp_18098 : ∀ c, φ (algebraMap K (WittSubspaceNs940.mvpolyPolyDef_128 R s m) c) = algebraMap K A c := by
    intro c
    rw [MvPolynomial.algebraMap_apply, h_step_hyp_47476]
    exact f.commutes c
  have h_step_hyp_15812 : ∀ i n, n < m → φ (IsWittLtPred m R i n) = (x i).coeff (n + 1) := by
    intro i n h
    simp [IsWittLtPred, h, φ]
  have h_step_hyp_49996 : ∀ o, (WittSubspaceNs940.wittWittMvpolyDef_12 p K z (pderiv o E.P)).coeff 0 = f (mvpolyPolyDerivDef_40 p E o) :=
    fun o => coeff_eq_of_witt_mvpoly_lem_8 f _ _ (by rintro (_ | i) <;> simp [z, hY, hx]) _
  intro n
  induction n with
  | zero => intros; omega
  | succ n ih =>
    intro hn k hk
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
    · exact ih (by omega) k hk
    have matrix_linear_mem_lem_1702 : ∀ o, MatrixLinearNs62.mvpoly_poly_eq_lem_4 k (z o) = WittVector.map φ (wittDef_28 p m y ξ k (primeCoeffDef_2 p m E) o) := by
      rintro (_ | i) <;> ext (_ | j)
      · simp [z, MatrixLinearNs62.mvpoly_poly_eq_lem_4, WittVector.map_coeff, wittDef_28, prime_coeff_eq_lem_4, hY, h_step_hyp_47476]
      · simp only [z, MatrixLinearNs62.mvpoly_poly_eq_lem_4, WittVector.coeff_mk, WittVector.map_coeff, wittDef_28, Option.elim,
          coeff_eq_lem_166, IsWittSubspaceLtPred30]
        by_cases h : j < k
        · rw [ite_eq_left (by omega), ite_eq_left h, ih (by omega) j h]
          rfl
        · rw [ite_eq_right (by omega), ite_eq_right h, map_zero]
      · simp [z, MatrixLinearNs62.mvpoly_poly_eq_lem_4, WittVector.map_coeff, wittDef_28, prime_coeff_eq_lem_4, hx, h_step_hyp_47476]
      · simp only [z, MatrixLinearNs62.mvpoly_poly_eq_lem_4, WittVector.coeff_mk, WittVector.map_coeff, wittDef_28, Option.elim,
          coeff_eq_lem_166, IsWittSubspaceLtPred30]
        by_cases h : j < k
        · rw [ite_eq_left (by omega), ite_eq_left h, h_step_hyp_15812 i j (by omega)]
        · rw [ite_eq_right (by omega), ite_eq_right h, map_zero]
    have hT := ExplicitBounds.deriv_coeff_eq_of_witt_mvpoly_lem p (IsAbelianHeightsLePred24 p K A) z E.P k
    change (WittSubspaceNs940.wittWittMvpolyDef_12 p K z E.P).coeff (k + 1) =
      ∑ o, (WittSubspaceNs940.wittWittMvpolyDef_12 p K z (pderiv o E.P)).coeff 0 ^ p ^ (k + 1) * (z o).coeff (k + 1) +
        (WittSubspaceNs940.wittWittMvpolyDef_12 p K (fun o => MatrixLinearNs62.mvpoly_poly_eq_lem_4 k (z o)) E.P).coeff (k + 1) at hT
    rw [hP _ hn, funext matrix_linear_mem_lem_1702, ← witt_eq_of_mvpoly_lem_16 φ h_step_hyp_18098, WittVector.map_coeff, Fintype.sum_option] at hT
    simp only [h_step_hyp_49996, z, Option.elim_none, Option.elim_some] at hT
    have hu : (f E.u * f (mvpolyPolyDerivDef_40 p E none)) ^ p ^ (k + 1) = 1 := by
      rw [← map_mul, mvpolyPolyDerivDef_40, E.val_fld_4278, map_one, one_pow]
    change Y.coeff (k + 1) = φ (primeCoeffDef_2 p m E k)
    rw [witt_subspace_eq_lem_898, coeffAbsSumDef_2]
    simp only [map_mul, map_neg, map_add, map_sum, map_pow, h_step_hyp_47476, h_step_hyp_15812 _ _ (show k < m by omega)]
    linear_combination (-f E.u ^ p ^ (k + 1)) * hT - Y.coeff (k + 1) * hu

end ExplicitBounds.WittSubspaceDegreeNs4
