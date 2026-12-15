module
public import Proofs.WittSubspace.IsValidWittAuxiliaryPolyWittSubspaceNs514

@[expose] public section

noncomputable section
namespace Arithmetic2.WittSubspaceWeightNs10.IsValidWittAuxiliaryPolynomial
open MvPolynomial WittJetPolynomials

namespace WittSubspaceConstructionNs

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem deriv_tot_deg_le_of_mvpoly_poly_lem_30 {σ R : Type} [CommRing R] [DecidableEq σ] (i : σ) (P : MvPolynomial σ R) :
    (pderiv i P).totalDegree ≤ P.totalDegree := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
  rw [pderiv_monomial]
  refine (totalDegree_monomial_le _ _).trans ((?_ : _ ≤ _).trans (le_totalDegree hd))
  exact Finsupp.sum_le_sum_index tsub_le_self (fun _ _ => monotone_id) (fun _ _ => rfl)

variable {R : Type} [CommRing R] [Algebra K R] {s H : ℕ}

theorem abs_sum_prod_mem_lem_28 (Φ : PolynomialRingsLemmasNs K R s H) {x : R} {a : ℕ} (hx : x ∈ Φ.F a) (n : ℕ) : x ^ n ∈ Φ.F (a * n) := by
  induction n with
  | zero => simpa using Φ.one
  | succ n ih => rw [pow_succ, Nat.mul_succ]; exact Φ.mul ih hx

theorem tot_deg_mem_of_witt_mvpoly_lem {σ : Type} [Fintype σ] (Φ : PolynomialRingsLemmasNs K R s H) {x : σ → R} (hx : ∀ i, x i ∈ Φ.F 1)
    (Q : MvPolynomial σ (WittVector p K)) : wittWittMvpolyDef_10 p K x Q ∈ Φ.F Q.totalDegree := by
  classical
  rw [wittWittMvpolyDef_10, eval₂_eq']
  refine Submodule.sum_mem _ fun d hd => ?_
  have hc : ((algebraMap K R).comp WittVector.constantCoeff) (Q.coeff d) ∈ Φ.F 0 := by
    rw [RingHom.comp_apply, Algebra.algebraMap_eq_smul_one]; exact Submodule.smul_mem _ _ Φ.one
  have mvpoly_poly_tot_deg_le_lem_206 : ∀ t : Finset σ, ∏ i ∈ t, x i ^ d i ∈ Φ.F (∑ i ∈ t, d i) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simpa using Φ.one
    | insert j t hj ih =>
      rw [Finset.prod_insert hj, Finset.sum_insert hj]
      exact Φ.mul (by simpa using abs_sum_prod_mem_lem_28 Φ (hx j) (d j)) ih
  have hd' : ∑ i, d i ≤ Q.totalDegree := by
    have := le_totalDegree hd
    rwa [Finsupp.sum_fintype _ _ (by simp)] at this
  exact Φ.mono hd' (by simpa using Φ.mul hc (mvpoly_poly_tot_deg_le_lem_206 Finset.univ))

theorem coeff_eq_of_witt_mvpoly_lem_8 {A σ : Type} [CommRing A] [Algebra K A] (f : R →ₐ[K] A) (z : σ → WittVector p A)
    (w : σ → R) (hz : ∀ i, (z i).coeff 0 = f (w i)) (Q : MvPolynomial σ (WittVector p K)) :
    (wittWittMvpolyDef p K z Q).coeff 0 = f (wittWittMvpolyDef_10 p K w Q) := by
  change WittVector.constantCoeff (wittWittMvpolyDef p K z Q) = f.toRingHom (wittWittMvpolyDef_10 p K w Q)
  rw [wittWittMvpolyDef, eval₂_comp_left, wittWittMvpolyDef_10, eval₂_comp_left]
  congr 1
  · ext c
    simp [IsAbelianHeightsLePred24, WittVector.map_coeff]
  · funext i; simp [hz]

theorem witt_eq_of_mvpoly_lem_16 {A B σ : Type} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B] (φ : A →+* B)
    (hφ : ∀ c, φ (algebraMap K A c) = algebraMap K B c) (z : σ → WittVector p A)
    (Q : MvPolynomial σ (WittVector p K)) :
    WittVector.map φ (wittWittMvpolyDef p K z Q) = wittWittMvpolyDef p K (fun i => WittVector.map φ (z i)) Q := by
  rw [wittWittMvpolyDef, eval₂_comp_left, wittWittMvpolyDef]
  congr 1
  ext c n
  simp [IsAbelianHeightsLePred24, WittVector.map_coeff, hφ]


section Construction
variable (p) (m : ℕ)

def wittDef_62 {S : Type} [CommRing S] (x₀ : S) (v : ℕ → S) : WittVector p S :=
  WittVector.mk p fun k => Nat.casesOn k x₀ v

def IsWittSubspaceLtPred30 {S : Type} [Zero S] (n : ℕ) (v : ℕ → S) : ℕ → S := fun k => if k < n then v k else 0

def IsWittLtPred (R : Type) [CommRing R] (i : Fin s) (n : ℕ) : ArtinGaloisNs2104 R s m :=
  if h : n < m then X (i, ⟨n, h⟩) else 0

variable {Φ : PolynomialRingsLemmasNs K R s H} {g : ℕ} {y : R} {ξ : Fin s → R}

def wittDef_28 (y : R) (ξ : Fin s → R) (n : ℕ) (v : ℕ → ArtinGaloisNs2104 R s m) :
    Option (Fin s) → WittVector p (ArtinGaloisNs2104 R s m) :=
  fun o => o.elim (wittDef_62 p (C y) (IsWittSubspaceLtPred30 n v)) fun i => wittDef_62 p (C (ξ i)) (IsWittSubspaceLtPred30 n (IsWittLtPred m R i))

def mvpolyPolyDerivDef_40 (E : WittSubspaceNs68 p K Φ g y ξ) (o : Option (Fin s)) : R :=
  wittWittMvpolyDef_10 p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv o E.P)

def coeffAbsSumDef_2 (E : WittSubspaceNs68 p K Φ g y ξ) (n : ℕ) (v : ℕ → ArtinGaloisNs2104 R s m) : ArtinGaloisNs2104 R s m :=
  -C (E.u ^ p ^ (n + 1)) * (∑ i, C (mvpolyPolyDerivDef_40 p E (some i) ^ p ^ (n + 1)) * IsWittLtPred m R i n +
    (wittWittMvpolyDef p K (wittDef_28 p m y ξ n v) E.P).coeff (n + 1))

def absDef_400 (E : WittSubspaceNs68 p K Φ g y ξ) : ℕ → ℕ → ArtinGaloisNs2104 R s m
  | 0 => fun _ => 0
  | n + 1 => fun k => if k = n then coeffAbsSumDef_2 p m E n (absDef_400 E n) else absDef_400 E n k

def primeCoeffDef_2 (E : WittSubspaceNs68 p K Φ g y ξ) (k : ℕ) : ArtinGaloisNs2104 R s m := absDef_400 p m E (k + 1) k

variable {p m}

omit [Fact p.Prime] in
theorem prime_coeff_eq_lem_4 {S : Type} [CommRing S] (x₀ : S) (v : ℕ → S) : (wittDef_62 p x₀ v).coeff 0 = x₀ := rfl

omit [Fact p.Prime] in
theorem coeff_eq_lem_166 {S : Type} [CommRing S] (x₀ : S) (v : ℕ → S) (k : ℕ) :
    (wittDef_62 p x₀ v).coeff (k + 1) = v k := rfl

theorem witt_subspace_lt_lem_178 {S : Type} [Zero S] (n : ℕ) (v : ℕ → S) : IsWittSubspaceLtPred30 n (IsWittSubspaceLtPred30 n v) = IsWittSubspaceLtPred30 n v := by
  funext k; simp only [IsWittSubspaceLtPred30]; split_ifs <;> rfl

theorem witt_subspace_eq_lem_1660 (E : WittSubspaceNs68 p K Φ g y ξ) (n : ℕ) (v : ℕ → ArtinGaloisNs2104 R s m) :
    coeffAbsSumDef_2 p m E n (IsWittSubspaceLtPred30 n v) = coeffAbsSumDef_2 p m E n v := by
  have e : wittDef_28 p m y ξ n (IsWittSubspaceLtPred30 n v) = wittDef_28 p m y ξ n v := by
    funext o; simp only [wittDef_28, witt_subspace_lt_lem_178]
  simp only [coeffAbsSumDef_2, e]

theorem abs_eq_lem_1188 (E : WittSubspaceNs68 p K Φ g y ξ) (n : ℕ) : absDef_400 p m E n = IsWittSubspaceLtPred30 n (primeCoeffDef_2 p m E) := by
  induction n with
  | zero => funext k; simp [absDef_400, IsWittSubspaceLtPred30]
  | succ n ih =>
    funext k
    by_cases hk : k = n
    · subst hk; simp [absDef_400, IsWittSubspaceLtPred30, primeCoeffDef_2]
    · have e : absDef_400 p m E (n + 1) k = absDef_400 p m E n k := by simp [absDef_400, hk]
      rw [e, ih]; simp only [IsWittSubspaceLtPred30]
      by_cases h : k < n
      · rw [ite_eq_left h, ite_eq_left (by omega)]
      · rw [ite_eq_right h, ite_eq_right (by omega)]

theorem witt_subspace_eq_lem_898 (E : WittSubspaceNs68 p K Φ g y ξ) (n : ℕ) : primeCoeffDef_2 p m E n = coeffAbsSumDef_2 p m E n (primeCoeffDef_2 p m E) := by
  have e : primeCoeffDef_2 p m E n = coeffAbsSumDef_2 p m E n (absDef_400 p m E n) := by simp [primeCoeffDef_2, absDef_400]
  rw [e, abs_eq_lem_1188, witt_subspace_eq_lem_1660]

theorem coeff_le_of_witt_lem_2 [CharP K p] (hTop : WittMvpolyPolyStruct26 p) (E : WittSubspaceNs68 p K Φ g y ξ) {A : Type}
    [CommRing A] [Algebra K A] (f : R →ₐ[K] A) (Y : WittVector p A) (x : Fin s → WittVector p A)
    (hY : Y.coeff 0 = f y) (hx : ∀ i, (x i).coeff 0 = f (ξ i))
    (hP : ∀ j ≤ m, (wittWittMvpolyDef p K (fun o : Option (Fin s) => o.elim Y x) E.P).coeff j = 0) :
    ∀ n ≤ m, ∀ k < n, Y.coeff (k + 1) =
      eval₂ f.toRingHom (fun v : Fin s × Fin m => (x v.1).coeff (v.2 + 1)) (primeCoeffDef_2 p m E k) := by
  rcases subsingleton_or_nontrivial A with hA | hA
  · intros; exact Subsingleton.elim _ _
  have : CharP A p := charP_of_injective_algebraMap (algebraMap K A).injective p
  set φ : ArtinGaloisNs2104 R s m →+* A := eval₂Hom f.toRingHom (fun v : Fin s × Fin m => (x v.1).coeff (v.2 + 1)) with hφ
  have h_step_hyp_47476 : ∀ r, φ (C r) = f r := fun r => by simp [φ]
  have h_step_hyp_18098 : ∀ c, φ (algebraMap K (ArtinGaloisNs2104 R s m) c) = algebraMap K A c := fun c => by
    rw [MvPolynomial.algebraMap_apply, h_step_hyp_47476]; exact f.commutes c
  have h_step_hyp_15812 : ∀ i n, n < m → φ (IsWittLtPred m R i n) = (x i).coeff (n + 1) := by
    intro i n h; simp [IsWittLtPred, h, φ]
  intro n
  induction n with
  | zero => intros; omega
  | succ n ih =>
    intro hn k hk
    have ih' := ih (by omega)
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
    · exact ih' k hk
    have matrix_linear_mem_lem_1702 : ∀ o, MatrixLinearNs62.mvpoly_poly_eq_lem_4 k ((fun o : Option (Fin s) => o.elim Y x) o) =
        WittVector.map φ (wittDef_28 p m y ξ k (primeCoeffDef_2 p m E) o) := by
      intro o
      ext j
      rcases o with _ | i <;> rcases j with _ | j
      · simp [MatrixLinearNs62.mvpoly_poly_eq_lem_4, WittVector.map_coeff, wittDef_28, prime_coeff_eq_lem_4, hY, h_step_hyp_47476]
      · simp only [MatrixLinearNs62.mvpoly_poly_eq_lem_4, WittVector.coeff_mk, WittVector.map_coeff, wittDef_28, Option.elim, coeff_eq_lem_166, IsWittSubspaceLtPred30]
        by_cases h : j < k
        · rw [ite_eq_left (by omega), ite_eq_left h, ih' j h]; rfl
        · rw [ite_eq_right (by omega), ite_eq_right h, map_zero]
      · simp [MatrixLinearNs62.mvpoly_poly_eq_lem_4, WittVector.map_coeff, wittDef_28, prime_coeff_eq_lem_4, hx, h_step_hyp_47476]
      · simp only [MatrixLinearNs62.mvpoly_poly_eq_lem_4, WittVector.coeff_mk, WittVector.map_coeff, wittDef_28, Option.elim, coeff_eq_lem_166, IsWittSubspaceLtPred30]
        by_cases h : j < k
        · rw [ite_eq_left (by omega), ite_eq_left h, h_step_hyp_15812 i j (by omega)]
        · rw [ite_eq_right (by omega), ite_eq_right h, map_zero]
    have hT := hTop (WittVector p K) A (Option (Fin s)) (IsAbelianHeightsLePred24 p K A) (fun o => o.elim Y x) E.P k
    change (wittWittMvpolyDef p K _ E.P).coeff (k + 1) = ∑ o, (wittWittMvpolyDef p K _ (pderiv o E.P)).coeff 0 ^ p ^ (k + 1) * _ +
      (wittWittMvpolyDef p K (fun o => MatrixLinearNs62.mvpoly_poly_eq_lem_4 k _) E.P).coeff (k + 1) at hT
    rw [hP _ hn, funext matrix_linear_mem_lem_1702, ← witt_eq_of_mvpoly_lem_16 φ h_step_hyp_18098, WittVector.map_coeff, Fintype.sum_option] at hT
    have h_step_hyp_24042 : ∀ o, (wittWittMvpolyDef p K (fun o : Option (Fin s) => o.elim Y x) (pderiv o E.P)).coeff 0 = f (mvpolyPolyDerivDef_40 p E o) :=
      fun o => coeff_eq_of_witt_mvpoly_lem_8 f _ _ (by rintro (_ | i) <;> simp [hY, hx]) _
    simp only [h_step_hyp_24042, Option.elim_none, Option.elim_some] at hT
    have hu : f E.u * f (mvpolyPolyDerivDef_40 p E none) = 1 := by rw [← map_mul, mvpolyPolyDerivDef_40, E.hu, map_one]
    change Y.coeff (k + 1) = φ (primeCoeffDef_2 p m E k)
    rw [witt_subspace_eq_lem_898, coeffAbsSumDef_2, map_mul, map_neg, h_step_hyp_47476, map_add, map_sum]
    simp only [map_mul, h_step_hyp_47476, map_pow, h_step_hyp_15812 _ _ (show k < m by omega)]
    have hq : f E.u ^ p ^ (k + 1) * f (mvpolyPolyDerivDef_40 p E none) ^ p ^ (k + 1) = 1 := by rw [← mul_pow, hu, one_pow]
    linear_combination (-f E.u ^ p ^ (k + 1)) * hT - Y.coeff (k + 1) * hq

end Construction

section Ball
variable {S : Type} [CommRing S] {Φ : FilteredRingGrading S}

omit [Fact p.Prime] in
theorem witt_subspace_prop_of_witt_mono_lem (hΦ : Monotone Φ.F) {α m : ℕ} {γ γ' : ℤ} (h : γ ≤ γ') {a : WittVector p S}
    (ha : WittSubspaceNs514 p Φ α γ m a) : WittSubspaceNs514 p Φ α γ' m a := fun j hj =>
  hΦ (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (ha j hj)

theorem witt_teichmuller_coeff_eq_lem_38 (w : WittVector p S) :
    WittVector.teichmuller p (w.coeff 0) + wittDef_62 p 0 (fun k => w.coeff (k + 1)) = w := by
  ext n
  rw [WittVector.coeff_add_of_disjoint]
  · rcases n with _ | n
    · simp [prime_coeff_eq_lem_4]
    · rw [WittVector.teichmuller_coeff_pos _ _ _ (by omega), coeff_eq_lem_166, zero_add]
  · rintro (_ | n)
    · right; rfl
    · left; exact WittVector.teichmuller_coeff_pos _ _ _ (by omega)

variable [CharP S p]

theorem witt_subspace_prop_of_witt_mono_lem_12 (hW : WittMonoCoeffStruct p) (hΦ : Monotone Φ.F) {α m : ℕ} {γ δ : ℤ} {a b : WittVector p S}
    (ha : WittSubspaceNs514 p Φ α γ m a) (hb : WittSubspaceNs514 p Φ α δ m b) : WittSubspaceNs514 p Φ α (γ + δ) m (a * b) := by
  obtain ⟨B, -, hB⟩ := (hW S Φ α m hΦ).1
  exact (hB _ _).1 (B.mul ((hB _ _).2 ha) ((hB _ _).2 hb))

theorem sum_mem_of_witt_mono_lem (hW : WittMonoCoeffStruct p) (hΦ : Monotone Φ.F) {α m : ℕ} {γ : ℤ} {ι : Type} (t : Finset ι)
    {a : ι → WittVector p S} (ha : ∀ i ∈ t, WittSubspaceNs514 p Φ α γ m (a i)) : WittSubspaceNs514 p Φ α γ m (∑ i ∈ t, a i) := by
  obtain ⟨B, -, hB⟩ := (hW S Φ α m hΦ).1
  exact (hB _ _).1 (AddSubgroup.sum_mem _ fun i hi => (hB _ _).2 (ha i hi))

theorem coeff_sum_mem_of_witt_mono_lem_2 (hW : WittMonoCoeffStruct p) (hΦ : Monotone Φ.F) {α m : ℕ} {ι : Type} (t : Finset ι)
    (a : ι → WittVector p S) {γ τ : ℤ} {j : ℕ} (hj1 : 1 ≤ j) (hjm : j ≤ m)
    (ha : ∀ i ∈ t, WittSubspaceNs514 p Φ α γ m (a i)) (hc : ∀ i ∈ t, (a i).coeff j ∈ Φ.F τ)
    (hτ : (γ - α + α * j) * (p : ℤ) ^ j ≤ τ) : (∑ i ∈ t, a i).coeff j ∈ Φ.F τ := by
  have h1 := hΦ hτ ((hW S Φ α m hΦ).2.2 γ ι t a ha j hj1 hjm)
  have h2 : ∑ i ∈ t, (a i).coeff j ∈ Φ.F τ := AddSubgroup.sum_mem _ hc
  simpa using add_mem h1 h2

theorem witt_subspace_prop_of_witt_mvpoly_lem_42 (hW : WittMonoCoeffStruct p) (hT : MvpolyPolyDerivStruct32) (hΦ : Monotone Φ.F) {α m : ℕ}
    {Λ σ : Type} [CommRing Λ] [Fintype σ] [DecidableEq σ] (c : Λ →+* WittVector p S)
    (hc : ∀ x, WittSubspaceNs514 p Φ α 0 m (c x)) {κ δ g : ℕ} {a h : σ → WittVector p S}
    (ha : ∀ i, WittSubspaceNs514 p Φ α κ m (a i)) (hh : ∀ i, WittSubspaceNs514 p Φ α (-(δ : ℤ)) m (h i))
    (P : MvPolynomial σ Λ) (hP : P.totalDegree ≤ g) :
    WittSubspaceNs514 p Φ α ((κ * g : ℕ) : ℤ) m (eval₂ c a P) ∧
      WittSubspaceNs514 p Φ α ((κ * g : ℕ) - 2 * (δ : ℤ)) m
        (eval₂ c (a + h) P - eval₂ c a P - ∑ i, eval₂ c a (pderiv i P) * h i) := by
  obtain ⟨B, val_fld_3706, hB⟩ := (hW S Φ α m hΦ).1
  have := hT Λ (WittVector p S) σ c B κ δ g a h P val_fld_3706 (fun x => (hB _ _).2 (hc x))
    (fun i => ⟨(hB _ _).2 (ha i), (hB _ _).2 (hh i)⟩) hP
  exact ⟨(hB _ _).1 this.1, (hB _ _).1 this.2⟩

end Ball

section ConvexMeasureNs1734
variable {m g : ℕ} {Φ : PolynomialRingsLemmasNs K R s H} {y : R} {ξ : Fin s → R}

theorem witt_subspace_prop_of_mono_lem_6 [CharP (ArtinGaloisNs2104 R s m) p] (hW : WittMonoCoeffStruct p) (h_le_hyp_942 : MvpolyPolyDerivStruct32)
    (E : WittSubspaceNs68 p K Φ g y ξ) {α : ℕ} (hα : 8 * g ≤ α) {Ψ : FilteredRingGrading (ArtinGaloisNs2104 R s m)} (hΨ : Monotone Ψ.F)
    (h_step_hyp_50958 : ∀ (D : ℕ) r, r ∈ Φ.F D → C r ∈ Ψ.F D)
    (h_step_hyp_36062 : ∀ v : Fin s × Fin m,
      X v ∈ Ψ.F ((α * ((v.2 : ℕ) + 1) - wittSubspaceDef_606 g E.i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1)))
    {j : ℕ} (hj : j < m)
    (ih : ∀ k < j, primeCoeffDef_2 p m E k ∈ Ψ.F ((α * (k + 1) - 3 * g : ℤ) * (p : ℤ) ^ (k + 1))) :
    (wittWittMvpolyDef p K (wittDef_28 p m y ξ j (primeCoeffDef_2 p m E)) E.P).coeff (j + 1) ∈
      Ψ.F ((α * (j + 1) - 5 * g : ℤ) * (p : ℤ) ^ (j + 1)) := by
  classical
  set z := wittDef_28 p m y ξ j (primeCoeffDef_2 p m E) with h_step_hyp_5108
  set a : Option (Fin s) → WittVector p (ArtinGaloisNs2104 R s m) := fun o => WittVector.teichmuller p ((z o).coeff 0)
    with h_step_hyp_44200
  set h : Option (Fin s) → WittVector p (ArtinGaloisNs2104 R s m) := fun o => wittDef_62 p 0 (fun k => (z o).coeff (k + 1))
    with h_step_hyp_46598
  have hz : z = a + h := funext fun o => (witt_teichmuller_coeff_eq_lem_38 (z o)).symm
  have h_step_hyp_21172 : ∀ o, (z o).coeff 0 = C (o.elim y ξ) := by rintro (_ | i) <;> rfl
  have hα' : (8 * g : ℤ) ≤ α := by exact_mod_cast hα
  have hq : (0 : ℤ) ≤ (p : ℤ) ^ (j + 1) := by positivity
  set τ : ℤ := (α * (j + 1) - 5 * g : ℤ) * (p : ℤ) ^ (j + 1) with h_step_hyp_22742
  have hle : ∀ X : ℤ, X ≤ α * (j + 1) - 5 * g → X * (p : ℤ) ^ (j + 1) ≤ τ :=
    fun X hX => mul_le_mul_of_nonneg_right hX hq
  have hj1 : 1 ≤ j + 1 := by omega
  have hjm : j + 1 ≤ m := by omega
  have hc : ∀ α' x, WittSubspaceNs514 p Ψ α' 0 m (IsAbelianHeightsLePred24 p K (ArtinGaloisNs2104 R s m) x) := by
    intro α' x k _
    rw [IsAbelianHeightsLePred24, WittVector.map_coeff, MvPolynomial.algebraMap_apply]
    refine hΨ (by positivity) (h_step_hyp_50958 0 _ ?_)
    rw [Algebra.algebraMap_eq_smul_one]; exact Submodule.smul_mem _ _ Φ.one
  have ha : ∀ α' o, WittSubspaceNs514 p Ψ α' ((1 : ℕ) : ℤ) m (a o) := by
    intro α' o k _
    rcases k with _ | k
    · simp only [h_step_hyp_44200, WittVector.teichmuller_coeff_zero, h_step_hyp_21172]
      have : o.elim y ξ ∈ Φ.F 1 := by rcases o with _ | i; exacts [E.mem.1, E.mem.2.1 i]
      simpa using h_step_hyp_50958 1 _ this
    · rw [h_step_hyp_44200, WittVector.teichmuller_coeff_pos _ _ _ (by omega)]; exact zero_mem _
  have hh : ∀ o, WittSubspaceNs514 p Ψ α (-((3 * g : ℕ) : ℤ)) m (h o) := by
    intro o k hk
    rcases k with _ | k
    · exact zero_mem _
    rw [h_step_hyp_46598, coeff_eq_lem_166]
    rcases o with _ | i
    · change IsWittSubspaceLtPred30 j (primeCoeffDef_2 p m E) k ∈ _
      simp only [IsWittSubspaceLtPred30]
      split_ifs with hkj
      · exact hΨ (le_of_eq (by push_cast; ring)) (ih k hkj)
      · exact zero_mem _
    · change IsWittSubspaceLtPred30 j (IsWittLtPred m R i) k ∈ _
      simp only [IsWittSubspaceLtPred30]
      split_ifs with hkj
      · have hX := h_step_hyp_36062 (i, ⟨k, by omega⟩)
        rw [show IsWittLtPred m R i k = X (i, ⟨k, by omega⟩) by simp [IsWittLtPred, show k < m by omega]]
        refine hΨ ?_ hX
        have : (3 * g : ℤ) ≤ wittSubspaceDef_606 g E.i₀ i := by
          unfold wittSubspaceDef_606; split_ifs <;> push_cast <;> omega
        push_cast
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      · exact zero_mem _
  have h_step_hyp_12132 : ∀ o, (h o).coeff (j + 1) = 0 := by
    intro o
    rw [h_step_hyp_46598, coeff_eq_lem_166]
    rcases o with _ | i
    · change IsWittSubspaceLtPred30 j (primeCoeffDef_2 p m E) j = 0; simp [IsWittSubspaceLtPred30]
    · change IsWittSubspaceLtPred30 j (IsWittLtPred m R i) j = 0; simp [IsWittSubspaceLtPred30]
  have h_tot_deg_le_hyp_60 : E.P.totalDegree ≤ g := E.deg.le
  have IsPolyCoeffNatDegLePred6 : ∀ o, (pderiv o E.P).totalDegree ≤ g := fun o => (deriv_tot_deg_le_of_mvpoly_poly_lem_30 o E.P).trans h_tot_deg_le_hyp_60
  have hI : ∀ Q : MvPolynomial (Option (Fin s)) (WittVector p K), Q.totalDegree ≤ g →
      LinearRecurrenceNs54 Ψ (g : ℤ) m (wittWittMvpolyDef p K a Q) := by
    intro Q hQ k hk
    have := (witt_subspace_prop_of_witt_mvpoly_lem_42 hW h_le_hyp_942 hΨ (α := 0) (IsAbelianHeightsLePred24 p K (ArtinGaloisNs2104 R s m)) (hc 0) (κ := 1) (δ := 0)
      (h := 0) (ha 0) (fun _ k _ => by simp) Q hQ).1 k hk
    simpa [wittWittMvpolyDef] using this
  have hball := (hW (ArtinGaloisNs2104 R s m) Ψ α m hΨ).2.1
  have h_coeff_eq_zero_hyp_4 : (wittWittMvpolyDef p K a E.P).coeff 0 = 0 := by
    rw [coeff_eq_of_witt_mvpoly_lem_8 (IsScalarTower.toAlgHom K R (ArtinGaloisNs2104 R s m)) a (fun o => o.elim y ξ)
      (fun o => by simp [h_step_hyp_44200, h_step_hyp_21172, MvPolynomial.algebraMap_eq]) E.P, E.zero, map_zero]
  have hPa : WittSubspaceNs514 p Ψ α ((g : ℤ) - α) m (wittWittMvpolyDef p K a E.P) := (hball _ _ (hI _ h_tot_deg_le_hyp_60)).2 h_coeff_eq_zero_hyp_4
  set b : Option (Fin s) → WittVector p (ArtinGaloisNs2104 R s m) := fun o => wittWittMvpolyDef p K a (pderiv o E.P) with h_step_hyp_54758
  set tb : Option (Fin s) → WittVector p (ArtinGaloisNs2104 R s m) := fun o => WittVector.teichmuller p ((b o).coeff 0)
    with h_step_hyp_5786
  set vb : Option (Fin s) → WittVector p (ArtinGaloisNs2104 R s m) := fun o => wittDef_62 p 0 (fun k => (b o).coeff (k + 1))
    with h_step_hyp_19916
  have val_prod_le_lem_4 : ∀ o, WittSubspaceNs514 p Ψ α (g : ℤ) m (tb o) := by
    intro o
    refine (hball _ _ fun k hk => ?_).1
    rcases k with _ | k
    · simpa [h_step_hyp_5786] using hI _ (IsPolyCoeffNatDegLePred6 o) 0 (Nat.zero_le _)
    · rw [h_step_hyp_5786, WittVector.teichmuller_coeff_pos _ _ _ (by omega)]; exact zero_mem _
  have hvb : ∀ o, WittSubspaceNs514 p Ψ α ((g : ℤ) - α) m (vb o) := by
    intro o
    refine (hball _ _ (fun k hk => ?_)).2 rfl
    rcases k with _ | k
    · exact zero_mem _
    · rw [h_step_hyp_19916, coeff_eq_lem_166]; exact hI _ (IsPolyCoeffNatDegLePred6 o) (k + 1) hk
  have hR := (witt_subspace_prop_of_witt_mvpoly_lem_42 hW h_le_hyp_942 hΨ (α := α) (IsAbelianHeightsLePred24 p K (ArtinGaloisNs2104 R s m)) (hc α) (κ := 1) (δ := 3 * g)
    (ha α) hh E.P h_tot_deg_le_hyp_60).2
  have hsplit : wittWittMvpolyDef p K z E.P = wittWittMvpolyDef p K a E.P + ∑ o, tb o * h o + ∑ o, vb o * h o +
      (eval₂ (IsAbelianHeightsLePred24 p K (ArtinGaloisNs2104 R s m)) (a + h) E.P - eval₂ (IsAbelianHeightsLePred24 p K (ArtinGaloisNs2104 R s m)) a E.P -
        ∑ o, eval₂ (IsAbelianHeightsLePred24 p K (ArtinGaloisNs2104 R s m)) a (pderiv o E.P) * h o) := by
    have e : ∀ o, eval₂ (IsAbelianHeightsLePred24 p K (ArtinGaloisNs2104 R s m)) a (pderiv o E.P) * h o = tb o * h o + vb o * h o := by
      intro o; rw [← add_mul]; exact congrArg (· * h o) (witt_teichmuller_coeff_eq_lem_38 (b o)).symm
    rw [Finset.sum_congr rfl fun o _ => e o, Finset.sum_add_distrib, hz]
    simp only [wittWittMvpolyDef]
    abel
  rw [hsplit]
  have val_fld_5822 : WittSubspaceNs514 p Ψ α (g : ℤ) m (wittWittMvpolyDef p K a E.P) := witt_subspace_prop_of_witt_mono_lem hΨ (by linarith) hPa
  have val_fld_6406 : WittSubspaceNs514 p Ψ α ((g : ℤ) + -((3 * g : ℕ) : ℤ)) m (∑ o, tb o * h o) :=
    sum_mem_of_witt_mono_lem hW hΨ _ fun o _ => witt_subspace_prop_of_witt_mono_lem_12 hW hΨ (val_prod_le_lem_4 o) (hh o)
  have val_fld_5644 : WittSubspaceNs514 p Ψ α (((g : ℤ) - α) + -((3 * g : ℕ) : ℤ)) m (∑ o, vb o * h o) :=
    sum_mem_of_witt_mono_lem hW hΨ _ fun o _ => witt_subspace_prop_of_witt_mono_lem_12 hW hΨ (hvb o) (hh o)
  have c1 : (wittWittMvpolyDef p K a E.P).coeff (j + 1) ∈ Ψ.F τ :=
    hΨ (hle _ (by push_cast; linarith)) (hPa (j + 1) hjm)
  have c2 : (∑ o, tb o * h o).coeff (j + 1) ∈ Ψ.F τ := by
    refine coeff_sum_mem_of_witt_mono_lem_2 hW hΨ _ _ (γ := (g : ℤ) + -((3 * g : ℕ) : ℤ)) hj1 hjm
      (fun o _ => witt_subspace_prop_of_witt_mono_lem_12 hW hΨ (val_prod_le_lem_4 o) (hh o)) (fun o _ => ?_) (hle _ (by push_cast; linarith))
    rw [h_step_hyp_5786, witt_teichmuller_coeff_eq_lem_30, h_step_hyp_12132, mul_zero]; exact zero_mem _
  have matrix_linear_eq_lem_12938 : (∑ o, vb o * h o).coeff (j + 1) ∈ Ψ.F τ :=
    coeff_sum_mem_of_witt_mono_lem_2 hW hΨ _ _ (γ := ((g : ℤ) - α) + -((3 * g : ℕ) : ℤ)) hj1 hjm
      (fun o _ => witt_subspace_prop_of_witt_mono_lem_12 hW hΨ (hvb o) (hh o))
      (fun o _ => hΨ (hle _ (by push_cast; linarith)) (witt_subspace_prop_of_witt_mono_lem_12 hW hΨ (hvb o) (hh o) (j + 1) hjm))
      (hle _ (by push_cast; linarith))
  have combinatoricsGraphDef_634 := hΨ (hle _ (by push_cast; linarith)) (hR (j + 1) hjm)
  have val_fld_1524 := witt_subspace_prop_of_witt_mono_lem hΨ (γ' := (g : ℤ)) (by push_cast; linarith) hR
  have := coeff_sum_mem_of_witt_mono_lem_2 hW hΨ (Finset.univ : Finset (Fin 4)) ![wittWittMvpolyDef p K a E.P, ∑ o, tb o * h o,
      ∑ o, vb o * h o, eval₂ (IsAbelianHeightsLePred24 p K (ArtinGaloisNs2104 R s m)) (a + h) E.P - eval₂ (IsAbelianHeightsLePred24 p K (ArtinGaloisNs2104 R s m)) a E.P -
        ∑ o, eval₂ (IsAbelianHeightsLePred24 p K (ArtinGaloisNs2104 R s m)) a (pderiv o E.P) * h o] (γ := (g : ℤ)) hj1 hjm
    (by intro i _; fin_cases i
        · exact val_fld_5822
        · exact witt_subspace_prop_of_witt_mono_lem hΨ (by push_cast; linarith) val_fld_6406
        · exact witt_subspace_prop_of_witt_mono_lem hΨ (by push_cast; linarith) val_fld_5644
        · exact val_fld_1524)
    (by intro i _; fin_cases i
        · exact c1
        · exact c2
        · exact matrix_linear_eq_lem_12938
        · exact combinatoricsGraphDef_634)
    (hle _ (by push_cast; linarith))
  simpa [Fin.sum_univ_four, add_assoc] using this

theorem witt_subspace_mem_of_mono_lem_2 [CharP (ArtinGaloisNs2104 R s m) p] (hW : WittMonoCoeffStruct p) (h_le_hyp_942 : MvpolyPolyDerivStruct32)
    (E : WittSubspaceNs68 p K Φ g y ξ) {α : ℕ} (hα : 8 * g ≤ α) {Ψ : FilteredRingGrading (ArtinGaloisNs2104 R s m)} (hΨ : Monotone Ψ.F)
    (h_step_hyp_50958 : ∀ (D : ℕ) r, r ∈ Φ.F D → C r ∈ Ψ.F D)
    (h_step_hyp_36062 : ∀ v : Fin s × Fin m,
      X v ∈ Ψ.F ((α * ((v.2 : ℕ) + 1) - wittSubspaceDef_606 g E.i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1)))
    (hg : 0 < g) (j : ℕ) (hj : j < m) :
    C (E.M' ^ p ^ (j + 1)) * primeCoeffDef_2 p m E j ∈ Ψ.F ((α * (j + 1) - 4 * g : ℤ) * (p : ℤ) ^ (j + 1)) ∧
      primeCoeffDef_2 p m E j ∈ Ψ.F ((α * (j + 1) - 3 * g : ℤ) * (p : ℤ) ^ (j + 1)) := by
  induction j using Nat.strong_induction_on with
  | _ j IH =>
  have hT := witt_subspace_prop_of_mono_lem_6 hW h_le_hyp_942 E hα hΨ h_step_hyp_50958 h_step_hyp_36062 hj fun k hk => (IH k hk (by omega)).2
  have hx1 : ∀ o : Option (Fin s), o.elim y ξ ∈ Φ.F 1 := by
    rintro (_ | i); exacts [E.mem.1, E.mem.2.1 i]
  have polynomial_rings_eq_lem_5442 : ∀ o, mvpolyPolyDerivDef_40 p E o ∈ Φ.F (g - 1) := fun o =>
    Φ.mono (by have := deriv_tot_deg_le_of_mvpoly_poly_lem_30 o E.P; have := E.deg; omega) (tot_deg_mem_of_witt_mvpoly_lem Φ hx1 _)
  have hM : E.M ∈ Φ.F g := neg_mem (Φ.mono (by omega) (Φ.mul E.mem.2.2.1 (polynomial_rings_eq_lem_5442 (some E.i₀))))
  have hw : -E.u' ∈ Φ.F 1 := neg_mem E.mem.2.2.2
  have h_det_hyp_42 : E.M' * E.u = -E.u' := by
    have := E.hu; simp only [WittSubspaceNs68.M']; linear_combination (-E.u') * this
  have h_le_hyp_6800 : E.M * E.M' = 1 := by
    have h1 := E.hu; have h2 := E.hu'; simp only [WittSubspaceNs68.M, WittSubspaceNs68.M']
    linear_combination (E.u' * wittWittMvpolyDef_10 p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv (some E.i₀) E.P)) * h1 + h2
  set q := p ^ (j + 1) with h_step_hyp_4582
  have hq : (0 : ℤ) ≤ (p : ℤ) ^ (j + 1) := by positivity
  set S := ∑ i, C (mvpolyPolyDerivDef_40 p E (some i) ^ q) * IsWittLtPred m R i j
  set T := (wittWittMvpolyDef p K (wittDef_28 p m y ξ j (primeCoeffDef_2 p m E)) E.P).coeff (j + 1)
  have key : C (E.M' ^ q) * primeCoeffDef_2 p m E j = -(C ((-E.u') ^ q) * (S + T)) := by
    rw [witt_subspace_eq_lem_898, coeffAbsSumDef_2, ← h_det_hyp_42, mul_pow, map_mul]; ring
  have hS : C ((-E.u') ^ q) * S ∈ Ψ.F ((α * (j + 1) - 4 * g : ℤ) * (p : ℤ) ^ (j + 1)) := by
    rw [Finset.mul_sum]
    refine AddSubgroup.sum_mem _ fun i _ => ?_
    rw [← mul_assoc, ← map_mul, ← mul_pow]
    have hX := h_step_hyp_36062 (i, ⟨j, hj⟩)
    rw [show IsWittLtPred m R i j = X (i, ⟨j, hj⟩) by simp [IsWittLtPred, hj]]
    by_cases hi : i = E.i₀
    · subst hi
      have h1 : -E.u' * mvpolyPolyDerivDef_40 p E (some E.i₀) = -1 := by
        have := E.hu'; simp only [mvpolyPolyDerivDef_40]; linear_combination -this
      rw [h1]
      have hC := h_step_hyp_50958 _ _ (abs_sum_prod_mem_lem_28 Φ (neg_mem Φ.one) q)
      refine hΨ (le_of_eq ?_) (Ψ.mul hC hX)
      simp [wittSubspaceDef_606]
    · have hC := h_step_hyp_50958 _ _ (abs_sum_prod_mem_lem_28 Φ (Φ.mono (show 1 + (g - 1) ≤ 4 * g by omega) (Φ.mul hw (polynomial_rings_eq_lem_5442 (some i)))) q)
      refine hΨ (le_of_eq ?_) (Ψ.mul hC hX)
      simp only [wittSubspaceDef_606, ite_eq_right hi, h_step_hyp_4582]; push_cast; ring
  have h_step_hyp_98 : C ((-E.u') ^ q) * T ∈ Ψ.F ((α * (j + 1) - 4 * g : ℤ) * (p : ℤ) ^ (j + 1)) := by
    have hC := h_step_hyp_50958 _ _ (abs_sum_prod_mem_lem_28 Φ hw q)
    refine hΨ ?_ (Ψ.mul hC hT)
    have hg' : (1 : ℤ) ≤ g := by exact_mod_cast hg
    rw [h_step_hyp_4582]; push_cast; nlinarith
  have h1 : C (E.M' ^ q) * primeCoeffDef_2 p m E j ∈ Ψ.F ((α * (j + 1) - 4 * g : ℤ) * (p : ℤ) ^ (j + 1)) := by
    have := add_mem hS h_step_hyp_98
    rw [← mul_add] at this
    rw [key]; exact neg_mem this
  refine ⟨h1, ?_⟩
  have e : primeCoeffDef_2 p m E j = C (E.M ^ q) * (C (E.M' ^ q) * primeCoeffDef_2 p m E j) := by
    rw [← mul_assoc, ← map_mul, ← mul_pow, h_le_hyp_6800, one_pow, map_one, one_mul]
  rw [e]
  refine hΨ (le_of_eq ?_) (Ψ.mul (h_step_hyp_50958 _ _ (abs_sum_prod_mem_lem_28 Φ hM q)) h1)
  rw [h_step_hyp_4582]; push_cast; ring

end ConvexMeasureNs1734

end WittSubspaceConstructionNs

open WittSubspaceConstructionNs in
theorem witt_subspace_eq_of_prime_lem (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] : WittSubspaceConstructionNs p K := by
  intro hW h_le_hyp_942 hTop h_step_hyp_43194 s g H m R _ _ Φ y ξ E hg
  refine ⟨fun j => primeCoeffDef_2 p m E j, fun α hα j => ?_, fun A _ _ f Y x hY hx hP j =>
    coeff_le_of_witt_lem_2 hTop E f Y x hY hx hP (j + 1) j.isLt j (Nat.lt_succ_self _)⟩
  obtain ⟨Ψ, h_mono_hyp_14, hΨ, h_step_hyp_50958, h_step_hyp_36062⟩ := h_step_hyp_43194 s H m g α R Φ E.i₀
  rcases subsingleton_or_nontrivial R with hR | hR
  · have : Subsingleton (ArtinGaloisNs2104 R s m) := ⟨fun a b => by ext; exact Subsingleton.elim _ _⟩
    exact (hΨ _ _).1 (by rw [Subsingleton.elim (C _ * _) 0]; exact zero_mem _)
  have : CharP (ArtinGaloisNs2104 R s m) p := charP_of_injective_algebraMap (algebraMap K (ArtinGaloisNs2104 R s m)).injective p
  exact (hΨ _ _).1 (witt_subspace_mem_of_mono_lem_2 hW h_le_hyp_942 E hα h_mono_hyp_14 h_step_hyp_50958 h_step_hyp_36062 hg j j.isLt).1

end Arithmetic2.WittSubspaceWeightNs10.IsValidWittAuxiliaryPolynomial
