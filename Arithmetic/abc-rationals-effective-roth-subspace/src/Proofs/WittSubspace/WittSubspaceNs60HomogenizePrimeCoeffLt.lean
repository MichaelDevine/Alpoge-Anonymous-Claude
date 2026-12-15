import Proofs.WittSubspace.WittSubspaceNs60HelpersWittSubspaceMem
import Proofs.ArtinGalois.WittSubspaceNs60WittCoeff4
import Proofs.WittSubspace.WittSubspaceNs60SubstitutionMvpolyPolyEq
import Proofs.MatrixLinear.PolynomialRingsNs940PointMatrixLinearMem
import Proofs.CoreArithmetic.ExplicitBoundsWittMvpolyPoly
import Proofs.MatrixLinear.WittSubspaceNs1048SuppSumMem

noncomputable section

namespace ExplicitBounds.WittSubspaceNs612.WittSubspaceNs60

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial
open WittSubspaceNs940 (WittMvpolyPolyStruct12 wittMvpolyPolyDef_6 matrixLinearDef_40 coeffDef_18 SubmoduleCoeffStruct4)

section PolynomialRingsNs2322

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}

private def IsPrimeCoeffLtPred {ι : Type} (hn : 0 < n) (l : ι) : ConvexMeasureNs106 fun _ : ι => n := ⟨(l, 0), hn⟩

omit [Fact p.Prime] in
private theorem coeff_eq_lem_426 {ι : Type} (hn : 0 < n) (l : ι) :
    (threeSiteGhzOrWittVar p (fun _ : ι => n) K l).coeff 0 = X (IsPrimeCoeffLtPred hn l) := by
  simp [threeSiteGhzOrWittVar, hn, IsPrimeCoeffLtPred]

omit [Fact p.Prime] in
private theorem coeff_eq_lem_118 {ι S : Type} [CommRing S] [Algebra K S] (hn : 0 < n)
    (x : ArtinGaloisNs1088 p ι S) (l : ι) : ev K _ x ((threeSiteGhzOrWittVar p (fun _ : ι => n) K l).coeff 0) = (x l).coeff 0 := by
  rw [coeff_eq_lem_426 hn]
  exact ideal_eq_lem_354 (K := K) x _

theorem artin_galois_eq_lem_1330 {ι S : Type} [CommRing S] [Algebra K S] [CharP S p] (hn : 0 < n)
    (x : ArtinGaloisNs1088 p ι S) (l : ι) : ev K _ x (wittMvpolyPolyDef_44 p K n l) = wittCoeffDef_4 p n S (x l) := by
  rw [wittMvpolyPolyDef_44, map_pow, coeff_eq_lem_118 hn, coeff_eq_of_witt_lem_56]

theorem artin_galois_mem_lem_290 {ι : Type} (hn : 0 < n) (ω : ι → ℝ) (l : ι) :
    wittMvpolyPolyDef_44 p K n l ∈ IsSubmoduleAbsLePred p (fun _ : ι => n) K ω (ω l) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [wittMvpolyPolyDef_44, coeff_eq_lem_426 hn, X_pow_eq_monomial]
  refine supp_iff_lem_50.2 fun a ha => le_of_eq ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), deg_ne_lem, Finsupp.weight_apply,
    Finsupp.sum_single_index (by simp)]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn.ne'
  simp only [val_iff_lem_160, IsPrimeCoeffLtPred, nsmul_eq_mul, add_tsub_cancel_right, zero_add, pow_one]
  push_cast
  field_simp
  ring

theorem artin_galois_le_lem_1382 {ι : Type} (hn : 0 < n) (l : ι) :
    wittMvpolyPolyDef_44 p K n l ∈ IsSubmoduleAbsLePred p (fun _ : ι => n) K 1 1 :=
  artin_galois_mem_lem_290 hn 1 l

theorem artin_galois_mem_lem_1048 {ι : Type} {ω : ι → ℝ} {A : WittMvpolyPolyStruct12 K n ι} {c t₀ : ℝ}
    (hω : ∀ l, ω l ≤ t₀) (h : A ∈ submoduleAbsDef_16 p _ K 1 c) : A ∈ IsSubmoduleAbsLePred p _ K ω (t₀ * c) := by
  refine PolynomialRingsNs940.matrix_linear_mem_lem_974 (ω' := fun _ => t₀) hω le_rfl
    (supp_iff_lem_50.2 fun a ha => le_of_eq ?_)
  rw [← supp_iff_lem_32.1 h a ha]
  simp only [deg_ne_lem, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, nsmul_eq_mul, Pi.one_apply]
  exact Finset.sum_congr rfl fun v _ => by ring

theorem coeff_eq_of_witt_mvpoly_lem_10 {α ι S : Type} [CommRing S] [Algebra K S] (hn : 0 < n)
    (e : α → ι) (x : ArtinGaloisNs1088 p ι S) (F : MvPolynomial α (WittVector p K)) :
    ev K _ x ((wittMvpolyPolyDef_6 p K (fun a => threeSiteGhzOrWittVar p (fun _ : ι => n) K (e a)) F).coeff 0) =
      (wittMvpolyPolyDef_6 p K (x ∘ e) F).coeff 0 := by
  have h : ((ev K (fun _ : ι => n) x).toRingHom.comp WittVector.constantCoeff).comp
        (wittMvpolyPolyDef_6 p K (fun a => threeSiteGhzOrWittVar p (fun _ : ι => n) K (e a))) =
      WittVector.constantCoeff.comp (wittMvpolyPolyDef_6 p K (x ∘ e)) := by
    refine ringHom_ext (fun c => ?_) fun a => ?_
    · simp [wittMvpolyPolyDef_6, WittVector.map_coeff]
    · simp [wittMvpolyPolyDef_6, coeff_eq_lem_118 hn]
  exact DFunLike.congr_fun h F

theorem witt_eq_of_mvpoly_lem_66 {γ α S : Type} [CommRing S] [Algebra K S]
    (c : γ → WittVector p K) (x : α → WittVector p S) (F : MvPolynomial (γ ⊕ α) ℤ) :
    wittMvpolyPolyDef_6 p K x (specialize c F) =
      mvpolyPolyDef_56 (fun g => WittVector.map (algebraMap K S) (c g)) x F := by
  have h : (wittMvpolyPolyDef_6 p K x).comp (aeval (Sum.elim (fun g => C (c g)) X) :
        MvPolynomial (γ ⊕ α) ℤ →ₐ[ℤ] MvPolynomial α (WittVector p K)).toRingHom =
      mvpolyPolyDef_56 (fun g => WittVector.map (algebraMap K S) (c g)) x :=
    ringHom_ext (fun r => by simp) fun l => by cases l <;> simp [wittMvpolyPolyDef_6, mvpolyPolyDef_56]
  exact DFunLike.congr_fun h F

theorem coeff_eq_of_mvpoly_poly_lem_286 {ι S : Type} [CommRing S] [Algebra K S] [CharP S p] (hn : 0 < n)
    (x : ArtinGaloisNs1088 p ι S) (h : MvPolynomial ι K) :
    ev K _ x (IsPolynomialRingsExistsPred102 p (fun _ : ι => n) K h) = aeval (fun l => wittCoeffDef_4 p n S (x l)) h := by
  have : (ev K _ x).comp (IsPolynomialRingsExistsPred102 p (fun _ : ι => n) K) = aeval fun l => wittCoeffDef_4 p n S (x l) := by
    refine algHom_ext fun l => ?_
    rw [AlgHom.comp_apply, IsPolynomialRingsExistsPred102, aeval_X, aeval_X]
    exact artin_galois_eq_lem_1330 hn x l
  exact DFunLike.congr_fun this h

theorem coeff_mem_of_witt_mvpoly_lem_10 [CharP K p] {α : Type} (hn : 0 < n)
    (F : MvPolynomial α (WittVector p K)) :
    (wittMvpolyPolyDef_6 p K (fun a => threeSiteGhzOrWittVar p (fun _ : α => n) K a) F).coeff 0 ^ p ^ (n - 1) ∈
      IsSubmoduleAbsLePred p (fun _ : α => n) K 1 F.totalDegree := by
  have h : (wittMvpolyPolyDef_6 p K (fun a => threeSiteGhzOrWittVar p (fun _ : α => n) K a) F).coeff 0 ^ p ^ (n - 1) =
      eval₂ ((wittCoeffDef_4 p n (WittMvpolyPolyStruct12 K n α)).comp
          (WittVector.map (algebraMap K (WittMvpolyPolyStruct12 K n α))))
        (fun a => wittMvpolyPolyDef_44 p K n a) F := by
    rw [← coeff_eq_of_witt_lem_56, wittMvpolyPolyDef_6, coe_eval₂Hom, eval₂_comp_left]
    rfl
  rw [h, eval₂_eq]
  refine Submodule.sum_mem _ fun a ha => ?_
  have hc : ((wittCoeffDef_4 p n (WittMvpolyPolyStruct12 K n α)).comp
      (WittVector.map (algebraMap K (WittMvpolyPolyStruct12 K n α)))) (F.coeff a) =
        C ((F.coeff a).coeff 0 ^ p ^ (n - 1)) := by
    simp [coeff_eq_of_witt_lem_56, WittVector.map_coeff]
  rw [hc, C_mul']
  refine Submodule.smul_mem _ _ (witt_subspace_mem_lem_182
    (ExplicitBounds.WittSubspaceNs1048.sum_prod_mem_lem_224 _ _ (fun l => (a l : ℝ) * 1)
      fun l _ => abs_mem_lem_232 (artin_galois_le_lem_1382 hn l) _) ?_)
  simp only [mul_one]
  exact_mod_cast le_totalDegree ha

end PolynomialRingsNs2322

section Homogenize

variable {K : Type} [Field K] {σ : Type}

def mvpolyPolyDef_10 (e : ℕ) (h : MvPolynomial σ K) : MvPolynomial (Option σ) K :=
  ∑ a ∈ h.support, monomial (a.mapDomain some + Finsupp.single none (e - a.degree)) (h.coeff a)

private theorem deg_le_of_mvpoly_poly_lem_6 {e : ℕ} {h : MvPolynomial σ K} (he : h.totalDegree ≤ e)
    {a : σ →₀ ℕ} (ha : a ∈ h.support) : a.degree ≤ e := by
  rw [Finsupp.degree_apply]
  exact (le_totalDegree ha).trans he

theorem polynomial_rings_le_of_poly_lem {e : ℕ} {h : MvPolynomial σ K}
    (he : h.totalDegree ≤ e) : (mvpolyPolyDef_10 e h).IsHomogeneous e :=
  IsHomogeneous.sum _ _ _ fun a ha => isHomogeneous_monomial _ (by
    have := deg_le_of_mvpoly_poly_lem_6 he ha
    rw [map_add, Finsupp.degree_mapDomain, Finsupp.degree_single]
    omega)

theorem artin_galois_eq_of_mvpoly_poly_lem_270 {S : Type} [CommRing S] [Algebra K S] {e : ℕ}
    {h : MvPolynomial σ K} (he : h.totalDegree ≤ e) (x : Option σ → S) (t : σ → S)
    (hx : ∀ l, x (some l) = x none * t l) : aeval x (mvpolyPolyDef_10 e h) = x none ^ e * aeval t h := by
  conv_rhs => rw [h.as_sum]
  rw [mvpolyPolyDef_10, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hd := deg_le_of_mvpoly_poly_lem_6 he ha
  rw [aeval_monomial, aeval_monomial,
    Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
    Finsupp.prod_mapDomain_index_inj (Option.some_injective σ),
    Finsupp.prod_single_index (h := fun i k => x i ^ k) (pow_zero _)]
  simp only [hx, mul_pow]
  rw [Finsupp.prod_mul]
  have hp : (a.prod fun _ k => x none ^ k) = x none ^ a.degree := by
    rw [Finsupp.prod, Finset.prod_pow_eq_pow_sum, Finsupp.degree_apply]
  rw [hp]
  calc _ = x none ^ (a.degree + (e - a.degree)) *
        ((algebraMap K S) (h.coeff a) * a.prod fun l k => t l ^ k) := by ring
    _ = _ := by rw [Nat.add_sub_cancel' hd]

theorem artin_galois_ne_zero_of_mvpoly_poly_lem_42 {e : ℕ} {h : MvPolynomial σ K} (he : h.totalDegree ≤ e)
    (h0 : h ≠ 0) : mvpolyPolyDef_10 e h ≠ 0 := by
  intro H
  have := artin_galois_eq_of_mvpoly_poly_lem_270 (S := MvPolynomial σ K) he (fun o => Option.elim o 1 X) X
    (fun l => by simp)
  simp only [H, map_zero, Option.elim_none, one_pow, one_mul, aeval_X_left_apply] at this
  exact h0 this.symm

end Homogenize

section System

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}

theorem artin_galois_prop_of_witt_mvpoly_lem_6 {α β : Type} {den : MvPolynomial α (WittVector p K)}
    {num : β → MvPolynomial α (WittVector p K)} {A : WittMvpolyPolyStruct12 K n (α ⊕ β)}
    (h : ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra K S] (x : ArtinGaloisNs1088 p (α ⊕ β) S),
      (wittMvpolyPolyDef_6 p K (x ∘ Sum.inl) den).coeff 0 ≠ 0 →
      (∀ l, wittMvpolyPolyDef_6 p K (x ∘ Sum.inl) den * x (.inr l) =
        wittMvpolyPolyDef_6 p K (x ∘ Sum.inl) (num l)) →
      ev K _ x A = 0) :
    SubmoduleCoeffStruct4 p K n den num A := by
  intro S _ _ x h0 hrel
  let j : S →ₐ[K] AlgebraicClosure S := IsScalarTower.toAlgHom K S (AlgebraicClosure S)
  have hj : Function.Injective j := j.toRingHom.injective
  have mvpoly_poly_coeff_eq_lem_106 : ∀ F, wittMvpolyPolyDef_6 p K (ArtinGaloisNs1088.map (j : S →+* AlgebraicClosure S) x ∘ Sum.inl) F =
      WittVector.map (j : S →+* AlgebraicClosure S) (wittMvpolyPolyDef_6 p K (x ∘ Sum.inl) F) := by
    intro F
    have : wittMvpolyPolyDef_6 p K (ArtinGaloisNs1088.map (j : S →+* AlgebraicClosure S) x ∘ Sum.inl) =
        (WittVector.map (j : S →+* AlgebraicClosure S)).comp (wittMvpolyPolyDef_6 p K (x ∘ Sum.inl)) := by
      refine ringHom_ext (fun c => ?_) fun a => ?_
      · ext i
        simp [wittMvpolyPolyDef_6, WittVector.map_coeff]
      · simp [wittMvpolyPolyDef_6, ArtinGaloisNs1088.map]
    rw [this]
    rfl
  have key := h (AlgebraicClosure S) (ArtinGaloisNs1088.map (j : S →+* AlgebraicClosure S) x)
    (by rw [mvpoly_poly_coeff_eq_lem_106, WittVector.map_coeff]; exact (map_ne_zero_iff _ hj).2 h0)
    (fun l => by rw [mvpoly_poly_coeff_eq_lem_106, mvpoly_poly_coeff_eq_lem_106, ← hrel l, map_mul]; rfl)
  rw [← witt_eq_lem_238] at key
  exact hj (by rw [key, map_zero])

theorem witt_coeff_ne_zero_lem {R : Type} [CommRing R] {u v : R} (h : v * u = 1) (y : R) :
    u * (v * y) = y := by
  rw [← mul_assoc, mul_comm u v, h, one_mul]

theorem coeff_ne_zero_of_witt_prime_lem {S : Type} [Field S] {y : WittVector p S} (hy : IsUnit y) :
    y.coeff 0 ≠ 0 :=
  (hy.map (WittVector.constantCoeff (p := p) (R := S))).ne_zero

theorem inj_abs_lt_lem_10 {σ ν φ : Type} :
    Function.Injective (WittSubspaceNs120.wittSubspaceDef_16 (σ := σ) (ν := ν) (φ := φ)) := by
  rintro (_ | a) (_ | b) h <;> simp_all [WittSubspaceNs120.wittSubspaceDef_16]

def injAbsDef_10 {ι ζ φ : Type} (s : Bool) (f : φ) :
    Option ζ → WittSubspaceNs120 ι φ ⊕ WittSubspaceStruct232 ζ φ
  | none => .inl (WittSubspaceNs120.mvpolyPolyDerivDef_4 f s)
  | some i => .inr (some (f, s, i))

theorem inj_abs_lt_lem_18 {ι ζ φ : Type} (s : Bool) (f : φ) :
    Function.Injective (injAbsDef_10 (ι := ι) (ζ := ζ) s f) := by
  rintro (_ | a) (_ | b) h <;> simp_all [injAbsDef_10]

variable (p K n) {ι ζ φ : Type} [Fintype φ]

def mvpolyPolySumDef_68 (j : Fin 4) (s : Bool) (R' : φ → WittMvpolyPolyStruct12 K n (Option ζ)) :
    WittMvpolyPolyStruct12 K n (WittSubspaceNs120 ι φ ⊕ WittSubspaceStruct232 ζ φ) :=
  ∑ f, wittMvpolyPolyDef_44 p K n (.inl (.inr (.inl (f, j)))) * matrixLinearDef_40 p K n (injAbsDef_10 s f) (R' f)

def artinGaloisDef_1602 (R' : φ → WittMvpolyPolyStruct12 K n (Option ζ)) :
    WittMvpolyPolyStruct12 K n (WittSubspaceNs120 ι φ ⊕ WittSubspaceStruct232 ζ φ) :=
  wittMvpolyPolyDef_44 p K n (.inl (.inr (.inr 1))) * mvpolyPolySumDef_68 p K n 2 true R'

def wittMvpolyPolyDef_82 (R' : φ → WittMvpolyPolyStruct12 K n (Option ζ)) :
    WittMvpolyPolyStruct12 K n (WittSubspaceNs120 ι φ ⊕ WittSubspaceStruct232 ζ φ) :=
  mvpolyPolySumDef_68 p K n 3 false R' + wittMvpolyPolyDef_44 p K n (.inr none) * mvpolyPolySumDef_68 p K n 2 true R'

def wittMvpolyDef_4 {γ σ ν : Type} (c' : Option γ → WittVector p K)
    (cof : MvPolynomial (Option γ ⊕ WittSubspaceNs120 (σ ⊕ ν) φ) ℤ) (A' : WittMvpolyPolyStruct12 K n (Option σ)) :
    WittMvpolyPolyStruct12 K n (WittSubspaceNs120 (σ ⊕ ν) φ) :=
  (wittMvpolyPolyDef_6 p K (fun a => threeSiteGhzOrWittVar p _ K a) (specialize c' cof)).coeff 0 ^ p ^ (n - 1) *
    matrixLinearDef_40 p K n WittSubspaceNs120.wittSubspaceDef_16 A'

end System

theorem witt_prime_prop_of_mvpoly_poly_lem {γ σ ν ζ φ : Type} [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ]
    (𝒜 : WittSubspaceNs526 γ (σ ⊕ ν) ζ φ) (n k e : ℕ)
    (den cof : MvPolynomial (Option γ ⊕ WittSubspaceNs120 (σ ⊕ ν) φ) ℤ)
    (num : WittSubspaceStruct232 ζ φ → MvPolynomial (Option γ ⊕ WittSubspaceNs120 (σ ⊕ ν) φ) ℤ) (hn : 0 < n)
    (hW : 𝒜.W.natDegree = 1) (hP : CoreArithmeticNs3336 𝒜 (n * k) e den cof num) :
    ∃ k' : ℕ, ∀ (p : ℕ) [Fact p.Prime] (c' : Option γ → WittVector p (MatrixLinearNs370.AlgClosureLoc6 p))
      (c : γ → WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)), (∀ g, c' (some g) = c' none * c g) →
      ∀ (m : ℕ) (Q A : Fin m → WittMvpolyPolyStruct12 (MatrixLinearNs370.AlgClosureLoc6 p) n σ)
        (R : Fin m → φ → WittMvpolyPolyStruct12 (MatrixLinearNs370.AlgClosureLoc6 p) n ζ) (h : MvPolynomial σ (MatrixLinearNs370.AlgClosureLoc6 p)),
        h ≠ 0 → h.totalDegree ≤ e → IsPolynomialRingsExistsPred102 p _ _ h = ∑ i, A i * Q i →
      (∀ i, A i ∈ IsSubmoduleAbsLePred p _ _ 1 k ∧
        ∀ f, R i f ∈ IsSubmoduleAbsLePred p _ _ 1 k ∧ 𝒜.IsMvpolyPolySumExistsPred8 p n c f (Q i) (R i f)) →
      ∀ (τ : WittSubspaceNs120 (σ ⊕ ν) φ ⊕ WittSubspaceStruct232 ζ φ → ℝ) (s s' : ℝ), 0 ≤ s →
        (∀ f, τ (.inl (WittSubspaceNs120.mvpolyPolyDerivDef_4 f true)) ≤ s ∧ τ (.inl (.inr (.inl (f, 2)))) ≤ s' ∧
          ∀ i, τ (.inr (some (f, true, i))) ≤ s) →
      ∀ k'' ≥ k', IsAbelianHeightsExistsPred40 p _ n (specialize c' den) (fun l => specialize c' (num l))
        WittSubspaceNs120.wittSubspaceDef_16 (.inr (.inr 0)) τ (τ (.inl (.inr (.inr 1))) + s' + (n * k : ℕ) * s) e
        k'' := by
  classical
  obtain ⟨h_step_hyp_28406, h_step_hyp_40012, -⟩ := witt_subspace_le_of_mvpoly_poly_lem_66 (Option γ) (WittSubspaceNs120 (σ ⊕ ν) φ) cof
  refine ⟨n * k + 2 + h_step_hyp_28406, fun p _ c' c hc m Q A R h h0 he h_step_hyp_40868 h_step_hyp_11562 τ s s' hs hτ k'' hk'' => ?_⟩
  obtain ⟨-, -, -, analyticMatrixDef, h_step_hyp_50840⟩ := witt_mvpoly_poly_lt_lem_2 p (MatrixLinearNs370.AlgClosureLoc6 p) n
  choose R' hR' using fun i f => h_step_hyp_50840 k (R i f) hn ((h_step_hyp_11562 i).2 f).1
  choose A' hA' using fun i => h_step_hyp_50840 k (A i) hn (h_step_hyp_11562 i).1
  have hk : ((n * k + 2 + h_step_hyp_28406 : ℕ) : ℝ) ≤ k'' := by exact_mod_cast hk''
  simp only [Nat.cast_add, Nat.cast_ofNat] at hk
  have val_fld_4070 : (0 : ℝ) ≤ h_step_hyp_28406 := Nat.cast_nonneg _
  have hnk : (0 : ℝ) ≤ ((n * k : ℕ) : ℝ) := Nat.cast_nonneg _
  have h_step_hyp_2952 : ∀ i f b, matrixLinearDef_40 p _ n (injAbsDef_10 (ι := σ ⊕ ν) b f) (R' i f) ∈
      IsSubmoduleAbsLePred p (fun _ => n) (MatrixLinearNs370.AlgClosureLoc6 p) 1 ((n * k : ℕ) : ℝ) := fun i f b =>
    (analyticMatrixDef _ (inj_abs_lt_lem_18 b f)).1 1 _ _ (by
      rw [Pi.one_comp]; exact PolynomialRingsNs940.matrix_linear_mem_lem_370 (hR' i f).1)
  have h_step_hyp_44948 : ∀ i j b, mvpolyPolySumDef_68 p (MatrixLinearNs370.AlgClosureLoc6 p) n (ι := σ ⊕ ν) j b (R' i) ∈
      IsSubmoduleAbsLePred p (fun _ => n) (MatrixLinearNs370.AlgClosureLoc6 p) 1 (1 + ((n * k : ℕ) : ℝ)) := fun i j b =>
    Submodule.sum_mem _ fun f _ => witt_subspace_mem_lem_190 (artin_galois_le_lem_1382 hn _) (h_step_hyp_2952 i f b)
  have h_step_hyp_9314 : ∀ i f, matrixLinearDef_40 p _ n (injAbsDef_10 (ι := σ ⊕ ν) true f) (R' i f) ∈
      IsSubmoduleAbsLePred p (fun _ => n) (MatrixLinearNs370.AlgClosureLoc6 p) τ (s * ((n * k : ℕ) : ℝ)) := fun i f =>
    (analyticMatrixDef _ (inj_abs_lt_lem_18 true f)).1 τ _ _ (artin_galois_mem_lem_1048 (fun o => by
      cases o with
      | none => exact (hτ f).1
      | some j => exact (hτ f).2.2 j) (hR' i f).1)
  have key : ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (MatrixLinearNs370.AlgClosureLoc6 p) S]
      (x : ArtinGaloisNs1088 p (WittSubspaceNs120 (σ ⊕ ν) φ ⊕ WittSubspaceStruct232 ζ φ) S),
      (wittMvpolyPolyDef_6 p _ (x ∘ Sum.inl) (specialize c' den)).coeff 0 ≠ 0 →
      (∀ l, wittMvpolyPolyDef_6 p _ (x ∘ Sum.inl) (specialize c' den) * x (.inr l) =
        wittMvpolyPolyDef_6 p _ (x ∘ Sum.inl) (specialize c' (num l))) →
      (∀ i, ev (MatrixLinearNs370.AlgClosureLoc6 p) _ x (artinGaloisDef_1602 p _ n (R' i) -
        wittMvpolyPolyDef_44 p _ n (.inl (.inr (.inr 0))) * wittMvpolyPolyDef_82 p _ n (R' i)) = 0) ∧
      ev (MatrixLinearNs370.AlgClosureLoc6 p) _ x (coeffDef_18 p _ n (β := WittSubspaceStruct232 ζ φ) (specialize c' den) *
          IsPolynomialRingsExistsPred102 p _ _ (rename (fun s => Sum.inl (WittSubspaceNs120.wittSubspaceDef_16 s)) (mvpolyPolyDef_10 e h)) -
        ∑ i, matrixLinearDef_40 p _ n Sum.inl (wittMvpolyDef_4 p _ n c' cof (A' i)) * artinGaloisDef_1602 p _ n (R' i)) =
        0 := by
    intro S _ _ _ x h0 hrel
    have : CharP S p := charP_of_injective_algebraMap (algebraMap (MatrixLinearNs370.AlgClosureLoc6 p) S).injective p
    simp only [witt_eq_of_mvpoly_lem_66] at h0 hrel
    set cS : Option γ → WittVector p S :=
      fun g => WittVector.map (algebraMap (MatrixLinearNs370.AlgClosureLoc6 p) S) (c' g)
    set cc : γ → WittVector p S :=
      fun g => WittVector.map (algebraMap (MatrixLinearNs370.AlgClosureLoc6 p) S) (c g)
    have hden : IsUnit (mvpolyPolyDef_56 cS (x ∘ Sum.inl) den) :=
      WittVector.isUnit_of_coeff_zero_ne_zero _ h0
    obtain ⟨-, hN⟩ := (hP (WittVector p S) cS (x ∘ Sum.inl)).1 hden
    obtain ⟨h_step_hyp_3002, h_step_hyp_8998⟩ := hN.exists_left_inv
    have h_step_hyp_60280 : h_step_hyp_3002 * x (.inl (.inl none)) = 1 := h_step_hyp_8998
    set t : σ ⊕ ν → WittVector p S := fun l => h_step_hyp_3002 * x (.inl (.inl (some l)))
    have h_step_hyp_39990 : ∀ g, cS (some g) = cS none * cc g := fun g => by
      simp only [cS, cc, hc g, map_mul]
    have ht' : ∀ l, x (.inl (.inl (some l))) = x (.inl (.inl none)) * t l := fun l => by
      simp only [t]; linear_combination -(x (.inl (.inl (some l)))) * h_step_hyp_60280
    have ht : ∀ l, (x ∘ Sum.inl) (.inl (some l)) = (x ∘ Sum.inl) (.inl none) * t l := ht'
    set Θ : WittVector p S := -mvpolyPolyDef_56 cc t (𝒜.W.coeff 0) with h_step_hyp_25954
    have hΘ : mvpolyPolyDef_1012 cc t Θ 𝒜.W = 0 := by
      rw [mvpolyPolyDef_1012, 𝒜.monic.eq_X_add_C hW]
      simp [h_step_hyp_25954]
    obtain ⟨hunit, coreArithmeticDef_2274, h_step_hyp_20072⟩ := (hP (WittVector p S) cS (x ∘ Sum.inl)).2 cc t Θ h_step_hyp_39990 ht hΘ
    obtain ⟨-, -, hD, hB, h_eq_hyp_2426, -, -⟩ := hunit.1 hden
    obtain ⟨hz, val_fld_2826⟩ := (h_step_hyp_20072 hden (x ∘ Sum.inr)).1 hrel
    simp only [Function.comp_apply] at hz val_fld_2826 coreArithmeticDef_2274 h_eq_hyp_2426
    obtain ⟨h_witt_hyp_4, h_mem_hyp_990⟩ := hD.exists_left_inv
    have hQ : ∀ i f, ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (fun l => t (.inl l)) (Q i) =
        wittCoeffDef_4 p n S (h_witt_hyp_4 * mvpolyPolyDef_1012 cc t Θ (𝒜.β f)) *
          ev (MatrixLinearNs370.AlgClosureLoc6 p) _
              (fun j => h_witt_hyp_4 * mvpolyPolyDef_1012 cc t Θ (𝒜.z f j)) (R i f) := fun i f =>
      ((h_step_hyp_11562 i).2 f).2 S t Θ _ _ (coeff_ne_zero_of_witt_prime_lem hD) hΘ
        (fun j => witt_coeff_ne_zero_lem h_mem_hyp_990 _) (witt_coeff_ne_zero_lem h_mem_hyp_990 _)
    have h_step_hyp_25176 : ∀ f b j, x (.inr (some (f, b, j))) =
        x (.inl (WittSubspaceNs120.mvpolyPolyDerivDef_4 f b)) * (h_witt_hyp_4 * mvpolyPolyDef_1012 cc t Θ (𝒜.z f j)) :=
            fun f b j => by
      linear_combination h_witt_hyp_4 * hz f b j - x (.inr (some (f, b, j))) * h_mem_hyp_990
    have h_supp_mem_hyp_58 : ∀ i f b, ev (MatrixLinearNs370.AlgClosureLoc6 p) _ x (matrixLinearDef_40 p _ n (injAbsDef_10 b f) (R' i f)) =
        wittCoeffDef_4 p n S (x (.inl (WittSubspaceNs120.mvpolyPolyDerivDef_4 f b))) ^ (n * k) *
          ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (fun j => h_witt_hyp_4 * mvpolyPolyDef_1012 cc t Θ (𝒜.z f j)) (R i f) :=
      fun i f b => by
      rw [(analyticMatrixDef _ (inj_abs_lt_lem_18 b f)).2.2.1 S x]
      exact (hR' i f).2.2 S (x ∘ injAbsDef_10 b f) _ (coeff_ne_zero_of_witt_prime_lem (h_eq_hyp_2426 f b))
        (fun j => h_step_hyp_25176 f b j)
    have hd : wittCoeffDef_4 p n S h_witt_hyp_4 * wittCoeffDef_4 p n S (mvpolyPolyDef_56 cc t 𝒜.D) = 1 := by
      rw [← map_mul, h_mem_hyp_990, map_one]
    have PolynomialRingsNs1186 : ∀ i f b, ev (MatrixLinearNs370.AlgClosureLoc6 p) _ x (matrixLinearDef_40 p _ n (injAbsDef_10 b f) (R' i f)) *
        wittCoeffDef_4 p n S (mvpolyPolyDef_1012 cc t Θ (𝒜.β f)) =
          wittCoeffDef_4 p n S (x (.inl (WittSubspaceNs120.mvpolyPolyDerivDef_4 f b))) ^ (n * k) *
          wittCoeffDef_4 p n S (mvpolyPolyDef_56 cc t 𝒜.D) * ev (MatrixLinearNs370.AlgClosureLoc6 p) _
              (fun l => t (.inl l)) (Q i) :=
      fun i f b => by
      rw [h_supp_mem_hyp_58, hQ i f, map_mul]
      linear_combination -(wittCoeffDef_4 p n S (x (.inl (WittSubspaceNs120.mvpolyPolyDerivDef_4 f b))) ^ (n * k) *
        wittCoeffDef_4 p n S (mvpolyPolyDef_1012 cc t Θ (𝒜.β f)) *
        ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (fun j => h_witt_hyp_4 * mvpolyPolyDef_1012 cc t Θ (𝒜.z f j)) (R i f)) * hd
    have hL : ∀ i (j : Fin 4) b, (∑ f, wittCoeffDef_4 p n S (x (.inl (.inr (.inl (f, j))))) *
        ev (MatrixLinearNs370.AlgClosureLoc6 p) _ x (matrixLinearDef_40 p _ n (injAbsDef_10 b f) (R' i f))) *
          ∏ f, wittCoeffDef_4 p n S (mvpolyPolyDef_1012 cc t Θ (𝒜.β f)) =
        wittCoeffDef_4 p n S (wittSubspaceDef_682 (n * k) (x ∘ Sum.inl) (mvpolyPolyDef_56 cc t 𝒜.D)
          (fun f => mvpolyPolyDef_1012 cc t Θ (𝒜.β f)) j b) *
          ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (fun l => t (.inl l)) (Q i) := fun i j b => by
      simp only [wittSubspaceDef_682, map_sum, map_mul, map_pow, map_prod, Finset.sum_mul,
        Function.comp_apply]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ f)]
      linear_combination (wittCoeffDef_4 p n S (x (.inl (.inr (.inl (f, j))))) *
        ∏ f' ∈ Finset.univ.erase f, wittCoeffDef_4 p n S (mvpolyPolyDef_1012 cc t Θ (𝒜.β f'))) * PolynomialRingsNs1186 i f b
    have mvpoly_poly_tot_deg_le_lem_206 : ∏ f, wittCoeffDef_4 p n S (mvpolyPolyDef_1012 cc t Θ (𝒜.β f)) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun f _ => ((hB f).map (wittCoeffDef_4 p n S)).ne_zero
    have h_step_hyp_9682 := congrArg (wittCoeffDef_4 p n S) val_fld_2826
    have h_eq_hyp_2952 := congrArg (wittCoeffDef_4 p n S) coreArithmeticDef_2274
    simp only [map_mul, map_add, map_pow, map_prod] at h_step_hyp_9682 h_eq_hyp_2952
    have h_step_hyp_31774 : ∀ i (j : Fin 4) b,
        ev (MatrixLinearNs370.AlgClosureLoc6 p) _ x (mvpolyPolySumDef_68 p _ n (ι := σ ⊕ ν) j b (R' i)) =
        ∑ f, wittCoeffDef_4 p n S (x (.inl (.inr (.inl (f, j))))) *
          ev (MatrixLinearNs370.AlgClosureLoc6 p) _ x (matrixLinearDef_40 p _ n (injAbsDef_10 b f) (R' i f)) :=
              fun i j b => by
      simp only [mvpolyPolySumDef_68, map_sum, map_mul, artin_galois_eq_lem_1330 hn]
    refine ⟨fun i => ?_, ?_⟩
    · rw [map_sub, map_mul, artinGaloisDef_1602, wittMvpolyPolyDef_82, map_mul, map_add, map_mul, h_step_hyp_31774, h_step_hyp_31774,
        artin_galois_eq_lem_1330 hn, artin_galois_eq_lem_1330 hn, artin_galois_eq_lem_1330 hn]
      refine (mul_left_inj' mvpoly_poly_tot_deg_le_lem_206).1 ?_
      rw [zero_mul]
      linear_combination wittCoeffDef_4 p n S (x (.inl (.inr (.inr 1)))) * hL i 2 true -
        wittCoeffDef_4 p n S (x (.inl (.inr (.inr 0)))) * hL i 3 false -
        wittCoeffDef_4 p n S (x (.inl (.inr (.inr 0)))) * wittCoeffDef_4 p n S (x (.inr none)) * hL i 2 true +
        ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (fun l => t (.inl l)) (Q i) * h_step_hyp_9682
    ·
      have h_step_hyp_45426 : ev (MatrixLinearNs370.AlgClosureLoc6 p) _ x
          (coeffDef_18 p _ n (β := WittSubspaceStruct232 ζ φ) (specialize c' den)) =
          wittCoeffDef_4 p n S (mvpolyPolyDef_56 cS (x ∘ Sum.inl) den) := by
        rw [coeffDef_18, map_pow, coeff_eq_of_witt_mvpoly_lem_10 hn Sum.inl,
            witt_eq_of_mvpoly_lem_66]
        rfl
      have h_tendsto_hyp_68 := coeff_eq_of_mvpoly_poly_lem_286 (K := MatrixLinearNs370.AlgClosureLoc6 p) hn (fun l => t (.inl l)) h
      have h_step_hyp_17478 : ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : WittSubspaceNs120 (σ ⊕ ν) φ ⊕ WittSubspaceStruct232 ζ φ => n) x
          (IsPolynomialRingsExistsPred102 p _ _ (rename (fun s => Sum.inl (WittSubspaceNs120.wittSubspaceDef_16 s)) (mvpolyPolyDef_10 e h))) =
          wittCoeffDef_4 p n S (x (.inl (.inl none))) ^ e *
            ∑ i, ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (fun l => t (.inl l)) (A i) *
              ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (fun l => t (.inl l)) (Q i) := by
        rw [coeff_eq_of_mvpoly_poly_lem_286 hn, aeval_rename, artin_galois_eq_of_mvpoly_poly_lem_270 he _ (fun l => wittCoeffDef_4 p n S (t (.inl l)))
          (fun l => by
            change wittCoeffDef_4 p n S (x (.inl (.inl (some (.inl l))))) =
              wittCoeffDef_4 p n S (x (.inl (.inl none))) * wittCoeffDef_4 p n S (t (.inl l))
            rw [ht', map_mul])]
        rw [← h_tendsto_hyp_68, h_step_hyp_40868, map_sum]
        simp only [map_mul]
        rfl
      have hAv : ∀ i, ev (MatrixLinearNs370.AlgClosureLoc6 p) _ x
          (matrixLinearDef_40 p _ n Sum.inl (wittMvpolyDef_4 p _ n c' cof (A' i))) =
          wittCoeffDef_4 p n S (mvpolyPolyDef_56 cS (x ∘ Sum.inl) cof) *
            (wittCoeffDef_4 p n S (x (.inl (.inl none))) ^ (n * k) *
              ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (fun l => t (.inl l)) (A i)) := fun i => by
        rw [(analyticMatrixDef _ Sum.inl_injective).2.2.1, wittMvpolyDef_4, map_mul, map_pow,
          coeff_eq_of_witt_mvpoly_lem_10 hn (fun a => a), (analyticMatrixDef _ inj_abs_lt_lem_10).2.2.1,
          witt_eq_of_mvpoly_lem_66, (hA' i).2.2 S ((x ∘ Sum.inl) ∘ WittSubspaceNs120.wittSubspaceDef_16)
            (fun l => t (.inl l)) (coeff_ne_zero_of_witt_prime_lem hN) (fun l => ht' (.inl l))]
        rfl
      rw [map_sub, map_mul, h_step_hyp_45426, h_step_hyp_17478, map_sum]
      simp only [map_mul, hAv, artinGaloisDef_1602, artin_galois_eq_lem_1330 hn, h_step_hyp_31774]
      refine (mul_left_inj' mvpoly_poly_tot_deg_le_lem_206).1 ?_
      rw [zero_mul]
      have hs : (∑ i, wittCoeffDef_4 p n S (mvpolyPolyDef_56 cS (x ∘ Sum.inl) cof) *
            (wittCoeffDef_4 p n S (x (.inl (.inl none))) ^ (n * k) *
              ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (fun l => t (.inl l)) (A i)) *
            (wittCoeffDef_4 p n S (x (.inl (.inr (.inr 1)))) *
            ∑ f, wittCoeffDef_4 p n S (x (.inl (.inr (.inl (f, 2))))) *
              ev (MatrixLinearNs370.AlgClosureLoc6 p) _ x (matrixLinearDef_40 p _ n (injAbsDef_10 true f) (R' i f)))) *
            ∏ f, wittCoeffDef_4 p n S (mvpolyPolyDef_1012 cc t Θ (𝒜.β f)) =
          wittCoeffDef_4 p n S (mvpolyPolyDef_56 cS (x ∘ Sum.inl) cof) * wittCoeffDef_4 p n S (x (.inl (.inl none))) ^
            (n * k) * wittCoeffDef_4 p n S (x (.inl (.inr (.inr 1)))) *
            wittCoeffDef_4 p n S (wittSubspaceDef_682 (n * k) (x ∘ Sum.inl) (mvpolyPolyDef_56 cc t 𝒜.D)
              (fun f => mvpolyPolyDef_1012 cc t Θ (𝒜.β f)) 2 true) *
            ∑ i, ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (fun l => t (.inl l)) (A i) *
              ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (fun l => t (.inl l)) (Q i) := by
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        linear_combination (wittCoeffDef_4 p n S (mvpolyPolyDef_56 cS (x ∘ Sum.inl) cof) *
          wittCoeffDef_4 p n S (x (.inl (.inl none))) ^ (n * k) *
          ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (fun l => t (.inl l)) (A i) *
          wittCoeffDef_4 p n S (x (.inl (.inr (.inr 1))))) * hL i 2 true
      linear_combination (∑ i, ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (fun l => t (.inl l)) (A i) *
        ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (fun l => t (.inl l)) (Q i)) * h_eq_hyp_2952 - hs
  refine ⟨m, fun i => artinGaloisDef_1602 p _ n (R' i), fun i => wittMvpolyPolyDef_82 p _ n (R' i),
    fun i => wittMvpolyDef_4 p _ n c' cof (A' i), mvpolyPolyDef_10 e h, fun i => ⟨?_, ?_, ?_, ?_, ?_⟩,
    artin_galois_ne_zero_of_mvpoly_poly_lem_42 he h0, polynomial_rings_le_of_poly_lem he,
    artin_galois_prop_of_witt_mvpoly_lem_6 fun S _ _ _ x h0 hrel => (key S x h0 hrel).2⟩
  ·
    refine witt_subspace_mem_lem_182 (witt_subspace_mem_lem_190 (artin_galois_mem_lem_290 hn τ _) (Submodule.sum_mem _ fun f _ =>
      witt_subspace_mem_lem_190 (witt_subspace_mem_lem_182 (artin_galois_mem_lem_290 hn τ _) (hτ f).2.1) (h_step_hyp_9314 i f))) (le_of_eq ?_)
    ring
  · exact witt_subspace_mem_lem_182 (witt_subspace_mem_lem_190 (artin_galois_le_lem_1382 hn _) (h_step_hyp_44948 i 2 true)) (by linarith)
  · exact add_mem (witt_subspace_mem_lem_182 (h_step_hyp_44948 i 3 false) (by linarith))
      (witt_subspace_mem_lem_182 (witt_subspace_mem_lem_190 (artin_galois_le_lem_1382 hn _) (h_step_hyp_44948 i 2 true)) (by linarith))
  · refine witt_subspace_mem_lem_182 (witt_subspace_mem_lem_190 (coeff_mem_of_witt_mvpoly_lem_10 hn _)
      ((analyticMatrixDef _ inj_abs_lt_lem_10).1 1 _ _ (by
        rw [Pi.one_comp]; exact PolynomialRingsNs940.matrix_linear_mem_lem_370 (hA' i).1))) ?_
    have := h_step_hyp_40012 (WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)) c'
    have : ((specialize c' cof).totalDegree : ℝ) ≤ h_step_hyp_28406 := by exact_mod_cast this
    linarith
  · exact artin_galois_prop_of_witt_mvpoly_lem_6 fun S _ _ _ x h0 hrel => (key S x h0 hrel).1 i

end ExplicitBounds.WittSubspaceNs612.WittSubspaceNs60
