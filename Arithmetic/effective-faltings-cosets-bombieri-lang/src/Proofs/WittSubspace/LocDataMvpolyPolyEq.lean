module
public import Proofs.CoreArithmetic.LocCoreArithmeticEq
public import Proofs.WittSubspace.WittSubspaceNs372PrimeEqPred54

@[expose] public section

noncomputable section
namespace Arithmetic2.WittSubspaceWeightNs10.Loc
namespace WittSubspaceDataNs
open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.WittSubspaceWeightNs10.Core

theorem mvpoly_poly_eq_lem_1094 {γ ι S : Type} [CommRing S] (c : γ → ℤ) (x : ι → S) (F : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval x (mvpolyPolyDef_454 c (X : ι → MvPolynomial ι ℤ) F) = mvpolyPolyDef_454 c x F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [mvpolyPolyDef_454]
  | add F G hF hG => simp only [map_add, hF, hG]
  | mul_X F v hF =>
    rw [map_mul, map_mul, map_mul, hF]
    rcases v with g | l <;> simp [mvpolyPolyDef_454]

theorem witt_subspace_prop_of_mvpoly_poly_lem_104 (hG : IsMvpolyPolyPropPred194) (p : ℕ) [Fact p.Prime] {σ ν ζ : Type} (n : ℕ) (hn : 0 < n)
    (D : MvPolynomial (σ ⊕ ν) ℤ) (b : ζ → MvPolynomial (σ ⊕ ν) ℤ) (i : ν)
    (Q₀ : CoreArithmeticNs16 (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) fun _ : σ => n) (K : ℝ)
    (h : ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) Ω] [CharP Ω p]
      (x : ArtinGaloisNs1088 p (σ ⊕ ν) Ω), (aeval x D).coeff 0 ≠ 0 →
      ∃ R ∈ IsSubmoduleAbsLePred p (fun _ : ζ => n) (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) 1 K, ∃ y : ArtinGaloisNs1088 p ζ Ω,
        (∀ w, aeval x D * y w = aeval x (b w)) ∧
        ev _ _ (fun l => x (.inl l)) Q₀ = (x (.inr i)).coeff 0 ^ p ^ (n - 1) * ev _ _ y R) :
    ∃ R ∈ IsSubmoduleAbsLePred p (fun _ : ζ => n) (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) 1 K, IsMvpolyPolyPropPred24 p n D b i Q₀ R := by
  classical
  let A := CoreArithmeticNs16 (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) fun _ : σ ⊕ ν => n
  let Ω := AlgebraicClosure (FractionRing A)
  let j : A →ₐ[PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p] Ω :=
    (IsScalarTower.toAlgHom (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) (FractionRing A) Ω).comp
      (IsScalarTower.toAlgHom (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) A (FractionRing A))
  have hj : Function.Injective j := fun a b hab =>
    IsFractionRing.injective A (FractionRing A) ((algebraMap (FractionRing A) Ω).injective hab)
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) Ω).injective p
  by_cases hD : (aeval (ArtinGaloisNs1088.map j.toRingHom (threeSiteGhzOrWittVar p _ (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p))) D).coeff 0 = 0
  · exact ⟨0, zero_mem _, hG p n D b i Q₀ 0 Ω j 0 hn hj (Or.inl hD)⟩
  · obtain ⟨R, hR, y, hy, hq⟩ := h Ω _ hD
    exact ⟨R, hR, hG p n D b i Q₀ R Ω j y hn hj (Or.inr ⟨hy, hq⟩)⟩


theorem mvpoly_poly_eq_of_prime_lem_14 {p : ℕ} [Fact p.Prime] {K ι κ : Type} [CommRing K] {dep : ι → ℕ} {h_step_hyp_6540 : κ → ℕ} {S : Type}
    [CommRing S] [Algebra K S] (φ : κ → ι) (h : ∀ k, h_step_hyp_6540 k = dep (φ k)) (z : ArtinGaloisNs1088 p ι S) (Q : CoreArithmeticNs16 K h_step_hyp_6540) :
    ev K dep z (rename (WittSubspaceNs372.IsPrimeEqPred54 φ h) Q) = ev K h_step_hyp_6540 (fun k => z (φ k)) Q := by
  rw [ev, ev, aeval_rename]
  rfl

abbrev ArtinGaloisNs64 (σ φ : Type) (M : Option φ → ℕ) : Type := (Σ f : Option φ, Fin (M f)) ⊕ (σ ⊕ Unit)

section Data
variable {γ σ ν ζ φ : Type} [Fintype φ] {δ : ℕ} (D' : Option φ → MvPolynomial (γ ⊕ (σ ⊕ ArtinGaloisStruct252 ν ζ φ δ)) ℤ)
  (N M : Option φ → ℕ) (b' : ∀ f, Fin (M f) → MvPolynomial (γ ⊕ (σ ⊕ ArtinGaloisStruct252 ν ζ φ δ)) ℤ)

def mvpolyPolyDef_258 : γ ⊕ (σ ⊕ ArtinGaloisStruct252 ν ζ φ δ) := .inr (.inr (.inr (.inl ())))

def prodDef_14 : MvPolynomial (γ ⊕ (σ ⊕ ArtinGaloisStruct252 ν ζ φ δ)) ℤ := ∏ f, D' f ^ (N f + 1)

def mvpolyPolyDerivDef : MvPolynomial (γ ⊕ (σ ⊕ ArtinGaloisStruct252 ν ζ φ δ)) ℤ := X mvpolyPolyDef_258 * prodDef_14 D' N

open Classical in
def coreArithmeticDef_472 (f : Option φ) : ArtinGaloisNs64 σ φ M → MvPolynomial (γ ⊕ (σ ⊕ ArtinGaloisStruct252 ν ζ φ δ)) ℤ :=
  Sum.elim (fun s => if s.1 = f then X mvpolyPolyDef_258 * b' s.1 s.2 * D' s.1 * ∏ f' ∈ Finset.univ.erase s.1, D' f' ^ (N f' + 1) else 0)
    fun _ => 0

def ncard_abs_lt_of_card_lem : ArtinGaloisNs64 σ φ M → MvPolynomial (γ ⊕ (σ ⊕ ArtinGaloisStruct252 ν ζ φ δ)) ℤ :=
  Sum.elim (fun _ => 0) (Sum.elim (fun l => mvpolyPolyDerivDef D' N * X (.inr (.inl l))) fun _ => prodDef_14 D' N)

end Data

section WittSubspaceWeightsNs4
variable {γ σ ν ζ φ : Type} [Fintype φ] {δ : ℕ} (D' : Option φ → MvPolynomial (γ ⊕ (σ ⊕ ArtinGaloisStruct252 ν ζ φ δ)) ℤ)
  (N M : Option φ → ℕ) (b' : ∀ f, Fin (M f) → MvPolynomial (γ ⊕ (σ ⊕ ArtinGaloisStruct252 ν ζ φ δ)) ℤ) (c : γ → ℤ)

theorem prod_eq_lem_130 {S : Type} [CommRing S] (x : σ ⊕ ArtinGaloisStruct252 ν ζ φ δ → S) :
    mvpolyPolyDef_454 c x (mvpolyPolyDerivDef D' N) = x (.inr (.inr (.inl ()))) * ∏ f, mvpolyPolyDef_454 c x (D' f) ^ (N f + 1) := by
  simp only [mvpolyPolyDerivDef, prodDef_14, mvpolyPolyDef_258, mvpolyPolyDef_454, map_mul, map_prod, map_pow, eval₂Hom_X', Sum.elim_inr]

theorem coeff_ne_zero_of_prime_lem {p : ℕ} [Fact p.Prime] {Ω : Type} [CommRing Ω] [IsDomain Ω] (x : ArtinGaloisNs1088 p (σ ⊕ ArtinGaloisStruct252 ν ζ φ δ) Ω)
    (h : (mvpolyPolyDef_454 c x (mvpolyPolyDerivDef D' N)).coeff 0 ≠ 0) :
    (x (.inr (.inr (.inl ())))).coeff 0 ≠ 0 ∧ ∀ f, (mvpolyPolyDef_454 c x (D' f)).coeff 0 ≠ 0 := by
  have key : ∀ a : WittVector p Ω, a.coeff 0 = WittVector.constantCoeff a := fun _ => rfl
  rw [prod_eq_lem_130, key, map_mul, map_prod] at h
  refine ⟨by rw [key]; exact left_ne_zero_of_mul h, fun f => ?_⟩
  have h2 := Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul h) f (Finset.mem_univ f)
  rw [map_pow] at h2
  rw [key]
  exact ne_zero_pow (Nat.succ_ne_zero _) h2

theorem witt_subspace_prop_of_prime_coeff_lem_2 (hG : IsMvpolyPolyPropPred194) {p : ℕ} [Fact p.Prime] (n : ℕ) (hn : 0 < n) (f : Option φ)
    (Q₀ : CoreArithmeticNs16 (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) fun _ : σ => n) (K : ℝ)
    (hprime : ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) Ω] [CharP Ω p]
      (x : ArtinGaloisNs1088 p (σ ⊕ ArtinGaloisStruct252 ν ζ φ δ) Ω) (r : ArtinGaloisNs1088 p (Fin (M f)) Ω),
      (mvpolyPolyDef_454 c x (D' f)).coeff 0 ≠ 0 → (∀ a, mvpolyPolyDef_454 c x (D' f) ^ N f * r a = mvpolyPolyDef_454 c x (b' f a)) →
      ∃ R' ∈ IsSubmoduleAbsLePred p (fun _ : Fin (M f) => n) (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) 1 K,
        ev _ _ (fun l => x (.inl l)) Q₀ = (x (artinGaloisDef_450 f (.inr (.inr 1)))).coeff 0 ^ p ^ (n - 1) * ev _ _ r R') :
    ∃ R ∈ IsSubmoduleAbsLePred p (fun _ : ArtinGaloisNs64 σ φ M => n) (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) 1 K,
      IsMvpolyPolyPropPred24 p n (mvpolyPolyDef_454 c X (mvpolyPolyDerivDef D' N)) (fun w => mvpolyPolyDef_454 c X (coreArithmeticDef_472 D' N M b' f w)) (.inr (.inr (f, .inr (.inr 1)))) Q₀ R := by
  classical
  refine witt_subspace_prop_of_mvpoly_poly_lem_104 hG p n hn _ _ _ Q₀ K ?_
  intro Ω _ _ _ _ x hx
  rw [mvpoly_poly_eq_lem_1094] at hx
  obtain ⟨-, hd⟩ := coeff_ne_zero_of_prime_lem D' N c x hx
  have hu : ∀ g, IsUnit (mvpolyPolyDef_454 c x (D' g)) := fun g => WittVector.isUnit_of_coeff_zero_ne_zero _ (hd g)
  let r : ∀ g, Fin (M g) → WittVector p Ω := fun g a => Ring.inverse (mvpolyPolyDef_454 c x (D' g)) ^ N g * mvpolyPolyDef_454 c x (b' g a)
  have hr : ∀ g a, mvpolyPolyDef_454 c x (D' g) ^ N g * r g a = mvpolyPolyDef_454 c x (b' g a) := fun g a => by
    simp only [r]
    rw [← mul_assoc, ← mul_pow, Ring.mul_inverse_cancel _ (hu g), one_pow, one_mul]
  obtain ⟨R', hR', hq⟩ := hprime Ω x (r f) (hd f) (hr f)
  refine ⟨rename (WittSubspaceNs372.IsPrimeEqPred54 (fun a : Fin (M f) => (Sum.inl ⟨f, a⟩ : ArtinGaloisNs64 σ φ M)) fun _ => rfl) R',
    WittSubspaceNs372.witt_subspace_mem_lem_462 (φ := fun a : Fin (M f) => (Sum.inl ⟨f, a⟩ : ArtinGaloisNs64 σ φ M)) (fun _ => rfl) hR', Sum.elim (fun s => if s.1 = f then r s.1 s.2 else 0) 0, ?_, ?_⟩
  · rintro (⟨g, a⟩ | w)
    · simp only [mvpoly_poly_eq_lem_1094, coreArithmeticDef_472, Sum.elim_inl]
      split_ifs with hg
      · subst hg
        rw [map_mul, map_mul, map_mul, map_prod, prod_eq_lem_130, ← Finset.mul_prod_erase _ _ (Finset.mem_univ g)]
        have h1 := hr g a
        simp only [mvpolyPolyDef_454] at h1
        simp only [mvpolyPolyDef_454, eval₂Hom_X', mvpolyPolyDef_258, Sum.elim_inr, map_pow]
        rw [← h1]
        ring
      · simp
    · simp [coreArithmeticDef_472]
  · rw [mvpoly_poly_eq_of_prime_lem_14, hq]
    have e : (fun a => (Sum.elim (fun s : Σ g, Fin (M g) => if s.1 = f then r s.1 s.2 else 0) 0
        (Sum.inl ⟨f, a⟩ : ArtinGaloisNs64 σ φ M) : WittVector p Ω)) = r f := by
      funext a
      simp
    rw [e]
    rfl

theorem witt_subspace_exists_of_prime_lem_8 (hG : IsMvpolyPolyPropPred194) {p : ℕ} [Fact p.Prime] (n : ℕ) (hn : 0 < n)
    (Q₀ : CoreArithmeticNs16 (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) fun _ : σ => n) (k : ℝ) (hQ : Q₀ ∈ IsSubmoduleAbsLePred p _ (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) 1 k) :
    ∃ R ∈ IsSubmoduleAbsLePred p (fun _ : ArtinGaloisNs64 σ φ M => n) (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) 1 (k + 1),
      IsMvpolyPolyPropPred24 p n (mvpolyPolyDef_454 c X (mvpolyPolyDerivDef D' N)) (fun w => mvpolyPolyDef_454 c X (ncard_abs_lt_of_card_lem D' N M w)) (.inr (.inl ())) Q₀ R := by
  classical
  refine witt_subspace_prop_of_mvpoly_poly_lem_104 hG p n hn _ _ _ Q₀ (k + 1) ?_
  intro Ω _ _ _ _ x hx
  rw [mvpoly_poly_eq_lem_1094] at hx
  obtain ⟨hu0, -⟩ := coeff_ne_zero_of_prime_lem D' N c x hx
  have hu := WittVector.isUnit_of_coeff_zero_ne_zero _ hu0
  let v : ConvexMeasureNs106 fun _ : ArtinGaloisNs64 σ φ M => n := ⟨(Sum.inr (Sum.inr ()), 0), hn⟩
  refine ⟨rename (WittSubspaceNs372.IsPrimeEqPred54 (fun l : σ => (Sum.inr (Sum.inl l) : ArtinGaloisNs64 σ φ M)) fun _ => rfl) Q₀ *
    X v ^ p ^ (n - 1), ?_,
    Sum.elim 0 (Sum.elim (fun l => x (.inl l)) fun _ => Ring.inverse (x (.inr (.inr (.inl ()))))), ?_, ?_⟩
  · have e : ((p ^ (n - 1) : ℕ) : ℝ) * ((1 : ArtinGaloisNs64 σ φ M → ℝ) v.1.1 * val_iff_lem_160 p v) = 1 := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
      simp only [val_iff_lem_160, v, Pi.one_apply, one_mul, Nat.cast_pow]
      field_simp
      simp only [Nat.add_sub_cancel]
      ring
    have h1 : rename (WittSubspaceNs372.IsPrimeEqPred54 (fun l : σ => (Sum.inr (Sum.inl l) : ArtinGaloisNs64 σ φ M)) fun _ => rfl) Q₀ ∈
        IsSubmoduleAbsLePred p (fun _ : ArtinGaloisNs64 σ φ M => n) (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) 1 k :=
      WittSubspaceNs372.witt_subspace_mem_lem_462 (φ := fun l : σ => (Sum.inr (Sum.inl l) : ArtinGaloisNs64 σ φ M)) (fun _ => rfl) hQ
    have h2 : (X v ^ p ^ (n - 1) : CoreArithmeticNs16 (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) fun _ : ArtinGaloisNs64 σ φ M => n) ∈
        IsSubmoduleAbsLePred p (fun _ : ArtinGaloisNs64 σ φ M => n) (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) 1 (((p ^ (n - 1) : ℕ) : ℝ) * ((1 : ArtinGaloisNs64 σ φ M → ℝ) v.1.1 * val_iff_lem_160 p v)) :=
      WittSubspaceNs372.matrix_linear_mem_lem_370 (WittSubspaceNs372.supp_mem_lem_30 v (p ^ (n - 1)))
    have h := witt_subspace_mem_lem_190 h1 h2
    rwa [e] at h
  · rintro (s | l | w)
    · simp [ncard_abs_lt_of_card_lem]
    · simp only [ncard_abs_lt_of_card_lem, Sum.elim_inr, Sum.elim_inl, mvpoly_poly_eq_lem_1094, map_mul]
      simp [mvpolyPolyDef_454]
    · simp only [ncard_abs_lt_of_card_lem, Sum.elim_inr]
      rw [mvpoly_poly_eq_lem_1094, mvpoly_poly_eq_lem_1094, prod_eq_lem_130, prodDef_14, map_prod]
      simp only [map_pow]
      rw [mul_comm (x _), mul_assoc, Ring.mul_inverse_cancel _ hu, mul_one]
  · have hinv : (x (.inr (.inr (.inl ())))).coeff 0 * (Ring.inverse (x (.inr (.inr (.inl ()))))).coeff 0 = 1 := by
      rw [← WittVector.mul_coeff_zero, Ring.mul_inverse_cancel _ hu, WittVector.one_coeff_zero]
    rw [map_mul, map_pow, mvpoly_poly_eq_of_prime_lem_14, ideal_eq_lem_354]
    simp only [v, Sum.elim_inr, Sum.elim_inl]
    rw [← mul_assoc, mul_comm (_ ^ _), mul_assoc, ← mul_pow, hinv, one_pow, mul_one]

end WittSubspaceWeightsNs4

section PolynomialRingsStruct54
variable {γ σ ν ζ φ : Type} [Fintype φ] {δ : ℕ} (D' : Option φ → MvPolynomial (γ ⊕ (σ ⊕ ArtinGaloisStruct252 ν ζ φ δ)) ℤ)
  (N M : Option φ → ℕ) (b' : ∀ f, Fin (M f) → MvPolynomial (γ ⊕ (σ ⊕ ArtinGaloisStruct252 ν ζ φ δ)) ℤ) (c : γ → ℤ)
  (t : σ ⊕ ArtinGaloisStruct252 ν ζ φ δ → ℚ)

open Classical in
theorem witt_subspace_eq_lem_2500 (hu : t (.inr (.inr (.inl ()))) = 1) (hD : ∀ f, mvpolyPolyDef_454 c t (D' f) ≠ 0) (f : Option φ)
    (s : Σ g, Fin (M g)) : mvpolyPolyDef_454 c t (coreArithmeticDef_472 D' N M b' f (.inl s)) / mvpolyPolyDef_454 c t (mvpolyPolyDerivDef D' N) =
      if s.1 = f then mvpolyPolyDef_454 c t (b' s.1 s.2) / mvpolyPolyDef_454 c t (D' s.1) ^ N s.1 else 0 := by
  classical
  simp only [coreArithmeticDef_472, Sum.elim_inl]
  split_ifs with h
  · rw [prod_eq_lem_130, hu, ← Finset.mul_prod_erase _ _ (Finset.mem_univ s.1)]
    simp only [map_mul, map_prod, map_pow, mvpolyPolyDef_454, eval₂Hom_X', mvpolyPolyDef_258, Sum.elim_inr, hu]
    have h1 : ∏ f' ∈ Finset.univ.erase s.1, (eval₂Hom (Int.castRingHom ℚ) (Sum.elim (fun g => (c g : ℚ)) t)) (D' f') ^ (N f' + 1) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun f' _ => pow_ne_zero _ (hD f')
    have h2 := hD s.1
    simp only [mvpolyPolyDef_454] at h2
    field_simp
    ring
  · simp

theorem witt_subspace_eq_lem_1014 (hd : mvpolyPolyDef_454 c t (mvpolyPolyDerivDef D' N) ≠ 0) (l : σ) :
    mvpolyPolyDef_454 c t (ncard_abs_lt_of_card_lem D' N M (.inr (.inl l))) / mvpolyPolyDef_454 c t (mvpolyPolyDerivDef D' N) = t (.inl l) := by
  simp only [ncard_abs_lt_of_card_lem, Sum.elim_inr, Sum.elim_inl, map_mul]
  rw [mul_div_right_comm, div_self hd, one_mul]
  simp [mvpolyPolyDef_454]

theorem witt_subspace_eq_lem_338 (hu : t (.inr (.inr (.inl ()))) = 1) (hd : mvpolyPolyDef_454 c t (mvpolyPolyDerivDef D' N) ≠ 0) :
    mvpolyPolyDef_454 c t (ncard_abs_lt_of_card_lem D' N M (.inr (.inr ()))) / mvpolyPolyDef_454 c t (mvpolyPolyDerivDef D' N) = 1 := by
  have e : mvpolyPolyDef_454 c t (mvpolyPolyDerivDef D' N) = mvpolyPolyDef_454 c t (prodDef_14 D' N) := by
    rw [mvpolyPolyDerivDef, map_mul]
    simp [mvpolyPolyDef_454, mvpolyPolyDef_258, hu]
  simp only [ncard_abs_lt_of_card_lem, Sum.elim_inr]
  rw [e] at hd ⊢
  exact div_self hd

end PolynomialRingsStruct54

theorem witt_subspace_mem_lem_394 {p : ℕ} {ι K : Type} [CommRing K] {dep : ι → ℕ} {ω : ι → ℝ} {a b : ℝ} (hab : a ≤ b)
    {Q : CoreArithmeticNs16 K dep} (h : Q ∈ IsSubmoduleAbsLePred p dep K ω a) : Q ∈ IsSubmoduleAbsLePred p dep K ω b :=
  fun _ hm => le_trans (h hm) hab

theorem polynomial_rings_prop_of_mvpoly_poly_lem_168 {ι : Type} {k k' Q : ℕ} {J : ℝ} {F : MvPolynomial ι ℤ} (hk : k ≤ k') (h : ArtinGaloisNs60 k Q J F) :
    ArtinGaloisNs60 k' Q J F := by
  obtain ⟨h1, h2⟩ := h
  exact ⟨h1.trans hk, h2⟩

theorem log_exp_le_lem_92 {a J Q : ℝ} (hQ : 0 < Q) (h : Q * Real.log (max 1 a) ≤ J) : a ≤ Real.exp (J / Q) := by
  have h1 : Real.log (max 1 a) ≤ J / Q := by rw [le_div_iff₀ hQ]; linarith
  calc a ≤ max 1 a := le_max_right _ _
    _ = Real.exp (Real.log (max 1 a)) := (Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))).symm
    _ ≤ Real.exp (J / Q) := Real.exp_le_exp.2 h1

end WittSubspaceDataNs

open WittSubspaceDataNs PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.WittSubspaceWeightNs10.Core in
theorem witt_subspace_eq_lem_1818 : WittSubspaceDataNs := by
  classical
  intro h_step_hyp_21358 h_step_hyp_23672 cardDef_78 convexMeasureDef_844 h_step_hyp_20206 h_le_hyp_3290 h_step_hyp_56518 δ n hn
  obtain ⟨coreArithmeticDef_2748, h_step_hyp_61688⟩ := h_step_hyp_23672 δ n
  refine ⟨δ * (δ + 1) ^ 4 * (coreArithmeticDef_2748 + 1), ?_⟩
  intro γ σ ν η ζ φ _ _ _ _ _ _ 𝒜 inf_place_fld_8 k hk h_nat_deg_eq_hyp h_step_hyp_32698
  have hC : ∀ f : Option φ, ∃ (D' : MvPolynomial (γ ⊕ (σ ⊕ ArtinGaloisStruct252 ν ζ φ δ)) ℤ) (M N : ℕ)
      (b : Fin M → MvPolynomial (γ ⊕ (σ ⊕ ArtinGaloisStruct252 ν ζ φ δ)) ℤ), IsArtinGaloisPropPred28 (mvpolyPolyDef_878 𝒜 δ f) (coreArithmeticDef_2748 * inf_place_fld_8) (linear_recurrence_eq_lem_500 coreArithmeticDef_2748 inf_place_fld_8 k) D' N b :=
    fun f => h_step_hyp_21358 _ _ _ (mvpolyPolyDef_878 𝒜 δ f) _ _ (𝒜.monic.1.map _) fun i => (𝒜.monic.2 _ i).map _
  choose D' M N b' h_eq_hyp_6184 using hC
  have hk₂ : 0 < linear_recurrence_eq_lem_500 coreArithmeticDef_2748 inf_place_fld_8 k := Nat.succ_pos _
  have h_eq_hyp_8116 := fun g : φ => cardDef_78 γ σ ν η ζ φ 𝒜 δ k (coreArithmeticDef_2748 * inf_place_fld_8) (linear_recurrence_eq_lem_500 coreArithmeticDef_2748 inf_place_fld_8 k) (M (some g)) (N (some g)) g
    (D' (some g)) (b' (some g)) hk₂ (h_eq_hyp_6184 (some g))
  choose IsArtinGaloisLtPred82 hF using h_eq_hyp_8116
  obtain ⟨combinatoricsGraphDef_556, hI⟩ := convexMeasureDef_844 γ σ ν η ζ φ 𝒜 δ k (coreArithmeticDef_2748 * inf_place_fld_8) (linear_recurrence_eq_lem_500 coreArithmeticDef_2748 inf_place_fld_8 k) (M none) (N none) (D' none) (b' none) hk₂
    (h_eq_hyp_6184 none)
  let h_step_hyp_30012 : Option (Option φ) → ArtinGaloisNs64 σ φ M → MvPolynomial (γ ⊕ (σ ⊕ ArtinGaloisStruct252 ν ζ φ δ)) ℤ := fun o =>
    o.elim (coreArithmeticDef_472 D' N M b' none) fun o' => o'.elim (ncard_abs_lt_of_card_lem D' N M) fun g => coreArithmeticDef_472 D' N M b' (some g)
  let h_step_hyp_27344 : Option (Option φ) → ArtinGaloisStruct252 ν ζ φ δ := fun o =>
    o.elim (.inr (.inr (none, .inr (.inr 1)))) fun o' => o'.elim (.inr (.inl ())) fun g => .inr (.inr (some g, .inr (.inr 1)))
  let mvpoly_poly_coeff_eq_lem_78 : Option (Option (Option φ) × ArtinGaloisNs64 σ φ M) → MvPolynomial (γ ⊕ (σ ⊕ ArtinGaloisStruct252 ν ζ φ δ)) ℤ := fun o =>
    o.elim (mvpolyPolyDerivDef D' N) fun w => h_step_hyp_30012 w.1 w.2
  choose polynomialRingsDef_1050 hS using fun i => h_le_hyp_3290 γ (σ ⊕ ArtinGaloisStruct252 ν ζ φ δ) (mvpoly_poly_coeff_eq_lem_78 i)
  set k' := 2 * k + 2 * linear_recurrence_eq_lem_500 coreArithmeticDef_2748 inf_place_fld_8 k + 2 + ∑ g, IsArtinGaloisLtPred82 g + combinatoricsGraphDef_556 + ∑ i, polynomialRingsDef_1050 i with hk'
  have h_step_hyp_11646 : ∀ g, IsArtinGaloisLtPred82 g ≤ k' := fun g => by
    have := Finset.single_le_sum (f := IsArtinGaloisLtPred82) (fun _ _ => Nat.zero_le _) (Finset.mem_univ g); omega
  have h_step_hyp_19120 : ∀ i, polynomialRingsDef_1050 i ≤ k' := fun i => by
    have := Finset.single_le_sum (f := polynomialRingsDef_1050) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i); omega
  obtain ⟨κ, hκ⟩ := h_step_hyp_56518 σ (ArtinGaloisStruct252 ν ζ φ δ) (ArtinGaloisNs64 σ φ M) (Option φ) n k' hn (by omega)
  refine ⟨κ, fun m => ?_⟩
  obtain ⟨J₀', Q', h_le_hyp_8720⟩ := hκ m
  choose h_step_hyp_46260 CoreArithmeticNs2106 hS' using fun i => hS i Q'
  refine ⟨J₀' + 2 * k + 2 * Q' * combinatoricsGraphDef_556 + 1 + ∑ i, h_step_hyp_46260 i, 2 * Q' * combinatoricsGraphDef_556 + 1 + ∑ i, CoreArithmeticNs2106 i, ?_⟩
  intro J c t CoreArithmeticNs3780 matrix_eq_zero_lem_168 hc h_step_hyp_57534 h_step_hyp_7972 hD0 hsep hM hMb L _ _ _ ϑ Ps cls w τ h_step_hyp_49662 hWs h_step_hyp_21860 val_fld_2606 hbv hPs h_sum_hyp_22 h_step_hyp_9278 hyv witt_subspace_prop_lem_538
    h_eq_hyp_1620 sumDef_264
  set CoreArithmeticNs842 : ℝ := ((2 * Q' * combinatoricsGraphDef_556 + 1 + ∑ i, CoreArithmeticNs2106 i : ℕ) : ℝ) with h_step_hyp_36372
  have hJ' := matrix_eq_zero_lem_168
  push_cast at hJ'
  have h_le_hyp_5314 : 0 ≤ ∑ i, (h_step_hyp_46260 i : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have h_le_hyp_532 : 0 ≤ ∑ i, (CoreArithmeticNs2106 i : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have h_deriv_ne_zero_hyp_2 : (0 : ℝ) ≤ Q' * combinatoricsGraphDef_556 := by positivity
  have core_arithmetic_exists_lem_758 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hJ1 : 1 ≤ J := by linarith
  have h_lt_hyp_1466 : 0 ≤ J := by linarith
  have h_step_hyp_9322 : 1 ≤ CoreArithmeticNs842 := by rw [h_step_hyp_36372]; push_cast; linarith
  have h_lt_hyp_742 : 0 < CoreArithmeticNs842 := by linarith
  have combinatorics_graph_ne_zero_lem_98 : ∀ z : ℤ, 0 ≤ artinGaloisDef z := fun z => Real.log_nonneg (le_max_left _ _)
  have h_step_hyp_17692 : ∀ g, artinGaloisDef (c g) ≤ J := fun g => le_trans (le_mul_of_one_le_left (combinatorics_graph_ne_zero_lem_98 _) h_step_hyp_9322) (hc g)
  have h_lt_hyp_898 : ∀ i, (CoreArithmeticNs2106 i : ℝ) ≤ CoreArithmeticNs842 := fun i => by
    rw [h_step_hyp_36372]
    exact_mod_cast (by have := Finset.single_le_sum (f := CoreArithmeticNs2106) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i); omega)
  have h_step_hyp_21432 : ∀ i, (h_step_hyp_46260 i : ℝ) ≤ J := fun i => by
    have := Finset.single_le_sum (f := fun i => (h_step_hyp_46260 i : ℝ)) (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ i)
    linarith
  have h_mem_hyp_1054 : ∀ i g, (CoreArithmeticNs2106 i : ℝ) * artinGaloisDef (c g) ≤ J := fun i g => (mul_le_mul_of_nonneg_right (h_lt_hyp_898 i) (combinatorics_graph_ne_zero_lem_98 _)).trans (hc g)
  have h_step_hyp_29500 : ArtinGaloisStruct162 𝒜 δ k J c t L ϑ := ⟨⟨h_nat_deg_eq_hyp, h_step_hyp_32698⟩, ⟨hJ1, h_step_hyp_17692, h_step_hyp_7972⟩, ⟨h_step_hyp_57534, hD0, hsep⟩, ⟨h_step_hyp_49662, hWs, h_step_hyp_21860, val_fld_2606⟩, hbv⟩
  have hY := fun g : φ => hF g J c t L ϑ (Ps.filter fun q => cls q = g) w h_step_hyp_29500
    ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun q _ _ => Real.log_natCast_nonneg _).trans
      h_sum_hyp_22) (fun q hq => by obtain ⟨hq', rfl⟩ := Finset.mem_filter.1 hq; exact h_step_hyp_9278 q hq')
  choose IsArtinGaloisExistsPred140 h_log_height_hyp_42 h_step_hyp_36436 h_mem_hyp_1488 h_step_hyp_62276 using hY
  set h := J / CoreArithmeticNs842 with hh
  have infPlaceFinPlaceDiscrDef : 0 ≤ h := div_nonneg h_lt_hyp_1466 h_lt_hyp_742.le
  obtain ⟨CoreArithmeticStruct12, h_step_hyp_17954, h_step_hyp_9034, h_step_hyp_1690, h_step_hyp_2504⟩ := hI J c t L ϑ τ h h_step_hyp_29500 infPlaceFinPlaceDiscrDef (fun i => log_exp_le_lem_92 h_lt_hyp_742 (hyv i))
    (fun i => log_exp_le_lem_92 h_lt_hyp_742 (witt_subspace_prop_lem_538 i))
  let t' : σ ⊕ ArtinGaloisStruct252 ν ζ φ δ → ℚ :=
    Sum.elim (fun l => t (.inl l)) (Sum.elim (fun l => t (.inr l)) (Sum.elim (fun _ => 1) fun s => s.1.elim CoreArithmeticStruct12 IsArtinGaloisExistsPred140 s.2))
  have h_step_hyp_2064 : t' ∘ core_arithmetic_eq_lem_15082 = t := by funext l; rcases l with l | l <;> rfl
  have h_step_hyp_54848 : ∀ f, mvpolyPolyDef_454 c t' (D' f) ≠ 0 := fun f => by
    cases f with
    | none => exact (h_step_hyp_2504 t' h_step_hyp_2064 fun _ => rfl).1
    | some g => exact (h_step_hyp_62276 g t' h_step_hyp_2064 fun _ => rfl).1
  have hu : t' (.inr (.inr (.inl ()))) = 1 := rfl
  have hden : mvpolyPolyDef_454 c t' (mvpolyPolyDerivDef D' N) ≠ 0 := by
    rw [prod_eq_lem_130, hu, one_mul]
    exact Finset.prod_ne_zero_iff.2 fun f _ => pow_ne_zero _ (h_step_hyp_54848 f)
  have h_eq_hyp_5340 : 0 < 𝒜.W.natDegree := by
    rcases Nat.eq_zero_or_pos 𝒜.W.natDegree with h0 | h0
    · exfalso
      rw [Polynomial.eq_one_of_monic_natDegree_zero 𝒜.monic.1 h0] at val_fld_2606
      simp [zmodDef_250] at val_fld_2606
    · exact h0
  have h_le_hyp_916 : (k : ℝ) ≤ k' := by exact_mod_cast (by omega : k ≤ k')
  refine h_le_hyp_8720 J t' (mvpolyPolyDef_454 c X (mvpolyPolyDerivDef D' N)) (fun o w => mvpolyPolyDef_454 c X (h_step_hyp_30012 o w)) h_step_hyp_27344
    (fun q => if q ∈ Ps then some (cls q) else none) CoreArithmeticNs3780 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hM ?_ ?_
  · linarith
  · rintro (l | l | ⟨⟩ | ⟨_ | g, v⟩)
    · exact (h_step_hyp_7972 (.inl l)).trans (mul_le_mul_of_nonneg_right h_le_hyp_916 h_lt_hyp_1466)
    · exact (h_step_hyp_7972 (.inr l)).trans (mul_le_mul_of_nonneg_right h_le_hyp_916 h_lt_hyp_1466)
    · show Height.logHeight₁ (1 : ℚ) ≤ _
      rw [Height.logHeight₁_one]
      positivity
    · exact (h_step_hyp_17954 v).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : combinatoricsGraphDef_556 ≤ k')) h_lt_hyp_1466)
    · exact (h_log_height_hyp_42 g v).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h_step_hyp_11646 g) h_lt_hyp_1466)
  · exact polynomial_rings_prop_of_mvpoly_poly_lem_168 (h_step_hyp_19120 none) (hS' none J c (h_step_hyp_21432 _) (h_mem_hyp_1054 _))
  · intro o w'
    exact polynomial_rings_prop_of_mvpoly_poly_lem_168 (h_step_hyp_19120 (some (o, w'))) (hS' (some (o, w')) J c (h_step_hyp_21432 _) (h_mem_hyp_1054 _))
  · rw [mvpoly_poly_eq_lem_1094]
    exact hden
  · rintro (_ | _ | g)
    · exact h_step_hyp_9034
    · exact one_ne_zero
    · exact h_step_hyp_36436 g
  · intro q w'
    rw [mvpoly_poly_eq_lem_1094, mvpoly_poly_eq_lem_1094]
    by_cases hq : q ∈ Ps
    · simp only [hq, ↓reduceIte]
      rcases w' with s | l
      · show 0 ≤ padicValRat q (mvpolyPolyDef_454 c t' (coreArithmeticDef_472 D' N M b' (some (cls q)) (.inl s)) / mvpolyPolyDef_454 c t' (mvpolyPolyDerivDef D' N))
        rw [witt_subspace_eq_lem_2500 D' N M b' c t' hu h_step_hyp_54848]
        split_ifs with hs
        · obtain ⟨g', a⟩ := s
          simp only at hs
          subst hs
          exact (h_step_hyp_62276 (cls q) t' h_step_hyp_2064 fun _ => rfl).2 q (Finset.mem_filter.2 ⟨hq, rfl⟩) a
        · simp
      · show 0 ≤ padicValRat q (mvpolyPolyDef_454 c t' 0 / _)
        simp
    · simp only [hq, ↓reduceIte]
      rcases w' with s | l | u
      · show 0 ≤ padicValRat q (mvpolyPolyDef_454 c t' 0 / _)
        simp
      · show 0 ≤ padicValRat q (mvpolyPolyDef_454 c t' (ncard_abs_lt_of_card_lem D' N M (.inr (.inl l))) / _)
        rw [witt_subspace_eq_lem_1014 D' N M c t' hden]
        exact hPs q hq l
      · show 0 ≤ padicValRat q (mvpolyPolyDef_454 c t' (ncard_abs_lt_of_card_lem D' N M (.inr (.inr ()))) / _)
        rw [witt_subspace_eq_lem_338 D' N M c t' hu hden]
        simp
  · have h_step_hyp_11992 : 2 * ((Q' : ℝ) * combinatoricsGraphDef_556) ≤ CoreArithmeticNs842 := by rw [h_step_hyp_36372]; push_cast; linarith
    have e2 : h * CoreArithmeticNs842 = J := by rw [hh]; field_simp
    have hQe : (Q' : ℝ) * (combinatoricsGraphDef_556 * (h + 1)) ≤ J :=         by nlinarith [mul_le_mul_of_nonneg_left h_step_hyp_11992 infPlaceFinPlaceDiscrDef]
    intro w'
    rw [mvpoly_poly_eq_lem_1094, mvpoly_poly_eq_lem_1094]
    have hbound : |((mvpolyPolyDef_454 c t' (h_step_hyp_30012 none w') / mvpolyPolyDef_454 c t' (mvpolyPolyDerivDef D' N) : ℚ) : ℝ)| ≤ Real.exp (combinatoricsGraphDef_556 * (h + 1)) := by
      rcases w' with s | l
      · show |((mvpolyPolyDef_454 c t' (coreArithmeticDef_472 D' N M b' none (.inl   s)) / mvpolyPolyDef_454 c t' (mvpolyPolyDerivDef D' N) : ℚ) : ℝ)| ≤ _
        rw [witt_subspace_eq_lem_2500 D' N M b' c t' hu h_step_hyp_54848]
        split_ifs with hs
        · obtain ⟨g', a⟩ := s
          simp only at hs
          subst hs
          exact (h_step_hyp_2504 t' h_step_hyp_2064 fun _ => rfl).2          a
        · simp only [Rat.cast_zero, abs_zero]
          positivity
      · show |((mvpolyPolyDef_454 c t' 0 / _ : ℚ) : ℝ)| ≤ _
        simp only [map_zero, zero_div, Rat.cast_zero,        abs_zero]
        positivity
    have hmax : max 1 |((mvpolyPolyDef_454 c t' (h_step_hyp_30012 none w')      / mvpolyPolyDef_454 c t' (mvpolyPolyDerivDef D' N) : ℚ) : ℝ)| ≤ Real.exp (combinatoricsGraphDef_556 * (h + 1)) :=
      max_le (Real.one_le_exp (by positivity)) hbound
    calc (Q' : ℝ) * Real.log (max 1 |((mvpolyPolyDef_454 c t'          (h_step_hyp_30012 none w') / mvpolyPolyDef_454 c t' (mvpolyPolyDerivDef D' N) : ℚ) : ℝ)|)
        ≤ Q' * (combinatoricsGraphDef_556 * (h + 1)) := by
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          calc _ ≤ Real.log (Real.exp (combinatoricsGraphDef_556 * (h +        1))) := Real.log_le_log (by positivity) hmax
            _ = _ := Real.log_exp _
      _ ≤ J := hQe
  · have hfin : ∑ᶠ q : Nat.Primes, (padicValRat q (t' (.inr (h_step_hyp_27344 (some (if q ∈ Ps then some (cls q) else none))))) : ℝ) *
        Real.log (q : ℕ) = ∑ q ∈ Ps, (padicValRat q (IsArtinGaloisExistsPred140 (cls q) (.inr (.inr 1))) : ℝ) * Real.log (q : ℕ) := by
      rw [finsum_eq_sum_of_support_subset _ (s := Ps) ?_]
      · refine Finset.sum_congr rfl fun q hq => ?_
        simp only [hq, ↓reduceIte]
        rfl
      · intro q hq
        rw [Function.mem_support] at hq
        by_contra hq'
        apply hq
        simp only [Finset.mem_coe] at hq'
        simp only [hq', ↓reduceIte]
        show (padicValRat q (1 : ℚ) : ℝ) * _ = 0
        simp
    rw [hfin]
    have h_abs_hyp_36 : ∀ q ∈ Ps, (matrix_linear_eventually_lem_124 (w q) q (𝒜.wittSubspaceDef_30 c t ϑ (cls q)) - 1 -
        if 𝒜.schemes_curves_eq_lem_2522 (cls q) then ((δ * (δ + 1) ^ 4 * (coreArithmeticDef_2748 + 1) : ℕ) : ℝ) * (inf_place_fld_8 + 1) else 0) * Real.log (q : ℕ) ≤
        (padicValRat q (IsArtinGaloisExistsPred140 (cls q) (.inr (.inr 1))) : ℝ) * Real.log (q : ℕ) := by
      intro q hq
      refine mul_le_mul_of_nonneg_right ?_ (Real.log_natCast_nonneg _)
      have h1 := h_mem_hyp_1488 (cls q) q (Finset.mem_filter.2 ⟨hq, rfl⟩)
      refine le_trans ?_ h1
      have : (artinGaloisDef_152 δ (𝒜.schemes_curves_eq_lem_2522 (cls q)) : ℝ) * (((coreArithmeticDef_2748 * inf_place_fld_8 : ℕ) : ℝ) + 1) ≤
          if 𝒜.schemes_curves_eq_lem_2522 (cls q) then ((δ * (δ + 1) ^ 4 * (coreArithmeticDef_2748 + 1) : ℕ) : ℝ) * (inf_place_fld_8 + 1) else 0 := by
        unfold artinGaloisDef_152
        split_ifs
        · push_cast
          have hd : (0 : ℝ) ≤ δ * (δ + 1) ^ 4 := by positivity
          have hc0 : (0 : ℝ) ≤ coreArithmeticDef_2748 := Nat.cast_nonneg _
          have h_le_hyp_5262 : (0 : ℝ) ≤ inf_place_fld_8 := Nat.cast_nonneg _
          nlinarith [mul_nonneg hd hc0, mul_nonneg hd h_le_hyp_5262]
        · simp
      push_cast at this ⊢
      linarith
    have hsum := Finset.sum_le_sum h_abs_hyp_36
    have h_norm_lt_hyp_50 : 0 < ‖τ (𝒜.wittSubspaceDef_30 c t ϑ 𝒜.inf)‖ := norm_pos_iff.2 ((map_ne_zero τ).2 (hbv _))
    have h_step_hyp_52078 : 0 < |(CoreArithmeticStruct12 (.inr (.inr 1)) : ℝ)| := abs_pos.2 (by exact_mod_cast h_step_hyp_9034)
    have diff_on_diff_exists_lem_8 : Real.log |(CoreArithmeticStruct12 (.inr (.inr 1)) : ℝ)| ≤ Real.log 2 + Real.log ‖τ (𝒜.wittSubspaceDef_30 c t ϑ 𝒜.inf)‖ := by
      rw [← Real.log_mul two_ne_zero h_norm_lt_hyp_50.ne']
      exact Real.log_le_log h_step_hyp_52078 h_step_hyp_1690
    have polynomial_rings_mem_of_mvpoly_poly_lem_170 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
    have h_lt_hyp_660 : (0 : ℝ) < k := by exact_mod_cast hk
    have core_arithmetic_eq_lem_1694 : 2 * (k : ℝ) ≤ k' := by exact_mod_cast (by omega : 2 * k ≤ k')
    have h_le_hyp_7954 : 2 * (k : ℝ) ≤ J := by linarith
    have log_height_le_lem_26 : J / k' ≤ J / (2 * k) := div_le_div_of_nonneg_left h_lt_hyp_1466 (by positivity) core_arithmetic_eq_lem_1694
    have h_le_hyp_1738 : J / (2 * k) = J / k - J / (2 * k) := by field_simp; ring
    have h1 : 1 ≤ J / (2 * k) := by rw [le_div_iff₀ (by positivity)]; linarith
    show J / k' ≤ _ - Real.log |((CoreArithmeticStruct12 (.inr (.inr 1)) : ℚ) : ℝ)|
    linarith
  · exact hMb.trans (mul_le_mul_of_nonneg_right h_le_hyp_916 h_lt_hyp_1466)
  · intro p _ hp h_not_hyp_164
    obtain ⟨Q₀, R, h_ne_zero_hyp_604, h_coeff_mem_hyp_6, hR⟩ := sumDef_264 p (by omega) h_not_hyp_164
    have hprime : ∀ f : Option φ, ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) Ω] [CharP Ω p]
        (x : ArtinGaloisNs1088 p (σ ⊕ ArtinGaloisStruct252 ν ζ φ δ) Ω) (r : ArtinGaloisNs1088 p (Fin (M f)) Ω), (mvpolyPolyDef_454 c x (D' f)).coeff 0 ≠ 0 →
        (∀ a, mvpolyPolyDef_454 c x (D' f) ^ N f * r a = mvpolyPolyDef_454 c x (b' f a)) →
        ∃ R' ∈ IsSubmoduleAbsLePred p (fun _ : Fin (M f) => n) (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) 1 ((2 * linear_recurrence_eq_lem_500 coreArithmeticDef_2748 inf_place_fld_8 k + 2 : ℕ) : ℝ),
          ev _ _ (fun l => x (.inl l)) Q₀ = (x (artinGaloisDef_450 f (.inr (.inr 1)))).coeff 0 ^ p ^ (n - 1) * ev _ _ r R' :=
      fun f Ω _ _ _ _ x r hx hr => h_step_hyp_61688 γ σ ν η ζ φ 𝒜 inf_place_fld_8 k (M f) (N f) f (D' f) (b' f) c p Ω x r Q₀
        (R (f.getD 𝒜.inf)) hn h_eq_hyp_5340 (fun i => h_step_hyp_32698 _ i) (h_eq_hyp_6184 f) h_step_hyp_57534 (hR _).1 (hR _).2.1 (hR _).2.2 hx hr
    have hK1 : ((2 * linear_recurrence_eq_lem_500 coreArithmeticDef_2748 inf_place_fld_8 k + 2 : ℕ) : ℝ) ≤ k' := by exact_mod_cast (by omega : 2 * linear_recurrence_eq_lem_500 coreArithmeticDef_2748 inf_place_fld_8 k + 2 ≤ k')
    have hK2 : (k : ℝ) + 1 ≤ k' := by exact_mod_cast (by omega : k + 1 ≤ k')
    have h_mem_hyp_1784 : ∀ o : Option (Option φ), ∃ R' ∈ IsSubmoduleAbsLePred p (fun _ : ArtinGaloisNs64 σ φ M => n) (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) 1 (k' : ℝ),
        IsMvpolyPolyPropPred24 p n (mvpolyPolyDef_454 c X (mvpolyPolyDerivDef D' N)) (fun w => mvpolyPolyDef_454 c X (h_step_hyp_30012 o w)) (h_step_hyp_27344 o) Q₀ R' := by
      rintro (_ | _ | g)
      · obtain ⟨R', h1, h2⟩ := witt_subspace_prop_of_prime_coeff_lem_2 D' N M b' c h_step_hyp_20206 n hn none Q₀ _ (hprime none)
        exact ⟨R', witt_subspace_mem_lem_394 hK1 h1, h2⟩
      · obtain ⟨R', h1, h2⟩ := witt_subspace_exists_of_prime_lem_8 D' N M c h_step_hyp_20206 n hn Q₀ k h_coeff_mem_hyp_6
        exact ⟨R', witt_subspace_mem_lem_394 hK2 h1, h2⟩
      · obtain ⟨R', h1, h2⟩ := witt_subspace_prop_of_prime_coeff_lem_2 D' N M b' c h_step_hyp_20206 n hn (some g) Q₀ _ (hprime (some g))
        exact ⟨R', witt_subspace_mem_lem_394 hK1 h1, h2⟩
    choose h_step_hyp_16494 h_step_hyp_1010 using h_mem_hyp_1784
    exact ⟨Q₀, h_step_hyp_16494, h_ne_zero_hyp_604, witt_subspace_mem_lem_394 h_le_hyp_916 h_coeff_mem_hyp_6, h_step_hyp_1010⟩

end Arithmetic2.WittSubspaceWeightNs10.Loc
