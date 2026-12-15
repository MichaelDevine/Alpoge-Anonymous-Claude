module
public import Proofs.WittSubspace.WittSubspaceNs344WittSubspaceNs12

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs344
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.WittSubspaceWeightNs10.Core Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42

namespace ArtinGaloisNs264
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}

def wittMvpolyPolyDef_44 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {ι : Type} (l : ι) : MatrixLinearNs166 K n ι :=
  (threeSiteGhzOrWittVar p (fun _ : ι => n) K l).coeff 0 ^ p ^ (n - 1)

def wittCoeffPrimeDef (p : ℕ) [Fact p.Prime] (n : ℕ) (S : Type) [CommRing S] [CharP S p] : WittVector p S →+* S :=
  (iterateFrobenius S p (n - 1)).comp WittVector.constantCoeff

theorem coeff_eq_of_witt_lem_88 {S : Type} [CommRing S] [CharP S p] (y : WittVector p S) :
    wittCoeffPrimeDef p n S y = y.coeff 0 ^ p ^ (n - 1) := rfl

theorem witt_subspace_mem_of_witt_lem_2 {ι : Type} {ω : ι → ℝ} {x y : ℝ} {A : MatrixLinearNs166 K n ι} (h : A ∈ IsSubmoduleAbsLePred p _ K ω x) (hxy : x ≤ y) :
    A ∈ IsSubmoduleAbsLePred p _ K ω y := supp_iff_lem_50.2 fun a ha => (supp_iff_lem_50.1 h a ha).trans hxy

def IsWittSubspaceLePred2 {ι : Type} (hn : 0 < n) (l : ι) : ConvexMeasureNs106 fun _ : ι => n := ⟨(l, 0), hn⟩

omit [Fact p.Prime] in
theorem witt_coeff_eq_lem_62 {ι : Type} (hn : 0 < n) (l : ι) :
    (threeSiteGhzOrWittVar p (fun _ : ι => n) K l).coeff 0 = (X (IsWittSubspaceLePred2 hn l) : MatrixLinearNs166 K n ι) := dif_pos hn

theorem coeff_eq_lem_678 {ι S : Type} [CommRing S] [Algebra K S] (hn : 0 < n) (x : ArtinGaloisNs1088 p ι S) (l : ι) :
    ev K _ x ((threeSiteGhzOrWittVar p (fun _ : ι => n) K l).coeff 0) = (x l).coeff 0 := by
  rw [witt_coeff_eq_lem_62 hn, ideal_eq_lem_354]
  rfl

theorem artin_galois_eq_lem_1330 {ι S : Type} [CommRing S] [Algebra K S] [CharP S p] (hn : 0 < n) (x : ArtinGaloisNs1088 p ι S) (l : ι) :
    ev K _ x (wittMvpolyPolyDef_44 p K n l) = wittCoeffPrimeDef p n S (x l) := by
  rw [wittMvpolyPolyDef_44, map_pow, coeff_eq_lem_678 hn, coeff_eq_of_witt_lem_88]

theorem artin_galois_ne_zero_lem_418 {ι : Type} (hn : 0 < n) (l : ι) : wittMvpolyPolyDef_44 p K n l ∈ IsSubmoduleAbsLePred p _ K 1 1 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [wittMvpolyPolyDef_44, witt_coeff_eq_lem_62 hn, X_pow_eq_monomial]
  refine supp_iff_lem_50.2 fun a ha => ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), deg_ne_lem, Finsupp.weight_apply, Finsupp.sum_single_index (by simp)]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp only [val_iff_lem_160, IsWittSubspaceLePred2, Pi.one_apply, nsmul_eq_mul, Nat.succ_sub_one]
  push_cast
  rw [pow_succ (p : ℝ) m]
  field_simp
  simp

theorem sum_prod_mem_of_witt_lem {ι α : Type} (s : Finset α) (A : α → MatrixLinearNs166 K n ι) (d : α → ℝ) (h : ∀ a ∈ s, A a ∈ IsSubmoduleAbsLePred p _ K 1 (d a)) :
    ∏ a ∈ s, A a ∈ IsSubmoduleAbsLePred p _ K 1 (∑ a ∈ s, d a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using abs_mem_lem_232 (Submodule.zero_mem (IsSubmoduleAbsLePred p (fun _ : ι => n) K 1 0)) 0
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact witt_subspace_mem_lem_190 (h a (Finset.mem_insert_self _ _)) (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

theorem artin_galois_mem_of_mvpoly_poly_lem_6 {ι : Type} (hn : 0 < n) {F : MvPolynomial ι ℤ} {c : ℕ} (hF : F.totalDegree ≤ c) :
    aeval (wittMvpolyPolyDef_44 p K n) F ∈ IsSubmoduleAbsLePred p (fun _ : ι => n) K 1 c := by
  rw [aeval_def, eval₂_eq]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [← Algebra.smul_def]
  refine zsmul_mem (witt_subspace_mem_of_witt_lem_2 (sum_prod_mem_of_witt_lem _ _ (fun l => (a l : ℝ) * 1) fun l _ => abs_mem_lem_232 (artin_galois_ne_zero_lem_418 hn l) _) ?_) _
  have := (le_totalDegree ha).trans hF
  simp only [mul_one]
  exact_mod_cast this

theorem polynomial_rings_eq_of_mvpoly_poly_lem_142 {ι A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (x : ι → A) (F : MvPolynomial ι ℤ) :
    f (aeval x F) = aeval (fun l => f (x l)) F := by
  have : f.comp (aeval x : MvPolynomial ι ℤ →ₐ[ℤ] A).toRingHom = (aeval fun l => f (x l) : MvPolynomial ι ℤ →ₐ[ℤ] B).toRingHom :=
    ringHom_ext (fun r => by simp) fun l => by simp
  exact DFunLike.congr_fun this F

theorem artin_galois_eq_of_witt_mvpoly_lem {ι S : Type} [CommRing S] [Algebra (MatrixLinearNs370.AlgClosureLoc6 p) S] (x : ι → WittVector p S) (F : MvPolynomial ι ℤ) :
    wittMvpolyPolyDef_6 p (MatrixLinearNs370.AlgClosureLoc6 p) x (up p F) = aeval x F := by
  have : (wittMvpolyPolyDef_6 p (MatrixLinearNs370.AlgClosureLoc6 p) x).comp (MvPolynomial.map (Int.castRingHom _)) =
      (aeval x : MvPolynomial ι ℤ →ₐ[ℤ] _).toRingHom :=
    ringHom_ext (fun r => by simp) fun l => by simp [wittMvpolyPolyDef_6]
  exact DFunLike.congr_fun this F

theorem witt_subspace_eq_of_witt_mvpoly_lem_26 {α β S : Type} [CommRing S] [Algebra (MatrixLinearNs370.AlgClosureLoc6 p) S] [CharP S p] (hn : 0 < n) (x : ArtinGaloisNs1088 p (α ⊕ β) S)
    (F : MvPolynomial α ℤ) :
    ev (MatrixLinearNs370.AlgClosureLoc6 p) _ x (coeffDef_64 p (MatrixLinearNs370.AlgClosureLoc6 p) n (β := β) (up p F)) = wittCoeffPrimeDef p n S (aeval (x ∘ .inl) F) := by
  rw [coeffDef_64, artin_galois_eq_of_witt_mvpoly_lem, map_pow, coeff_eq_of_witt_lem_88]
  congr 1
  have h₁ := polynomial_rings_eq_of_mvpoly_poly_lem_142 ((ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : α ⊕ β => n) x).toRingHom.comp WittVector.constantCoeff)
    (fun a => threeSiteGhzOrWittVar p (fun _ : α ⊕ β => n) (MatrixLinearNs370.AlgClosureLoc6 p) (.inl a)) F
  have h₂ := polynomial_rings_eq_of_mvpoly_poly_lem_142 (WittVector.constantCoeff (p := p) (R := S)) (x ∘ .inl) F
  refine h₁.trans (Eq.trans ?_ h₂.symm)
  congr 2
  funext a
  exact coeff_eq_lem_678 hn x _

theorem matrix_linear_mem_lem_1642 {ι : Type} {A : MatrixLinearNs166 K n ι} {c : ℝ} (t₀ : ℝ) (h : A ∈ submoduleAbsDef_16 p _ K 1 c) :
    A ∈ IsSubmoduleAbsLePred p _ K (fun _ => t₀) (t₀ * c) := by
  refine supp_iff_lem_50.2 fun a ha => le_of_eq ?_
  rw [← supp_iff_lem_32.1 h a ha]
  simp only [deg_ne_lem, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, nsmul_eq_mul, Pi.one_apply]
  exact Finset.sum_congr rfl fun v _ => by ring

variable {σ ν ζ φ : Type}

def injAbsDef_10 (σ ν : Type) (f : Option φ) : Option ζ → WittSubspaceNs64 σ ν φ ⊕ CoreArithmeticNs818 ζ φ :=
  fun o => o.elim (.inl (.inr (.inl f))) fun w => .inr (.inl (f, w))

theorem inj_abs_lt_lem_18 (f : Option φ) : Function.Injective (injAbsDef_10 σ ν (ζ := ζ) f) := by
  rintro (_ | a) (_ | b) h <;> simp_all [injAbsDef_10]

def mvpolyPolyProdDef_2 [Fintype φ] (k : ℕ) (D : MvPolynomial (σ ⊕ ν) ℤ) (bi : Option φ → ν) : MvPolynomial (WittSubspaceNs64 σ ν φ) ℤ :=
  rename .inl (hom k D) * (absDef bi σ none *
    (X (.inl none) * (∏ f : φ, X (.inr (.inl (some f)))) * ∏ f : φ, X (.inr (.inr (f, 0)))))

theorem artin_galois_eq_of_mvpoly_poly_lem_30 [Fintype φ] (k : ℕ) (D : MvPolynomial (σ ⊕ ν) ℤ) (bi : Option φ → ν) :
    mvpolyPolyAbsDef_82 k D bi = mvpolyPolyProdDef_2 k D bi * X (.inr (.inl none)) := by
  rw [mvpolyPolyAbsDef_82, mvpolyPolyProdDef_2, prod_eq_lem_2, Fintype.prod_option]
  ring

theorem card_tot_deg_le_of_mvpoly_poly_lem_16 [Fintype φ] {k : ℕ} {D : MvPolynomial (σ ⊕ ν) ℤ} (bi : Option φ → ν) (h : (hom k D).totalDegree ≤ k) :
    (mvpolyPolyProdDef_2 k D bi).totalDegree ≤ k + 2 + 2 * Fintype.card φ := by
  have prod : ∀ g : φ → WittSubspaceNs64 σ ν φ, (∏ f : φ, (X (g f) : MvPolynomial (WittSubspaceNs64 σ ν φ) ℤ)).totalDegree ≤ Fintype.card φ :=
    fun g => (totalDegree_finset_prod _ _).trans (by simp)
  have h₀ := (totalDegree_rename_le (Sum.inl : _ → WittSubspaceNs64 σ ν φ) (hom k D)).trans h
  have h₁ := prod fun f => .inr (.inl (some f))
  have h₂ := prod fun f => .inr (.inr (f, 0))
  refine (totalDegree_mul _ _).trans ?_
  refine (Nat.add_le_add h₀ ((totalDegree_mul _ _).trans (Nat.add_le_add (totalDegree_X _).le
    ((totalDegree_mul _ _).trans (Nat.add_le_add ((totalDegree_mul _ _).trans
      (Nat.add_le_add (totalDegree_X _).le h₁)) h₂))))).trans (by omega)

theorem core_arithmetic_nonempty_lem [Fintype φ] [DecidableEq φ] (hH : MvpolyPolyCoeffStruct40) {k a : ℕ} {D : MvPolynomial (σ ⊕ ν) ℤ}
    {b : Option φ → ζ → MvPolynomial (σ ⊕ ν) ℤ} {bi : Option φ → ν} (hD : D.totalDegree ≤ k)
    (hb : ∀ f w, (b f w).totalDegree ≤ k) {S : Type} [Field S] [CharP S p] (x : ArtinGaloisNs1088 p (WittSubspaceNs64 σ ν φ ⊕ CoreArithmeticNs818 ζ φ) S)
    (h0 : (aeval (x ∘ .inl) (mvpolyPolyAbsDef_82 k D bi)).coeff 0 ≠ 0)
    (hr : ∀ l, aeval (x ∘ .inl) (mvpolyPolyAbsDef_82 k D bi) * x (.inr l) = aeval (x ∘ .inl) (mvpolyPolyAbsDef_68 k a D b bi l)) :
    ∃ (t : ArtinGaloisNs1088 p (σ ⊕ ν) S) (y : Option φ → ArtinGaloisNs1088 p ζ S), (x (.inl (.inl none))).coeff 0 ≠ 0 ∧
      (x (.inl (.inl (some (.inr (bi none)))))).coeff 0 ≠ 0 ∧ (∀ f, (x (.inl (.inr (.inl f)))).coeff 0 ≠ 0) ∧
      (aeval t D).coeff 0 ≠ 0 ∧ (∀ l, x (.inl (.inl (some l))) = x (.inl (.inl none)) * t l) ∧
      (∀ f w, x (.inr (.inl (f, w))) = x (.inl (.inr (.inl f))) * y f w ∧ aeval t D * y f w = aeval t (b f w)) ∧
      ∀ f, x (.inr (.inr (f, 0))) * x (.inl (.inr (.inr (f, 0)))) * x (.inl (.inl (some (.inr (bi none))))) =
          x (.inl (.inr (.inr (f, 1)))) * x (.inl (.inl (some (.inr (bi (some f)))))) * x (.inl (.inr (.inl none))) ^ a ∧
        x (.inr (.inr (f, 1))) * x (.inl (.inr (.inr (f, 0)))) =
          1 - x (.inl (.inr (.inr (f, 2)))) * x (.inl (.inr (.inr (f, 1)))) * x (.inl (.inr (.inl (some f)))) ^ a := by
  have ne : ∀ {y : WittVector p S}, y.coeff 0 ≠ 0 → y ≠ 0 := fun h e => h (by rw [e, WittVector.zero_coeff])
  have left : ∀ {y z : WittVector p S}, (y * z).coeff 0 ≠ 0 → y.coeff 0 ≠ 0 := fun h =>
    left_ne_zero_of_mul (by rwa [WittVector.mul_coeff_zero] at h)
  have right : ∀ {y z : WittVector p S}, (y * z).coeff 0 ≠ 0 → z.coeff 0 ≠ 0 := fun h =>
    right_ne_zero_of_mul (by rwa [WittVector.mul_coeff_zero] at h)
  have split : ∀ f, aeval (x ∘ .inl) (prod_eq_lem_2 σ ν (Finset.univ : Finset φ)) =
      aeval (x ∘ .inl) (prod_eq_lem_2 σ ν (Finset.univ.erase f)) * x (.inl (.inr (.inr (f, 0)))) := fun f => by
    rw [prod_eq_lem_2, prod_eq_lem_2, ← Finset.mul_prod_erase _ _ (Finset.mem_univ f)]
    simp only [map_mul, aeval_X, Function.comp]
    ring
  simp only [mvpolyPolyAbsDef_82, map_mul, aeval_rename, absDef, aeval_X] at h0 hr
  have hm := right (right h0)
  have hm' := hm
  rw [prod_eq_lem_2, map_mul, map_mul, aeval_X] at hm'
  have hN := left (left hm')
  have hβ := left (right h0)
  have hn : ∀ f, (x (.inl (.inr (.inl f)))).coeff 0 ≠ 0 := fun f => by
    have := right (left hm')
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ f), map_mul, aeval_X] at this
    exact left this
  obtain ⟨N', hN'⟩ := (WittVector.isUnit_of_coeff_zero_ne_zero _ hN).exists_right_inv
  choose n' hn' using fun f => (WittVector.isUnit_of_coeff_zero_ne_zero _ (hn f)).exists_right_inv
  simp only [Function.comp] at hN' hN hβ
  have ht : ∀ l, x (.inl (.inl (some l))) = x (.inl (.inl none)) * (N' * x (.inl (.inl (some l)))) := fun l => by
    rw [← mul_assoc, hN', one_mul]
  have hom' : ∀ F : MvPolynomial (σ ⊕ ν) ℤ, F.totalDegree ≤ k → aeval ((x ∘ .inl) ∘ .inl) (hom k F) =
      x (.inl (.inl none)) ^ k * aeval (fun l => N' * x (.inl (.inl (some l)))) F :=
    fun F hF => ((hH _ k).1 F hF).2.2 _ _ _ ht
  have h_eq_hyp_6942 := left h0
  refine ⟨fun l => N' * x (.inl (.inl (some l))), fun f w => n' f * x (.inr (.inl (f, w))), hN, hβ, hn,
    right (hom' D hD ▸ h_eq_hyp_6942), ht, fun f w => ⟨by rw [← mul_assoc, hn', one_mul], ?_⟩, fun f => ⟨?_, ?_⟩⟩
  · have h := hr (.inl (f, w))
    simp only [mvpolyPolyAbsDef_68, map_mul, aeval_rename, absDef, aeval_X, hom' D hD, hom' _ (hb f w), Function.comp] at h
    refine mul_left_cancel₀ (mul_ne_zero (pow_ne_zero k (ne hN)) (mul_ne_zero (ne hβ) (ne hm))) ?_
    simp only [Function.comp]
    linear_combination n' f * h + x (.inl (.inl none)) ^ k * aeval (fun l => N' * x (.inl (.inl (some l)))) (b f w) *
      x (.inl (.inl (some (.inr (bi none))))) * aeval (x ∘ .inl) (prod_eq_lem_2 σ ν (Finset.univ : Finset φ)) * hn' f
  · have h := hr (.inr (f, 0))
    simp only [mvpolyPolyAbsDef_68, map_mul, map_pow, aeval_rename, absDef, aeval_X, if_true, split f, Function.comp] at h
    refine mul_left_cancel₀ (mul_ne_zero (ne h_eq_hyp_6942) (ne (left (split f ▸ hm)))) ?_
    linear_combination h
  · have h := hr (.inr (f, 1))
    simp only [mvpolyPolyAbsDef_68, map_mul, map_pow, map_sub, map_one, aeval_rename, absDef, aeval_X, one_ne_zero, if_false, split f,
      Function.comp] at h
    refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (ne h_eq_hyp_6942) (ne (left (split f ▸ hm)))) (ne hβ)) ?_
    linear_combination h

def bound (c n k : ℕ) : ℕ := n * k * (k + 3 + 2 * c) + 2

theorem artin_galois_exists_of_mvpoly_poly_lem_66 (hT : PolynomialRingsNs54) (hH : MvpolyPolyCoeffStruct40) [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ] [DecidableEq φ] {k : ℕ}
    (hn : 0 < n) (hk : 0 < k) (D : MvPolynomial (σ ⊕ ν) ℤ) (b : Option φ → ζ → MvPolynomial (σ ⊕ ν) ℤ) (bi : Option φ → ν)
    (Q₀ : MatrixLinearNs166 (MatrixLinearNs370.AlgClosureLoc6 p) n σ) (R : Option φ → MatrixLinearNs166 (MatrixLinearNs370.AlgClosureLoc6 p) n ζ) (hD : D.totalDegree ≤ k)
    (hb : ∀ f w, (b f w).totalDegree ≤ k) (hQ : Q₀ ≠ 0) (h_coeff_mem_hyp_6 : Q₀ ∈ IsSubmoduleAbsLePred p _ _ 1 k)
    (hR : ∀ f, R f ∈ IsSubmoduleAbsLePred p _ _ 1 k ∧ IsMvpolyPolyPropPred24 p n D (b f) (bi f) Q₀ (R f)) :
    ∃ P, WittSubspaceStruct4 p (MatrixLinearNs370.AlgClosureLoc6 p) n (up p (mvpolyPolyAbsDef_82 k D bi)) (fun l => up p (mvpolyPolyAbsDef_68 k (n * k) D b bi l))
        (fun s : Option σ => .inl (s.map .inl)) (fun f => .inr (.inr (f, 0))) (bound (Fintype.card φ) n k) P ∧
      ∀ (τ : WittSubspaceNs64 σ ν φ ⊕ CoreArithmeticNs818 ζ φ → ℝ) (t₀ : ℝ), τ (.inl (.inr (.inl none))) = t₀ → (∀ w, τ (.inr (.inl (none, w))) = t₀) →
        P ∈ IsSubmoduleAbsLePred p _ _ τ (t₀ * (n * k : ℕ)) := by
  obtain ⟨-, -, -, h_step_hyp_21922, val_fld_5316⟩ := hT p (MatrixLinearNs370.AlgClosureLoc6 p) n
  choose R' h_step_hyp_50382 _ hR' using fun f => val_fld_5316 k (R f) hn (hR f).1
  obtain ⟨Q', h_step_hyp_24676, h_lt_hyp_2238, hQ'⟩ := val_fld_5316 k Q₀ hn h_coeff_mem_hyp_6
  obtain ⟨a, ha⟩ : ∃ a, n * k = a + 1 := Nat.exists_eq_succ_of_ne_zero (Nat.mul_pos hn hk).ne'
  have matrix_linear_mem_of_matrix_lem_78 := fun f : Option φ => h_step_hyp_21922 (injAbsDef_10 σ ν (ζ := ζ) f) (inj_abs_lt_lem_18 f)
  have inj : Function.Injective fun s : Option σ => (.inl (.inl (s.map .inl)) : WittSubspaceNs64 σ ν φ ⊕ CoreArithmeticNs818 ζ φ) := by
    rintro (_ | s) (_ | s') h <;> simp_all
  have h_step_hyp_5818 : ∀ f, pull p _ n (injAbsDef_10 σ ν f) (R' f) ∈ IsSubmoduleAbsLePred p _ (MatrixLinearNs370.AlgClosureLoc6 p) 1 (n * k : ℕ) := fun f =>
    (matrix_linear_mem_of_matrix_lem_78 f).1 1 _ _ (supp_iff_lem_50.2 fun c hc => (supp_iff_lem_32.1 (h_step_hyp_50382 f) c hc).le)
  have matrix_linear_mem_of_mvpoly_poly_lem_134 : n * k + 2 ≤ bound (Fintype.card φ) n k := by
    rw [bound]
    nlinarith [Nat.zero_le (n * k * (k + 2 + 2 * Fintype.card φ))]
  have val : ∀ (S : Type) [Field S] [Algebra (MatrixLinearNs370.AlgClosureLoc6 p) S] [CharP S p] (x : ArtinGaloisNs1088 p (WittSubspaceNs64 σ ν φ ⊕ CoreArithmeticNs818 ζ φ) S),
      (wittMvpolyPolyDef_6 p (MatrixLinearNs370.AlgClosureLoc6 p) (x ∘ .inl) (up p (mvpolyPolyAbsDef_82 k D bi))).coeff 0 ≠ 0 →
      (∀ l, wittMvpolyPolyDef_6 p (MatrixLinearNs370.AlgClosureLoc6 p) (x ∘ .inl) (up p (mvpolyPolyAbsDef_82 k D bi)) * x (.inr l) =
        wittMvpolyPolyDef_6 p (MatrixLinearNs370.AlgClosureLoc6 p) (x ∘ .inl) (up p (mvpolyPolyAbsDef_68 k (n * k) D b bi l))) →
      ∃ (q : S) (r : Option φ → S), wittCoeffPrimeDef p n S (x (.inl (.inl (some (.inr (bi none)))))) ≠ 0 ∧
        ev _ _ x (pull p _ n (fun s : Option σ => .inl (.inl (s.map .inl))) Q') =
          wittCoeffPrimeDef p n S (x (.inl (.inl none))) ^ (n * k) * q ∧
        (∀ f, ev _ _ x (pull p _ n (injAbsDef_10 σ ν f) (R' f)) = wittCoeffPrimeDef p n S (x (.inl (.inr (.inl f)))) ^ (n * k) * r f ∧
          wittCoeffPrimeDef p n S (x (.inl (.inl none))) * q = wittCoeffPrimeDef p n S (x (.inl (.inl (some (.inr (bi f)))))) * r f) ∧
        ∀ f, x (.inr (.inr (f, 0))) * x (.inl (.inr (.inr (f, 0)))) * x (.inl (.inl (some (.inr (bi none))))) =
            x (.inl (.inr (.inr (f, 1)))) * x (.inl (.inl (some (.inr (bi (some f)))))) *
              x (.inl (.inr (.inl none))) ^ (n * k) ∧
          x (.inr (.inr (f, 1))) * x (.inl (.inr (.inr (f, 0)))) = 1 - x (.inl (.inr (.inr (f, 2)))) *
            x (.inl (.inr (.inr (f, 1)))) * x (.inl (.inr (.inl (some f)))) ^ (n * k) := by
    intro S _ _ _ x h0 hr
    simp only [artin_galois_eq_of_witt_mvpoly_lem] at h0 hr
    obtain ⟨t, y, hN, hβ, hn', h_step_hyp_24056, ht, hy, matrixLinearDef_1242⟩ := core_arithmetic_nonempty_lem hH hD hb x h0 hr
    refine ⟨ev _ _ (fun l => t (.inl l)) Q₀, fun f => ev _ _ (y f) (R f), pow_ne_zero _ hβ, ?_, fun f => ⟨?_, ?_⟩, matrixLinearDef_1242⟩
    · rw [(h_step_hyp_21922 _ inj).2.2.1]
      exact hQ' S _ _ hN fun w => ht (.inl w)
    · rw [(matrix_linear_mem_of_matrix_lem_78 f).2.2.1]
      exact hR' f S _ _ (hn' f) fun w => (hy f w).1
    · rw [(hR f).2 S t (y f) (Ne.isUnit h_step_hyp_24056) fun w j _ => congrArg (·.coeff j) (hy f w).2, ht, map_mul, mul_assoc]
      rfl
  refine ⟨pull p _ n (injAbsDef_10 σ ν none) (R' none), ⟨witt_subspace_mem_of_witt_lem_2 (h_step_hyp_5818 none) (Nat.cast_le.2 (by omega)), fun f => ?_, ?_⟩,
    fun τ t₀ h₁ h₂ => (matrix_linear_mem_of_matrix_lem_78 none).1 τ _ _ ?_⟩
  · refine ⟨wittMvpolyPolyDef_44 p _ n (.inl (.inr (.inr (f, 2)))) * wittMvpolyPolyDef_44 p _ n (.inr (.inr (f, 0))) *
      pull p _ n (injAbsDef_10 σ ν (some f)) (R' (some f)) +
        wittMvpolyPolyDef_44 p _ n (.inr (.inr (f, 1))) * pull p _ n (injAbsDef_10 σ ν none) (R' none), ?_, ?_⟩
    · have matrix_linear_prop_lem_1956 : ((n * k : ℕ) : ℝ) + 2 ≤ bound (Fintype.card φ) n k := by exact_mod_cast matrix_linear_mem_of_mvpoly_poly_lem_134
      exact add_mem (witt_subspace_mem_of_witt_lem_2 (witt_subspace_mem_lem_190 (witt_subspace_mem_lem_190 (artin_galois_ne_zero_lem_418 hn _) (artin_galois_ne_zero_lem_418         hn _)) (h_step_hyp_5818 _)) (by linarith))
        (witt_subspace_mem_of_witt_lem_2 (witt_subspace_mem_lem_190 (artin_galois_ne_zero_lem_418 hn _) (h_step_hyp_5818 _)) (by linarith))
    · intro S _ _ x h0 hr
      have : CharP S p := charP_of_injective_algebraMap (algebraMap (MatrixLinearNs370.AlgClosureLoc6 p) S).injective p
      obtain ⟨q, r, hβ, -, hr', matrixLinearDef_1242⟩ := val S x h0 hr
      have hA := congrArg (wittCoeffPrimeDef p n S) (matrixLinearDef_1242 f).1
      have hμ := congrArg (wittCoeffPrimeDef p n S) (matrixLinearDef_1242 f).2
      simp only [map_mul, map_pow, map_sub, map_one] at hA hμ
      have hu : ev _ _ x (coeffDef_60 p (MatrixLinearNs370.AlgClosureLoc6 p) n (β := CoreArithmeticNs818 ζ φ) (.inr (.inr (f, 0)) : WittSubspaceNs64 σ ν φ)) = _ :=
        artin_galois_eq_lem_1330 hn x (.inl (.inr (.inr (f, 0))))
      simp only [map_mul, map_sub, map_add, artin_galois_eq_lem_1330 hn, hu, (hr' none).1, (hr' (some f)).1]
      refine mul_left_cancel₀ hβ ?_
      linear_combination (-(wittCoeffPrimeDef p n S (x (.inl (.inr (.inr (f, 2))))) *
          wittCoeffPrimeDef p n S (x (.inl (.inr (.inl (some f))))) ^ (n * k) * r (some f))) * hA -
        (wittCoeffPrimeDef p n S (x (.inl (.inl (some (.inr (bi none)))))) * wittCoeffPrimeDef p n S (x (.inl (.inr (.inl none)))) ^ (n * k) *
          r none) * hμ +
        (wittCoeffPrimeDef p n S (x (.inl (.inr (.inr (f, 2))))) * wittCoeffPrimeDef p n S (x (.inl (.inr (.inr (f, 1))))) *
          wittCoeffPrimeDef p n S (x (.inl (.inr (.inl (some f))))) ^ (n * k) *
          wittCoeffPrimeDef p n S (x (.inl (.inr (.inl none)))) ^ (n * k)) * ((hr' (some f)).2 - (hr' none).2)
  · refine ⟨Q', (n * k : ℕ), aeval (wittMvpolyPolyDef_44 p _ n) (mvpolyPolyProdDef_2 k D bi) ^ (n * k) * wittMvpolyPolyDef_44 p _ n (.inl none) ^ a *
      wittMvpolyPolyDef_44 p _ n (.inl (some (.inr (bi none)))), n * k, by omega, h_lt_hyp_2238 hQ, h_step_hyp_24676, Nat.cast_le.2 (by omega), ?_, ?_⟩
    · refine witt_subspace_mem_of_witt_lem_2 (witt_subspace_mem_lem_190 (witt_subspace_mem_lem_190 (abs_mem_lem_232 (artin_galois_mem_of_mvpoly_poly_lem_6 hn (card_tot_deg_le_of_mvpoly_poly_lem_16 bi ((hH _ k).1 D hD).1)) _)
        (abs_mem_lem_232 (artin_galois_ne_zero_lem_418 hn _) _)) (artin_galois_ne_zero_lem_418 hn _)) ?_
      have : n * k * (k + 2 + 2 * Fintype.card φ) + a * 1 + 1 ≤ bound (Fintype.card φ) n k := by
        rw [bound]
        nlinarith
      exact_mod_cast this
    · intro S _ _ x h0 hr
      have : CharP S p := charP_of_injective_algebraMap (algebraMap (MatrixLinearNs370.AlgClosureLoc6 p) S).injective p
      obtain ⟨q, r, -, hq, hr', -⟩ := val S x h0 hr
      have hc : ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (x ∘ .inl) (aeval (wittMvpolyPolyDef_44 p (MatrixLinearNs370.AlgClosureLoc6 p) n) (mvpolyPolyProdDef_2 k D bi)) =
          wittCoeffPrimeDef p n S (aeval (x ∘ .inl) (mvpolyPolyProdDef_2 k D bi)) := by
        rw [polynomial_rings_eq_of_mvpoly_poly_lem_142 (wittCoeffPrimeDef p n S)]
        refine (polynomial_rings_eq_of_mvpoly_poly_lem_142 (ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (x ∘ .inl)).toRingHom _ _).trans ?_
        congr 2
        funext l
        exact artin_galois_eq_lem_1330 hn _ l
      rw [map_sub, map_mul, map_mul, map_pow, witt_subspace_eq_of_witt_mvpoly_lem_26 hn, hq, (hr' none).1, (h_step_hyp_21922 _ Sum.inl_injective).2.2.1, map_mul,
        map_mul, map_pow, map_pow, hc, artin_galois_eq_lem_1330 hn, artin_galois_eq_lem_1330 hn, artin_galois_eq_of_mvpoly_poly_lem_30, map_mul, map_mul, aeval_X, mul_pow, ha]
      simp only [Function.comp]
      linear_combination (wittCoeffPrimeDef p n S (aeval (x ∘ .inl) (mvpolyPolyProdDef_2 k D bi)) ^ (a + 1) *
        wittCoeffPrimeDef p n S (x (.inl (.inr (.inl none)))) ^ (a + 1) * wittCoeffPrimeDef p n S (x (.inl (.inl none))) ^ a) * (hr' none).2
  · have : τ ∘ injAbsDef_10 σ ν none = fun _ => t₀ := by
      funext o
      cases o with
      | none => exact h₁
      | some w => exact h₂ w
    rw [this]
    exact matrix_linear_mem_lem_1642 t₀ (h_step_hyp_50382 none)

end ArtinGaloisNs264

theorem card_eq_lem_308 : IsMvpolyPolyPrimeExistsPred10 := fun hT hH _ _ _ φ _ _ _ _ _ n k hn hk =>
  ⟨ArtinGaloisNs264.bound (Fintype.card φ) n k, fun _ _ D b bi Q₀ R => ArtinGaloisNs264.artin_galois_exists_of_mvpoly_poly_lem_66 hT hH hn hk D b bi Q₀ R⟩

end Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs344
