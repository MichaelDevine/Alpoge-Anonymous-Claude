import Proofs.WittSubspace.IsValidWittAuxiliaryPolyWittSubspaceNs514Part2
import Foundations.WittJets.WittJetPolynomialsWittSubspace328

section

noncomputable section
namespace Arithmetic2.WittSubspaceWeightNs10.IsValidWittAuxiliaryPolynomial
open WittJetPolynomials

variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {Φ : FilteredRingGrading S} {α m : ℕ} {γ δ : ℤ}
  {a b : WittVector p S}

omit [Fact p.Prime] in
theorem WittSubspaceNs514.witt_subspace_prop_of_mono_lem_2 (hΦ : Monotone Φ.F) (ha : WittSubspaceNs514 p Φ α γ m a) {j : ℕ} (hj : j ≤ m) :
    LinearRecurrenceNs54 Φ (γ + α * j) j a := fun i hi =>
  hΦ (mul_le_mul_of_nonneg_right (by gcongr) (by positivity)) (ha i (hi.trans hj))

omit [Fact p.Prime] in
theorem WittSubspaceNs514.mono (hΦ : Monotone Φ.F) (ha : WittSubspaceNs514 p Φ α γ m a) (h : γ ≤ δ) :
    WittSubspaceNs514 p Φ α δ m a :=
  fun j hj => hΦ (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (ha j hj)

theorem WittSubspaceNs514.mvpoly_poly_eq_lem_20 : WittSubspaceNs514 p Φ α γ m (0 : WittVector p S) := fun j _ => by
  rw [WittVector.zero_coeff]
  exact zero_mem _

theorem WittSubspaceNs514.add (hΦ : Monotone Φ.F) (ha : WittSubspaceNs514 p Φ α γ m a) (hb : WittSubspaceNs514 p Φ α γ m b) :
    WittSubspaceNs514 p Φ α γ m (a + b) :=
  fun j hj => (LinearRecurrenceNs54.add (ha.witt_subspace_prop_of_mono_lem_2 hΦ hj) (hb.witt_subspace_prop_of_mono_lem_2 hΦ hj)) j le_rfl

theorem WittSubspaceNs514.mvpoly_poly_eq_lem_14 (hΦ : Monotone Φ.F) (ha : WittSubspaceNs514 p Φ α γ m a) : WittSubspaceNs514 p Φ α γ m (-a) :=
  fun j hj => (LinearRecurrenceNs54.mvpoly_poly_eq_lem_14 (ha.witt_subspace_prop_of_mono_lem_2 hΦ hj)) j le_rfl

theorem WittSubspaceNs514.core_arithmetic_prop_lem_8 (hΦ : Monotone Φ.F) {ι : Type} {t : Finset ι} {c : ι → WittVector p S}
    (h : ∀ i ∈ t, WittSubspaceNs514 p Φ α γ m (c i)) : WittSubspaceNs514 p Φ α γ m (∑ i ∈ t, c i) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact WittSubspaceNs514.mvpoly_poly_eq_lem_20
  | insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add hΦ
        (ih fun l hl => h l (Finset.mem_insert_of_mem hl))

omit [Fact p.Prime] in
theorem WittSubspaceNs514.prime_mono_coeff_eq_zero_lem (hΦ : Monotone Φ.F) (ha : LinearRecurrenceNs54 Φ γ m a) : WittSubspaceNs514 p Φ α γ m a :=
  fun j hj => hΦ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
      (by positivity))
    (ha j hj)

omit [Fact p.Prime] in
theorem WittSubspaceNs514.witt_subspace_prop_of_mono_coeff_lem (hΦ : Monotone Φ.F) (ha : LinearRecurrenceNs54 Φ γ m a) (h0 : a.coeff 0 = 0) :
    WittSubspaceNs514 p Φ α (γ - α) m a := by
  intro j hj
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · rw [h0]
    exact zero_mem _
  · refine hΦ (mul_le_mul_of_nonneg_right ?_ (by positivity)) (ha j hj)
    have h1 : (1 : ℤ) ≤ j := by exact_mod_cast hj0
    have hα : (0 : ℤ) ≤ α := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h1 hα]

theorem WittSubspaceNs514.witt_subspace_prop_lem_328 {i : ℕ} {x : S} (hx : x ∈ Φ.F ((γ + α * i) * (p : ℤ) ^ i)) :
    WittSubspaceNs514 p Φ α γ m (WittSubspaceNs716.witt_subspace_prop_lem_328 p i x) := by
  intro j _
  rw [WittSubspaceNs716.witt_coeff_abs_eq_lem]
  split_ifs with h
  · subst h
    exact hx
  · exact zero_mem _

theorem WittSubspaceNs514.congr (ha : WittSubspaceNs514 p Φ α γ m a)
    (h : WittVector.truncate (m + 1) a = WittVector.truncate (m + 1) b) : WittSubspaceNs514 p Φ α γ m b := by
  intro j hj
  have := congrArg (fun x => x.coeff ⟨j, Nat.lt_succ_of_le hj⟩) h
  simp only [WittVector.coeff_truncate] at this
  rw [← this]
  exact ha j hj

theorem WittSubspaceNs514.mul [CharP S p] (hΦ : Monotone Φ.F) (ha : WittSubspaceNs514 p Φ α γ m a)
    (hb : WittSubspaceNs514 p Φ α δ m b) :
    WittSubspaceNs514 p Φ α (γ + δ) m (a * b) := by
  refine WittSubspaceNs514.congr (a := (∑ i ∈ Finset.range (m + 1), WittSubspaceNs716.witt_subspace_prop_lem_328 p i (a.coeff i)) *
    (∑ i ∈ Finset.range (m + 1), WittSubspaceNs716.witt_subspace_prop_lem_328 p i (b.coeff i))) ?_ ?_
  · rw [Finset.sum_mul_sum]
    refine WittSubspaceNs514.core_arithmetic_prop_lem_8 hΦ fun i hi => WittSubspaceNs514.core_arithmetic_prop_lem_8 hΦ fun l hl => ?_
    rw [WittSubspaceNs716.witt_subspace_eq_lem_3400]
    apply WittSubspaceNs514.witt_subspace_prop_lem_328
    have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hl' : l ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    have h1 := Φ.pow (ha i hi') (p ^ l)
    have h2 := Φ.pow (hb l hl') (p ^ i)
    convert Φ.mul h1 h2 using 2
    push_cast
    ring
  · rw [map_mul, map_mul, ← WittSubspaceNs716.witt_coeff_sum_mem_lem, ← WittSubspaceNs716.witt_coeff_sum_mem_lem]

def wittMonoDef_2 (hΦ : Monotone Φ.F) (α : ℕ) (γ : ℤ) (m : ℕ) : AddSubgroup (WittVector p S) where
  carrier := {a | WittSubspaceNs514 p Φ α γ m a}
  add_mem' ha hb := WittSubspaceNs514.add hΦ ha hb
  zero_mem' := WittSubspaceNs514.mvpoly_poly_eq_lem_20
  neg_mem' ha := WittSubspaceNs514.mvpoly_poly_eq_lem_14 hΦ ha

def wittMonoDef_4 [CharP S p] (hΦ : Monotone Φ.F) (α m : ℕ) : FilteredRingGrading (WittVector p S) where
  F γ := wittMonoDef_2 hΦ α γ m
  one := by
    show WittSubspaceNs514 p Φ α 0 m 1
    exact WittSubspaceNs514.prime_mono_coeff_eq_zero_lem hΦ LinearRecurrenceNs54.mvpoly_poly_eq_lem
  mul {x y u v} hu core_arithmetic_eq_lem_15176 := by
    show WittSubspaceNs514 p Φ α (x + y) m (u * v)
    exact WittSubspaceNs514.mul hΦ hu core_arithmetic_eq_lem_15176

theorem witt_coeff_lt_lem_2 (j : ℕ) (a b : WittVector p S) :
    (a + b).coeff j - a.coeff j - b.coeff j
      = (WittVector.select (· < j) a + WittVector.select (· < j) b).coeff j := by
  classical
  let P : ℕ → Prop := fun l => l < j
  have IsCoreArithmeticExistsPred526 : ∀ (Q : ℕ → Prop) [DecidablePred Q] (x : WittVector p S) (l : ℕ),
      (WittVector.select Q x).coeff l = if Q l then x.coeff l else 0 := by
    intro Q _ x l
    simp [WittVector.select]
  set c := WittVector.select P a + WittVector.select P b with hc
  set a2 := WittVector.select (fun i => ¬P i) a
  set polynomial_rings_eq_lem_4406 := WittVector.select (fun i => ¬P i) b
  set c2 := WittVector.select (fun i => ¬P i) c
  have hi : ∀ (x : WittVector p S), ∀ l < j, (WittVector.select (fun i => ¬P i) x).coeff l = 0 := by
    intro x l hl
    rw [IsCoreArithmeticExistsPred526]
    simp [P, hl]
  have e : a + b = WittVector.select P c + (c2 + (a2 + polynomial_rings_eq_lem_4406)) := by
    have matrix_linear_eq_lem_13958 : WittVector.select P a + a2 = a := WittVector.select_add_select_not P a
    have artin_galois_le_lem_2990 : WittVector.select P b + polynomial_rings_eq_lem_4406 = b := WittVector.select_add_select_not P b
    rw [← add_assoc, WittVector.select_add_select_not, hc]
    linear_combination -matrix_linear_eq_lem_13958 - artin_galois_le_lem_2990
  have hab := MatrixLinearNs62.coeff_eq_zero_of_witt_lem_2 (hi a) (hi b)
  have hcab := MatrixLinearNs62.coeff_eq_zero_of_witt_lem_2 (x := c2) (hi c) hab.1
  rw [e, WittVector.coeff_add_of_disjoint j, hcab.2, hab.2]
  · rw [IsCoreArithmeticExistsPred526]
    simp only [P, lt_irrefl, ↓reduceIte]
    have h1 : c2.coeff j = c.coeff j := by rw [IsCoreArithmeticExistsPred526]; simp [P]
    have h2 : a2.coeff j = a.coeff j := by rw [IsCoreArithmeticExistsPred526]; simp [P]
    have h3 : polynomial_rings_eq_lem_4406.coeff j = b.coeff j := by rw [IsCoreArithmeticExistsPred526]; simp [P]
    rw [h1, h2, h3]
    ring
  · intro l
    by_cases hl : l < j
    · exact Or.inr (hcab.1 l hl)
    · left
      rw [IsCoreArithmeticExistsPred526]
      simp [P, hl]

omit [Fact p.Prime] in
theorem WittSubspaceNs514.witt_lt_of_mono_lem (hΦ : Monotone Φ.F) (ha : WittSubspaceNs514 p Φ α γ m a) {j : ℕ} (hj : j ≤ m) :
    LinearRecurrenceNs54 Φ (γ - α + α * j) j (WittVector.select (· < j) a) := by
  intro l hl
  have IsCoreArithmeticExistsPred526 : (WittVector.select (· < j) a).coeff l = if l < j then a.coeff l else 0 := by
    simp [WittVector.select]
  rw [IsCoreArithmeticExistsPred526]
  split_ifs with h
  · refine hΦ (mul_le_mul_of_nonneg_right ?_ (by positivity)) (ha l (hl.trans hj))
    have h1 : (l : ℤ) + 1 ≤ j := by exact_mod_cast h
    have hα : (0 : ℤ) ≤ α := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h1 hα]
  · exact zero_mem _

theorem WittSubspaceNs514.coeff_mem_of_mono_lem (hΦ : Monotone Φ.F) (ha : WittSubspaceNs514 p Φ α γ m a)
    (hb : WittSubspaceNs514 p Φ α γ m b) {j : ℕ}
    (hj : j ≤ m) : (a + b).coeff j - a.coeff j - b.coeff j ∈ Φ.F
        ((γ - α + α * j) * (p : ℤ) ^ j) := by
  rw [witt_coeff_lt_lem_2]
  exact (LinearRecurrenceNs54.add (ha.witt_lt_of_mono_lem hΦ hj) (hb.witt_lt_of_mono_lem hΦ hj)) j le_rfl

theorem WittSubspaceNs514.coeff_sum_mem_of_witt_mono_lem (hΦ : Monotone Φ.F) {ι : Type} (t : Finset ι) (c : ι → WittVector p S)
    (h : ∀ i ∈ t, WittSubspaceNs514 p Φ α γ m (c i)) {j : ℕ} (hj : j ≤ m) :
    (∑ i ∈ t, c i).coeff j - ∑ i ∈ t, (c i).coeff j ∈ Φ.F ((γ - α + α * j) * (p : ℤ) ^ j) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, WittVector.zero_coeff, sub_self]
    exact zero_mem _
  | insert i t hi ih =>
    have hmem : ∀ l ∈ t, WittSubspaceNs514 p Φ α γ m (c l) := fun l hl => h l (Finset.mem_insert_of_mem hl)
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have e : (c i + ∑ l ∈ t, c l).coeff j - ((c i).coeff j + ∑ l ∈ t, (c l).coeff j)
        = ((c i + ∑ l ∈ t, c l).coeff j - (c i).coeff j - (∑ l ∈ t, c l).coeff j)
          + ((∑ l ∈ t, c l).coeff j - ∑ l ∈ t, (c l).coeff j) := by ring
    rw [e]
    exact add_mem (WittSubspaceNs514.coeff_mem_of_mono_lem hΦ (h i (Finset.mem_insert_self _ _)) (WittSubspaceNs514.core_arithmetic_prop_lem_8 hΦ hmem) hj)
      (ih hmem)

end Arithmetic2.WittSubspaceWeightNs10.IsValidWittAuxiliaryPolynomial

theorem Arithmetic2.WittSubspaceWeightNs10.IsValidWittAuxiliaryPolynomial.prime_eq_lem_206 : ∀ (p : ℕ) [Fact p.Prime], Arithmetic2.WittSubspaceWeightNs10.IsValidWittAuxiliaryPolynomial.WittMonoCoeffStruct p := by
  intro p _ S _ _ Φ α m hΦ
  refine ⟨⟨wittMonoDef_4 hΦ α m, fun γ δ h a ha => WittSubspaceNs514.mono hΦ ha h, fun γ a => Iff.rfl⟩,
    fun γ a ha => ⟨WittSubspaceNs514.prime_mono_coeff_eq_zero_lem hΦ ha, fun h0 => WittSubspaceNs514.witt_subspace_prop_of_mono_coeff_lem hΦ ha h0⟩,
    fun γ ι t c hc j _ hjm => WittSubspaceNs514.coeff_sum_mem_of_witt_mono_lem hΦ t c hc hjm⟩

end

end

section

noncomputable section

namespace Arithmetic2.WittSubspaceWeightNs10.IsValidWittAuxiliaryPolynomial

namespace WittSubspaceDegreeNs2

open MvPolynomial WittJetPolynomials

section h_step_hyp_25286

def IsWittSubspaceLtPred44 {S : Type} [Zero S] (step : (ℕ → S) → ℕ → S) (j : ℕ) : S :=
  step (fun k => if _h : k < j then IsWittSubspaceLtPred44 step k else 0) j
termination_by j

theorem witt_subspace_eq_lem_2248 {S : Type} [Zero S] (step : (ℕ → S) → ℕ → S)
    (core_arithmetic_exists_lem_630 : ∀ e e' j, (∀ k < j, e k = e' k) → step e j = step e' j) (j : ℕ) :
    IsWittSubspaceLtPred44 step j = step (IsWittSubspaceLtPred44 step) j := by
  rw [IsWittSubspaceLtPred44]
  exact core_arithmetic_exists_lem_630 _ _ _ fun k hk => by simp [hk]

end h_step_hyp_25286

section Degree

variable {K : Type} [Field K] {R : Type} [CommRing R] [Algebra K R] {s H : ℕ}

theorem deriv_tot_deg_le_of_mvpoly_poly_lem_30 {σ Λ : Type} [CommRing Λ] (i : σ) (Q : MvPolynomial σ Λ) :
    (pderiv i Q).totalDegree ≤ Q.totalDegree := by
  classical
  conv_lhs => rw [Q.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun b hb => ?_)
  rw [pderiv_monomial]
  refine (totalDegree_monomial_le _ _).trans (le_trans ?_ (le_totalDegree hb))
  have e := tsub_add_cancel_of_le (tsub_le_self : b - Finsupp.single i 1 ≤ b)
  conv_rhs => rw [← e]
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
  exact Nat.le_add_left _ _

end Degree

section Basic

theorem coeff_le_of_witt_lem {p : ℕ} {S : Type} [CommRing S] (j n : ℕ) (a : WittVector p S) :
    (MatrixLinearNs62.mvpoly_poly_eq_lem_4 j a).coeff n = if n ≤ j then a.coeff n else 0 := rfl

end Basic

section Witt

variable (p : ℕ) {K : Type} [Field K] {R : Type} [CommRing R] [Algebra K R]

variable {s : ℕ}

variable [Fact p.Prime] {H g : ℕ} {Φ : PolynomialRingsLemmasNs K R s H} {y : R} {ξ : Fin s → R}

end Witt

end WittSubspaceDegreeNs2

end Arithmetic2.WittSubspaceWeightNs10.IsValidWittAuxiliaryPolynomial

end

end

section

noncomputable section
namespace Arithmetic2.WittSubspaceWeightNs10.IsValidWittAuxiliaryPolynomial.WittSubspaceWeightNs6
open MvPolynomial WittJetPolynomials PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 Arithmetic2.WittSubspaceWeightNs10.IsValidWittAuxiliaryPolynomial

section Weight
variable {p : ℕ}

theorem sum_eq_lem_38 {σ : Type} [Fintype σ] (w : σ → ℕ) (b : σ →₀ ℕ) :
    Finsupp.weight w b = ∑ v, b v * w v := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp only [smul_eq_mul]

theorem witt_subspace_le_lem_256 {σ : Type} [Fintype σ] {w w' : σ → ℕ} (h : ∀ v, w v ≤ w' v) (b : σ →₀ ℕ) :
    Finsupp.weight w b ≤ Finsupp.weight w' b := by
  rw [sum_eq_lem_38, sum_eq_lem_38]
  exact Finset.sum_le_sum fun v _ => Nat.mul_le_mul_left _ (h v)

theorem sum_le_lem_420 {s m : ℕ} (i : Fin s) (v : Fin s × Fin m) : wittSubspaceDef_192 p i v ≤ wittMvpolyPolyDef_78 p v := by
  unfold wittSubspaceDef_192 wittMvpolyPolyDef_78
  split_ifs
  · exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  · exact Nat.zero_le _

variable [Fact p.Prime]

theorem witt_subspace_le_lem_212 {s m : ℕ} (b : Fin s × Fin m →₀ ℕ) (v : Fin s × Fin m) :
    b v ≤ Finsupp.weight (wittMvpolyPolyDef_78 p) b := by
  have core_arithmetic_eq_lem_15176 : 0 < wittMvpolyPolyDef_78 p v := by
    unfold wittMvpolyPolyDef_78
    exact Nat.mul_pos (Nat.succ_pos _) (pow_pos (Fact.out : p.Prime).pos _)
  rw [sum_eq_lem_38]
  calc b v ≤ b v * wittMvpolyPolyDef_78 p v := Nat.le_mul_of_pos_right _ core_arithmetic_eq_lem_15176
    _ ≤ ∑ u, b u * wittMvpolyPolyDef_78 p u :=
      Finset.single_le_sum (f := fun u => b u * wittMvpolyPolyDef_78 p u) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ v)

theorem card_ncard_abs_le_lem_4 (s m N : ℕ) :
    {b : Fin s × Fin m →₀ ℕ | Finsupp.weight (wittMvpolyPolyDef_78 p) b ≤ N}.Finite := by
  refine (Set.finite_range fun f : Fin s × Fin m → Fin (N + 1) =>
    Finsupp.equivFunOnFinite.symm fun v => (f v : ℕ)).subset fun b hb => ?_
  refine ⟨fun v => ⟨b v, Nat.lt_succ_of_le ((witt_subspace_le_lem_212 b v).trans hb)⟩, ?_⟩
  ext v
  simp

end Weight

section Shell
variable (p : ℕ) [Fact p.Prime] {s m : ℕ} (l : ℕ)

end Shell

section Degree
variable {K R : Type} [Field K] [CommRing R] [Algebra K R] {s H : ℕ} (Φ : PolynomialRingsLemmasNs K R s H)

end Degree

section Edge
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {R : Type} [CommRing R]
  [Algebra K R]
  {s H : ℕ} (Φ : PolynomialRingsLemmasNs K R s H)

end Edge

section Frames
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {R : Type} [CommRing R]
  [Algebra K R]
  {s H g m : ℕ} {Φ : PolynomialRingsLemmasNs K R s H} {B : Type} [DecidableEq B] (𝒯 : WittSubspaceNs32 p K Φ g B)
  (η : B → Fin m → ArtinGaloisNs2104 R s m) (N : ℕ)

end Frames

section MvpolyPolyStruct332
variable {s m : ℕ}

variable (K : Type) [Field K]

end MvpolyPolyStruct332

section Arithmetic

end Arithmetic

end Arithmetic2.WittSubspaceWeightNs10.IsValidWittAuxiliaryPolynomial.WittSubspaceWeightNs6

end

end

section

namespace Arithmetic2.WittSubspaceWeightNs10.IsValidWittAuxiliaryPolynomial

theorem finrank_sum_le_of_submodule_lem {K U R ι : Type} [Field K] [AddCommGroup U] [Module K U]
    [Module.Finite K U] [AddCommGroup R] [Module K R] [DecidableEq ι] (st : ι → ℕ)
    (f : ι → U →ₗ[K] R) (W : ι → Submodule K R) (hW : ∀ n, Module.Finite K (W n))
    (hf : ∀ n u, (∀ n', st n' < st n → f n' u = 0) → f n u ∈ W n) (s : Finset ι) :
    (∀ n ∈ s, ∀ n', st n' < st n → n' ∈ s) →
      Module.finrank K U ≤
        Module.finrank K ↥(⨅ n ∈ s, LinearMap.ker (f n)) + ∑ n ∈ s, Module.finrank K (W n) := by
  induction s using Finset.induction_on_max_value st with
  | empty =>
    intro _
    have htop : (⨅ n ∈ (∅ : Finset ι), LinearMap.ker (f n)) = ⊤ :=
      le_antisymm le_top (le_iInf fun n => le_iInf fun h => by simp at h)
    rw [htop, finrank_top]
    exact Nat.le_add_right _ _
  | insert a s ha hmax ih =>
    intro polynomial_rings_eq_lem_148
    have h_step_hyp_48136 : ∀ n ∈ s, ∀ n', st n' < st n → n' ∈ s := by
      intro n hn n' hlt
      rcases Finset.mem_insert.mp (polynomial_rings_eq_lem_148 n (Finset.mem_insert_of_mem hn) n' hlt) with h | h
      · subst h; exact absurd (hmax n hn) (not_le.mpr hlt)
      · exact h
    have key := ih h_step_hyp_48136
    have core_arithmetic_prop_lem_2620 : ∀ u ∈ ⨅ n ∈ s, LinearMap.ker (f n), f a u ∈ W a := by
      intro u hu
      refine hf a u fun n' hlt => ?_
      rcases Finset.mem_insert.mp (polynomial_rings_eq_lem_148 a (Finset.mem_insert_self a s) n' hlt) with h | h
      · subst h; exact absurd hlt (lt_irrefl _)
      · simp only [Submodule.mem_iInf, LinearMap.mem_ker] at hu
        exact hu n' h
    haveI := hW a
    let ψ := f a ∘ₗ (⨅ n ∈ s, LinearMap.ker (f n)).subtype
    have hrange : Module.finrank K (LinearMap.range ψ) ≤ Module.finrank K (W a) := by
      apply Submodule.finrank_mono
      rintro _ ⟨u, rfl⟩
      exact core_arithmetic_prop_lem_2620 u u.2
    have det_exists_lem_30 : (LinearMap.ker ψ).map (⨅ n ∈ s, LinearMap.ker (f n)).subtype =
        ⨅ n ∈ insert a s, LinearMap.ker (f n) := by
      rw [LinearMap.ker_comp, Submodule.map_comap_subtype, Finset.iInf_insert]
      exact inf_comm _ _
    have hrn := LinearMap.finrank_range_add_finrank_ker ψ
    have hk : Module.finrank K (LinearMap.ker ψ) =
        Module.finrank K ↥(⨅ n ∈ insert a s, LinearMap.ker (f n)) := by
      rw [← det_exists_lem_30, Submodule.finrank_map_subtype_eq]
    rw [Finset.sum_insert ha]
    omega

theorem MatrixLinearStruct90 : ∀ (K : Type) [Field K], FinrankSubmoduleSumStruct4 K := by
  intro K _ U R ι _ _ _ _ _ _ st f W hW hf hlt
  classical
  have h := finrank_sum_le_of_submodule_lem st f W hW hf Finset.univ
    (fun _ _ _ _ => Finset.mem_univ _)
  have hpos : 0 < Module.finrank K ↥(⨅ n ∈ (Finset.univ : Finset ι), LinearMap.ker (f n)) := by
    omega
  obtain ⟨⟨u, hu⟩, coeff_ne_zero_of_val_lem⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hpos
  refine ⟨u, fun h0 => coeff_ne_zero_of_val_lem (Subtype.ext h0), fun n => ?_⟩
  simp only [Submodule.mem_iInf, LinearMap.mem_ker] at hu
  exact hu n (Finset.mem_univ n)

end Arithmetic2.WittSubspaceWeightNs10.IsValidWittAuxiliaryPolynomial

end
