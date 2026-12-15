import Proofs.WittSubspace.WittSubspaceNs972WeightPrime202
import Proofs.WittSubspace.WittSubspaceNs1048IdealEq354
import Proofs.WittSubspace.WittSubspaceNs1048RingConvexMeasureLt
import Foundations.WittJets.WittJetPolynomialsPolynomialRingsEq
import Proofs.WittSubspace.WittSubspaceNs882WittSubspace22

open scoped BigOperators
noncomputable section

namespace ExplicitBounds.WittSubspaceNs972

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

section h_step_hyp_6974
variable {S σ : Type} [CommRing S]

theorem abs_sum_prod_mem_lem_10 (Φ : WittJetPolynomials.FilteredRingGrading S) {γ : ℤ} {x : S} (hx : x ∈ Φ.F γ) (e : ℕ) :
    x ^ e ∈ Φ.F (e * γ) := by
  induction e with
  | zero => simpa using Φ.one
  | succ e ih =>
    rw [pow_succ]
    convert Φ.mul ih hx using 2
    push_cast; ring

theorem sum_prod_mem_lem_128 (Φ : WittJetPolynomials.FilteredRingGrading S) (s : Finset σ) (x : σ → S) (e : σ → ℕ) (γ : σ → ℤ)
    (h : ∀ v ∈ s, x v ∈ Φ.F (γ v)) : ∏ v ∈ s, x v ^ e v ∈ Φ.F (∑ v ∈ s, (e v : ℤ) * γ v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Φ.one
  | insert v s core_arithmetic_eq_lem_15176 ih =>
    rw [Finset.prod_insert core_arithmetic_eq_lem_15176, Finset.sum_insert core_arithmetic_eq_lem_15176]
    exact Φ.mul (abs_sum_prod_mem_lem_10 Φ (h v (Finset.mem_insert_self _ _)) _)
      (ih fun w hw => h w (Finset.mem_insert_of_mem hw))

variable {p : ℕ} [Fact p.Prime]

theorem witt_subspace_eq_of_witt_lem_48 {Φ : WittJetPolynomials.FilteredRingGrading S} {m : ℕ} (s : Finset σ) (z : σ → WittVector p S) (e : σ → ℕ)
    {γ : ℤ} (h : ∀ v ∈ s, WittJetPolynomials.LinearRecurrenceNs54 Φ γ m (z v)) :
    WittJetPolynomials.LinearRecurrenceNs54 Φ (((∑ v ∈ s, e v : ℕ) : ℤ) * γ) m (∏ v ∈ s, z v ^ e v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (WittJetPolynomials.LinearRecurrenceNs54.mvpoly_poly_eq_lem : WittJetPolynomials.LinearRecurrenceNs54 Φ 0 m (1 : WittVector p S))
  | insert v s core_arithmetic_eq_lem_15176 ih =>
    rw [Finset.prod_insert core_arithmetic_eq_lem_15176, Finset.sum_insert core_arithmetic_eq_lem_15176]
    exact (((h v (Finset.mem_insert_self _ _)).pow (e v)).mul
      (ih fun w hw => h w (Finset.mem_insert_of_mem hw))).core_arithmetic_eq_lem_216 (by push_cast; ring)

end h_step_hyp_6974

section mvpolyPolyDef_616
variable (p : ℕ) {ι : Type} {dep : ι → ℕ} {K A : Type} [CommRing K] [CommRing A] [Algebra K A]

def submoduleDef_314 (M : ℝ → Submodule K A) : AddSubgroup (CoreArithmeticNs16 A dep) where
  carrier := {P | ∀ J, P.coeff J ∈ M (deg_ne_lem p 1 J)}
  add_mem' {a b} ha hb J := by simpa using add_mem (ha J) (hb J)
  zero_mem' J := by simp
  neg_mem' {a} ha J := by simpa using neg_mem (ha J)

variable {p}

theorem coeff_iff_of_submodule_lem {M : ℝ → Submodule K A} {P : CoreArithmeticNs16 A dep} :
    P ∈ submoduleDef_314 p M ↔ ∀ J, P.coeff J ∈ M (deg_ne_lem p 1 J) := Iff.rfl

variable (p dep)

def mvpolyPolyDef_1098 (M : ℤ → ℝ → Submodule K A) (one : (1 : A) ∈ M 0 0)
    (mul : ∀ γ δ s t, M γ s * M δ t ≤ M (γ + δ) (s + t)) : WittJetPolynomials.FilteredRingGrading (CoreArithmeticNs16 A dep) where
  F γ := submoduleDef_314 p (M γ)
  one := coeff_iff_of_submodule_lem.2 fun J => by
    classical
    rw [coeff_one]
    split_ifs with h
    · rw [← h, witt_subspace_eq_zero_lem_118]; exact one
    · exact zero_mem _
  mul {γ δ a b} ha hb := coeff_iff_of_submodule_lem.2 fun J => by
    classical
    rw [coeff_mul]
    refine sum_mem fun x hx => ?_
    have matrix_eq_zero_lem_168 : deg_ne_lem p 1 x.1 + deg_ne_lem p 1 x.2 = deg_ne_lem p 1 J := by
      rw [← artin_galois_eq_lem_7762, Finset.HasAntidiagonal.mem_antidiagonal.1 hx]
    have := mul γ δ _ _ (Submodule.mul_mem_mul (coeff_iff_of_submodule_lem.1 ha x.1) (coeff_iff_of_submodule_lem.1 hb x.2))
    rwa [matrix_eq_zero_lem_168] at this

end mvpolyPolyDef_616

section convex_measure_nonempty_lem_14
variable {p : ℕ} {K : Type} [Field K] {n : ℕ} {ι κ : Type}

variable (p n) in
def IsWittSubspaceLePred136 : ℝ := (p : ℝ) / (p : ℝ) ^ n

theorem witt_subspace_le_lem_56 : 0 ≤ IsWittSubspaceLePred136 p n := by
  unfold IsWittSubspaceLePred136; positivity

theorem witt_subspace_lt_lem_168 (v : ConvexMeasureNs106 fun _ : ι => n) : val_iff_lem_160 p v = (p : ℝ) ^ v.1.2 * IsWittSubspaceLePred136 p n := by
  simp only [val_iff_lem_160, IsWittSubspaceLePred136]; ring

variable (p K n ι) in
def IsSubmoduleLePred2 (γ : ℤ) (s : ℝ) : Submodule K (WittSubspaceNs940.WittMvpolyPolyStruct12 K n ι) := if (γ : ℝ) * IsWittSubspaceLePred136 p n
    ≤ s then ⊤ else ⊥

theorem witt_subspace_mem_lem_126 {γ : ℤ} {s : ℝ} {x : WittSubspaceNs940.WittMvpolyPolyStruct12 K n ι} (h : (γ : ℝ) * IsWittSubspaceLePred136
    p n ≤ s) :
    x ∈ IsSubmoduleLePred2 p K n ι γ s := by
  simp [IsSubmoduleLePred2, h]

theorem witt_subspace_eq_zero_lem_34 {γ : ℤ} {s : ℝ} {x : WittSubspaceNs940.WittMvpolyPolyStruct12 K n ι} (hx : x ∈ IsSubmoduleLePred2
    p K n ι γ s)
    (h : ¬ (γ : ℝ) * IsWittSubspaceLePred136 p n ≤ s) : x = 0 := by
  simpa [IsSubmoduleLePred2, h] using hx

variable (p K n ι) in
def IsWittSubspaceLePred8 : WittJetPolynomials.FilteredRingGrading (CoreArithmeticNs16 (WittSubspaceNs940.WittMvpolyPolyStruct12 K n ι) fun _ : ι => n) :=
  mvpolyPolyDef_1098 p _ (IsSubmoduleLePred2 p K n ι) (witt_subspace_mem_lem_126 (by simp)) fun γ δ s t => by
    by_cases h1 : (γ : ℝ) * IsWittSubspaceLePred136 p n ≤ s
    · by_cases h2 : (δ : ℝ) * IsWittSubspaceLePred136 p n ≤ t
      · have h3 : ((γ : ℝ) + δ) * IsWittSubspaceLePred136 p n ≤ s + t := by linarith
        simp [IsSubmoduleLePred2, h1, h2, h3]
      · simp [IsSubmoduleLePred2, h2]
    · simp [IsSubmoduleLePred2, h1]

theorem coeff_iff_lem_10 {γ : ℤ} {P : CoreArithmeticNs16 (WittSubspaceNs940.WittMvpolyPolyStruct12 K n ι) fun _ : ι => n} :
    P ∈ (IsWittSubspaceLePred8 p K n ι).F γ ↔ ∀ J, P.coeff J ∈ IsSubmoduleLePred2 p K n ι γ (deg_ne_lem p 1 J) := Iff.rfl

variable [Fact p.Prime]

variable (p K n ι) in
def submoduleDef_128 : WittJetPolynomials.FilteredRingGrading (CoreArithmeticNs16 (WittSubspaceNs940.WittMvpolyPolyStruct12 K n ι) fun _ : ι => n) :=
  mvpolyPolyDef_1098 p _ (fun γ s => IsSubmoduleAbsLePred p (fun _ : ι => n) K 1 (γ * IsWittSubspaceLePred136 p n - s)) (witt_subspace_mem_lem_580 (by simp))
    fun γ δ s t =>
    Submodule.mul_le.2 fun x hx y hy => by
      have e : ((γ + δ : ℤ) : ℝ) * IsWittSubspaceLePred136 p n - (s + t) =
          (γ * IsWittSubspaceLePred136 p n - s) + (δ * IsWittSubspaceLePred136 p n - t) := by
        push_cast; ring
      change x * y ∈ IsSubmoduleAbsLePred p (fun _ : ι => n) K 1 (((γ + δ : ℤ) : ℝ) * IsWittSubspaceLePred136 p n - (s + t))
      rw [e]; exact witt_subspace_mem_lem_190 hx hy

theorem coeff_iff_lem_44 {γ : ℤ} {P : CoreArithmeticNs16 (WittSubspaceNs940.WittMvpolyPolyStruct12 K n ι) fun _ : ι => n} :
    P ∈ (submoduleDef_128 p K n ι).F γ ↔
      ∀ J, P.coeff J ∈ IsSubmoduleAbsLePred p (fun _ : ι => n) K 1 (γ * IsWittSubspaceLePred136 p n - deg_ne_lem p 1 J) := Iff.rfl

theorem mono_le_lem_102 : Monotone (submoduleDef_128 p K n ι).F := by
  intro γ δ h P hP
  refine coeff_iff_lem_44.2 fun J => witt_subspace_mem_lem_394 ?_ (coeff_iff_lem_44.1 hP J)
  have h' : (γ : ℝ) ≤ δ := by exact_mod_cast h
  nlinarith [witt_subspace_le_lem_56 (p := p) (n := n)]

variable (K) in
def IsSubmoduleLePred32 (r : ArtinGaloisNs1088 p κ (WittSubspaceNs940.WittMvpolyPolyStruct12 K n ι)) (lo hi e : ℝ) : Submodule K
    (WittSubspaceNs940.WittMvpolyPolyStruct12 K n ι) :=
  (IsSubmoduleAbsLePred4 p (fun _ : κ => n) K 1 lo ⊓ IsSubmoduleAbsLePred p (fun _ : κ => n) K 1 hi).map
      (ev K (fun _ : κ => n) r).toLinearMap *
    IsSubmoduleAbsLePred p (fun _ : ι => n) K 1 e

variable {r : ArtinGaloisNs1088 p κ (WittSubspaceNs940.WittMvpolyPolyStruct12 K n ι)}

private theorem submodule_le_lem_22 {dep : ι → ℕ} {a b : ℝ} :
    IsSubmoduleAbsLePred p dep K 1 a * IsSubmoduleAbsLePred p dep K 1 b ≤ IsSubmoduleAbsLePred p dep K 1 (a + b) :=
  Submodule.mul_le.2 fun _ hx _ hy => witt_subspace_mem_lem_190 hx hy

theorem witt_subspace_le_lem_222 {lo₁ hi₁ e₁ lo₂ hi₂ e₂ lo hi e : ℝ} (hl : lo₁ + lo₂ = lo) (hh : hi₁ + hi₂ = hi)
    (he : e₁ + e₂ = e) : IsSubmoduleLePred32 K r lo₁ hi₁ e₁ * IsSubmoduleLePred32 K r lo₂ hi₂ e₂ ≤ IsSubmoduleLePred32 K r lo hi e := by
  subst hl hh he
  have hw : (IsSubmoduleAbsLePred4 p (fun _ : κ => n) K 1 lo₁ ⊓ IsSubmoduleAbsLePred p (fun _ : κ => n) K 1 hi₁).map
        (ev K (fun _ : κ => n) r).toLinearMap *
      (IsSubmoduleAbsLePred4 p (fun _ : κ => n) K 1 lo₂ ⊓ IsSubmoduleAbsLePred p (fun _ : κ => n) K 1 hi₂).map
        (ev K (fun _ : κ => n) r).toLinearMap ≤
      (IsSubmoduleAbsLePred4 p (fun _ : κ => n) K 1 (lo₁ + lo₂) ⊓ IsSubmoduleAbsLePred p (fun _ : κ => n) K 1 (hi₁ + hi₂)).map
        (ev K (fun _ : κ => n) r).toLinearMap := by
    rw [← Submodule.map_mul]
    exact Submodule.map_mono <|
      Submodule.mul_le.2 fun a ha b hb => ⟨witt_subspace_mem_lem_158 ha.1 hb.1, witt_subspace_mem_lem_190 ha.2 hb.2⟩
  unfold IsSubmoduleLePred32
  rw [mul_mul_mul_comm]
  exact mul_le_mul' hw submodule_le_lem_22

theorem witt_subspace_le_lem_966 {lo hi e lo' hi' e' : ℝ} (hl : lo' ≤ lo) (hh : hi ≤ hi') (he : e ≤ e') :
    IsSubmoduleLePred32 K r lo hi e ≤ IsSubmoduleLePred32 K r lo' hi' e' :=
  Submodule.mul_le.2 fun _ hx _ hy => Submodule.mul_mem_mul
    (Submodule.map_mono (inf_le_inf (witt_subspace_mem_lem_130 hl) (witt_subspace_mem_lem_394 hh)) hx) (witt_subspace_mem_lem_394 he hy)

theorem witt_subspace_mem_lem_230 {lo hi e e' : ℝ} {x y : WittSubspaceNs940.WittMvpolyPolyStruct12 K n ι} (hx : x ∈ IsSubmoduleLePred32 K r
    lo hi e)
    (hy : y ∈ IsSubmoduleAbsLePred p (fun _ : ι => n) K 1 e') : x * y ∈ IsSubmoduleLePred32 K r lo hi (e + e') := by
  have h : IsSubmoduleLePred32 K r lo hi e * IsSubmoduleAbsLePred p (fun _ : ι => n) K 1 e' ≤ IsSubmoduleLePred32 K r lo hi (e + e') := by
    unfold IsSubmoduleLePred32
    rw [mul_assoc]
    exact mul_le_mul' le_rfl submodule_le_lem_22
  exact h (Submodule.mul_mem_mul hx hy)

theorem witt_subspace_mem_lem_640 {lo hi e : ℝ} {x : WittSubspaceNs940.WittMvpolyPolyStruct12 K n ι} (hl : lo ≤ 0) (hh : 0 ≤
    hi)
    (hx : x ∈ IsSubmoduleAbsLePred p (fun _ : ι => n) K 1 e) : x ∈ IsSubmoduleLePred32 K r lo hi e := by
  rw [← one_mul x]
  exact Submodule.mul_mem_mul ⟨1, ⟨witt_subspace_eq_zero_lem_176 hl, witt_subspace_mem_lem_580 hh⟩, by simp⟩ hx

variable (K r) in
def IsCoeffIffPred6 (c : ℝ) : WittJetPolynomials.FilteredRingGrading (CoreArithmeticNs16 (WittSubspaceNs940.WittMvpolyPolyStruct12 K n ι) fun _ : ι => n) :=
  mvpolyPolyDef_1098 p _
    (fun γ s => IsSubmoduleLePred32 K r (γ * IsWittSubspaceLePred136 p n - s) (γ * IsWittSubspaceLePred136 p n) (c * (γ * IsWittSubspaceLePred136 p n) - s))
    (witt_subspace_mem_lem_640 (by simp) (by simp) (witt_subspace_mem_lem_580 (by simp))) fun γ δ s t =>
      witt_subspace_le_lem_222 (by push_cast; ring) (by push_cast; ring) (by push_cast; ring)

theorem coeff_iff_lem_62 {c : ℝ} {γ : ℤ} {P : CoreArithmeticNs16 (WittSubspaceNs940.WittMvpolyPolyStruct12 K n ι) fun _ : ι => n} :
    P ∈ (IsCoeffIffPred6 K r c).F γ ↔ ∀ J, P.coeff J ∈
      IsSubmoduleLePred32 K r (γ * IsWittSubspaceLePred136 p n - deg_ne_lem p 1 J) (γ * IsWittSubspaceLePred136 p n)
        (c * (γ * IsWittSubspaceLePred136 p n) - deg_ne_lem p 1 J) := Iff.rfl

theorem witt_subspace_mem_lem_194 {c : ℝ} {γ δ : ℤ} {P : CoreArithmeticNs16 (WittSubspaceNs940.WittMvpolyPolyStruct12 K n ι) fun _ : ι => n}
    (hI : P ∈ (IsWittSubspaceLePred8 p K n ι).F γ) (hT : P ∈ (submoduleDef_128 p K n ι).F δ) (hδ : (δ : ℝ) = c * γ)
    (hγ : 0 ≤ γ) : P ∈ (IsCoeffIffPred6 K r c).F γ := by
  refine coeff_iff_lem_62.2 fun J => ?_
  by_cases h : (γ : ℝ) * IsWittSubspaceLePred136 p n ≤ deg_ne_lem p 1 J
  · refine witt_subspace_mem_lem_640 (by linarith) (mul_nonneg (by exact_mod_cast hγ) witt_subspace_le_lem_56) ?_
    have := coeff_iff_lem_44.1 hT J
    rwa [hδ, mul_assoc] at this
  · rw [witt_subspace_eq_zero_lem_34 (coeff_iff_lem_10.1 hI J) h]
    exact zero_mem _

end convex_measure_nonempty_lem_14

end ExplicitBounds.WittSubspaceNs972
