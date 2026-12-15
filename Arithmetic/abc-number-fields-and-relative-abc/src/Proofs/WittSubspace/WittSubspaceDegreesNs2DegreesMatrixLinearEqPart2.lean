import Proofs.WittSubspace.CoreCoreArithmeticInjPart2
import Proofs.WittSubspace.WittSubspaceNs1048IdealEq354
import Foundations.WittJets.WittJetPolynomialsPolynomialRingsEq
import Proofs.WittSubspace.WittSubspaceNs882WittSubspace22

section

noncomputable section
namespace Arithmetic2.WittSubspaceWeightNs10.CoreArithmeticNs1322.WittSubspaceDegreesNs2
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42

section degrees
variable {p : ℕ} {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]

theorem matrix_linear_eq_zero_of_supp_lem {σ R : Type} [CommSemiring R] {r : R} {a : σ →₀ ℕ}
    (h : a ∈ (C r : MvPolynomial σ R).support) : a = 0 := by
  classical
  rw [mem_support_iff, coeff_C] at h
  split_ifs at h with h'
  · exact h'.symm
  · exact absurd rfl h

theorem witt_subspace_eq_zero_lem_118 (ω : ι → ℝ) : deg_ne_lem p ω (0 : CombinatoricsGraphNs4 dep) = 0 := by
  rw [deg_ne_lem, map_zero]

theorem artin_galois_eq_lem_7762 (ω : ι → ℝ) (a b : CombinatoricsGraphNs4 dep) : deg_ne_lem p ω (a + b) = deg_ne_lem p ω a + deg_ne_lem p ω b := by
  rw [deg_ne_lem, deg_ne_lem, deg_ne_lem, map_add]

theorem prime_le_lem_106 (v : ConvexMeasureNs106 dep) : deg_ne_lem p 1 (Finsupp.single v 1) = val_iff_lem_160 p v := by
  rw [deg_ne_lem, Finsupp.weight_apply, Finsupp.sum_single_index (by simp)]
  simp

variable [Fact p.Prime]

theorem supp_coeff_sum_mem_lem_50 {ω : ι → ℝ} {γ : ℝ} (r : K) (hγ : 0 ≤ γ) : (C r : CoreArithmeticNs16 K dep) ∈ IsSubmoduleAbsLePred p dep K ω γ :=
  supp_iff_lem_50.2 fun a ha => by rw [matrix_linear_eq_zero_of_supp_lem ha, witt_subspace_eq_zero_lem_118]; exact hγ

theorem witt_subspace_le_lem_10 {ω : ι → ℝ} {γ : ℝ} (r : K) (hγ : γ ≤ 0) : (C r : CoreArithmeticNs16 K dep) ∈ IsSubmoduleAbsLePred4 p dep K ω γ :=
  supp_iff_lem_72.2 fun a ha => by rw [matrix_linear_eq_zero_of_supp_lem ha, witt_subspace_eq_zero_lem_118]; exact hγ

theorem witt_subspace_mem_lem_580 {ω : ι → ℝ} {γ : ℝ} (hγ : 0 ≤ γ) : (1 : CoreArithmeticNs16 K dep) ∈ IsSubmoduleAbsLePred p dep K ω γ := by
  rw [← C_1]; exact supp_coeff_sum_mem_lem_50 1 hγ

theorem witt_subspace_eq_zero_lem_176 {ω : ι → ℝ} {γ : ℝ} (hγ : γ ≤ 0) : (1 : CoreArithmeticNs16 K dep) ∈ IsSubmoduleAbsLePred4 p dep K ω γ := by
  rw [← C_1]; exact witt_subspace_le_lem_10 1 hγ

theorem supp_coeff_le_lem_12 [Nontrivial K] {γ : ℝ} (v : ConvexMeasureNs106 dep) (h : val_iff_lem_160 p v ≤ γ) :
    (X v : CoreArithmeticNs16 K dep) ∈ IsSubmoduleAbsLePred p dep K 1 γ :=
  supp_iff_lem_50.2 fun a ha => by
    rw [support_X, Finset.mem_singleton] at ha
    rw [ha, prime_le_lem_106]; exact h

theorem supp_le_lem_52 [Nontrivial K] {γ : ℝ} (v : ConvexMeasureNs106 dep) (h : γ ≤ val_iff_lem_160 p v) :
    (X v : CoreArithmeticNs16 K dep) ∈ IsSubmoduleAbsLePred4 p dep K 1 γ :=
  supp_iff_lem_72.2 fun a ha => by
    rw [support_X, Finset.mem_singleton] at ha
    rw [ha, prime_le_lem_106]; exact h

theorem witt_subspace_mem_lem_394 {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') : IsSubmoduleAbsLePred p dep K ω γ ≤ IsSubmoduleAbsLePred p dep K ω γ' :=
  fun _ hQ => supp_iff_lem_50.2 fun a ha => (supp_iff_lem_50.1 hQ a ha).trans h

theorem witt_subspace_mem_lem_130 {ω : ι → ℝ} {γ γ' : ℝ} (h : γ' ≤ γ) : IsSubmoduleAbsLePred4 p dep K ω γ ≤ IsSubmoduleAbsLePred4 p dep K ω γ' :=
  fun _ hQ => supp_iff_lem_72.2 fun a ha => h.trans (supp_iff_lem_72.1 hQ a ha)

end degrees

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

theorem witt_subspace_eq_of_witt_lem_48 {Φ : WittJetPolynomials.FilteredRingGrading S} {m : ℕ} (s : Finset σ) (z : σ → WittVector p S)
    (e : σ → ℕ) {γ : ℤ}
    (h : ∀ v ∈ s, WittJetPolynomials.LinearRecurrenceNs54 Φ γ m (z v)) :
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
def IsSubmoduleLePred2 (γ : ℤ) (s : ℝ) : Submodule K (MatrixLinearNs166 K n ι) := if (γ : ℝ) * IsWittSubspaceLePred136 p n ≤ s then ⊤ else ⊥

theorem witt_subspace_mem_lem_126 {γ : ℤ} {s : ℝ} {x : MatrixLinearNs166 K n ι} (h : (γ : ℝ) * IsWittSubspaceLePred136 p n ≤ s) :
    x ∈ IsSubmoduleLePred2 p K n ι γ s := by
  simp [IsSubmoduleLePred2, h]

theorem witt_subspace_eq_zero_lem_34 {γ : ℤ} {s : ℝ} {x : MatrixLinearNs166 K n ι} (hx : x ∈ IsSubmoduleLePred2 p K n ι γ s)
    (h : ¬ (γ : ℝ) * IsWittSubspaceLePred136 p n ≤ s) : x = 0 := by
  simpa [IsSubmoduleLePred2, h] using hx

variable (p K n ι) in
def IsWittSubspaceLePred8 : WittJetPolynomials.FilteredRingGrading (CoreArithmeticNs16 (MatrixLinearNs166 K n ι) fun _ : ι => n) :=
  mvpolyPolyDef_1098 p _ (IsSubmoduleLePred2 p K n ι) (witt_subspace_mem_lem_126 (by simp)) fun γ δ s t => by
    by_cases h1 : (γ : ℝ) * IsWittSubspaceLePred136 p n ≤ s
    · by_cases h2 : (δ : ℝ) * IsWittSubspaceLePred136 p n ≤ t
      · have h3 : ((γ : ℝ) + δ) * IsWittSubspaceLePred136 p n ≤ s + t := by linarith
        simp [IsSubmoduleLePred2, h1, h2, h3]
      · simp [IsSubmoduleLePred2, h2]
    · simp [IsSubmoduleLePred2, h1]

theorem coeff_iff_lem_10 {γ : ℤ} {P : CoreArithmeticNs16 (MatrixLinearNs166 K n ι) fun _ : ι => n} :
    P ∈ (IsWittSubspaceLePred8 p K n ι).F γ ↔ ∀ J, P.coeff J ∈ IsSubmoduleLePred2 p K n ι γ (deg_ne_lem p 1 J) := Iff.rfl

variable [Fact p.Prime]

variable (p K n ι) in
def submoduleDef_128 : WittJetPolynomials.FilteredRingGrading (CoreArithmeticNs16 (MatrixLinearNs166 K n ι) fun _ : ι => n) :=
  mvpolyPolyDef_1098 p _ (fun γ s => IsSubmoduleAbsLePred p (fun _ : ι => n) K 1 (γ * IsWittSubspaceLePred136 p n - s))
      (witt_subspace_mem_lem_580 (by simp)) fun γ δ s t =>
    Submodule.mul_le.2 fun x hx y hy => by
      have e : ((γ + δ : ℤ) : ℝ) * IsWittSubspaceLePred136 p n - (s + t) =
          (γ * IsWittSubspaceLePred136 p n - s) + (δ * IsWittSubspaceLePred136 p n - t) := by
        push_cast; ring
      show x * y ∈ IsSubmoduleAbsLePred p (fun _ : ι => n) K 1 (((γ + δ : ℤ) : ℝ) * IsWittSubspaceLePred136 p n - (s + t))
      rw [e]; exact witt_subspace_mem_lem_190 hx hy

theorem coeff_iff_lem_44 {γ : ℤ} {P : CoreArithmeticNs16 (MatrixLinearNs166 K n ι) fun _ : ι => n} :
    P ∈ (submoduleDef_128 p K n ι).F γ ↔ ∀ J, P.coeff J ∈ IsSubmoduleAbsLePred p (fun _ : ι => n) K 1
        (γ * IsWittSubspaceLePred136 p n - deg_ne_lem p 1 J) := Iff.rfl

theorem mono_le_lem_102 : Monotone (submoduleDef_128 p K n ι).F := fun γ δ h _ hP => coeff_iff_lem_44.2 fun J => by
  have h' : (γ : ℝ) ≤ δ := by exact_mod_cast h
  refine witt_subspace_mem_lem_394 ?_ (coeff_iff_lem_44.1 hP J)
  nlinarith [witt_subspace_le_lem_56 (p := p) (n := n)]

variable (K) in
def IsSubmoduleLePred32 (r : ArtinGaloisNs1088 p κ (MatrixLinearNs166 K n ι)) (lo hi e : ℝ) : Submodule K (MatrixLinearNs166 K n ι) :=
  (IsSubmoduleAbsLePred4 p (fun _ : κ => n) K 1 lo ⊓ IsSubmoduleAbsLePred p (fun _ : κ => n) K 1 hi).map
      (ev K (fun _ : κ => n) r).toLinearMap *
    IsSubmoduleAbsLePred p (fun _ : ι => n) K 1 e

variable {r : ArtinGaloisNs1088 p κ (MatrixLinearNs166 K n ι)}

theorem witt_subspace_le_lem_222 {lo₁ hi₁ e₁ lo₂ hi₂ e₂ lo hi e : ℝ} (hl : lo₁ + lo₂ = lo) (hh : hi₁ + hi₂ = hi)
    (he : e₁ + e₂ = e) : IsSubmoduleLePred32 K r lo₁ hi₁ e₁ * IsSubmoduleLePred32 K r lo₂ hi₂ e₂ ≤ IsSubmoduleLePred32 K r lo hi e := by
  subst hl hh he
  unfold IsSubmoduleLePred32
  rw [mul_mul_mul_comm]
  have h1 : (IsSubmoduleAbsLePred4 p (fun _ : κ => n) K 1 lo₁ ⊓ IsSubmoduleAbsLePred p (fun _ : κ => n) K 1 hi₁).map
      (ev K (fun _ : κ => n) r).toLinearMap *
      (IsSubmoduleAbsLePred4 p (fun _ : κ => n) K 1 lo₂ ⊓ IsSubmoduleAbsLePred p (fun _ : κ => n) K 1 hi₂).map
          (ev K (fun _ : κ => n) r).toLinearMap ≤
      (IsSubmoduleAbsLePred4 p (fun _ : κ => n) K 1 (lo₁ + lo₂) ⊓ IsSubmoduleAbsLePred p (fun _ : κ => n) K 1 (hi₁ + hi₂)).map
        (ev K (fun _ : κ => n) r).toLinearMap := by
    refine Submodule.mul_le.2 fun a ha b hb => ?_
    obtain ⟨Q, hQ, rfl⟩ := Submodule.mem_map.1 ha
    obtain ⟨Q', hQ', rfl⟩ := Submodule.mem_map.1 hb
    refine Submodule.mem_map.2 ⟨Q * Q', Submodule.mem_inf.2 ⟨witt_subspace_mem_lem_158 (Submodule.mem_inf.1 hQ).1
      (Submodule.mem_inf.1 hQ').1, witt_subspace_mem_lem_190 (Submodule.mem_inf.1 hQ).2
          (Submodule.mem_inf.1 hQ').2⟩, ?_⟩
    simp
  have h2 : IsSubmoduleAbsLePred p (fun _ : ι => n) K 1 e₁ * IsSubmoduleAbsLePred p (fun _ : ι => n) K 1 e₂ ≤
      IsSubmoduleAbsLePred p (fun _ : ι => n) K 1 (e₁ + e₂) :=
    Submodule.mul_le.2 fun a ha b hb => witt_subspace_mem_lem_190 ha hb
  exact Submodule.mul_le.2 fun x hx y hy => Submodule.mul_mem_mul (h1 hx) (h2 hy)

theorem witt_subspace_le_lem_966 {lo hi e lo' hi' e' : ℝ} (hl : lo' ≤ lo) (hh : hi ≤ hi') (he : e ≤ e') :
    IsSubmoduleLePred32 K r lo hi e ≤ IsSubmoduleLePred32 K r lo' hi' e' :=
  Submodule.mul_le.2 fun _ hx _ hy => Submodule.mul_mem_mul
    (Submodule.map_mono (inf_le_inf (witt_subspace_mem_lem_130 hl) (witt_subspace_mem_lem_394 hh)) hx) (witt_subspace_mem_lem_394 he hy)

theorem witt_subspace_mem_lem_230 {lo hi e e' : ℝ} {x y : MatrixLinearNs166 K n ι} (hx : x ∈ IsSubmoduleLePred32 K r lo hi e)
    (hy : y ∈ IsSubmoduleAbsLePred p (fun _ : ι => n) K 1 e') : x * y ∈ IsSubmoduleLePred32 K r lo hi (e + e') := by
  have h := Submodule.mul_mem_mul hx hy
  unfold IsSubmoduleLePred32 at h ⊢
  rw [mul_assoc] at h
  exact (Submodule.mul_le.2 fun u hu w hw => Submodule.mul_mem_mul hu
    ((Submodule.mul_le.2 fun a ha b hb => witt_subspace_mem_lem_190 ha hb :
      IsSubmoduleAbsLePred p (fun _ : ι => n) K 1 e * IsSubmoduleAbsLePred p (fun _ : ι => n) K 1 e' ≤
              IsSubmoduleAbsLePred p (fun _ : ι => n) K 1 (e + e')) hw)) h

theorem witt_subspace_mem_lem_640 {lo hi e : ℝ} {x : MatrixLinearNs166 K n ι} (hl : lo ≤ 0) (hh : 0 ≤ hi)
    (hx : x ∈ IsSubmoduleAbsLePred p (fun _ : ι => n) K 1 e) : x ∈ IsSubmoduleLePred32 K r lo hi e := by
  have h1 : (1 : MatrixLinearNs166 K n ι) ∈ (IsSubmoduleAbsLePred4 p (fun _ : κ => n) K 1 lo ⊓ IsSubmoduleAbsLePred p (fun _ : κ => n) K 1 hi).map
      (ev K (fun _ : κ => n) r).toLinearMap :=
    Submodule.mem_map.2 ⟨1, Submodule.mem_inf.2 ⟨witt_subspace_eq_zero_lem_176 hl, witt_subspace_mem_lem_580 hh⟩, by simp⟩
  have h := Submodule.mul_mem_mul h1 hx
  rw [one_mul] at h
  exact h

variable (K r) in
def IsCoeffIffPred6 (c : ℝ) : WittJetPolynomials.FilteredRingGrading (CoreArithmeticNs16 (MatrixLinearNs166 K n ι) fun _ : ι => n) :=
  mvpolyPolyDef_1098 p _ (fun γ s => IsSubmoduleLePred32 K r (γ * IsWittSubspaceLePred136 p n - s) (γ * IsWittSubspaceLePred136 p n)
      (c * (γ * IsWittSubspaceLePred136 p n) - s))
    (witt_subspace_mem_lem_640 (by simp) (by simp) (witt_subspace_mem_lem_580 (by simp))) fun γ δ s t =>
      witt_subspace_le_lem_222 (by push_cast; ring) (by push_cast; ring) (by push_cast; ring)

theorem coeff_iff_lem_62 {c : ℝ} {γ : ℤ} {P : CoreArithmeticNs16 (MatrixLinearNs166 K n ι) fun _ : ι => n} :
    P ∈ (IsCoeffIffPred6 K r c).F γ ↔ ∀ J, P.coeff J ∈
      IsSubmoduleLePred32 K r (γ * IsWittSubspaceLePred136 p n - deg_ne_lem p 1 J) (γ * IsWittSubspaceLePred136 p n)
          (c * (γ * IsWittSubspaceLePred136 p n) - deg_ne_lem p 1 J) := Iff.rfl

theorem witt_subspace_mem_lem_194 {c : ℝ} {γ δ : ℤ} {P : CoreArithmeticNs16 (MatrixLinearNs166 K n ι) fun _ : ι => n}
    (hI : P ∈ (IsWittSubspaceLePred8 p K n ι).F γ)
    (hT : P ∈ (submoduleDef_128 p K n ι).F δ) (hδ : (δ : ℝ) = c * γ) (hγ : 0 ≤ γ) : P ∈ (IsCoeffIffPred6 K r c).F γ :=
  coeff_iff_lem_62.2 fun J => by
    by_cases h : (γ : ℝ) * IsWittSubspaceLePred136 p n ≤ deg_ne_lem p 1 J
    · refine witt_subspace_mem_lem_640 (by linarith) (mul_nonneg (by exact_mod_cast hγ) witt_subspace_le_lem_56) ?_
      have := coeff_iff_lem_44.1 hT J
      rwa [hδ, mul_assoc] at this
    · rw [witt_subspace_eq_zero_lem_34 (coeff_iff_lem_10.1 hI J) h]; exact zero_mem _

end convex_measure_nonempty_lem_14

section primeDef_188
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {ι κ : Type}

theorem witt_eq_of_mvpoly_lem_50 {α S S' : Type} [CommRing S] [Algebra K S] [CommRing S'] [Algebra K S']
    (φ : S →+* S')
    (hφ : ∀ a : K, φ (algebraMap K S a) = algebraMap K S' a) (x : α → WittVector p S)
    (P : MvPolynomial α (WittVector p K)) :
    WittVector.map φ (wittMvpolyPolyDef_6 p K x P) = wittMvpolyPolyDef_6 p K (fun a => WittVector.map φ (x a)) P := by
  have e : (WittVector.map φ).comp (wittMvpolyPolyDef_6 p K x) =
      wittMvpolyPolyDef_6 p K (fun a => WittVector.map φ (x a)) := by
    refine MvPolynomial.ringHom_ext (fun w => ?_) fun i => ?_
    · ext j
      simp [wittMvpolyPolyDef_6, WittVector.map_coeff, hφ]
    · simp [wittMvpolyPolyDef_6]
  exact RingHom.congr_fun e P

theorem coeff_eq_of_witt_mvpoly_lem_18 {α S : Type} [CommRing S] [Algebra K S]
    {x x' : α → WittVector p S} {N : ℕ}
    (h : ∀ a, WittVector.truncate N (x a) = WittVector.truncate N (x' a))
    (P : MvPolynomial α (WittVector p K))
    {j : ℕ} (hj : j < N) : (wittMvpolyPolyDef_6 p K x P).coeff j = (wittMvpolyPolyDef_6 p K x' P).coeff j := by
  have e : (WittVector.truncate N).comp (wittMvpolyPolyDef_6 p K x) =
      (WittVector.truncate N).comp (wittMvpolyPolyDef_6 p K x') :=
    MvPolynomial.ringHom_ext (fun w => by simp [wittMvpolyPolyDef_6]) fun i => by simpa [wittMvpolyPolyDef_6] using h i
  exact WittSubspaceNs882.witt_coeff_iff_lem_8.1 (RingHom.congr_fun e P) j hj

variable (p K n ι) in
def wittSubspaceDef_322 : ArtinGaloisNs1088 p ι (CoreArithmeticNs16 (MatrixLinearNs166 K n ι) fun _ : ι => n) :=
  ArtinGaloisNs1088.map (C : MatrixLinearNs166 K n ι →+* CoreArithmeticNs16 (MatrixLinearNs166 K n ι) fun _ : ι => n) (threeSiteGhzOrWittVar p (fun _ : ι => n) K)

variable (p K n ι) in
def IsWittMvpolyPolyLtPred2 : ArtinGaloisNs1088 p ι (CoreArithmeticNs16 (MatrixLinearNs166 K n ι) fun _ : ι => n) :=
  wittSubspaceDef_322 p K n ι + threeSiteGhzOrWittVar p (fun _ : ι => n) (MatrixLinearNs166 K n ι)

theorem coeff_eq_of_witt_mvpoly_lem_24 (P : MvPolynomial ι (WittVector p K)) {j : ℕ} (hj : j < n) :
    core_arithmetic_eq_of_prime_lem_4 p (fun _ : ι => n) K ((wittMvpolyPolyDef_6 p K (threeSiteGhzOrWittVar p (fun _ : ι => n) K) P).coeff j) =
      (wittMvpolyPolyDef_6 p K (IsWittMvpolyPolyLtPred2 p K n ι) P).coeff j := by
  have h1 : core_arithmetic_eq_of_prime_lem_4 p (fun _ : ι => n) K ((wittMvpolyPolyDef_6 p K (threeSiteGhzOrWittVar p (fun _ : ι => n) K) P).coeff j) =
      (WittVector.map (ev K (fun _ : ι => n) (IsWittMvpolyPolyLtPred2 p K n ι) :
          MatrixLinearNs166 K n ι →+* CoreArithmeticNs16 (MatrixLinearNs166 K n ι) fun _ : ι => n)
        (wittMvpolyPolyDef_6 p K (threeSiteGhzOrWittVar p (fun _ : ι => n) K) P)).coeff j := by
    rw [WittVector.map_coeff]; rfl
  rw [h1, witt_eq_of_mvpoly_lem_50 _ (fun a => by simp)]
  exact coeff_eq_of_witt_mvpoly_lem_18 (fun l => witt_eq_lem_228 (IsWittMvpolyPolyLtPred2 p K n ι) l) P hj

theorem witt_eq_of_mvpoly_lem_56 (P : MvPolynomial ι (WittVector p K)) :
    wittMvpolyPolyDef_6 p K (wittSubspaceDef_322 p K n ι) P =
      WittVector.map (C : MatrixLinearNs166 K n ι →+* CoreArithmeticNs16 (MatrixLinearNs166 K n ι) fun _ : ι => n)
          (wittMvpolyPolyDef_6 p K (threeSiteGhzOrWittVar p (fun _ : ι => n) K) P) :=
  (witt_eq_of_mvpoly_lem_50 _ (fun a => (MvPolynomial.algebraMap_apply a).symm) _ P).symm

theorem witt_subspace_prop_of_witt_lem_104 {m : ℕ} (a : WittVector p (CoreArithmeticNs16 (MatrixLinearNs166 K n ι) fun _ : ι => n)) :
    WittJetPolynomials.LinearRecurrenceNs54 (IsWittSubspaceLePred8 p K n ι) 0 m a := fun j _ => coeff_iff_lem_10.2 fun J => witt_subspace_mem_lem_126 (by
  have := witt_subspace_le_lem_98 (p := p) (ω := 1) (fun _ => zero_le_one) J
  simpa using this)

omit [Fact p.Prime] in
theorem witt_subspace_eq_lem_2506 {m : ℕ} (hm : m < n) (l : ι) :
    WittJetPolynomials.LinearRecurrenceNs54 (IsWittSubspaceLePred8 p K n ι) 1 m (threeSiteGhzOrWittVar p (fun _ : ι => n) (MatrixLinearNs166 K n ι) l) := fun j hj => by
  have hjn : j < n := lt_of_le_of_lt hj hm
  refine coeff_iff_lem_10.2 fun J => ?_
  classical
  rw [WittSubspaceNs882.witt_coeff_eq_lem_34 (dep := fun _ : ι => n) hjn, coeff_X]
  split_ifs with h
  · refine witt_subspace_mem_lem_126 ?_
    rw [← h, prime_le_lem_106, witt_subspace_lt_lem_168]
    simp [WittSubspaceNs882.wittSubspaceDef_22]
  · exact zero_mem _

theorem witt_subspace_mem_lem_134 (a : K) :
    algebraMap K (CoreArithmeticNs16 (MatrixLinearNs166 K n ι) fun _ : ι => n) a ∈ (submoduleDef_128 p K n ι).F 0 := coeff_iff_lem_44.2 fun J => by
  classical
  rw [MvPolynomial.algebraMap_apply, coeff_C]
  split_ifs with h
  · rw [← h, witt_subspace_eq_zero_lem_118, MvPolynomial.algebraMap_eq]; exact supp_coeff_sum_mem_lem_50 a (by simp)
  · exact zero_mem _

theorem witt_subspace_lt_lem_18 {m : ℕ} (hm : m < n) (l : ι) :
    WittJetPolynomials.LinearRecurrenceNs54 (submoduleDef_128 p K n ι) 1 m (wittSubspaceDef_322 p K n ι l) :=
  fun j hj => by
    have hjn : j < n := lt_of_le_of_lt hj hm
    refine coeff_iff_lem_44.2 fun J => ?_
    classical
    simp only [wittSubspaceDef_322, ArtinGaloisNs1088.map, WittVector.map_coeff,
        WittSubspaceNs882.witt_coeff_eq_lem_34 (dep := fun _ : ι => n) hjn]
    rw [coeff_C]
    split_ifs with h
    · rw [← h, witt_subspace_eq_zero_lem_118, sub_zero]
      refine supp_coeff_le_lem_12 _ (le_of_eq ?_)
      rw [witt_subspace_lt_lem_168]; simp [WittSubspaceNs882.wittSubspaceDef_22]
    · exact zero_mem _

theorem witt_subspace_eq_lem_2064 {m : ℕ} (hm : m < n) (l : ι) :
    WittJetPolynomials.LinearRecurrenceNs54 (submoduleDef_128 p K n ι) 1 m (threeSiteGhzOrWittVar p (fun _ : ι => n) (MatrixLinearNs166 K n ι) l) := fun j hj => by
  have hjn : j < n := lt_of_le_of_lt hj hm
  refine coeff_iff_lem_44.2 fun J => ?_
  classical
  rw [WittSubspaceNs882.witt_coeff_eq_lem_34 (dep := fun _ : ι => n) hjn, coeff_X]
  split_ifs with h
  · rw [← h, prime_le_lem_106, witt_subspace_lt_lem_168]
    exact witt_subspace_mem_lem_580 (by simp [WittSubspaceNs882.wittSubspaceDef_22])
  · exact zero_mem _

theorem witt_mvpoly_poly_le_lem_10 {m : ℕ} (hm : m < n) (l : ι) :
    WittJetPolynomials.LinearRecurrenceNs54 (submoduleDef_128 p K n ι) 1 m (IsWittMvpolyPolyLtPred2 p K n ι l) :=
  (witt_subspace_lt_lem_18 hm l).add (witt_subspace_eq_lem_2064 hm l)

theorem witt_subspace_prop_of_witt_mvpoly_lem_72 {m : ℕ} {z : ι → WittVector p (CoreArithmeticNs16 (MatrixLinearNs166 K n ι) fun _ : ι => n)}
    (hz : ∀ l, WittJetPolynomials.LinearRecurrenceNs54 (submoduleDef_128 p K n ι) 1 m (z l)) (c : ℕ) (P : MvPolynomial ι (WittVector p K))
    (hP : P.totalDegree ≤ c) : WittJetPolynomials.LinearRecurrenceNs54 (submoduleDef_128 p K n ι) c m (wittMvpolyPolyDef_6 p K z P) := by
  classical
  rw [P.as_sum, map_sum]
  refine WittJetPolynomials.LinearRecurrenceNs54.core_arithmetic_prop_lem_8 fun a ha => ?_
  rw [wittMvpolyPolyDef_6, eval₂Hom_monomial]
  have h1 : WittJetPolynomials.LinearRecurrenceNs54 (submoduleDef_128 p K n ι) 0 m (WittVector.map (algebraMap K _) (P.coeff a)) :=
    WittJetPolynomials.LinearRecurrenceNs54.IsAbelianHeightsLePred24 (fun w => witt_subspace_mem_lem_134 w) (P.coeff a)
  have h2 := witt_subspace_eq_of_witt_lem_48 (m := m) a.support z (fun l => a l) (γ := 1) fun l _ => hz l
  refine (h1.mul h2).mono mono_le_lem_102 ?_
  have h3 : (∑ l ∈ a.support, a l) ≤ c := (le_totalDegree ha).trans hP
  have h4 : ((∑ l ∈ a.support, a l : ℕ) : ℤ) ≤ c := by exact_mod_cast h3
  linarith

theorem witt_subspace_prop_of_witt_mvpoly_lem_66 {m : ℕ} (hm : m < n) (P : MvPolynomial ι (WittVector p K)) :
    WittJetPolynomials.LinearRecurrenceNs54 (IsWittSubspaceLePred8 p K n ι) 1 m (wittMvpolyPolyDef_6 p K (IsWittMvpolyPolyLtPred2 p K n ι) P - wittMvpolyPolyDef_6 p K
        (wittSubspaceDef_322 p K n ι) P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [wittMvpolyPolyDef_6, eval₂Hom_C, sub_self]; exact WittJetPolynomials.LinearRecurrenceNs54.mvpoly_poly_eq_lem_20
  | add P Q hP hQ => rw [map_add, map_add, add_sub_add_comm]; exact hP.add hQ
  | mul_X P l hP =>
    have e : wittMvpolyPolyDef_6 p K (IsWittMvpolyPolyLtPred2 p K n ι) (P * X l) - wittMvpolyPolyDef_6 p K (wittSubspaceDef_322 p K n ι) (P * X l) =
        wittMvpolyPolyDef_6 p K (IsWittMvpolyPolyLtPred2 p K n ι) P * threeSiteGhzOrWittVar p (fun _ : ι => n) (MatrixLinearNs166 K n ι) l +
          (wittMvpolyPolyDef_6 p K (IsWittMvpolyPolyLtPred2 p K n ι) P - wittMvpolyPolyDef_6 p K (wittSubspaceDef_322 p K n ι) P) * wittSubspaceDef_322 p K n
              ι l := by
      simp only [map_mul, wittMvpolyPolyDef_6, eval₂Hom_X', IsWittMvpolyPolyLtPred2, Pi.add_apply]
      ring
    rw [e]
    exact (((witt_subspace_prop_of_witt_lem_104 _).mul (witt_subspace_eq_lem_2506 hm l)).core_arithmetic_eq_lem_216 (zero_add 1)).add
      ((hP.mul (witt_subspace_prop_of_witt_lem_104 _)).core_arithmetic_eq_lem_216 (add_zero 1))

theorem coeff_mem_lem_88 {r : ArtinGaloisNs1088 p κ (MatrixLinearNs166 K n ι)} (i : κ) {j : ℕ} (hj : j < n) {lo hi e : ℝ}
    (hl : lo ≤ (p : ℝ) ^ j * IsWittSubspaceLePred136 p n) (hh : (p : ℝ) ^ j * IsWittSubspaceLePred136 p n ≤ hi) (he : 0 ≤ e) :
    (r i).coeff j ∈ IsSubmoduleLePred32 K r lo hi e := by
  have h1 : (r i).coeff j ∈ (IsSubmoduleAbsLePred4 p (fun _ : κ => n) K 1 lo ⊓ IsSubmoduleAbsLePred p (fun _ : κ => n) K 1 hi).map
      (ev K (fun _ : κ => n) r).toLinearMap :=
    Submodule.mem_map.2 ⟨X (WittSubspaceNs882.wittSubspaceDef_22 i j hj), Submodule.mem_inf.2
      ⟨supp_le_lem_52 _ (by rw [witt_subspace_lt_lem_168]; exact hl), supp_coeff_le_lem_12 _ (by rw [witt_subspace_lt_lem_168]; exact hh)⟩, by
        exact ideal_eq_lem_354 r _⟩
  have h := Submodule.mul_mem_mul h1 (witt_subspace_mem_lem_580 (p := p) (dep := fun _ : ι => n) (K := K)
      (ω := 1) he)
  rw [mul_one] at h
  exact h

theorem coeff_mem_lem_198 {r : ArtinGaloisNs1088 p κ (MatrixLinearNs166 K n ι)} {c : ℝ} (hc : 0 ≤ c) (i : κ) {j : ℕ}
    (hj : j < n) :
    (C ((r i).coeff j) : CoreArithmeticNs16 (MatrixLinearNs166 K n ι) fun _ : ι => n) ∈ (IsCoeffIffPred6 K r c).F (1 * (p : ℤ) ^ j) :=
  coeff_iff_lem_62.2 fun J => by
    classical
    rw [coeff_C]
    split_ifs with h
    · rw [← h, witt_subspace_eq_zero_lem_118, sub_zero, sub_zero]
      exact coeff_mem_lem_88 i hj (le_of_eq (by push_cast; ring)) (le_of_eq (by push_cast; ring))
        (mul_nonneg hc (mul_nonneg (by positivity) witt_subspace_le_lem_56))
    · exact zero_mem _

theorem coeff_mem_of_witt_mvpoly_lem_2 (F : κ → MvPolynomial ι (WittVector p K)) (c : ℕ)
    (hF : ∀ i, (F i).totalDegree ≤ c)
    (i : κ) {j : ℕ} (hj : j < n) :
    core_arithmetic_eq_of_prime_lem_4 p (fun _ : ι => n) K ((wittMvpolyPolyDef_6 p K (threeSiteGhzOrWittVar p (fun _ : ι => n) K) (F i)).coeff j) ∈
      (IsCoeffIffPred6 K (fun i => wittMvpolyPolyDef_6 p K (threeSiteGhzOrWittVar p (fun _ : ι => n) K) (F i)) c).F ((p : ℤ) ^ j) := by
  have hm : n - 1 < n := by omega
  have hjm : j ≤ n - 1 := by omega
  rw [coeff_eq_of_witt_mvpoly_lem_24 _ hj]
  have hT : WittJetPolynomials.LinearRecurrenceNs54 (submoduleDef_128 p K n ι) c (n - 1)
      (wittMvpolyPolyDef_6 p K (IsWittMvpolyPolyLtPred2 p K n ι) (F i) - wittMvpolyPolyDef_6 p K (wittSubspaceDef_322 p K n ι) (F i)) := by
    rw [sub_eq_add_neg]
    exact (witt_subspace_prop_of_witt_mvpoly_lem_72 (witt_mvpoly_poly_le_lem_10 hm) c _ (hF i)).add
      (witt_subspace_prop_of_witt_mvpoly_lem_72 (witt_subspace_lt_lem_18 hm) c _ (hF i)).mvpoly_poly_eq_lem_14
  have hG : WittJetPolynomials.LinearRecurrenceNs54 (IsCoeffIffPred6 K (fun i => wittMvpolyPolyDef_6 p K (threeSiteGhzOrWittVar p (fun _ : ι => n) K) (F i)) c) 1 (n - 1)
      (wittMvpolyPolyDef_6 p K (IsWittMvpolyPolyLtPred2 p K n ι) (F i) - wittMvpolyPolyDef_6 p K (wittSubspaceDef_322 p K n ι) (F i)) := fun j' hj' =>
    witt_subspace_mem_lem_194 (witt_subspace_prop_of_witt_mvpoly_lem_66 hm (F i) j' hj') (hT j' hj') (by push_cast; ring) (by positivity)
  have hY : WittJetPolynomials.LinearRecurrenceNs54 (IsCoeffIffPred6 K (fun i => wittMvpolyPolyDef_6 p K (threeSiteGhzOrWittVar p (fun _ : ι => n) K) (F i)) c) 1 (n - 1)
      (wittMvpolyPolyDef_6 p K (wittSubspaceDef_322 p K n ι) (F i)) := fun j' hj' => by
    rw [witt_eq_of_mvpoly_lem_56, WittVector.map_coeff]
    exact coeff_mem_lem_198 (r := fun i => wittMvpolyPolyDef_6 p K (threeSiteGhzOrWittVar p (fun _ : ι => n) K) (F i))
        (Nat.cast_nonneg c) i
      (by omega)
  have h := (hY.add hG) j hjm
  have e : wittMvpolyPolyDef_6 p K (wittSubspaceDef_322 p K n ι) (F i) +
      (wittMvpolyPolyDef_6 p K (IsWittMvpolyPolyLtPred2 p K n ι) (F i) - wittMvpolyPolyDef_6 p K (wittSubspaceDef_322 p K n ι) (F i)) =
      wittMvpolyPolyDef_6 p K (IsWittMvpolyPolyLtPred2 p K n ι) (F i) := by abel
  rw [e, one_mul] at h
  exact h

theorem supp_sum_mem_of_witt_mvpoly_lem (F : κ → MvPolynomial ι (WittVector p K)) (c : ℕ)
    (hF : ∀ i, (F i).totalDegree ≤ c)
    (a : CombinatoricsGraphNs4 fun _ : κ => n) :
    core_arithmetic_eq_of_prime_lem_4 p (fun _ : ι => n) K
            (ev K (fun _ : κ => n) (fun i => wittMvpolyPolyDef_6 p K (threeSiteGhzOrWittVar p (fun _ : ι => n) K) (F i))
                (monomial a 1)) ∈
      (IsCoeffIffPred6 K (fun i => wittMvpolyPolyDef_6 p K (threeSiteGhzOrWittVar p (fun _ : ι => n) K) (F i)) c).F
        (∑ v ∈ a.support, (a v : ℤ) * (p : ℤ) ^ v.1.2) := by
  rw [ev, aeval_monomial, map_one, one_mul, map_finsuppProd]
  simp only [map_pow]
  exact sum_prod_mem_lem_128 _ a.support _ (fun v => a v) _ fun v _ =>
      coeff_mem_of_witt_mvpoly_lem_2 F c hF v.1.1 v.2

omit [Fact p.Prime] in
theorem supp_sum_mem_lem_48 (a : CombinatoricsGraphNs4 fun _ : κ => n) :
    deg_ne_lem p 1 a = ((∑ v ∈ a.support, (a v : ℤ) * (p : ℤ) ^ v.1.2 : ℤ) : ℝ) * IsWittSubspaceLePred136 p n := by
  rw [deg_ne_lem, Finsupp.weight_apply, Finsupp.sum]
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [witt_subspace_lt_lem_168]
  simp only [Pi.one_apply, one_mul, nsmul_eq_mul]
  ring

theorem witt_subspace_mem_of_witt_mvpoly_lem_2 [Fintype ι] (F : κ → MvPolynomial ι (WittVector p K)) (c k : ℕ)
    (t b : ℝ)
    (hF : ∀ i, (F i).totalDegree ≤ c) (I : CombinatoricsGraphNs4 fun _ : ι => n) (a : CombinatoricsGraphNs4 fun _ : κ => n)
    (core_arithmetic_prop_lem_2528 : t ≤ deg_ne_lem p 1 a)
    (hak : deg_ne_lem p 1 a ≤ k) {B : MatrixLinearNs166 K n ι} (hB : B ∈ IsSubmoduleAbsLePred p (fun _ : ι => n) K 1 b) :
    D p K I (ev K (fun _ : κ => n) (fun i => wittMvpolyPolyDef_6 p K (threeSiteGhzOrWittVar p (fun _ : ι => n) K) (F i))
        (monomial a 1) * B) ∈
      IsSubmoduleLePred32 K (fun i => wittMvpolyPolyDef_6 p K (threeSiteGhzOrWittVar p (fun _ : ι => n) K) (F i)) (t - deg_ne_lem p 1 I) k
          (b + c * k) := by
  classical
  rw [sum_mem_lem_210]
  refine sum_mem fun x hx => ?_
  have hx' : deg_ne_lem p 1 x.1 + deg_ne_lem p 1 x.2 = deg_ne_lem p 1 I := by
    rw [← artin_galois_eq_lem_7762, Finset.HasAntidiagonal.mem_antidiagonal.1 hx]
  have h1 := coeff_iff_lem_62.1 (supp_sum_mem_of_witt_mvpoly_lem F c hF a) x.1
  rw [← supp_sum_mem_lem_48] at h1
  have h3 := witt_subspace_mem_lem_230 h1 (witt_subspace_mem_lem_516 x.2 hB)
  have hx1 : 0 ≤ deg_ne_lem p 1 x.1 := witt_subspace_le_lem_98 (ω := 1) (fun _ => zero_le_one) _
  have hx2 : 0 ≤ deg_ne_lem p 1 x.2 := witt_subspace_le_lem_98 (ω := 1) (fun _ => zero_le_one) _
  have h_eq_hyp_9468 : (c : ℝ) * deg_ne_lem p 1 a ≤ c * k := mul_le_mul_of_nonneg_left hak (Nat.cast_nonneg c)
  exact witt_subspace_le_lem_966 (by linarith) hak (by linarith) h3

end primeDef_188

end Arithmetic2.WittSubspaceWeightNs10.CoreArithmeticNs1322.WittSubspaceDegreesNs2

namespace Arithmetic2.WittSubspaceWeightNs10.CoreArithmeticNs1322
open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 WittSubspaceDegreesNs2

theorem submodule_prime_eq_lem : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ),
    WittMvpolyPolyStruct14 p K n := by
  intro p _ K _ _ n ι κ _ _ F c k t b I A hF hA
  classical
  refine Submodule.mul_induction_on hA (fun x hx y hy => ?_) fun x y hx hy => ?_
  · obtain ⟨Q, hQ, rfl⟩ := Submodule.mem_map.1 hx
    rw [Q.as_sum, map_sum, Finset.sum_mul, map_sum]
    refine sum_mem fun a ha => ?_
    have e : monomial a (Q.coeff a) = Q.coeff a • monomial a 1 := by
      rw [smul_monomial, smul_eq_mul, mul_one]
    rw [e, map_smul, smul_mul_assoc, map_smul]
    exact Submodule.smul_mem _ _ (witt_subspace_mem_of_witt_mvpoly_lem_2 F c k t b hF I a
      (supp_iff_lem_72.1 (Submodule.mem_inf.1 hQ).1 a ha) (supp_iff_lem_50.1 (Submodule.mem_inf.1 hQ).2 a ha) hy)
  · rw [map_add]; exact add_mem hx hy

end Arithmetic2.WittSubspaceWeightNs10.CoreArithmeticNs1322
