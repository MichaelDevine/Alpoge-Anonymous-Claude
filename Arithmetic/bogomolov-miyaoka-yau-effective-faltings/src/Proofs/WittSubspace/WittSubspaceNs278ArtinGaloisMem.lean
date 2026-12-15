import Proofs.WittSubspace.WittSubspaceNs278RelCoeffEq460

open scoped BigOperators
noncomputable section
namespace Arithmetic2.Flat.CoreArithmeticNs6.WittSubspaceNs278
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.AllDegreesForm
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6)

variable {p : ℕ} [Fact p.Prime] {ι σ 𝒲 : Type} [Fintype σ] {w : ι → ℕ} {g : σ → MvPolynomial ι ℤ} {m : σ → ℕ}
  {o : 𝒲 → σ → ℝ} {D D' E E' : ℝ} {V V' : 𝒲 → ℝ} {x y : ConvexMeasureNs280 p 2 ι}

theorem artin_galois_mem_of_prime_lem_34 {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') :
    IsSubmoduleAbsLePred p (fun _ : ι => 2) (AlgClosureLoc6 p) ω γ ≤ IsSubmoduleAbsLePred p (fun _ : ι => 2) (AlgClosureLoc6 p) ω γ' :=
  fun _ hQ a ha => (supp_iff_lem_50.1 hQ a ha).trans h

theorem witt_subspace_mem_of_mvpoly_poly_lem_140 {N : Submodule (AlgClosureLoc6 p) (ConvexMeasureNs280 p 2 ι)} {F : MvPolynomial (Fin 2) (AlgClosureLoc6 p)} {δ : ℕ}
    (hF : F.IsHomogeneous δ) (hx : x ∈ N) (hy : y ∈ N) : aeval ![x, y] F ∈ N ^ δ := by
  rw [F.as_sum, map_sum]
  refine Submodule.sum_mem _ fun d hd => ?_
  have hδ : d 0 + d 1 = δ := by
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using hF (mem_support_iff.1 hd)
  rw [aeval_monomial, ← Algebra.smul_def, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two, ← hδ, pow_add]
  exact Submodule.smul_mem _ _ (Submodule.mul_mem_mul (Submodule.pow_mem_pow N hx _) (Submodule.pow_mem_pow N hy _))

theorem witt_subspace_mem_of_prime_lem_20 (ω : ι → ℝ) : (1 : ConvexMeasureNs280 p 2 ι) ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) ω 0 := by
  simpa using abs_mem_lem_232 (zero_mem (IsSubmoduleAbsLePred p (fun _ : ι => 2) (AlgClosureLoc6 p) ω 0)) 0

theorem witt_subspace_le_lem_190 (ω : ι → ℝ) (c : ℝ) (δ : ℕ) :
    IsSubmoduleAbsLePred p (fun _ : ι => 2) (AlgClosureLoc6 p) ω c ^ δ ≤ IsSubmoduleAbsLePred p (fun _ : ι => 2) (AlgClosureLoc6 p) ω (δ * c) := by
  induction δ with
  | zero => simpa using Submodule.one_le.2 (witt_subspace_mem_of_prime_lem_20 ω)
  | succ δ ih =>
    rw [pow_succ, Nat.cast_succ, add_one_mul]
    exact Submodule.mul_le.2 fun _ h _ h' => witt_subspace_mem_lem_190 (ih h) h'

variable (p w g m o) in
def IsSubmoduleCoeffSumLePred (D E : ℝ) (V : 𝒲 → ℝ) : Submodule (AlgClosureLoc6 p) (ConvexMeasureNs280 p 2 ι) :=
  ⨆ (a : σ → ℕ) (_ : ((∑ s, a s : ℕ) : ℝ) ≤ p * D) (_ : ∀ v, V v * p ≤ ∑ s, a s * o v s),
    Submodule.span (AlgClosureLoc6 p) {∏ s, (symbol p 2 (g s)).coeff 0 ^ a s} *
      (IsSubmoduleAbsLePred p _ _ 1 D ⊓ IsSubmoduleAbsLePred p _ _ (fun l => (w l : ℝ)) (E - (∑ s, a s * m s : ℕ) / p))

variable (p w g m o) in
def IsSubmoduleLePred20 (D E : ℝ) (V : 𝒲 → ℝ) : Submodule (AlgClosureLoc6 p) (ConvexMeasureNs280 p 2 ι) :=
  IsSubmoduleCoeffSumLePred p w g m o (D / p) (E / p) fun v => V v / p

theorem witt_subspace_le_lem_498 (k : ℕ) : IsSubmoduleCoeffSumLePred p w g m o k E V ≤ submoduleMvpolyPolyDef_2 p w g m o k E V :=
  iSup_le fun a => iSup_le fun ha => iSup_le fun core_arithmetic_eq_lem_15176 =>
    le_iSup_of_le a (le_iSup_of_le (by exact_mod_cast ha) (le_iSup_of_le core_arithmetic_eq_lem_15176 le_rfl))

theorem witt_subspace_mem_lem_436 (hx : x ∈ IsSubmoduleCoeffSumLePred p w g m o D E V) (hD : D ≤ D') (hE : E ≤ E') (hV : ∀ v, V' v ≤ V v) :
    x ∈ IsSubmoduleCoeffSumLePred p w g m o D' E' V' := by
  refine (show IsSubmoduleCoeffSumLePred p w g m o D E V ≤ _ from iSup_le fun a => iSup_le fun ha => iSup_le fun core_arithmetic_eq_lem_15176 => ?_) hx
  refine le_iSup_of_le a (le_iSup_of_le (ha.trans (mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg p))) (le_iSup_of_le
    (fun v => (mul_le_mul_of_nonneg_right (hV v) (Nat.cast_nonneg p)).trans (core_arithmetic_eq_lem_15176 v)) ?_))
  exact Submodule.mul_le.2 fun x hx y hy => Submodule.mul_mem_mul hx
    (inf_le_inf (artin_galois_mem_of_prime_lem_34 hD) (artin_galois_mem_of_prime_lem_34 (by linarith)) hy)

theorem witt_subspace_mem_lem_648 (hx : x ∈ IsSubmoduleCoeffSumLePred p w g m o D E V) (hy : y ∈ IsSubmoduleCoeffSumLePred p w g m o D' E' V') :
    x * y ∈ IsSubmoduleCoeffSumLePred p w g m o (D + D') (E + E') fun v => V v + V' v := by
  refine (show IsSubmoduleCoeffSumLePred p w g m o D E V * IsSubmoduleCoeffSumLePred p w g m o D' E' V' ≤ _ from ?_) (Submodule.mul_mem_mul hx hy)
  simp only [IsSubmoduleCoeffSumLePred, Submodule.iSup_mul, Submodule.mul_iSup]
  refine iSup_le fun a => iSup_le fun ha => iSup_le fun core_arithmetic_eq_lem_15176 => iSup_le fun a' => iSup_le fun ha' => iSup_le fun hv' => ?_
  refine le_iSup_of_le (a + a') (le_iSup_of_le ?_ (le_iSup_of_le ?_ ?_))
  · simp only [Pi.add_apply, Finset.sum_add_distrib, Nat.cast_add]
    linarith
  · intro v
    simp only [Pi.add_apply, Nat.cast_add, add_mul, Finset.sum_add_distrib]
    linarith [core_arithmetic_eq_lem_15176 v, hv' v]
  · rw [mul_mul_mul_comm, Submodule.span_mul_span, Set.singleton_mul_singleton]
    rw [show (∏ s, (symbol p 2 (g s)).coeff 0 ^ a' s) * (∏ s, (symbol p 2 (g s)).coeff 0 ^ a s) =
      ∏ s, (symbol p 2 (g s)).coeff 0 ^ (a + a') s by
        simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib, mul_comm]]
    refine Submodule.mul_le.2 fun x hx y hy => Submodule.mul_mem_mul hx ?_
    refine Submodule.mul_induction_on hy (fun q hq q' hq' => Submodule.mem_inf.2 ⟨witt_subspace_mem_lem_190 hq.1 hq'.1, ?_⟩)
      (fun _ _ => Submodule.add_mem _)
    refine artin_galois_mem_of_prime_lem_34 (le_of_eq ?_) (witt_subspace_mem_lem_190 hq.2 hq'.2)
    push_cast [Pi.add_apply, add_mul, Finset.sum_add_distrib]
    ring

theorem witt_subspace_mem_lem_88 (hD : 0 ≤ D) (h : x ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1 D) (h' : x ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) (fun l => (w l : ℝ)) E) :
    x ∈ IsSubmoduleCoeffSumLePred p w g m o D E fun _ => 0 := by
  refine Submodule.mem_iSup_of_mem 0 (Submodule.mem_iSup_of_mem (by simpa using mul_nonneg (Nat.cast_nonneg p) hD)
    (Submodule.mem_iSup_of_mem (by simp) ?_))
  rw [← one_mul x]
  exact Submodule.mul_mem_mul (Submodule.subset_span (by simp)) ⟨h, by simpa using h'⟩

theorem submodule_abs_le_lem_58 (δ : ℕ) : IsSubmoduleCoeffSumLePred p w g m o D E V ^ δ ≤ IsSubmoduleCoeffSumLePred p w g m o (δ * D) (δ * E) fun v => δ * V v := by
  induction δ with
  | zero => simpa using Submodule.one_le.2 (witt_subspace_mem_lem_88 le_rfl (witt_subspace_mem_of_prime_lem_20 _) (witt_subspace_mem_of_prime_lem_20 _))
  | succ δ ih =>
    simp only [pow_succ, Nat.cast_succ, add_one_mul]
    exact Submodule.mul_le.2 fun _ h _ h' => witt_subspace_mem_lem_648 (ih h) h'

theorem witt_subspace_mem_lem_488 (hx : x ∈ IsSubmoduleCoeffSumLePred p w g m o D E V) (δ : ℕ) :
    x ^ δ ∈ IsSubmoduleCoeffSumLePred p w g m o (δ * D) (δ * E) fun v => δ * V v :=
  submodule_abs_le_lem_58 δ (Submodule.pow_mem_pow _ hx δ)

theorem witt_subspace_mem_lem_582 (hx : x ∈ IsSubmoduleLePred20 p w g m o D E V) (hD : D ≤ D') (hE : E ≤ E') (hV : ∀ v, V' v ≤ V v) :
    x ∈ IsSubmoduleLePred20 p w g m o D' E' V' :=
  witt_subspace_mem_lem_436 hx (div_le_div_of_nonneg_right hD (Nat.cast_nonneg p)) (div_le_div_of_nonneg_right hE (Nat.cast_nonneg p))
    fun v => div_le_div_of_nonneg_right (hV v) (Nat.cast_nonneg p)

theorem combinatorics_graph_eq_lem_8 (hx : x ∈ IsSubmoduleLePred20 p w g m o D E V) (hy : y ∈ IsSubmoduleLePred20 p w g m o D' E' V') :
    x * y ∈ IsSubmoduleLePred20 p w g m o (D + D') (E + E') fun v => V v + V' v := by
  simpa only [IsSubmoduleLePred20, add_div] using witt_subspace_mem_lem_648 hx hy

theorem sum_eq_lem_270 (hx : x ∈ IsSubmoduleLePred20 p w g m o D E V) (δ : ℕ) :
    x ^ δ ∈ IsSubmoduleLePred20 p w g m o (δ * D) (δ * E) fun v => δ * V v := by
  simpa only [IsSubmoduleLePred20, mul_div_assoc] using witt_subspace_mem_lem_488 hx δ

theorem witt_subspace_ne_zero_lem_214 : IsSubmoduleLePred20 p w g m o D E V ^ p ≤ IsSubmoduleCoeffSumLePred p w g m o D E V := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simpa only [IsSubmoduleLePred20, mul_div_cancel₀ _ hp] using
    submodule_abs_le_lem_58 (p := p) (w := w) (g := g) (m := m) (o := o) (D := D / p) (E := E / p) (V := fun v => V v / p) p

theorem convex_measure_le_lem_2116 (hx : x ∈ IsSubmoduleLePred20 p w g m o D E V) : x ^ p ∈ IsSubmoduleCoeffSumLePred p w g m o D E V :=
  witt_subspace_ne_zero_lem_214 (Submodule.pow_mem_pow _ hx p)

theorem coeff_mem_of_inj_lem (s : σ) : (symbol p 2 (g s)).coeff 0 ∈ IsSubmoduleLePred20 p w g m o 1 (m s) fun v => o v s := by
  classical
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  refine Submodule.mem_iSup_of_mem (Pi.single s 1) (Submodule.mem_iSup_of_mem (by simp [hp])
    (Submodule.mem_iSup_of_mem (fun v => by simp [hp, Pi.single_apply]) ?_))
  rw [← mul_one ((symbol p 2 (g s)).coeff 0)]
  refine Submodule.mul_mem_mul (Submodule.subset_span ?_)
    ⟨artin_galois_mem_of_prime_lem_34 (by positivity) (witt_subspace_mem_of_prime_lem_20 _), artin_galois_mem_of_prime_lem_34 (by simp [Pi.single_apply]) (witt_subspace_mem_of_prime_lem_20 _)⟩
  simp [Pi.single_apply, pow_ite]

theorem coeff_mem_lem_110 (ω : ι → ℝ) (l : ι) : (symbol p 2 (X l)).coeff 0 ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) ω (ω l / p) ∧
    (symbol p 2 (X l)).coeff 1 ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) ω (ω l) := by
  have hX : ∀ (v : ConvexMeasureNs106 fun _ : ι => 2) {c : ℝ}, val_iff_lem_160 p v = c → (X v : ConvexMeasureNs280 p 2 ι) ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) ω (ω v.1.1 * c) :=
    fun v c h => by simpa using mvpoly_poly_mem_of_prime_lem_2 (p := p) (ω := ω) (γ := ω v.1.1 * c) v 1 (by rw [h, Nat.cast_one, one_mul])
  have h₀ := hX ⟨(l, 0), by norm_num⟩ (ideal_submodule_eq_zero_lem_2 _ rfl)
  have h₁ := hX ⟨(l, 1), by norm_num⟩ (witt_subspace_ne_zero_lem_182 _ rfl)
  rw [mul_one_div] at h₀
  rw [mul_one] at h₁
  rw [mvpoly_poly_coeff_eq_lem_180, mvpoly_poly_coeff_eq_lem_40]
  exact ⟨h₀, h₁⟩

theorem coeff_mem_lem_180 (l : ι) : ((symbol p 2 (X l)).coeff 0 ∈ IsSubmoduleLePred20 p w g m o 1 (w l) fun _ => 0) ∧
    (symbol p 2 (X l)).coeff 1 ∈ IsSubmoduleCoeffSumLePred p w g m o 1 (w l) fun _ => 0 :=
  ⟨witt_subspace_mem_lem_436 (witt_subspace_mem_lem_88 (D := 1 / p) (by positivity) (coeff_mem_lem_110 1 l).1 (coeff_mem_lem_110 (fun l => (w l : ℝ)) l).1)
      le_rfl le_rfl fun _ => (zero_div _).le,
    witt_subspace_mem_lem_88 zero_le_one (coeff_mem_lem_110 1 l).2 (coeff_mem_lem_110 (fun l => (w l : ℝ)) l).2⟩

theorem coeff_mem_of_witt_lem_18 (hs : WittSubspaceNs846) (hp : p ≠ 2) {z : WittVector p (ConvexMeasureNs280 p 2 ι)}
    (h₀ : z.coeff 0 ∈ IsSubmoduleLePred20 p w g m o 1 E V) (h₁ : z.coeff 1 ∈ IsSubmoduleCoeffSumLePred p w g m o 1 E fun _ => 0) (k : ℕ) :
    (z ^ k).coeff 1 ∈ IsSubmoduleCoeffSumLePred p w g m o k (k * E) fun v => k * V v - V v := by
  cases k with
  | zero =>
    rw [pow_zero, WittVector.one_coeff_eq_of_pos _ _ _ one_pos]
    exact zero_mem _
  | succ k =>
    rw [coeff_eq_lem_12 hs hp, mul_assoc, ← nsmul_eq_mul (k + 1) ((z.coeff 0 ^ p) ^ k * z.coeff 1)]
    refine nsmul_mem (witt_subspace_mem_lem_436 (witt_subspace_mem_lem_648 (witt_subspace_mem_lem_488 (convex_measure_le_lem_2116 h₀) k) h₁) ?_ ?_ fun v => ?_) _ <;> push_cast <;> linarith

end Arithmetic2.Flat.CoreArithmeticNs6.WittSubspaceNs278
