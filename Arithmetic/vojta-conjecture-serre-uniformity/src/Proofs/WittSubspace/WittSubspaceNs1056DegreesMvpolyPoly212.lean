module
public import Proofs.WittSubspace.WittSubspaceNs1056Prime202

@[expose] public section

noncomputable section
namespace Arithmetic2.WittSubspaceNs82.WittSubspaceNs1056
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.WittSubspaceNs70 Arithmetic2.WittSubspaceNs82

namespace WittSubspaceNs572

section schemesCurvesDef_280
variable {σ K : Type} [CommRing K]

def mvpolyPolyDef_212 (w : σ → ℕ) : WittJetPolynomials.FilteredRingGrading (MvPolynomial σ K) where
  F γ :=
    { carrier := {b | ∀ d ∈ b.support, (Finsupp.weight w d : ℤ) = γ}
      zero_mem' := by simp
      add_mem' := fun {a b} ha hb d hd => by
        classical
        exact (Finset.mem_union.1 (support_add hd)).elim (ha d) (hb d)
      neg_mem' := fun {a} ha d hd => ha d (by rwa [support_neg] at hd) }
  one := by
    intro d hd
    rw [← C_1, C_apply] at hd
    rw [Finset.mem_singleton.1 (support_monomial_subset hd)]; simp
  mul := by
    classical
    intro x y a b ha hb d hd
    obtain ⟨d₁, hd₁, d₂, hd₂, rfl⟩ := Finset.mem_add.1 (support_mul a b hd)
    rw [map_add, Nat.cast_add, ha d₁ hd₁, hb d₂ hd₂]

end schemesCurvesDef_280

theorem witt_subspace_mem_lem_608 {S : Type} [CommRing S] (Φ : WittJetPolynomials.FilteredRingGrading S) {a : S} {γ : ℤ} (ha : a ∈ Φ.F γ) (n : ℕ) :
    a ^ n ∈ Φ.F (n * γ) := by
  induction n with
  | zero => simpa using Φ.one
  | succ n ih =>
    have h : ((n + 1 : ℕ) : ℤ) * γ = n * γ + γ := by push_cast; ring
    rw [pow_succ, h]; exact Φ.mul ih ha


theorem prod_mem_lem_252 {S τ : Type} [CommRing S] (Φ : WittJetPolynomials.FilteredRingGrading S) (s : Finset τ) (f : τ → S) (g : τ → ℤ)
    (h : ∀ t ∈ s, f t ∈ Φ.F (g t)) : ∏ t ∈ s, f t ∈ Φ.F (∑ t ∈ s, g t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Φ.one
  | insert t s ht ih =>
    rw [Finset.prod_insert ht, Finset.sum_insert ht]
    exact Φ.mul (h t (Finset.mem_insert_self t s)) (ih fun u hu => h u (Finset.mem_insert_of_mem hu))

section degrees
variable {p : ℕ} {ι κ : Type} {dep : ι → ℕ} {h_step_hyp_6540 : κ → ℕ} {K : Type} [CommRing K]

theorem witt_subspace_mem_lem_580 (ω : ι → ℝ) : (1 : CoreArithmeticNs16 K dep) ∈ IsSubmoduleAbsLePred p dep K ω 0 := by
  intro _ ha
  rw [← C_1, C_apply] at ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  show Finsupp.weight _ 0 ≤ 0
  simp

theorem witt_subspace_mem_lem_394 {ω : ι → ℝ} {γ γ' : ℝ} (hγ : γ ≤ γ') {Q : CoreArithmeticNs16 K dep} (h : Q ∈ IsSubmoduleAbsLePred p dep K ω γ) :
    Q ∈ IsSubmoduleAbsLePred p dep K ω γ' :=
  fun _ ha => le_trans (h ha) hγ

variable [Fact p.Prime]

theorem sum_prod_mem_lem_142 {τ : Type} {ω : ι → ℝ} (s : Finset τ) (f : τ → CoreArithmeticNs16 K dep) (γ : τ → ℝ)
    (h : ∀ t ∈ s, f t ∈ IsSubmoduleAbsLePred p dep K ω (γ t)) : ∏ t ∈ s, f t ∈ IsSubmoduleAbsLePred p dep K ω (∑ t ∈ s, γ t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using witt_subspace_mem_lem_580 ω
  | insert t s ht ih =>
    rw [Finset.prod_insert ht, Finset.sum_insert ht]
    exact witt_subspace_mem_lem_190 (h t (Finset.mem_insert_self t s)) (ih fun u hu => h u (Finset.mem_insert_of_mem hu))

theorem supp_sum_mem_lem_62 {m : ℕ} (h_lin_indep_not_hyp : ∀ l, dep l = m + 1) (a : CombinatoricsGraphNs4 dep) :
    deg_ne_lem p 1 a = ∑ v ∈ a.support, (a v : ℝ) * ((p : ℝ) ^ v.1.2 / (p : ℝ) ^ m) := by
  simp only [deg_ne_lem, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, Pi.one_apply, one_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [val_iff_lem_160, h_lin_indep_not_hyp, pow_succ, pow_succ]
  rw [mul_div_mul_right _ _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)]


theorem witt_subspace_mem_of_coeff_lem_14 {m : ℕ} (h_lin_indep_not_hyp : ∀ l, dep l = m + 1) {ω' : κ → ℝ} {Λ : ℝ} (x : ArtinGaloisNs1088 p ι (CoreArithmeticNs16 K h_step_hyp_6540))
    (hx : ∀ v : ConvexMeasureNs106 dep, (x v.1.1).coeff v.1.2 ∈ IsSubmoduleAbsLePred p h_step_hyp_6540 K ω' (Λ * (p : ℝ) ^ v.1.2 / (p : ℝ) ^ m))
    (a : CombinatoricsGraphNs4 dep) : ev K dep x (monomial a 1) ∈ IsSubmoduleAbsLePred p h_step_hyp_6540 K ω' (Λ * deg_ne_lem p 1 a) := by
  have h : ev K dep x (monomial a 1) = ∏ v ∈ a.support, (x v.1.1).coeff v.1.2 ^ a v := by
    rw [ev, aeval_monomial, map_one, one_mul, Finsupp.prod]
  rw [h, supp_sum_mem_lem_62 h_lin_indep_not_hyp, Finset.mul_sum]
  refine sum_prod_mem_lem_142 _ _ _ fun v _ => ?_
  convert abs_mem_lem_232 (hx v) (a v) using 2
  ring

theorem witt_subspace_mem_of_coeff_lem_10 {m : ℕ} (h_lin_indep_not_hyp : ∀ l, dep l = m + 1) {ω' : κ → ℝ} {Λ γ : ℝ} (hΛ : 0 ≤ Λ) (x : ArtinGaloisNs1088 p ι (CoreArithmeticNs16 K h_step_hyp_6540))
    (hx : ∀ v : ConvexMeasureNs106 dep, (x v.1.1).coeff v.1.2 ∈ IsSubmoduleAbsLePred p h_step_hyp_6540 K ω' (Λ * (p : ℝ) ^ v.1.2 / (p : ℝ) ^ m))
    {Q : CoreArithmeticNs16 K dep} (hQ : Q ∈ IsSubmoduleAbsLePred p dep K 1 γ) : ev K dep x Q ∈ IsSubmoduleAbsLePred p h_step_hyp_6540 K ω' (Λ * γ) := by
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  have hm : monomial a (Q.coeff a) = Q.coeff a • monomial a (1 : K) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [hm, map_smul]
  exact Submodule.smul_mem _ _ (witt_subspace_mem_lem_394 (mul_le_mul_of_nonneg_left (hQ ha) hΛ) (witt_subspace_mem_of_coeff_lem_14 h_lin_indep_not_hyp x hx a))

end degrees

section mvpolyPolyDef_1390
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m : ℕ)

abbrev WittSubspaceStruct224 : Type := ConvexMeasureNs106 (fun _ : Fin 5 => m + 1) ⊕ Fin (m + 1)

def suppMvpolyPolyDef : WittSubspaceStruct224 m → ℕ := Sum.elim (fun v => p ^ v.1.2) fun _ => 0

def wittMvpolyPolyDef_62 : WittSubspaceStruct224 m → ℕ := Sum.elim (fun _ => 0) fun j => p ^ (j : ℕ)

def IsWittMvpolyPolyLtPred6 (j₀ : Fin 5) : WittVector p (MvPolynomial (WittSubspaceStruct224 m) K) :=
  WittVector.mk p fun j => if h : j < m + 1 then X (Sum.inl ⟨(j₀, j), h⟩) else 0

def IsWittMvpolyPolyLtPred14 : WittVector p (MvPolynomial (WittSubspaceStruct224 m) K) :=
  WittVector.mk p fun j => if h : j < m + 1 then X (Sum.inr ⟨j, h⟩) else 0

def wittMvpolyPolyDef_4 (c' : WittVector p K) (j₀ : Fin 5) : ArtinGaloisNs1088 p (Fin 2) (MvPolynomial (WittSubspaceStruct224 m) K) :=
  ![0, WittVector.map C c' * IsWittMvpolyPolyLtPred6 p K m j₀ * IsWittMvpolyPolyLtPred14 p K m]

def mvpolyPolyDef_276 (r : ℕ) (ρ : Fin 5 → MvPolynomial (CoreArithmeticNs2806 r) (WittVector p K)) (w : WittVector p (CoreArithmeticNs16 K (matrixLinearDef_134 r m))) :
    MvPolynomial (WittSubspaceStruct224 m) K →ₐ[K] CoreArithmeticNs16 K (matrixLinearDef_134 r m) :=
  aeval (Sum.elim (fun v => (matrixLinearDef_780 p K r m ρ v.1.1).coeff v.1.2) fun j => w.coeff j)

variable {p K m}

theorem supp_mem_lem_94 {σ : Type} (w : σ → ℕ) (c : K) : C c ∈ (mvpolyPolyDef_212 (K := K) w).F 0 := by
  intro d hd
  rw [C_apply] at hd
  rw [Finset.mem_singleton.1 (support_monomial_subset hd)]
  simp

theorem supp_mem_lem_44 {σ : Type} (w : σ → ℕ) (s : σ) : X s ∈ (mvpolyPolyDef_212 (K := K) w).F (w s) := by
  intro d hd
  have hd' : d ∈ (monomial (Finsupp.single s 1) (1 : K)).support := hd
  rw [Finset.mem_singleton.1 (support_monomial_subset hd'), Finsupp.weight_single, smul_eq_mul, one_mul]

theorem witt_subspace_prop_of_witt_lem_34 {w : WittSubspaceStruct224 m → ℕ} (a b : ℤ) (hab : a + b = 1)
    (hrel : ∀ (j₀ : Fin 5) (j : ℕ) (h : j < m + 1), (w (Sum.inl ⟨(j₀, j), h⟩) : ℤ) = a * (p : ℤ) ^ j)
    (h_eq_hyp_4600 : ∀ (j : ℕ) (h : j < m + 1), (w (Sum.inr ⟨j, h⟩) : ℤ) = b * (p : ℤ) ^ j)
    (c' : WittVector p K) (j₀ : Fin 5) (l : Fin 2) : WittJetPolynomials.LinearRecurrenceNs54 (mvpolyPolyDef_212 w) 1 m (wittMvpolyPolyDef_4 p K m c' j₀ l) := by
  have hc : WittJetPolynomials.LinearRecurrenceNs54 (mvpolyPolyDef_212 (K := K) w) 0 m (WittVector.map C c') := fun j _ => by
    rw [WittVector.map_coeff, zero_mul]; exact supp_mem_lem_94 w _
  have hr : WittJetPolynomials.LinearRecurrenceNs54 (mvpolyPolyDef_212 (K := K) w) a m (IsWittMvpolyPolyLtPred6 p K m j₀) := fun j hj => by
    simp only [IsWittMvpolyPolyLtPred6, WittVector.coeff_mk, Nat.lt_succ_of_le hj, ↓reduceDIte]
    rw [← hrel j₀ j]
    exact supp_mem_lem_44 w _
  have hw : WittJetPolynomials.LinearRecurrenceNs54 (mvpolyPolyDef_212 (K := K) w) b m (IsWittMvpolyPolyLtPred14 p K m) := fun j hj => by
    simp only [IsWittMvpolyPolyLtPred14, WittVector.coeff_mk, Nat.lt_succ_of_le hj, ↓reduceDIte]
    rw [← h_eq_hyp_4600 j]
    exact supp_mem_lem_44 w _
  fin_cases l
  · exact WittJetPolynomials.LinearRecurrenceNs54.mvpoly_poly_eq_lem_20
  · exact ((hc.mul hr).mul hw).core_arithmetic_eq_lem_216 (by rw [zero_add, hab])

end mvpolyPolyDef_1390

section mvpolyPolyDef_276
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ} {ρ : Fin 5 → MvPolynomial (CoreArithmeticNs2806 r) (WittVector p K)}
  {w : WittVector p (CoreArithmeticNs16 K (matrixLinearDef_134 r m))} {c' : WittVector p K} {j₀ : Fin 5}

theorem witt_mvpoly_poly_eq_lem_2 (l : Fin 2) :
    WittVector.truncate (m + 1)
        (ArtinGaloisNs1088.map (mvpolyPolyDef_276 p K m r ρ w : MvPolynomial (WittSubspaceStruct224 m) K →+* CoreArithmeticNs16 K (matrixLinearDef_134 r m)) (wittMvpolyPolyDef_4 p K m c' j₀) l) =
      WittVector.truncate (m + 1)
        ((![0, WittVector.map C c' * matrixLinearDef_780 p K r m ρ j₀ * w] : ArtinGaloisNs1088 p (Fin 2) (CoreArithmeticNs16 K (matrixLinearDef_134 r m))) l) := by
  fin_cases l
  · simp [ArtinGaloisNs1088.map, wittMvpolyPolyDef_4]
  · show WittVector.truncate (m + 1) (WittVector.map _ (WittVector.map C c' * IsWittMvpolyPolyLtPred6 p K m j₀ * IsWittMvpolyPolyLtPred14 p K m)) =
      WittVector.truncate (m + 1) (WittVector.map C c' * matrixLinearDef_780 p K r m ρ j₀ * w)
    rw [map_mul, map_mul, map_mul, map_mul, map_mul, map_mul]
    refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_ <;> refine WittJetPolynomials.witt_coeff_iff_lem_8.2 fun j hj => ?_
    · simp [mvpolyPolyDef_276]
    · simp only [IsWittMvpolyPolyLtPred6, mvpolyPolyDef_276, WittVector.map_coeff, WittVector.coeff_mk, Nat.lt_succ_of_le hj, ↓reduceDIte]
      exact (aeval_X _ _).trans rfl
    · simp [IsWittMvpolyPolyLtPred14, mvpolyPolyDef_276, hj]

theorem witt_eq_lem_148 (I : CombinatoricsGraphNs4 (primeDef_54 2 (m + 1))) :
    ev K (primeDef_54 2 (m + 1)) (![0, WittVector.map C c' * matrixLinearDef_780 p K r m ρ j₀ * w] : ArtinGaloisNs1088 p (Fin 2) (CoreArithmeticNs16 K (matrixLinearDef_134 r m)))
        (monomial I 1) =
      mvpolyPolyDef_276 p K m r ρ w (ev K (primeDef_54 2 (m + 1)) (wittMvpolyPolyDef_4 p K m c' j₀) (monomial I 1)) := by
  rw [witt_eq_lem_238, combinatorics_graph_eq_of_supp_zmod_lem_2 (fun l => (witt_mvpoly_poly_eq_lem_2 l).symm)]

theorem supp_sum_mem_lem_54 {w' : WittSubspaceStruct224 m → ℕ} (h_eq_hyp_534 : ∀ l, WittJetPolynomials.LinearRecurrenceNs54 (mvpolyPolyDef_212 (K := K) w') 1 m (wittMvpolyPolyDef_4 p K m c' j₀ l))
    (I : CombinatoricsGraphNs4 (primeDef_54 2 (m + 1))) :
    ev K (primeDef_54 2 (m + 1)) (wittMvpolyPolyDef_4 p K m c' j₀) (monomial I 1) ∈
      (mvpolyPolyDef_212 w').F (∑ v ∈ I.support, (I v : ℤ) * (1 * (p : ℤ) ^ v.1.2)) := by
  rw [ev, aeval_monomial, map_one, one_mul, Finsupp.prod]
  exact prod_mem_lem_252 _ _ _ _ fun v _ => witt_subspace_mem_lem_608 _ (h_eq_hyp_534 v.1.1 v.1.2 (Nat.lt_succ_iff.1 v.2)) (I v)

theorem matrix_linear_eq_of_prime_lem_70 {w' : WittSubspaceStruct224 m → ℕ} (h_eq_hyp_534 : ∀ l, WittJetPolynomials.LinearRecurrenceNs54 (mvpolyPolyDef_212 (K := K) w') 1 m (wittMvpolyPolyDef_4 p K m c' j₀ l))
    (I : CombinatoricsGraphNs4 (primeDef_54 2 (m + 1))) {d : WittSubspaceStruct224 m →₀ ℕ}
    (hd : d ∈ (ev K (primeDef_54 2 (m + 1)) (wittMvpolyPolyDef_4 p K m c' j₀) (monomial I 1)).support) :
    (Finsupp.weight w' d : ℝ) / (p : ℝ) ^ m = deg_ne_lem p 1 I := by
  have h := congrArg (Int.cast : ℤ → ℝ) (supp_sum_mem_lem_54 h_eq_hyp_534 I d hd)
  push_cast at h
  rw [h, supp_sum_mem_lem_62 (fun _ => rfl), Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  ring

end mvpolyPolyDef_276

section sum_eq_lem_2612
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ} {ρ : Fin 5 → MvPolynomial (CoreArithmeticNs2806 r) (WittVector p K)}
  {w : WittVector p (CoreArithmeticNs16 K (matrixLinearDef_134 r m))} {c' : WittVector p K} {j₀ : Fin 5}

def coeffProdDef (d : WittSubspaceStruct224 m →₀ ℕ) : CombinatoricsGraphNs4 (fun _ : Fin 5 => m + 1) := Finsupp.equivFunOnFinite.symm fun v => d (Sum.inl v)

theorem coeff_prop_of_prod_lem (d : WittSubspaceStruct224 m →₀ ℕ) :
    mvpolyPolyDef_276 p K m r ρ w (monomial d 1) =
      ev K (fun _ : Fin 5 => m + 1) (matrixLinearDef_780 p K r m ρ) (monomial (coeffProdDef d) 1) *
        ∏ j : Fin (m + 1), w.coeff j ^ d (Sum.inr j) := by
  rw [mvpolyPolyDef_276, aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fintype.prod_sum_type, ev, aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp [coeffProdDef]

theorem witt_subspace_eq_lem_1150 (d : WittSubspaceStruct224 m →₀ ℕ) :
    deg_ne_lem p 1 (coeffProdDef d) = (Finsupp.weight (suppMvpolyPolyDef p m) d : ℝ) / (p : ℝ) ^ m := by
  rw [supp_sum_mem_lem_62 (fun _ => rfl), Finset.sum_subset (Finset.subset_univ _)
    (fun v _ core_arithmetic_eq_lem_15176 => by rw [Finsupp.notMem_support_iff.1 core_arithmetic_eq_lem_15176, Nat.cast_zero, zero_mul]),
    Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fintype.sum_sum_type]
  simp [coeffProdDef, suppMvpolyPolyDef, Finset.sum_div, mul_div_assoc]

theorem coeff_mem_of_prod_lem {Γ : ℝ} (hw : ∀ j ≤ m, w.coeff j ∈ IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) K 1 (Γ * p ^ j / p ^ m))
    (d : WittSubspaceStruct224 m →₀ ℕ) :
    ∏ j : Fin (m + 1), w.coeff j ^ d (Sum.inr j) ∈
      IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) K 1 (Γ * ((Finsupp.weight (wittMvpolyPolyDef_62 p m) d : ℝ) / (p : ℝ) ^ m)) := by
  refine witt_subspace_mem_lem_394 (le_of_eq ?_)
    (sum_prod_mem_lem_142 Finset.univ _ _ fun j _ => abs_mem_lem_232 (hw j (Nat.lt_succ_iff.1 j.2)) (d (Sum.inr j)))
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fintype.sum_sum_type]
  simp [wittMvpolyPolyDef_62, Finset.sum_div, Finset.mul_sum, mul_div_assoc]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

end sum_eq_lem_2612

section norm_sum_exists_of_diff_on_diff_lem
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m k : ℕ}
  {ρ : Fin 5 → MvPolynomial (CoreArithmeticNs2806 r) (WittVector p K)} {w : WittVector p (CoreArithmeticNs16 K (matrixLinearDef_134 r m))} {c' : WittVector p K}
  {j₀ : Fin 5}

theorem witt_subspace_mem_lem_626 {d : WittSubspaceStruct224 m →₀ ℕ} (h1 : 1 ≤ deg_ne_lem p 1 (coeffProdDef d)) (hk : deg_ne_lem p 1 (coeffProdDef d) ≤ k) :
    ev K (fun _ : Fin 5 => m + 1) (matrixLinearDef_780 p K r m ρ) (monomial (coeffProdDef d) 1) ∈ submoduleDef_232 p K r m k ρ := by
  refine Submodule.mem_map_of_mem (Submodule.mem_inf.2 ⟨fun a ha => ?_, fun a ha => ?_⟩)
  · rw [Finset.mem_singleton.1 (support_monomial_subset ha)]; exact h1
  · rw [Finset.mem_singleton.1 (support_monomial_subset ha)]; exact hk

theorem witt_prop_of_coeff_lem {Λ Γ D' : ℝ} (hΛ : 0 ≤ Λ) (hΓ : 0 ≤ Γ)
    (hw : ∀ j ≤ m, w.coeff j ∈ IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) K 1 (Γ * p ^ j / p ^ m)) (I : CombinatoricsGraphNs4 (primeDef_54 2 (m + 1)))
    (h1 : 1 ≤ deg_ne_lem p 1 I) (hID : deg_ne_lem p 1 I ≤ D') (hD' : D' ≤ k) {Q : CoreArithmeticNs16 K (matrixLinearDef_134 r m)}
    (hQ : Q ∈ IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) K 1 (Λ * (D' - deg_ne_lem p 1 I))) :
    Q * ev K (primeDef_54 2 (m + 1))
        (![0, WittVector.map C c' * matrixLinearDef_780 p K r m ρ j₀ * w] : ArtinGaloisNs1088 p (Fin 2) (CoreArithmeticNs16 K (matrixLinearDef_134 r m))) (monomial I 1) ∈
      submoduleDef_232 p K r m k ρ * IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) K 1 ((Λ + Γ) * D') := by
  have hrel := witt_subspace_prop_of_witt_lem_34 (K := K) (w := suppMvpolyPolyDef p m) 1 0 (add_zero 1)
    (fun _ j _ => by rw [one_mul]; exact Nat.cast_pow p j) (fun _ _ => by rw [zero_mul]; exact Nat.cast_zero) c' j₀
  have h_eq_hyp_4600 := witt_subspace_prop_of_witt_lem_34 (K := K) (w := wittMvpolyPolyDef_62 p m) 0 1 (zero_add 1)
    (fun _ _ _ => by rw [zero_mul]; exact Nat.cast_zero) (fun j _ => by rw [one_mul]; exact Nat.cast_pow p j) c' j₀
  rw [witt_eq_lem_148, (ev K (primeDef_54 2 (m + 1)) (wittMvpolyPolyDef_4 p K m c' j₀) (monomial I 1)).as_sum, map_sum, Finset.mul_sum]
  refine Submodule.sum_mem _ fun d hd => ?_
  have hm : monomial d ((ev K (primeDef_54 2 (m + 1)) (wittMvpolyPolyDef_4 p K m c' j₀) (monomial I 1)).coeff d) =
      (ev K (primeDef_54 2 (m + 1)) (wittMvpolyPolyDef_4 p K m c' j₀) (monomial I 1)).coeff d • monomial d (1 : K) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  have IsPolyCoeffNatDegLePred6 : deg_ne_lem p 1 (coeffProdDef d) = deg_ne_lem p 1 I := by rw [witt_subspace_eq_lem_1150, matrix_linear_eq_of_prime_lem_70 hrel I hd]
  have h_eq_hyp_6536 := coeff_mem_of_prod_lem hw d
  rw [matrix_linear_eq_of_prime_lem_70 h_eq_hyp_4600 I hd] at h_eq_hyp_6536
  rw [hm, map_smul, coeff_prop_of_prod_lem, mul_smul_comm,
    show Q * (ev K (fun _ : Fin 5 => m + 1) (matrixLinearDef_780 p K r m ρ) (monomial (coeffProdDef d) 1) *
        ∏ j : Fin (m + 1), w.coeff j ^ d (Sum.inr j)) =
      ev K (fun _ : Fin 5 => m + 1) (matrixLinearDef_780 p K r m ρ) (monomial (coeffProdDef d) 1) *
        ((∏ j : Fin (m + 1), w.coeff j ^ d (Sum.inr j)) * Q) by ring]
  refine Submodule.smul_mem _ _ (Submodule.mul_mem_mul (witt_subspace_mem_lem_626 (IsPolyCoeffNatDegLePred6 ▸ h1) (IsPolyCoeffNatDegLePred6 ▸ hID.trans hD'))
    (witt_subspace_mem_lem_394 ?_ (witt_subspace_mem_lem_190 h_eq_hyp_6536 hQ)))
  nlinarith [witt_subspace_le_lem_98 (p := p) (ω := (1 : Fin 2 → ℝ)) (fun _ => zero_le_one) I]

end norm_sum_exists_of_diff_on_diff_lem

end WittSubspaceNs572

open WittSubspaceNs572 in
theorem submodule_le_lem_30 : WittSubspaceNs572 := by
  intro p _ K _ r m k ρ j₀ c' P x w D' Λ Γ hP hD' hΛ hΓ hx hw
  rw [deriv_sum_eq_of_mvpoly_poly_lem_4 x _ P (subset_refl _), primeDef_86,
    ← Finset.sum_filter_add_sum_filter_not _ (fun I => deg_ne_lem p 1 I < 1), add_sub_cancel_left]
  refine Submodule.sum_mem _ fun I hI => ?_
  have h1 : 1 ≤ deg_ne_lem p 1 I := not_lt.1 (Finset.mem_filter.1 hI).2
  by_cases hID : deg_ne_lem p 1 I ≤ D'
  · exact witt_prop_of_coeff_lem hΛ hΓ hw I h1 hID hD'
      (witt_subspace_mem_of_coeff_lem_10 (fun _ => rfl) hΛ x (fun v => hx v.1.1 v.1.2 (Nat.lt_succ_iff.1 v.2)) (witt_subspace_mem_lem_516 I hP))
  · have witt_subspace_eq_zero_lem_174 : D p K I P = 0 := by
      refine MvPolynomial.support_eq_empty.1 (Finset.eq_empty_of_forall_notMem fun a ha => ?_)
      have h : deg_ne_lem p 1 a ≤ D' - deg_ne_lem p 1 I := witt_subspace_mem_lem_516 I hP ha
      rw [not_le] at hID
      linarith [witt_subspace_le_lem_98 (p := p) (ω := (1 : Fin 2 → ℝ)) (fun _ => zero_le_one) a]
    rw [witt_subspace_eq_zero_lem_174, map_zero, zero_mul]
    exact zero_mem _

end Arithmetic2.WittSubspaceNs82.WittSubspaceNs1056
