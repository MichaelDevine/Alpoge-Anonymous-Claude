import Proofs.WittSubspace.EffectiveFormWittSubspaceNs56
import Proofs.WittSubspace.DCarryWittMvpolyPoly

noncomputable section
namespace Arithmetic2.CurveReduction.EffectiveForm
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial
open Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 (MatrixLinearNs166)

section Clear
variable {R : Type} [CommRing R]

private def clear (n : ℕ) (d : R) : Polynomial R →ₗ[R] R where
  toFun f := Polynomial.eval d (Polynomial.reflect n f)
  map_add' f g := by rw [Polynomial.reflect_add, Polynomial.eval_add]
  map_smul' a f := by
    rw [Polynomial.smul_eq_C_mul, Polynomial.reflect_C_mul, Polynomial.eval_mul, Polynomial.eval_C]
    rfl

private theorem poly_eq_lem_320 (n : ℕ) (d a : R) (f : Polynomial R) :
    clear n d (Polynomial.C a * f) = a * clear n d f := by
  rw [← Polynomial.smul_eq_C_mul, map_smul, smul_eq_mul]

private theorem poly_eq_zero_of_nat_deg_lem_2 [IsDomain R] {n : ℕ} {d : R} (hd : d ≠ 0) (h : Polynomial R)
    (hn : (h * (Polynomial.X * Polynomial.C d - 1)).natDegree ≤ n) :
    clear n d (h * (Polynomial.X * Polynomial.C d - 1)) = 0 := by
  rcases eq_or_ne h 0 with rfl | h0
  · simp
  have e : (Polynomial.X * Polynomial.C d - 1 : Polynomial R) =
      Polynomial.C d * Polynomial.X ^ 1 + Polynomial.C (-1) * Polynomial.X ^ 0 := by
    simp only [map_neg, map_one]
    ring
  have h1 : (Polynomial.X * Polynomial.C d - 1 : Polynomial R).natDegree = 1 := by
    rw [e, pow_one, pow_zero, mul_one]
    exact Polynomial.natDegree_linear hd
  have coeff_ne_zero_of_val_lem : (Polynomial.X * Polynomial.C d - 1 : Polynomial R) ≠ 0 := fun h2 => by
    rw [h2, Polynomial.natDegree_zero] at h1
    exact zero_ne_one h1
  rw [Polynomial.natDegree_mul h0 coeff_ne_zero_of_val_lem, h1] at hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  change Polynomial.eval d (Polynomial.reflect (m + 1) _) = 0
  rw [Polynomial.reflect_mul _ _ (by omega : h.natDegree ≤ m) h1.le, Polynomial.eval_mul, e, Polynomial.reflect_add,
    Polynomial.reflect_C_mul_X_pow, Polynomial.reflect_C_mul_X_pow, Polynomial.revAt_le le_rfl,
    Polynomial.revAt_le zero_le_one]
  simp

private theorem witt_subspace_eq_of_prime_lem_142 (p : ℕ) [Fact p.Prime] (g a : R) :
    eval₂Hom (Int.castRingHom R) ![g, g * a] (D.wittMvpolyPolyDef_12 p) =
      g ^ p * eval₂Hom (Int.castRingHom R) ![1, a] (D.wittMvpolyPolyDef_12 p) := by
  have key : ∀ u v : MvPolynomial (Fin 2) ℤ,
      (p : MvPolynomial (Fin 2) ℤ) * eval₂Hom (Int.castRingHom _) ![u, v] (D.wittMvpolyPolyDef_12 p) =
        u ^ p + v ^ p - (u + v) ^ p := fun u v => by
    simpa using congrArg (eval₂Hom (Int.castRingHom (MvPolynomial (Fin 2) ℤ)) ![u, v]) (D.mvpoly_poly_eq_lem_1162 p)
  have h : eval₂Hom (Int.castRingHom (MvPolynomial (Fin 2) ℤ)) ![X 0, X 0 * X 1] (D.wittMvpolyPolyDef_12 p) =
      X 0 ^ p * eval₂Hom (Int.castRingHom _) ![1, X 1] (D.wittMvpolyPolyDef_12 p) := by
    refine mul_left_cancel₀ (D.witt_mvpoly_poly_ne_zero_lem_4 p _) ?_
    rw [key, mul_left_comm, key, ← mul_one_add, mul_pow, mul_pow]
    ring
  have h' := congrArg (eval₂Hom (Int.castRingHom R) ![g, a]) h
  rw [map_mul, D.witt_subspace_eq_of_mvpoly_poly_lem_300, D.witt_subspace_eq_of_mvpoly_poly_lem_300] at h'
  simpa using h'
end Clear

section Degrees
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {α : Type} {dep : α → ℕ} {ω : α → ℝ} {γ γ' : ℝ}

private theorem matrix_linear_le_lem_1172 (h : γ ≤ γ') : IsSubmoduleAbsLePred p dep K ω γ ≤ IsSubmoduleAbsLePred p dep K ω γ' :=
  fun _ hQ => supp_iff_lem_50.2 fun a ha => (supp_iff_lem_50.1 hQ a ha).trans h

private theorem witt_subspace_le_lem_880 : IsSubmoduleAbsLePred p dep K ω γ * IsSubmoduleAbsLePred p dep K ω γ' ≤ IsSubmoduleAbsLePred p dep K ω (γ + γ') :=
  Submodule.mul_le.2 fun _ h _ h' => witt_subspace_mem_lem_190 h h'

private theorem witt_subspace_mem_lem_580 : (1 : CoreArithmeticNs16 K dep) ∈ IsSubmoduleAbsLePred p dep K ω 0 := by
  simpa using abs_mem_lem_232 (Q := 0) (Submodule.zero_mem (IsSubmoduleAbsLePred p dep K ω 0)) 0

omit [Fact p.Prime] in
private theorem prime_le_lem_106 (ω : α → ℝ) (v : ConvexMeasureNs106 dep) : deg_ne_lem p ω (Finsupp.single v 1) = ω v.1.1 * val_iff_lem_160 p v := by
  simp [deg_ne_lem, Finsupp.weight_single]

private theorem submodule_prime_supp_mem_lem (v : ConvexMeasureNs106 dep) : (X v : CoreArithmeticNs16 K dep) ∈ submoduleAbsDef_16 p dep K 1 (val_iff_lem_160 p v) :=
  supp_iff_lem_32.2 fun a ha => by
    unfold X at ha
    rw [Finset.mem_singleton.1 (support_monomial_subset ha), prime_le_lem_106, Pi.one_apply, one_mul]
end Degrees

namespace WittSubspaceNs56
variable {ι κ : Type} [Fintype ι] [Fintype κ] {c p : ℕ} [Fact p.Prime] (S : WittSubspaceNs56 ι κ c p) (K : Type) [Field K]

private def polySubmoduleCoeffDef : Submodule K (MatrixLinearNs166 K 2 ι) :=
  Submodule.span K (Set.range fun i => (wittMvpolyPolyDef_30 p K (S.ρ i)).coeff 0)

private def WittSubspaceNs8 (F : Polynomial (Polynomial (MatrixLinearNs166 K 2 ι))) (m : CombinatoricsGraphNs4 fun _ : ι ⊕ Option κ => 2) : Prop :=
  F = 0 ∨ ∃ (e i : ℕ) (q : MatrixLinearNs166 K 2 ι) (w : ℝ),
    F = Polynomial.C (Polynomial.C q * Polynomial.X ^ i) * Polynomial.X ^ e ∧
    q ∈ S.polySubmoduleCoeffDef K ^ e * IsSubmoduleAbsLePred p _ K 1 w ∧
    deg_ne_lem p (Sum.elim (1 : ι → ℝ) fun o : Option κ => o.elim 0 fun _ => -(2 * 0 + c * 1)) m = w - c * e / p ∧
    deg_ne_lem p (Sum.elim (0 : ι → ℝ) fun o : Option κ => o.elim 1 fun _ => -(2 * 1 + c * 0)) m = (i - 2 * e) / p

private theorem witt_subspace_eq_lem_982 : S.WittSubspaceNs8 K 1 0 :=
  Or.inr ⟨0, 0, 1, 0, by simp, by rw [pow_zero, one_mul]; exact witt_subspace_mem_lem_580, by simp [deg_ne_lem], by simp [deg_ne_lem]⟩

private theorem WittSubspaceNs8.mul {F F' m m'} (h : S.WittSubspaceNs8 K F m) (h' : S.WittSubspaceNs8 K F' m') : S.WittSubspaceNs8 K (F * F') (m + m') := by
  rcases h with rfl | ⟨e, i, q, w, rfl, hq, h1, h2⟩
  · exact Or.inl (zero_mul _)
  rcases h' with rfl | ⟨e', i', q', w', rfl, hq', h_eq_hyp_8490, h2'⟩
  · exact Or.inl (mul_zero _)
  refine Or.inr ⟨e + e', i + i', q * q', w + w', ?_, ?_, ?_, ?_⟩
  · simp only [pow_add, map_mul]
    ring
  · have := Submodule.mul_mem_mul hq hq'
    rw [mul_mul_mul_comm, ← pow_add] at this
    exact mul_le_mul' le_rfl witt_subspace_le_lem_880 this
  · rw [witt_subspace_le_lem_1044, h1, h_eq_hyp_8490]
    push_cast
    ring
  · rw [witt_subspace_le_lem_1044, h2, h2']
    push_cast
    ring

private theorem witt_subspace_prop_lem_72 (v : ConvexMeasureNs106 fun _ : ι ⊕ Option κ => 2) :
    S.WittSubspaceNs8 K (ev K _ (S.wittTeichmullerDef K) (X v)) (Finsupp.single v 1) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hj : v.1.2 < 2 := v.2
  rw [ev, aeval_X]
  rcases hl : v.1.1 with l | _ | b
  · refine Or.inr ⟨0, 0, X ⟨(l, v.1.2), hj⟩, val_iff_lem_160 p v, ?_, ?_, ?_, ?_⟩
    · simp [wittTeichmullerDef, threeSiteGhzOrWittVar, WittVector.map_coeff, Nat.le_of_lt_succ hj]
    · rw [pow_zero, one_mul]
      exact supp_iff_lem_50.2 fun a ha => (supp_iff_lem_32.1 (submodule_prime_supp_mem_lem (dep := fun _ : ι => 2) ⟨(l, v.1.2), hj⟩) a ha).le
    · simp [prime_le_lem_106, hl]
    · simp [prime_le_lem_106, hl]
  · rcases hj' : v.1.2 with _ | _ | j
    · refine Or.inr ⟨0, 1, 1, 0, ?_, by rw [pow_zero, one_mul]; exact witt_subspace_mem_lem_580, ?_, ?_⟩
      · simp [wittTeichmullerDef, WittVector.teichmuller_coeff_zero]
      · simp [prime_le_lem_106, hl]
      · simp only [prime_le_lem_106, val_iff_lem_160, hl, hj']
        field_simp
        simp
    · refine Or.inl ?_
      simp only [wittTeichmullerDef]
      exact WittVector.teichmuller_coeff_pos _ _ _ (by omega)
    · omega
  · rcases hj' : v.1.2 with _ | _ | j
    · refine Or.inr ⟨1, 0, (wittMvpolyPolyDef_30 p K (S.ρ b)).coeff 0, 0, ?_, ?_, ?_, ?_⟩
      · simp only [wittTeichmullerDef, WittVector.teichmuller_coeff_zero, pow_zero, pow_one, mul_one]
        ring
      · rw [pow_one, ← mul_one ((wittMvpolyPolyDef_30 p K (S.ρ b)).coeff 0)]
        exact Submodule.mul_mem_mul (Submodule.subset_span ⟨b, rfl⟩) witt_subspace_mem_lem_580
      · simp only [prime_le_lem_106, val_iff_lem_160, hl, hj', Sum.elim_inr, Option.elim_some]
        push_cast
        field_simp
        ring
      · simp only [prime_le_lem_106, val_iff_lem_160, hl, hj', Sum.elim_inr, Option.elim_some]
        push_cast
        field_simp
        ring
    · refine Or.inl ?_
      simp only [wittTeichmullerDef]
      exact WittVector.teichmuller_coeff_pos _ _ _ (by omega)
    · omega

private theorem witt_subspace_prop_lem_914 (m : CombinatoricsGraphNs4 fun _ : ι ⊕ Option κ => 2) :
    S.WittSubspaceNs8 K (ev K _ (S.wittTeichmullerDef K) (monomial m 1)) m := by
  induction m using Finsupp.induction_linear with
  | zero => simpa using witt_subspace_eq_lem_982 S K
  | add f g hf hg =>
    rw [← mul_one (1 : K), ← monomial_mul_monomial, map_mul]
    exact hf.mul S K hg
  | single v k =>
    rw [← X_pow_eq_monomial, map_pow]
    induction k with
    | zero => simpa using witt_subspace_eq_lem_982 S K
    | succ k ih =>
      rw [pow_succ, Finsupp.single_add]
      exact ih.mul S K (witt_subspace_prop_lem_72 S K v)

private theorem matrix_linear_eq_lem_4510 [CharP K p] (facts : IsMvpolyPolyPrimeLePred46) (weight : IsWittSubspaceLePred98) {b : ℝ} {A : MatrixLinearNs166 K 2 ι}
    (hA : A ∈ IsSubmoduleAbsLePred p _ K 1 b) {j : ℕ} (hj : j < p) :
    ((ev K _ (S.wittTeichmullerDef K) (S.shift K A)).coeff j).natDegree ≤ 2 * p ∧
      clear (2 * p) ((wittMvpolyPolyDef_30 p K S.Δ).coeff 0) ((ev K _ (S.wittTeichmullerDef K) (S.shift K A)).coeff j) ∈
        S.polySubmoduleCoeffDef K ^ j * IsSubmoduleAbsLePred p _ K 1 (b + 3 * c) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have hΔ := ((facts p K ι S.Δ).1 c 1 1 S.tot_deg_le_fld_10 zero_le_one fun _ => le_rfl).1
  have h₁ := weight ι κ c p S K 1 1 0 b zero_le_one le_rfl (fun _ => ⟨zero_le_one, le_rfl⟩) A hA
  have h₂ := weight ι κ c p S K 0 0 1 0 le_rfl zero_le_one (fun _ => ⟨le_rfl, le_rfl⟩) A
    (supp_iff_lem_50.2 fun a _ => by simp [deg_ne_lem, Finsupp.weight_apply])
  rw [← support_sum_monomial_coeff (S.shift K A), map_sum]
  refine Finset.sum_induction _ (fun F : Polynomial (Polynomial (MatrixLinearNs166 K 2 ι)) => (F.coeff j).natDegree ≤ 2 * p ∧
    clear (2 * p) ((wittMvpolyPolyDef_30 p K S.Δ).coeff 0) (F.coeff j) ∈ S.polySubmoduleCoeffDef K ^ j * IsSubmoduleAbsLePred p _ K 1 (b + 3 * c))
    (fun F F' h h' => ?_) (by simp) fun m hm => ?_
  · rw [Polynomial.coeff_add, map_add]
    exact ⟨(Polynomial.natDegree_add_le _ _).trans (max_le h.1 h'.1), add_mem h.2 h'.2⟩
  have hm₁ := supp_iff_lem_50.1 h₁ m hm
  have hm₂ := supp_iff_lem_50.1 h₂ m hm
  have h_step_hyp_18768 : monomial m ((S.shift K A).coeff m) = (S.shift K A).coeff m • monomial m 1 := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [h_step_hyp_18768, map_smul, Polynomial.coeff_smul, LinearMap.map_smul_of_tower]
  refine ⟨(Polynomial.natDegree_smul_le _ _).trans ?_, Submodule.smul_mem _ _ ?_⟩ <;>
    rcases witt_subspace_prop_lem_914 S K m with h | ⟨e, i, q, w, h, hq, h1, h2⟩ <;> rw [h]
  · simp
  · rw [Polynomial.coeff_C_mul_X_pow]
    split_ifs with h_le_hyp_13486
    · rw [h2, div_nonpos_iff] at hm₂
      have : (i : ℝ) ≤ 2 * e := by rcases hm₂ with h3 | h3 <;> linarith [h3.1, h3.2]
      have hi : i ≤ 2 * e := by exact_mod_cast this
      exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
    · simp
  · simp
  · rw [Polynomial.coeff_C_mul_X_pow]
    split_ifs with h_le_hyp_13486
    · subst h_le_hyp_13486
      rw [h2, div_nonpos_iff] at hm₂
      have : (i : ℝ) ≤ 2 * j := by rcases hm₂ with h3 | h3 <;> linarith [h3.1, h3.2]
      have hi : i ≤ 2 * j := by exact_mod_cast this
      change Polynomial.eval _ (Polynomial.reflect _ _) ∈ _
      rw [Polynomial.reflect_C_mul_X_pow, Polynomial.revAt_le (by omega), Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      have h4 := Submodule.mul_mem_mul hq (abs_mem_lem_232 hΔ (2 * p - i))
      rw [mul_assoc] at h4
      refine mul_le_mul' le_rfl (witt_subspace_le_lem_880.trans (matrix_linear_le_lem_1172 ?_)) h4
      have h5 : ((2 * p - i : ℕ) : ℝ) ≤ 2 * p := by exact_mod_cast Nat.sub_le _ _
      have core_arithmetic_eq_lem_23628 : ((2 * p - i : ℕ) : ℝ) * (c * 1 / p) ≤ 2 * c :=
        calc ((2 * p - i : ℕ) : ℝ) * (c * 1 / p) ≤ 2 * p * (c * 1 / p) := by gcongr
          _ = 2 * c := by field_simp
      have h7 : (c : ℝ) * j / p ≤ c := by
        rw [div_le_iff₀ hp]
        gcongr
      have h_dvd_hyp_98 : w - c * j / p ≤ b := h1 ▸ hm₁
      exact (add_le_add (sub_le_iff_le_add.1 h_dvd_hyp_98) core_arithmetic_eq_lem_23628).trans (by linarith only [h7])
    · simp

private theorem witt_subspace_le_lem_954 (e : ℕ) : S.polySubmoduleCoeffDef K ^ e ≤ (submoduleAbsDef_16 p (fun _ : κ => 2) K 1 (e / p)).map
    (ev K (fun _ : κ => 2) fun i => wittMvpolyPolyDef_30 p K (S.ρ i)).toLinearMap := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  induction e with
  | zero =>
    rw [pow_zero, Submodule.one_le]
    have h1 := supp_abs_exists_lem_4 (Q := 0) (Submodule.zero_mem (submoduleAbsDef_16 p (fun _ : κ => 2) K 1 (p : ℝ)⁻¹)) 0
    rw [pow_zero, ← div_eq_mul_inv] at h1
    exact ⟨1, h1, map_one (ev K (fun _ : κ => 2) fun i => wittMvpolyPolyDef_30 p K (S.ρ i))⟩
  | succ e ih =>
    have h1 : S.polySubmoduleCoeffDef K ≤ (submoduleAbsDef_16 p (fun _ : κ => 2) K 1 (1 / p)).map
        (ev K (fun _ : κ => 2) fun i => wittMvpolyPolyDef_30 p K (S.ρ i)).toLinearMap := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨i, rfl⟩
      have h2 := submodule_prime_supp_mem_lem (p := p) (K := K) (dep := fun _ : κ => 2) ⟨(i, 0), Nat.two_pos⟩
      have h3 : val_iff_lem_160 (dep := fun _ : κ => 2) p ⟨(i, 0), Nat.two_pos⟩ = 1 / p := by
        change (p : ℝ) ^ 1 / (p : ℝ) ^ 2 = 1 / p
        field_simp
      rw [h3] at h2
      exact ⟨_, h2, aeval_X _ _⟩
    rw [pow_succ]
    refine Submodule.mul_le.2 fun x hx y hy => ?_
    obtain ⟨x', hx', rfl⟩ := ih hx
    obtain ⟨y', hy', rfl⟩ := h1 hy
    have h4 := witt_subspace_mem_lem_150 hx' hy'
    rw [← add_div, ← Nat.cast_succ] at h4
    exact ⟨x' * y', h4, map_mul (ev K (fun _ : κ => 2) fun i => wittMvpolyPolyDef_30 p K (S.ρ i)) _ _⟩

private theorem witt_poly_eq_of_mvpoly_lem (f : MvPolynomial ι ℤ) : aeval (S.wittTeichmullerDef K) (rename Sum.inl f) =
    WittVector.map (Polynomial.C.comp Polynomial.C) (wittMvpolyPolyDef_30 p K f) := by
  unfold wittMvpolyPolyDef_30
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | mul_X f l hf =>
    simp only [map_mul, hf, rename_X, aeval_X]
    rfl

variable [CharP K p] (facts : IsMvpolyPolyPrimeLePred46)
include facts

private theorem witt_subspace_prop_lem_196 (i : κ) : ev K _ (S.wittTeichmullerDef K)
    ((wittMvpolyPolyDef_30 (ι := ι ⊕ Option κ) p K (X (.inr (some i)))).coeff 0) =
      Polynomial.X * Polynomial.C (Polynomial.C ((wittMvpolyPolyDef_30 p K (S.ρ i)).coeff 0)) := by
  rw [(facts p K _ _).2.2 _ _ 0 Nat.two_pos, aeval_X]
  simp only [wittTeichmullerDef, WittVector.teichmuller_coeff_zero]

private theorem witt_subspace_prop_of_mvpoly_poly_lem_342 (f : MvPolynomial ι ℤ) {j : ℕ} (hj : j < 2) : ev K _ (S.wittTeichmullerDef K)
    ((wittMvpolyPolyDef_30 (ι := ι ⊕ Option κ) p K (rename .inl f)).coeff j) =
      Polynomial.C (Polynomial.C ((wittMvpolyPolyDef_30 p K f).coeff j)) := by
  rw [(facts p K _ _).2.2 _ _ j hj, witt_poly_eq_of_mvpoly_lem, WittVector.map_coeff, RingHom.comp_apply]

private theorem poly_coeff_exists_lem_14 {H : MatrixLinearNs166 K 2 (ι ⊕ Option κ)} (hH : H ∈ S.IsIdealPrimeCoeffEqPred K) :
    ∃ a b, ev K _ (S.wittTeichmullerDef K) H = a * Polynomial.X ^ p +
      b * Polynomial.C (Polynomial.X * Polynomial.C ((wittMvpolyPolyDef_30 p K S.Δ).coeff 0) - 1) := by
  have core_arithmetic_eq_lem_15176 : ev K _ (S.wittTeichmullerDef K)
      ((wittMvpolyPolyDef_30 (ι := ι ⊕ Option κ) p K (X (.inr none) * rename .inl S.Δ - 1)).coeff 0) =
        Polynomial.C (Polynomial.X * Polynomial.C ((wittMvpolyPolyDef_30 p K S.Δ).coeff 0) - 1) := by
    rw [(facts p K _ _).2.2 _ _ 0 Nat.two_pos, map_sub, map_mul, map_one, aeval_X, witt_poly_eq_of_mvpoly_lem,
      ← WittVector.constantCoeff_apply, map_sub, map_mul, map_one]
    simp only [wittTeichmullerDef, WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero, WittVector.map_coeff,
      RingHom.comp_apply, Polynomial.C_sub, Polynomial.C_mul, Polynomial.C_1]
  have hle : Ideal.map (ev K (fun _ : ι ⊕ Option κ => 2) (S.wittTeichmullerDef K)).toRingHom (S.IsIdealPrimeCoeffEqPred K) ≤
      Ideal.span {Polynomial.X ^ p} ⊔
        Ideal.span {Polynomial.C (Polynomial.X * Polynomial.C ((wittMvpolyPolyDef_30 p K S.Δ).coeff 0) - 1)} := by
    rw [IsIdealPrimeCoeffEqPred, Ideal.map_sup, Ideal.map_pow, Ideal.map_span, Ideal.map_span, ← Ideal.span_singleton_pow]
    refine sup_le_sup (Ideal.pow_right_mono (Ideal.span_le.2 ?_) p) (Ideal.span_le.2 ?_)
    · rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      have h1 := Ideal.mul_mem_right (Polynomial.C (Polynomial.C ((wittMvpolyPolyDef_30 p K (S.ρ i)).coeff 0))) _
        (Ideal.mem_span_singleton_self Polynomial.X)
      rw [← witt_subspace_prop_lem_196 S K facts i] at h1
      exact h1
    · rintro _ ⟨_, rfl, rfl⟩
      exact Ideal.subset_span core_arithmetic_eq_lem_15176
  obtain ⟨u, hu, v, hv', h⟩ := Submodule.mem_sup.1 (hle (Ideal.mem_map_of_mem _ hH))
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 hu
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 hv'
  exact ⟨a, b, h.symm⟩

private theorem poly_coeff_sum_mem_lem_4 (weight : IsWittSubspaceLePred98) (h₀ : (wittMvpolyPolyDef_30 p K S.Δ).coeff 0 ≠ 0) {b b' : ℝ}
    {G B : MatrixLinearNs166 K 2 ι} (hG : G ∈ IsSubmoduleAbsLePred p _ K 1 b') (hB : B ∈ IsSubmoduleAbsLePred p _ K 1 b) {g : MatrixLinearNs166 K 2 (ι ⊕ Option κ)}
    (hg : S.shift K G - g ∈ S.IsIdealPrimeCoeffEqPred K) {γ : Polynomial (MatrixLinearNs166 K 2 ι)}
    (hγ : ev K _ (S.wittTeichmullerDef K) g = γ.map Polynomial.C) :
    S.norm_le_of_sum_lem K (G * B) = ∑ j ∈ Finset.range p, clear (2 * p) ((wittMvpolyPolyDef_30 p K S.Δ).coeff 0)
      ((γ.map Polynomial.C * ev K _ (S.wittTeichmullerDef K) (S.shift K B)).coeff j) := by
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := Finset.mem_range.1 hj
  obtain ⟨a, a', h⟩ := poly_coeff_exists_lem_14 S K facts (Ideal.mul_mem_right (S.shift K B) _ hg)
  rw [sub_mul, ← map_mul (S.shift K), map_sub, map_mul _ g, hγ] at h
  have hc := congrArg (fun F => Polynomial.coeff F j) h
  simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_mul_X_pow', if_neg (not_le.2 hj'),
    Polynomial.coeff_mul_C, zero_add] at hc
  have h1 := (matrix_linear_eq_lem_4510 S K facts weight (witt_subspace_mem_lem_190 hG hB) hj').1
  have h2 : ((γ.map Polynomial.C * ev K _ (S.wittTeichmullerDef K) (S.shift K B)).coeff j).natDegree ≤ 2 * p := by
    rw [Polynomial.coeff_mul]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun x hx => ?_
    have := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
    rw [Polynomial.coeff_map]
    exact (Polynomial.natDegree_C_mul_le _ _).trans (matrix_linear_eq_lem_4510 S K facts weight hB (by omega)).1
  have h3 := poly_eq_zero_of_nat_deg_lem_2 (n := 2 * p) h₀ (a'.coeff j)
    (by rw [← hc]; exact (Polynomial.natDegree_sub_le _ _).trans (max_le h1 h2))
  rw [← hc, map_sub] at h3
  exact sub_eq_zero.1 h3

private theorem submodule_abs_le_lem_52 (j : ℕ) : S.polySubmoduleCoeffDef K ^ j ≤ IsSubmoduleAbsLePred p _ K 1 (j * (c * 1 / p)) := by
  induction j with
  | zero =>
    rw [pow_zero, Submodule.one_le, Nat.cast_zero, zero_mul]
    exact witt_subspace_mem_lem_580
  | succ j ih =>
    have h1 : S.polySubmoduleCoeffDef K ≤ IsSubmoduleAbsLePred p _ K 1 (c * 1 / p) := Submodule.span_le.2 (by
      rintro _ ⟨i, rfl⟩
      exact ((facts p K ι (S.ρ i)).1 c 1 1 (S.tot_deg_le_fld_2 i) zero_le_one fun _ => le_rfl).1)
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact (mul_le_mul' ih h1).trans witt_subspace_le_lem_880
end WittSubspaceNs56

private theorem poly_coeff_sum_mem_lem_6 {R : Type} [CommRing R] (F : Polynomial R) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), (F - Polynomial.X * F).coeff j = F.coeff n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Polynomial.coeff_sub, Polynomial.coeff_X_mul]
    ring

open WittSubspaceNs56 in
theorem witt_subspace_le_lem_464 : IsDegEqPred := by
  intro facts weight relations primePrimeDef_18 _ ι κ _ _ c p _ S K _ _ _ h₀ b A hA
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).pos
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 hp1
  have hc : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have hb : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have h_step_hyp_34084 : ∀ {w : ℝ}, w = 1 → (submoduleAbsDef_16 p (fun _ : κ => 2) K 1 w).map
      (ev K (fun _ : κ => 2) fun i => wittMvpolyPolyDef_30 p K (S.ρ i)).toLinearMap ≤
        submoduleAbsDef_20 p K 2 (b + (9 * c + 2)) fun i => wittMvpolyPolyDef_30 p K (S.ρ i) := by
    rintro _ rfl
    refine Submodule.map_mono fun Q hQ => ⟨supp_iff_lem_72.2 fun a ha => (supp_iff_lem_32.1 hQ a ha).ge,
      supp_iff_lem_50.2 fun a ha => (supp_iff_lem_32.1 hQ a ha).le.trans ?_⟩
    push_cast
    linarith
  have IsConvexMeasureExistsPred82 := (witt_subspace_le_lem_954 S K p).trans (h_step_hyp_34084 (div_self hp.ne'))
  let 𝒯 := (primePrimeDef_18 ι κ c p S K).1.mk' _
  change A ∈ (submoduleDef_74 p K S.ρ (b + (9 * c + 2))).comap 𝒯
  refine (?_ : IsMvpolyPolySubmoduleExistsPred6 p K S.ρ b ≤ _) hA
  rw [IsMvpolyPolySubmoduleExistsPred6, ← Submodule.span_eq (IsSubmoduleAbsLePred p _ K 1 b), Submodule.span_mul_span, Submodule.span_le]
  rintro _ ⟨_, ⟨i, j, hj, rfl⟩, B, hB, rfl⟩
  change S.norm_le_of_sum_lem K (_ * B) ∈ submoduleDef_74 p K S.ρ (b + (9 * c + 2))
  have hG := (facts p K ι (S.ρ i)).1 c 1 1 (S.tot_deg_le_fld_2 i) zero_le_one fun _ => le_rfl
  have h0 : (wittMvpolyPolyDef_30 p K (S.ρ i)).coeff 0 ∈ S.polySubmoduleCoeffDef K := Submodule.subset_span ⟨i, rfl⟩
  have hrel := relations ι κ c p S K i j hj
  obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
  · rw [poly_coeff_sum_mem_lem_4 S K facts weight h₀ hG.1 hB hrel
      (γ := Polynomial.C ((wittMvpolyPolyDef_30 p K (S.ρ i)).coeff 0) * (1 - Polynomial.X)) (by
        rw [WittVector.add_coeff_zero, WittVector.teichmuller_coeff_zero, map_add, map_neg, witt_subspace_prop_lem_196 S K facts,
          witt_subspace_prop_of_mvpoly_poly_lem_342 S K facts _ hj]
        simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_C, Polynomial.map_one, Polynomial.map_X]
        ring)]
    have matrix_linear_mem_lem_122 := poly_coeff_sum_mem_lem_6 (ev K _ (S.wittTeichmullerDef K) (S.shift K B)) (p - 1)
    rw [Nat.sub_add_cancel hp1] at matrix_linear_mem_lem_122
    simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_C, Polynomial.map_one, Polynomial.map_X,
      mul_assoc, sub_mul, one_mul, Polynomial.coeff_C_mul, poly_eq_lem_320]
    rw [← Finset.mul_sum, ← map_sum (clear _ _), matrix_linear_mem_lem_122]
    have h1 := Submodule.mul_mem_mul h0 (matrix_linear_eq_lem_4510 S K facts weight hB (Nat.sub_lt hp1 one_pos)).2
    rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hp1] at h1
    refine mul_le_mul' IsConvexMeasureExistsPred82 (matrix_linear_le_lem_1172 ?_) h1
    push_cast
    linarith
  · have h1 : (wittMvpolyPolyDef_30 p K (S.ρ i)).coeff 1 ∈
        submoduleAbsDef_20 p K 2 (b + (9 * c + 2)) fun i => wittMvpolyPolyDef_30 p K (S.ρ i) :=
      h_step_hyp_34084 (w := val_iff_lem_160 (dep := fun _ : κ => 2) p ⟨(i, 1), hj⟩) (div_self (pow_pos hp 2).ne')
        ⟨X ⟨(i, 1), hj⟩, submodule_prime_supp_mem_lem _, aeval_X _ _⟩
    rw [poly_coeff_sum_mem_lem_4 S K facts weight h₀ hG.2 hB hrel
      (γ := Polynomial.C ((wittMvpolyPolyDef_30 p K (S.ρ i)).coeff 1) + Polynomial.C ((wittMvpolyPolyDef_30 p K (S.ρ i)).coeff 0 ^ p) *
        (eval₂Hom (Int.castRingHom (Polynomial ℤ)) ![1, -Polynomial.X] (D.wittMvpolyPolyDef_12 p)).map (Int.castRingHom _)) (by
        rw [D.coeff_eq_of_witt_prime_lem_2, WittVector.teichmuller_coeff_zero, WittVector.teichmuller_coeff_pos _ _ _ one_pos,
          add_zero, map_add, witt_subspace_prop_of_mvpoly_poly_lem_342 S K facts _ hj, Polynomial.map_add, Polynomial.map_C, Polynomial.map_mul,
          Polynomial.map_C, Polynomial.map_map, ← Polynomial.coe_mapRingHom, D.witt_subspace_eq_of_mvpoly_poly_lem_300]
        congr 1
        refine (D.witt_subspace_eq_of_mvpoly_poly_lem_300 (ev K (fun _ : ι ⊕ Option κ => 2) (S.wittTeichmullerDef K)).toRingHom _ _ _).trans ?_
        simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_neg, map_one, map_pow, Polynomial.coe_mapRingHom,
          Polynomial.map_X, Polynomial.map_neg, Polynomial.map_one]
        rw [witt_subspace_prop_lem_196 S K facts, witt_subspace_prop_of_mvpoly_poly_lem_342 S K facts _ Nat.two_pos, ← witt_subspace_eq_of_prime_lem_142, mul_neg, mul_comm Polynomial.X])]
    refine Submodule.sum_mem _ fun j hj' => ?_
    rw [Polynomial.coeff_mul, map_sum]
    refine Submodule.sum_mem _ fun x hx => ?_
    have hx' : x.2 < p := by
      have := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
      have := Finset.mem_range.1 hj'
      omega
    rw [Polynomial.coeff_map, poly_eq_lem_320]
    refine Submodule.mul_mem_mul ?_ ?_
    · rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_map, eq_intCast, mul_comm (_ ^ p),
        ← zsmul_eq_mul,
        Polynomial.coeff_C]
      refine add_mem ?_ (zsmul_mem (IsConvexMeasureExistsPred82 (Submodule.pow_mem_pow _ h0 p)) _)
      split_ifs
      exacts [h1, zero_mem _]
    · refine ((mul_le_mul' (submodule_abs_le_lem_52 S K facts _) le_rfl).trans (witt_subspace_le_lem_880.trans (matrix_linear_le_lem_1172 ?_)))
        (matrix_linear_eq_lem_4510 S K facts weight hB hx').2
      have h5 : (x.2 : ℝ) * (c * 1 / p) ≤ c :=
        calc (x.2 : ℝ) * (c * 1 / p) ≤ p * (c * 1 / p) := by gcongr
          _ = c := by field_simp
      push_cast
      linarith

end Arithmetic2.CurveReduction.EffectiveForm
