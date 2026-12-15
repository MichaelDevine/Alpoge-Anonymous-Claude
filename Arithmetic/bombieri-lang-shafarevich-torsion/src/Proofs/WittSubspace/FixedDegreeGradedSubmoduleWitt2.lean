import Proofs.WittSubspace.FixedDegreeDefsWittMvpoly2

noncomputable section
namespace Arithmetic2.FixedDegree
open MvPolynomial PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 Arithmetic2.V Arithmetic2.V.WittSubspaceNs66
open Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 (MatrixLinearNs166 wittMvpolyPolyDef_6 IsConvexMeasureLePred100)
open Arithmetic2.V.CombinatoricsGraphNs30 (wittSubmoduleWittDef_2 ArtinGaloisNs544)
open Fintype (card)

namespace WittSubspaceGradedNs

private def submoduleWittDef_2 (p : ℕ) (m : ℕ) (K : Type) [Field K] {S η : Type} [CommRing S]
    [Algebra K S] (w : η → WittVector p S) (n : ℤ) : Submodule K S :=
  wittSubmoduleWittDef_2 p K (m + 1) w ((n : ℝ) / p ^ m)

private def IsWittPrimeMonoLePred (p m D : ℕ) {κ : Type} (v : ConvexMeasureNs106 fun _ : κ => m + 1) : ℤ :=
  (p : ℤ) ^ v.1.2 * (D - 2 * v.1.2)

private theorem mono_le_of_witt_prime_lem_2 (val_fld_5846 : CombinatoricsGraphNs30.IsWittPrimeMonoMemPred) {p : ℕ} [Fact p.Prime] {m : ℕ} {K S η : Type}
    [Field K] [CharP K p] [CommRing S] [Algebra K S] (w : η → WittVector p S) :
    Monotone (submoduleWittDef_2 p m K w) ∧ (1 : S) ∈ submoduleWittDef_2 p m K w 0 ∧
      ∀ a b, submoduleWittDef_2 p m K w a * submoduleWittDef_2 p m K w b ≤ submoduleWittDef_2 p m K w (a + b) := by
  obtain ⟨hmono, h1, hmul, -⟩ := val_fld_5846 p K (m + 1) η S w
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  refine ⟨fun a b hab => hmono ?_, by simpa [submoduleWittDef_2] using h1, fun a b => ?_⟩
  · exact div_le_div_of_nonneg_right (by exact_mod_cast hab) hp.le
  · refine Submodule.mul_le.2 fun y hy z hz => ?_
    have := hmul _ _ y z hy hz
    simp only [submoduleWittDef_2, Int.cast_add] at this ⊢
    rwa [add_div]

private def MatrixLinearNs130 (p : ℕ) (m D : ℕ) (K : Type) [Field K] {S η κ : Type}
    [CommRing S] [Algebra K S] (w : η → WittVector p S) (γ : ℤ)
    (a : WittVector p (CoreArithmeticNs16 S fun _ : κ => m + 1)) : Prop :=
  ∀ j ≤ m, ∀ I, (a.coeff j).coeff I ∈
    submoduleWittDef_2 p m K w (Finsupp.weight (IsWittPrimeMonoLePred p m D) I - p ^ j * (γ - 2 * j))

section Graded
variable {p : ℕ} [Fact p.Prime] {m D : ℕ} {K S η κ : Type} [Field K] [CharP K p] [CommRing S]
  [Algebra K S] {w : η → WittVector p S}

private theorem MatrixLinearNs130.mono (val_fld_5846 : CombinatoricsGraphNs30.IsWittPrimeMonoMemPred) {γ γ' : ℤ} (h : γ' ≤ γ)
    {a : WittVector p (CoreArithmeticNs16 S fun _ : κ => m + 1)} (ha : MatrixLinearNs130 p m D K w γ a) :
    MatrixLinearNs130 p m D K w γ' a := by
  intro j hj I
  refine (mono_le_of_witt_prime_lem_2 val_fld_5846 w).1 ?_ (ha j hj I)
  have : (0 : ℤ) ≤ (p : ℤ) ^ j := pow_nonneg (Int.natCast_nonneg p) j
  nlinarith

omit [CharP K p] in
private theorem witt_prime_mono_le_lem (γ : ℤ) :
    MatrixLinearNs130 p m D K w γ (0 : WittVector p (CoreArithmeticNs16 S fun _ : κ => m + 1)) := by
  intro j _ I
  simp

private theorem submodule_prime_coeff_eq_lem (val_fld_5846 : CombinatoricsGraphNs30.IsWittPrimeMonoMemPred) :
    MatrixLinearNs130 p m D K w 0 (1 : WittVector p (CoreArithmeticNs16 S fun _ : κ => m + 1)) := by
  classical
  intro j _ I
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [WittVector.one_coeff_zero, coeff_one]
    split_ifs with hI
    · subst hI
      simpa [submoduleWittDef_2] using (val_fld_5846 p K (m + 1) η S w).2.1
    · exact Submodule.zero_mem _
  · simp [WittVector.one_coeff_eq_of_pos _ _ j hj]

private theorem witt_eq_of_coeff_lem_2 (val_fld_5846 : CombinatoricsGraphNs30.IsWittPrimeMonoMemPred) {e : ℕ} {s : WittVector p S}
    (hs : ArtinGaloisNs544 p K (m + 1) w (e : ℝ) s) :
    MatrixLinearNs130 p m D K w (-(e : ℤ)) (WittVector.map (C : S →+* CoreArithmeticNs16 S fun _ : κ => m + 1) s) := by
  classical
  intro j hj I
  rw [WittVector.map_coeff, coeff_C]
  split_ifs with hI
  · subst hI
    refine (SetLike.le_def.1 ((val_fld_5846 p K (m + 1) η S w).1 ?_)) (hs j (Nat.lt_succ_of_le hj))
    have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
    have matrix_linear_eq_lem_7668 : (0 : ℝ) < (p : ℝ) ^ m := pow_pos hp m
    simp only [map_zero, zero_sub, Int.cast_neg, Int.cast_mul, Int.cast_pow, Int.cast_natCast,
      Int.cast_sub, Int.cast_ofNat]
    have e1 : (e : ℝ) * p ^ (j + 1) / p ^ (m + 1) = e * p ^ j / p ^ m := by
      rw [pow_succ, pow_succ]
      field_simp
    rw [e1]
    refine div_le_div_of_nonneg_right ?_ matrix_linear_eq_lem_7668.le
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have : (0 : ℝ) ≤ (p : ℝ) ^ j := pow_nonneg hp.le j
    nlinarith
  · exact Submodule.zero_mem _

private theorem witt_subspace_eq_lem_2466 (val_fld_5846 : CombinatoricsGraphNs30.IsWittPrimeMonoMemPred) (a : κ) :
    MatrixLinearNs130 p m D K w (D : ℤ) (threeSiteGhzOrWittVar p (fun _ : κ => m + 1) S a) := by
  classical
  intro j hj I
  simp only [threeSiteGhzOrWittVar, WittVector.coeff_mk, Nat.lt_succ_of_le hj, dite_true, X, coeff_monomial]
  split_ifs with hI
  · subst hI
    have hw : ∀ v : ConvexMeasureNs106 fun _ : κ => m + 1,
        Finsupp.weight (IsWittPrimeMonoLePred p m D) (Finsupp.single v 1) = IsWittPrimeMonoLePred p m D v := fun v => by
      simp [Finsupp.weight_apply]
    erw [hw]
    simp only [IsWittPrimeMonoLePred, sub_self]
    simpa [submoduleWittDef_2] using (val_fld_5846 p K (m + 1) η S w).2.1
  · exact Submodule.zero_mem _
end Graded

section ComplexAnalyticNs64
variable (val_fld_5846 : CombinatoricsGraphNs30.IsWittPrimeMonoMemPred) (hSub : CoreArithmeticNs160) {p : ℕ} [Fact p.Prime] {m D : ℕ}
  {K S η κ : Type} [Field K] [CharP K p] [CommRing S] [Algebra K S] {w : η → WittVector p S}
include val_fld_5846 hSub

private theorem witt_eq_lem_90 :
    (∀ γ (a b : WittVector p (CoreArithmeticNs16 S fun _ : κ => m + 1)), MatrixLinearNs130 p m D K w γ a →
      MatrixLinearNs130 p m D K w γ b → MatrixLinearNs130 p m D K w γ (a + b)) ∧
    ∀ γ γ' (a b : WittVector p (CoreArithmeticNs16 S fun _ : κ => m + 1)), MatrixLinearNs130 p m D K w γ a →
      MatrixLinearNs130 p m D K w γ' b → MatrixLinearNs130 p m D K w (γ + γ') (a * b) := by
  obtain ⟨hmono, h1, hmul⟩ := mono_le_of_witt_prime_lem_2 (p := p) (m := m) (K := K) val_fld_5846 w
  obtain ⟨matrix_linear_le_lem_250, mvpoly_poly_tot_deg_le_lem_206, -⟩ := hSub p m K S κ (submoduleWittDef_2 p m K w) (IsWittPrimeMonoLePred p m D) hmono h1 hmul
  exact ⟨fun γ a b ha hb => (matrix_linear_le_lem_250 γ a b ha hb).1, mvpoly_poly_tot_deg_le_lem_206⟩

private theorem sum_mem_of_witt_lem_10 {α : Type} (γ : ℤ) (f : α → WittVector p (CoreArithmeticNs16 S fun _ : κ => m + 1))
    (s : Finset α) (hf : ∀ i ∈ s, MatrixLinearNs130 p m D K w γ (f i)) :
    MatrixLinearNs130 p m D K w γ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using witt_prime_mono_le_lem (p := p) (m := m) (D := D) (K := K) (w := w) (κ := κ) γ
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (witt_eq_lem_90 val_fld_5846 hSub).1 _ _ _ (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem witt_subspace_eq_lem_1228 (a : κ) (n : ℕ) :
    MatrixLinearNs130 p m D K w ((D : ℤ) * n) (threeSiteGhzOrWittVar p (fun _ : κ => m + 1) S a ^ n) := by
  induction n with
  | zero => simpa using submodule_prime_coeff_eq_lem (p := p) (m := m) (D := D) (K := K) (w := w) (κ := κ) val_fld_5846
  | succ n ih =>
    rw [pow_succ]
    refine MatrixLinearNs130.mono val_fld_5846 (le_of_eq ?_)
      ((witt_eq_lem_90 val_fld_5846 hSub).2 _ _ _ _ ih (witt_subspace_eq_lem_2466 (D := D) (K := K) (w := w) val_fld_5846 a))
    push_cast
    ring

private theorem sum_prod_mem_lem_168 (e : κ →₀ ℕ) (s : Finset κ) :
    MatrixLinearNs130 p m D K w ((D : ℤ) * ((∑ i ∈ s, e i : ℕ) : ℤ))
      (∏ i ∈ s, threeSiteGhzOrWittVar p (fun _ : κ => m + 1) S i ^ e i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using submodule_prime_coeff_eq_lem (p := p) (m := m) (D := D) (K := K) (w := w) (κ := κ) val_fld_5846
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    refine MatrixLinearNs130.mono val_fld_5846 (le_of_eq ?_)
      ((witt_eq_lem_90 val_fld_5846 hSub).2 _ _ _ _ (witt_subspace_eq_lem_1228 val_fld_5846 hSub a (e a)) ih)
    rw [Finset.sum_insert ha]
    push_cast
    ring

private theorem witt_eq_of_mvpoly_lem_52 [Finite κ] (f : MvPolynomial κ (WittVector p S))
    (hf : ∀ a, ArtinGaloisNs544 p K (m + 1) w ((D * a.degree : ℕ) : ℝ) (f.coeff a)) :
    MatrixLinearNs130 p m D K w 0 (eval₂Hom (WittVector.map C) (threeSiteGhzOrWittVar p (fun _ : κ => m + 1) S) f) := by
  classical
  cases nonempty_fintype κ
  rw [coe_eval₂Hom, eval₂_eq']
  refine sum_mem_of_witt_lem_10 val_fld_5846 hSub _ _ _ fun a _ => ?_
  refine MatrixLinearNs130.mono val_fld_5846 (le_of_eq ?_)
    ((witt_eq_lem_90 val_fld_5846 hSub).2 _ _ _ _ (witt_eq_of_coeff_lem_2 val_fld_5846 (hf a))
      (sum_prod_mem_lem_168 val_fld_5846 hSub a Finset.univ))
  rw [Finsupp.degree_eq_sum]
  push_cast
  ring
end ComplexAnalyticNs64

private theorem witt_subspace_prop_of_witt_mvpoly_lem_20 (val_fld_5846 : CombinatoricsGraphNs30.IsWittPrimeMonoMemPred) (hSub : CoreArithmeticNs160) {p : ℕ}
    [Fact p.Prime] {m c D : ℕ} {K S σ ν η : Type} [Field K] [CharP K p] [CommRing S] [Algebra K S]
    [Finite σ] [Finite ν] {w : η → WittVector p S} (x : ArtinGaloisNs1088 p (σ ⊕ ν) S)
    (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S)) (hx : ∀ l, ArtinGaloisNs544 p K (m + 1) w c (x l))
    (hg : ∀ l a, ArtinGaloisNs544 p K (m + 1) w ((D * a.degree : ℕ) : ℝ) ((g l).coeff a)) (l : σ ⊕ ν) :
    MatrixLinearNs130 p m D K w (-(c : ℤ)) (wittMvpolyDef_2 p m x g l) := by
  have h := (witt_eq_lem_90 val_fld_5846 hSub).1 _ _ _ (witt_eq_of_coeff_lem_2 (D := D) val_fld_5846 (hx l))
    (MatrixLinearNs130.mono val_fld_5846 (by omega) (witt_eq_of_mvpoly_lem_52 val_fld_5846 hSub (g l) (hg l)))
  exact h

private theorem witt_subspace_le_lem_348 {p m D : ℕ} {κ : Type} (I : CombinatoricsGraphNs4 fun _ : κ => m + 1) :
    Finsupp.weight (IsWittPrimeMonoLePred p m D) I ≤
      (D : ℤ) * ((Finsupp.weight (fun v : ConvexMeasureNs106 fun _ : κ => m + 1 => p ^ v.1.2) I : ℕ) : ℤ) := by
  simp only [Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, Finset.mul_sum, smul_eq_mul,
    nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow, IsWittPrimeMonoLePred]
  refine Finset.sum_le_sum fun v _ => ?_
  have h0 : (0 : ℤ) ≤ (p : ℤ) ^ v.1.2 := pow_nonneg (Int.natCast_nonneg p) _
  have h1 : (0 : ℤ) ≤ (I v : ℤ) := Int.natCast_nonneg _
  have h2 : (0 : ℤ) ≤ (v.1.2 : ℤ) := Int.natCast_nonneg _
  nlinarith [mul_nonneg h0 h1, mul_nonneg (mul_nonneg h0 h1) h2]

private theorem witt_subspace_le_lem_1124 {p m : ℕ} {ι : Type} (c : ℕ) (I : CombinatoricsGraphNs4 fun _ : ι => m + 1) :
    -((c + 2 * m : ℕ) : ℤ) * Finsupp.weight (fun v : ConvexMeasureNs106 fun _ : ι => m + 1 => (p : ℤ) ^ v.1.2) I ≤
      Finsupp.weight (fun v : ConvexMeasureNs106 fun _ : ι => m + 1 =>
        (p : ℤ) ^ v.1.2 * ((fun _ : ι => -(c : ℤ)) v.1.1 - 2 * v.1.2)) I := by
  simp only [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, nsmul_eq_mul]
  refine Finset.sum_le_sum fun v _ => ?_
  have hj : v.1.2 < m + 1 := v.2
  have h0 : (0 : ℤ) ≤ (p : ℤ) ^ v.1.2 := pow_nonneg (Int.natCast_nonneg p) _
  have h1 : (0 : ℤ) ≤ (I v : ℤ) := Int.natCast_nonneg _
  have h2 : ((v.1.2 : ℕ) : ℤ) ≤ m := by exact_mod_cast Nat.lt_succ_iff.mp hj
  push_cast
  nlinarith [mul_nonneg h0 h1, mul_le_mul_of_nonneg_left h2 (mul_nonneg h0 h1)]

private theorem witt_subspace_le_of_prime_lem_24 {p : ℕ} [Fact p.Prime] {m k : ℕ} {ι : Type}
    (I : CombinatoricsGraphNs4 fun _ : ι => m + 1) (h : deg_ne_lem p 1 I ≤ k) :
    Finsupp.weight (fun v : ConvexMeasureNs106 fun _ : ι => m + 1 => (p : ℤ) ^ v.1.2) I ≤ k * p ^ m := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have matrix_linear_eq_lem_7668 : (0 : ℝ) < (p : ℝ) ^ m := pow_pos hp m
  have e : (Finsupp.weight (fun v : ConvexMeasureNs106 fun _ : ι => m + 1 => (p : ℤ) ^ v.1.2) I : ℝ) =
      deg_ne_lem p 1 I * p ^ m := by
    simp only [deg_ne_lem, val_iff_lem_160, Finsupp.weight_apply, Finsupp.sum, Int.cast_sum, Finset.sum_mul,
      Int.cast_mul, Int.cast_natCast, Int.cast_pow, nsmul_eq_mul, Pi.one_apply, one_mul]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [pow_succ, pow_succ]
    field_simp
  have : (Finsupp.weight (fun v : ConvexMeasureNs106 fun _ : ι => m + 1 => (p : ℤ) ^ v.1.2) I : ℝ) ≤
      (k : ℝ) * p ^ m := by
    rw [e]
    exact mul_le_mul_of_nonneg_right h matrix_linear_eq_lem_7668.le
  exact_mod_cast this

private theorem witt_subspace_le_lem_224 {p : ℕ} {m Γ : ℕ} {κ : Type} (hΓ : 2 * m + 2 ≤ Γ)
    (I : CombinatoricsGraphNs4 fun _ : κ => m + 1) :
    2 * Finsupp.weight (fun v : ConvexMeasureNs106 fun _ : κ => m + 1 => p ^ v.1.2) I ≤ index p m Γ I := by
  rw [index, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ => ?_
  have hj : v.1.2 < m + 1 := v.2
  simp only [smul_eq_mul]
  have : 2 ≤ Γ - 2 * v.1.2 := by omega
  calc 2 * (I v * p ^ v.1.2) = I v * (p ^ v.1.2 * 2) := by ring
    _ ≤ I v * (p ^ v.1.2 * (Γ - 2 * v.1.2)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ this)

private theorem matrix_linear_le_lem_770 {c k m : ℕ} (hm : 2 * m ≤ k) :
    ((c + k + 2) ^ 4 + (c + 2 * m)) * k ≤ (c + k + 2) ^ 5 := by
  set s := c + k + 2 with hs
  have h1 : c + 2 * m ≤ s := by omega
  have h2 : k + 2 ≤ s := by omega
  have h3 : 1 ≤ s := by omega
  have h4 : s ^ 2 ≤ s ^ 4 := Nat.pow_le_pow_right h3 (by norm_num)
  calc (s ^ 4 + (c + 2 * m)) * k ≤ s ^ 4 * k + s * s := by
        rw [add_mul]
        exact Nat.add_le_add_left (Nat.mul_le_mul h1 (by omega)) _
    _ ≤ s ^ 4 * k + 2 * s ^ 4 := by nlinarith
    _ = s ^ 4 * (k + 2) := by ring
    _ ≤ s ^ 4 * s := Nat.mul_le_mul_left _ h2
    _ = s ^ 5 := by ring

end WittSubspaceGradedNs

open WittSubspaceGradedNs in
theorem witt_subspace_eq_lem_770 : WittSubspaceGradedNs := by
  intro val_fld_5846 hSub p _ m Γ c k T K S σ ν η _ _ _ _ _ _ _ _ ρ x g w B I hΓ hk hT hx hg hB hI
  classical
  obtain ⟨hmono, h1, hmul⟩ := mono_le_of_witt_prime_lem_2 (p := p) (m := m) (K := K) val_fld_5846 w
  obtain ⟨-, -, h_step_hyp_18768⟩ := hSub p m K S (σ ⊕ ν) (submoduleWittDef_2 p m K w)
    (IsWittPrimeMonoLePred p m ((c + k + 2) ^ 4)) hmono h1 hmul
  have matrix_linear_exists_lem_288 := fun l => witt_subspace_prop_of_witt_mvpoly_lem_20 val_fld_5846 hSub x g hx (fun l a => (hg l).2.1 a) l
  have hm := h_step_hyp_18768 (σ ⊕ ν) (fun _ => -(c : ℤ)) _ matrix_linear_exists_lem_288
  have h_step_hyp_44304 : Finsupp.weight (fun v : ConvexMeasureNs106 fun _ : σ ⊕ ν => m + 1 => p ^ v.1.2) I ≤ k * p ^ m := by
    have := (witt_subspace_le_lem_224 (p := p) hΓ I).trans (hI.trans hT)
    rw [mul_assoc] at this
    omega
  have h_step_hyp_9996 : Finsupp.weight (IsWittPrimeMonoLePred p m ((c + k + 2) ^ 4)) I ≤
      (((c + k + 2) ^ 4 : ℕ) : ℤ) * ((k * p ^ m : ℕ) : ℤ) :=
    (witt_subspace_le_lem_348 I).trans (mul_le_mul_of_nonneg_left (by exact_mod_cast h_step_hyp_44304) (by positivity))
  have artin_galois_eq_lem_8704 : 2 * m ≤ k := by omega
  have hbound : ((((c + k + 2) ^ 4 + (c + 2 * m)) * k * p ^ m : ℕ) : ℤ) ≤
      (((c + k + 2) ^ 5 * p ^ m : ℕ) : ℤ) := by
    exact_mod_cast Nat.mul_le_mul_right _ (matrix_linear_le_lem_770 artin_galois_eq_lem_8704)
  have hfin : submoduleWittDef_2 p m K w (((c + k + 2) ^ 5 * p ^ m : ℕ) : ℤ) =
      wittSubmoduleWittDef_2 p K (m + 1) w (((c + k + 2) ^ 5 : ℕ) : ℝ) := by
    have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
    simp only [submoduleWittDef_2]
    congr 1
    push_cast
    field_simp
  rw [B.as_sum, map_sum, coeff_sum]
  refine Submodule.sum_mem _ fun I' hI' => ?_
  rw [show monomial I' (B.coeff I') = B.coeff I' • monomial I' (1 : K) by
    rw [smul_monomial, smul_eq_mul, mul_one], map_smul, coeff_smul]
  refine Submodule.smul_mem _ _ ?_
  rw [← hfin]
  refine hmono ?_ (hm I' I)
  have h_eq_hyp_5082 := witt_subspace_le_of_prime_lem_24 (p := p) (m := m) (k := k) I' (hB hI')
  have hn := witt_subspace_le_lem_1124 (p := p) c I'
  have hA : (0 : ℤ) ≤ ((c + 2 * m : ℕ) : ℤ) := Int.natCast_nonneg _
  have hB' := mul_le_mul_of_nonneg_left h_eq_hyp_5082 hA
  push_cast at hbound h_step_hyp_9996 hB' hn ⊢
  nlinarith

end Arithmetic2.FixedDegree
