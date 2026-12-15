import Proofs.WittSubspace.CoreArithmeticNs1322Prime100Part2

section

open scoped BigOperators
noncomputable section
namespace Arithmetic2.WittSubspaceWeightNs10.CoreArithmeticNs1322
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {α β : Type}

omit [Fact p.Prime] in
theorem witt_subspace_eq_lem_1880 {ι : Type} (I : CombinatoricsGraphNs4 fun _ : ι => n) :
    deg_ne_lem p 1 I = primeDef_202 p I * (p : ℝ) / (p : ℝ) ^ n := by
  simp only [deg_ne_lem, primeDef_202, Finsupp.weight_apply, Finsupp.sum, val_iff_lem_160, Pi.one_apply, one_mul,
      Nat.cast_sum,
    Finset.sum_mul, Finset.sum_div, smul_eq_mul, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow]
  exact Finset.sum_congr rfl fun v _ => by rw [pow_succ]; ring

theorem witt_subspace_eq_zero_of_witt_mvpoly_lem (den : MvPolynomial α (WittVector p K))
    (num : β → MvPolynomial α (WittVector p K)) {I : CombinatoricsGraphNs4 fun _ : α ⊕ β => n}
    {v : ConvexMeasureNs106 fun _ : α ⊕ β => n}
    (core_arithmetic_eq_lem_15176 : v ∈ I.support) {a : α} (ha : v.1.1 = Sum.inl a) :
    ev K _ (sumDef_26 p K n den num) (monomial I 1) = 0 := by
  rw [ev, aeval_monomial, map_one, one_mul, Finsupp.prod]
  refine Finset.prod_eq_zero core_arithmetic_eq_lem_15176 ?_
  rw [ha]
  simp [sumDef_26, Finsupp.mem_support_iff.1 core_arithmetic_eq_lem_15176]

omit [Fact p.Prime] in
theorem witt_subspace_eq_lem_1186 (N : MatrixLinearNs166 K n α) :
    pull p K n (Sum.inl : α → α ⊕ β) N =
      rename (fun v : ConvexMeasureNs106 fun _ : α => n =>
          (⟨(Sum.inl v.1.1, v.1.2), v.2⟩ : ConvexMeasureNs106 fun _ : α ⊕ β => n)) N := by
  refine congrArg (fun f : MatrixLinearNs166 K n α →ₐ[K] MatrixLinearNs166 K n (α ⊕ β) => f N)
      (MvPolynomial.algHom_ext fun v => ?_)
  rw [pull, ideal_eq_lem_354]
  erw [rename_X]
  simp [threeSiteGhzOrWittVar, v.2]
  rfl

theorem witt_subspace_eq_zero_of_supp_lem_12 [Fintype α] [Fintype β] (N : MatrixLinearNs166 K n α) {J : CombinatoricsGraphNs4 fun _ : α ⊕ β => n}
    {v : ConvexMeasureNs106 fun _ : α ⊕ β => n}
    (core_arithmetic_eq_lem_15176 : v ∈ J.support) {l : β} (hl : v.1.1 = Sum.inr l) :
    D p K J (pull p K n Sum.inl N) = 0 := by
  classical
  let ω : α ⊕ β → ℝ := Sum.elim (fun _ => 0) fun _ => 1
  have hω : ∀ x, 0 ≤ ω x := by intro x; cases x <;> simp [ω]
  have h0 : pull p K n Sum.inl N ∈ IsSubmoduleAbsLePred p _ K ω 0 := by
    rw [witt_subspace_eq_lem_1186]
    refine supp_iff_lem_50.2 fun b hb => ?_
    have h_supp_mem_hyp_54 : ∀ u ∈ b.support, ω u.1.1 = 0 := by
      intro u hu
      obtain ⟨w, -, rfl⟩ := Finset.mem_image.1
          (vars_rename _ _ ((mem_vars_iff_mem_support u).2 ⟨b, hb, hu⟩))
      simp [ω]
    simp only [deg_ne_lem, Finsupp.weight_apply, Finsupp.sum]
    exact (Finset.sum_eq_zero fun u hu => by rw [h_supp_mem_hyp_54 u hu, zero_mul, smul_zero]).le
  have h1 := witt_subspace_mem_lem_516 J h0
  have hpos : 0 < deg_ne_lem p ω J := by
    simp only [deg_ne_lem, Finsupp.weight_apply, Finsupp.sum]
    refine Finset.sum_pos' (fun u _ => smul_nonneg (Nat.zero_le _)
        (mul_nonneg (hω _) (witt_subspace_le_lem_354 u).le))
      ⟨v, core_arithmetic_eq_lem_15176, ?_⟩
    rw [hl]
    exact smul_pos (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 core_arithmetic_eq_lem_15176)) (by simpa [ω] using witt_subspace_le_lem_354 v)
  rw [← MvPolynomial.support_eq_empty]
  by_contra coeff_ne_zero_of_val_lem
  obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.2 coeff_ne_zero_of_val_lem
  have := (supp_iff_lem_50.1 h1) a ha
  have := witt_subspace_le_lem_98 (p := p) hω a
  linarith

theorem witt_mvpoly_poly_eq_zero_lem {ι : Type} {dep : ι → ℕ} {I : CombinatoricsGraphNs4 dep} (hI : I ≠ 0) : D p K I 1 = 0 := by
  classical
  rw [coeff_eq_lem_280, map_one, coeff_one]
  exact ite_eq_right_iff.2 fun h => absurd h (Ne.symm hI)

theorem coeff_sum_mem_of_witt_mvpoly_lem [Fintype α] [Fintype β] (den : MvPolynomial α (WittVector p K))
    (num : β → MvPolynomial α (WittVector p K)) (t : ℕ) (A : MatrixLinearNs166 K n (α ⊕ β)) :
    norm_le_of_sum_lem p K n den num t A = ∑ I ∈ IsPrimePrimeLtPred6 p (fun _ : α ⊕ β => n) t, D p K I A *
      ((wittDef_72 p K n den).coeff 0 ^ (n * (p ^ (n - 1) * t - primeDef_202 p I)) *
        ev K _ (sumDef_26 p K n den num) (monomial I 1)) := by
  simp [norm_le_of_sum_lem, LinearMap.sum_apply, mul_assoc]

theorem witt_subspace_iff_lem_78 {ι : Type} [Finite ι] {t : ℝ} {I : CombinatoricsGraphNs4 fun _ : ι => n} :
    I ∈ IsPrimePrimeLtPred6 p (fun _ : ι => n) t ↔ deg_ne_lem p 1 I < t := by
  simp only [IsPrimePrimeLtPred6, primeDef_20, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  exact ⟨fun h => h.2, fun h => ⟨h.le, h⟩⟩

end

theorem supp_exists_lem_36 : IsWittMvpolyPolyEqPred12 := by
  intro p _ K _ _ n α β _ _ den num t N A
  classical
  rw [coeff_sum_mem_of_witt_mvpoly_lem, coeff_sum_mem_of_witt_mvpoly_lem, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  by_cases hI : ∃ v ∈ I.support, ∃ a, v.1.1 = Sum.inl a
  · obtain ⟨v, core_arithmetic_eq_lem_15176, a, ha⟩ := hI
    rw [witt_subspace_eq_zero_of_witt_mvpoly_lem den num core_arithmetic_eq_lem_15176 ha]
    simp
  simp only [not_exists, not_and] at hI
  have hD : D p K I (pull p K n Sum.inl N * A) = pull p K n Sum.inl N * D p K I A := by
    rw [sum_mem_lem_210, Finset.sum_eq_single (0, I)]
    · rw [witt_subspace_eq_lem_1384]
      rfl
    · intro q hq coeff_ne_zero_of_val_lem
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
      have polynomial_rings_eq_lem_774 : q.1 ≠ 0 := by
        intro h
        apply coeff_ne_zero_of_val_lem
        ext1
        · exact h
        · simpa [h] using hq
      obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := Finsupp.support_nonempty_iff.2 polynomial_rings_eq_lem_774
      have h_supp_mem_hyp_32 : v ∈ I.support := by
        rw [Finsupp.mem_support_iff] at core_arithmetic_eq_lem_15176 ⊢
        rw [← hq, Finsupp.add_apply]
        omega
      rcases h : v.1.1 with a | l
      · exact absurd h (hI v h_supp_mem_hyp_32 a)
      · rw [witt_subspace_eq_zero_of_supp_lem_12 N core_arithmetic_eq_lem_15176 h, zero_mul]
    · intro h
      exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (zero_add I)) h
  rw [hD]
  ring

theorem deg_eq_lem_8 : IsWittMvpolyPolyLtPred20 := by
  intro p _ K _ _ n α β _ _ den num t hn ht
  rw [coeff_sum_mem_of_witt_mvpoly_lem, Finset.sum_eq_single 0]
  · rw [witt_subspace_eq_lem_1384]
    simp only [Module.End.one_apply, primeDef_202, map_zero, Nat.sub_zero, ← one_def, map_one,
        mul_one,
      one_mul, coeffDef_64, wittDef_72]
    rw [← pow_mul]
    congr 1
    ring
  · intro I _ hI
    rw [witt_mvpoly_poly_eq_zero_lem hI, zero_mul]
  · intro h
    exact absurd (witt_subspace_iff_lem_78.2 (by simp [deg_ne_lem]; exact_mod_cast ht)) h

section degree
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}

theorem witt_subspace_mem_lem_422 {ι : Type} {ω : ι → ℝ} {γ γ' : ℝ} {Q : MatrixLinearNs166 K n ι}
    (h : Q ∈ IsSubmoduleAbsLePred p _ K ω γ)
    (hγ : γ ≤ γ') : Q ∈ IsSubmoduleAbsLePred p _ K ω γ' :=
  supp_iff_lem_50.2 fun a ha => (supp_iff_lem_50.1 h a ha).trans hγ

theorem mvpoly_poly_supp_eq_zero_lem_32 {ι : Type} {ω : ι → ℝ} {γ : ℝ} (hγ : 0 ≤ γ) :
    (1 : MatrixLinearNs166 K n ι) ∈ IsSubmoduleAbsLePred p _ K ω γ := by
  classical
  refine supp_iff_lem_50.2 fun a ha => ?_
  rw [MvPolynomial.mem_support_iff, coeff_one] at ha
  have h0 : a = 0 := by
    by_contra h
    exact ha (ite_eq_right_iff.2 fun h' => absurd h' (Ne.symm h))
  subst h0
  simpa [deg_ne_lem] using hγ

def wittSubspaceDef_984 {ι : Type} (τ : ι → ℝ) (u : ℝ) : WittJetPolynomials.FilteredRingGrading (MatrixLinearNs166 K n ι) where
  F x := (IsSubmoduleAbsLePred p _ K τ (x * u)).toAddSubgroup
  one := by
    show (1 : MatrixLinearNs166 K n ι) ∈ IsSubmoduleAbsLePred p _ K τ (((0 : ℤ) : ℝ) * u)
    rw [Int.cast_zero, zero_mul]
    exact mvpoly_poly_supp_eq_zero_lem_32 le_rfl
  mul := fun {x y a b} ha hb => by
    show a * b ∈ IsSubmoduleAbsLePred p _ K τ (((x + y : ℤ) : ℝ) * u)
    rw [Int.cast_add, add_mul]
    exact witt_subspace_mem_lem_190 ha hb

theorem witt_subspace_mem_of_coeff_lem_12 {ι κ : Type} {τ : ι → ℝ} (z : ArtinGaloisNs1088 p κ (MatrixLinearNs166 K n ι)) (a : ℝ)
    (hz : ∀ v : ConvexMeasureNs106 fun _ : κ => n, (z v.1.1).coeff v.1.2 ∈ IsSubmoduleAbsLePred p _ K τ (a * val_iff_lem_160 p v))
    (I : CombinatoricsGraphNs4 fun _ : κ => n) :
    ev K _ z (monomial I 1) ∈ IsSubmoduleAbsLePred p _ K τ (a * deg_ne_lem p 1 I) := by
  classical
  have key : ∀ s : Finset (ConvexMeasureNs106 fun _ : κ => n), (∏ v ∈ s, (z v.1.1).coeff v.1.2 ^ I v) ∈
      IsSubmoduleAbsLePred p _ K τ (∑ v ∈ s, (I v : ℝ) * (a * val_iff_lem_160 p v)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using mvpoly_poly_supp_eq_zero_lem_32 (p := p) (K := K) (n := n) (ω := τ) le_rfl
    | insert v s core_arithmetic_eq_lem_15176 ih =>
      rw [Finset.prod_insert core_arithmetic_eq_lem_15176, Finset.sum_insert core_arithmetic_eq_lem_15176]
      exact witt_subspace_mem_lem_190 (abs_mem_lem_232 (hz v) _) ih
  have e : a * deg_ne_lem p 1 I = ∑ v ∈ I.support, (I v : ℝ) * (a * val_iff_lem_160 p v) := by
    simp only [deg_ne_lem, Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, one_mul, nsmul_eq_mul,
        Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [e, ev, aeval_monomial, map_one, one_mul, Finsupp.prod]
  exact key _

theorem coeff_mem_of_witt_mvpoly_lem [CharP K p] {α β : Type} (hID : IsWittPrimeCoeffLtPred2)
    (h_step_hyp_34740 : MatrixLinearNs2308)
    (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) {c : ℕ}
    (hden : den.totalDegree ≤ c) (hnum : ∀ l, (num l).totalDegree ≤ c) {τ : α ⊕ β → ℝ} {t₀ : ℝ}
    (h0 : 0 ≤ t₀) (hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) (v : ConvexMeasureNs106 fun _ : α ⊕ β => n) :
    (sumDef_26 p K n den num v.1.1).coeff v.1.2 ∈ IsSubmoduleAbsLePred p _ K τ (t₀ * (n * c + 1) * val_iff_lem_160 p v) := by
  have core_arithmetic_eq_lem_15176 : v.1.2 < n := v.2
  rcases h : v.1.1 with a | l
  · simp [sumDef_26]
  have hR := h_step_hyp_34740 p K n α β den num c τ t₀ hden hnum h0 hτ
  let u : ℝ := t₀ * p / (p : ℝ) ^ n
  have hrel : WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_984 (p := p) (K := K) (n := n) τ u) ((c : ℤ) + 1) (n - 1)
      (rel p K n den num l) := by
    intro j hj
    have hb := (hR j (by omega)).2 l
    show _ ∈ IsSubmoduleAbsLePred p _ K τ (((((c : ℤ) + 1) * (p : ℤ) ^ j : ℤ) : ℝ) * u)
    have e : t₀ * (c + 1) * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) =
        ((((c : ℤ) + 1) * (p : ℤ) ^ j : ℤ) : ℝ) * u := by
      simp only [u]
      push_cast
      ring
    rwa [e] at hb
  have hinv : WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_984 (p := p) (K := K) (n := n) τ u) (((n : ℤ) - 1) * c) (n - 1)
      (-wittTeichmullerCoeffDef_6 n (wittDef_72 p K n (β := β) den)) := by
    intro j hj
    have hb := (hID p K n (α ⊕ β) τ (t₀ * c) (wittDef_72 p K n den) (fun j hj => (hR j hj).1) j
        (by omega)).2
    show _ ∈ IsSubmoduleAbsLePred p _ K τ (((((n : ℤ) - 1) * c * (p : ℤ) ^ j : ℤ) : ℝ) * u)
    have e : ((n : ℝ) - 1) * (t₀ * c) * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) =
        ((((n : ℤ) - 1) * c * (p : ℤ) ^ j : ℤ) : ℝ) * u := by
      simp only [u]
      push_cast
      ring
    rwa [e] at hb
  have hb := WittJetPolynomials.LinearRecurrenceNs54.mul hrel hinv v.1.2 (by omega)
  have e : (((((c : ℤ) + 1) + ((n : ℤ) - 1) * c) * (p : ℤ) ^ v.1.2 : ℤ) : ℝ) * u =
      t₀ * (n * c + 1) * val_iff_lem_160 p v := by
    simp only [u, val_iff_lem_160]
    push_cast
    ring
  change (rel p K n den num l * -wittTeichmullerCoeffDef_6 n (wittDef_72 p K n den)).coeff v.1.2 ∈ _
  exact e ▸ hb

end degree

theorem submodule_eq_lem_80 : IsWittSubspaceEqPred1240 := by
  intro hID h_step_hyp_34740 p _ K _ _ n α β _ _ den num c t hn hden hnum τ t₀ γ A h0 hτ hA
  classical
  rw [coeff_sum_mem_of_witt_mvpoly_lem]
  refine Submodule.sum_mem _ fun I hI => ?_
  have hd := witt_subspace_iff_lem_78.1 hI
  have hR := h_step_hyp_34740 p K n α β den num c τ t₀ hden hnum h0 hτ
  set L := primeDef_202 p I with hL
  set q : ℝ := (p : ℝ) / (p : ℝ) ^ n with hq
  have polynomial_rings_eq_lem_1442 : 0 < q := by
    have : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    positivity
  have h_eq_hyp_1520 : ((p ^ (n - 1) : ℕ) : ℝ) * q = 1 := by
    have : ((p ^ (n - 1) : ℕ) : ℝ) * p = (p : ℝ) ^ n := by
      rw [Nat.cast_pow, ← pow_succ, Nat.sub_add_cancel hn]
    rw [hq, ← mul_div_assoc, this, div_self
        (pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero))]
  have h_eq_hyp_5380 : (L : ℝ) * q = deg_ne_lem p 1 I := by
    rw [witt_subspace_eq_lem_1880, hq, mul_div_assoc]
  have h_le_hyp_12380 : L ≤ p ^ (n - 1) * t := by
    have h1 : (L : ℝ) * q < ((p ^ (n - 1) * t : ℕ) : ℝ) * q := by
      rw [h_eq_hyp_5380, Nat.cast_mul, mul_comm (((p ^ (n - 1) : ℕ) : ℝ)), mul_assoc, h_eq_hyp_1520, mul_one]
      exact hd
    exact_mod_cast (lt_of_mul_lt_mul_right h1 polynomial_rings_eq_lem_1442.le).le
  have h_ne_zero_hyp_1164 := abs_mem_lem_232 (hR 0 hn).1 (n * (p ^ (n - 1) * t - L))
  have h_eq_hyp_9752 := witt_subspace_mem_of_coeff_lem_12 (sumDef_26 p K n den num) (t₀ * (n * c + 1))
    (coeff_mem_of_witt_mvpoly_lem hID h_step_hyp_34740 den num hden hnum h0 hτ) I
  refine witt_subspace_mem_lem_422 (witt_subspace_mem_lem_190 (witt_subspace_mem_lem_516 I hA) (witt_subspace_mem_lem_190 h_ne_zero_hyp_1164 h_eq_hyp_9752)) ?_
  have he : ((n * (p ^ (n - 1) * t - L) : ℕ) : ℝ) * (t₀ * c * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n)) =
      n * t₀ * c * (t - deg_ne_lem p 1 I) := by
    rw [Nat.cast_mul, Nat.cast_sub h_le_hyp_12380, Nat.cast_mul, zero_add, pow_one, ← hq]
    linear_combination (n * t₀ * c * t) * h_eq_hyp_1520 - (n * t₀ * c) * h_eq_hyp_5380
  rw [he]
  have h1 : t₀ * deg_ne_lem p 1 I ≤ t₀ * t := mul_le_mul_of_nonneg_left hd.le h0
  have h2 : 0 ≤ t₀ * c * t := by positivity
  have h3 := witt_subspace_le_lem_98 (p := p) (fun l => (hτ l).1) I
  push_cast
  nlinarith

section IsConvexMeasureLePred100
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}

theorem mvpoly_poly_supp_eq_zero_lem_38 {ι : Type} {ω : ι → ℝ} : (1 : MatrixLinearNs166 K n ι) ∈ submoduleAbsDef_16 p _ K ω 0 := by
  classical
  refine supp_iff_lem_32.2 fun a ha => ?_
  rw [MvPolynomial.mem_support_iff, coeff_one] at ha
  have h0 : a = 0 := by
    by_contra h
    exact ha (ite_eq_right_iff.2 fun h' => absurd h' (Ne.symm h))
  subst h0
  simp [deg_ne_lem]

theorem witt_subspace_le_lem_880 {ι : Type} {ω : ι → ℝ} (a a' : ℝ) :
    IsSubmoduleAbsLePred p (fun _ : ι => n) K ω a * IsSubmoduleAbsLePred p _ K ω a' ≤ IsSubmoduleAbsLePred p _ K ω (a + a') :=
  Submodule.mul_le.2 fun _ hx _ hy => witt_subspace_mem_lem_190 hx hy

theorem witt_subspace_le_lem_36 {ι κ : Type} (r : ArtinGaloisNs1088 p κ (MatrixLinearNs166 K n ι)) (w w' : ℝ) :
    submodulePrimeDef_6 p K n w r * submodulePrimeDef_6 p K n w' r ≤ submodulePrimeDef_6 p K n (w + w') r := by
  refine Submodule.mul_le.2 fun x hx y hy => ?_
  obtain ⟨X, hX, rfl⟩ := Submodule.mem_map.1 hx
  obtain ⟨Y, hY, rfl⟩ := Submodule.mem_map.1 hy
  exact Submodule.mem_map.2 ⟨X * Y, witt_subspace_mem_lem_150 hX hY, by simp only [AlgHom.toLinearMap_apply, map_mul]⟩

theorem witt_subspace_mem_lem_316 {ι κ : Type} (r : ArtinGaloisNs1088 p κ (MatrixLinearNs166 K n ι)) (a : ℝ) {w w' : ℝ}
    {x y : MatrixLinearNs166 K n ι}
    (hx : x ∈ submodulePrimeDef_6 p K n w r * IsSubmoduleAbsLePred p _ K 1 (a * w))
    (hy : y ∈ submodulePrimeDef_6 p K n w' r * IsSubmoduleAbsLePred p _ K 1 (a * w')) :
    x * y ∈ submodulePrimeDef_6 p K n (w + w') r * IsSubmoduleAbsLePred p _ K 1 (a * (w + w')) := by
  have h := Submodule.mul_mem_mul hx hy
  rw [mul_mul_mul_comm] at h
  rw [mul_add]
  exact mul_le_mul' (witt_subspace_le_lem_36 r w w') (witt_subspace_le_lem_880 _ _) h

theorem witt_subspace_mem_lem_366 {ι κ : Type} (r : ArtinGaloisNs1088 p κ (MatrixLinearNs166 K n ι)) (a : ℝ) :
    (1 : MatrixLinearNs166 K n ι) ∈ submodulePrimeDef_6 p K n 0 r * IsSubmoduleAbsLePred p _ K 1 (a * 0) := by
  rw [← mul_one (1 : MatrixLinearNs166 K n ι), mul_zero]
  exact Submodule.mul_mem_mul (Submodule.mem_map.2 ⟨1, mvpoly_poly_supp_eq_zero_lem_38, by
      simp only [AlgHom.toLinearMap_apply, map_one]⟩) (mvpoly_poly_supp_eq_zero_lem_32 le_rfl)

theorem witt_subspace_mem_of_coeff_lem_18 {ι κ σ : Type} (r : ArtinGaloisNs1088 p κ (MatrixLinearNs166 K n ι))
    (z : ArtinGaloisNs1088 p σ (MatrixLinearNs166 K n ι)) (a : ℝ)
    (hz : ∀ v : ConvexMeasureNs106 fun _ : σ => n, (z v.1.1).coeff v.1.2 ∈ submodulePrimeDef_6 p K n (val_iff_lem_160 p v) r * IsSubmoduleAbsLePred p _ K 1
        (a * val_iff_lem_160 p v))
    (I : CombinatoricsGraphNs4 fun _ : σ => n) :
    ev K _ z (monomial I 1) ∈ submodulePrimeDef_6 p K n (deg_ne_lem p 1 I) r * IsSubmoduleAbsLePred p _ K 1 (a * deg_ne_lem p 1 I) := by
  classical
  have deriv_coeff_nat_deg_le_lem_6 : ∀ (v : ConvexMeasureNs106 fun _ : σ => n) (k : ℕ), (z v.1.1).coeff v.1.2 ^ k ∈
      submodulePrimeDef_6 p K n (k * val_iff_lem_160 p v) r * IsSubmoduleAbsLePred p _ K 1 (a * (k * val_iff_lem_160 p v)) := by
    intro v k
    induction k with
    | zero => simpa using witt_subspace_mem_lem_366 r a
    | succ k ih =>
      rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
      exact witt_subspace_mem_lem_316 r a ih (hz v)
  have key : ∀ s : Finset (ConvexMeasureNs106 fun _ : σ => n), (∏ v ∈ s, (z v.1.1).coeff v.1.2 ^ I v) ∈
      submodulePrimeDef_6 p K n (∑ v ∈ s, (I v : ℝ) * val_iff_lem_160 p v) r * IsSubmoduleAbsLePred p _ K 1
          (a * ∑ v ∈ s, (I v : ℝ) * val_iff_lem_160 p v) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using witt_subspace_mem_lem_366 r a
    | insert v s core_arithmetic_eq_lem_15176 ih =>
      rw [Finset.prod_insert core_arithmetic_eq_lem_15176, Finset.sum_insert core_arithmetic_eq_lem_15176]
      exact witt_subspace_mem_lem_316 r a (deriv_coeff_nat_deg_le_lem_6 v (I v)) ih
  have e : deg_ne_lem p 1 I = ∑ v ∈ I.support, (I v : ℝ) * val_iff_lem_160 p v := by
    simp only [deg_ne_lem, Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, one_mul, nsmul_eq_mul]
  rw [e, ev, aeval_monomial, map_one, one_mul, Finsupp.prod]
  exact key _

theorem witt_subspace_le_lem_1342 {ι κ : Type} {τ : ι → ℝ} {a : ℝ} {Q : MatrixLinearNs166 K n ι} (hn : 0 < n)
    {I : CombinatoricsGraphNs4 fun _ : κ => n} {x : ℕ} (hI : deg_ne_lem p 1 I ≤ x)
    (hQ : Q ∈ IsSubmoduleAbsLePred p _ K τ (a * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n))) :
    primeDef_202 p I ≤ p ^ (n - 1) * x ∧
      Q ^ (n * (p ^ (n - 1) * x - primeDef_202 p I)) ∈ IsSubmoduleAbsLePred p _ K τ (n * a * (x - deg_ne_lem p 1 I)) := by
  set L := primeDef_202 p I
  set q : ℝ := (p : ℝ) / (p : ℝ) ^ n with hq
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have polynomial_rings_eq_lem_1442 : 0 < q := by positivity
  have h_eq_hyp_1520 : ((p ^ (n - 1) : ℕ) : ℝ) * q = 1 := by
    have : ((p ^ (n - 1) : ℕ) : ℝ) * p = (p : ℝ) ^ n := by
      rw [Nat.cast_pow, ← pow_succ, Nat.sub_add_cancel hn]
    rw [hq, ← mul_div_assoc, this, div_self (pow_ne_zero _ hp0.ne')]
  have h_eq_hyp_5380 : (L : ℝ) * q = deg_ne_lem p 1 I := by
    rw [witt_subspace_eq_lem_1880, hq, mul_div_assoc]
  have h_le_hyp_5122 : L ≤ p ^ (n - 1) * x := by
    have h1 : (L : ℝ) * q ≤ ((p ^ (n - 1) * x : ℕ) : ℝ) * q := by
      rw [h_eq_hyp_5380, Nat.cast_mul, mul_comm (((p ^ (n - 1) : ℕ) : ℝ)), mul_assoc, h_eq_hyp_1520, mul_one]
      exact hI
    exact_mod_cast le_of_mul_le_mul_right h1 polynomial_rings_eq_lem_1442
  refine ⟨h_le_hyp_5122, ?_⟩
  have he : ((n * (p ^ (n - 1) * x - L) : ℕ) : ℝ) * (a * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n)) =
      n * a * (x - deg_ne_lem p 1 I) := by
    rw [Nat.cast_mul, Nat.cast_sub h_le_hyp_5122, Nat.cast_mul, zero_add, pow_one, ← hq]
    linear_combination (n * a * x) * h_eq_hyp_1520 - (n * a) * h_eq_hyp_5380
  have h := abs_mem_lem_232 hQ (n * (p ^ (n - 1) * x - L))
  rwa [he] at h

end IsConvexMeasureLePred100

theorem witt_subspace_le_lem_1286 : IsWittSubspaceEqPred804 := by
  intro h_step_hyp_23234 zmodDef_324 h_step_hyp_34740 p _ K _ _ n α β _ _ den num c t hn ht hden hnum h_step_hyp_40868 b A val_prod_le_lem_4 hA hV
  classical
  have htb' : (t : ℝ) ≤ b := by exact_mod_cast val_prod_le_lem_4
  have hR1 := h_step_hyp_34740 p K n α β den num c 1 1 hden hnum zero_le_one fun _ => ⟨zero_le_one, le_rfl⟩
  have h_ne_zero_hyp_1164 := (hR1 0 hn).1
  set f : CombinatoricsGraphNs4 (fun _ : α ⊕ β => n) → MatrixLinearNs166 K n (α ⊕ β) := fun I => D p K I A *
    ((wittDef_72 p K n (β := β) den).coeff 0 ^ (n * (p ^ (n - 1) * b - primeDef_202 p I)) *
      ev K _ (sumDef_26 p K n den num) (monomial I 1)) with hf
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : coeffDef_64 p K n (β := β) den ^ (n * (b - t)) * norm_le_of_sum_lem p K n den num t A =
      ∑ I ∈ IsPrimePrimeLtPred6 p (fun _ : α ⊕ β => n) t, f I := by
    rw [coeff_sum_mem_of_witt_mvpoly_lem, Finset.mul_sum]
    refine Finset.sum_congr rfl fun I hI => ?_
    have hL := (witt_subspace_le_lem_1342 hn (witt_subspace_iff_lem_78.1 hI).le h_ne_zero_hyp_1164).1
    have h_ne_zero_hyp_1758 : primeDef_202 p I ≤ p ^ (n - 1) * b := hL.trans (Nat.mul_le_mul_left _ val_prod_le_lem_4)
    have e : p ^ (n - 1) * (n * (b - t)) + n * (p ^ (n - 1) * t - primeDef_202 p I) =
        n * (p ^ (n - 1) * b - primeDef_202 p I) := by
      zify [val_prod_le_lem_4, hL, h_ne_zero_hyp_1758]
      ring
    simp only [hf, coeffDef_64, wittDef_72]
    rw [← e, pow_add, pow_mul]
    ring
  have hsplit := Finset.sum_filter_add_sum_filter_not (primeDef_20 p (fun _ : α ⊕ β => n) b)
    (fun I => deg_ne_lem p 1 I < t) f
  have h_lt_hyp_1820 : (primeDef_20 p (fun _ : α ⊕ β => n) b).filter (fun I => deg_ne_lem p 1 I < t) =
      IsPrimePrimeLtPred6 p _ t := by
    ext I
    simp only [IsPrimePrimeLtPred6, primeDef_20, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨-, h⟩
      exact ⟨h.le, h⟩
    · rintro ⟨-, h⟩
      exact ⟨h.le.trans htb', h⟩
  have h_sum_mem_hyp_120 : ∑ I ∈ primeDef_20 p (fun _ : α ⊕ β => n) b, f I = 0 :=
      h_step_hyp_23234 p K n α β den num b A hn h_step_hyp_40868 hA hV
  rw [h_lt_hyp_1820, h_sum_mem_hyp_120] at hsplit
  rw [polynomial_rings_le_of_mvpoly_poly_lem_152, eq_neg_of_add_eq_zero_left hsplit]
  refine Submodule.neg_mem _ (Submodule.sum_mem _ fun I hI => ?_)
  rw [Finset.mem_filter] at hI
  have h_le_hyp_2164 : deg_ne_lem p 1 I ≤ b := by
    have := hI.1
    simp only [primeDef_20, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at this
    exact this
  have h_le_hyp_15188 : (t : ℝ) ≤ deg_ne_lem p 1 I := not_lt.1 hI.2
  have core_arithmetic_exists_lem_828 : 0 ≤ deg_ne_lem p 1 I := witt_subspace_le_lem_98 (fun _ => zero_le_one) I
  have hm := witt_subspace_mem_of_coeff_lem_18 (rel p K n den num) (sumDef_26 p K n den num)
      (((n : ℝ) - 1) * c)
    (fun v => by
      rcases h : v.1.1 with a | l
      · simp [sumDef_26]
      · have := zmodDef_324 p K n α β den num c hden hnum l v.1.2 v.2
        simpa [val_iff_lem_160, mul_assoc] using this) I
  have h_step_hyp_10362 : submodulePrimeDef_6 p K n (deg_ne_lem p 1 I) (rel p K n den num) ≤
      IsConvexMeasureLePred100 p K n t b (rel p K n den num) :=
    Submodule.map_mono fun Q hQ => ⟨supp_iff_lem_72.2 fun a ha => (supp_iff_lem_32.1 hQ a ha).symm ▸ h_le_hyp_15188,
      supp_iff_lem_50.2 fun a ha => (supp_iff_lem_32.1 hQ a ha).symm ▸ h_le_hyp_2164⟩
  have deriv_coeff_nat_deg_le_lem_6 := (witt_subspace_le_lem_1342 hn h_le_hyp_2164 h_ne_zero_hyp_1164).2
  have hy := witt_subspace_mem_lem_190 (witt_subspace_mem_lem_516 I hA) deriv_coeff_nat_deg_le_lem_6
  have hx := Submodule.mul_mem_mul (mul_le_mul' h_step_hyp_10362 le_rfl hm) hy
  rw [mul_assoc] at hx
  have hle : ((n : ℝ) - 1) * c * deg_ne_lem p 1 I + ((b : ℝ) - deg_ne_lem p 1 I + n * (1 * c) * (b - deg_ne_lem p 1 I)) ≤
      ((b + n * c * b : ℕ) : ℝ) := by
    push_cast
    have : 0 ≤ (c : ℝ) * deg_ne_lem p 1 I := by positivity
    nlinarith
  have hfI : f I = ev K _ (sumDef_26 p K n den num) (monomial I 1) * (D p K I A *
      (wittDef_72 p K n (β := β) den).coeff 0 ^ (n * (p ^ (n - 1) * b - primeDef_202 p I))) := by
    simp only [hf]
    ring
  rw [hfI]
  exact mul_le_mul' le_rfl ((witt_subspace_le_lem_880 _ _).trans fun Q hQ => witt_subspace_mem_lem_422 hQ hle) hx

end Arithmetic2.WittSubspaceWeightNs10.CoreArithmeticNs1322
