import Proofs.WittVector.WittMvpolySubmodule115

section

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10678.AuxNs2322
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_10678.AuxNs243

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {α β : Type}

omit [Fact p.Prime] in
theorem aux_eq_lem_8795 {ι : Type} (I : aux_sym_87 fun _ : ι => n) :
    aux_sym_377 p 1 I = aux_sym_8158 p I * (p : ℝ) / (p : ℝ) ^ n := by
  simp only [aux_sym_377, aux_sym_8158, Finsupp.weight_apply, Finsupp.sum, aux_sym_3308, Pi.one_apply, one_mul,
      Nat.cast_sum,
    Finset.sum_mul, Finset.sum_div, smul_eq_mul, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow]
  exact Finset.sum_congr rfl fun v _ => by rw [pow_succ]; ring

theorem aux_eq_zero_lem_1442 (den : MvPolynomial α (WittVector p K))
    (num : β → MvPolynomial α (WittVector p K)) {I : aux_sym_87 fun _ : α ⊕ β => n}
    {v : aux_sym_384 fun _ : α ⊕ β => n}
    (aux_sym_6589 : v ∈ I.support) {a : α} (ha : v.1.1 = Sum.inl a) :
    ev K _ (auxDef_224 p K n den num) (monomial I 1) = 0 := by
  rw [ev, aeval_monomial, map_one, one_mul, Finsupp.prod]
  refine Finset.prod_eq_zero aux_sym_6589 ?_
  rw [ha]
  simp [auxDef_224, Finsupp.mem_support_iff.1 aux_sym_6589]

omit [Fact p.Prime] in
theorem aux_lem_11403 (N : AuxNs536 K n α) :
    pull p K n (Sum.inl : α → α ⊕ β) N =
      rename (fun v : aux_sym_384 fun _ : α => n =>
          (⟨(Sum.inl v.1.1, v.1.2), v.2⟩ : aux_sym_384 fun _ : α ⊕ β => n)) N := by
  refine congrArg (fun f : AuxNs536 K n α →ₐ[K] AuxNs536 K n (α ⊕ β) => f N)
      (MvPolynomial.algHom_ext fun v => ?_)
  rw [pull, aux_lem_23598]
  erw [rename_X]
  simp [aux_sym_3790, v.2]
  rfl

theorem aux_eq_zero_lem_539 [Fintype α] [Fintype β] (N : AuxNs536 K n α) {J : aux_sym_87 fun _ : α ⊕ β => n}
    {v : aux_sym_384 fun _ : α ⊕ β => n}
    (aux_sym_6589 : v ∈ J.support) {l : β} (hl : v.1.1 = Sum.inr l) :
    D p K J (pull p K n Sum.inl N) = 0 := by
  classical
  let ω : α ⊕ β → ℝ := Sum.elim (fun _ => 0) fun _ => 1
  have hω : ∀ x, 0 ≤ ω x := by intro x; cases x <;> simp [ω]
  have h0 : pull p K n Sum.inl N ∈ submoduleDef_45 p _ K ω 0 := by
    rw [aux_lem_11403]
    refine aux_sym_6919.2 fun b hb => ?_
    have h_step_31574 : ∀ u ∈ b.support, ω u.1.1 = 0 := by
      intro u hu
      obtain ⟨w, -, rfl⟩ := Finset.mem_image.1
          (vars_rename _ _ ((mem_vars_iff_mem_support u).2 ⟨b, hb, hu⟩))
      simp [ω]
    simp only [aux_sym_377, Finsupp.weight_apply, Finsupp.sum]
    exact (Finset.sum_eq_zero fun u hu => by rw [h_step_31574 u hu, zero_mul, smul_zero]).le
  have h1 := aux_mem_lem_2196 J h0
  have hpos : 0 < aux_sym_377 p ω J := by
    simp only [aux_sym_377, Finsupp.weight_apply, Finsupp.sum]
    refine Finset.sum_pos' (fun u _ => smul_nonneg (Nat.zero_le _)
        (mul_nonneg (hω _) (aux_lt_lem_377 u).le))
      ⟨v, aux_sym_6589, ?_⟩
    rw [hl]
    exact smul_pos (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 aux_sym_6589)) (by simpa [ω] using aux_lt_lem_377 v)
  rw [← MvPolynomial.support_eq_empty]
  by_contra aux_sym_8036
  obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.2 aux_sym_8036
  have := (aux_sym_6919.1 h1) a ha
  have := aux_le_lem_931 (p := p) hω a
  linarith

theorem aux_eq_zero_lem_1108 {ι : Type} {dep : ι → ℕ} {I : aux_sym_87 dep} (hI : I ≠ 0) : D p K I 1 = 0 := by
  classical
  rw [aux_eq_lem_4613, map_one, coeff_one]
  exact ite_eq_right_iff.2 fun h => absurd h (Ne.symm hI)

theorem aux_eq_lem_9800 [Fintype α] [Fintype β] (den : MvPolynomial α (WittVector p K))
    (num : β → MvPolynomial α (WittVector p K)) (t : ℕ) (A : AuxNs536 K n (α ⊕ β)) :
    aux_decl_93 p K n den num t A = ∑ I ∈ auxDef_12375 p (fun _ : α ⊕ β => n) t, D p K I A *
      ((wittDef_19 p K n den).coeff 0 ^ (n * (p ^ (n - 1) * t - aux_sym_8158 p I)) *
        ev K _ (auxDef_224 p K n den num) (monomial I 1)) := by
  simp [aux_decl_93, LinearMap.sum_apply, mul_assoc]

theorem aux_iff_lem_1120 {ι : Type} [Finite ι] {t : ℝ} {I : aux_sym_87 fun _ : ι => n} :
    I ∈ auxDef_12375 p (fun _ : ι => n) t ↔ aux_sym_377 p 1 I < t := by
  simp only [auxDef_12375, auxDef_1441, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  exact ⟨fun h => h.2, fun h => ⟨h.le, h⟩⟩

end

theorem aux_lem_22400 : wittMvpolyPrimeDef_35 := by
  intro p _ K _ _ n α β _ _ den num t N A
  classical
  rw [aux_eq_lem_9800, aux_eq_lem_9800, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  by_cases hI : ∃ v ∈ I.support, ∃ a, v.1.1 = Sum.inl a
  · obtain ⟨v, aux_sym_6589, a, ha⟩ := hI
    rw [aux_eq_zero_lem_1442 den num aux_sym_6589 ha]
    simp
  simp only [not_exists, not_and] at hI
  have hD : D p K I (pull p K n Sum.inl N * A) = pull p K n Sum.inl N * D p K I A := by
    rw [aux_lem_3213, Finset.sum_eq_single (0, I)]
    · rw [aux_lem_13119]
      rfl
    · intro q hq aux_sym_8036
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
      have aux_sym_1386 : q.1 ≠ 0 := by
        intro h
        apply aux_sym_8036
        ext1
        · exact h
        · simpa [h] using hq
      obtain ⟨v, aux_sym_6589⟩ := Finsupp.support_nonempty_iff.2 aux_sym_1386
      have h_step_23704 : v ∈ I.support := by
        rw [Finsupp.mem_support_iff] at aux_sym_6589 ⊢
        rw [← hq, Finsupp.add_apply]
        omega
      rcases h : v.1.1 with a | l
      · exact absurd h (hI v h_step_23704 a)
      · rw [aux_eq_zero_lem_539 N aux_sym_6589 h, zero_mul]
    · intro h
      exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (zero_add I)) h
  rw [hD]
  ring

theorem aux_lem_2935 : wittMvpolyPrimeDef_46 := by
  intro p _ K _ _ n α β _ _ den num t hn ht
  rw [aux_eq_lem_9800, Finset.sum_eq_single 0]
  · rw [aux_lem_13119]
    simp only [Module.End.one_apply, aux_sym_8158, map_zero, Nat.sub_zero, ← one_def, map_one,
        mul_one,
      one_mul, aux_sym_5221, wittDef_19]
    rw [← pow_mul]
    congr 1
    ring
  · intro I _ hI
    rw [aux_eq_zero_lem_1108 hI, zero_mul]
  · intro h
    exact absurd (aux_iff_lem_1120.2 (by simp [aux_sym_377]; exact_mod_cast ht)) h

section degree
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}

theorem aux_mem_lem_1748 {ι : Type} {ω : ι → ℝ} {γ γ' : ℝ} {Q : AuxNs536 K n ι}
    (h : Q ∈ submoduleDef_45 p _ K ω γ)
    (hγ : γ ≤ γ') : Q ∈ submoduleDef_45 p _ K ω γ' :=
  aux_sym_6919.2 fun a ha => (aux_sym_6919.1 h a ha).trans hγ

theorem aux_mem_lem_2257 {ι : Type} {ω : ι → ℝ} {γ : ℝ} (hγ : 0 ≤ γ) :
    (1 : AuxNs536 K n ι) ∈ submoduleDef_45 p _ K ω γ := by
  classical
  refine aux_sym_6919.2 fun a ha => ?_
  rw [MvPolynomial.mem_support_iff, coeff_one] at ha
  have h0 : a = 0 := by
    by_contra h
    exact ha (ite_eq_right_iff.2 fun h' => absurd h' (Ne.symm h))
  subst h0
  simpa [aux_sym_377] using hγ

def auxDef_13285 {ι : Type} (τ : ι → ℝ) (u : ℝ) : aux_sym_6310.aux_sym_6440 (AuxNs536 K n ι) where
  F x := (submoduleDef_45 p _ K τ (x * u)).toAddSubgroup
  one := by
    show (1 : AuxNs536 K n ι) ∈ submoduleDef_45 p _ K τ (((0 : ℤ) : ℝ) * u)
    rw [Int.cast_zero, zero_mul]
    exact aux_mem_lem_2257 le_rfl
  mul := fun {x y a b} ha hb => by
    show a * b ∈ submoduleDef_45 p _ K τ (((x + y : ℤ) : ℝ) * u)
    rw [Int.cast_add, add_mul]
    exact aux_sym_3570 ha hb

theorem aux_mem_lem_1381 {ι κ : Type} {τ : ι → ℝ} (z : aux_sym_3628 p κ (AuxNs536 K n ι)) (a : ℝ)
    (hz : ∀ v : aux_sym_384 fun _ : κ => n, (z v.1.1).coeff v.1.2 ∈ submoduleDef_45 p _ K τ (a * aux_sym_3308 p v))
    (I : aux_sym_87 fun _ : κ => n) :
    ev K _ z (monomial I 1) ∈ submoduleDef_45 p _ K τ (a * aux_sym_377 p 1 I) := by
  classical
  have key : ∀ s : Finset (aux_sym_384 fun _ : κ => n), (∏ v ∈ s, (z v.1.1).coeff v.1.2 ^ I v) ∈
      submoduleDef_45 p _ K τ (∑ v ∈ s, (I v : ℝ) * (a * aux_sym_3308 p v)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using aux_mem_lem_2257 (p := p) (K := K) (n := n) (ω := τ) le_rfl
    | insert v s aux_sym_6589 ih =>
      rw [Finset.prod_insert aux_sym_6589, Finset.sum_insert aux_sym_6589]
      exact aux_sym_3570 (aux_mem_lem_1507 (hz v) _) ih
  have e : a * aux_sym_377 p 1 I = ∑ v ∈ I.support, (I v : ℝ) * (a * aux_sym_3308 p v) := by
    simp only [aux_sym_377, Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, one_mul, nsmul_eq_mul,
        Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [e, ev, aeval_monomial, map_one, one_mul, Finsupp.prod]
  exact key _

theorem coeff_mem_of_witt_mvpoly_lem [CharP K p] {α β : Type} (hID : wittPrimeCoeffDef_9)
    (h_step_30612 : AuxNs5583)
    (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) {c : ℕ}
    (hden : den.totalDegree ≤ c) (hnum : ∀ l, (num l).totalDegree ≤ c) {τ : α ⊕ β → ℝ} {t₀ : ℝ}
    (h0 : 0 ≤ t₀) (hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) (v : aux_sym_384 fun _ : α ⊕ β => n) :
    (auxDef_224 p K n den num v.1.1).coeff v.1.2 ∈ submoduleDef_45 p _ K τ (t₀ * (n * c + 1) * aux_sym_3308 p v) := by
  have aux_sym_6589 : v.1.2 < n := v.2
  rcases h : v.1.1 with a | l
  · simp [auxDef_224]
  have hR := h_step_30612 p K n α β den num c τ t₀ hden hnum h0 hτ
  let u : ℝ := t₀ * p / (p : ℝ) ^ n
  have hrel : aux_sym_6310.aux_sym_3264 (auxDef_13285 (p := p) (K := K) (n := n) τ u) ((c : ℤ) + 1) (n - 1)
      (rel p K n den num l) := by
    intro j hj
    have hb := (hR j (by omega)).2 l
    show _ ∈ submoduleDef_45 p _ K τ (((((c : ℤ) + 1) * (p : ℤ) ^ j : ℤ) : ℝ) * u)
    have e : t₀ * (c + 1) * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) =
        ((((c : ℤ) + 1) * (p : ℤ) ^ j : ℤ) : ℝ) * u := by
      simp only [u]
      push_cast
      ring
    rwa [e] at hb
  have hinv : aux_sym_6310.aux_sym_3264 (auxDef_13285 (p := p) (K := K) (n := n) τ u) (((n : ℤ) - 1) * c) (n - 1)
      (-wittPrimeFinsetDef_7 n (wittDef_19 p K n (β := β) den)) := by
    intro j hj
    have hb := (hID p K n (α ⊕ β) τ (t₀ * c) (wittDef_19 p K n den) (fun j hj => (hR j hj).1) j
        (by omega)).2
    show _ ∈ submoduleDef_45 p _ K τ (((((n : ℤ) - 1) * c * (p : ℤ) ^ j : ℤ) : ℝ) * u)
    have e : ((n : ℝ) - 1) * (t₀ * c) * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) =
        ((((n : ℤ) - 1) * c * (p : ℤ) ^ j : ℤ) : ℝ) * u := by
      simp only [u]
      push_cast
      ring
    rwa [e] at hb
  have hb := aux_sym_6310.aux_sym_3264.mul hrel hinv v.1.2 (by omega)
  have e : (((((c : ℤ) + 1) + ((n : ℤ) - 1) * c) * (p : ℤ) ^ v.1.2 : ℤ) : ℝ) * u =
      t₀ * (n * c + 1) * aux_sym_3308 p v := by
    simp only [u, aux_sym_3308]
    push_cast
    ring
  change (rel p K n den num l * -wittPrimeFinsetDef_7 n (wittDef_19 p K n den)).coeff v.1.2 ∈ _
  exact e ▸ hb

end degree

theorem aux_lem_5197 : auxDef_11064 := by
  intro hID h_step_30612 p _ K _ _ n α β _ _ den num c t hn hden hnum τ t₀ γ A h0 hτ hA
  classical
  rw [aux_eq_lem_9800]
  refine Submodule.sum_mem _ fun I hI => ?_
  have hd := aux_iff_lem_1120.1 hI
  have hR := h_step_30612 p K n α β den num c τ t₀ hden hnum h0 hτ
  set L := aux_sym_8158 p I with hL
  set q : ℝ := (p : ℝ) / (p : ℝ) ^ n with hq
  have aux_sym_2439 : 0 < q := by
    have : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    positivity
  have h_step_8840 : ((p ^ (n - 1) : ℕ) : ℝ) * q = 1 := by
    have : ((p ^ (n - 1) : ℕ) : ℝ) * p = (p : ℝ) ^ n := by
      rw [Nat.cast_pow, ← pow_succ, Nat.sub_add_cancel hn]
    rw [hq, ← mul_div_assoc, this, div_self
        (pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero))]
  have h_step_30974 : (L : ℝ) * q = aux_sym_377 p 1 I := by
    rw [aux_eq_lem_8795, hq, mul_div_assoc]
  have h_step_44441 : L ≤ p ^ (n - 1) * t := by
    have h1 : (L : ℝ) * q < ((p ^ (n - 1) * t : ℕ) : ℝ) * q := by
      rw [h_step_30974, Nat.cast_mul, mul_comm (((p ^ (n - 1) : ℕ) : ℝ)), mul_assoc, h_step_8840, mul_one]
      exact hd
    exact_mod_cast (lt_of_mul_lt_mul_right h1 aux_sym_2439.le).le
  have h_step_31994 := aux_mem_lem_1507 (hR 0 hn).1 (n * (p ^ (n - 1) * t - L))
  have h_step_55774 := aux_mem_lem_1381 (auxDef_224 p K n den num) (t₀ * (n * c + 1))
    (coeff_mem_of_witt_mvpoly_lem hID h_step_30612 den num hden hnum h0 hτ) I
  refine aux_mem_lem_1748 (aux_sym_3570 (aux_mem_lem_2196 I hA) (aux_sym_3570 h_step_31994 h_step_55774)) ?_
  have he : ((n * (p ^ (n - 1) * t - L) : ℕ) : ℝ) * (t₀ * c * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n)) =
      n * t₀ * c * (t - aux_sym_377 p 1 I) := by
    rw [Nat.cast_mul, Nat.cast_sub h_step_44441, Nat.cast_mul, zero_add, pow_one, ← hq]
    linear_combination (n * t₀ * c * t) * h_step_8840 - (n * t₀ * c) * h_step_30974
  rw [he]
  have h1 : t₀ * aux_sym_377 p 1 I ≤ t₀ * t := mul_le_mul_of_nonneg_left hd.le h0
  have h2 : 0 ≤ t₀ * c * t := by positivity
  have h3 := aux_le_lem_931 (p := p) (fun l => (hτ l).1) I
  push_cast
  nlinarith

section aux_sym_8070
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}

theorem aux_mem_lem_2666 {ι : Type} {ω : ι → ℝ} : (1 : AuxNs536 K n ι) ∈ submoduleDef_85 p _ K ω 0 := by
  classical
  refine aux_iff_lem_956.2 fun a ha => ?_
  rw [MvPolynomial.mem_support_iff, coeff_one] at ha
  have h0 : a = 0 := by
    by_contra h
    exact ha (ite_eq_right_iff.2 fun h' => absurd h' (Ne.symm h))
  subst h0
  simp [aux_sym_377]

theorem aux_le_lem_6839 {ι : Type} {ω : ι → ℝ} (a a' : ℝ) :
    submoduleDef_45 p (fun _ : ι => n) K ω a * submoduleDef_45 p _ K ω a' ≤ submoduleDef_45 p _ K ω (a + a') :=
  Submodule.mul_le.2 fun _ hx _ hy => aux_sym_3570 hx hy

theorem aux_le_lem_467 {ι κ : Type} (r : aux_sym_3628 p κ (AuxNs536 K n ι)) (w w' : ℝ) :
    submoduleDef_112 p K n w r * submoduleDef_112 p K n w' r ≤ submoduleDef_112 p K n (w + w') r := by
  refine Submodule.mul_le.2 fun x hx y hy => ?_
  obtain ⟨X, hX, rfl⟩ := Submodule.mem_map.1 hx
  obtain ⟨Y, hY, rfl⟩ := Submodule.mem_map.1 hy
  exact Submodule.mem_map.2 ⟨X * Y, aux_mem_lem_745 hX hY, by simp only [AlgHom.toLinearMap_apply, map_mul]⟩

theorem aux_mem_lem_1368 {ι κ : Type} (r : aux_sym_3628 p κ (AuxNs536 K n ι)) (a : ℝ) {w w' : ℝ}
    {x y : AuxNs536 K n ι}
    (hx : x ∈ submoduleDef_112 p K n w r * submoduleDef_45 p _ K 1 (a * w))
    (hy : y ∈ submoduleDef_112 p K n w' r * submoduleDef_45 p _ K 1 (a * w')) :
    x * y ∈ submoduleDef_112 p K n (w + w') r * submoduleDef_45 p _ K 1 (a * (w + w')) := by
  have h := Submodule.mul_mem_mul hx hy
  rw [mul_mul_mul_comm] at h
  rw [mul_add]
  exact mul_le_mul' (aux_le_lem_467 r w w') (aux_le_lem_6839 _ _) h

theorem aux_mem_lem_1532 {ι κ : Type} (r : aux_sym_3628 p κ (AuxNs536 K n ι)) (a : ℝ) :
    (1 : AuxNs536 K n ι) ∈ submoduleDef_112 p K n 0 r * submoduleDef_45 p _ K 1 (a * 0) := by
  rw [← mul_one (1 : AuxNs536 K n ι), mul_zero]
  exact Submodule.mul_mem_mul (Submodule.mem_map.2 ⟨1, aux_mem_lem_2666, by
      simp only [AlgHom.toLinearMap_apply, map_one]⟩) (aux_mem_lem_2257 le_rfl)

theorem mem_of_coeff_lem_7 {ι κ σ : Type} (r : aux_sym_3628 p κ (AuxNs536 K n ι))
    (z : aux_sym_3628 p σ (AuxNs536 K n ι)) (a : ℝ)
    (hz : ∀ v : aux_sym_384 fun _ : σ => n, (z v.1.1).coeff v.1.2 ∈ submoduleDef_112 p K n (aux_sym_3308 p v) r * submoduleDef_45 p _ K 1
        (a * aux_sym_3308 p v))
    (I : aux_sym_87 fun _ : σ => n) :
    ev K _ z (monomial I 1) ∈ submoduleDef_112 p K n (aux_sym_377 p 1 I) r * submoduleDef_45 p _ K 1 (a * aux_sym_377 p 1 I) := by
  classical
  have aux_sym_5406 : ∀ (v : aux_sym_384 fun _ : σ => n) (k : ℕ), (z v.1.1).coeff v.1.2 ^ k ∈
      submoduleDef_112 p K n (k * aux_sym_3308 p v) r * submoduleDef_45 p _ K 1 (a * (k * aux_sym_3308 p v)) := by
    intro v k
    induction k with
    | zero => simpa using aux_mem_lem_1532 r a
    | succ k ih =>
      rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
      exact aux_mem_lem_1368 r a ih (hz v)
  have key : ∀ s : Finset (aux_sym_384 fun _ : σ => n), (∏ v ∈ s, (z v.1.1).coeff v.1.2 ^ I v) ∈
      submoduleDef_112 p K n (∑ v ∈ s, (I v : ℝ) * aux_sym_3308 p v) r * submoduleDef_45 p _ K 1
          (a * ∑ v ∈ s, (I v : ℝ) * aux_sym_3308 p v) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using aux_mem_lem_1532 r a
    | insert v s aux_sym_6589 ih =>
      rw [Finset.prod_insert aux_sym_6589, Finset.sum_insert aux_sym_6589]
      exact aux_mem_lem_1368 r a (aux_sym_5406 v (I v)) ih
  have e : aux_sym_377 p 1 I = ∑ v ∈ I.support, (I v : ℝ) * aux_sym_3308 p v := by
    simp only [aux_sym_377, Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, one_mul, nsmul_eq_mul]
  rw [e, ev, aeval_monomial, map_one, one_mul, Finsupp.prod]
  exact key _

theorem aux_lem_33354 {ι κ : Type} {τ : ι → ℝ} {a : ℝ} {Q : AuxNs536 K n ι} (hn : 0 < n)
    {I : aux_sym_87 fun _ : κ => n} {x : ℕ} (hI : aux_sym_377 p 1 I ≤ x)
    (hQ : Q ∈ submoduleDef_45 p _ K τ (a * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n))) :
    aux_sym_8158 p I ≤ p ^ (n - 1) * x ∧
      Q ^ (n * (p ^ (n - 1) * x - aux_sym_8158 p I)) ∈ submoduleDef_45 p _ K τ (n * a * (x - aux_sym_377 p 1 I)) := by
  set L := aux_sym_8158 p I
  set q : ℝ := (p : ℝ) / (p : ℝ) ^ n with hq
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have aux_sym_2439 : 0 < q := by positivity
  have h_step_8840 : ((p ^ (n - 1) : ℕ) : ℝ) * q = 1 := by
    have : ((p ^ (n - 1) : ℕ) : ℝ) * p = (p : ℝ) ^ n := by
      rw [Nat.cast_pow, ← pow_succ, Nat.sub_add_cancel hn]
    rw [hq, ← mul_div_assoc, this, div_self (pow_ne_zero _ hp0.ne')]
  have h_step_30974 : (L : ℝ) * q = aux_sym_377 p 1 I := by
    rw [aux_eq_lem_8795, hq, mul_div_assoc]
  have h_step_18414 : L ≤ p ^ (n - 1) * x := by
    have h1 : (L : ℝ) * q ≤ ((p ^ (n - 1) * x : ℕ) : ℝ) * q := by
      rw [h_step_30974, Nat.cast_mul, mul_comm (((p ^ (n - 1) : ℕ) : ℝ)), mul_assoc, h_step_8840, mul_one]
      exact hI
    exact_mod_cast le_of_mul_le_mul_right h1 aux_sym_2439
  refine ⟨h_step_18414, ?_⟩
  have he : ((n * (p ^ (n - 1) * x - L) : ℕ) : ℝ) * (a * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n)) =
      n * a * (x - aux_sym_377 p 1 I) := by
    rw [Nat.cast_mul, Nat.cast_sub h_step_18414, Nat.cast_mul, zero_add, pow_one, ← hq]
    linear_combination (n * a * x) * h_step_8840 - (n * a) * h_step_30974
  have h := aux_mem_lem_1507 hQ (n * (p ^ (n - 1) * x - L))
  rwa [he] at h

end aux_sym_8070

theorem aux_lem_31612 : auxDef_7030 := by
  intro h_step_20556 aux_sym_8794 h_step_30612 p _ K _ _ n α β _ _ den num c t hn ht hden hnum h_step_36098 b A aux_sym_8993 hA hV
  classical
  have htb' : (t : ℝ) ≤ b := by exact_mod_cast aux_sym_8993
  have hR1 := h_step_30612 p K n α β den num c 1 1 hden hnum zero_le_one fun _ => ⟨zero_le_one, le_rfl⟩
  have h_step_31994 := (hR1 0 hn).1
  set f : aux_sym_87 (fun _ : α ⊕ β => n) → AuxNs536 K n (α ⊕ β) := fun I => D p K I A *
    ((wittDef_19 p K n (β := β) den).coeff 0 ^ (n * (p ^ (n - 1) * b - aux_sym_8158 p I)) *
      ev K _ (auxDef_224 p K n den num) (monomial I 1)) with hf
  have aux_sym_8976 : aux_sym_5221 p K n (β := β) den ^ (n * (b - t)) * aux_decl_93 p K n den num t A =
      ∑ I ∈ auxDef_12375 p (fun _ : α ⊕ β => n) t, f I := by
    rw [aux_eq_lem_9800, Finset.mul_sum]
    refine Finset.sum_congr rfl fun I hI => ?_
    have hL := (aux_lem_33354 hn (aux_iff_lem_1120.1 hI).le h_step_31994).1
    have h_step_47151 : aux_sym_8158 p I ≤ p ^ (n - 1) * b := hL.trans (Nat.mul_le_mul_left _ aux_sym_8993)
    have e : p ^ (n - 1) * (n * (b - t)) + n * (p ^ (n - 1) * t - aux_sym_8158 p I) =
        n * (p ^ (n - 1) * b - aux_sym_8158 p I) := by
      zify [aux_sym_8993, hL, h_step_47151]
      ring
    simp only [hf, aux_sym_5221, wittDef_19]
    rw [← e, pow_add, pow_mul]
    ring
  have hsplit := Finset.sum_filter_add_sum_filter_not (auxDef_1441 p (fun _ : α ⊕ β => n) b)
    (fun I => aux_sym_377 p 1 I < t) f
  have h_step_44008 : (auxDef_1441 p (fun _ : α ⊕ β => n) b).filter (fun I => aux_sym_377 p 1 I < t) =
      auxDef_12375 p _ t := by
    ext I
    simp only [auxDef_12375, auxDef_1441, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨-, h⟩
      exact ⟨h.le, h⟩
    · rintro ⟨-, h⟩
      exact ⟨h.le.trans htb', h⟩
  have h_step_39854 : ∑ I ∈ auxDef_1441 p (fun _ : α ⊕ β => n) b, f I = 0 :=
      h_step_20556 p K n α β den num b A hn h_step_36098 hA hV
  rw [h_step_44008, h_step_39854] at hsplit
  rw [aux_sym_8976, eq_neg_of_add_eq_zero_left hsplit]
  refine Submodule.neg_mem _ (Submodule.sum_mem _ fun I hI => ?_)
  rw [Finset.mem_filter] at hI
  have h_step_7938 : aux_sym_377 p 1 I ≤ b := by
    have := hI.1
    simp only [auxDef_1441, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at this
    exact this
  have h_step_55217 : (t : ℝ) ≤ aux_sym_377 p 1 I := not_lt.1 hI.2
  have aux_sym_6653 : 0 ≤ aux_sym_377 p 1 I := aux_le_lem_931 (fun _ => zero_le_one) I
  have hm := mem_of_coeff_lem_7 (rel p K n den num) (auxDef_224 p K n den num)
      (((n : ℝ) - 1) * c)
    (fun v => by
      rcases h : v.1.1 with a | l
      · simp [auxDef_224]
      · have := aux_sym_8794 p K n α β den num c hden hnum l v.1.2 v.2
        simpa [aux_sym_3308, mul_assoc] using this) I
  have h_step_9111 : submoduleDef_112 p K n (aux_sym_377 p 1 I) (rel p K n den num) ≤
      aux_sym_8070 p K n t b (rel p K n den num) :=
    Submodule.map_mono fun Q hQ => ⟨aux_iff_lem_1923.2 fun a ha => (aux_iff_lem_956.1 hQ a ha).symm ▸ h_step_55217,
      aux_sym_6919.2 fun a ha => (aux_iff_lem_956.1 hQ a ha).symm ▸ h_step_7938⟩
  have aux_sym_5406 := (aux_lem_33354 hn h_step_7938 h_step_31994).2
  have hy := aux_sym_3570 (aux_mem_lem_2196 I hA) aux_sym_5406
  have hx := Submodule.mul_mem_mul (mul_le_mul' h_step_9111 le_rfl hm) hy
  rw [mul_assoc] at hx
  have hle : ((n : ℝ) - 1) * c * aux_sym_377 p 1 I + ((b : ℝ) - aux_sym_377 p 1 I + n * (1 * c) * (b - aux_sym_377 p 1 I)) ≤
      ((b + n * c * b : ℕ) : ℝ) := by
    push_cast
    have : 0 ≤ (c : ℝ) * aux_sym_377 p 1 I := by positivity
    nlinarith
  have hfI : f I = ev K _ (auxDef_224 p K n den num) (monomial I 1) * (D p K I A *
      (wittDef_19 p K n (β := β) den).coeff 0 ^ (n * (p ^ (n - 1) * b - aux_sym_8158 p I))) := by
    simp only [hf]
    ring
  rw [hfI]
  exact mul_le_mul' le_rfl ((aux_le_lem_6839 _ _).trans fun Q hQ => aux_mem_lem_1748 hQ hle) hx

end aux_sym_5167.aux_sym_10678.AuxNs2322
