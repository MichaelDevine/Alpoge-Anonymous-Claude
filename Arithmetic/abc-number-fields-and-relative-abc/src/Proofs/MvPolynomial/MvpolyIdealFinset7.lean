import Proofs.NumberField.NumberFieldPlaceMvpoly146

noncomputable section
namespace aux_sym_5167.aux_sym_10058
open MvPolynomial

variable {R : Type} [CommRing R] {r : ℕ}

private def mvpolyIdealFinsetDef_10 (f : (Fin r →₀ ℕ) →+ ℕ) (m t : ℕ) : Ideal (MvPolynomial (Fin r) R) where
  carrier := {p | ∀ ν ∈ p.support, ν.degree < m → t ≤ f ν}
  add_mem' {p q} hp hq ν hν aux_sym_8921 := by
    classical
    rcases Finset.mem_union.1 (support_add hν) with h | h
    exacts [hp ν h aux_sym_8921, hq ν h aux_sym_8921]
  zero_mem' ν hν := by simp at hν
  smul_mem' c p hp ν hν aux_sym_8921 := by
    classical
    rw [smul_eq_mul] at hν
    obtain ⟨a, -, b, hb, rfl⟩ := Finset.mem_add.1 (support_mul c p hν)
    rw [map_add] at aux_sym_8921 ⊢
    exact le_add_left (hp b hb (by omega))

private theorem aux_le_lem_9404 (f : (Fin r →₀ ℕ) →+ ℕ) (m s t : ℕ) :
    mvpolyIdealFinsetDef_10 (R := R) f m s * mvpolyIdealFinsetDef_10 f m t ≤ mvpolyIdealFinsetDef_10 f m (s + t) := by
  classical
  refine Ideal.mul_le.2 fun p hp q hq ν hν aux_sym_8921 => ?_
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 (support_mul p q hν)
  rw [map_add] at aux_sym_8921 ⊢
  exact add_le_add (hp a ha (by omega)) (hq b hb (by omega))

private theorem aux_le_lem_6794 (f : (Fin r →₀ ℕ) →+ ℕ) (m : ℕ) {s t : ℕ} (h : s ≤ t) :
    mvpolyIdealFinsetDef_10 (R := R) f m t ≤ mvpolyIdealFinsetDef_10 f m s :=
  fun _ hp ν hν aux_sym_8921 => h.trans (hp ν hν aux_sym_8921)

private theorem ideal_le_lem_4 (f : (Fin r →₀ ℕ) →+ ℕ) (m s : ℕ) :
    ∀ n : ℕ, mvpolyIdealFinsetDef_10 (R := R) f m s ^ n ≤ mvpolyIdealFinsetDef_10 f m (n * s)
  | 0 => fun _ _ _ _ _ => by simp
  | n + 1 => by
    rw [pow_succ, Nat.succ_mul]
    exact (Ideal.mul_mono_left (ideal_le_lem_4 f m s n)).trans (aux_le_lem_9404 f m _ _)

private theorem finsupp_le_lem_22 (f : (Fin r →₀ ℕ) →+ ℕ) (m t : ℕ) :
    mvpolyIdealFinsetDef_10 (R := R) Finsupp.degree m m ≤ mvpolyIdealFinsetDef_10 f m t :=
  fun _ hp ν hν aux_sym_8921 => absurd (hp ν hν aux_sym_8921) (by omega)

private theorem aux_mem_lem_2087 (f : (Fin r →₀ ℕ) →+ ℕ) (m : ℕ) (α : Fin r →₀ ℕ) :
    monomial α (1 : R) ∈ mvpolyIdealFinsetDef_10 f m (f α) := fun ν hν _ => by
  rw [Finset.mem_singleton.1 (support_monomial_subset hν)]

private theorem finsupp_mem_of_mvpoly_lem_3 {m : ℕ} {a b : MvPolynomial (Fin r) R} (h : AuxNs6423 m a b) :
    a - b ∈ mvpolyIdealFinsetDef_10 Finsupp.degree m m :=
  fun ν hν aux_sym_8921 => absurd (by rw [coeff_sub, h ν aux_sym_8921, sub_self]) (mem_support_iff.1 hν)

private theorem finsupp_mem_of_mvpoly_lem {m : ℕ} {p : MvPolynomial (Fin r) R} (h : constantCoeff p = 0) :
    p ∈ mvpolyIdealFinsetDef_10 Finsupp.degree m 1 := fun ν hν _ => by
  by_contra h0
  have h_step_12390 : ν = 0 := (Finsupp.degree_eq_zero_iff ν).1 (by omega)
  subst h_step_12390
  exact mem_support_iff.1 hν h

private theorem ideal_finsupp_le_of_mvpoly_lem {m : ℕ} {Φ : Fin r → MvPolynomial (Fin r) R}
    (hΦ : ∀ i, constantCoeff (Φ i) = 0) :
    low R r m ≤ Ideal.comap (aeval Φ) (mvpolyIdealFinsetDef_10 Finsupp.degree m m) := by
  have h1 : Ideal.span (Set.range (X : Fin r → MvPolynomial (Fin r) R)) ≤
      Ideal.comap (aeval Φ) (mvpolyIdealFinsetDef_10 (R := R) Finsupp.degree m 1) := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨i, rfl⟩
    refine Ideal.mem_comap.2 ?_
    rw [aeval_X]
    exact finsupp_mem_of_mvpoly_lem (hΦ i)
  refine (Ideal.pow_right_mono h1 m).trans ((Ideal.le_comap_pow _ m).trans (Ideal.comap_mono ?_))
  simpa using ideal_le_lem_4 (R := R) Finsupp.degree m 1 m

private def AuxNs6403 (f : (Fin r →₀ ℕ) →+ ℕ) (m : ℕ) (α : Fin r →₀ ℕ)
    (a : MvPolynomial (Fin r) R) : Prop :=
  a - monomial α 1 ∈ mvpolyIdealFinsetDef_10 f m (f α + 1)

private theorem AuxNs6403.aux_sym_208 {f : (Fin r →₀ ℕ) →+ ℕ} {m : ℕ} {α : Fin r →₀ ℕ}
    {a : MvPolynomial (Fin r) R} (h : AuxNs6403 f m α a) : a ∈ mvpolyIdealFinsetDef_10 f m (f α) := by
  have := add_mem (aux_le_lem_6794 f m (Nat.le_succ _) h) (aux_mem_lem_2087 f m α)
  rwa [sub_add_cancel] at this

private theorem AuxNs6403.mul {f : (Fin r →₀ ℕ) →+ ℕ} {m : ℕ} {α β : Fin r →₀ ℕ}
    {a b : MvPolynomial (Fin r) R} (ha : AuxNs6403 f m α a) (hb : AuxNs6403 f m β b) :
    AuxNs6403 f m (α + β) (a * b) := by
  have e : a * b - monomial (α + β) (1 : R) =
      (a - monomial α 1) * b + monomial α 1 * (b - monomial β 1) := by
    rw [show monomial (α + β) (1 : R) = monomial α 1 * monomial β 1 by
      rw [monomial_mul_monomial, one_mul]]
    ring
  unfold AuxNs6403
  rw [e, map_add]
  exact add_mem
    (aux_le_lem_6794 f m (by omega) (aux_le_lem_9404 f m _ _ (Ideal.mul_mem_mul ha hb.aux_sym_208)))
    (aux_le_lem_6794 f m (by omega)
      (aux_le_lem_9404 f m _ _ (Ideal.mul_mem_mul (aux_mem_lem_2087 f m α) hb)))

private theorem aux_lem_31477 (f : (Fin r →₀ ℕ) →+ ℕ) (m : ℕ) :
    AuxNs6403 (R := R) f m 0 1 := by
  unfold AuxNs6403
  rw [← C_apply, C_1, sub_self]
  exact zero_mem _

private theorem sum_prod_mem_of_mvpoly_lem_4 {ι : Type} (f : (Fin r →₀ ℕ) →+ ℕ) (m : ℕ) (s : Finset ι)
    (α : ι → Fin r →₀ ℕ) (a : ι → MvPolynomial (Fin r) R) (h : ∀ i ∈ s, AuxNs6403 f m (α i) (a i)) :
    AuxNs6403 f m (∑ i ∈ s, α i) (∏ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using aux_lem_31477 f m
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.prod_insert hj]
    exact (h j (Finset.mem_insert_self j s)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private theorem AuxNs6403.pow {f : (Fin r →₀ ℕ) →+ ℕ} {m : ℕ} {α : Fin r →₀ ℕ}
    {a : MvPolynomial (Fin r) R} (h : AuxNs6403 f m α a) (n : ℕ) :
    AuxNs6403 f m (n • α) (a ^ n) := by
  simpa [Finset.sum_const, Finset.prod_const] using
    sum_prod_mem_of_mvpoly_lem_4 f m (Finset.range n) (fun _ => α) (fun _ => a) fun _ _ => h

private def aux_sym_3754 (i₁ : Fin r) : (Fin r →₀ ℕ) →+ ℕ :=
  Finsupp.weight fun i => if i = i₁ then 0 else 1

private theorem aux_eq_lem_13457 (i₁ : Fin r) (ν : Fin r →₀ ℕ) :
    aux_sym_3754 i₁ ν + ν i₁ = ν.degree := by
  classical
  rw [aux_sym_3754, Finsupp.weight_eq_sum, Finsupp.degree_eq_sum,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i₁),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i₁),
    Finset.sum_congr rfl (g := fun i => ν i) fun i hi => by
      simp [Finset.ne_of_mem_erase hi]]
  simp [add_comm]

private def finsuppDef_24 (K : ℕ) (i₁ i₂ : Fin r) : (Fin r →₀ ℕ) →+ ℕ :=
  K • aux_sym_3754 i₁ + Finsupp.applyAddHom i₂

private theorem aux_eq_lem_4122 (K : ℕ) (i₁ i₂ : Fin r) (ν : Fin r →₀ ℕ) :
    finsuppDef_24 K i₁ i₂ ν = K * aux_sym_3754 i₁ ν + ν i₂ := by
  simp [finsuppDef_24]

private theorem finsupp_eq_lem_56 (K : ℕ) (i₁ i₂ i : Fin r) :
    finsuppDef_24 K i₁ i₂ (Finsupp.single i 1) =
      K * (if i = i₁ then 0 else 1) + if i = i₂ then 1 else 0 := by
  classical
  rw [aux_eq_lem_4122, aux_sym_3754, Finsupp.weight_single, one_smul, Finsupp.single_apply]

private theorem aux_le_lem_10132 {m : ℕ} {i₁ i₂ : Fin r} {ν μ : Fin r →₀ ℕ} (hν : ν.degree < m)
    (h : ¬ auxDef_9223 i₁ i₂ ν μ) : finsuppDef_24 (m + 2) i₁ i₂ ν ≤ finsuppDef_24 (m + 2) i₁ i₂ μ := by
  rw [aux_eq_lem_4122, aux_eq_lem_4122]
  have hν' := aux_eq_lem_13457 i₁ ν
  have hμ' := aux_eq_lem_13457 i₁ μ
  have h2 := Finsupp.le_degree i₂ ν
  unfold auxDef_9223 at h
  rcases Nat.lt_or_ge (aux_sym_3754 i₁ ν) (aux_sym_3754 i₁ μ) with hlt | aux_sym_1561
  · have := Nat.mul_le_mul_left (m + 2) (Nat.succ_le_of_lt hlt)
    rw [Nat.mul_succ] at this
    omega
  · have he : aux_sym_3754 i₁ ν = aux_sym_3754 i₁ μ := by omega
    rw [he]
    omega

private theorem finsupp_aeval_of_mvpoly_lem {m : ℕ} {i₁ i₂ : Fin r}
    {Φ G Γ : Fin r → MvPolynomial (Fin r) R}
    (h12 : i₁ ≠ i₂) (hinv : mvpolyAevalDef_61 m Φ G) (hrep : AuxNs352 m i₁ i₂ G Γ) (i : Fin r) :
    AuxNs6403 (finsuppDef_24 (m + 2) i₁ i₂) m (Finsupp.single i 1) (aeval Φ (Γ i)) := by
  set f := finsuppDef_24 (m + 2) i₁ i₂ with hf
  have hX : ∀ j, X j ∈ mvpolyIdealFinsetDef_10 (R := R) f m (f (Finsupp.single j 1)) := fun j =>
    aux_mem_lem_2087 f m _
  have hG : ∀ j, aeval Φ (G j) - X j ∈ mvpolyIdealFinsetDef_10 (R := R) Finsupp.degree m m := fun j => by
    have := (hinv.2 (X j)).1
    rw [aeval_X] at this
    exact finsupp_mem_of_mvpoly_lem_3 this
  have h_step_4985 : ∀ j t, f (Finsupp.single j 1) ≥ t → aeval Φ (G j) ∈ mvpolyIdealFinsetDef_10 (R := R) f m t :=
    fun j t ht => by
      have := add_mem (finsupp_le_lem_22 f m t (hG j)) (aux_le_lem_6794 f m ht (hX j))
      rwa [sub_add_cancel] at this
  have hS : Ideal.span (G '' {i₁}ᶜ) ≤ Ideal.comap (aeval Φ) (mvpolyIdealFinsetDef_10 f m (m + 2)) := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨j, hj, rfl⟩
    refine h_step_4985 j _ ?_
    have hj' : j ≠ i₁ := hj
    rw [hf, finsupp_eq_lem_56]
    split_ifs <;> omega
  have hS2 : Ideal.span (G '' {i₁}ᶜ) ^ 2 ≤
      Ideal.comap (aeval Φ) (mvpolyIdealFinsetDef_10 f m (2 * (m + 2))) :=
    (Ideal.pow_right_mono hS 2).trans ((Ideal.le_comap_pow _ 2).trans
      (Ideal.comap_mono (ideal_le_lem_4 f m _ 2)))
  have hT : Ideal.span {G i₂} ≤ Ideal.comap (aeval Φ) (mvpolyIdealFinsetDef_10 f m (m + 3)) := by
    refine Ideal.span_le.2 ?_
    rintro _ rfl
    refine h_step_4985 i₂ _ ?_
    rw [hf, finsupp_eq_lem_56]
    split_ifs <;> omega
  have hL : ∀ t, low R r m ≤ Ideal.comap (aeval Φ) (mvpolyIdealFinsetDef_10 f m t) := fun t =>
    (ideal_finsupp_le_of_mvpoly_lem fun j => (hinv.1 j).1).trans (Ideal.comap_mono (finsupp_le_lem_22 f m t))
  have h_step_7688 : Γ i - G i ∈
      Ideal.comap (aeval Φ) (mvpolyIdealFinsetDef_10 f m (f (Finsupp.single i 1) + 1)) := by
    by_cases h1 : i = i₁
    · subst h1
      have hw : f (Finsupp.single i 1) + 1 = 1 := by
        rw [hf, finsupp_eq_lem_56]
        split_ifs <;> omega
      rw [hw]
      refine (sup_le (hS.trans (Ideal.comap_mono (aux_le_lem_6794 f m (by omega)))) (hL _))
        hrep.1
    · by_cases h2 : i = i₂
      · subst h2
        have hw : f (Finsupp.single i 1) + 1 = m + 4 := by
          rw [hf, finsupp_eq_lem_56]
          split_ifs <;> omega
        rw [hw]
        refine (sup_le (hS2.trans (Ideal.comap_mono (aux_le_lem_6794 f m (by omega)))) (hL _))
          hrep.2.1
      · have hw : f (Finsupp.single i 1) + 1 = m + 3 := by
          rw [hf, finsupp_eq_lem_56]
          split_ifs
          omega
        rw [hw]
        refine (sup_le (sup_le (hS2.trans (Ideal.comap_mono (aux_le_lem_6794 f m (by omega))))
          (hT.trans (Ideal.comap_mono (aux_le_lem_6794 f m (by omega))))) (hL _)) (hrep.2.2 i h1)
  have e : aeval Φ (Γ i) - monomial (Finsupp.single i 1) 1 =
      aeval Φ (Γ i - G i) + (aeval Φ (G i) - X i) := by
    rw [map_sub, X]
    ring
  unfold AuxNs6403
  rw [e]
  exact add_mem h_step_7688 (finsupp_le_lem_22 f m _ (hG i))

theorem aux_lem_4856 : mvpolyCoeffAevalDef := by
  intro R _ r m i₁ i₂ Φ G Γ h12 hinv hrep μ ν hν h_step_47722
  classical
  set f := finsuppDef_24 (m + 2) i₁ i₂
  have hlead : AuxNs6403 f m μ (aeval Φ (∏ i, Γ i ^ μ i)) := by
    rw [map_prod]
    have := sum_prod_mem_of_mvpoly_lem_4 f m Finset.univ (fun i => μ i • Finsupp.single i 1)
      (fun i => aeval Φ (Γ i ^ μ i)) fun i _ => by
        rw [map_pow]
        exact (finsupp_aeval_of_mvpoly_lem h12 hinv hrep i).pow (μ i)
    simpa [Finsupp.smul_single_one] using this
  have hw : f ν ≤ f μ := aux_le_lem_10132 hν h_step_47722
  have hc : (aeval Φ (∏ i, Γ i ^ μ i) - monomial μ 1).coeff ν = 0 := by
    by_contra h
    have := hlead ν (mem_support_iff.2 h) hν
    omega
  rw [coeff_sub, sub_eq_zero, coeff_monomial] at hc
  rw [hc]
  by_cases h : ν = μ
  · simp [h]
  · simp [h, Ne.symm h]

end aux_sym_5167.aux_sym_10058
