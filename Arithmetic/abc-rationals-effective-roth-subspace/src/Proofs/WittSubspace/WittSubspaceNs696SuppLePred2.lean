import Proofs.WittSubspace.WittSubspaceNs696Prime104
import Foundations.WittJets.WittJetPolynomialsPolynomialRingsEq
section

noncomputable section
namespace ExplicitBounds.WittSubspaceNs696
open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

variable {p : ℕ} {K : Type} [CommRing K] {ι : Type} {dep : ι → ℕ}

variable (p) in
private def IsSuppLePred2 (f : ι → ℤ) (v : ConvexMeasureNs106 dep) : ℤ := f v.1.1 * (p : ℤ) ^ v.1.2

private theorem witt_subspace_eq_lem_2972 (f : ι → ℤ) (a : CombinatoricsGraphNs4 dep) :
    Finsupp.weight (IsSuppLePred2 p (-f)) a = -Finsupp.weight (IsSuppLePred2 p f) a := by
  simp only [Finsupp.weight_apply, Finsupp.sum, IsSuppLePred2, Pi.neg_apply, neg_mul, smul_neg,
    Finset.sum_neg_distrib]

private theorem sum_mem_lem_474 [DecidableEq ι] (T : Finset ι) (a : CombinatoricsGraphNs4 dep) :
    Finsupp.weight (IsSuppLePred2 p fun l => if l ∈ T then (1 : ℤ) else 0) a = ∑ l ∈ T, (absDef_436 p a l :
        ℤ) := by
  induction a using Finsupp.induction_linear with
  | zero => simp [absDef_436]
  | add a b ha hb =>
    rw [map_add, ha, hb, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [absDef_436, map_add, Nat.cast_add]
  | single v k =>
    by_cases h : v.1.1 ∈ T <;>
      simp [absDef_436, IsSuppLePred2, Finsupp.weight_single, h, Finset.sum_ite_eq, mul_ite]

private theorem witt_subspace_eq_of_prime_lem_38 [Fact p.Prime] {n : ℕ} (a : CombinatoricsGraphNs4 fun _ : ι => n) :
    deg_ne_lem p 1 a = (p : ℝ) / (p : ℝ) ^ n * (Finsupp.weight (IsSuppLePred2 p (1 : ι → ℤ)) a : ℝ) := by
  induction a using Finsupp.induction_linear with
  | zero => simp [deg_ne_lem]
  | add a b ha hb => rw [witt_subspace_le_lem_1044, map_add, Int.cast_add, ha, hb]; ring
  | single v k =>
    simp only [deg_ne_lem, Finsupp.weight_single, Pi.one_apply, one_mul, val_iff_lem_160, IsSuppLePred2, nsmul_eq_mul]
    push_cast
    ring

private theorem witt_subspace_eq_zero_of_prime_supp_lem [Fact p.Prime] {f : ι → ℤ} (hf : ∀ l, 0 ≤ f l) {a : CombinatoricsGraphNs4
    dep}
    (ha : Finsupp.weight (IsSuppLePred2 p f) a ≤ 0) {v : ConvexMeasureNs106 dep} (core_arithmetic_eq_lem_15176 : v ∈
        a.support) : f v.1.1 = 0 := by
  have hp : (0 : ℤ) < (p : ℤ) ^ v.1.2 := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
  have hav : (0 : ℤ) < (a v : ℤ) := by
      exact_mod_cast Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 core_arithmetic_eq_lem_15176)
  have hle : (a v : ℤ) * (f v.1.1 * (p : ℤ) ^ v.1.2) ≤ Finsupp.weight (IsSuppLePred2 p f) a := by
    rw [Finsupp.weight_apply, Finsupp.sum]
    have := Finset.single_le_sum (f := fun w => a w • IsSuppLePred2 p f w)
      (fun w _ => nsmul_nonneg (mul_nonneg (hf _) (pow_nonneg (by positivity) _)) _) core_arithmetic_eq_lem_15176
    simpa [nsmul_eq_mul, IsSuppLePred2] using this
  by_contra coeff_ne_zero_of_val_lem
  have hf' : 0 < f v.1.1 := lt_of_le_of_ne (hf _) (Ne.symm coeff_ne_zero_of_val_lem)
  have := mul_pos hav (mul_pos hf' hp)
  linarith

private theorem witt_subspace_prop_of_prime_lem_38 [Fact p.Prime] (f : ι → ℤ) (l : ι) (m : ℕ) :
    WittJetPolynomials.LinearRecurrenceNs54 (WittJetPolynomials.mvpolyPolyDef_300 K (IsSuppLePred2 (dep := dep) p f)) (f l) m (threeSiteGhzOrWittVar p dep K l) := by
  intro j _
  by_cases hj : j < dep l
  · have h : (threeSiteGhzOrWittVar p dep K l).coeff j = X (⟨(l, j), hj⟩ : ConvexMeasureNs106 dep) := dite_eq_left hj
    rw [h]
    exact WittJetPolynomials.polynomial_rings_mem_lem_580 (R := K) (IsSuppLePred2 p f) _
  · have h0 : (threeSiteGhzOrWittVar p dep K l).coeff j = 0 := by simp [threeSiteGhzOrWittVar, hj]
    rw [h0]
    exact zero_mem _

private theorem witt_subspace_prop_of_witt_prime_lem_18 [Fact p.Prime] (f : ι → ℤ) (c : WittVector p K) (m : ℕ) :
    WittJetPolynomials.LinearRecurrenceNs54 (WittJetPolynomials.mvpolyPolyDef_300 K (IsSuppLePred2 (dep := dep) p f)) 0 m (WittVector.map (C : K →+* CoreArithmeticNs16 K dep)
        c) := by
  intro j _
  rw [WittVector.map_coeff, zero_mul]
  exact WittJetPolynomials.polynomial_rings_mem_lem_514 _ _

private theorem witt_subspace_eq_of_witt_prime_lem [Fact p.Prime] {x : WittVector p (CoreArithmeticNs16 K dep)} {f : ι → ℤ} {γ :
    ℤ} {m : ℕ}
    (h₁ : WittJetPolynomials.LinearRecurrenceNs54 (WittJetPolynomials.mvpolyPolyDef_300 K (IsSuppLePred2 p f)) γ m x)
    {γ' : ℤ} (h₂ : WittJetPolynomials.LinearRecurrenceNs54 (WittJetPolynomials.mvpolyPolyDef_300 K (IsSuppLePred2 p (-f))) γ' m x) (hγ : γ' = -γ) {j : ℕ} (hj :
        j ≤ m)
    {a : CombinatoricsGraphNs4 dep} (ha : a ∈ (x.coeff j).support) :
    Finsupp.weight (IsSuppLePred2 p f) a = γ * (p : ℤ) ^ j := by
  subst hγ
  have e₁ := WittJetPolynomials.supp_iff_of_mvpoly_poly_lem_8.1 (h₁ j hj) a ha
  have e₂ := WittJetPolynomials.supp_iff_of_mvpoly_poly_lem_8.1 (h₂ j hj) a ha
  rw [witt_subspace_eq_lem_2972] at e₂
  linarith

private theorem witt_subspace_prop_of_witt_prime_lem_6 [Fact p.Prime] {S : Type} [CommRing S] {Φ : WittJetPolynomials.FilteredRingGrading S} {s : ℤ} {m : ℕ}
    {y : WittVector p S} (hy : WittJetPolynomials.LinearRecurrenceNs54 Φ s m y) (n : ℕ) :
    WittJetPolynomials.LinearRecurrenceNs54 Φ (s * ((n - 1 : ℕ) : ℤ)) m (wittTeichmullerCoeffDef_2 p n y) := by
  have ht : WittJetPolynomials.LinearRecurrenceNs54 Φ s m (WittVector.teichmuller p (y.coeff 0)) :=
    WittJetPolynomials.LinearRecurrenceNs54.witt_teichmuller_prop_lem_4 (by simpa using hy 0 (Nat.zero_le m))
  have core_arithmetic_eq_lem_15176 : WittJetPolynomials.LinearRecurrenceNs54 Φ s m (-(y - WittVector.teichmuller p (y.coeff 0))) := by
    rw [neg_sub, sub_eq_add_neg]
    exact ht.add hy.mvpoly_poly_eq_lem_14
  unfold wittTeichmullerCoeffDef_2
  refine WittJetPolynomials.LinearRecurrenceNs54.core_arithmetic_prop_lem_8 fun i hi => ((ht.pow _).mul (core_arithmetic_eq_lem_15176.pow _)).core_arithmetic_eq_lem_216 ?_
  have hi' : i < n := Finset.mem_range.1 hi
  have e : ((n - 1 : ℕ) : ℤ) = ((n - 1 - i : ℕ) : ℤ) + (i : ℤ) := by
    rw [← Nat.cast_add]
    congr 1
    omega
  rw [e]
  ring

private theorem witt_sum_eq_of_prime_lem_4 [Fact p.Prime] {n : ℕ} {β : Type} [Fintype β] (c : β → WittVector p K)
    (l : β → ι) (f : ι → ℤ) {γ : ℤ} (hf : ∀ b, f (l b) = γ) (m : ℕ) :
    WittJetPolynomials.LinearRecurrenceNs54 (WittJetPolynomials.mvpolyPolyDef_300 K (IsSuppLePred2 p f)) γ m
      (∑ b, WittVector.map (C : K →+* CoreArithmeticNs16 K fun _ : ι => n) (c b) * threeSiteGhzOrWittVar p (fun _ : ι => n) K (l b)) :=
  WittJetPolynomials.LinearRecurrenceNs54.core_arithmetic_prop_lem_8 fun b _ =>
    ((witt_subspace_prop_of_witt_prime_lem_18 f (c b) m).mul (witt_subspace_prop_of_prime_lem_38 f (l b) m)).core_arithmetic_eq_lem_216 (by
        rw [hf, zero_add])

theorem witt_subspace_eq_lem_3132 : IsWittPrimeSuppLtPred := by
  intro p _ K _ ι n β _ c l j hj a ha
  constructor
  · intro v core_arithmetic_eq_lem_15176
    classical
    let g : ι → ℤ := fun i => if i ∈ Set.range l then 0 else 1
    have hg : ∀ i, 0 ≤ g i := fun i => by dsimp only [g]; split_ifs <;> norm_num
    have h := witt_sum_eq_of_prime_lem_4 (K := K) (n := n) c l g (γ := 0) (fun b => if_pos ⟨b, rfl⟩) j j le_rfl
    have hw := WittJetPolynomials.supp_iff_of_mvpoly_poly_lem_8.1 h a ha
    rw [zero_mul] at hw
    have h0 := witt_subspace_eq_zero_of_prime_supp_lem hg hw core_arithmetic_eq_lem_15176
    by_contra hn
    simp only [g, if_neg hn] at h0
    exact one_ne_zero h0
  · have h₁ := witt_sum_eq_of_prime_lem_4 (K := K) (n := n) c l 1 (γ := 1) (fun _ => rfl) j
    have h₂ := witt_sum_eq_of_prime_lem_4 (K := K) (n := n) c l (-1) (γ := -1) (fun _ => rfl) j
    have hw := witt_subspace_eq_of_witt_prime_lem h₁ h₂ rfl le_rfl ha
    rw [witt_subspace_eq_of_prime_lem_38, hw]
    push_cast
    ring

private theorem witt_subspace_prop_of_prime_lem_72 [Fact p.Prime] {K : Type} [Field K] (m N : ℕ) (i : Fin N) (f : Fin (N +
    1) → ℤ) :
    WittJetPolynomials.LinearRecurrenceNs54 (WittJetPolynomials.mvpolyPolyDef_300 K (IsSuppLePred2 p f)) (f 0 * m + f i.succ) m (primeDef_104 p K m N i) :=
  ((witt_subspace_prop_of_witt_prime_lem_6 (witt_subspace_prop_of_prime_lem_38 (K := K) (dep := fun _ : Fin (N + 1) => m + 1) f 0 m) (m +
      1)).mul
    (witt_subspace_prop_of_prime_lem_38 f i.succ m)).core_arithmetic_eq_lem_216 (by simp)

theorem witt_subspace_mem_lem_398 : IsPrimeSuppCoeffEqZeroPred := by
  intro p _ K _ _ m N i j hj a ha
  have key : ∀ l : Fin (N + 1), (absDef_436 p a l : ℤ) =
      ((if (0 : Fin (N + 1)) ∈ ({l} : Finset (Fin (N + 1))) then 1 else 0) * m +
        (if i.succ ∈ ({l} : Finset (Fin (N + 1))) then 1 else 0)) * (p : ℤ) ^ j := by
    intro l
    have h₁ := witt_subspace_prop_of_prime_lem_72 (p := p) (K := K) m N i fun k => if k ∈ ({l} : Finset (Fin (N +
        1))) then 1 else 0
    have h₂ := witt_subspace_prop_of_prime_lem_72 (p := p) (K := K) m N i
      (-fun k => if k ∈ ({l} : Finset (Fin (N + 1))) then 1 else 0)
    have hw := witt_subspace_eq_of_witt_prime_lem h₁ h₂ (by simp only [Pi.neg_apply]; ring) (Nat.lt_succ_iff.1 hj) ha
    rw [sum_mem_lem_474, Finset.sum_singleton] at hw
    exact hw
  have h0 : (0 : Fin (N + 1)) ≠ i.succ := (Fin.succ_ne_zero i).symm
  refine ⟨?_, ?_, fun k hk => ?_⟩
  · have h := key 0
    simp only [Finset.mem_singleton, ↓reduceIte, if_neg h0.symm, one_mul, add_zero] at h
    exact_mod_cast h
  · have h := key i.succ
    simp only [Finset.mem_singleton, ↓reduceIte, if_neg h0, zero_mul, zero_add, one_mul] at h
    exact_mod_cast h
  · have h := key k.succ
    have h1 : (0 : Fin (N + 1)) ≠ k.succ := (Fin.succ_ne_zero k).symm
    have h2 : i.succ ≠ k.succ := fun e => hk (Fin.succ_inj.1 e).symm
    simp only [Finset.mem_singleton, if_neg h1, if_neg h2, zero_mul, add_zero] at h
    exact_mod_cast h

private theorem witt_sum_eq_of_prime_lem_2 [Fact p.Prime] {n N : ℕ} (c : Fin N → WittVector p K) (u e : ι) (y :
    Fin N → ι)
    (f : ι → ℤ) (hf : ∀ k, f u = f e + f (y k)) (m : ℕ) :
    WittJetPolynomials.LinearRecurrenceNs54 (WittJetPolynomials.mvpolyPolyDef_300 K (IsSuppLePred2 p f)) (f u) m
      (threeSiteGhzOrWittVar p (fun _ : ι => n) K u - threeSiteGhzOrWittVar p (fun _ : ι => n) K e *
        ∑ k, WittVector.map (C : K →+* CoreArithmeticNs16 K fun _ : ι => n) (c k) * threeSiteGhzOrWittVar p (fun _ : ι => n) K (y
            k)) := by
  rw [sub_eq_add_neg]
  exact (witt_subspace_prop_of_prime_lem_38 f u m).add (WittJetPolynomials.LinearRecurrenceNs54.mvpoly_poly_eq_lem_14 (((witt_subspace_prop_of_prime_lem_38 f e m).mul
    (witt_sum_eq_of_prime_lem_4 (n := n) c y f (γ := f u - f e) (fun k => by linarith [hf k]) m)).core_arithmetic_eq_lem_216 (by ring)))

theorem sum_mem_lem_772 : IsWittPrimeInjNePred := by
  intro p _ K _ ι _ n N c u e y h_step_hyp_13926 hy hinj j hj a ha
  have key : ∀ T : Finset ι, (∀ k, (if u ∈ T then (1 : ℤ) else 0) =
      (if e ∈ T then 1 else 0) + (if y k ∈ T then 1 else 0)) →
      ∑ l ∈ T, (absDef_436 p a l : ℤ) = (if u ∈ T then 1 else 0) * (p : ℤ) ^ j := by
    intro T hT
    have h₁ := witt_sum_eq_of_prime_lem_2 (n := n) c u e y (fun l => if l ∈ T then (1 : ℤ) else 0) hT j
    have h₂ := witt_sum_eq_of_prime_lem_2 (n := n) c u e y (-fun l => if l ∈ T then (1 : ℤ) else 0)
      (fun k => by simp only [Pi.neg_apply]; rw [hT k]; ring) j
    rw [← sum_mem_lem_474]
    exact witt_subspace_eq_of_witt_prime_lem h₁ h₂ rfl le_rfl ha
  have hu : u ∉ Finset.univ.image y := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    exact fun k => (hy k).1
  refine ⟨fun v core_arithmetic_eq_lem_15176 => ?_, ?_, ?_⟩
  · let A : Finset ι := insert u (insert e (Finset.univ.image y))
    let g : ι → ℤ := fun l => if l ∈ A then 0 else 1
    have hg : ∀ l, 0 ≤ g l := fun l => by dsimp only [g]; split_ifs <;> norm_num
    have hyA : ∀ k, y k ∈ A := fun k =>
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
          (Finset.mem_univ _)))
    have h_abs_le_hyp_170 : u ∈ A := Finset.mem_insert_self _ _
    have h_step_hyp_44916 : e ∈ A := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    have h := witt_sum_eq_of_prime_lem_2 (n := n) c u e y g
      (fun k => by simp only [g, if_pos h_abs_le_hyp_170, if_pos h_step_hyp_44916, if_pos (hyA k), add_zero]) j j le_rfl
    have hw := WittJetPolynomials.supp_iff_of_mvpoly_poly_lem_8.1 h a ha
    simp only [g, if_pos h_abs_le_hyp_170, zero_mul] at hw
    have h0 := witt_subspace_eq_zero_of_prime_supp_lem hg hw core_arithmetic_eq_lem_15176
    by_cases hA : v.1.1 ∈ A
    · simpa [A, Finset.mem_insert, Finset.mem_image, or_assoc] using hA
    · simp only [g, if_neg hA] at h0
      exact absurd h0 one_ne_zero
  · have h := key {u, e} (fun k => by
      rw [if_pos (Finset.mem_insert_self _ _), if_pos (Finset.mem_insert_of_mem
          (Finset.mem_singleton_self _)),
        if_neg (by simp [(hy k).1, (hy k).2])]
      ring)
    rw [Finset.sum_pair h_step_hyp_13926, if_pos (Finset.mem_insert_self _ _), one_mul] at h
    exact_mod_cast h
  · have he : e ∉ insert u (Finset.univ.image y) := by
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, not_or, not_exists]
      exact ⟨h_step_hyp_13926.symm, fun k => (hy k).2⟩
    have h := key (insert u (Finset.univ.image y)) (fun k => by
      rw [if_pos (Finset.mem_insert_self _ _), if_neg he,
        if_pos (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _)))]
      ring)
    rw [Finset.sum_insert hu, Finset.sum_image (fun a _ b _ hab => hinj hab), if_pos
        (Finset.mem_insert_self _ _),
      one_mul] at h
    exact_mod_cast h

end ExplicitBounds.WittSubspaceNs696
