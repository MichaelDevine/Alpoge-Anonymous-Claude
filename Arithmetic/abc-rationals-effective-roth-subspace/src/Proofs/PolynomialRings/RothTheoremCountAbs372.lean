import Proofs.WittSubspace.RothTheoremFinrankNcardEq
import Proofs.MatrixLinear.WittSubspaceNs1048CountCardNcardAbs

noncomputable section
namespace ExplicitBounds.RothTheorem
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

section Count
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

def absDef_372 : Fin n ⊕ Fin (n - 1) → ConvexMeasureNs106 (wittPrimeDef_20 n)
  | .inl j => ⟨(0, j.1), j.2⟩
  | .inr j => ⟨(1, j.1 + 1), by have := j.2; show j.1 + 1 < n; omega⟩

def injDef_140 (hn : 1 ≤ n) : ConvexMeasureNs106 (wittPrimeDef_20 n) := ⟨(1, 0), hn⟩

theorem inj_abs_eq_lem_8 : Function.Injective (absDef_372 (n := n)) := by
  rintro (i | i) (j | j) h
  · exact congrArg Sum.inl (Fin.ext (congrArg (fun v : ConvexMeasureNs106 (wittPrimeDef_20 n) => v.1.2) h))
  · exact absurd (congrArg (fun v : ConvexMeasureNs106 (wittPrimeDef_20 n) => v.1.1) h) (by simp [absDef_372])
  · exact absurd (congrArg (fun v : ConvexMeasureNs106 (wittPrimeDef_20 n) => v.1.1) h) (by simp [absDef_372])
  · have h' : i.1 + 1 = j.1 + 1 := congrArg (fun v : ConvexMeasureNs106 (wittPrimeDef_20 n) => v.1.2) h
    exact congrArg Sum.inr (Fin.ext (by omega))

theorem abs_ne_lem_68 (hn : 1 ≤ n) (s : Fin n ⊕ Fin (n - 1)) : absDef_372 s ≠ injDef_140 hn := by
  intro h
  rcases s with j | j
  · have h' : (0 : Fin 2) = 1 := congrArg (fun v : ConvexMeasureNs106 (wittPrimeDef_20 n) => v.1.1) h
    exact absurd h' (by decide)
  · have h' : j.1 + 1 = 0 := congrArg (fun v : ConvexMeasureNs106 (wittPrimeDef_20 n) => v.1.2) h
    omega

theorem polynomial_rings_exists_lem_292 (hn : 1 ≤ n) (v : ConvexMeasureNs106 (wittPrimeDef_20 n)) (core_arithmetic_eq_lem_15176 : v ≠ injDef_140 hn) : ∃ s,
    absDef_372 s = v := by
  obtain ⟨⟨l, j⟩, hj⟩ := v
  have hj' : j < n := hj
  fin_cases l
  · exact ⟨.inl ⟨j, hj'⟩, rfl⟩
  · rcases j with _ | j
    · exact absurd rfl core_arithmetic_eq_lem_15176
    · exact ⟨.inr ⟨j, by omega⟩, rfl⟩

theorem sum_prop_lem_36 (hn : 1 ≤ n) (f : ConvexMeasureNs106 (wittPrimeDef_20 n) → ℝ) :
    ∑ v, f v = f (injDef_140 hn) + ∑ s, f (absDef_372 s) := by
  classical
  rw [← Finset.add_sum_erase _ f (Finset.mem_univ (injDef_140 hn))]
  congr 1
  have h : Finset.univ.erase (injDef_140 hn) = Finset.univ.image absDef_372 := by
    ext v
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_image, true_and]
    exact ⟨polynomial_rings_exists_lem_292 hn v, by rintro ⟨s, rfl⟩; exact abs_ne_lem_68 hn s⟩
  rw [h, Finset.sum_image fun a _ b _ hab => inj_abs_eq_lem_8 hab]

theorem sum_eq_lem_38 {σ : Type} [Fintype σ] (w : σ → ℝ) (a : σ →₀ ℕ) :
    Finsupp.weight w a = ∑ v, (a v : ℝ) * w v := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ fun i => zero_smul ℕ (w i)]
  simp [nsmul_eq_mul]

omit [Fact p.Prime] in
theorem sum_eq_lem_1596 (hn : 1 ≤ n) (ω : Fin 2 → ℝ) (a : CombinatoricsGraphNs4 (wittPrimeDef_20 n)) :
    deg_ne_lem p ω a = a (injDef_140 hn) * (ω 1 * val_iff_lem_160 p (injDef_140 hn)) +
      ∑ s, (a (absDef_372 s) : ℝ) * (ω (absDef_372 s).1.1 * val_iff_lem_160 p (absDef_372 s)) := by
  unfold deg_ne_lem
  rw [sum_eq_lem_38, sum_prop_lem_36 hn]
  rfl

theorem polynomial_rings_eq_zero_lem_154 : wittSubspaceDef_418 1 = 0 := by simp [wittSubspaceDef_418]

omit [Fact p.Prime] in
theorem polynomial_rings_eq_lem_3622 (hn : 1 ≤ n) : val_iff_lem_160 p (injDef_140 hn) = (p : ℝ) / (p : ℝ) ^ n := by
  show (p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n = _
  rw [zero_add, pow_one]

def IsPolynomialRingsLePred76 (p n : ℕ) (lam : ℝ) (s : Fin n ⊕ Fin (n - 1)) : ℝ :=
  (1 + lam * wittSubspaceDef_418 (absDef_372 s).1.1) * val_iff_lem_160 p (absDef_372 s)

theorem polynomial_rings_le_lem_698 {lam : ℝ} (val_fld_4140 : 0 ≤ lam)
    (s : Fin n ⊕ Fin (n - 1)) : 0 < IsPolynomialRingsLePred76 p n lam s := by
  have hx : 0 ≤ wittSubspaceDef_418 (absDef_372 s).1.1 := by unfold wittSubspaceDef_418; split_ifs <;> norm_num
  exact mul_pos (by nlinarith) (witt_subspace_le_lem_354 (p := p) _)

def polynomialRingsDef_396 (a : CombinatoricsGraphNs4 (wittPrimeDef_20 n)) : (Fin n ⊕ Fin (n - 1)) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun s => a (absDef_372 s)

theorem polynomial_rings_eq_lem_7444 (a : CombinatoricsGraphNs4 (wittPrimeDef_20 n)) (s : Fin n ⊕ Fin (n - 1)) :
    polynomialRingsDef_396 a s = a (absDef_372 s) := rfl

omit [Fact p.Prime] in
theorem polynomial_rings_eq_lem_3910 (hn : 1 ≤ n) (lam : ℝ) (a : CombinatoricsGraphNs4 (wittPrimeDef_20 n)) :
    Finsupp.weight (IsPolynomialRingsLePred76 p n lam) (polynomialRingsDef_396 a) =
      deg_ne_lem p 1 a - a (injDef_140 hn) * val_iff_lem_160 p (injDef_140 hn) + lam * deg_ne_lem p wittSubspaceDef_418 a := by
  rw [sum_eq_lem_38, sum_eq_lem_1596 hn 1 a, sum_eq_lem_1596 hn wittSubspaceDef_418 a]
  simp only
      [polynomial_rings_eq_lem_7444, IsPolynomialRingsLePred76, Pi.one_apply, one_mul, polynomial_rings_eq_zero_lem_154, zero_mul, mul_zero,
      zero_add]
  have h : ∀ s, (a (absDef_372 s) : ℝ) *
      ((1 + lam * wittSubspaceDef_418 (absDef_372 s).1.1) * val_iff_lem_160 p (absDef_372 s)) =
      a (absDef_372 s) * val_iff_lem_160 p (absDef_372 s) +
        lam * (a (absDef_372 s) * (wittSubspaceDef_418 (absDef_372 s).1.1 * val_iff_lem_160 p (absDef_372 s))) :=
            fun s => by ring
  rw [Finset.sum_congr rfl fun s _ => h s, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

omit [Fact p.Prime] in
theorem prod_eq_lem_210 (lam : ℝ) :
    ∏ s, IsPolynomialRingsLePred76 p n lam s = (1 + lam) ^ n * ∏ s, val_iff_lem_160 p (absDef_372 (n := n) s) := by
  simp only [IsPolynomialRingsLePred76, Finset.prod_mul_distrib]
  congr 1
  rw [Fintype.prod_sum_type]
  simp [absDef_372, wittSubspaceDef_418]

theorem card_sum_le_lem_18 (hn : 1 ≤ n) : Fintype.card (Fin n ⊕ Fin (n - 1)) = 2 * n - 1 := by
  simp only [Fintype.card_sum, Fintype.card_fin]
  omega

theorem sum_le_lem_670 {q : ℝ} (hq : 2 ≤ q) (m : ℕ) :
    ∑ j ∈ Finset.range m, q ^ (j + 1) ≤ 2 * q ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, pow_succ q m]
    have h0 : 0 ≤ q ^ m := pow_nonneg (by linarith) m
    nlinarith

theorem sum_le_lem_1000 (hn : 1 ≤ n) {lam : ℝ} (val_fld_4140 : 0 ≤ lam) :
    ∑ s, IsPolynomialRingsLePred76 p n lam s ≤ 2 * (2 + lam) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hpn : 0 < (p : ℝ) ^ n := pow_pos (by linarith) n
  have hA : ∑ j : Fin n, (p : ℝ) ^ (j.1 + 1) / (p : ℝ) ^ n ≤ 2 := by
    rw [← Finset.sum_div, div_le_iff₀ hpn, Fin.sum_univ_eq_sum_range (fun j => (p : ℝ) ^ (j + 1)) n]
    exact sum_le_lem_670 hp2 n
  have hB : ∑ j : Fin (n - 1), (p : ℝ) ^ (j.1 + 1 + 1) / (p : ℝ) ^ n ≤ 2 := by
    rw [← Finset.sum_div, div_le_iff₀ hpn, Fin.sum_univ_eq_sum_range
        (fun j => (p : ℝ) ^ (j + 1 + 1)) (n - 1)]
    have h1 : ∑ j ∈ Finset.range (n - 1), (p : ℝ) ^ (j + 1 + 1) =
        p * ∑ j ∈ Finset.range (n - 1), (p : ℝ) ^ (j + 1) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    have h2 : (p : ℝ) ^ n = p * (p : ℝ) ^ (n - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    rw [h1, h2]
    nlinarith [sum_le_lem_670 hp2 (n - 1)]
  rw [Fintype.sum_sum_type]
  have eA : ∑ j : Fin n, IsPolynomialRingsLePred76 p n lam (.inl j) = (1 + lam) * ∑ j : Fin n, (p : ℝ) ^ (j.1 + 1) /
      (p : ℝ) ^ n := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by simp [IsPolynomialRingsLePred76, absDef_372, wittSubspaceDef_418, val_iff_lem_160]
  have eB : ∑ j : Fin (n - 1), IsPolynomialRingsLePred76 p n lam (.inr j) = ∑ j : Fin (n - 1), (p : ℝ) ^
      (j.1 + 1 + 1) / (p : ℝ) ^ n :=
    Finset.sum_congr rfl fun j _ => by simp [IsPolynomialRingsLePred76, absDef_372, wittSubspaceDef_418, val_iff_lem_160]
  rw [eA, eB]
  nlinarith


theorem polynomial_rings_eq_lem_1736 (hn : 1 ≤ n) {a b : CombinatoricsGraphNs4 (wittPrimeDef_20 n)} {γ : ℝ} (ha : deg_ne_lem p 1 a = γ)
    (hb : deg_ne_lem p 1 b = γ) (h : polynomialRingsDef_396 a = polynomialRingsDef_396 b) : a = b := by
  have hs : ∀ s, a (absDef_372 s) = b (absDef_372 s) := fun s => DFunLike.congr_fun h s
  ext v
  by_cases core_arithmetic_eq_lem_15176 : v = injDef_140 hn
  · subst core_arithmetic_eq_lem_15176
    have e1 := sum_eq_lem_1596 (p := p) hn 1 a
    have e2 := sum_eq_lem_1596 (p := p) hn 1 b
    simp only [hs, Pi.one_apply, one_mul] at e1 e2
    have hd := witt_subspace_le_lem_354 (p := p) (injDef_140 hn)
    have h' : (a (injDef_140 hn) : ℝ) * val_iff_lem_160 p (injDef_140 hn) = b (injDef_140 hn) * val_iff_lem_160 p (injDef_140 hn) := by linarith
    exact_mod_cast mul_right_cancel₀ hd.ne' h'
  · obtain ⟨s, rfl⟩ := polynomial_rings_exists_lem_292 hn v core_arithmetic_eq_lem_15176
    exact hs s

theorem ncard_prod_le_lem_2 (hn : 1 ≤ n) {lam : ℝ} (val_fld_4140 : 0 ≤ lam) (e ν : ℕ) :
    ((IsAbsLtPred22 p n e ν).ncard : ℝ) ≤ ((e : ℝ) + lam * ν + 2 * (2 + lam)) ^ (2 * n - 1) /
      ((2 * n - 1).factorial * ((1 + lam) ^ n * ∏ s, val_iff_lem_160 p (absDef_372 (n := n) s))) := by
  have hw := polynomial_rings_le_lem_698 (p := p) (n := n) val_fld_4140
  have hT : 0 ≤ (e : ℝ) + lam * ν := by
    have := mul_nonneg val_fld_4140 (Nat.cast_nonneg (α := ℝ) ν)
    have := Nat.cast_nonneg (α := ℝ) e
    linarith
  have h1 :
      (IsAbsLtPred22 p n e ν).ncard ≤
      {b : (Fin n ⊕ Fin (n - 1)) →₀ ℕ | Finsupp.weight (IsPolynomialRingsLePred76 p n lam) b ≤ (e : ℝ) + lam
      * ν}.ncard := by
    refine Set.ncard_le_ncard_of_injOn polynomialRingsDef_396 ?_ ?_ (card_ncard_abs_le_lem_4 hw _)
    · rintro a ⟨polynomial_rings_lt_lem_106, matrix_linear_eq_lem_2406⟩
      change Finsupp.weight (IsPolynomialRingsLePred76 p n lam) (polynomialRingsDef_396 a) ≤ (e : ℝ) + lam * ν
      rw [polynomial_rings_eq_lem_3910 hn, polynomial_rings_lt_lem_106]
      have h0 : 0 ≤ (a (injDef_140 hn) : ℝ) * val_iff_lem_160 p (injDef_140 hn) :=
        mul_nonneg (Nat.cast_nonneg _) (witt_subspace_le_lem_354 (p := p) _).le
      have h2 : lam * deg_ne_lem p wittSubspaceDef_418 a ≤ lam * ν := mul_le_mul_of_nonneg_left matrix_linear_eq_lem_2406.le val_fld_4140
      linarith
    · rintro a ⟨ha, -⟩ b ⟨hb, -⟩ hab
      exact polynomial_rings_eq_lem_1736 hn ha hb hab
  have h2 := matrix_linear_prop_of_poly_inj_lem hw hT
  rw [card_sum_le_lem_18 hn, prod_eq_lem_210] at h2
  refine (Nat.cast_le.2 h1).trans (h2.trans ?_)
  have hS : 0 ≤ ∑ s, IsPolynomialRingsLePred76 p n lam s := Finset.sum_nonneg fun s _ => (hw s).le
  have val_fld_1682 : 0 < 1 + lam := by linarith
  have hP : 0 < ∏ s, val_iff_lem_160 p (absDef_372 (n := n) s) := Finset.prod_pos fun s _ => witt_subspace_le_lem_354 (p := p) _
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact pow_le_pow_left₀ (by linarith) (by linarith [sum_le_lem_1000 (p := p) hn val_fld_4140]) _

def IsSumLePred34 (p : ℕ) (hn : 1 ≤ n) (e : ℕ) (b : (Fin n ⊕ Fin (n - 1)) →₀ ℕ) : CombinatoricsGraphNs4 (wittPrimeDef_20 n) :=
  Finsupp.single (injDef_140 hn) (e * p ^ (n - 1) - ∑ s, b s * p ^ (absDef_372 s).1.2)
      + Finsupp.mapDomain absDef_372 b

omit [Fact p.Prime] in
theorem polynomial_rings_eq_lem_6842 (hn : 1 ≤ n) (e : ℕ) (b : (Fin n ⊕ Fin (n - 1)) →₀ ℕ)
    (s : Fin n ⊕ Fin (n - 1)) : IsSumLePred34 p hn e b (absDef_372 s) = b s := by
  rw [IsSumLePred34, Finsupp.add_apply, Finsupp.single_eq_of_ne (abs_ne_lem_68 hn s), zero_add]
  exact Finsupp.mapDomain_apply_of_injective inj_abs_eq_lem_8 b s

omit [Fact p.Prime] in
theorem sum_eq_lem_868 (hn : 1 ≤ n) (e : ℕ) (b : (Fin n ⊕ Fin (n - 1)) →₀ ℕ) :
    IsSumLePred34 p hn e b (injDef_140 hn) = e * p ^ (n - 1) - ∑ s, b s * p ^ (absDef_372 s).1.2 := by
  rw [IsSumLePred34, Finsupp.add_apply, Finsupp.single_eq_same,
    Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨s, hs⟩; exact abs_ne_lem_68 hn s hs),
        add_zero]

theorem polynomial_rings_eq_lem_4748 (hn : 1 ≤ n) (e : ℕ) (b : (Fin n ⊕ Fin (n - 1)) →₀ ℕ)
    (hb : Finsupp.weight (fun s => val_iff_lem_160 p (absDef_372 s)) b < e) : deg_ne_lem p 1
        (IsSumLePred34 p hn e b) = e := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hpn : (p : ℝ) ^ n = p * (p : ℝ) ^ (n - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have key : ∑ s, (b s : ℝ) * val_iff_lem_160 p (absDef_372 s) =
      p * ((∑ s, b s * p ^ (absDef_372 s).1.2 : ℕ) : ℝ) / (p : ℝ) ^ n := by
    push_cast
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun s _ => ?_
    show (b s : ℝ) * ((p : ℝ) ^ ((absDef_372 s).1.2 + 1) / (p : ℝ) ^ n) = _
    rw [pow_succ]
    ring
  rw [sum_eq_lem_38, key] at hb
  have hM : ∑ s, b s * p ^ (absDef_372 s).1.2 ≤ e * p ^ (n - 1) := by
    have h1 := (div_lt_iff₀ (pow_pos hp n)).1 hb
    rw [hpn] at h1
    have h2 : (p : ℝ) * ((∑ s, b s * p ^ (absDef_372 s).1.2 : ℕ) : ℝ) < p *
        ((e : ℝ) * (p : ℝ) ^ (n - 1)) := by
      linarith
    exact_mod_cast (lt_of_mul_lt_mul_left h2 hp.le).le
  rw [sum_eq_lem_1596 hn 1, sum_eq_lem_868]
  simp only [polynomial_rings_eq_lem_6842, Pi.one_apply, one_mul]
  rw [key, Nat.cast_sub hM, polynomial_rings_eq_lem_3622, hpn]
  push_cast
  field_simp
  ring

theorem prod_prop_lem_44 (hn : 1 ≤ n) (e : ℕ) (he : 0 < e) :
    (e : ℝ) ^ (2 * n - 1) / ((2 * n - 1).factorial * ∏ s, val_iff_lem_160 p (absDef_372 (n := n) s)) ≤
      (absDef_498 p n e).ncard := by
  have hw : ∀ s, 0 < val_iff_lem_160 p (absDef_372 (n := n) s) := fun s => witt_subspace_le_lem_354 (p := p) _
  have h1 := card_ncard_abs_le_lem_8 hw (T := (e : ℝ)) (by exact_mod_cast he)
  rw [card_sum_le_lem_18 hn] at h1
  refine h1.trans (Nat.cast_le.2 ?_)
  refine Set.ncard_le_ncard_of_injOn (IsSumLePred34 p hn e) (fun b hb => polynomial_rings_eq_lem_4748 hn e b hb) ?_
    ((abs_le_lem_1396 (p := p) (dep := wittPrimeDef_20 n) (e : ℝ)).subset fun a (ha : deg_ne_lem p 1 a = e) => ha.le)
  intro b _ b' _ h
  ext s
  rw [← polynomial_rings_eq_lem_6842 (p := p) hn e b s, h, polynomial_rings_eq_lem_6842]

theorem ncard_lt_lem_8 (hn : 1 ≤ n) {d e ν : ℕ} {lam : ℝ} (he : 0 < e) (val_fld_4140 : 0 ≤ lam)
    (h : (d : ℝ) * ((e : ℝ) + lam * ν + 2 * (2 + lam)) ^ (2 * n) < (1 + lam) ^ n * (e : ℝ) ^
        (2 * n)) :
    d * (IsAbsLtPred22 p n e ν).ncard < (absDef_498 p n e).ncard := by
  have mvpoly_poly_ideal_exists_lem_42 := ncard_prod_le_lem_2 (p := p) hn val_fld_4140 e ν
  have polynomial_rings_le_of_mvpoly_poly_lem_152 := prod_prop_lem_44 (p := p) hn e he
  obtain ⟨E, hE⟩ : ∃ E, E = (e : ℝ) + lam * ν + 2 * (2 + lam) := ⟨_, rfl⟩
  rw [← hE] at h mvpoly_poly_ideal_exists_lem_42
  have matrix_linear_eq_zero_lem_1192 : (0 : ℝ) < e := by exact_mod_cast he
  have heE : (e : ℝ) ≤ E := by
    have := mul_nonneg val_fld_4140 (Nat.cast_nonneg (α := ℝ) ν)
    linarith
  have hEpos : 0 < E := matrix_linear_eq_zero_lem_1192.trans_le heE
  have val_fld_1682 : 0 < 1 + lam := by linarith
  have hN : 2 * n = (2 * n - 1) + 1 := by omega
  have h' : (d : ℝ) * E ^ (2 * n - 1) < (1 + lam) ^ n * (e : ℝ) ^ (2 * n - 1) := by
    rw [hN, pow_succ, pow_succ] at h
    have h2 : (1 + lam) ^ n * (e : ℝ) ^ (2 * n - 1) * e ≤ (1 + lam) ^ n * (e : ℝ) ^
        (2 * n - 1) * E :=
      mul_le_mul_of_nonneg_left heE (mul_nonneg (pow_pos val_fld_1682 n).le (pow_nonneg matrix_linear_eq_zero_lem_1192.le _))
    have h3 : (d : ℝ) * E ^ (2 * n - 1) * E < (1 + lam) ^ n * (e : ℝ) ^ (2 * n - 1) * E :=
      calc (d : ℝ) * E ^ (2 * n - 1) * E = d * (E ^ (2 * n - 1) * E) := by ring
        _ < (1 + lam) ^ n * ((e : ℝ) ^ (2 * n - 1) * e) := h
        _ = (1 + lam) ^ n * (e : ℝ) ^ (2 * n - 1) * e := by ring
        _ ≤ _ := h2
    exact lt_of_mul_lt_mul_right h3 hEpos.le
  have hP : 0 < ∏ s, val_iff_lem_160 p (absDef_372 (n := n) s) := Finset.prod_pos fun s _ => witt_subspace_le_lem_354 (p := p) _
  have hF : (0 : ℝ) < (2 * n - 1).factorial := by exact_mod_cast Nat.factorial_pos _
  have hmid : (d : ℝ) *
      (E ^ (2 * n - 1) /
      ((2 * n - 1).factorial * ((1 + lam) ^ n * ∏ s, val_iff_lem_160 p (absDef_372 (n := n) s)))) <
      (e : ℝ) ^ (2 * n - 1) / ((2 * n - 1).factorial * ∏ s, val_iff_lem_160 p (absDef_372 (n := n) s)) := by
    rw [← mul_div_assoc, div_lt_div_iff₀ (by positivity) (by positivity)]
    have h4 := mul_lt_mul_of_pos_right h' (mul_pos hF hP)
    nlinarith
  have hfin : ((d * (IsAbsLtPred22 p n e ν).ncard : ℕ) : ℝ) < (absDef_498 p n e).ncard := by
    push_cast
    exact (mul_le_mul_of_nonneg_left mvpoly_poly_ideal_exists_lem_42 (Nat.cast_nonneg d)).trans_lt (hmid.trans_le polynomial_rings_le_of_mvpoly_poly_lem_152)
  exact_mod_cast hfin

end Count

theorem polynomial_rings_eq_lem_6966 : IsWittSubspaceLePred204 := by
  intro n d e ν lam hn he val_fld_4140 h
  exact witt_subspace_prop_of_prime_ncard_lem_2 n d e ν fun p _ => ncard_lt_lem_8 (p := p) hn he val_fld_4140 h

end ExplicitBounds.RothTheorem

end
