import Proofs.WittVector.WittMvpolyFinrankEq2
import Proofs.MvPolynomial.MvpolyFinrankSubmoduleLe

noncomputable section
namespace aux_sym_4781.AuxNs6450
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

section Count
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

def auxDef_9159 : Fin n ⊕ Fin (n - 1) → aux_sym_384 (auxDef_9200 n)
  | .inl j => ⟨(0, j.1), j.2⟩
  | .inr j => ⟨(1, j.1 + 1), by have := j.2; show j.1 + 1 < n; omega⟩

def auxDef_13642 (hn : 1 ≤ n) : aux_sym_384 (auxDef_9200 n) := ⟨(1, 0), hn⟩

theorem aux_injective_lem_86 : Function.Injective (auxDef_9159 (n := n)) := by
  rintro (i | i) (j | j) h
  · exact congrArg Sum.inl (Fin.ext (congrArg (fun v : aux_sym_384 (auxDef_9200 n) => v.1.2) h))
  · exact absurd (congrArg (fun v : aux_sym_384 (auxDef_9200 n) => v.1.1) h) (by simp [auxDef_9159])
  · exact absurd (congrArg (fun v : aux_sym_384 (auxDef_9200 n) => v.1.1) h) (by simp [auxDef_9159])
  · have h' : i.1 + 1 = j.1 + 1 := congrArg (fun v : aux_sym_384 (auxDef_9200 n) => v.1.2) h
    exact congrArg Sum.inr (Fin.ext (by omega))

theorem aux_sym_10047 (hn : 1 ≤ n) (s : Fin n ⊕ Fin (n - 1)) : auxDef_9159 s ≠ auxDef_13642 hn := by
  intro h
  rcases s with j | j
  · have h' : (0 : Fin 2) = 1 := congrArg (fun v : aux_sym_384 (auxDef_9200 n) => v.1.1) h
    exact absurd h' (by decide)
  · have h' : j.1 + 1 = 0 := congrArg (fun v : aux_sym_384 (auxDef_9200 n) => v.1.2) h
    omega

theorem aux_eq_lem_5728 (hn : 1 ≤ n) (v : aux_sym_384 (auxDef_9200 n)) (aux_sym_6589 : v ≠ auxDef_13642 hn) : ∃ s,
    auxDef_9159 s = v := by
  obtain ⟨⟨l, j⟩, hj⟩ := v
  have hj' : j < n := hj
  fin_cases l
  · exact ⟨.inl ⟨j, hj'⟩, rfl⟩
  · rcases j with _ | j
    · exact absurd rfl aux_sym_6589
    · exact ⟨.inr ⟨j, by omega⟩, rfl⟩

theorem sum_eq_lem_297 (hn : 1 ≤ n) (f : aux_sym_384 (auxDef_9200 n) → ℝ) :
    ∑ v, f v = f (auxDef_13642 hn) + ∑ s, f (auxDef_9159 s) := by
  classical
  rw [← Finset.add_sum_erase _ f (Finset.mem_univ (auxDef_13642 hn))]
  congr 1
  have h : Finset.univ.erase (auxDef_13642 hn) = Finset.univ.image auxDef_9159 := by
    ext v
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_image, true_and]
    exact ⟨aux_eq_lem_5728 hn v, by rintro ⟨s, rfl⟩; exact aux_sym_10047 hn s⟩
  rw [h, Finset.sum_image fun a _ b _ hab => aux_injective_lem_86 hab]

theorem sum_lem_8 {σ : Type} [Fintype σ] (w : σ → ℝ) (a : σ →₀ ℕ) :
    Finsupp.weight w a = ∑ v, (a v : ℝ) * w v := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ fun i => zero_smul ℕ (w i)]
  simp [nsmul_eq_mul]

omit [Fact p.Prime] in
theorem sum_eq_lem_551 (hn : 1 ≤ n) (ω : Fin 2 → ℝ) (a : aux_sym_87 (auxDef_9200 n)) :
    aux_sym_377 p ω a = a (auxDef_13642 hn) * (ω 1 * aux_sym_3308 p (auxDef_13642 hn)) +
      ∑ s, (a (auxDef_9159 s) : ℝ) * (ω (auxDef_9159 s).1.1 * aux_sym_3308 p (auxDef_9159 s)) := by
  unfold aux_sym_377
  rw [sum_lem_8, sum_eq_lem_297 hn]
  rfl

theorem aux_eq_zero_lem_578 : auxDef_4983 1 = 0 := by simp [auxDef_4983]

omit [Fact p.Prime] in
theorem aux_eq_lem_8095 (hn : 1 ≤ n) : aux_sym_3308 p (auxDef_13642 hn) = (p : ℝ) / (p : ℝ) ^ n := by
  show (p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n = _
  rw [zero_add, pow_one]

def auxDef_5630 (p n : ℕ) (lam : ℝ) (s : Fin n ⊕ Fin (n - 1)) : ℝ :=
  (1 + lam * auxDef_4983 (auxDef_9159 s).1.1) * aux_sym_3308 p (auxDef_9159 s)

theorem aux_lt_lem_499 {lam : ℝ} (aux_sym_6910 : 0 ≤ lam)
    (s : Fin n ⊕ Fin (n - 1)) : 0 < auxDef_5630 p n lam s := by
  have hx : 0 ≤ auxDef_4983 (auxDef_9159 s).1.1 := by unfold auxDef_4983; split_ifs <;> norm_num
  exact mul_pos (by nlinarith) (aux_lt_lem_377 (p := p) _)

def finsuppDef_18 (a : aux_sym_87 (auxDef_9200 n)) : (Fin n ⊕ Fin (n - 1)) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun s => a (auxDef_9159 s)

theorem aux_eq_lem_16649 (a : aux_sym_87 (auxDef_9200 n)) (s : Fin n ⊕ Fin (n - 1)) :
    finsuppDef_18 a s = a (auxDef_9159 s) := rfl

omit [Fact p.Prime] in
theorem finsupp_lem_38 (hn : 1 ≤ n) (lam : ℝ) (a : aux_sym_87 (auxDef_9200 n)) :
    Finsupp.weight (auxDef_5630 p n lam) (finsuppDef_18 a) =
      aux_sym_377 p 1 a - a (auxDef_13642 hn) * aux_sym_3308 p (auxDef_13642 hn) + lam * aux_sym_377 p auxDef_4983 a := by
  rw [sum_lem_8, sum_eq_lem_551 hn 1 a, sum_eq_lem_551 hn auxDef_4983 a]
  simp only
      [aux_eq_lem_16649, auxDef_5630, Pi.one_apply, one_mul, aux_eq_zero_lem_578, zero_mul, mul_zero,
      zero_add]
  have h : ∀ s, (a (auxDef_9159 s) : ℝ) *
      ((1 + lam * auxDef_4983 (auxDef_9159 s).1.1) * aux_sym_3308 p (auxDef_9159 s)) =
      a (auxDef_9159 s) * aux_sym_3308 p (auxDef_9159 s) +
        lam * (a (auxDef_9159 s) * (auxDef_4983 (auxDef_9159 s).1.1 * aux_sym_3308 p (auxDef_9159 s))) :=
            fun s => by ring
  rw [Finset.sum_congr rfl fun s _ => h s, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

omit [Fact p.Prime] in
theorem prod_eq_lem_58 (lam : ℝ) :
    ∏ s, auxDef_5630 p n lam s = (1 + lam) ^ n * ∏ s, aux_sym_3308 p (auxDef_9159 (n := n) s) := by
  simp only [auxDef_5630, Finset.prod_mul_distrib]
  congr 1
  rw [Fintype.prod_sum_type]
  simp [auxDef_9159, auxDef_4983]

theorem card_eq_lem_16 (hn : 1 ≤ n) : Fintype.card (Fin n ⊕ Fin (n - 1)) = 2 * n - 1 := by
  simp only [Fintype.card_sum, Fintype.card_fin]
  omega

theorem sum_le_lem_200 {q : ℝ} (hq : 2 ≤ q) (m : ℕ) :
    ∑ j ∈ Finset.range m, q ^ (j + 1) ≤ 2 * q ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, pow_succ q m]
    have h0 : 0 ≤ q ^ m := pow_nonneg (by linarith) m
    nlinarith

theorem sum_le_lem_294 (hn : 1 ≤ n) {lam : ℝ} (aux_sym_6910 : 0 ≤ lam) :
    ∑ s, auxDef_5630 p n lam s ≤ 2 * (2 + lam) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hpn : 0 < (p : ℝ) ^ n := pow_pos (by linarith) n
  have hA : ∑ j : Fin n, (p : ℝ) ^ (j.1 + 1) / (p : ℝ) ^ n ≤ 2 := by
    rw [← Finset.sum_div, div_le_iff₀ hpn, Fin.sum_univ_eq_sum_range (fun j => (p : ℝ) ^ (j + 1)) n]
    exact sum_le_lem_200 hp2 n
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
    nlinarith [sum_le_lem_200 hp2 (n - 1)]
  rw [Fintype.sum_sum_type]
  have eA : ∑ j : Fin n, auxDef_5630 p n lam (.inl j) = (1 + lam) * ∑ j : Fin n, (p : ℝ) ^ (j.1 + 1) /
      (p : ℝ) ^ n := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by simp [auxDef_5630, auxDef_9159, auxDef_4983, aux_sym_3308]
  have eB : ∑ j : Fin (n - 1), auxDef_5630 p n lam (.inr j) = ∑ j : Fin (n - 1), (p : ℝ) ^
      (j.1 + 1 + 1) / (p : ℝ) ^ n :=
    Finset.sum_congr rfl fun j _ => by simp [auxDef_5630, auxDef_9159, auxDef_4983, aux_sym_3308]
  rw [eA, eB]
  nlinarith


theorem aux_eq_lem_4147 (hn : 1 ≤ n) {a b : aux_sym_87 (auxDef_9200 n)} {γ : ℝ} (ha : aux_sym_377 p 1 a = γ)
    (hb : aux_sym_377 p 1 b = γ) (h : finsuppDef_18 a = finsuppDef_18 b) : a = b := by
  have hs : ∀ s, a (auxDef_9159 s) = b (auxDef_9159 s) := fun s => DFunLike.congr_fun h s
  ext v
  by_cases aux_sym_6589 : v = auxDef_13642 hn
  · subst aux_sym_6589
    have e1 := sum_eq_lem_551 (p := p) hn 1 a
    have e2 := sum_eq_lem_551 (p := p) hn 1 b
    simp only [hs, Pi.one_apply, one_mul] at e1 e2
    have hd := aux_lt_lem_377 (p := p) (auxDef_13642 hn)
    have h' : (a (auxDef_13642 hn) : ℝ) * aux_sym_3308 p (auxDef_13642 hn) = b (auxDef_13642 hn) * aux_sym_3308 p (auxDef_13642 hn) := by linarith
    exact_mod_cast mul_right_cancel₀ hd.ne' h'
  · obtain ⟨s, rfl⟩ := aux_eq_lem_5728 hn v aux_sym_6589
    exact hs s

theorem prod_le_lem_9 (hn : 1 ≤ n) {lam : ℝ} (aux_sym_6910 : 0 ≤ lam) (e ν : ℕ) :
    ((auxDef_8923 p n e ν).ncard : ℝ) ≤ ((e : ℝ) + lam * ν + 2 * (2 + lam)) ^ (2 * n - 1) /
      ((2 * n - 1).factorial * ((1 + lam) ^ n * ∏ s, aux_sym_3308 p (auxDef_9159 (n := n) s))) := by
  have hw := aux_lt_lem_499 (p := p) (n := n) aux_sym_6910
  have hT : 0 ≤ (e : ℝ) + lam * ν := by
    have := mul_nonneg aux_sym_6910 (Nat.cast_nonneg (α := ℝ) ν)
    have := Nat.cast_nonneg (α := ℝ) e
    linarith
  have h1 :
      (auxDef_8923 p n e ν).ncard ≤
      {b : (Fin n ⊕ Fin (n - 1)) →₀ ℕ | Finsupp.weight (auxDef_5630 p n lam) b ≤ (e : ℝ) + lam
      * ν}.ncard := by
    refine Set.ncard_le_ncard_of_injOn finsuppDef_18 ?_ ?_ (finsupp_le_lem_16 hw _)
    · rintro a ⟨aux_sym_4153, aux_sym_2090⟩
      change Finsupp.weight (auxDef_5630 p n lam) (finsuppDef_18 a) ≤ (e : ℝ) + lam * ν
      rw [finsupp_lem_38 hn, aux_sym_4153]
      have h0 : 0 ≤ (a (auxDef_13642 hn) : ℝ) * aux_sym_3308 p (auxDef_13642 hn) :=
        mul_nonneg (Nat.cast_nonneg _) (aux_lt_lem_377 (p := p) _).le
      have h2 : lam * aux_sym_377 p auxDef_4983 a ≤ lam * ν := mul_le_mul_of_nonneg_left aux_sym_2090.le aux_sym_6910
      linarith
    · rintro a ⟨ha, -⟩ b ⟨hb, -⟩ hab
      exact aux_eq_lem_4147 hn ha hb hab
  have h2 := aux_le_lem_100 hw hT
  rw [card_eq_lem_16 hn, prod_eq_lem_58] at h2
  refine (Nat.cast_le.2 h1).trans (h2.trans ?_)
  have hS : 0 ≤ ∑ s, auxDef_5630 p n lam s := Finset.sum_nonneg fun s _ => (hw s).le
  have aux_sym_2961 : 0 < 1 + lam := by linarith
  have hP : 0 < ∏ s, aux_sym_3308 p (auxDef_9159 (n := n) s) := Finset.prod_pos fun s _ => aux_lt_lem_377 (p := p) _
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact pow_le_pow_left₀ (by linarith) (by linarith [sum_le_lem_294 (p := p) hn aux_sym_6910]) _

def finsuppSumDef_7 (p : ℕ) (hn : 1 ≤ n) (e : ℕ) (b : (Fin n ⊕ Fin (n - 1)) →₀ ℕ) : aux_sym_87 (auxDef_9200 n) :=
  Finsupp.single (auxDef_13642 hn) (e * p ^ (n - 1) - ∑ s, b s * p ^ (auxDef_9159 s).1.2)
      + Finsupp.mapDomain auxDef_9159 b

omit [Fact p.Prime] in
theorem aux_eq_lem_15354 (hn : 1 ≤ n) (e : ℕ) (b : (Fin n ⊕ Fin (n - 1)) →₀ ℕ)
    (s : Fin n ⊕ Fin (n - 1)) : finsuppSumDef_7 p hn e b (auxDef_9159 s) = b s := by
  rw [finsuppSumDef_7, Finsupp.add_apply, Finsupp.single_eq_of_ne (aux_sym_10047 hn s), zero_add]
  exact Finsupp.mapDomain_apply_of_injective aux_injective_lem_86 b s

omit [Fact p.Prime] in
theorem sum_eq_lem_306 (hn : 1 ≤ n) (e : ℕ) (b : (Fin n ⊕ Fin (n - 1)) →₀ ℕ) :
    finsuppSumDef_7 p hn e b (auxDef_13642 hn) = e * p ^ (n - 1) - ∑ s, b s * p ^ (auxDef_9159 s).1.2 := by
  rw [finsuppSumDef_7, Finsupp.add_apply, Finsupp.single_eq_same,
    Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨s, hs⟩; exact aux_sym_10047 hn s hs),
        add_zero]

theorem eq_of_finsupp_lem_8 (hn : 1 ≤ n) (e : ℕ) (b : (Fin n ⊕ Fin (n - 1)) →₀ ℕ)
    (hb : Finsupp.weight (fun s => aux_sym_3308 p (auxDef_9159 s)) b < e) : aux_sym_377 p 1
        (finsuppSumDef_7 p hn e b) = e := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hpn : (p : ℝ) ^ n = p * (p : ℝ) ^ (n - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have key : ∑ s, (b s : ℝ) * aux_sym_3308 p (auxDef_9159 s) =
      p * ((∑ s, b s * p ^ (auxDef_9159 s).1.2 : ℕ) : ℝ) / (p : ℝ) ^ n := by
    push_cast
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun s _ => ?_
    show (b s : ℝ) * ((p : ℝ) ^ ((auxDef_9159 s).1.2 + 1) / (p : ℝ) ^ n) = _
    rw [pow_succ]
    ring
  rw [sum_lem_8, key] at hb
  have hM : ∑ s, b s * p ^ (auxDef_9159 s).1.2 ≤ e * p ^ (n - 1) := by
    have h1 := (div_lt_iff₀ (pow_pos hp n)).1 hb
    rw [hpn] at h1
    have h2 : (p : ℝ) * ((∑ s, b s * p ^ (auxDef_9159 s).1.2 : ℕ) : ℝ) < p *
        ((e : ℝ) * (p : ℝ) ^ (n - 1)) := by
      linarith
    exact_mod_cast (lt_of_mul_lt_mul_left h2 hp.le).le
  rw [sum_eq_lem_551 hn 1, sum_eq_lem_306]
  simp only [aux_eq_lem_15354, Pi.one_apply, one_mul]
  rw [key, Nat.cast_sub hM, aux_eq_lem_8095, hpn]
  push_cast
  field_simp
  ring

theorem prod_le_lem_62 (hn : 1 ≤ n) (e : ℕ) (he : 0 < e) :
    (e : ℝ) ^ (2 * n - 1) / ((2 * n - 1).factorial * ∏ s, aux_sym_3308 p (auxDef_9159 (n := n) s)) ≤
      (auxDef_12283 p n e).ncard := by
  have hw : ∀ s, 0 < aux_sym_3308 p (auxDef_9159 (n := n) s) := fun s => aux_lt_lem_377 (p := p) _
  have h1 := aux_le_lem_6238 hw (T := (e : ℝ)) (by exact_mod_cast he)
  rw [card_eq_lem_16 hn] at h1
  refine h1.trans (Nat.cast_le.2 ?_)
  refine Set.ncard_le_ncard_of_injOn (finsuppSumDef_7 p hn e) (fun b hb => eq_of_finsupp_lem_8 hn e b hb) ?_
    ((aux_le_lem_6122 (p := p) (dep := auxDef_9200 n) (e : ℝ)).subset fun a (ha : aux_sym_377 p 1 a = e) => ha.le)
  intro b _ b' _ h
  ext s
  rw [← aux_eq_lem_15354 (p := p) hn e b s, h, aux_eq_lem_15354]

theorem aux_lt_lem_748 (hn : 1 ≤ n) {d e ν : ℕ} {lam : ℝ} (he : 0 < e) (aux_sym_6910 : 0 ≤ lam)
    (h : (d : ℝ) * ((e : ℝ) + lam * ν + 2 * (2 + lam)) ^ (2 * n) < (1 + lam) ^ n * (e : ℝ) ^
        (2 * n)) :
    d * (auxDef_8923 p n e ν).ncard < (auxDef_12283 p n e).ncard := by
  have aux_sym_10764 := prod_le_lem_9 (p := p) hn aux_sym_6910 e ν
  have aux_sym_8976 := prod_le_lem_62 (p := p) hn e he
  obtain ⟨E, hE⟩ : ∃ E, E = (e : ℝ) + lam * ν + 2 * (2 + lam) := ⟨_, rfl⟩
  rw [← hE] at h aux_sym_10764
  have aux_sym_7719 : (0 : ℝ) < e := by exact_mod_cast he
  have heE : (e : ℝ) ≤ E := by
    have := mul_nonneg aux_sym_6910 (Nat.cast_nonneg (α := ℝ) ν)
    linarith
  have hEpos : 0 < E := aux_sym_7719.trans_le heE
  have aux_sym_2961 : 0 < 1 + lam := by linarith
  have hN : 2 * n = (2 * n - 1) + 1 := by omega
  have h' : (d : ℝ) * E ^ (2 * n - 1) < (1 + lam) ^ n * (e : ℝ) ^ (2 * n - 1) := by
    rw [hN, pow_succ, pow_succ] at h
    have h2 : (1 + lam) ^ n * (e : ℝ) ^ (2 * n - 1) * e ≤ (1 + lam) ^ n * (e : ℝ) ^
        (2 * n - 1) * E :=
      mul_le_mul_of_nonneg_left heE (mul_nonneg (pow_pos aux_sym_2961 n).le (pow_nonneg aux_sym_7719.le _))
    have h3 : (d : ℝ) * E ^ (2 * n - 1) * E < (1 + lam) ^ n * (e : ℝ) ^ (2 * n - 1) * E :=
      calc (d : ℝ) * E ^ (2 * n - 1) * E = d * (E ^ (2 * n - 1) * E) := by ring
        _ < (1 + lam) ^ n * ((e : ℝ) ^ (2 * n - 1) * e) := h
        _ = (1 + lam) ^ n * (e : ℝ) ^ (2 * n - 1) * e := by ring
        _ ≤ _ := h2
    exact lt_of_mul_lt_mul_right h3 hEpos.le
  have hP : 0 < ∏ s, aux_sym_3308 p (auxDef_9159 (n := n) s) := Finset.prod_pos fun s _ => aux_lt_lem_377 (p := p) _
  have hF : (0 : ℝ) < (2 * n - 1).factorial := by exact_mod_cast Nat.factorial_pos _
  have hmid : (d : ℝ) *
      (E ^ (2 * n - 1) /
      ((2 * n - 1).factorial * ((1 + lam) ^ n * ∏ s, aux_sym_3308 p (auxDef_9159 (n := n) s)))) <
      (e : ℝ) ^ (2 * n - 1) / ((2 * n - 1).factorial * ∏ s, aux_sym_3308 p (auxDef_9159 (n := n) s)) := by
    rw [← mul_div_assoc, div_lt_div_iff₀ (by positivity) (by positivity)]
    have h4 := mul_lt_mul_of_pos_right h' (mul_pos hF hP)
    nlinarith
  have hfin : ((d * (auxDef_8923 p n e ν).ncard : ℕ) : ℝ) < (auxDef_12283 p n e).ncard := by
    push_cast
    exact (mul_le_mul_of_nonneg_left aux_sym_10764 (Nat.cast_nonneg d)).trans_lt (hmid.trans_le aux_sym_8976)
  exact_mod_cast hfin

end Count

theorem aux_lem_31352 : auxDef_13786 := by
  intro n d e ν lam hn he aux_sym_6910 h
  exact of_prime_lem_137 n d e ν fun p _ => aux_lt_lem_748 (p := p) hn he aux_sym_6910 h

end aux_sym_4781.AuxNs6450

end
