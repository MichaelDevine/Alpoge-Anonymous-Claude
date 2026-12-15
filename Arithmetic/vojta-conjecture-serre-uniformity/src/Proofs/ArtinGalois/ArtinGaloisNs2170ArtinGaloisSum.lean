module
public import Proofs.ArtinGalois.ArtinGaloisNs2170PrimeEqZero
public import Proofs.ArtinGalois.ArtinGaloisNs2170ArtinGaloisEqPart3

@[expose] public section

noncomputable section

open ArtinGaloisNs1868.V IntermediateField
open scoped WithZero

namespace ArtinGaloisNs2170

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [CoreArithmeticNs2252 k F]

variable (p : ℕ) [Fact p.Prime] [CharP F p] {x : F}

private theorem artin_galois_prop_of_sum_lem_66 (hx : IsDerivCoeffExistsPred2 k x) (h : F) :
    h = ∑ i : Fin p, IsSumExistsPred152 p x h i ^ p * x ^ (i : ℕ) := by
  have hu := artin_galois_prop_of_sum_lem_68 p hx h
  rw [IsSumExistsPred152, dite_eq_left hu]
  exact hu.exists.choose_spec

private theorem artin_galois_iff_lem_724 {m : ℤ} {i : ℕ} (hi : i < p) :
    (p : ℤ) * m + i = -1 ↔ m = -1 ∧ i = p - 1 := by
  have hp : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  have hp' : (1 : ℤ) ≤ p := by exact_mod_cast hp
  have hi' : (i : ℤ) < p := by exact_mod_cast hi
  have matrix_linear_eq_zero_lem_1390 : (0 : ℤ) ≤ i := by positivity
  constructor
  · intro h
    have hm : m = -1 := by
      rcases lt_trichotomy m (-1) with hm | hm | hm
      · have : (p : ℤ) * m ≤ p * (-2) := mul_le_mul_of_nonneg_left (by omega) (by positivity)
        linarith
      · exact hm
      · have : (p : ℤ) * 0 ≤ p * m := mul_le_mul_of_nonneg_left (by omega) (by positivity)
        linarith
    subst hm
    exact ⟨rfl, by omega⟩
  · rintro ⟨rfl, rfl⟩
    push_cast [Nat.cast_sub hp]
    ring

omit [IsAlgClosed k] [CoreArithmeticNs2252 k F] [CharP F p] in
private theorem artin_galois_le_of_sum_lem_12 (P : CoreArithmeticNs226 k F) {u : F} (hu : P.nat_deg_exists_lem u = 1) (c : Fin p → F) {g : F}
    (hg : g = ∑ i : Fin p, c i ^ p * u ^ (i : ℕ)) (j : Fin p) (hj : c j ≠ 0) :
    P.nat_deg_exists_lem g ≤ p * P.nat_deg_exists_lem (c j) + (j : ℕ) := by
  have u0 : u ≠ 0 := by
    rintro rfl
    simp [CoreArithmeticNs226.nat_deg_exists_lem] at hu
  set a : Fin p → F := fun i => c i ^ p * u ^ (i : ℕ) with ha
  have h_ne_zero_hyp_1566 : ∀ i, c i ≠ 0 → P.nat_deg_exists_lem (a i) = p * P.nat_deg_exists_lem (c i) + (i : ℕ) := fun i hi => by
    rw [ha, P.artin_galois_ne_zero_lem_4 (pow_ne_zero _ hi) (pow_ne_zero _ u0), ← zpow_natCast (c i),
      ← zpow_natCast u, P.artin_galois_eq_zero_lem_668, P.artin_galois_eq_zero_lem_668, hu, mul_one]
  have artin_galois_ne_zero_lem_818 : ∀ i, c i ≠ 0 → a i ≠ 0 := fun i hi =>
    mul_ne_zero (pow_ne_zero _ hi) (pow_ne_zero _ u0)
  have : Nonempty (Fin p) := ⟨j⟩
  obtain ⟨i₀, -, hmax⟩ := Finset.exists_max_image Finset.univ (fun i => P.1 (a i))
    Finset.univ_nonempty
  have hj0 : P.1 (a j) ≠ 0 := (map_ne_zero _).2 (artin_galois_ne_zero_lem_818 j hj)
  have hi₀ : a i₀ ≠ 0 := by
    intro e
    have := hmax j (Finset.mem_univ _)
    rw [e, map_zero] at this
    exact hj0 (le_antisymm this zero_le)
  have hc₀ : c i₀ ≠ 0 := by
    intro e
    exact hi₀ (by simp [ha, e, (Fact.out : p.Prime).ne_zero])
  have hlt : ∀ i ∈ Finset.univ.erase i₀, P.1 (a i) < P.1 (a i₀) := by
    intro i hi
    have coeff_ne_zero_of_val_lem : i ≠ i₀ := Finset.ne_of_mem_erase hi
    by_cases hci : c i = 0
    · rw [show a i = 0 by simp [ha, hci, (Fact.out : p.Prime).ne_zero], map_zero]
      exact zero_lt_iff.2 ((map_ne_zero _).2 hi₀)
    refine lt_of_le_of_ne (hmax i (Finset.mem_univ _)) fun e => coeff_ne_zero_of_val_lem ?_
    have e' : P.nat_deg_exists_lem (a i) = P.nat_deg_exists_lem (a i₀) := by rw [CoreArithmeticNs226.nat_deg_exists_lem, CoreArithmeticNs226.nat_deg_exists_lem, e]
    rw [h_ne_zero_hyp_1566 i hci, h_ne_zero_hyp_1566 i₀ hc₀] at e'
    have hi' : ((i : ℕ) : ℤ) < p := by exact_mod_cast i.2
    have hi₀' : ((i₀ : ℕ) : ℤ) < p := by exact_mod_cast i₀.2
    have key : ((i : ℕ) : ℤ) - (i₀ : ℕ) = p * (P.nat_deg_exists_lem (c i₀) - P.nat_deg_exists_lem (c i)) := by linarith
    have hp0 : (0 : ℤ) ≤ p := by positivity
    rcases lt_trichotomy (P.nat_deg_exists_lem (c i₀) - P.nat_deg_exists_lem (c i)) 0 with hm | hm | hm
    · have : (p : ℤ) * (P.nat_deg_exists_lem (c i₀) - P.nat_deg_exists_lem (c i)) ≤ p * (-1) :=
        mul_le_mul_of_nonneg_left (by omega) hp0
      have : (0 : ℤ) ≤ (i : ℕ) := by positivity
      linarith
    · rw [hm, mul_zero, sub_eq_zero] at key
      exact Fin.ext (by exact_mod_cast key)
    · have : (p : ℤ) * 1 ≤ p * (P.nat_deg_exists_lem (c i₀) - P.nat_deg_exists_lem (c i)) :=
        mul_le_mul_of_nonneg_left (by omega) hp0
      have : (0 : ℤ) ≤ (i₀ : ℕ) := by positivity
      linarith
  have hg' : P.1 g = P.1 (a i₀) := by
    rw [hg, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    exact P.1.map_add_eq_of_lt_left (P.1.map_sum_lt ((map_ne_zero _).2 hi₀) hlt)
  have hle : P.1 (a j) ≤ P.1 (a i₀) := hmax j (Finset.mem_univ _)
  have hg0 : g ≠ 0 := by
    intro e
    rw [e, map_zero] at hg'
    exact (map_ne_zero _).2 hi₀ hg'.symm
  rw [P.sum_eq_zero_lem_206 (artin_galois_ne_zero_lem_818 j hj), P.sum_eq_zero_lem_206 hi₀, WithZero.exp_le_exp, neg_le_neg_iff] at hle
  have : P.nat_deg_exists_lem g = P.nat_deg_exists_lem (a i₀) := by rw [CoreArithmeticNs226.nat_deg_exists_lem, CoreArithmeticNs226.nat_deg_exists_lem, hg']
  rw [this, ← h_ne_zero_hyp_1566 j hj]
  exact hle

private theorem artin_galois_le_lem_352 (P : CoreArithmeticNs226 k F) {g : F} (hc : primeDef_122 p P.u g ≠ 0) :
    P.nat_deg_exists_lem g ≤ p * P.nat_deg_exists_lem (primeDef_122 p P.u g) + (p - 1 : ℕ) :=
  artin_galois_le_of_sum_lem_12 p P P.artin_galois_ne_zero_lem_570.2.1 _ (artin_galois_prop_of_sum_lem_66 p (artin_galois_exists_lem_894 P) g)
    ⟨p - 1, Nat.sub_lt (Fact.out : p.Prime).pos one_pos⟩ hc

theorem artin_galois_le_lem_3562 (hx : IsDerivCoeffExistsPred2 k x) (P : CoreArithmeticNs226 k F) {h : F} (hh : h ≠ 0)
    (hc : primeDef_122 p x h ≠ 0) :
    (P.nat_deg_exists_lem h + artinGaloisDef_216 k x P) / (p : ℤ) ≤ P.nat_deg_exists_lem (primeDef_122 p x h) + artinGaloisDef_216 k x P := by
  have hu := artin_galois_exists_lem_894 (k := k) P
  have hd : matrixLinearDef_196 k P.u x ≠ 0 := (artin_galois_iff_lem_552 hu).1 hx
  have h_eq_hyp_8672 := artin_galois_eq_lem_1498 p hu hx h
  have hc' : primeDef_122 p P.u (h * matrixLinearDef_196 k P.u x) ≠ 0 := by
    rw [h_eq_hyp_8672]
    exact mul_ne_zero hc hd
  have key := artin_galois_le_lem_352 p P hc'
  rw [h_eq_hyp_8672, P.artin_galois_ne_zero_lem_4 hc hd, P.artin_galois_ne_zero_lem_4 hh hd] at key
  have hp : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp
  push_cast [Nat.cast_sub hp] at key
  rw [artinGaloisDef_216, ← Int.lt_add_one_iff, Int.ediv_lt_iff_lt_mul hp0]
  nlinarith

private theorem sum_mem_lem_1486 (P : CoreArithmeticNs226 k F) {ι : Type} (s : Finset ι) (f : ι → F) :
    combinatoricsGraphDef_30 k P.u P (∑ i ∈ s, f i) = ∑ i ∈ s, combinatoricsGraphDef_30 k P.u P (f i) := by
  classical
  have hu := artin_galois_exists_lem_894 (k := k) P
  refine Finset.induction_on s (by simpa using artin_galois_mem_lem_782 hu P 0 0) ?_
  intro a s ha ih
  rw [Finset.sum_insert ha, polynomial_rings_eq_lem_3710 hu P, ih, Finset.sum_insert ha]

private theorem sum_mem_lem_996 (P : CoreArithmeticNs226 k F) (s : Finset ℕ) (a : ℕ → k) (e : ℕ → ℤ) {r : F}
    (hr : P.1 r ≤ 1) :
    combinatoricsGraphDef_30 k P.u P (∑ j ∈ s, algebraMap k F (a j) * P.u ^ e j + r) =
      ∑ j ∈ s, a j * if e j = -1 then 1 else 0 := by
  have hu := artin_galois_exists_lem_894 (k := k) P
  rw [polynomial_rings_eq_lem_3710 hu P, sum_mem_lem_1486 P,
    artin_galois_eq_zero_lem_690 hu P (by rwa [artin_galois_eq_lem_9070 hu, mul_one]), add_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [artin_galois_mem_lem_782 hu P, artin_galois_eq_lem_1112]

private theorem analytic_norm_exists_lem (P : CoreArithmeticNs226 k F) {f : F} (hf : P.1 f ≤ 1) (n : ℕ) :
    ∃ (a : ℕ → k) (r : F), P.1 r ≤ 1 ∧
      f = ∑ j ∈ Finset.range n, algebraMap k F (a j) * P.u ^ j + P.u ^ n * r := by
  induction n with
  | zero => exact ⟨0, f, hf, by simp⟩
  | succ n ih =>
    obtain ⟨a, r, hr, hfr⟩ := ih
    obtain ⟨b, g, hg, h_step_hyp_53530⟩ := artin_galois_exists_lem_660 P hr
    refine ⟨fun j => if j < n then a j else b, g, hg, ?_⟩
    have hs : ∑ j ∈ Finset.range n, algebraMap k F (if j < n then a j else b) * P.u ^ j =
        ∑ j ∈ Finset.range n, algebraMap k F (a j) * P.u ^ j :=
      Finset.sum_congr rfl fun j hj => by rw [ite_eq_left (Finset.mem_range.1 hj)]
    show f = ∑ j ∈ Finset.range (n + 1), algebraMap k F (if j < n then a j else b) * P.u ^ j +
      P.u ^ (n + 1) * g
    rw [Finset.sum_range_succ, ite_eq_right (lt_irrefl n), hs, hfr, h_step_hyp_53530]
    ring

private theorem sum_exists_lem_88 (P : CoreArithmeticNs226 k F) (c : F) :
    ∃ (N : ℕ) (a : ℕ → k) (r : F), P.1 r ≤ 1 ∧
      c = ∑ j ∈ Finset.range N, algebraMap k F (a j) * P.u ^ ((j : ℤ) - N) + r := by
  have u0 := P.artin_galois_ne_zero_lem_570.2.2
  have hf : P.1 (c * P.u ^ (-P.nat_deg_exists_lem c).toNat) ≤ 1 := by
    rcases eq_or_ne c 0 with rfl | hc
    · simp
    rw [← P.val_eq_zero_lem_16, P.artin_galois_ne_zero_lem_4 hc (pow_ne_zero _ u0), ← zpow_natCast, P.artin_galois_eq_zero_lem_668,
      P.artin_galois_ne_zero_lem_570.2.1]
    omega
  obtain ⟨a, r, hr, he⟩ := analytic_norm_exists_lem P hf (-P.nat_deg_exists_lem c).toNat
  refine ⟨(-P.nat_deg_exists_lem c).toNat, a, r, hr, ?_⟩
  apply mul_right_cancel₀ (pow_ne_zero (-P.nat_deg_exists_lem c).toNat u0)
  rw [he, add_mul, Finset.sum_mul, mul_comm r]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_assoc, ← zpow_natCast P.u (-P.nat_deg_exists_lem c).toNat, ← zpow_add₀ u0, sub_add_cancel,
    zpow_natCast]

private theorem artin_galois_eq_lem_10478 (P : CoreArithmeticNs226 k F) (c : F) {i : ℕ} (hi : i < p) :
    combinatoricsGraphDef_30 k P.u P (c ^ p * P.u ^ i) = if i = p - 1 then combinatoricsGraphDef_30 k P.u P c ^ p else 0 := by
  have : CharP k p := ((algebraMap k F).charP_iff_charP p).2 inferInstance
  obtain ⟨N, a, r, hr, rfl⟩ := sum_exists_lem_88 P c
  have u0 := P.artin_galois_ne_zero_lem_570.2.2
  have hu1 : P.1 P.u ≤ 1 := (P.val_eq_zero_lem_16 _).1 (by rw [P.artin_galois_ne_zero_lem_570.2.1]; norm_num)
  have hr' : P.1 (r ^ p * P.u ^ i) ≤ 1 := by
    rw [map_mul, map_pow, map_pow]
    exact mul_le_one' (pow_le_one' hr _) (pow_le_one' hu1 _)
  have matrix_linear_eq_lem_5150 : (∑ j ∈ Finset.range N, algebraMap k F (a j) * P.u ^ ((j : ℤ) - N) + r) ^ p *
      P.u ^ i = ∑ j ∈ Finset.range N, algebraMap k F (a j ^ p) *
        P.u ^ ((p : ℤ) * ((j : ℤ) - N) + (i : ℤ)) + r ^ p * P.u ^ i := by
    rw [add_pow_char, sum_pow_char, add_mul, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_pow, ← map_pow, mul_comm (p : ℤ), zpow_add₀ u0, zpow_mul, mul_assoc]
    simp only [zpow_natCast]
  rw [matrix_linear_eq_lem_5150, sum_mem_lem_996 P _ _ (fun j => (p : ℤ) * ((j : ℤ) - N) + (i : ℤ)) hr',
    sum_mem_lem_996 P _ _ (fun j => (j : ℤ) - N) hr]
  split_ifs with hip
  · subst hip
    rw [sum_pow_char]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hiff := artin_galois_iff_lem_724 p (m := (j : ℤ) - N) hi
    simp only [and_true] at hiff
    rw [mul_pow]
    by_cases hj : (j : ℤ) - N = -1
    · rw [ite_eq_left (hiff.2 hj), ite_eq_left hj, one_pow]
    · rw [ite_eq_right (mt hiff.1 hj), ite_eq_right hj, zero_pow (Fact.out : p.Prime).ne_zero]
  · refine Finset.sum_eq_zero fun j _ => ?_
    rw [ite_eq_right fun h => hip ((artin_galois_iff_lem_724 p hi).1 h).2, mul_zero]

private theorem artin_galois_eq_lem_6134 (P : CoreArithmeticNs226 k F) (g : F) :
    combinatoricsGraphDef_30 k P.u P (primeDef_122 p P.u g) ^ p = combinatoricsGraphDef_30 k P.u P g := by
  have hu := artin_galois_exists_lem_894 (k := k) P
  have e := artin_galois_prop_of_sum_lem_66 p hu g
  conv_rhs => rw [e]
  rw [sum_mem_lem_1486 P,
    Finset.sum_eq_single ⟨p - 1, Nat.sub_lt (Fact.out : p.Prime).pos one_pos⟩]
  · rw [artin_galois_eq_lem_10478 p P _ (Fin.is_lt _), ite_eq_left rfl]
    rfl
  · intro i _ hi
    rw [artin_galois_eq_lem_10478 p P _ i.2, ite_eq_right fun h => hi (Fin.ext h)]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem artin_galois_eq_lem_8350 (hx : IsDerivCoeffExistsPred2 k x) (P : CoreArithmeticNs226 k F) (h : F) :
    combinatoricsGraphDef_30 k x P (primeDef_122 p x h) ^ p = combinatoricsGraphDef_30 k x P h := by
  have hu := artin_galois_exists_lem_894 (k := k) P
  have ideal_mem_lem_130 : ∀ y, combinatoricsGraphDef_30 k P.u P y = artinGaloisDef_790 P y := fun y => by
    rw [combinatoricsGraphDef_30, artin_galois_eq_lem_9070 hu, mul_one]
  have := artin_galois_eq_lem_6134 p P (h * matrixLinearDef_196 k P.u x)
  rw [artin_galois_eq_lem_1498 p hu hx h, ideal_mem_lem_130, ideal_mem_lem_130] at this
  exact this

end ArtinGaloisNs2170
