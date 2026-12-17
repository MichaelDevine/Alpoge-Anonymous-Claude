module
public import Proofs.Measure.MeasurePolyZmod4

@[expose] public section

open Polynomial
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs4329

variable {k : Type} [Field k] {A : Type} [CommRing A] [Algebra k A]

def aux_sym_198 (D : ℕ) (q : k[X]) (x y : A) : A := MvPolynomial.aeval ![x, y] (q.homogenize D)

theorem sum_eq_lem_292 (D : ℕ) (q : k[X]) (x y : A) :
    aux_sym_198 D q x y = ∑ i ∈ Finset.range (D + 1), algebraMap k A (q.coeff i) * x ^ i * y ^ (D - i) := by
  simp only [aux_sym_198, homogenize, map_sum, MvPolynomial.aeval_monomial,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp [Fin.prod_univ_two, mul_assoc]

theorem aux_lem_32335 (D : ℕ) (p q : k[X]) (x y : A) : aux_sym_198 D (p + q) x y = aux_sym_198 D p x y + aux_sym_198 D q x y := by
  simp [aux_sym_198, homogenize_add]

theorem eq_of_poly_lem_290 (D : ℕ) (p q : k[X]) (x y : A) : aux_sym_198 D (p - q) x y = aux_sym_198 D p x y - aux_sym_198 D q x y := by
  simp [aux_sym_198, homogenize_sub]

theorem alg_hom_eq_of_poly_lem_6 (D : ℕ) (c : k) (q : k[X]) (x y : A) :
    aux_sym_198 D (C c * q) x y = algebraMap k A c * aux_sym_198 D q x y := by simp [aux_sym_198, homogenize_C_mul]

theorem aux_lem_17585 {ι : Type} (s : Finset ι) (D : ℕ) (q : ι → k[X]) (x y : A) :
    aux_sym_198 D (∑ i ∈ s, q i) x y = ∑ i ∈ s, aux_sym_198 D (q i) x y := by simp [aux_sym_198, homogenize_finsetSum]

theorem aux_sym_8979 (D : ℕ) (x y : A) : aux_sym_198 D (1 : k[X]) x y = y ^ D := by simp [aux_sym_198, homogenize_one]

theorem aux_lem_3844 {D E : ℕ} {p q : k[X]} (hp : p.natDegree ≤ D) (hq : q.natDegree ≤ E) (x y : A) :
    aux_sym_198 (D + E) (p * q) x y = aux_sym_198 D p x y * aux_sym_198 E q x y := by
  rw [aux_sym_198, homogenize_mul _ _ hp hq, map_mul]; rfl

theorem poly_le_lem_18 {L : k[X]} (hL : L.natDegree ≤ 1) (n : ℕ) : (L ^ n).natDegree ≤ n :=
  natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left n hL)

theorem aux_lem_11466 {L : k[X]} (hL : L.natDegree ≤ 1) (n : ℕ) (x y : A) :
    aux_sym_198 n (L ^ n) x y = aux_sym_198 1 L x y ^ n := by
  induction n with
  | zero => simp [aux_sym_8979]
  | succ n ih => rw [pow_succ, aux_lem_3844 (poly_le_lem_18 hL n) hL, ih, pow_succ]

theorem alg_hom_eq_lem_142 (a b : k) (x y : A) :
    aux_sym_198 1 (C a * X + C b) x y = algebraMap k A a * x + algebraMap k A b * y := by
  simp [sum_eq_lem_292, Finset.sum_range_succ, coeff_C, coeff_X]
  ring

theorem eq_of_poly_lem_288 (D : ℕ) (q : k[X]) (c x y : A) : aux_sym_198 D q (c * x) (c * y) = c ^ D * aux_sym_198 D q x y := by
  rw [sum_eq_lem_292, sum_eq_lem_292, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [mul_pow, mul_pow, ← pow_mul_pow_sub c (Finset.mem_range_succ_iff.mp hi)]
  ring

theorem eq_of_poly_lem_162 {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) : aux_sym_198 D q X 1 = q :=
  aeval_homogenize_X_one q hq

theorem eval_eq_of_poly_lem_27 {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) (v : k) : aux_sym_198 D q v 1 = q.eval v := by
  rw [aux_sym_198, aeval_homogenize_of_eq_one hq _ (by simp)]; simp

theorem coeff_eq_of_poly_lem_16 (D : ℕ) (q : k[X]) : aux_sym_198 D q (1 : k) 0 = q.coeff D := by
  rw [sum_eq_lem_292, Finset.sum_eq_single D] <;> simp +contextual [Nat.sub_eq_zero_iff_le]
  exact fun _ _ _ => .inr (by omega)

theorem poly_le_lem_7 (D : ℕ) (q : k[X]) {L L' : k[X]} (hL : L.natDegree ≤ 1) (hL' : L'.natDegree ≤ 1) :
    (aux_sym_198 D q L L').natDegree ≤ D := by
  rw [sum_eq_lem_292]
  refine natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
  rw [Polynomial.algebraMap_eq, mul_assoc]
  refine (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans ?_)
  exact (add_le_add (poly_le_lem_18 hL i) (poly_le_lem_18 hL' _)).trans
    (Nat.add_sub_cancel' (Finset.mem_range_succ_iff.mp hi)).le

theorem eq_of_poly_lem_160 (D : ℕ) (q : k[X]) {L L' : k[X]} (hL : L.natDegree ≤ 1) (hL' : L'.natDegree ≤ 1) (x y : A) :
    aux_sym_198 D (aux_sym_198 D q L L') x y = aux_sym_198 D q (aux_sym_198 1 L x y) (aux_sym_198 1 L' x y) := by
  rw [sum_eq_lem_292 D q L L', aux_lem_17585, sum_eq_lem_292]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hm := aux_lem_3844 (poly_le_lem_18 hL i) (poly_le_lem_18 hL' (D - i)) x y
  rw [Nat.add_sub_cancel' (Finset.mem_range_succ_iff.mp hi)] at hm
  rw [Polynomial.algebraMap_eq, mul_assoc, alg_hom_eq_of_poly_lem_6, hm, aux_lem_11466 hL, aux_lem_11466 hL', mul_assoc]

def aux_sym_3843 (s : OnePoint k) : k := s.elim 1 id
def aux_sym_10818 (s : OnePoint k) : k := s.elim 0 fun _ => 1
def val (D : ℕ) (q : k[X]) (s : OnePoint k) : k := aux_sym_198 D q (aux_sym_3843 s) (aux_sym_10818 s)
def aux_sym_378 (s : OnePoint k) : k[X] := s.elim 1 fun v => X - C v

theorem poly_le_lem_100 (f g : k[X]) : f.natDegree ≤ aux_sym_6382 f g := le_max_left _ _

theorem poly_le_lem_95 (f g : k[X]) : g.natDegree ≤ aux_sym_6382 f g := le_max_right _ _

theorem aux_sym_4769 (D : ℕ) (q : k[X]) : val D q OnePoint.infty = q.coeff D := coeff_eq_of_poly_lem_16 D q

theorem aux_sym_12 {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) (v : k) : val D q v = q.eval v := eval_eq_of_poly_lem_27 hq v

theorem poly_le_lem_183 (s : OnePoint k) : (aux_sym_378 s).natDegree ≤ 1 := by
  cases s with | infty => simp [aux_sym_378] | coe v => exact natDegree_X_sub_C_le (r := v)

theorem aux_ne_zero_lem_252 (s : OnePoint k) : aux_sym_378 s ≠ 0 := by
  cases s with | infty => exact one_ne_zero | coe v => exact X_sub_C_ne_zero v

theorem aux_eq_zero_lem_1448 (s : OnePoint k) : val 1 (aux_sym_378 s) s = 0 := by
  cases s with
  | infty => rw [aux_sym_4769]; simp [aux_sym_378, coeff_one]
  | coe v => rw [aux_sym_12 (poly_le_lem_183 _)]; simp [aux_sym_378]

theorem eq_of_poly_lem_211 {L : k[X]} (hL : L.natDegree ≤ 1) {s : OnePoint k} (h : val 1 L s = 0) :
    ∃ c : k, L = C c * aux_sym_378 s := by
  obtain ⟨a, b, rfl⟩ : ∃ a b, L = C a * X + C b := ⟨_, _, eq_X_add_C_of_natDegree_le_one hL⟩
  cases s with
  | infty =>
    exact ⟨b, by simp_all [aux_sym_4769, aux_sym_378]⟩
  | coe v =>
    rw [aux_sym_12 hL] at h; simp at h
    refine ⟨a, ?_⟩
    rw [show b = -(a * v) by linear_combination h]
    simp [aux_sym_378]
    ring

theorem of_poly_lem_223 {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) {s : OnePoint k} (h : val D q s ≠ 0) :
    IsCoprime (aux_sym_378 s) q := by
  cases s with
  | infty => exact isCoprime_one_left
  | coe v =>
    rw [aux_sym_12 hq] at h
    exact (irreducible_X_sub_C v).coprime_iff_not_dvd.mpr fun hd => h (dvd_iff_isRoot.mp hd)

theorem eq_of_poly_lem_260 (l : OnePoint k) (f g : k[X]) : aux_sym_5435 l f g = aux_sym_198 1 (aux_sym_378 l) g f := by
  cases l with
  | infty => show f = aux_sym_198 1 (1 : k[X]) g f; rw [aux_sym_8979, pow_one]
  | coe v =>
    rw [show aux_sym_378 (v : OnePoint k) = C 1 * X + C (-v) by simp [aux_sym_378, sub_eq_add_neg], alg_hom_eq_lem_142]
    show g - C v * f = _; simp [Polynomial.algebraMap_eq]; ring

theorem eq_of_poly_lem_100 (f g : k[X]) (s : OnePoint k) :
    polyCoeffEvalDef_11 f g s = aux_sym_177 (val (aux_sym_6382 f g) f s) (val (aux_sym_6382 f g) g s) := by
  cases s with
  | infty => rw [aux_sym_4769, aux_sym_4769]; rfl
  | coe v => rw [aux_sym_12 (poly_le_lem_100 f g), aux_sym_12 (poly_le_lem_95 f g)]; rfl

theorem poly_iff_lem_8 {b : OnePoint k} {D m : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) (h₀ : q ≠ 0) :
    m ≤ aux_sym_7900 b D q ↔ ∃ (E : ℕ) (r : k[X]), D = m + E ∧ r.natDegree ≤ E ∧ q = aux_sym_378 b ^ m * r := by
  cases b with
  | infty =>
    show m ≤ D - q.natDegree ↔ ∃ E r, D = m + E ∧ r.natDegree ≤ E ∧ q = 1 ^ m * r
    simp only [one_pow, one_mul]
    exact ⟨fun h => ⟨D - m, q, by omega, by omega, rfl⟩, by rintro ⟨E, r, rfl, hr, rfl⟩; omega⟩
  | coe v =>
    show m ≤ rootMultiplicity v q ↔ ∃ E r, D = m + E ∧ r.natDegree ≤ E ∧ q = (X - C v) ^ m * r
    rw [le_rootMultiplicity_iff h₀]
    constructor
    · rintro ⟨r, rfl⟩
      have hr0 : r ≠ 0 := by rintro rfl; simp at h₀
      rw [natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero v)) hr0, natDegree_pow, natDegree_X_sub_C] at hq
      exact ⟨D - m, r, by omega, by omega, rfl⟩
    · rintro ⟨E, r, -, -, hr⟩; exact ⟨r, hr⟩

theorem eq_of_poly_lem_83 (b : OnePoint k) (D : ℕ) {c : k} (hc : c ≠ 0) (q : k[X]) :
    aux_sym_7900 b D (C c * q) = aux_sym_7900 b D q := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  cases b with
  | infty => show D - (C c * q).natDegree = D - q.natDegree; rw [natDegree_C_mul hc]
  | coe v =>
    show rootMultiplicity v (C c * q) = rootMultiplicity v q
    rw [rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr hc) hq), rootMultiplicity_C, zero_add]

private theorem of_poly_coeff_lem_22 {f g : k[X]} (h : IsCoprime f g)
    (e : max f.natDegree g.natDegree = f.natDegree) (hf : f.coeff (aux_sym_6382 f g) = 0)
    (hg : g.coeff (aux_sym_6382 f g) = 0) : False := by
  obtain rfl : f = 0 := leadingCoeff_eq_zero.mp (by rw [leadingCoeff, ← e]; exact hf)
  have hgd : g.natDegree = 0 := by simpa using e
  obtain rfl : g = 0 := by rw [eq_C_of_natDegree_eq_zero hgd]; simpa [aux_sym_6382, hgd] using hg
  exact not_isUnit_zero (isCoprime_zero_left.mp h)

theorem ne_zero_of_poly_lem_22 {f g : k[X]} (h : IsCoprime f g) (s : OnePoint k) :
    val (aux_sym_6382 f g) f s ≠ 0 ∨ val (aux_sym_6382 f g) g s ≠ 0 := by
  cases s with
  | infty =>
    rw [aux_sym_4769, aux_sym_4769]
    by_contra! hc
    rcases max_choice f.natDegree g.natDegree with e | e
    · exact of_poly_coeff_lem_22 h e hc.1 hc.2
    · have e' : aux_sym_6382 g f = aux_sym_6382 f g := max_comm _ _
      exact of_poly_coeff_lem_22 h.symm ((max_comm _ _).trans e) (e' ▸ hc.2) (e' ▸ hc.1)
  | coe v =>
    rw [aux_sym_12 (poly_le_lem_100 f g), aux_sym_12 (poly_le_lem_95 f g)]
    by_contra! hc
    exact not_isUnit_X_sub_C v (h.isUnit_of_dvd' (dvd_iff_isRoot.mpr hc.1) (dvd_iff_isRoot.mpr hc.2))

theorem eq_of_poly_lem_273 {D : ℕ} {f g : k[X]} (hf : f.natDegree ≤ D) (hg : g.natDegree ≤ D)
    (h : val D f OnePoint.infty ≠ 0 ∨ val D g OnePoint.infty ≠ 0) : aux_sym_6382 f g = D := by
  refine le_antisymm (max_le hf hg) ?_
  rcases h with h | h <;> rw [aux_sym_4769] at h <;> simp [aux_sym_6382, le_natDegree_of_ne_zero h]

private theorem aux_eq_lem_16280 (y : k) : aux_sym_177 0 y = OnePoint.infty := by simp [aux_sym_177]
private theorem aux_eq_lem_11424 {x : k} (hx : x ≠ 0) (y : k) : aux_sym_177 x y = ((y / x : k) : OnePoint k) := by
  simp [aux_sym_177, hx]

theorem aux_lem_206 {c : k} (hc : c ≠ 0) (x y : k) : aux_sym_177 (c * x) (c * y) = aux_sym_177 x y := by
  by_cases hx : x = 0 <;> simp [aux_sym_177, hx, hc, mul_div_mul_left]

theorem aux_ne_zero_lem_748 {x y : k} (h : x ≠ 0 ∨ y ≠ 0) :
    ∃ c : k, c ≠ 0 ∧ y = c * aux_sym_3843 (aux_sym_177 x y) ∧ x = c * aux_sym_10818 (aux_sym_177 x y) := by
  by_cases hx : x = 0
  · subst hx
    rw [aux_eq_lem_16280]
    exact ⟨y, by simpa using h, (mul_one y).symm, (mul_zero y).symm⟩
  · rw [aux_eq_lem_11424 hx]; exact ⟨x, hx, (mul_div_cancel₀ y hx).symm, (mul_one x).symm⟩

end aux_sym_4249.aux_sym_1256.AuxNs4329
