module

public import Proofs.Measure.MeasurePolyZmod

@[expose] public section

open Polynomial
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs6099

variable {k : Type} [Field k] {ι : Type}

def aux_decl_367 (b : OnePoint k) (D : ℕ) (q : k[X]) : k[X] := b.elim (reflect D q) fun c => q.comp (X + C c)
def aux_sym_378 (b : OnePoint k) : k[X] := b.elim 1 fun c => X - C c
def auxDef_4668 (b : OnePoint k) (e : ℕ) : k[X] := b.elim (X ^ e) fun _ => 1
def AuxNs6466 (b : OnePoint k) (D m : ℕ) (q : k[X]) : Prop := X ^ m ∣ aux_decl_367 b D q

theorem eq_of_poly_lem_166 (D : ℕ) (q : k[X]) : aux_decl_367 OnePoint.infty D q = reflect D q := rfl
theorem eq_of_poly_lem_154 (c : k) (D : ℕ) (q : k[X]) : aux_decl_367 (c : OnePoint k) D q = q.comp (X + C c) := rfl
theorem aux_eq_lem_3273 : aux_sym_378 (OnePoint.infty : OnePoint k) = 1 := rfl
theorem aux_eq_lem_15455 (c : k) : aux_sym_378 (c : OnePoint k) = X - C c := rfl

theorem poly_eq_zero_lem_15 (b : OnePoint k) (D : ℕ) : aux_decl_367 b D (0 : k[X]) = 0 := by
  induction b using OnePoint.rec with
  | infty => simp [eq_of_poly_lem_166]
  | coe c => simp [eq_of_poly_lem_154]

theorem aux_lem_18486 (b : OnePoint k) (D : ℕ) (p q : k[X]) : aux_decl_367 b D (p - q) = aux_decl_367 b D p - aux_decl_367 b D q := by
  induction b using OnePoint.rec with
  | infty => simp only [eq_of_poly_lem_166, reflect_sub]
  | coe c => simp only [eq_of_poly_lem_154, sub_comp]

theorem eq_of_poly_lem_224 (b : OnePoint k) (D : ℕ) (a : k) (q : k[X]) : aux_decl_367 b D (C a * q) = C a * aux_decl_367 b D q := by
  induction b using OnePoint.rec with
  | infty => simp only [eq_of_poly_lem_166, reflect_C_mul]
  | coe c => simp only [eq_of_poly_lem_154, mul_comp, C_comp]

theorem aux_lem_10792 (b : OnePoint k) {D E : ℕ} {p q : k[X]} (hp : p.natDegree ≤ D) (hq : q.natDegree ≤ E) :
    aux_decl_367 b (D + E) (p * q) = aux_decl_367 b D p * aux_decl_367 b E q := by
  induction b using OnePoint.rec with
  | infty => exact reflect_mul p q hp hq
  | coe c => simp only [eq_of_poly_lem_154, mul_comp]

theorem aux_eq_lem_12255 (b : OnePoint k) : aux_decl_367 b 0 (1 : k[X]) = 1 := by
  induction b using OnePoint.rec with
  | infty => simp [eq_of_poly_lem_166]
  | coe c => simp [eq_of_poly_lem_154]

theorem eq_of_poly_lem_205 (b : OnePoint k) {p : k[X]} (hp : p.natDegree ≤ 1) (m : ℕ) :
    aux_decl_367 b m (p ^ m) = aux_decl_367 b 1 p ^ m := by
  induction m with
  | zero => simp [aux_eq_lem_12255]
  | succ m ih =>
    have hm : (p ^ m).natDegree ≤ m := natDegree_pow_le.trans (by nlinarith)
    rw [pow_succ, aux_lem_10792 b hm hp, ih, pow_succ]

theorem poly_lem_144 (b : OnePoint k) : (aux_sym_378 b).Monic := by
  induction b using OnePoint.rec with
  | infty => exact monic_one
  | coe c => exact monic_X_sub_C c

theorem poly_le_lem_88 (b : OnePoint k) : (aux_sym_378 b).natDegree ≤ 1 := by
  induction b using OnePoint.rec with
  | infty => simp [aux_eq_lem_3273]
  | coe c => simp [aux_eq_lem_15455]

theorem poly_le_lem_13 (b : OnePoint k) (m : ℕ) : (aux_sym_378 b ^ m).natDegree ≤ m :=
  natDegree_pow_le.trans (by have := poly_le_lem_88 b; nlinarith)

theorem aux_eq_lem_2195 (b : OnePoint k) : aux_decl_367 b 1 (aux_sym_378 b) = X := by
  induction b using OnePoint.rec with
  | infty => simp [eq_of_poly_lem_166, aux_eq_lem_3273]
  | coe c => simp [eq_of_poly_lem_154, aux_eq_lem_15455]

theorem poly_le_lem_58 (b : OnePoint k) (e : ℕ) : (auxDef_4668 b e).natDegree ≤ e := by
  induction b using OnePoint.rec with
  | infty => simp [auxDef_4668]
  | coe c => simp [auxDef_4668]

theorem aux_eq_lem_5252 (b : OnePoint k) (e : ℕ) : aux_decl_367 b e (auxDef_4668 b e) = 1 := by
  induction b using OnePoint.rec with
  | infty => simp [eq_of_poly_lem_166, auxDef_4668, reflect_monomial]
  | coe c => simp [eq_of_poly_lem_154, auxDef_4668]

theorem aux_lem_898 {b b' : OnePoint k} (h : b ≠ b') : IsCoprime X (aux_decl_367 b' 1 (aux_sym_378 b)) := by
  rw [irreducible_X.coprime_iff_not_dvd, X_dvd_iff]
  induction b using OnePoint.rec with
  | infty =>
    induction b' using OnePoint.rec with
    | infty => exact absurd rfl h
    | coe c' => simp [eq_of_poly_lem_154, aux_eq_lem_3273]
  | coe c =>
    induction b' using OnePoint.rec with
    | infty => simp [eq_of_poly_lem_166, aux_eq_lem_15455]
    | coe c' =>
      have hc : c' - c ≠ 0 := sub_ne_zero.2 fun e => h (by rw [e])
      simpa [eq_of_poly_lem_154, aux_eq_lem_15455] using hc

theorem of_poly_lem_184 (b : OnePoint k) (D : ℕ) (q : k[X]) : AuxNs6466 b D 0 q := by simp [AuxNs6466]

theorem aux_lem_30857 (b : OnePoint k) (D m : ℕ) : AuxNs6466 b D m (0 : k[X]) := by simp [AuxNs6466, poly_eq_zero_lem_15]

theorem AuxNs6466.mono {b : OnePoint k} {D m m' : ℕ} {q : k[X]} (h : AuxNs6466 b D m q) (hm : m' ≤ m) : AuxNs6466 b D m' q :=
  (pow_dvd_pow X hm).trans h

theorem AuxNs6466.aux_sym_60 {b : OnePoint k} {D m : ℕ} {p q : k[X]} (hp : AuxNs6466 b D m p) (hq : AuxNs6466 b D m q) :
    AuxNs6466 b D m (p - q) := by
  rw [AuxNs6466, aux_lem_18486]
  exact dvd_sub hp hq

theorem AuxNs6466.aux_lem_207 {b : OnePoint k} {D m : ℕ} {q : k[X]} (a : k) (hq : AuxNs6466 b D m q) : AuxNs6466 b D m (C a * q) := by
  rw [AuxNs6466, eq_of_poly_lem_224]
  exact Dvd.dvd.mul_left hq _

theorem AuxNs6466.mul {b : OnePoint k} {D E m m' : ℕ} {p q : k[X]} (dp : p.natDegree ≤ D) (dq : q.natDegree ≤ E)
    (hp : AuxNs6466 b D m p) (hq : AuxNs6466 b E m' q) : AuxNs6466 b (D + E) (m + m') (p * q) := by
  rw [AuxNs6466, aux_lem_10792 b dp dq, pow_add]
  exact mul_dvd_mul hp hq

theorem aux_lem_22946 (b : OnePoint k) (m : ℕ) : AuxNs6466 b m m (aux_sym_378 b ^ m) := by
  rw [AuxNs6466, eq_of_poly_lem_205 b (poly_le_lem_88 b), aux_eq_lem_2195]

theorem iff_of_poly_lem_9 {b : OnePoint k} {D m : ℕ} {q : k[X]} (h0 : q ≠ 0) (hq : q.natDegree ≤ D) :
    AuxNs6466 b D m q ↔ m ≤ aux_sym_7900 b D q := by
  induction b using OnePoint.rec with
  | infty =>
    change X ^ m ∣ reflect D q ↔ m ≤ D - q.natDegree
    rw [X_pow_dvd_iff]
    constructor
    · intro h
      by_contra hm
      have hc := h (D - q.natDegree) (by omega)
      rw [coeff_reflect, revAt_le (by omega), Nat.sub_sub_self hq] at hc
      exact h0 (leadingCoeff_eq_zero.1 hc)
    · intro h j hj
      rw [coeff_reflect, revAt_le (by omega)]
      exact coeff_eq_zero_of_natDegree_lt (by omega)
  | coe c =>
    change X ^ m ∣ q.comp (X + C c) ↔ m ≤ rootMultiplicity c q
    rw [le_rootMultiplicity_iff h0, X_sub_C_pow_dvd_iff]

theorem aux_iff_lem_1017 {b : OnePoint k} {D m : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) :
    AuxNs6466 b D m q ↔ q = 0 ∨ m ≤ aux_sym_7900 b D q := by
  by_cases h0 : q = 0
  · simp [h0, aux_lem_30857]
  · simp [h0, iff_of_poly_lem_9 h0 hq]

theorem aux_eq_lem_4329 (b : OnePoint k) {D E : ℕ} {p q : k[X]} (dp : p.natDegree ≤ D) (dq : q.natDegree ≤ E)
    (hp : p ≠ 0) (hq : q ≠ 0) : aux_sym_7900 b (D + E) (p * q) = aux_sym_7900 b D p + aux_sym_7900 b E q := by
  induction b using OnePoint.rec with
  | infty =>
    change D + E - (p * q).natDegree = D - p.natDegree + (E - q.natDegree)
    rw [natDegree_mul hp hq]
    omega
  | coe c => exact rootMultiplicity_mul (mul_ne_zero hp hq)

theorem AuxNs6466.exists_of_poly_lem {b : OnePoint k} {D m : ℕ} {p q : k[X]} (hp : AuxNs6466 b D m p) (hq : AuxNs6466 b D m q)
    (hp' : ¬ AuxNs6466 b D (m + 1) p) : ∃ a : k, AuxNs6466 b D (m + 1) (q - C a * p) := by
  obtain ⟨p₁, aux_sym_2⟩ := hp
  obtain ⟨q₁, eq⟩ := hq
  have h1 : p₁.coeff 0 ≠ 0 := fun h => hp' (by
    rw [AuxNs6466, aux_sym_2, pow_succ]
    exact mul_dvd_mul_left _ (X_dvd_iff.2 h))
  refine ⟨q₁.coeff 0 / p₁.coeff 0, ?_⟩
  rw [AuxNs6466, aux_lem_18486, eq_of_poly_lem_224, aux_sym_2, eq, pow_succ, mul_left_comm, ← mul_sub]
  refine mul_dvd_mul_left _ (X_dvd_iff.2 ?_)
  rw [coeff_sub, coeff_C_mul, div_mul_cancel₀ _ h1, sub_self]

theorem AuxNs6466.aux_lem_569 {b : OnePoint k} {D m : ℕ} {q : k[X]} (h : AuxNs6466 b D m q) (h0 : q ≠ 0)
    (hq : q.natDegree ≤ D) : ∃ (e : ℕ) (r : k[X]), D = m + e ∧ r.natDegree ≤ e ∧ q = aux_sym_378 b ^ m * r := by
  rw [iff_of_poly_lem_9 h0 hq] at h
  induction b using OnePoint.rec with
  | infty =>
    change m ≤ D - q.natDegree at h
    exact ⟨D - m, q, by omega, by omega, by simp [aux_eq_lem_3273]⟩
  | coe c =>
    obtain ⟨r, hr⟩ := (le_rootMultiplicity_iff h0).1 h
    have hr0 : r ≠ 0 := fun e => h0 (by rw [hr, e, mul_zero])
    have hd : q.natDegree = m + r.natDegree := by
      rw [hr, natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero c)) hr0, natDegree_pow, natDegree_X_sub_C, mul_one]
    exact ⟨D - m, r, by omega, by omega, hr⟩

theorem AuxNs6466.of_poly_lem_33 {b b' : OnePoint k} (hb : b ≠ b') {m e m' : ℕ} {r : k[X]} (hr : r.natDegree ≤ e)
    (h : AuxNs6466 b' (m + e) m' (aux_sym_378 b ^ m * r)) : AuxNs6466 b' e m' r := by
  rw [AuxNs6466, aux_lem_10792 b' (poly_le_lem_13 b m) hr, eq_of_poly_lem_205 b' (poly_le_lem_88 b)] at h
  exact (aux_lem_898 hb).pow.dvd_of_dvd_mul_left h

def polyDef_6 (m : ι → ℕ) (N : Finset ι) (b : ι → OnePoint k) : k[X] := ∏ v ∈ N, aux_sym_378 (b v) ^ m v

theorem ne_zero_of_finset_lem_40 (m : ι → ℕ) (N : Finset ι) (b : ι → OnePoint k) : polyDef_6 m N b ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun v _ => pow_ne_zero _ (poly_lem_144 (b v)).ne_zero

theorem poly_sum_le_of_finset_lem_7 (m : ι → ℕ) (N : Finset ι) (b : ι → OnePoint k) :
    (polyDef_6 m N b).natDegree ≤ ∑ v ∈ N, m v :=
  (natDegree_prod_le _ _).trans (Finset.sum_le_sum fun v _ => poly_le_lem_13 (b v) (m v))

theorem eq_of_finset_lem_419 (n : ι → ℕ) (N : Finset ι) (b : ι → OnePoint k) :
    polyDef_6 (fun v => 2 * n v) N b = polyProdDef_10 n N b := by
  refine Finset.prod_congr rfl fun v _ => ?_
  induction b v using OnePoint.rec with
  | infty => simp [aux_eq_lem_3273]
  | coe c => simp [aux_eq_lem_15455]

theorem sum_mem_of_finset_lem_71 (m : ι → ℕ) {N : Finset ι} (b : ι → OnePoint k) {v : ι} (aux_sym_6589 : v ∈ N) :
    AuxNs6466 (b v) (∑ w ∈ N, m w) (m v) (polyDef_6 m N b) := by
  classical
  rw [polyDef_6, ← Finset.mul_prod_erase N _ aux_sym_6589, ← Finset.add_sum_erase N _ aux_sym_6589]
  exact AuxNs6466.mul (m' := 0) (poly_le_lem_13 _ _) (poly_sum_le_of_finset_lem_7 m (N.erase v) b) (aux_lem_22946 _ _)
    (of_poly_lem_184 _ _ _)

theorem poly_sum_le_of_finset_lem_6 (m : ι → ℕ) (b : ι → OnePoint k) (N : Finset ι) (hb : Set.InjOn b N) {D : ℕ}
    {q : k[X]} (h0 : q ≠ 0) (hq : q.natDegree ≤ D) (h : ∀ v ∈ N, AuxNs6466 (b v) D (m v) q) :
    ∃ (e : ℕ) (r : k[X]), D = ∑ v ∈ N, m v + e ∧ r.natDegree ≤ e ∧ q = polyDef_6 m N b * r := by
  classical
  induction N using Finset.induction_on generalizing D q with
  | empty => exact ⟨D, q, by simp, hq, by simp [polyDef_6]⟩
  | insert v N aux_sym_6589 ih =>
    obtain ⟨e, r, rfl, hr, rfl⟩ := (h v (Finset.mem_insert_self v N)).aux_lem_569 h0 hq
    have aux_sym_8036 : ∀ w ∈ N, b v ≠ b w := fun w hw e =>
      aux_sym_6589 (hb (by simp) (by simp [hw]) e ▸ hw)
    obtain ⟨e', r', rfl, hr', rfl⟩ := ih (hb.mono (by simp)) (right_ne_zero_of_mul h0) hr
      fun w hw => (h w (Finset.mem_insert_of_mem hw)).of_poly_lem_33 (aux_sym_8036 w hw) hr
    refine ⟨e', r', by rw [Finset.sum_insert aux_sym_6589, add_assoc], hr', ?_⟩
    rw [polyDef_6, polyDef_6, Finset.prod_insert aux_sym_6589, mul_assoc]

end aux_sym_4249.aux_sym_1256.AuxNs6099
