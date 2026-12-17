module
public import Proofs.Measure.MeasurePolyZmod4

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
  induction b using OnePoint.rec <;> simp only [eq_of_poly_lem_166, eq_of_poly_lem_154, reflect_zero, zero_comp]

theorem aux_lem_18486 (b : OnePoint k) (D : ℕ) (p q : k[X]) : aux_decl_367 b D (p - q) = aux_decl_367 b D p - aux_decl_367 b D q := by
  induction b using OnePoint.rec <;> simp only [eq_of_poly_lem_166, eq_of_poly_lem_154, reflect_sub, sub_comp]

theorem eq_of_poly_lem_224 (b : OnePoint k) (D : ℕ) (a : k) (q : k[X]) : aux_decl_367 b D (C a * q) = C a * aux_decl_367 b D q := by
  induction b using OnePoint.rec <;>
    simp only [eq_of_poly_lem_166, eq_of_poly_lem_154, reflect_C_mul, mul_comp, C_comp]

theorem aux_lem_10792 (b : OnePoint k) {D E : ℕ} {p q : k[X]} (hp : p.natDegree ≤ D) (hq : q.natDegree ≤ E) :
    aux_decl_367 b (D + E) (p * q) = aux_decl_367 b D p * aux_decl_367 b E q := by
  induction b using OnePoint.rec <;> simp only [eq_of_poly_lem_166, eq_of_poly_lem_154, reflect_mul p q hp hq, mul_comp]

theorem aux_eq_lem_12255 (b : OnePoint k) : aux_decl_367 b 0 (1 : k[X]) = 1 := by
  induction b using OnePoint.rec <;> simp only [eq_of_poly_lem_166, eq_of_poly_lem_154, reflect_one, pow_zero, one_comp]

theorem eq_of_poly_lem_205 (b : OnePoint k) {p : k[X]} (hp : p.natDegree ≤ 1) (m : ℕ) :
    aux_decl_367 b m (p ^ m) = aux_decl_367 b 1 p ^ m := by
  induction m with
  | zero => rw [pow_zero, pow_zero, aux_eq_lem_12255]
  | succ m ih =>
    rw [pow_succ, pow_succ, aux_lem_10792 b (natDegree_pow_le_of_le m hp |>.trans (by rw [mul_one])) hp, ih]

theorem poly_lem_144 (b : OnePoint k) : (aux_sym_378 b).Monic := by
  induction b using OnePoint.rec <;> [exact monic_one; exact monic_X_sub_C _]

theorem poly_le_lem_88 (b : OnePoint k) : (aux_sym_378 b).natDegree ≤ 1 := by
  induction b using OnePoint.rec <;>
    simp only [aux_eq_lem_3273, aux_eq_lem_15455, natDegree_one, natDegree_X_sub_C, zero_le_one, le_refl]

theorem poly_le_lem_13 (b : OnePoint k) (m : ℕ) : (aux_sym_378 b ^ m).natDegree ≤ m := by
  simpa using natDegree_pow_le_of_le m (poly_le_lem_88 b)

theorem aux_eq_lem_2195 (b : OnePoint k) : aux_decl_367 b 1 (aux_sym_378 b) = X := by
  induction b using OnePoint.rec <;>
    simp only [aux_eq_lem_3273, aux_eq_lem_15455, eq_of_poly_lem_166, eq_of_poly_lem_154, reflect_one, pow_one, sub_comp, X_comp, C_comp,
      add_sub_cancel_right]

theorem poly_le_lem_58 (b : OnePoint k) (e : ℕ) : (auxDef_4668 b e).natDegree ≤ e := by
  induction b using OnePoint.rec <;>
    [exact natDegree_X_pow_le e; exact (natDegree_one (R := k)).trans_le (Nat.zero_le e)]

theorem aux_eq_lem_5252 (b : OnePoint k) (e : ℕ) : aux_decl_367 b e (auxDef_4668 b e) = 1 := by
  induction b using OnePoint.rec with
  | infty =>
    show reflect e (X ^ e) = 1
    rw [reflect_monomial, revAt_le le_rfl, Nat.sub_self, pow_zero]
  | coe c => exact one_comp

theorem aux_lem_898 {b b' : OnePoint k} (h : b ≠ b') : IsCoprime X (aux_decl_367 b' 1 (aux_sym_378 b)) := by
  induction b using OnePoint.rec with
  | infty =>
    induction b' using OnePoint.rec with
    | infty => exact absurd rfl h
    | coe c' => rw [aux_eq_lem_3273, eq_of_poly_lem_154, one_comp]; exact isCoprime_one_right
  | coe c =>
    induction b' using OnePoint.rec with
    | infty =>
      have hX : reflect 1 (X : k[X]) = 1 := by
        rw [← pow_one (X : k[X]), reflect_monomial, revAt_le le_rfl, Nat.sub_self, pow_zero]
      rw [aux_eq_lem_15455, eq_of_poly_lem_166, reflect_sub, reflect_C, hX]
      exact ⟨C c, 1, by ring⟩
    | coe c' =>
      have hd : c' - c ≠ 0 := sub_ne_zero.2 fun e => h (by rw [e])
      rw [aux_eq_lem_15455, eq_of_poly_lem_154, sub_comp, X_comp, C_comp]
      refine ⟨-C (c' - c)⁻¹, C (c' - c)⁻¹, ?_⟩
      have e : -C (c' - c)⁻¹ * X + C (c' - c)⁻¹ * (X + C c' - C c) = C ((c' - c)⁻¹ * (c' - c)) := by
        simp only [C_mul, C_sub]; ring
      rw [e, inv_mul_cancel₀ hd, C_1]

theorem of_poly_lem_184 (b : OnePoint k) (D : ℕ) (q : k[X]) : AuxNs6466 b D 0 q := by
  rw [AuxNs6466, pow_zero]; exact one_dvd _

theorem aux_lem_30857 (b : OnePoint k) (D m : ℕ) : AuxNs6466 b D m (0 : k[X]) := by
  rw [AuxNs6466, poly_eq_zero_lem_15]; exact dvd_zero _

theorem AuxNs6466.mono {b : OnePoint k} {D m m' : ℕ} {q : k[X]} (h : AuxNs6466 b D m q) (hm : m' ≤ m) :
    AuxNs6466 b D m' q :=
  (pow_dvd_pow X hm).trans h

theorem AuxNs6466.aux_sym_60 {b : OnePoint k} {D m : ℕ} {p q : k[X]} (hp : AuxNs6466 b D m p) (hq : AuxNs6466 b D m q) :
    AuxNs6466 b D m (p - q) := by
  rw [AuxNs6466, aux_lem_18486]; exact dvd_sub hp hq

theorem AuxNs6466.aux_lem_207 {b : OnePoint k} {D m : ℕ} {q : k[X]} (a : k) (hq : AuxNs6466 b D m q) : AuxNs6466 b D m (C a * q) := by
  rw [AuxNs6466, eq_of_poly_lem_224]; exact hq.mul_left _

theorem AuxNs6466.mul {b : OnePoint k} {D E m m' : ℕ} {p q : k[X]} (dp : p.natDegree ≤ D) (dq : q.natDegree ≤ E)
    (hp : AuxNs6466 b D m p) (hq : AuxNs6466 b E m' q) : AuxNs6466 b (D + E) (m + m') (p * q) := by
  rw [AuxNs6466, aux_lem_10792 b dp dq, pow_add]; exact mul_dvd_mul hp hq

theorem aux_lem_22946 (b : OnePoint k) (m : ℕ) : AuxNs6466 b m m (aux_sym_378 b ^ m) := by
  rw [AuxNs6466, eq_of_poly_lem_205 b (poly_le_lem_88 b), aux_eq_lem_2195]

private theorem poly_eq_lem_175 (D : ℕ) (q : k[X]) : aux_sym_7900 OnePoint.infty D q = D - q.natDegree := rfl
private theorem eq_of_poly_lem_196 (c : k) (D : ℕ) (q : k[X]) : aux_sym_7900 (c : OnePoint k) D q = rootMultiplicity c q := rfl
private theorem of_poly_lem_113 {p q : k[X]} (r : k[X]) (h : p ∣ q) : p.comp r ∣ q.comp r := by
  obtain ⟨s, rfl⟩ := h; exact ⟨s.comp r, mul_comp p s r⟩

theorem iff_of_poly_lem_9 {b : OnePoint k} {D m : ℕ} {q : k[X]} (h0 : q ≠ 0) (hq : q.natDegree ≤ D) :
    AuxNs6466 b D m q ↔ m ≤ aux_sym_7900 b D q := by
  induction b using OnePoint.rec with
  | infty =>
    rw [AuxNs6466, eq_of_poly_lem_166, poly_eq_lem_175, X_pow_dvd_iff]
    constructor
    · intro H
      by_contra hlt
      have h1 := H (D - q.natDegree) (by omega)
      rw [coeff_reflect, revAt_le (by omega), Nat.sub_sub_self hq] at h1
      exact h0 (leadingCoeff_eq_zero.1 h1)
    · intro H d hd
      rw [coeff_reflect, revAt_le (by omega)]
      exact coeff_eq_zero_of_natDegree_lt (by omega)
  | coe c =>
    rw [AuxNs6466, eq_of_poly_lem_154, eq_of_poly_lem_196, le_rootMultiplicity_iff h0]
    constructor
    · intro H
      have h1 := of_poly_lem_113 (X - C c) H
      simpa [comp_assoc, X_pow_comp] using h1
    · intro H
      have h1 := of_poly_lem_113 (X + C c) H
      simpa [pow_comp] using h1

theorem aux_iff_lem_1017 {b : OnePoint k} {D m : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) :
    AuxNs6466 b D m q ↔ q = 0 ∨ m ≤ aux_sym_7900 b D q := by
  by_cases h0 : q = 0
  · subst h0; simp only [true_or, iff_true]; exact aux_lem_30857 b D m
  · simp only [h0, false_or]; exact iff_of_poly_lem_9 h0 hq

theorem aux_eq_lem_4329 (b : OnePoint k) {D E : ℕ} {p q : k[X]} (dp : p.natDegree ≤ D) (dq : q.natDegree ≤ E)
    (hp : p ≠ 0) (hq : q ≠ 0) : aux_sym_7900 b (D + E) (p * q) = aux_sym_7900 b D p + aux_sym_7900 b E q := by
  induction b using OnePoint.rec <;>
    simp only [poly_eq_lem_175, eq_of_poly_lem_196, natDegree_mul hp hq, rootMultiplicity_mul (mul_ne_zero hp hq)]
  omega

theorem AuxNs6466.exists_of_poly_lem {b : OnePoint k} {D m : ℕ} {p q : k[X]} (hp : AuxNs6466 b D m p) (hq : AuxNs6466 b D m q)
    (hp' : ¬ AuxNs6466 b D (m + 1) p) : ∃ a : k, AuxNs6466 b D (m + 1) (q - C a * p) := by
  obtain ⟨p', aux_sym_2⟩ := hp
  obtain ⟨q', eq⟩ := hq
  have h0 : p'.coeff 0 ≠ 0 := fun h => hp' (by rw [AuxNs6466, aux_sym_2, pow_succ]; exact mul_dvd_mul_left _ (X_dvd_iff.2 h))
  refine ⟨q'.coeff 0 / p'.coeff 0, ?_⟩
  have hx : X ∣ q' - C (q'.coeff 0 / p'.coeff 0) * p' := by
    rw [X_dvd_iff, coeff_sub, coeff_C_mul, div_mul_cancel₀ _ h0, sub_self]
  rw [AuxNs6466, aux_lem_18486, eq_of_poly_lem_224, aux_sym_2, eq, pow_succ,
    show X ^ m * q' - C (q'.coeff 0 / p'.coeff 0) * (X ^ m * p') =
      X ^ m * (q' - C (q'.coeff 0 / p'.coeff 0) * p') by ring]
  exact mul_dvd_mul_left _ hx

theorem AuxNs6466.aux_lem_569 {b : OnePoint k} {D m : ℕ} {q : k[X]} (h : AuxNs6466 b D m q) (h0 : q ≠ 0)
    (hq : q.natDegree ≤ D) : ∃ (e : ℕ) (r : k[X]), D = m + e ∧ r.natDegree ≤ e ∧ q = aux_sym_378 b ^ m * r := by
  have hm := (iff_of_poly_lem_9 h0 hq).1 h
  induction b using OnePoint.rec with
  | infty =>
    rw [poly_eq_lem_175] at hm
    exact ⟨D - m, q, by omega, by omega, by rw [aux_eq_lem_3273, one_pow, one_mul]⟩
  | coe c =>
    rw [eq_of_poly_lem_196, le_rootMultiplicity_iff h0] at hm
    obtain ⟨r, rfl⟩ := hm
    have hr : r ≠ 0 := right_ne_zero_of_mul h0
    have hd := natDegree_mul (pow_ne_zero m (X_sub_C_ne_zero c)) hr
    rw [natDegree_pow, natDegree_X_sub_C, mul_one] at hd
    exact ⟨D - m, r, by omega, by omega, by rw [aux_eq_lem_15455]⟩

theorem AuxNs6466.of_poly_lem_33 {b b' : OnePoint k} (hb : b ≠ b') {m e m' : ℕ} {r : k[X]} (hr : r.natDegree ≤ e)
    (h : AuxNs6466 b' (m + e) m' (aux_sym_378 b ^ m * r)) : AuxNs6466 b' e m' r := by
  rw [AuxNs6466, aux_lem_10792 b' (poly_le_lem_13 b m) hr, eq_of_poly_lem_205 b' (poly_le_lem_88 b)] at h
  exact ((aux_lem_898 hb).pow).dvd_of_dvd_mul_left h

def polyDef_6 (m : ι → ℕ) (N : Finset ι) (b : ι → OnePoint k) : k[X] := ∏ v ∈ N, aux_sym_378 (b v) ^ m v

theorem ne_zero_of_finset_lem_40 (m : ι → ℕ) (N : Finset ι) (b : ι → OnePoint k) : polyDef_6 m N b ≠ 0 := by
  exact Finset.prod_ne_zero_iff.2 fun v _ => pow_ne_zero _ (poly_lem_144 (b v)).ne_zero

theorem poly_sum_le_of_finset_lem_7 (m : ι → ℕ) (N : Finset ι) (b : ι → OnePoint k) :
    (polyDef_6 m N b).natDegree ≤ ∑ v ∈ N, m v := by
  exact le_trans (natDegree_prod_le N _) (Finset.sum_le_sum fun v _ => poly_le_lem_13 (b v) (m v))

theorem eq_of_finset_lem_419 (n : ι → ℕ) (N : Finset ι) (b : ι → OnePoint k) :
    polyDef_6 (fun v => 2 * n v) N b = polyProdDef_10 n N b := by
  refine Finset.prod_congr rfl fun v _ => ?_
  induction b v using OnePoint.rec with
  | infty => exact one_pow _
  | coe c => rfl

theorem sum_mem_of_finset_lem_71 (m : ι → ℕ) {N : Finset ι} (b : ι → OnePoint k) {v : ι} (aux_sym_6589 : v ∈ N) :
    AuxNs6466 (b v) (∑ w ∈ N, m w) (m v) (polyDef_6 m N b) := by
  classical
  have h := AuxNs6466.mul (poly_le_lem_13 (b v) (m v)) (poly_sum_le_of_finset_lem_7 m (N.erase v) b) (aux_lem_22946 (b v) (m v))
    (of_poly_lem_184 (b v) _ (polyDef_6 m (N.erase v) b))
  rwa [add_zero, Finset.add_sum_erase N m aux_sym_6589, polyDef_6, Finset.mul_prod_erase N (fun w => aux_sym_378 (b w) ^ m w) aux_sym_6589] at h

theorem poly_sum_le_of_finset_lem_6 (m : ι → ℕ) (b : ι → OnePoint k) (N : Finset ι) (hb : Set.InjOn b N) {D : ℕ}
    {q : k[X]} (h0 : q ≠ 0) (hq : q.natDegree ≤ D) (h : ∀ v ∈ N, AuxNs6466 (b v) D (m v) q) :
    ∃ (e : ℕ) (r : k[X]), D = ∑ v ∈ N, m v + e ∧ r.natDegree ≤ e ∧ q = polyDef_6 m N b * r := by
  classical
  induction N using Finset.induction_on generalizing D q with
  | empty => exact ⟨D, q, by simp, hq, by simp [polyDef_6]⟩
  | insert a s ha ih =>
    obtain ⟨e1, r1, hD, hr1, rfl⟩ := (h a (Finset.mem_insert_self a s)).aux_lem_569 h0 hq
    have hb' : Set.InjOn b s := hb.mono (by simp)
    have h1 : ∀ w ∈ s, AuxNs6466 (b w) e1 (m w) r1 := fun w hw => by
      have aux_sym_8036 : b a ≠ b w := fun e => ha (by
        rw [hb (by simp) (by simp [hw]) e]; exact hw)
      have := h w (Finset.mem_insert_of_mem hw)
      rw [hD] at this
      exact AuxNs6466.of_poly_lem_33 aux_sym_8036 hr1 this
    obtain ⟨e, r, he, hr, rfl⟩ := ih hb' (right_ne_zero_of_mul h0) hr1 h1
    refine ⟨e, r, by rw [Finset.sum_insert ha]; omega, hr, ?_⟩
    simp only [polyDef_6, Finset.prod_insert ha, mul_assoc]

end aux_sym_4249.aux_sym_1256.AuxNs6099
