module
public import Proofs.Measure.MeasurePolyMatrixDefs7

@[expose] public section

open Polynomial
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs5370
variable {K : Type} [Field K]

abbrev aux_sym_5331 : K[X] →+* RatFunc K := algebraMap K[X] (RatFunc K)
abbrev aux_sym_3790 (c : K) : RatFunc K := RatFunc.X - RatFunc.C c

theorem aux_eq_lem_2693 (c : K) : aux_sym_5331 (X - C c) = aux_sym_3790 c := by simp [aux_sym_5331, aux_sym_3790]
theorem aux_lem_23658 {p : K[X]} (h : p ≠ 0) : aux_sym_5331 p ≠ 0 := RatFunc.algebraMap_ne_zero h
theorem aux_ne_zero_lem_234 (c : K) : aux_sym_3790 c ≠ 0 := aux_eq_lem_2693 c ▸ aux_lem_23658 (X_sub_C_ne_zero c)
theorem aux_eq_lem_8523 (r : RatFunc K) : aux_sym_5331 r.denom * r = aux_sym_5331 r.num := by
  rw [mul_comm, ← (div_eq_iff (aux_lem_23658 r.denom_ne_zero)).1 (RatFunc.num_div_denom r)]

theorem of_poly_eval_lem_5 {c : K} (p : K[X]) {q : K[X]} (hq : q.eval c ≠ 0) : auxDef_6210 (c : OnePoint K) (aux_sym_5331 p / aux_sym_5331 q) := by
  obtain ⟨d, hd⟩ := (RatFunc.denom_dvd (q := q) (by rintro rfl; simp at hq)).2 ⟨p, rfl⟩
  exact fun h0 => hq (by rw [hd, eval_mul]; exact mul_eq_zero_of_left h0 _)

theorem aux_iff_lem_1266 {r : RatFunc K} : auxDef_6210 OnePoint.infty r ↔ r.intDegree ≤ 0 := Iff.rfl

theorem aux_lem_10069 {s : OnePoint K} {r r' : RatFunc K} (h : auxDef_6210 s r) (h' : auxDef_6210 s r') : auxDef_6210 s (r * r') := by
  induction s using OnePoint.rec with
  | infty =>
    change (r * r').intDegree ≤ 0
    rcases eq_or_ne r 0 with rfl | hr
    · simp [RatFunc.intDegree_zero]
    rcases eq_or_ne r' 0 with rfl | hr'
    · simp [RatFunc.intDegree_zero]
    exact (RatFunc.intDegree_mul hr hr').trans_le (add_nonpos h h')
  | coe c =>
    obtain ⟨d, hd⟩ := RatFunc.denom_mul_dvd r r'
    exact fun h0 => mul_ne_zero h h' (by simpa [h0] using congrArg (eval c) hd)

theorem aux_lem_24887 {s : OnePoint K} {r r' : RatFunc K} (h : auxDef_6210 s r) (h' : auxDef_6210 s r') : auxDef_6210 s (r + r') := by
  induction s using OnePoint.rec with
  | infty =>
    change (r + r').intDegree ≤ 0
    rcases eq_or_ne r' 0 with rfl | hr'
    · rw [add_zero]; exact h
    rcases eq_or_ne (r + r') 0 with hs | hs
    · simp [hs, RatFunc.intDegree_zero]
    exact (RatFunc.intDegree_add_le hr' hs).trans (max_le h h')
  | coe c =>
    obtain ⟨d, hd⟩ := RatFunc.denom_add_dvd r r'
    exact fun h0 => mul_ne_zero h h' (by simpa [h0] using congrArg (eval c) hd)

theorem aux_lem_27737 (s : OnePoint K) (a : K) : auxDef_6210 s (RatFunc.C a) := by
  induction s using OnePoint.rec with
  | infty => exact (RatFunc.intDegree_C a).le
  | coe c => exact (show (RatFunc.C a).denom.eval c ≠ 0 by simp [RatFunc.denom_C])

def AuxStruct4 (s : OnePoint K) : Subalgebra K (RatFunc K) where
  carrier := {r | auxDef_6210 s r}
  mul_mem' := aux_lem_10069
  add_mem' := aux_lem_24887
  algebraMap_mem' := aux_lem_27737 s

theorem aux_lem_8092 {s : OnePoint K} {r : RatFunc K} : r ∈ AuxStruct4 s ↔ auxDef_6210 s r := Iff.rfl
theorem mem_of_poly_lem_28 (c : K) (p : K[X]) : aux_sym_5331 p ∈ AuxStruct4 (c : OnePoint K) :=
  show (aux_sym_5331 p).denom.eval c ≠ 0 by simp [RatFunc.denom_algebraMap]
theorem aux_mem_lem_1623 (c c' : K) : aux_sym_3790 c' ∈ AuxStruct4 (c : OnePoint K) := aux_eq_lem_2693 c' ▸ mem_of_poly_lem_28 c _
theorem aux_lem_535 {c : K} (p : K[X]) {q : K[X]} (hq : q.eval c ≠ 0) : aux_sym_5331 p / aux_sym_5331 q ∈ AuxStruct4 (c : OnePoint K) := of_poly_eval_lem_5 p hq
theorem aux_lem_242 {c : K} {q : K[X]} (hq : q.eval c ≠ 0) : (aux_sym_5331 q)⁻¹ ∈ AuxStruct4 (c : OnePoint K) := by simpa using aux_lem_535 1 hq
theorem aux_mem_lem_41 (c : K) {a : ℤ} (ha : 0 ≤ a) : aux_sym_3790 c ^ a ∈ AuxStruct4 (c : OnePoint K) := by
  lift a to ℕ using ha
  rw [zpow_natCast]
  exact pow_mem (aux_mem_lem_1623 c c) a

theorem aux_eq_lem_15094 (a : ℤ) : (RatFunc.X ^ a : RatFunc K).intDegree = a := by
  have h (n : ℕ) : (RatFunc.X ^ n : RatFunc K).intDegree = n := by
    rw [← RatFunc.algebraMap_X, ← map_pow, RatFunc.intDegree_polynomial, natDegree_X_pow]
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg a
  · rw [zpow_natCast, h]
  · rw [zpow_neg, zpow_natCast, RatFunc.intDegree_inv, h]

theorem poly_iff_lem_6 (a : ℤ) {p q : K[X]} (hp : p ≠ 0) (hq : q ≠ 0) :
    RatFunc.X ^ a * (aux_sym_5331 p / aux_sym_5331 q) ∈ AuxStruct4 (OnePoint.infty : OnePoint K) ↔ a + p.natDegree ≤ q.natDegree := by
  rw [aux_lem_8092]
  change _ ≤ 0 ↔ _
  rw [RatFunc.intDegree_mul (zpow_ne_zero _ RatFunc.X_ne_zero)
      (div_ne_zero (aux_lem_23658 hp) (aux_lem_23658 hq)),
    aux_eq_lem_15094, RatFunc.intDegree_div (aux_lem_23658 hp) (aux_lem_23658 hq),
    RatFunc.intDegree_polynomial, RatFunc.intDegree_polynomial]
  omega
theorem mem_of_poly_lem_14 (a : ℤ) {p q : K[X]} (hq : q ≠ 0) (h : a + p.natDegree ≤ q.natDegree) :
    RatFunc.X ^ a * (aux_sym_5331 p / aux_sym_5331 q) ∈ AuxStruct4 (OnePoint.infty : OnePoint K) := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  exact (poly_iff_lem_6 a hp hq).2 h
theorem aux_mem_lem_2197 {a : ℤ} (ha : a ≤ 0) : RatFunc.X ^ a ∈ AuxStruct4 (OnePoint.infty : OnePoint K) :=
  aux_lem_8092.2 (show (RatFunc.X ^ a : RatFunc K).intDegree ≤ 0 by rw [aux_eq_lem_15094]; exact ha)

theorem of_poly_lem_278 {c : K} {p : K[X]} {j : ℕ} {r : RatFunc K} (hr : r ∈ AuxStruct4 (c : OnePoint K))
    (h : aux_sym_5331 p = aux_sym_3790 c ^ j * r) : (X - C c) ^ j ∣ p := by
  have hd : r.denom.eval c ≠ 0 := aux_lem_8092.1 hr
  have key : aux_sym_5331 (p * r.denom) = aux_sym_5331 ((X - C c) ^ j * r.num) := by
    simp only [map_mul, map_pow, aux_eq_lem_2693, h, ← aux_eq_lem_8523]
    ring
  have hdvd : (X - C c) ^ j ∣ p * r.denom :=
    ⟨r.num, IsFractionRing.injective K[X] (RatFunc K) key⟩
  have hcop : IsCoprime ((X - C c) ^ j) r.denom :=
    ((irreducible_X_sub_C c).coprime_iff_not_dvd.2 (by rwa [dvd_iff_isRoot])).pow_left
  exact hcop.dvd_of_dvd_mul_right hdvd

theorem eq_zero_of_sum_lem_14 {c : K} {e : ℕ} (a : Fin e → K) (j : Fin e)
    (h : (X - C c) ^ ((j : ℕ) + 1) ∣ ∑ i : Fin e, a i • (X - C c) ^ (i : ℕ)) : a j = 0 := by
  obtain ⟨g, hg⟩ := h
  have hc := congrArg (fun q => q.comp (X + C c)) hg
  simp only [sum_comp, smul_comp, pow_comp, sub_comp, X_comp, C_comp, mul_comp,
    add_sub_cancel_right] at hc
  have := X_pow_dvd_iff.1 ⟨_, hc⟩ j (Nat.lt_succ_self _)
  simpa [finsetSum_coeff, coeff_X_pow, Fin.val_inj] using this

section AuxNs5259
variable {k : ℕ} (b : Fin k → K) (n : Fin k → ℕ)
def polyProdDef_2 : K[X] := ∏ v, (X - C (b v)) ^ n v
theorem poly_lem_86 : (polyProdDef_2 b n).Monic :=
  monic_prod_of_monic _ _ fun _ _ => (monic_X_sub_C _).pow _
theorem aux_ne_zero_lem_532 : polyProdDef_2 b n ≠ 0 := (poly_lem_86 b n).ne_zero
theorem poly_sum_eq_lem_3 : (polyProdDef_2 b n).natDegree = ∑ v, n v := by
  rw [polyProdDef_2, natDegree_prod_of_monic (h := fun _ _ => (monic_X_sub_C _).pow _)]
  simp [natDegree_pow]
variable {b}
theorem eval_ne_zero_lem_11 {s : K} (hs : ∀ v, s ≠ b v) : (polyProdDef_2 b n).eval s ≠ 0 := by
  rw [polyProdDef_2, eval_prod, Finset.prod_ne_zero_iff]
  exact fun v _ => by simpa [eval_pow] using pow_ne_zero (n v) (sub_ne_zero.2 (hs v))
theorem poly_eval_ne_zero_lem_4 (hb : Function.Injective b) (v : Fin k) :
    ∃ q : K[X], q.eval (b v) ≠ 0 ∧ polyProdDef_2 b n = (X - C (b v)) ^ n v * q := by
  refine ⟨∏ w ∈ Finset.univ.erase v, (X - C (b w)) ^ n w, ?_,
    (Finset.mul_prod_erase _ _ (Finset.mem_univ v)).symm⟩
  rw [eval_prod, Finset.prod_ne_zero_iff]
  intro w hw
  rw [eval_pow, eval_sub, eval_X, eval_C]
  exact pow_ne_zero _ (sub_ne_zero.2 fun e => Finset.ne_of_mem_erase hw (hb e).symm)
end AuxNs5259

end aux_sym_4249.aux_sym_1256.AuxNs5370
