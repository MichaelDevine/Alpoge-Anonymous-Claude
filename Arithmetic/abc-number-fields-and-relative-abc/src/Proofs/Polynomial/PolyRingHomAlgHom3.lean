module

public import Proofs.Measure.MeasurePolyMatrixDefs2

@[expose] public section

open Polynomial
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs5370
variable {K : Type} [Field K]

abbrev aux_sym_5331 : K[X] →+* RatFunc K := algebraMap K[X] (RatFunc K)
abbrev aux_sym_3790 (c : K) : RatFunc K := RatFunc.X - RatFunc.C c

theorem aux_eq_lem_2693 (c : K) : aux_sym_5331 (X - C c) = aux_sym_3790 c := by simp
theorem aux_lem_23658 {p : K[X]} (h : p ≠ 0) : aux_sym_5331 p ≠ 0 := RatFunc.algebraMap_ne_zero h
theorem aux_ne_zero_lem_234 (c : K) : aux_sym_3790 c ≠ 0 := aux_eq_lem_2693 c ▸ aux_lem_23658 (X_sub_C_ne_zero c)
theorem aux_eq_lem_8523 (r : RatFunc K) : aux_sym_5331 r.denom * r = aux_sym_5331 r.num := by
  have h := aux_lem_23658 r.denom_ne_zero
  rw [mul_comm, ← eq_div_iff h, r.num_div_denom]

theorem of_poly_eval_lem_5 {c : K} (p : K[X]) {q : K[X]} (hq : q.eval c ≠ 0) : auxDef_6210 (c : OnePoint K) (aux_sym_5331 p / aux_sym_5331 q) :=
  fun h => hq (eval_eq_zero_of_dvd_of_eval_eq_zero (RatFunc.denom_div_dvd p q) h)

theorem aux_iff_lem_1266 {r : RatFunc K} : auxDef_6210 OnePoint.infty r ↔ r.intDegree ≤ 0 := Iff.rfl

theorem aux_lem_10069 {s : OnePoint K} {r r' : RatFunc K} (h : auxDef_6210 s r) (h' : auxDef_6210 s r') : auxDef_6210 s (r * r') := by
  induction s using OnePoint.rec with
  | infty =>
    rw [aux_iff_lem_1266] at *
    rcases eq_or_ne r 0 with rfl | hr
    · simp
    rcases eq_or_ne r' 0 with rfl | hr'
    · simp
    rw [RatFunc.intDegree_mul hr hr']; omega
  | coe c =>
    intro h₀
    have := eval_eq_zero_of_dvd_of_eval_eq_zero (RatFunc.denom_mul_dvd r r') h₀
    rw [eval_mul] at this
    exact mul_ne_zero h h' this

theorem aux_lem_24887 {s : OnePoint K} {r r' : RatFunc K} (h : auxDef_6210 s r) (h' : auxDef_6210 s r') : auxDef_6210 s (r + r') := by
  induction s using OnePoint.rec with
  | infty =>
    rw [aux_iff_lem_1266] at *
    rcases eq_or_ne r' 0 with rfl | hr'
    · simpa using h
    rcases eq_or_ne (r + r') 0 with h₀ | h₀
    · simp [h₀]
    exact (RatFunc.intDegree_add_le hr' h₀).trans (max_le h h')
  | coe c =>
    intro h₀
    have := eval_eq_zero_of_dvd_of_eval_eq_zero (RatFunc.denom_add_dvd r r') h₀
    rw [eval_mul] at this
    exact mul_ne_zero h h' this

theorem aux_lem_27737 (s : OnePoint K) (a : K) : auxDef_6210 s (RatFunc.C a) := by
  induction s using OnePoint.rec with
  | infty => simp [aux_iff_lem_1266]
  | coe c => simp [auxDef_6210]

def AuxStruct4 (s : OnePoint K) : Subalgebra K (RatFunc K) where
  carrier := {r | auxDef_6210 s r}
  mul_mem' := aux_lem_10069
  add_mem' := aux_lem_24887
  algebraMap_mem' := aux_lem_27737 s

theorem aux_lem_8092 {s : OnePoint K} {r : RatFunc K} : r ∈ AuxStruct4 s ↔ auxDef_6210 s r := Iff.rfl
theorem mem_of_poly_lem_28 (c : K) (p : K[X]) : aux_sym_5331 p ∈ AuxStruct4 (c : OnePoint K) := by simp [aux_lem_8092, auxDef_6210]
theorem aux_mem_lem_1623 (c c' : K) : aux_sym_3790 c' ∈ AuxStruct4 (c : OnePoint K) := aux_eq_lem_2693 c' ▸ mem_of_poly_lem_28 c _
theorem aux_lem_535 {c : K} (p : K[X]) {q : K[X]} (hq : q.eval c ≠ 0) : aux_sym_5331 p / aux_sym_5331 q ∈ AuxStruct4 (c : OnePoint K) :=
  of_poly_eval_lem_5 p hq
theorem aux_lem_242 {c : K} {q : K[X]} (hq : q.eval c ≠ 0) : (aux_sym_5331 q)⁻¹ ∈ AuxStruct4 (c : OnePoint K) := by
  simpa using aux_lem_535 1 hq
theorem aux_mem_lem_41 (c : K) {a : ℤ} (ha : 0 ≤ a) : aux_sym_3790 c ^ a ∈ AuxStruct4 (c : OnePoint K) := by
  lift a to ℕ using ha
  rw [zpow_natCast]
  exact pow_mem (aux_mem_lem_1623 c c) a

theorem aux_eq_lem_15094 (a : ℤ) : (RatFunc.X ^ a : RatFunc K).intDegree = a := by
  have h (n : ℕ) : (RatFunc.X ^ n : RatFunc K).intDegree = n := by
    rw [← RatFunc.algebraMap_X, ← map_pow, RatFunc.intDegree_polynomial, natDegree_X_pow]
  rcases a with n | n
  · simpa using h n
  · rw [zpow_negSucc, RatFunc.intDegree_inv, h]; rfl

theorem poly_iff_lem_6 (a : ℤ) {p q : K[X]} (hp : p ≠ 0) (hq : q ≠ 0) :
    RatFunc.X ^ a * (aux_sym_5331 p / aux_sym_5331 q) ∈ AuxStruct4 (OnePoint.infty : OnePoint K) ↔ a + p.natDegree ≤ q.natDegree := by
  rw [aux_lem_8092, aux_iff_lem_1266, RatFunc.intDegree_mul (zpow_ne_zero _ RatFunc.X_ne_zero)
    (div_ne_zero (aux_lem_23658 hp) (aux_lem_23658 hq)), RatFunc.intDegree_div (aux_lem_23658 hp) (aux_lem_23658 hq),
    aux_eq_lem_15094, RatFunc.intDegree_polynomial, RatFunc.intDegree_polynomial]
  omega
theorem mem_of_poly_lem_14 (a : ℤ) {p q : K[X]} (hq : q ≠ 0) (h : a + p.natDegree ≤ q.natDegree) :
    RatFunc.X ^ a * (aux_sym_5331 p / aux_sym_5331 q) ∈ AuxStruct4 (OnePoint.infty : OnePoint K) := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  · exact (poly_iff_lem_6 a hp hq).2 h
theorem aux_mem_lem_2197 {a : ℤ} (ha : a ≤ 0) : RatFunc.X ^ a ∈ AuxStruct4 (OnePoint.infty : OnePoint K) := by
  rwa [aux_lem_8092, aux_iff_lem_1266, aux_eq_lem_15094]

theorem of_poly_lem_278 {c : K} {p : K[X]} {j : ℕ} {r : RatFunc K} (hr : r ∈ AuxStruct4 (c : OnePoint K))
    (h : aux_sym_5331 p = aux_sym_3790 c ^ j * r) : (X - C c) ^ j ∣ p := by
  have hc : IsCoprime ((X - C c) ^ j) r.denom :=
    ((irreducible_X_sub_C c).coprime_iff_not_dvd.2 fun hd => hr (dvd_iff_isRoot.1 hd)).pow_left
  refine hc.dvd_of_dvd_mul_left ⟨r.num, RatFunc.algebraMap_injective K ?_⟩
  rw [map_mul, map_mul, map_pow, aux_eq_lem_2693, h, ← aux_eq_lem_8523 r]
  ring

theorem eq_zero_of_sum_lem_14 {c : K} {e : ℕ} (a : Fin e → K) (j : Fin e)
    (h : (X - C c) ^ ((j : ℕ) + 1) ∣ ∑ i : Fin e, a i • (X - C c) ^ (i : ℕ)) : a j = 0 := by
  have h' := _root_.map_dvd (taylorAlgHom c) h
  simp only [map_pow, map_sum, map_smul, map_sub, taylorAlgHom_apply, taylor_X, taylor_C, add_sub_cancel_right] at h'
  have := X_pow_dvd_iff.1 h' j (Nat.lt_succ_self _)
  simpa [finsetSum_coeff, coeff_X_pow, Fin.val_inj] using this

section AuxNs5259
variable {k : ℕ} (b : Fin k → K) (n : Fin k → ℕ)
def polyProdDef_2 : K[X] := ∏ v, (X - C (b v)) ^ n v
theorem poly_lem_86 : (polyProdDef_2 b n).Monic := monic_prod_of_monic _ _ fun _ _ => (monic_X_sub_C _).pow _
theorem aux_ne_zero_lem_532 : polyProdDef_2 b n ≠ 0 := (poly_lem_86 b n).ne_zero
theorem poly_sum_eq_lem_3 : (polyProdDef_2 b n).natDegree = ∑ v, n v := by
  rw [polyProdDef_2, natDegree_prod_of_monic _ _ fun _ _ => (monic_X_sub_C _).pow _]
  simp [natDegree_pow]
variable {b}
theorem eval_ne_zero_lem_11 {s : K} (hs : ∀ v, s ≠ b v) : (polyProdDef_2 b n).eval s ≠ 0 := by
  rw [polyProdDef_2, eval_prod]
  exact Finset.prod_ne_zero_iff.2 fun v _ => by simp [sub_eq_zero, hs v]
theorem poly_eval_ne_zero_lem_4 (hb : Function.Injective b) (v : Fin k) :
    ∃ q : K[X], q.eval (b v) ≠ 0 ∧ polyProdDef_2 b n = (X - C (b v)) ^ n v * q := by
  refine ⟨∏ w ∈ Finset.univ.erase v, (X - C (b w)) ^ n w, ?_, (Finset.mul_prod_erase _ _ (Finset.mem_univ v)).symm⟩
  rw [eval_prod]
  refine Finset.prod_ne_zero_iff.2 fun w hw => ?_
  simp [sub_eq_zero, hb.eq_iff, (Finset.ne_of_mem_erase hw).symm]
end AuxNs5259

end aux_sym_4249.aux_sym_1256.AuxNs5370
