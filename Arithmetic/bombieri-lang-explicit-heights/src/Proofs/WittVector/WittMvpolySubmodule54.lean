module
public import Proofs.WittVector.WittMvpolyRingHomDefs2

@[expose] public section

noncomputable section
namespace aux_sym_4249.AuxNs4096.aux_sym_9450.AuxNs2270
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ} (v : Fin 3) (e : ℕ)

variable (m) in
def aux_sym_10412 : aux_sym_384 (auxDef_13604 (m + 1)) := ⟨(4, 0), Nat.succ_pos m⟩

variable (p K m) in
def aux_sym_7793 : AuxStruct4 K (auxDef_13604 (m + 1)) := X (aux_sym_10412 m) ^ p ^ m - X (aux_sym_4387 (m + 1))

theorem aux_eq_lem_9895 : ((p ^ m : ℕ) : ℝ) * aux_sym_3308 p (aux_sym_10412 m) = 1 := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have : aux_sym_3308 p (aux_sym_10412 m) = (p : ℝ) ^ (0 + 1) / (p : ℝ) ^ (m + 1) := rfl
  rw [this]
  push_cast
  field_simp
  ring

theorem aux_eq_lem_5566 : aux_sym_3308 p (aux_sym_4387 (m + 1)) = 1 := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have : aux_sym_3308 p (aux_sym_4387 (m + 1)) = (p : ℝ) ^ (0 + 1) / (p : ℝ) ^ 1 := rfl
  rw [this, div_self (pow_ne_zero _ hp)]

theorem aux_mem_lem_716 {ω : Fin 7 → ℝ} (h4 : ω 4 = 1) (aux_sym_10106 : ω 6 = 1) : aux_sym_7793 p K m ∈ submoduleDef_85 p _ K ω 1 := by
  refine sub_mem ?_ ?_
  · have := aux_mem_lem_684 (p := p) (K := K) (ω := ω) (aux_sym_10412 m) (p ^ m)
    rwa [show ω (aux_sym_10412 m).1.1 = 1 from h4, one_mul, aux_eq_lem_9895] at this
  · have := aux_mem_lem_684 (p := p) (K := K) (ω := ω) (aux_sym_4387 (m + 1)) 1
    rwa [show ω (aux_sym_4387 (m + 1)).1.1 = 1 from aux_sym_10106, aux_eq_lem_5566, pow_one, Nat.cast_one, mul_one, mul_one] at this

theorem aux_mem_lem_1727 {ω : Fin 7 → ℝ} (aux_sym_10106 : ω 6 = 1) (k : ℕ) :
    (X (aux_sym_4387 (m + 1)) ^ k : AuxStruct4 K (auxDef_13604 (m + 1))) ∈ submoduleDef_85 p _ K ω k := by
  have := aux_mem_lem_684 (p := p) (K := K) (ω := ω) (aux_sym_4387 (m + 1)) k
  rwa [show ω (aux_sym_4387 (m + 1)).1.1 = 1 from aux_sym_10106, aux_eq_lem_5566, mul_one, mul_one] at this

theorem aux_eq_lem_2524 {ι : Type} {dep : ι → ℕ} (y : ι → ℤ) (w : aux_sym_384 dep) (h : w.1.2 = 0) :
    aux_sym_79 dep K (wittDef_21 p K y) (X w) = C (y w.1.1 : K) + X w := by
  have hX : (aux_sym_3790 p dep K w.1.1).coeff w.1.2 = X w := by rw [← aux_lem_23598 (K := K), aux_eq_lem_5603]
  rw [aux_sym_79, aux_lem_23598, ← hX, h, Pi.add_apply, WittVector.add_coeff_zero, aux_sym_3628.map, WittVector.map_coeff, coeff_eq_lem_134]

theorem aux_eq_lem_3430 [CharP K p] (z : Fin 3 → ℤ) : aux_sym_79 _ K (wittDef_21 p K (sig v e z)) (aux_sym_7793 p K m) = aux_sym_7793 p K m := by
  have hz : ((z 1 : ℤ) : K) ^ p ^ m = z 1 := map_intCast (iterateFrobenius K p m) (z 1)
  have h4 : aux_sym_79 _ K (wittDef_21 p K (sig v e z)) (X (aux_sym_10412 m)) = C (z 1 : K) + X (aux_sym_10412 m) := aux_eq_lem_2524 (sig v e z) _ rfl
  have aux_sym_10106 : aux_sym_79 _ K (wittDef_21 p K (sig v e z)) (X (aux_sym_4387 (m + 1))) = C (z 1 : K) + X (aux_sym_4387 (m + 1)) :=
    aux_eq_lem_2524 (sig v e z) _ rfl
  rw [aux_sym_7793, map_sub, map_pow, h4, aux_sym_10106, add_pow_char_pow, ← map_pow, hz]
  ring

theorem aux_mem_lem_572 [CharP K p] (z : Fin 3 → ℤ) {θ : ℝ} {i : ℕ} (hi : θ < i) :
    aux_sym_7793 p K m ^ i ∈ submoduleComapDef _ K (wittDef_21 p K (sig v e z)) (aux_sym_5845 aux_sym_62) θ := by
  show aux_sym_79 _ K (wittDef_21 p K (sig v e z)) (aux_sym_7793 p K m ^ i) ∈ submoduleDef_80 p _ K (aux_sym_5845 aux_sym_62) θ
  rw [map_pow, aux_eq_lem_3430]
  have h := aux_mem_lem_716 (p := p) (K := K) (m := m) (ω := aux_sym_5845 aux_sym_62) (by simp [aux_sym_5845, aux_sym_62]) (by simp [aux_sym_5845, aux_sym_62])
  exact aux_mem_lem_2193 (aux_mem_lem_633 (aux_mem_lem_1686 h i)) (by simpa using hi)

theorem split [CharP K p] {g θ N : ℝ} {k : ℕ} (hk : g + θ < k) {B : AuxStruct4 K (auxDef_13604 (m + 1))}
    (hB : X (aux_sym_10412 m) ^ (p ^ m * k) * B ∈ aux_sym_8139 p _ K N) :
    X (aux_sym_10412 m) ^ (p ^ m * k) * B ∈ ((⨅ z : Fin 3 → ℤ, submoduleComapDef _ K (wittDef_21 p K (sig v e z)) (aux_sym_5845 aux_sym_62) θ) ⊓ aux_sym_8139 p _ K N) ⊔
      (submoduleDef_80 p _ K (aux_sym_5845 {6}) g ⊓ aux_sym_8139 p _ K N) := by
  have hB' : B ∈ submoduleDef_41 p _ K 1 (N - k) := by
    have := aux_mem_lem_901 hB
    rwa [Pi.one_apply, one_mul, Nat.cast_mul, mul_right_comm, aux_eq_lem_9895, one_mul] at this
  have hx : (X (aux_sym_10412 m) ^ p ^ m : AuxStruct4 K (auxDef_13604 (m + 1))) = aux_sym_7793 p K m + X (aux_sym_4387 (m + 1)) := by rw [aux_sym_7793, sub_add_cancel]
  rw [pow_mul, hx, add_pow, Finset.sum_mul]
  refine sum_mem fun i hi => ?_
  have hik : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  rw [mul_right_comm, ← nsmul_eq_mul']
  refine nsmul_mem ?_ _
  have hN : aux_sym_7793 p K m ^ i * X (aux_sym_4387 (m + 1)) ^ (k - i) * B ∈ aux_sym_8139 p _ K N := by
    have h := aux_mem_lem_745 (aux_mem_lem_1686 (aux_mem_lem_716 (p := p) (K := K) (m := m) (ω := 1) rfl rfl) i) (aux_mem_lem_1727 rfl (k - i))
    convert aux_mem_lem_2493 (aux_mem_lem_382 h) hB' using 2
    rw [Nat.cast_sub hik]; ring
  by_cases hθ : θ < i
  · refine Submodule.mem_sup_left ⟨(Submodule.mem_iInf _).2 fun z => ?_, hN⟩
    rw [mul_assoc]
    exact aux_mem_lem_796 (aux_le_lem_303 _) (aux_mem_lem_572 v e z hθ) _
  · refine Submodule.mem_sup_right ⟨?_, hN⟩
    rw [mul_comm (aux_sym_7793 p K m ^ i), mul_assoc]
    refine aux_mem_lem_1283 (aux_le_lem_303 _) (aux_mem_lem_2193 (aux_mem_lem_633 (aux_mem_lem_1727 (by simp [aux_sym_5845]) (k - i))) ?_) _
    rw [Nat.cast_sub hik]
    linarith [not_lt.1 hθ]

omit [Fact p.Prime] in
theorem aux_eq_lem_8406 : aux_sym_10603 K m v (X (aux_decl_227 m)) = X (aux_sym_10412 m) := rename_X _ _

theorem aux_lem_11930 {A : AuxStruct4 K (auxDef_2553 3 (m + 1))} {s : ℝ} (hA : A ∈ submoduleDef_121 p K m s) :
    X (aux_sym_10412 m) ^ (p ^ m * ⌊s⌋₊) ∣ aux_sym_10603 K m v A := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [← aux_eq_lem_8406 v, ← map_pow]
  refine map_dvd _ (of_mvpoly_lem_226 fun a ha => ?_)
  have h1 : s ≤ (a (aux_decl_227 m) : ℝ) / (p : ℝ) ^ m := hA ha
  have h2 : (⌊s⌋₊ : ℝ) ≤ (a (aux_decl_227 m) : ℝ) / (p : ℝ) ^ m :=
    (Nat.cast_le.2 (Nat.floor_mono h1)).trans (Nat.floor_le (by positivity))
  rw [le_div_iff₀ (by positivity), mul_comm] at h2
  exact_mod_cast h2

end aux_sym_4249.AuxNs4096.aux_sym_9450.AuxNs2270
