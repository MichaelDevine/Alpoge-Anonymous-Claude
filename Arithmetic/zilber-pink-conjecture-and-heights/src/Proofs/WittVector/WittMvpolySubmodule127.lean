module
public import Proofs.WittVector.WittMvpolyRingHomDefs3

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
  have h4 : auxDef_13604 (m + 1) 4 = m + 1 := by simp [auxDef_13604]
  rw [aux_sym_3308, show (aux_sym_10412 m).1 = (4, 0) from rfl, h4]
  push_cast
  field_simp
  ring

theorem aux_eq_lem_5566 : aux_sym_3308 p (aux_sym_4387 (m + 1)) = 1 := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [aux_sym_3308, show (aux_sym_4387 (m + 1)).1 = (6, 0) from rfl, show auxDef_13604 (m + 1) 6 = 1 by simp [auxDef_13604]]
  simp [hp]

theorem aux_mem_lem_716 {ω : Fin 7 → ℝ} (h4 : ω 4 = 1) (aux_sym_10106 : ω 6 = 1) : aux_sym_7793 p K m ∈ submoduleDef_85 p _ K ω 1 := by
  have hu := aux_mem_lem_684 (p := p) (K := K) (ω := ω) (aux_sym_10412 m) (p ^ m)
  have ho := aux_mem_lem_684 (p := p) (K := K) (ω := ω) (aux_sym_4387 (m + 1)) 1
  rw [show (aux_sym_10412 m).1.1 = 4 from rfl, h4, one_mul, aux_eq_lem_9895] at hu
  rw [show (aux_sym_4387 (m + 1)).1.1 = 6 from rfl, aux_sym_10106, aux_eq_lem_5566, pow_one] at ho
  norm_num at ho
  exact sub_mem hu ho

theorem aux_mem_lem_1727 {ω : Fin 7 → ℝ} (aux_sym_10106 : ω 6 = 1) (k : ℕ) :
    (X (aux_sym_4387 (m + 1)) ^ k : AuxStruct4 K (auxDef_13604 (m + 1))) ∈ submoduleDef_85 p _ K ω k := by
  have h := aux_mem_lem_684 (p := p) (K := K) (ω := ω) (aux_sym_4387 (m + 1)) k
  rwa [show (aux_sym_4387 (m + 1)).1.1 = 6 from rfl, aux_sym_10106, aux_eq_lem_5566, mul_one, mul_one] at h

theorem aux_eq_lem_2524 {ι : Type} {dep : ι → ℕ} (y : ι → ℤ) (w : aux_sym_384 dep) (h : w.1.2 = 0) :
    aux_sym_79 dep K (wittDef_21 p K y) (X w) = C (y w.1.1 : K) + X w := by
  have hd : 0 < dep w.1.1 := h ▸ w.2
  have hw : w = ⟨(w.1.1, 0), hd⟩ := Subtype.ext (Prod.ext rfl h)
  rw [aux_sym_79, ev, aeval_X, Pi.add_apply, h, WittVector.add_coeff_zero, aux_sym_3628.map, WittVector.map_coeff, wittDef_21,
    ← WittVector.constantCoeff_apply, map_intCast, aux_sym_3790, WittVector.coeff_mk]
  simp only [hd, ↓reduceDIte, ← hw]

theorem aux_eq_lem_3430 [CharP K p] (z : Fin 3 → ℤ) : aux_sym_79 _ K (wittDef_21 p K (sig v e z)) (aux_sym_7793 p K m) = aux_sym_7793 p K m := by
  have hc : ((z 1 : K)) ^ p ^ m = z 1 := by
    rw [← iterateFrobenius_def (p := p), map_intCast]
  have aux_sym_9858 : sig v e z (aux_sym_10412 m).1.1 = z 1 := rfl
  have aux_sym_2697 : sig v e z (aux_sym_4387 (m + 1)).1.1 = z 1 := rfl
  rw [aux_sym_7793, map_sub, map_pow, aux_eq_lem_2524 _ _ rfl, aux_eq_lem_2524 _ _ rfl, add_pow_char_pow, aux_sym_9858, aux_sym_2697,
    ← map_pow, hc]
  ring

theorem aux_mem_lem_572 [CharP K p] (z : Fin 3 → ℤ) {θ : ℝ} {i : ℕ} (hi : θ < i) :
    aux_sym_7793 p K m ^ i ∈ submoduleComapDef _ K (wittDef_21 p K (sig v e z)) (aux_sym_5845 aux_sym_62) θ := by
  have h : aux_sym_7793 p K m ∈ submoduleDef_85 p _ K (aux_sym_5845 aux_sym_62) 1 := aux_mem_lem_716 (by simp [aux_sym_5845, aux_sym_62]) (by simp [aux_sym_5845, aux_sym_62])
  rw [submoduleComapDef, Submodule.mem_comap, AlgHom.toLinearMap_apply, map_pow, aux_eq_lem_3430]
  exact aux_mem_lem_2193 (aux_mem_lem_633 (aux_mem_lem_1686 h i)) (by simpa using hi)

theorem split [CharP K p] {g θ N : ℝ} {k : ℕ} (hk : g + θ < k) {B : AuxStruct4 K (auxDef_13604 (m + 1))}
    (hB : X (aux_sym_10412 m) ^ (p ^ m * k) * B ∈ aux_sym_8139 p _ K N) :
    X (aux_sym_10412 m) ^ (p ^ m * k) * B ∈ ((⨅ z : Fin 3 → ℤ, submoduleComapDef _ K (wittDef_21 p K (sig v e z)) (aux_sym_5845 aux_sym_62) θ) ⊓ aux_sym_8139 p _ K N) ⊔
      (submoduleDef_80 p _ K (aux_sym_5845 {6}) g ⊓ aux_sym_8139 p _ K N) := by
  have h1 : (1 : Fin 7 → ℝ) 4 = 1 := rfl
  have hB' : B ∈ aux_sym_8139 p _ K (N - k) := by
    have h := aux_mem_lem_901 hB
    have hu := aux_eq_lem_9895 (p := p) (m := m)
    convert h using 2
    rw [show (aux_sym_10412 m).1.1 = 4 from rfl, h1]
    push_cast at hu ⊢
    linear_combination (k : ℝ) * hu
  have hX : X (aux_sym_10412 m) ^ (p ^ m) = aux_sym_7793 p K m + X (aux_sym_4387 (m + 1)) := by rw [aux_sym_7793, sub_add_cancel]
  rw [pow_mul, hX, add_pow, Finset.sum_mul]
  refine Submodule.sum_mem _ fun i hi => ?_
  have hik : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  rw [show aux_sym_7793 p K m ^ i * X (aux_sym_4387 (m + 1)) ^ (k - i) * (k.choose i : AuxStruct4 K (auxDef_13604 (m + 1))) * B =
    k.choose i • (aux_sym_7793 p K m ^ i * X (aux_sym_4387 (m + 1)) ^ (k - i) * B) by rw [nsmul_eq_mul]; ring]
  refine nsmul_mem ?_ _
  have hT : aux_sym_7793 p K m ^ i * X (aux_sym_4387 (m + 1)) ^ (k - i) * B ∈ aux_sym_8139 p _ K N := by
    have h := aux_mem_lem_2493 (aux_mem_lem_382 (aux_mem_lem_745 (aux_mem_lem_1686 (aux_mem_lem_716 (ω := 1) h1 rfl) i)
      (aux_mem_lem_1727 (p := p) (K := K) (m := m) rfl (k - i)))) hB'
    convert h using 2
    rw [Nat.cast_sub hik]
    ring
  rcases lt_or_ge θ i with hθ | hθ
  · refine Submodule.mem_sup_left ⟨Submodule.mem_iInf _ |>.2 fun z => ?_, hT⟩
    rw [mul_assoc]
    exact aux_mem_lem_796 (aux_le_lem_303 aux_sym_62) (aux_mem_lem_572 v e z hθ) _
  · refine Submodule.mem_sup_right ⟨?_, hT⟩
    have hg : g < ((k - i : ℕ) : ℝ) := by
      rw [Nat.cast_sub hik]
      linarith
    have h := aux_mem_lem_1283 (aux_le_lem_303 {6})
      (aux_mem_lem_2193 (aux_mem_lem_633 (aux_mem_lem_1727 (p := p) (K := K) (m := m) (by simp [aux_sym_5845]) (k - i))) hg)
      (aux_sym_7793 p K m ^ i * B)
    rwa [show X (aux_sym_4387 (m + 1)) ^ (k - i) * (aux_sym_7793 p K m ^ i * B) =
      aux_sym_7793 p K m ^ i * X (aux_sym_4387 (m + 1)) ^ (k - i) * B by ring] at h

omit [Fact p.Prime] in
theorem aux_eq_lem_8406 : aux_sym_10603 K m v (X (aux_decl_227 m)) = X (aux_sym_10412 m) := by
  rw [aux_sym_10603, rename_X]
  rfl

theorem aux_lem_11930 {A : AuxStruct4 K (auxDef_2553 3 (m + 1))} {s : ℝ} (hA : A ∈ submoduleDef_121 p K m s) :
    X (aux_sym_10412 m) ^ (p ^ m * ⌊s⌋₊) ∣ aux_sym_10603 K m v A := by
  have hp : (0 : ℝ) < (p : ℝ) ^ m := by have := (Fact.out : p.Prime).pos; positivity
  have hA' : X (aux_decl_227 m) ^ (p ^ m * ⌊s⌋₊) ∣ A := by
    refine of_mvpoly_lem_226 fun a ha => ?_
    have h1 : s * (p : ℝ) ^ m ≤ a (aux_decl_227 m) := (le_div_iff₀ hp).1 (hA ha)
    have h2 : ((p ^ m * ⌊s⌋₊ : ℕ) : ℝ) ≤ a (aux_decl_227 m) := by
      rcases le_or_gt 0 s with hs | hs
      · push_cast
        nlinarith [Nat.floor_le hs]
      · simp [Nat.floor_of_nonpos hs.le]
    exact_mod_cast h2
  simpa [aux_eq_lem_8406] using map_dvd (aux_sym_10603 K m v) hA'

end aux_sym_4249.AuxNs4096.aux_sym_9450.AuxNs2270
