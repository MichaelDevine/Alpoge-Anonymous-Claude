module
public import Proofs.PolynomialRings.CoreArithmeticNs58Bounded2
public import Proofs.CombinatoricsGraph.AbelianHeightsSum458
public import Mathlib.Computability.Partrec

@[expose] public section

namespace Arithmetic2.AbelianHeights.CoreArithmeticNs58

variable {α : Type} [Primcodable α] {g M r k H E C δ : α → ℕ}

private theorem linear_recurrence_eq_lem_46 : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

private theorem computable_abs_eq_lem_10 : Primrec Nat.factorial := by
  have hf : Primrec₂ fun n a : ℕ => (n + 1) * a :=
    Primrec.nat_mul.comp (Primrec.nat_add.comp .fst (.const 1)) .snd
  refine (Primrec.nat_rec₁ 1 hf).of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.factorial_succ, ← ih]

private theorem linear_recurrence_eq_lem_974 : Primrec combinatoricsGraphDef_442 := by
  have h1 : Primrec fun g : ℕ => 2 * (g + 1) ^ 2 * 4 ^ g :=
    Primrec.nat_mul.comp (Primrec.nat_mul.comp (.const 2)
      (linear_recurrence_eq_lem_46.comp (Primrec.nat_add.comp .id (.const 1)) (.const 2))) (linear_recurrence_eq_lem_46.comp (.const 4) .id)
  have h2 : Primrec fun g : ℕ => 2 + 2 * g ^ 2 * 2 ^ g :=
    Primrec.nat_add.comp (.const 2) (Primrec.nat_mul.comp
      (Primrec.nat_mul.comp (.const 2) (linear_recurrence_eq_lem_46.comp .id (.const 2))) (linear_recurrence_eq_lem_46.comp (.const 2) .id))
  exact Primrec.nat_mul.comp h1 (Primrec.nat_add.comp (linear_recurrence_eq_lem_46.comp h2 .id) (.const 1))

private theorem sum_mem_lem_2076 {f : α → ℕ → ℕ} (hf : Primrec₂ f) :
    Primrec₂ fun a n => ∑ i ∈ Finset.range n, f a i := by
  have hg : Primrec₂ fun (a : α) (p : ℕ × ℕ) => p.2 + f a p.1 :=
    Primrec.nat_add.comp (Primrec.snd.comp .snd) (hf.comp .fst (Primrec.fst.comp .snd))
  refine (Primrec.nat_rec (.const 0) hg).of_eq fun a n => ?_
  induction n with
  | zero => rfl
  | succ n ih => rw [Finset.sum_range_succ, ← ih]

private theorem linear_recurrence_eq_lem_514 (hg : Primrec g) : Primrec fun a => finrankDef_26 (g a) :=
  Primrec.nat_div.comp (Primrec.nat_mul.comp hg (Primrec.nat_add.comp hg (.const 1))) (.const 2)

private theorem linear_recurrence_eq_lem_876 (hM : Primrec M) : Primrec fun a => 8 * M a ^ 2 :=
  Primrec.nat_mul.comp (.const 8) (linear_recurrence_eq_lem_46.comp hM (.const 2))

private theorem linear_recurrence_eq_lem_852 (hg : Primrec g) (hM : Primrec M) :
    Primrec fun a => polynomialRingsDef_1200 (g a) (M a) := by
  have hp : Primrec fun a => M a ^ (2 * g a) := linear_recurrence_eq_lem_46.comp hM (Primrec.nat_mul.comp (.const 2) hg)
  exact Primrec.nat_mul.comp (Primrec.nat_mul.comp (computable_abs_eq_lem_10.comp hp)
    (linear_recurrence_eq_lem_46.comp (linear_recurrence_eq_lem_876 hM) hp)) (linear_recurrence_eq_lem_46.comp (linear_recurrence_eq_lem_876 hM) (.const 2))

private theorem linear_recurrence_eq_lem_248 (hg : Primrec g) (hM : Primrec M) (hr : Primrec r) (hk : Primrec k)
    (hC : Primrec C) : Primrec fun a => polynomialRingsDef_522 (g a) (M a) (r a) (k a) (C a) :=
  Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.nat_mul.comp (.const 2) (linear_recurrence_eq_lem_852 hg hM))
    (linear_recurrence_eq_lem_876 hM)) (linear_recurrence_eq_lem_46.comp (Primrec.nat_mul.comp (Primrec.nat_mul.comp
      (Primrec.nat_mul.comp (.const 3) hC) hk) hr) (linear_recurrence_eq_lem_514 hg))

private theorem linear_recurrence_eq_lem_580 (hg : Primrec g) (hM : Primrec M) (hr : Primrec r) (hk : Primrec k)
    (hC : Primrec C) : Primrec fun a => polynomialRingsDef_290 (g a) (M a) (r a) (k a) (C a) :=
  Primrec.nat_mul.comp (Primrec.nat_mul.comp hr hk)
    (Primrec.nat_sub.comp (linear_recurrence_eq_lem_248 hg hM hr hk hC) (.const 1))

private theorem linear_recurrence_eq_lem_736 (hg : Primrec g) (hM : Primrec M) (hr : Primrec r) (hk : Primrec k)
    (hH : Primrec H) (hE : Primrec E) (hC : Primrec C) :
    Primrec fun a => polynomialRingsDef_1148 (g a) (M a) (r a) (k a) (H a) (E a) (C a) := by
  have hD := linear_recurrence_eq_lem_514 hg
  have hW := linear_recurrence_eq_lem_580 hg hM hr hk hC
  have h1 : Primrec fun a => 2 ^ (finrankDef_26 (g a) * r a) :=
    linear_recurrence_eq_lem_46.comp (.const 2) (Primrec.nat_mul.comp hD hr)
  have h2 : Primrec fun a => (2 ^ finrankDef_26 (g a) * H a) ^ polynomialRingsDef_290 (g a) (M a) (r a) (k a) (C a) :=
    linear_recurrence_eq_lem_46.comp (Primrec.nat_mul.comp (linear_recurrence_eq_lem_46.comp (.const 2) hD) hH) hW
  have h3 : Primrec fun a => (C a * (polynomialRingsDef_290 (g a) (M a) (r a) (k a) (C a) + 1) + 1) ^
      ((E a + finrankDef_26 (g a)) * polynomialRingsDef_290 (g a) (M a) (r a) (k a) (C a) + finrankDef_26 (g a) * r a) :=
    linear_recurrence_eq_lem_46.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp hC (Primrec.nat_add.comp hW (.const 1)))
      (.const 1)) (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.nat_add.comp hE hD) hW)
        (Primrec.nat_mul.comp hD hr))
  exact Primrec.nat_mul.comp (Primrec.nat_mul.comp h1 h2) h3

private theorem linear_recurrence_eq_lem_638 (hg : Primrec g) (hM : Primrec M) (hr : Primrec r) (hk : Primrec k)
    (hH : Primrec H) (hE : Primrec E) (hC : Primrec C) :
    Primrec fun a => polynomialRingsDef_920 (g a) (M a) (r a) (k a) (H a) (E a) (C a) := by
  have hS : Primrec fun a => polynomialRingsDef_522 (g a) (M a) (r a) (k a) (C a) ^ (r a - 1) :=
    linear_recurrence_eq_lem_46.comp (linear_recurrence_eq_lem_248 hg hM hr hk hC) (Primrec.nat_sub.comp hr (.const 1))
  exact Primrec.nat_mul.comp (Primrec.nat_mul.comp hS hS)
    (Primrec.nat_add.comp (linear_recurrence_eq_lem_736 hg hM hr hk hH hE hC) (.const 1))

private theorem linear_recurrence_eq_lem_878 (hg : Primrec g) (hM : Primrec M) (hk : Primrec k) (hH : Primrec H)
    (hE : Primrec E) (hC : Primrec C) (hδ : Primrec δ) :
    Primrec fun a => polynomialRingsDef_208 (g a) (M a) (k a) (H a) (E a) (C a) (δ a) := by
  have hr : Primrec fun a => finrankDef_26 (g a) + 2 := Primrec.nat_add.comp (linear_recurrence_eq_lem_514 hg) (.const 2)
  have hW := linear_recurrence_eq_lem_580 hg hM hr hk hC
  exact Primrec.nat_add.comp hW
    (Primrec.nat_mul.comp (linear_recurrence_eq_lem_638 hg hM hr hk hH hE hC) (linear_recurrence_eq_lem_46.comp hδ hW))

private theorem linear_recurrence_eq_lem_920 : Primrec polynomialRingsDef_180 :=
  Primrec.nat_add.comp (Primrec.nat_add.comp (linear_recurrence_eq_lem_514 .id) (.const 1))
    (Primrec.nat_mul.comp (.const 2) (Primrec.nat_add.comp .id (.const 1)))

private theorem linear_recurrence_eq_lem_810 : Primrec polynomialRingsDef_444 :=
  Primrec.nat_mul.comp (Primrec.nat_add.comp (linear_recurrence_eq_lem_514 .id) (.const 1))
    (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 2) linear_recurrence_eq_lem_920)
      (Primrec.nat_mul.comp (.const 2) (linear_recurrence_eq_lem_514 .id))) (.const 4))

private theorem linear_recurrence_eq_lem_480 : Primrec polynomialRingsDef_590 :=
  Primrec.nat_mul.comp (computable_abs_eq_lem_10.comp (Primrec.nat_add.comp (linear_recurrence_eq_lem_514 .id) (.const 1)))
    (linear_recurrence_eq_lem_46.comp (.const 2) (Primrec.nat_mul.comp
      (Primrec.nat_add.comp (Primrec.nat_add.comp (linear_recurrence_eq_lem_514 .id) .id) (.const 1))
      (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 2) linear_recurrence_eq_lem_920)
        (Primrec.nat_mul.comp (.const 2) (linear_recurrence_eq_lem_514 .id))) (.const 4))))

private theorem linear_recurrence_eq_lem_870 : Primrec polynomialRingsDef_820 :=
  Primrec.nat_mul.comp (Primrec.nat_add.comp (linear_recurrence_eq_lem_514 .id) (.const 1))
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 2) .id) (.const 4))

private theorem linear_recurrence_eq_lem_212 : Primrec polynomialRingsDef_658 :=
  Primrec.nat_mul.comp computable_abs_eq_lem_10 (linear_recurrence_eq_lem_46.comp (.const 2) (Primrec.nat_mul.comp
    (Primrec.nat_add.comp (Primrec.nat_add.comp (linear_recurrence_eq_lem_514 .id) .id) (.const 1))
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 2) .id) (.const 4))))

private theorem linear_recurrence_eq_lem_838 : Primrec₂ IsLogAbsLePred := by
  have hD : Primrec fun p : ℕ × ℕ => combinatoricsGraphDef_442 p.1 ^ 2 :=
    linear_recurrence_eq_lem_46.comp (linear_recurrence_eq_lem_974.comp .fst) (.const 2)
  have h1 : Primrec fun p : ℕ × ℕ => 1 + 2 * p.2 ^ (2 * p.1) * (2 + 2 * combinatoricsGraphDef_442 p.1 ^ 2) ^ p.1 :=
    Primrec.nat_add.comp (.const 1) (Primrec.nat_mul.comp (Primrec.nat_mul.comp (.const 2)
      (linear_recurrence_eq_lem_46.comp .snd (Primrec.nat_mul.comp (.const 2) .fst)))
      (linear_recurrence_eq_lem_46.comp (Primrec.nat_add.comp (.const 2) (Primrec.nat_mul.comp (.const 2) hD)) .fst))
  exact Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.nat_mul.comp h1
    (linear_recurrence_eq_lem_46.comp .snd (.const 2))) hD) (.const 1)

private theorem linear_recurrence_eq_lem_194 : Primrec₂ (absDef_278 IsLogAbsLePred) := by
  have hg : Primrec fun p : ℕ × ℕ => p.1 := .fst
  have hM : Primrec fun p : ℕ × ℕ => p.2 := .snd
  have hC : Primrec fun p : ℕ × ℕ => max 1 (IsLogAbsLePred p.1 p.2) :=
    Primrec.nat_max.comp (.const 1) linear_recurrence_eq_lem_838
  have hg' : Primrec fun p : ℕ × ℕ => p.1 + 1 := Primrec.nat_add.comp hg (.const 1)
  have hC' : Primrec fun p : ℕ × ℕ => max 1 (IsLogAbsLePred (p.1 + 1) p.2) :=
    Primrec.nat_max.comp (.const 1) (linear_recurrence_eq_lem_838.comp hg' hM)
  have hD := linear_recurrence_eq_lem_514 hg
  exact Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_add.comp
    (linear_recurrence_eq_lem_878 hg hM (.const 1) (linear_recurrence_eq_lem_46.comp (.const 2) hg) (.const 0) hC (.const 1))
    (linear_recurrence_eq_lem_878 hg hM (linear_recurrence_eq_lem_920.comp hg) (linear_recurrence_eq_lem_480.comp hg) (linear_recurrence_eq_lem_810.comp hg) hC
      (linear_recurrence_eq_lem_46.comp hM (Primrec.nat_mul.comp (.const 2) hD))))
    (linear_recurrence_eq_lem_878 hg hM (Primrec.nat_add.comp hg (.const 2)) (linear_recurrence_eq_lem_212.comp hg) (linear_recurrence_eq_lem_870.comp hg)
      hC (linear_recurrence_eq_lem_46.comp hM hg)))
    (linear_recurrence_eq_lem_878 hg' hM (.const 1) (linear_recurrence_eq_lem_46.comp (.const 2) hg') (.const 0) hC' (.const 1))

theorem computable_sum_mem_lem_6 : Computable (sumDef_392 IsLogAbsLePred) := by
  have h : Primrec₂ fun t g : ℕ => ∑ M ∈ Finset.range (t + 1), absDef_278 IsLogAbsLePred g M :=
    (sum_mem_lem_2076 linear_recurrence_eq_lem_194).comp .snd (Primrec.nat_add.comp .fst (.const 1))
  exact ((sum_mem_lem_2076 h).comp .id (Primrec.nat_add.comp .id (.const 2))).to_comp

end Arithmetic2.AbelianHeights.CoreArithmeticNs58
