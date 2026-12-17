module
public import Proofs.MvPolynomial.MvpolyMatrixZmod
public import Proofs.Matrix.MatrixComplexDeriv7
public import Mathlib.Computability.Partrec

@[expose] public section

namespace aux_sym_5167.aux_sym_6953.AuxNs110

variable {α : Type} [Primcodable α] {g M r k H E C δ : α → ℕ}

private theorem computable_lem_48 : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

private theorem computable_lem_722 : Primrec Nat.factorial := by
  have hf : Primrec₂ fun n a : ℕ => (n + 1) * a :=
    Primrec.nat_mul.comp (Primrec.nat_add.comp .fst (.const 1)) .snd
  refine (Primrec.nat_rec₁ 1 hf).of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.factorial_succ, ← ih]

private theorem computable_lem_836 : Primrec auxDef_8725 := by
  have h1 : Primrec fun g : ℕ => 2 * (g + 1) ^ 2 * 4 ^ g :=
    Primrec.nat_mul.comp (Primrec.nat_mul.comp (.const 2)
      (computable_lem_48.comp (Primrec.nat_add.comp .id (.const 1)) (.const 2))) (computable_lem_48.comp (.const 4) .id)
  have h2 : Primrec fun g : ℕ => 2 + 2 * g ^ 2 * 2 ^ g :=
    Primrec.nat_add.comp (.const 2) (Primrec.nat_mul.comp
      (Primrec.nat_mul.comp (.const 2) (computable_lem_48.comp .id (.const 2))) (computable_lem_48.comp (.const 2) .id))
  exact Primrec.nat_mul.comp h1 (Primrec.nat_add.comp (computable_lem_48.comp h2 .id) (.const 1))

private theorem computable_finset_mem_lem_9 {f : α → ℕ → ℕ} (hf : Primrec₂ f) :
    Primrec₂ fun a n => ∑ i ∈ Finset.range n, f a i := by
  have hg : Primrec₂ fun (a : α) (p : ℕ × ℕ) => p.2 + f a p.1 :=
    Primrec.nat_add.comp (Primrec.snd.comp .snd) (hf.comp .fst (Primrec.fst.comp .snd))
  refine (Primrec.nat_rec (.const 0) hg).of_eq fun a n => ?_
  induction n with
  | zero => rfl
  | succ n ih => rw [Finset.sum_range_succ, ← ih]

private theorem computable_lem_433 (hg : Primrec g) : Primrec fun a => auxDef_13695 (g a) :=
  Primrec.nat_div.comp (Primrec.nat_mul.comp hg (Primrec.nat_add.comp hg (.const 1))) (.const 2)

private theorem computable_lem_769 (hM : Primrec M) : Primrec fun a => 8 * M a ^ 2 :=
  Primrec.nat_mul.comp (.const 8) (computable_lem_48.comp hM (.const 2))

private theorem computable_lem_751 (hg : Primrec g) (hM : Primrec M) :
    Primrec fun a => auxDef_13584 (g a) (M a) := by
  have hp : Primrec fun a => M a ^ (2 * g a) := computable_lem_48.comp hM (Primrec.nat_mul.comp (.const 2) hg)
  exact Primrec.nat_mul.comp (Primrec.nat_mul.comp (computable_lem_722.comp hp)
    (computable_lem_48.comp (computable_lem_769 hM) hp)) (computable_lem_48.comp (computable_lem_769 hM) (.const 2))

private theorem computable_lem_194 (hg : Primrec g) (hM : Primrec M) (hr : Primrec r) (hk : Primrec k)
    (hC : Primrec C) : Primrec fun a => auxDef_5889 (g a) (M a) (r a) (k a) (C a) :=
  Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.nat_mul.comp (.const 2) (computable_lem_751 hg hM))
    (computable_lem_769 hM)) (computable_lem_48.comp (Primrec.nat_mul.comp (Primrec.nat_mul.comp
      (Primrec.nat_mul.comp (.const 3) hC) hk) hr) (computable_lem_433 hg))

private theorem computable_lem_502 (hg : Primrec g) (hM : Primrec M) (hr : Primrec r) (hk : Primrec k)
    (hC : Primrec C) : Primrec fun a => auxDef_3127 (g a) (M a) (r a) (k a) (C a) :=
  Primrec.nat_mul.comp (Primrec.nat_mul.comp hr hk)
    (Primrec.nat_sub.comp (computable_lem_194 hg hM hr hk hC) (.const 1))

private theorem computable_lem_626 (hg : Primrec g) (hM : Primrec M) (hr : Primrec r) (hk : Primrec k)
    (hH : Primrec H) (hE : Primrec E) (hC : Primrec C) :
    Primrec fun a => auxDef_12927 (g a) (M a) (r a) (k a) (H a) (E a) (C a) := by
  have hD := computable_lem_433 hg
  have hW := computable_lem_502 hg hM hr hk hC
  have h1 : Primrec fun a => 2 ^ (auxDef_13695 (g a) * r a) :=
    computable_lem_48.comp (.const 2) (Primrec.nat_mul.comp hD hr)
  have h2 : Primrec fun a => (2 ^ auxDef_13695 (g a) * H a) ^ auxDef_3127 (g a) (M a) (r a) (k a) (C a) :=
    computable_lem_48.comp (Primrec.nat_mul.comp (computable_lem_48.comp (.const 2) hD) hH) hW
  have h3 : Primrec fun a => (C a * (auxDef_3127 (g a) (M a) (r a) (k a) (C a) + 1) + 1) ^
      ((E a + auxDef_13695 (g a)) * auxDef_3127 (g a) (M a) (r a) (k a) (C a) + auxDef_13695 (g a) * r a) :=
    computable_lem_48.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp hC (Primrec.nat_add.comp hW (.const 1)))
      (.const 1)) (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.nat_add.comp hE hD) hW)
        (Primrec.nat_mul.comp hD hr))
  exact Primrec.nat_mul.comp (Primrec.nat_mul.comp h1 h2) h3

private theorem computable_lem_540 (hg : Primrec g) (hM : Primrec M) (hr : Primrec r) (hk : Primrec k)
    (hH : Primrec H) (hE : Primrec E) (hC : Primrec C) :
    Primrec fun a => aux_decl_846 (g a) (M a) (r a) (k a) (H a) (E a) (C a) := by
  have hS : Primrec fun a => auxDef_5889 (g a) (M a) (r a) (k a) (C a) ^ (r a - 1) :=
    computable_lem_48.comp (computable_lem_194 hg hM hr hk hC) (Primrec.nat_sub.comp hr (.const 1))
  exact Primrec.nat_mul.comp (Primrec.nat_mul.comp hS hS)
    (Primrec.nat_add.comp (computable_lem_626 hg hM hr hk hH hE hC) (.const 1))

private theorem computable_lem_774 (hg : Primrec g) (hM : Primrec M) (hk : Primrec k) (hH : Primrec H)
    (hE : Primrec E) (hC : Primrec C) (hδ : Primrec δ) :
    Primrec fun a => auxDef_2130 (g a) (M a) (k a) (H a) (E a) (C a) (δ a) := by
  have hr : Primrec fun a => auxDef_13695 (g a) + 2 := Primrec.nat_add.comp (computable_lem_433 hg) (.const 2)
  have hW := computable_lem_502 hg hM hr hk hC
  exact Primrec.nat_add.comp hW
    (Primrec.nat_mul.comp (computable_lem_540 hg hM hr hk hH hE hC) (computable_lem_48.comp hδ hW))

private theorem computable_lem_793 : Primrec auxDef_1891 :=
  Primrec.nat_add.comp (Primrec.nat_add.comp (computable_lem_433 .id) (.const 1))
    (Primrec.nat_mul.comp (.const 2) (Primrec.nat_add.comp .id (.const 1)))

private theorem computable_lem_714 : Primrec auxDef_4773 :=
  Primrec.nat_mul.comp (Primrec.nat_add.comp (computable_lem_433 .id) (.const 1))
    (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 2) computable_lem_793)
      (Primrec.nat_mul.comp (.const 2) (computable_lem_433 .id))) (.const 4))

private theorem computable_lem_398 : Primrec auxDef_6591 :=
  Primrec.nat_mul.comp (computable_lem_722.comp (Primrec.nat_add.comp (computable_lem_433 .id) (.const 1)))
    (computable_lem_48.comp (.const 2) (Primrec.nat_mul.comp
      (Primrec.nat_add.comp (Primrec.nat_add.comp (computable_lem_433 .id) .id) (.const 1))
      (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 2) computable_lem_793)
        (Primrec.nat_mul.comp (.const 2) (computable_lem_433 .id))) (.const 4))))

private theorem computable_lem_758 : Primrec auxDef_9154 :=
  Primrec.nat_mul.comp (Primrec.nat_add.comp (computable_lem_433 .id) (.const 1))
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 2) .id) (.const 4))

private theorem computable_lem_180 : Primrec auxDef_7509 :=
  Primrec.nat_mul.comp computable_lem_722 (computable_lem_48.comp (.const 2) (Primrec.nat_mul.comp
    (Primrec.nat_add.comp (Primrec.nat_add.comp (computable_lem_433 .id) .id) (.const 1))
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 2) .id) (.const 4))))

private theorem computable_lem_737 : Primrec₂ aux_sym_4217 := by
  have hD : Primrec fun p : ℕ × ℕ => auxDef_8725 p.1 ^ 2 :=
    computable_lem_48.comp (computable_lem_836.comp .fst) (.const 2)
  have h1 : Primrec fun p : ℕ × ℕ => 1 + 2 * p.2 ^ (2 * p.1) * (2 + 2 * auxDef_8725 p.1 ^ 2) ^ p.1 :=
    Primrec.nat_add.comp (.const 1) (Primrec.nat_mul.comp (Primrec.nat_mul.comp (.const 2)
      (computable_lem_48.comp .snd (Primrec.nat_mul.comp (.const 2) .fst)))
      (computable_lem_48.comp (Primrec.nat_add.comp (.const 2) (Primrec.nat_mul.comp (.const 2) hD)) .fst))
  exact Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.nat_mul.comp h1
    (computable_lem_48.comp .snd (.const 2))) hD) (.const 1)

private theorem computable_lem_170 : Primrec₂ (auxDef_6511 aux_sym_4217) := by
  have hg : Primrec fun p : ℕ × ℕ => p.1 := .fst
  have hM : Primrec fun p : ℕ × ℕ => p.2 := .snd
  have hC : Primrec fun p : ℕ × ℕ => max 1 (aux_sym_4217 p.1 p.2) :=
    Primrec.nat_max.comp (.const 1) computable_lem_737
  have hg' : Primrec fun p : ℕ × ℕ => p.1 + 1 := Primrec.nat_add.comp hg (.const 1)
  have hC' : Primrec fun p : ℕ × ℕ => max 1 (aux_sym_4217 (p.1 + 1) p.2) :=
    Primrec.nat_max.comp (.const 1) (computable_lem_737.comp hg' hM)
  have hD := computable_lem_433 hg
  exact Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_add.comp
    (computable_lem_774 hg hM (.const 1) (computable_lem_48.comp (.const 2) hg) (.const 0) hC (.const 1))
    (computable_lem_774 hg hM (computable_lem_793.comp hg) (computable_lem_398.comp hg) (computable_lem_714.comp hg) hC
      (computable_lem_48.comp hM (Primrec.nat_mul.comp (.const 2) hD))))
    (computable_lem_774 hg hM (Primrec.nat_add.comp hg (.const 2)) (computable_lem_180.comp hg) (computable_lem_758.comp hg)
      hC (computable_lem_48.comp hM hg)))
    (computable_lem_774 hg' hM (.const 1) (computable_lem_48.comp (.const 2) hg') (.const 0) hC' (.const 1))

theorem computable_lem_460 : Computable (finsetSumDef_90 aux_sym_4217) := by
  have h : Primrec₂ fun t g : ℕ => ∑ M ∈ Finset.range (t + 1), auxDef_6511 aux_sym_4217 g M :=
    (computable_finset_mem_lem_9 computable_lem_170).comp .snd (Primrec.nat_add.comp .fst (.const 1))
  exact ((computable_finset_mem_lem_9 h).comp .id (Primrec.nat_add.comp .id (.const 2))).to_comp

end aux_sym_5167.aux_sym_6953.AuxNs110
