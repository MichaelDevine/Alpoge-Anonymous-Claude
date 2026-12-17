module
public import Mathlib
public import Proofs.General.AuxLemmas1433

@[expose] public section

noncomputable section
namespace aux_sym_9833.AuxNs4213

open scoped BigOperators

variable (e al aux_sym_4184 : ℝ) (ω : ℕ → ℝ) (n : ℕ)

def aux_sym_5344 : ℝ := 1 / 2 + e

def aux_sym_9676 : ℝ := 2 * al - 1 - 2 * aux_sym_4184

def auxDef_12267 : ℝ := min (1 / 2) (1 - al + aux_sym_4184)

def T : ℕ → ℝ
  | 0 => min (auxDef_12267 al aux_sym_4184) (ω 0 + 1 - aux_sym_5344 e)
  | i + 1 => max 0 (min (min (T i) (ω (i + 1) + 1 - aux_sym_5344 e)) (T i + ω i + ω (i + 1) - 2 * e))

def aux_sym_10288 (i : ℕ) : ℝ := if al - aux_sym_4184 < T e al aux_sym_4184 ω i then T e al aux_sym_4184 ω i else min (T e al aux_sym_4184 ω i) aux_sym_4184

def aux_sym_358 (i : ℕ) : ℝ := T e al aux_sym_4184 ω i - aux_sym_10288 e al aux_sym_4184 ω i

def q (i : ℕ) : ℝ := aux_sym_10288 e al aux_sym_4184 ω i + ∑ l ∈ Finset.Ioo i n, (T e al aux_sym_4184 ω l + aux_sym_10288 e al aux_sym_4184 ω l)

def p (i : ℕ) : ℝ := q e al aux_sym_4184 ω n i + aux_sym_358 e al aux_sym_4184 ω i

def a' (i : ℕ) : ℝ := ω i + 1 + q e al aux_sym_4184 ω n i

def c' (i : ℕ) : ℝ := ω i + p e al aux_sym_4184 ω n i

def aux_sym_181 (i : ℕ) : ℝ := (a' e al aux_sym_4184 ω n (i + 1) + c' e al aux_sym_4184 ω n i) / 2

def auxDef_6431 : ℕ → ℝ
  | 0 => a' e al aux_sym_4184 ω n 0
  | i + 1 => min (a' e al aux_sym_4184 ω n (i + 1)) (aux_sym_181 e al aux_sym_4184 ω n i)

def auxDef_6884 (i : ℕ) : ℝ := max (c' e al aux_sym_4184 ω n i) (aux_sym_181 e al aux_sym_4184 ω n i)

def aux_sym_768 (i : ℕ) : ℝ := AuxNs5789.auxDef_4841 (aux_sym_9676 al aux_sym_4184) e ω i

def aux_sym_4699 (i : ℕ) : ℝ := AuxNs5789.auxDef_2225 e ω i

def aux_sym_3582 (i : ℕ) : ℝ := p e al aux_sym_4184 ω n i + aux_sym_768 e al aux_sym_4184 ω i + aux_sym_10288 e al aux_sym_4184 ω i

def aux_sym_9477 (i : ℕ) : ℝ := q e al aux_sym_4184 ω n i + aux_sym_4699 e ω i - aux_sym_10288 e al aux_sym_4184 ω i

def d (i : ℕ) : ℝ := aux_sym_3582 e al aux_sym_4184 ω n i - aux_sym_9477 e al aux_sym_4184 ω n i

structure AuxNs327 (i₀ : ℕ) : Prop where
  aux_sym_1729 : 0 < e
  aux_sym_2272 : e ≤ 1 / 4
  fld_1997 : 0 ≤ al
  aux_sym_7446 : al ≤ 1
  fld_2558 : 0 < aux_sym_4184
  fld_2652 : ∀ i, 0 ≤ ω i
  aux_sym_524 : Antitone ω
  aux_sym_954 : ∀ i, i₀ ≤ i → ω i = 0
  fld_1655 : ∀ i, ω i ≤ ω (i + 1) + max (aux_sym_9676 al aux_sym_4184) 0
  fld_2754 : (i₀ : ℝ) + 1 / (2 * e) + 3 ≤ n


end aux_sym_9833.AuxNs4213
