import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace103

section

noncomputable section
namespace aux_sym_5167.V.AuxNs6103
open aux_sym_4157 NumberField Height Real Module MvPolynomial

def aux_decl_909 (P : Pair) (b : Fin (P.M + 1)) (p : MvPolynomial (Fin (P.M + 1)) ℤ) : P.K :=
  aeval (fun i => P.x i / P.x b) p

structure aux_sym_280 (P : Pair) (m k : ℕ) {N : ℕ} (f : Fin N → P.K) where
  aux_sym_5798 : ℕ
  aux_sym_10853 : ℕ
  aux_sym_7565 : Fin aux_sym_5798 → Fin (P.M + 1)
  s : Fin aux_sym_5798 → MvPolynomial (Fin (P.M + 1)) ℤ
  r : Fin aux_sym_5798 → MvPolynomial (Fin (P.M + 1)) ℤ
  den : ℕ
  den_pos : 0 < den
  partition : ∀ b, ∑ t with aux_sym_7565 t = b, aux_decl_909 P b (r t * s t) = den
  c : Fin aux_sym_5798 → Fin N → Fin aux_sym_10853 → MvPolynomial (Fin (P.M + 1)) ℤ
  u : Fin aux_sym_5798 → Fin aux_sym_10853 → Fin m → Fin P.n → P.K
  expand : ∀ t i, aux_decl_909 P (aux_sym_7565 t) (s t) * (f i / P.x (aux_sym_7565 t) ^ k) =
    ∑ a, aux_decl_909 P (aux_sym_7565 t) (c t i a) * ∏ l, P.aux_sym_10671 (u t a l)
  unit : ∀ t a l i, u t a l i ≠ 0 ∧ ∀ j, ∃ (n : ℕ) (p p' : MvPolynomial (Fin (P.M + 1)) ℤ),
    aux_decl_909 P (aux_sym_7565 t) (s t * P.g j ^ n) * u t a l i = aux_decl_909 P (aux_sym_7565 t) p ∧
    aux_decl_909 P (aux_sym_7565 t) (s t * P.g j ^ n) * (u t a l i)⁻¹ = aux_decl_909 P (aux_sym_7565 t) p'

def aux_sym_4393 {F : Type} [Field F] [NumberField F] (w : FinitePlace F) : ℝ :=
  log (Ideal.absNorm w.maximalIdeal.asIdeal)

structure AuxNs400 {K : Type} [Field K] (P : Pair) (F : MvPolynomial (Fin (P.n + 2)) K) where
  ι : K →+* P.K
  z : Fin (P.n + 2) → P.K
  z_zero : z 0 = 1
  e : Fin (P.M + 1) → Fin (P.n + 2)
  γ : Fin (P.M + 1) → K
  aux_sym_3256 : e 0 = 0
  aux_sym_8284 : ∀ b, P.x b = ι (γ b) * z (e b)
  aux_sym_1139 : ∀ i, ∃ b, e b = i
  aux_sym_5914 : ∀ b c, ι c ∈ P.aux_sym_7565 b
  empty : ∀ j, P.g j = 1
  aux_sym_7162 : ∀ (d : ℕ) (p : MvPolynomial (Fin (P.n + 2)) K), p.IsHomogeneous d →
      (eval₂ ι z p = 0 ↔ F ∣ p)
  dual : ∀ i j : Fin P.n, P.aux_sym_1508 j (z i.succ.castSucc) = if i = j then 1 else 0

end aux_sym_5167.V.AuxNs6103
