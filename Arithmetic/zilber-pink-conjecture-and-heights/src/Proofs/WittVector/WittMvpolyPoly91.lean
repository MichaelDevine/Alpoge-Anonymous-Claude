module
public import Proofs.WittVector.WittMvpolySubmodule126

@[expose] public section

noncomputable section
namespace aux_sym_4249.AuxNs4096.aux_sym_9450.AuxStruct275
open MvPolynomial aux_sym_6310.WittMvpolyNs16

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {A : Type} [CommRing A]

def aux_decl_1015 (v : aux_sym_384 dep) : AuxStruct4 A dep →ₐ[A] Polynomial A :=
  aeval fun u => if u = v then Polynomial.X else 0

theorem coeff_finsupp_eq_lem_12 (v : aux_sym_384 dep) (T : AuxStruct4 A dep) (s : ℕ) :
    (aux_decl_1015 v T).coeff s = T.coeff (Finsupp.single v s) := by
  induction T using MvPolynomial.induction_on generalizing s with
  | C a =>
    rw [show aux_decl_1015 v (C a) = Polynomial.C a from aeval_C _ _, Polynomial.coeff_C, coeff_C]
    simp only [eq_comm (a := (0 : aux_sym_87 dep)), Finsupp.single_eq_zero]
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P u hP =>
    have hX : aux_decl_1015 v (X u : AuxStruct4 A dep) = if u = v then Polynomial.X else 0 := aeval_X _ _
    rw [map_mul, hX, coeff_mul_X']
    by_cases hu : u = v
    · subst hu
      rcases s with _ | s
      · simp
      · simp [Polynomial.coeff_mul_X, hP, Finsupp.single_add]
    · simp [hu]

def primeDef_112 (p : ℕ) [Fact p.Prime] {S : Type} [CommRing S] (l : ι) (i : ℕ) (τ : S) : aux_sym_3628 p ι S :=
  Pi.single l (aux_sym_3879 p i τ)

theorem coeff_eq_lem_17 {S : Type} [CommRing S] (l l' : ι) (i j : ℕ) (τ : S) :
    (primeDef_112 p l i τ l').coeff j = if l' = l ∧ j = i then τ else 0 := by
  rw [primeDef_112, Pi.single_apply]
  by_cases h : l' = l <;> simp [h, coeff_eq_lem_31]

theorem aux_eq_lem_15825 {S : Type} [CommRing S] [CharP S p] (l : ι) (i : ℕ) (τ : S) :
    p • primeDef_112 p l i τ = primeDef_112 p l (i + 1) (τ ^ p) := by
  ext l' j
  rw [Pi.smul_apply, nsmul_eq_mul, mul_comm]
  rcases j with _ | j
  · simp [WittVector.mul_charP_coeff_zero, coeff_eq_lem_17]
  · rw [WittVector.mul_charP_coeff_succ, coeff_eq_lem_17, coeff_eq_lem_17]
    by_cases h : l' = l ∧ j = i <;> simp [h, (Fact.out : p.Prime).ne_zero]

theorem poly_lem_11 (v : aux_sym_384 dep) (m : ℕ) (T : AuxStruct4 A dep) :
    ev A dep (primeDef_112 p v.1.1 v.1.2 (Polynomial.X ^ m : Polynomial A)) T =
      Polynomial.expand A m (aux_decl_1015 v T) := by
  rw [← AlgHom.comp_apply]
  congr 1
  refine algHom_ext fun u => ?_
  have hX : aux_decl_1015 v (X u : AuxStruct4 A dep) = if u = v then Polynomial.X else 0 := aeval_X _ _
  rw [aux_lem_23598, coeff_eq_lem_17, AlgHom.comp_apply, hX]
  rcases eq_or_ne u v with rfl | h
  · simp
  · rw [if_neg h, if_neg fun ⟨a, b⟩ => h (Subtype.ext (Prod.ext a b)), map_zero]

omit [DecidableEq ι] in
theorem aux_eq_lem_9045 {S : Type} [CommRing S] [Algebra A S] {T : AuxStruct4 A dep} (h0 : constantCoeff T = 1)
    (h : ∀ x y : aux_sym_3628 p ι S, ev A dep (x + y) T = ev A dep x T * ev A dep y T) (x : aux_sym_3628 p ι S)
    (k : ℕ) : ev A dep (k • x) T = ev A dep x T ^ k := by
  induction k with
  | zero => rw [zero_smul, pow_zero, alg_hom_eq_lem_161, h0, map_one]
  | succ k ih => rw [succ_nsmul, h, ih, ← pow_succ]

theorem poly_coeff_lem_8 [CharP A p] {T : AuxStruct4 A dep} (h0 : constantCoeff T = 1)
    (h : ∀ x y : aux_sym_3628 p ι (Polynomial A), ev A dep (x + y) T = ev A dep x T * ev A dep y T)
    (v : aux_sym_384 dep) (s : ℕ) :
    (ev A dep (primeDef_112 p v.1.1 (v.1.2 + 1) (Polynomial.X ^ p : Polynomial A)) T).coeff (s * p) =
      T.coeff (Finsupp.single v s) ^ p := by
  rw [← aux_eq_lem_15825, aux_eq_lem_9045 h0 h, ← pow_one (Polynomial.X : Polynomial A), poly_lem_11,
    Polynomial.expand_one, ← Polynomial.map_frobenius_expand, Polynomial.coeff_map,
    Polynomial.coeff_expand_mul (Fact.out : p.Prime).pos, coeff_finsupp_eq_lem_12, frobenius_def]

theorem alg_hom_eq_lem_230 {S : Type} [CommRing S] [Algebra A S] (l : ι) (τ : S) (T : AuxStruct4 A dep) :
    ev A dep (primeDef_112 p l (dep l) τ) T = algebraMap A S (constantCoeff T) := by
  rw [← alg_hom_eq_lem_161 (p := p) (ι := ι) (S := S) T]
  congr 1
  refine algHom_ext fun u => ?_
  rw [aux_lem_23598, aux_lem_23598, coeff_eq_lem_17, if_neg]
  · simp
  · rintro ⟨hl, hi⟩
    exact absurd (hi ▸ hl ▸ u.2) (lt_irrefl _)

end aux_sym_4249.AuxNs4096.aux_sym_9450.AuxStruct275
