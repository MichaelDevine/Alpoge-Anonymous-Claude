module
public import Proofs.MvPolynomial.MvpolySubmoduleRingHom4

@[expose] public section

noncomputable section
namespace aux_sym_4249.AuxNs4096.aux_sym_9450.AuxStruct275
open MvPolynomial aux_sym_6310.WittMvpolyNs16

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {A : Type} [CommRing A]

def aux_decl_1015 (v : aux_sym_384 dep) : AuxStruct4 A dep →ₐ[A] Polynomial A := aeval fun u => if u = v then Polynomial.X else 0

theorem coeff_finsupp_eq_lem_12 (v : aux_sym_384 dep) (T : AuxStruct4 A dep) (s : ℕ) : (aux_decl_1015 v T).coeff s = T.coeff (Finsupp.single v s) := by
  induction T using MvPolynomial.induction_on generalizing s with
  | C a =>
    rw [aux_decl_1015, aeval_C, coeff_C, Polynomial.algebraMap_apply, Polynomial.coeff_C]
    simp [eq_comm]
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P u hP =>
    rw [map_mul, coeff_mul_X', aux_decl_1015, aeval_X, ← aux_decl_1015]
    by_cases hu : u = v
    · subst hu
      cases s with
      | zero => simp
      | succ s => simp [hP, Finsupp.single_add]
    · simp [hu]

def primeDef_112 (p : ℕ) [Fact p.Prime] {S : Type} [CommRing S] (l : ι) (i : ℕ) (τ : S) : aux_sym_3628 p ι S := Pi.single l (aux_sym_3879 p i τ)

theorem coeff_eq_lem_17 {S : Type} [CommRing S] (l l' : ι) (i j : ℕ) (τ : S) :
    (primeDef_112 p l i τ l').coeff j = if l' = l ∧ j = i then τ else 0 := by
  unfold primeDef_112
  by_cases h : l' = l
  · subst h
    simp [coeff_eq_lem_31]
  · simp [h]

theorem aux_eq_lem_15825 {S : Type} [CommRing S] [CharP S p] (l : ι) (i : ℕ) (τ : S) :
    p • primeDef_112 p l i τ = primeDef_112 p l (i + 1) (τ ^ p) := by
  funext l'
  rw [Pi.smul_apply, nsmul_eq_mul, mul_comm]
  ext j
  cases j with
  | zero => simp [WittVector.mul_charP_coeff_zero, coeff_eq_lem_17]
  | succ j =>
    rw [WittVector.mul_charP_coeff_succ, coeff_eq_lem_17, coeff_eq_lem_17]
    simp [(Fact.out : p.Prime).ne_zero]

theorem poly_lem_11 (v : aux_sym_384 dep) (m : ℕ) (T : AuxStruct4 A dep) :
    ev A dep (primeDef_112 p v.1.1 v.1.2 (Polynomial.X ^ m : Polynomial A)) T = Polynomial.expand A m (aux_decl_1015 v T) := by
  have : ev A dep (primeDef_112 p v.1.1 v.1.2 (Polynomial.X ^ m : Polynomial A)) =
      (Polynomial.expand A m).comp (aux_decl_1015 v) := by
    refine algHom_ext fun u => ?_
    have hu : (u.1.1 = v.1.1 ∧ u.1.2 = v.1.2) ↔ u = v := by
      rw [← Prod.ext_iff]
      exact Subtype.ext_iff.symm
    rw [aux_lem_23598, coeff_eq_lem_17, AlgHom.comp_apply, aux_decl_1015, aeval_X]
    simp only [hu]
    split_ifs <;> simp
  rw [this, AlgHom.comp_apply]

omit [DecidableEq ι] in
theorem aux_eq_lem_9045 {S : Type} [CommRing S] [Algebra A S] {T : AuxStruct4 A dep} (h0 : constantCoeff T = 1)
    (h : ∀ x y : aux_sym_3628 p ι S, ev A dep (x + y) T = ev A dep x T * ev A dep y T) (x : aux_sym_3628 p ι S) (k : ℕ) :
    ev A dep (k • x) T = ev A dep x T ^ k := by
  induction k with
  | zero => rw [zero_smul, alg_hom_eq_lem_161, h0, map_one, pow_zero]
  | succ k ih => rw [succ_nsmul, h, ih, pow_succ]

theorem poly_coeff_lem_8 [CharP A p] {T : AuxStruct4 A dep} (h0 : constantCoeff T = 1)
    (h : ∀ x y : aux_sym_3628 p ι (Polynomial A), ev A dep (x + y) T = ev A dep x T * ev A dep y T) (v : aux_sym_384 dep) (s : ℕ) :
    (ev A dep (primeDef_112 p v.1.1 (v.1.2 + 1) (Polynomial.X ^ p : Polynomial A)) T).coeff (s * p) =
      T.coeff (Finsupp.single v s) ^ p := by
  have h1 := poly_lem_11 (p := p) v 1 T
  rw [pow_one, Polynomial.expand_one] at h1
  rw [← aux_eq_lem_15825, aux_eq_lem_9045 h0 h, h1, ← Polynomial.map_frobenius_expand, Polynomial.coeff_map,
    Polynomial.coeff_expand_mul (Fact.out : p.Prime).pos, coeff_finsupp_eq_lem_12, frobenius_def]

theorem alg_hom_eq_lem_230 {S : Type} [CommRing S] [Algebra A S] (l : ι) (τ : S) (T : AuxStruct4 A dep) :
    ev A dep (primeDef_112 p l (dep l) τ) T = algebraMap A S (constantCoeff T) := by
  have : ev A dep (primeDef_112 p l (dep l) τ) = ev A dep (0 : aux_sym_3628 p ι S) := by
    refine algHom_ext fun u => ?_
    rw [aux_lem_23598, aux_lem_23598, coeff_eq_lem_17, ite_eq_right]
    · simp
    · rintro ⟨rfl, h⟩
      exact u.2.ne h
  rw [this, alg_hom_eq_lem_161]

end aux_sym_4249.AuxNs4096.aux_sym_9450.AuxStruct275
