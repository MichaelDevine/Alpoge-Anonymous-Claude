module

public import Proofs.MvPolynomial.MvpolySubmoduleLinearMap28

public import Proofs.WittVector.WittMvpolyPolyEq46

@[expose] public section

noncomputable section

namespace aux_sym_4249.AuxNs4096.aux_sym_9450.AuxNs2445

open MvPolynomial

open scoped Polynomial

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ}

def matrixDef_78 (A : Type) [CommRing A] : Fin 3 → Matrix (Fin 2) (Fin 2) A :=
  ![1, !![0, 1; 1, 0], !![1, -1; 0, 1]]

def aux_sym_288 (A : Type) [CommRing A] : Fin 3 → Matrix (Fin 2) (Fin 2) A :=
  ![1, !![0, 1; 1, 0], !![1, 1; 0, 1]]

theorem aux_eq_lem_12602 (A : Type) [CommRing A] (v : Fin 3) : matrixDef_78 A v * aux_sym_288 A v = 1 := by
  fin_cases v <;> simp [matrixDef_78, aux_sym_288, Matrix.mul_fin_two, Matrix.one_fin_two]

theorem witt_eq_lem_7 {S : Type} [CommRing S] [Algebra K S] (v : Fin 3) (a b : WittVector p S) :
    aux_sym_6310.aux_sym_47 (matrixDef_78 (WittVector p K) v) ![a, b] = ![![a, b, a - b] v, ![b, a, b] v] := by
  funext i
  fin_cases v <;> fin_cases i <;>
    simp [aux_sym_6310.aux_sym_47, aux_sym_6310.aux_sym_2745, matrixDef_78, Matrix.mulVec, dotProduct, Fin.sum_univ_two, sub_eq_add_neg]

theorem witt_eq_of_ring_hom_lem_17 {S : Type} [CommRing S] [Algebra K S] (φ : AuxStruct4 K (auxDef_2553 3 (m + 1)) →+* S) (v : Fin 3)
    (e : ℕ) :
    aux_sym_3628.map φ (aux_sym_3591 p K m v e) = aux_sym_6310.aux_sym_47 (matrixDef_78 (WittVector p K) v)
      ![aux_sym_3628.map φ (aux_sym_3790 p _ K) 1 ^ e * aux_sym_3628.map φ (aux_sym_3790 p _ K) 2, aux_sym_3628.map φ (aux_sym_3790 p _ K) 0] := by
  rw [witt_eq_lem_7]
  funext i
  fin_cases v <;> fin_cases i <;> simp [aux_sym_3591, sig, aux_sym_3628.map]

variable (K m) in
def aux_decl_321 : AuxStruct4 K (auxDef_2553 3 (m + 1)) →ₐ[K] (AuxStruct4 K (auxDef_2553 3 (m + 1)))[X] :=
  aeval fun v => if v = aux_decl_227 m then Polynomial.X else Polynomial.C (X v)

theorem eval_eq_lem_79 (Q : AuxStruct4 K (auxDef_2553 3 (m + 1))) : (aux_decl_321 K m Q).eval (X (aux_decl_227 m)) = Q := by
  have h : ((Polynomial.aeval (X (aux_decl_227 m))).restrictScalars K).comp (aux_decl_321 K m) = AlgHom.id K _ := by
    ext v
    by_cases aux_sym_6589 : v = aux_decl_227 m <;> simp [aux_decl_321, aux_sym_6589]
  simpa [Polynomial.coe_aeval_eq_eval] using DFunLike.congr_fun h Q

theorem le_of_poly_lem_111 {Q : AuxStruct4 K (auxDef_2553 3 (m + 1))} {M : ℕ} (h : Polynomial.X ^ M ∣ aux_decl_321 K m Q)
    {a : aux_sym_87 (auxDef_2553 3 (m + 1))} (ha : a ∈ Q.support) : M ≤ a (aux_decl_227 m) := by
  obtain ⟨R, hR⟩ := h
  have hQ : Q = monomial (Finsupp.single (aux_decl_227 m) M) 1 * R.eval (X (aux_decl_227 m)) := by
    rw [← X_pow_eq_monomial, ← eval_eq_lem_79 Q, hR]; simp
  rw [mem_support_iff, hQ, coeff_monomial_mul'] at ha
  split_ifs at ha with hle
  · simpa using Finsupp.le_def.1 hle (aux_decl_227 m)
  · exact absurd rfl ha

variable (K m) in
abbrev aux_sym_5591 : Type := FractionRing (AuxStruct4 K (auxDef_2553 3 (m + 1)))

variable (K m) in
def polyAlgHomDef_6 : AuxStruct4 K (auxDef_2553 3 (m + 1)) →ₐ[K] (aux_sym_5591 K m)[X] :=
  (Polynomial.mapAlgHom (IsScalarTower.toAlgHom K (AuxStruct4 K (auxDef_2553 3 (m + 1))) (aux_sym_5591 K m))).comp (aux_decl_321 K m)

theorem alg_hom_eq_lem_160 (Q : AuxStruct4 K (auxDef_2553 3 (m + 1))) :
    polyAlgHomDef_6 K m Q = (aux_decl_321 K m Q).map (algebraMap _ (aux_sym_5591 K m)) := rfl

theorem le_of_poly_lem_26 {Q : AuxStruct4 K (auxDef_2553 3 (m + 1))} {M : ℕ} (h : Polynomial.X ^ M ∣ polyAlgHomDef_6 K m Q)
    {a : aux_sym_87 (auxDef_2553 3 (m + 1))} (ha : a ∈ Q.support) : M ≤ a (aux_decl_227 m) := by
  refine le_of_poly_lem_111 ?_ ha
  rw [Polynomial.X_pow_dvd_iff] at h ⊢
  intro d hd
  have hd' := h d hd
  rw [alg_hom_eq_lem_160, Polynomial.coeff_map] at hd'
  exact IsFractionRing.injective _ (aux_sym_5591 K m) (by rw [hd', map_zero])

theorem coeff_eq_of_ring_hom_lem_2 {S : Type} [CommRing S] (φ : AuxStruct4 K (auxDef_2553 3 (m + 1)) →+* S) (l : Fin 3) :
    (aux_sym_3628.map φ (aux_sym_3790 p (auxDef_2553 3 (m + 1)) K) l).coeff 0 = φ (X ⟨(l, 0), Nat.succ_pos m⟩) := by
  simp [aux_sym_3628.map, aux_sym_3790]

theorem poly_eq_lem_18 : polyAlgHomDef_6 K m (X (aux_decl_227 m)) = Polynomial.X := by
  simp [alg_hom_eq_lem_160, aux_decl_321]

theorem eval_ne_zero_lem_18 {v : aux_sym_384 (auxDef_2553 3 (m + 1))} (aux_sym_6589 : v ≠ aux_decl_227 m) : (polyAlgHomDef_6 K m (X v)).eval 0 ≠ 0 := by
  simpa [alg_hom_eq_lem_160, aux_decl_321, aux_sym_6589] using
    (map_ne_zero_iff _ (IsFractionRing.injective (O K (auxDef_2553 3 (m + 1))) (aux_sym_5591 K m))).2 (X_ne_zero v)

theorem le_of_witt_lem [CharP K p] [Infinite K] {μ₁ μ₂ T : ℕ} {Q : AuxStruct4 K (auxDef_2553 2 (m + 1))}
    (hP : aux_sym_6310.AuxNs27 (matrixDef_78 (WittVector p K)) m μ₁ μ₂ T
      (rename (fun v : aux_sym_384 (auxDef_2553 2 (m + 1)) => v.1) Q))
    (v : Fin 3) {e : ℕ} (he : ¬ p ∣ e) (I : aux_sym_87 (auxDef_2553 2 (m + 1))) {a : aux_sym_87 (auxDef_2553 3 (m + 1))}
    (ha : a ∈ (ev K _ (aux_sym_3591 p K m v e) (D p K I Q)).support) :
    μ₁ * e - (μ₂ + 2 * T * e) - (e + m + 1) * wt p I ≤ a (aux_decl_227 m) := by
  haveI : Infinite (aux_sym_5591 K m) := Infinite.of_injective _ (algebraMap K (aux_sym_5591 K m)).injective
  obtain ⟨φ, hφ⟩ : ∃ φ : AuxStruct4 K (auxDef_2553 3 (m + 1)) →+* (aux_sym_5591 K m)[X], φ = polyAlgHomDef_6 K m := ⟨_, rfl⟩
  have aux_sym_8036 : ∀ l : Fin 3, l ≠ 1 → ((aux_sym_3628.map φ (aux_sym_3790 p _ K) l).coeff 0).eval 0 ≠ 0 := by
    intro l hl
    rw [coeff_eq_of_ring_hom_lem_2, hφ]
    exact eval_ne_zero_lem_18 fun h => hl (congrArg (fun w : aux_sym_384 (auxDef_2553 3 (m + 1)) => w.1.1) h)
  have hd := poly_of_witt_matrix_lem (k := aux_sym_5591 K m) (u := aux_sym_3628.map φ (aux_sym_3790 p _ K) 1) (u' := aux_sym_3628.map φ (aux_sym_3790 p _ K) 2)
    (l := aux_sym_3628.map φ (aux_sym_3790 p _ K) 0) hP v (aux_eq_lem_12602 _ v) he
    (by rw [coeff_eq_of_ring_hom_lem_2, hφ]; exact poly_eq_lem_18) (aux_sym_8036 2 (by decide)) (aux_sym_8036 0 (by decide)) I
  rw [← witt_eq_of_ring_hom_lem_17 φ v e, hφ, ← aux_eq_lem_16167] at hd
  exact le_of_poly_lem_26 hd ha

theorem aux_eq_lem_14175 {d : ℕ} (I : aux_sym_87 (auxDef_2553 d (m + 1))) : aux_sym_377 p 1 I = (wt p I : ℝ) / (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [aux_sym_377, wt, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Nat.cast_sum,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [aux_sym_3308, Pi.one_apply, one_mul, smul_eq_mul, nsmul_eq_mul, auxDef_2553, Nat.cast_mul, Nat.cast_pow]
  field_simp
  ring

theorem finsupp_lem_56 {d : ℕ} (i : Fin d) (a : aux_sym_87 (auxDef_2553 d (m + 1))) :
    aux_sym_377 p (aux_sym_5845 {i}) a =
      (Finsupp.weight (aux_sym_6310.aux_sym_6729 p i) (a.mapDomain fun v : aux_sym_384 (auxDef_2553 d (m + 1)) => v.1) : ℝ) /
        (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [aux_sym_377, Finsupp.weight_apply, Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index_inj (f := fun v : aux_sym_384 (auxDef_2553 d (m + 1)) => v.1)
      fun _ _ h => Subtype.ext h, Finsupp.sum, Finsupp.sum, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [aux_sym_5845, aux_sym_6310.aux_sym_6729, aux_sym_3308, Finset.mem_singleton, smul_eq_mul, nsmul_eq_mul, auxDef_2553]
  split_ifs <;> push_cast <;> field_simp <;> ring

end aux_sym_4249.AuxNs4096.aux_sym_9450.AuxNs2445
