import Proofs.WittVector.WittMvpolyMatrix70
import Proofs.WittVector.WittMvpolyMatrix75
import Proofs.WittVector.WittMvpolyLinearMapEq
import Proofs.WittVector.WittMvpolyRingHom7
import Foundations.WittVector.WittMvpolyPoly2
section

noncomputable section
namespace aux_sym_4781.AuxNs4098
open aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

def finsuppDef_27 (p : ℕ) {ι : Type} {dep : ι → ℕ} (s : ι → ℕ) (a : aux_sym_87 dep) : ℕ :=
  Finsupp.weight (fun v : aux_sym_384 dep => s v.1.1 * p ^ v.1.2) a

abbrev polyDef_106 (K : Type) [Field K] (m N : ℕ) : Type := Polynomial (AuxStruct4 K fun _ : Fin N => m + 1)

abbrev auxDef_13132 (K : Type) [Field K] (m N : ℕ) : Type := AuxStruct4 (polyDef_106 K m N) fun _ : Fin N => m + 1

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

def wittPolyRingHomDef (m N : ℕ) (j : Fin N) : aux_sym_3628 p (Fin N) (polyDef_106 K m N) := fun l =>
  WittVector.teichmuller p (Polynomial.X : polyDef_106 K m N) ^ (Pi.single j 1 : Fin N → ℕ) l *
    aux_sym_3628.map ((Polynomial.CAlgHom : (AuxStruct4 K fun _ : Fin N => m + 1) →ₐ[K] polyDef_106 K m N) :
      (AuxStruct4 K fun _ : Fin N => m + 1) →+* polyDef_106 K m N) (aux_sym_3790 p (fun _ : Fin N => m + 1) K) l

theorem witt_lem_68 {ι : Type} {dep : ι → ℕ} {B : Type} [CommRing B] [Algebra
    K B]
    (τ : B) (s : ι → ℕ) (V : aux_sym_3628 p ι B) (a : aux_sym_87 dep) :
    ev K dep (fun l => WittVector.teichmuller p τ ^ s l * V l) (monomial a 1) =
      τ ^ finsuppDef_27 p s a * ev K dep V (monomial a 1) := by
  induction a using Finsupp.induction_linear with
  | zero => simp [finsuppDef_27]
  | add a b ha hb =>
    have h : (monomial (a + b) 1 : AuxStruct4 K dep) = monomial a 1 * monomial b 1 := by
        rw [monomial_mul_monomial, one_mul]
    have hw : finsuppDef_27 p s (a + b) = finsuppDef_27 p s a + finsuppDef_27 p s b := map_add _ _ _
    rw [h, map_mul, map_mul, ha, hb, hw, pow_add]
    ring
  | single v k =>
    rw [← X_pow_eq_monomial]
    simp only [map_pow, aux_lem_23598]
    rw [show WittVector.teichmuller p τ ^ s v.1.1 = WittVector.teichmuller p (τ ^ s v.1.1) from
      (map_pow _ _ _).symm, aux_sym_6310.witt_coeff_eq_lem_31]
    simp only [finsuppDef_27, Finsupp.weight_single, smul_eq_mul]
    ring

omit [Fact p.Prime] in
theorem aux_eq_lem_2413 {ι : Type} {dep : ι → ℕ} {B : Type} [CommRing B] [Algebra K B] (a : aux_sym_87
    dep) :
    ev K dep (aux_sym_3790 p dep B) (monomial a 1 : AuxStruct4 K dep) = monomial a 1 := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
    have hK : (monomial (a + b) 1 : AuxStruct4 K dep) = monomial a 1 * monomial b 1 := by
        rw [monomial_mul_monomial, one_mul]
    have h : (monomial (a + b) 1 : AuxStruct4 B dep) = monomial a 1 * monomial b 1 := by
        rw [monomial_mul_monomial, one_mul]
    rw [hK, h, map_mul, ha, hb]
  | single v k =>
    rw [← X_pow_eq_monomial, ← X_pow_eq_monomial, map_pow, aux_lem_23598, AuxNs5079.coeff_lem_88]

theorem aux_eq_lem_864 {ι : Type} {m : ℕ} (s : ι → ℕ) (a : aux_sym_87 fun _ : ι => m + 1) :
    (finsuppDef_27 p s a : ℝ) = aux_sym_377 p (fun l => (s l : ℝ)) a * (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  induction a using Finsupp.induction_linear with
  | zero => simp [finsuppDef_27, aux_sym_377]
  | add a b ha hb =>
    have h1 : finsuppDef_27 p s (a + b) = finsuppDef_27 p s a + finsuppDef_27 p s b := map_add _ _ _
    have h2 : aux_sym_377 p (fun l => (s l : ℝ)) (a + b) = aux_sym_377 p (fun l => (s l : ℝ)) a + aux_sym_377 p (fun l =>
        (s l : ℝ)) b :=
      map_add _ _ _
    rw [h1, h2, Nat.cast_add, ha, hb]
    ring
  | single v k =>
    simp only [finsuppDef_27, aux_sym_377, Finsupp.weight_single, smul_eq_mul, nsmul_eq_mul, aux_sym_3308]
    push_cast
    field_simp
    ring

theorem poly_lem_180 {m N : ℕ} (j : Fin N) (b : aux_sym_87 fun _ : Fin N => m + 1) (r : K) :
    ev K _ (wittPolyRingHomDef (p := p) (K := K) m N j) (monomial b r) =
      Polynomial.C (monomial b r) * Polynomial.X ^ finsuppDef_27 p (Pi.single j 1 : Fin N →
          ℕ) b := by
  have h1 : (monomial b r : AuxStruct4 K fun _ : Fin N => m + 1) = C r * monomial b 1 := by
      rw [C_mul_monomial, mul_one]
  have h2 : ev K _ (wittPolyRingHomDef (p := p) (K := K) m N j) (monomial b 1) =
      Polynomial.X ^ finsuppDef_27 p (Pi.single j 1 : Fin N → ℕ) b *
        ev K _ (aux_sym_3628.map ((Polynomial.CAlgHom : (AuxStruct4 K fun _ : Fin N => m + 1) →ₐ[K] polyDef_106 K m N) :
          (AuxStruct4 K fun _ : Fin N => m + 1) →+* polyDef_106 K m N) (aux_sym_3790 p (fun _ : Fin N => m + 1)
              K)) (monomial b 1) :=
    witt_lem_68 _ _ _ _
  have h3 : ev K _ (wittPolyRingHomDef (p := p) (K := K) m N j) (C r) = algebraMap K (polyDef_106 K m N) r :=
    (ev K (fun _ : Fin N => m + 1) _).commutes r
  rw [h1, map_mul, h2, h3, ← aux_eq_lem_16167, aux_eq_lem_5603, Polynomial.algebraMap_apply,
      MvPolynomial.algebraMap_eq,
    Polynomial.CAlgHom_apply, Polynomial.C_mul]
  ring

theorem poly_coeff_eq_lem_15 {m N : ℕ} (j : Fin N) (R : AuxStruct4 K fun _ : Fin N => m + 1)
    (a : aux_sym_87 fun _ : Fin N => m + 1) :
    (Polynomial.coeff (ev K _ (wittPolyRingHomDef (p := p) (K := K) m N j) R)
      (finsuppDef_27 p (Pi.single j 1 : Fin N → ℕ) a)).coeff a = R.coeff a := by
  conv_lhs => rw [R.as_sum]
  rw [map_sum, Polynomial.finsetSum_coeff, coeff_sum]
  simp only [poly_lem_180, Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single a]
  · simp [coeff_monomial]
  · intro b _ hba
    split_ifs <;> simp [coeff_monomial, hba]
  · intro ha
    simp [notMem_support_iff.1 ha]

end

theorem aux_lem_29870 : wittMatrixDetDef_5 := by
  intro p _ K _ _ N m aux_sym_2554 P δ c aux_sym_6395 hP I hI j
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) m
  have hsj : (fun l => ((Pi.single j 1 : Fin N → ℕ) l : ℝ)) = aux_sym_5845 {j} := by
    funext l
    simp only [aux_sym_5845, Finset.mem_singleton, Pi.single_apply]
    split_ifs <;> simp
  have h1f : (fun _ : Fin N => ((1 : ℕ) : ℝ)) = 1 := by
    funext l
    simp
  set k := ⌈δ * (p : ℝ) ^ m⌉₊ with hk
  set ι₂ : polyDef_106 K m N →ₐ[K] auxDef_13132 K m N := IsScalarTower.toAlgHom K _ _ with hι₂
  have h_step_22473 : ∀ b, ι₂ b = C b := fun b => rfl
  set aux_sym_8294 : auxDef_13132 K m N := C Polynomial.X with h_step_1203
  set τ : WittVector p (auxDef_13132 K m N) := WittVector.teichmuller p aux_sym_8294 with hτ
  set h_step_15380 : aux_sym_3628 p (Fin N) (auxDef_13132 K m N) :=
    aux_sym_3628.map (ι₂ : polyDef_106 K m N →+* auxDef_13132 K m N) (wittPolyRingHomDef (p := p) (K := K) m N
        j) with hxE
  set aux_sym_1951 : Matrix (Fin N) (Fin N) (WittVector p (auxDef_13132 K m N)) :=
    aux_sym_2554.map (WittVector.map (algebraMap K (auxDef_13132 K m N))) with aux_sym_10051
  set ε : aux_sym_3628 p (Fin N) (auxDef_13132 K m N) := aux_sym_3790 p (fun _ : Fin N => m + 1) (polyDef_106 K m N) with hε
  set ε' : Fin N → WittVector p (auxDef_13132 K m N) := Matrix.mulVec aux_sym_1951⁻¹ ε with hε'
  set η : aux_sym_3628 p (Fin N) (auxDef_13132 K m N) := fun l => τ * ε l with hη
  set h_step_6189 : aux_sym_3628 p (Fin N) (auxDef_13132 K m N) :=
    aux_sym_3628.map (ev K (fun _ : Fin N => m + 1) h_step_15380 : (AuxStruct4 K fun _ : Fin N => m + 1) →+* auxDef_13132 K m N)
      (wittMatrixRingHomDef_4 p K m N aux_sym_2554) with h_step_18620
  set V : aux_sym_3628 p (Fin N) (auxDef_13132 K m N) := fun l =>
    WittVector.map (ι₂ : polyDef_106 K m N →+* auxDef_13132 K m N)
        (aux_sym_3628.map ((Polynomial.CAlgHom : (AuxStruct4 K fun _ : Fin N => m + 1) →ₐ[K] polyDef_106 K m N) :
          (AuxStruct4 K fun _ : Fin N => m + 1) →+* polyDef_106 K m N) (aux_sym_3790 p (fun _ : Fin N => m + 1) K) l) +
      (if l = j then 1 else τ) * ε' l with hV
  set W : aux_sym_3628 p (Fin N) (auxDef_13132 K m N) := fun l => τ ^ (Pi.single j 1 : Fin N →
      ℕ) l * V l with hW
  have hWx : ∀ l, W l = h_step_15380 l + τ * ε' l := by
    intro l
    simp only [hW, hV, hxE, aux_sym_3628.map, wittPolyRingHomDef, map_mul, map_pow, WittVector.map_teichmuller,
      RingHom.coe_coe, h_step_22473, Pi.single_apply]
    split_ifs <;> ring
  have hunit : IsUnit aux_sym_1951.det := by
    have h : aux_sym_1951.det = WittVector.map (algebraMap K (auxDef_13132 K m
        N)) aux_sym_2554.det := (RingHom.map_det _ aux_sym_2554).symm
    rw [h]
    exact (WittVector.isUnit_of_coeff_zero_ne_zero _ aux_sym_6395).map _
  have hinv : ∀ i, ∑ j', aux_sym_1951 i j' * ε' j' = ε i := by
    intro i
    have h : Matrix.mulVec aux_sym_1951 ε' = ε := by
      rw [hε', Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
    exact congrFun h i
  have aux_sym_2202 : ∀ i, WittVector.truncate (m + 1)
      (aux_sym_3628.map (ev K (fun _ : Fin N => m + 1) W : (AuxStruct4 K fun _ : Fin N => m + 1) →+* auxDef_13132 K m N)
        (wittMatrixRingHomDef_4 p K m N aux_sym_2554) i) = WittVector.truncate (m + 1) ((h_step_6189 + η) i) := by
    intro i
    rw [Pi.add_apply, map_add, h_step_18620, witt_ring_hom_of_matrix_lem_2, witt_ring_hom_of_matrix_lem_2, ← map_add]
    congr 1
    simp only [hWx, mul_add, Finset.sum_add_distrib]
    congr 1
    rw [hη]
    beta_reduce
    rw [← hinv i, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j' _ => ?_
    rw [aux_sym_10051, Matrix.map_apply]
    ring
  have hG : ev K _ W (ev K _ (wittMatrixRingHomDef_4 p K m N aux_sym_2554) P) = ev K (fun _ : Fin N => m + 1) (h_step_6189 +
      η) P := by
    rw [aux_eq_lem_16167]
    exact DFunLike.congr_fun (aux_eq_lem_8218 aux_sym_2202) P
  have h_step_25255 : ev K _ W (ev K _ (wittMatrixRingHomDef_4 p K m N aux_sym_2554) P) ∈ Ideal.span {aux_sym_8294 ^ k} := by
    set Q := ev K (fun _ : Fin N => m + 1) (wittMatrixRingHomDef_4 p K m N aux_sym_2554) P with hQ
    rw [Q.as_sum, map_sum]
    refine Ideal.sum_mem _ fun a ha => ?_
    have hka : k ≤ finsuppDef_27 p (Pi.single j 1 : Fin N → ℕ) a := by
      have h1 : δ ≤ aux_sym_377 p (aux_sym_5845 {j}) a := by
        have h := hP j
        rw [submoduleDef_52, mem_restrictSupport_iff] at h
        exact h (Finset.mem_coe.2 ha)
      have h2 := aux_eq_lem_864 (p := p) (Pi.single j 1 : Fin N → ℕ) a
      rw [hsj] at h2
      exact Nat.ceil_le.2 (by rw [h2]; exact mul_le_mul_of_nonneg_right h1 hp.le)
    have h_step_42474 : ev K _ W (monomial a 1) = aux_sym_8294 ^ finsuppDef_27 p (Pi.single j 1 : Fin N →
        ℕ) a * ev K _ V (monomial a 1) :=
      witt_lem_68 aux_sym_8294 _ V a
    rw [show (monomial a (Q.coeff a) : AuxStruct4 K fun _ : Fin N => m + 1) = C (Q.coeff a) * monomial a 1 by
      rw [C_mul_monomial, mul_one], map_mul, h_step_42474, ← Nat.add_sub_cancel' hka, pow_add]
    exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _
        (Ideal.mem_span_singleton_self _)))
  have h_step_12338 : ∀ J, ev K (fun _ : Fin N => m + 1) h_step_6189 (D p K J P) * ev K _ η (monomial J 1) =
      monomial J (ev K _ (wittPolyRingHomDef (p := p) (K := K) m N j) (ev K _ (wittMatrixRingHomDef_4 p K m N aux_sym_2554) (D p
          K J P)) *
        Polynomial.X ^ finsuppDef_27 p (fun _ : Fin N => 1) J) := by
    intro J
    have h_step_21851 : ev K _ η (monomial J 1) = aux_sym_8294 ^ finsuppDef_27 p (fun _ : Fin N =>
        1) J * ev K _ ε (monomial J 1) := by
      have h := witt_lem_68 (p := p) (K := K) aux_sym_8294 (fun _ : Fin N => 1) ε J
      simpa only [pow_one] using h
    rw [h_step_18620, ← aux_eq_lem_16167, hxE, ← aux_eq_lem_16167, h_step_21851, hε, aux_eq_lem_2413, h_step_22473, h_step_1203, ← C_pow, ← mul_assoc, ←
        C_mul,
      C_mul_monomial, mul_one]
  have h_step_36023 : (ev K (fun _ : Fin N => m + 1) (h_step_6189 + η) P).coeff I =
      ev K _ (wittPolyRingHomDef (p := p) (K := K) m N j) (ev K _ (wittMatrixRingHomDef_4 p K m N aux_sym_2554) (D p K I P)) *
        Polynomial.X ^ finsuppDef_27 p (fun _ : Fin N => 1) I := by
    rw [aux_decl_174 h_step_6189 η P (Finset.subset_insert I _), coeff_sum]
    simp only [h_step_12338, coeff_monomial, Finset.sum_ite_eq', Finset.mem_insert_self, ite_true]
  obtain ⟨G, h_step_43943⟩ := Ideal.mem_span_singleton.1 (hG ▸ h_step_25255)
  have h_step_23452 : ev K _ (wittPolyRingHomDef (p := p) (K := K) m N j) (ev K _ (wittMatrixRingHomDef_4 p K m N aux_sym_2554) (D p K
      I P)) *
      Polynomial.X ^ finsuppDef_27 p (fun _ : Fin N => 1) I = Polynomial.X ^ k * G.coeff I := by
    rw [← h_step_36023, h_step_43943, h_step_1203, ← C_pow, coeff_C_mul]
  rw [submoduleDef_52, mem_restrictSupport_iff]
  intro a ha
  have ha' : (ev K _ (wittMatrixRingHomDef_4 p K m N aux_sym_2554) (D p K I P)).coeff a ≠ 0 := mem_support_iff.1
      (Finset.mem_coe.1 ha)
  have aux_sym_969 : k ≤ finsuppDef_27 p (Pi.single j 1 : Fin N → ℕ) a + finsuppDef_27 p (fun _ : Fin N =>
      1) I := by
    by_contra hlt
    have h := congrArg (fun f => Polynomial.coeff f
      (finsuppDef_27 p (Pi.single j 1 : Fin N → ℕ) a + finsuppDef_27 p (fun _ : Fin N => 1) I)) h_step_23452
    simp only at h
    rw [Polynomial.coeff_mul_X_pow, mul_comm (Polynomial.X ^ k), Polynomial.coeff_mul_X_pow',
      if_neg hlt] at h
    apply ha'
    rw [← poly_coeff_eq_lem_15 (p := p) j, h]
    simp
  have h3 := aux_eq_lem_864 (p := p) (Pi.single j 1 : Fin N → ℕ) a
  have h4 := aux_eq_lem_864 (p := p) (fun _ : Fin N => 1) I
  rw [hsj] at h3
  rw [h1f] at h4
  have h5 : δ * (p : ℝ) ^ m ≤ k := Nat.le_ceil _
  have aux_sym_10106 : (k : ℝ) ≤ (aux_sym_377 p (aux_sym_5845 {j}) a + aux_sym_377 p 1 I) * (p : ℝ) ^ m := by
    have h := (Nat.cast_le (α := ℝ)).2 aux_sym_969
    rw [Nat.cast_add, h3, h4] at h
    linarith
  have h7 : δ ≤ aux_sym_377 p (aux_sym_5845 {j}) a + aux_sym_377 p 1 I := le_of_mul_le_mul_right (h5.trans aux_sym_10106) hp
  change δ - c ≤ aux_sym_377 p (aux_sym_5845 {j}) a
  linarith

end aux_sym_4781.AuxNs4098
