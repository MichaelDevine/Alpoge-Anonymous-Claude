import Proofs.WittVector.WittMvpolyMatrix70
import Proofs.WittVector.WittRingHomPrimeEq2
import Proofs.WittVector.WittMvpolyLinearMapEq
import Proofs.WittVector.WittMvpolyRingHom7
import Foundations.WittVector.WittMvpolyPoly2
section

noncomputable section
namespace aux_sym_4781.AuxNs4098
open aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

abbrev auxDef_7784 (K : Type) [Field K] (m N : ℕ) : Type := AuxStruct4 K fun _ : Fin (N + 1) => m + 1

abbrev auxDef_367 (K : Type) [Field K] (m N : ℕ) : Type := AuxStruct4 (auxDef_7784 K m N) fun _ : Fin N => m + 1

def auxDef_1356 (m N : ℕ) : aux_sym_384 fun _ : Fin (N + 1) => m + 1 := ⟨(0, 0), Nat.succ_pos m⟩

def finsuppDef_54 (p : ℕ) {ι : Type} {dep : ι → ℕ} (J : aux_sym_87 dep) : ℕ :=
  Finsupp.weight (fun v : aux_sym_384 dep => p ^ v.1.2) J

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem aux_eq_lem_3742 {ι : Type} {m : ℕ} (a : aux_sym_87 fun _ : ι => m + 1) :
    (finsuppDef_54 p a : ℝ) = aux_sym_377 p 1 a * (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  induction a using Finsupp.induction_linear with
  | zero => simp [finsuppDef_54, aux_sym_377]
  | add a b ha hb =>
    have h1 : finsuppDef_54 p (a + b) = finsuppDef_54 p a + finsuppDef_54 p b := map_add _ _ _
    have h2 : aux_sym_377 p 1 (a + b) = aux_sym_377 p 1 a + aux_sym_377 p 1 b := map_add _ _ _
    rw [h1, h2, Nat.cast_add, ha, hb]
    ring
  | single v k =>
    simp only [finsuppDef_54, aux_sym_377, Finsupp.weight_single, smul_eq_mul, nsmul_eq_mul, Pi.one_apply,
        one_mul, aux_sym_3308]
    push_cast
    field_simp
    ring

theorem witt_lem_10 {ι : Type} {dep : ι → ℕ} {B : Type} [CommRing B] [Algebra
    K B]
    (c : B) (J : aux_sym_87 dep) :
    ev K dep (fun l => WittVector.teichmuller p (C c : AuxStruct4 B dep) * aux_sym_3790 p dep B l) (monomial J 1) =
      C (c ^ finsuppDef_54 p J) * monomial J 1 := by
  induction J using Finsupp.induction_linear with
  | zero => simp [finsuppDef_54]
  | add a b ha hb =>
    have hK : (monomial (a + b) 1 : AuxStruct4 K dep) = monomial a 1 * monomial b 1 := by
        rw [monomial_mul, one_mul]
    have h : (monomial (a + b) 1 : AuxStruct4 B dep) = monomial a 1 * monomial b 1 := by
        rw [monomial_mul, one_mul]
    have hw : finsuppDef_54 p (a + b) = finsuppDef_54 p a + finsuppDef_54 p b := map_add _ _ _
    rw [hK, h, map_mul, ha, hb, hw, pow_add, map_mul]
    ring
  | single v k =>
    rw [← X_pow_eq_monomial, ← X_pow_eq_monomial]
    simp only [map_pow, aux_lem_23598]
    rw [aux_sym_6310.witt_coeff_eq_lem_31, AuxNs5079.coeff_lem_88]
    simp only [finsuppDef_54, Finsupp.weight_single, smul_eq_mul, map_pow]
    ring

theorem witt_ring_hom_of_matrix_lem_2 {N m : ℕ} {S : Type} [CommRing S] [Algebra K S]
    (aux_sym_2554 : Matrix (Fin N) (Fin N) (WittVector p K)) (x : aux_sym_3628 p (Fin N) S) (i : Fin N) :
    WittVector.truncate (m + 1)
        (aux_sym_3628.map (ev K (fun _ : Fin N => m + 1) x : (AuxStruct4 K fun _ : Fin N => m + 1) →+* S)
          (wittMatrixRingHomDef_4 p K m N aux_sym_2554) i) =
      WittVector.truncate (m + 1) (∑ j, WittVector.map (algebraMap K S) (aux_sym_2554 i j) * x j) := by
  have hC : ∀ c : WittVector p K,
      WittVector.map (ev K (fun _ : Fin N => m + 1) x : (AuxStruct4 K fun _ : Fin N => m + 1) →+* S)
        (WittVector.map (C : K →+* AuxStruct4 K fun _ : Fin N => m + 1) c) = WittVector.map (algebraMap K
            S) c := by
    intro c
    ext n
    simp only [WittVector.map_coeff, RingHom.coe_coe]
    exact (ev K (fun _ : Fin N => m + 1) x).commutes _
  simp only [aux_sym_3628.map, wittMatrixRingHomDef_4, map_sum, map_mul, hC]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  exact witt_lem_63 (K := K) (dep := fun _ : Fin N => m + 1) x j

theorem witt_ring_hom_lem_6 {N m : ℕ} {S : Type} [CommRing S] [Algebra K S] (e : Fin N → ℕ)
    (W : aux_sym_3628 p (Fin (N + 1)) S) (i : Fin N) :
    WittVector.truncate (m + 1)
        (aux_sym_3628.map (ev K (fun _ : Fin (N + 1) => m + 1) W : (AuxStruct4 K fun _ : Fin (N + 1) => m + 1) →+* S)
          (auxDef_7157 p K m N e) i) =
      WittVector.truncate (m + 1) (W 0 ^ e i * W i.succ) := by
  simp only [aux_sym_3628.map, auxDef_7157, map_mul, map_pow]
  congr 1
  · exact congrArg (· ^ e i) (witt_lem_63 (K := K) (dep := fun _ : Fin (N + 1) => m + 1) W 0)
  · exact witt_lem_63 (K := K) (dep := fun _ : Fin (N + 1) => m + 1) W i.succ

end

theorem aux_lem_3391 : wittMatrixDetDef_9 := by
  intro p _ K _ _ N r₁ m c aux_sym_2554 e P σ aux_sym_6395 he hQ I hI
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) m
  set R := (m + 1) * r₁ with hR
  set k := ⌈σ * (p : ℝ) ^ m⌉₊
  set t : auxDef_7784 K m N := X (auxDef_1356 m N) with ht
  set Q : auxDef_7784 K m N := ev K _ (auxDef_7157 p K m N e) (ev K _ (wittMatrixRingHomDef_4 p K m N aux_sym_2554) P) with h_step_49587
  have hQa : Q ∈ Ideal.span ((fun s => monomial s (1 : K)) '' {Finsupp.single (auxDef_1356 m N) k}) := by
    rw [mem_ideal_span_monomial_image]
    rw [submoduleDef_93, mem_restrictSupport_iff] at hQ
    intro a ha
    refine ⟨_, rfl, Finsupp.single_le_iff.2 (Nat.ceil_le.2 ?_)⟩
    have h := hQ (Finset.mem_coe.2 ha)
    exact (le_div_iff₀ hp).1 h
  set ι₀ : auxDef_7784 K m N →ₐ[K] auxDef_367 K m N := IsScalarTower.toAlgHom K _ _
  have h_step_27099 : ∀ b, ι₀ b = C b := fun b => rfl
  set aux_sym_1326 : WittVector p (auxDef_367 K m N) :=
    WittVector.map (ι₀ : auxDef_7784 K m N →+* auxDef_367 K m N) (aux_sym_3790 p (fun _ : Fin (N + 1) => m + 1) K
        0) with h_step_15817
  set aux_sym_4653 : Fin N → WittVector p (auxDef_367 K m N) := fun j =>
    WittVector.map (ι₀ : auxDef_7784 K m N →+* auxDef_367 K m N) (aux_sym_3790 p (fun _ : Fin (N + 1) => m + 1) K
        j.succ)
  set τ : WittVector p (auxDef_367 K m N) := WittVector.teichmuller p (ι₀ t) with hτ
  set aux_sym_1951 : Matrix (Fin N) (Fin N) (WittVector p (auxDef_367 K m N)) :=
    aux_sym_2554.map (WittVector.map (algebraMap K (auxDef_367 K m N)))
  set ε : aux_sym_3628 p (Fin N) (auxDef_367 K m N) := aux_sym_3790 p (fun _ : Fin N => m + 1) (auxDef_7784 K m N)
  set ε' : Fin N → WittVector p (auxDef_367 K m N) := Matrix.mulVec aux_sym_1951⁻¹ ε with hε'
  set Y : Fin N → WittVector p (auxDef_367 K m N) := fun j =>
    aux_sym_4653 j + τ ^ ((m + 1) * (r₁ - e j)) * wittFinsetCoeffDef_3 p (m + 1) aux_sym_1326 ^ e j * ε' j with hY
  set W : aux_sym_3628 p (Fin (N + 1)) (auxDef_367 K m N) := Fin.cons aux_sym_1326 Y
  set η : aux_sym_3628 p (Fin N) (auxDef_367 K m N) := fun l =>
    WittVector.teichmuller p (C (t ^ R) : auxDef_367 K m N) * aux_sym_3790 p (fun _ : Fin N => m + 1) (auxDef_7784 K
        m N) l with hη
  set h_step_6189 : aux_sym_3628 p (Fin N) (auxDef_367 K m N) :=
    aux_sym_3628.map (ev K (fun _ : Fin N => m + 1) (aux_sym_3628.map (ι₀ : auxDef_7784 K m N →+* auxDef_367 K m N) (auxDef_7157 p K
        m N e)) :
      (AuxStruct4 K fun _ : Fin N => m + 1) →+* auxDef_367 K m N) (wittMatrixRingHomDef_4 p K m N aux_sym_2554) with h_step_18620
  have h_step_5328 : aux_sym_1326.coeff 0 = ι₀ t := by
    rw [h_step_15817, WittVector.map_coeff, ht]
    exact congrArg _ (AuxNs5079.coeff_lem_88 (p := p) (K := K) (auxDef_1356 m N))
  have h_step_14244 : WittVector.truncate (m + 1) aux_sym_1326 * WittVector.truncate (m + 1) (wittFinsetCoeffDef_3 p (m + 1)
      aux_sym_1326) =
      WittVector.truncate (m + 1) τ ^ (m + 1) := by
    rw [← map_mul, ← map_pow, AuxNs5079.witt_coeff_iff_lem_4]
    intro j hj
    rw [aux_lem_24463 p _ (m + 1) aux_sym_1326 j hj, h_step_5328, hτ]
  have hunit : IsUnit aux_sym_1951.det := by
    have h : aux_sym_1951.det = WittVector.map (algebraMap K (auxDef_367 K m N)) aux_sym_2554.det := (RingHom.map_det _
        aux_sym_2554).symm
    rw [h]
    exact (WittVector.isUnit_of_coeff_zero_ne_zero _ aux_sym_6395).map _
  have hinv : ∀ i, ∑ j, aux_sym_1951 i j * ε' j = ε i := by
    intro i
    have h : Matrix.mulVec aux_sym_1951 ε' = ε := by
      rw [hε', Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
    exact congrFun h i
  have h_step_12338 : ∀ j, WittVector.truncate (m + 1) (aux_sym_1326 ^ e j * Y j) =
      WittVector.truncate (m + 1) (aux_sym_1326 ^ e j * aux_sym_4653 j) +
        WittVector.truncate (m + 1) (τ ^ R) * WittVector.truncate (m + 1) (ε' j) := by
    intro j
    have h_step_21433 : R = (m + 1) * e j + (m + 1) * (r₁ - e j) := by
      rw [hR, ← mul_add, Nat.add_sub_cancel' (he j)]
    have h_step_7584 : WittVector.truncate (m + 1) τ ^ R =
        (WittVector.truncate (m + 1) aux_sym_1326 * WittVector.truncate (m + 1) (wittFinsetCoeffDef_3 p (m + 1)
            aux_sym_1326)) ^ e j *
          WittVector.truncate (m + 1) τ ^ ((m + 1) * (r₁ - e j)) := by
      rw [h_step_14244, ← pow_mul, ← pow_add, ← h_step_21433]
    simp only [hY, mul_add, map_add, map_mul, map_pow]
    rw [h_step_7584]
    ring
  have h_step_7584 : WittVector.teichmuller p (C (t ^ R) : auxDef_367 K m N) = τ ^ R := by
    have h : (C (t ^ R) : auxDef_367 K m N) = ι₀ t ^ R := by rw [h_step_27099, map_pow]
    rw [h, map_pow]
  have aux_sym_2202 : ∀ i, WittVector.truncate (m + 1)
      (aux_sym_3628.map (ev K (fun _ : Fin N => m + 1)
        (aux_sym_3628.map (ev K (fun _ : Fin (N + 1) => m + 1) W : auxDef_7784 K m N →+* auxDef_367 K m N) (auxDef_7157 p
            K m N e)) :
          (AuxStruct4 K fun _ : Fin N => m + 1) →+* auxDef_367 K m N) (wittMatrixRingHomDef_4 p K m N aux_sym_2554) i) =
      WittVector.truncate (m + 1) ((h_step_6189 + η) i) := by
    intro i
    have hz : WittVector.truncate (m + 1) (h_step_6189 i) =
        ∑ j, WittVector.truncate (m + 1) (aux_sym_1951 i j) * WittVector.truncate (m + 1) (aux_sym_1326 ^ e j * aux_sym_4653
            j) := by
      rw [h_step_18620, witt_ring_hom_of_matrix_lem_2, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul]
      congr 1
      simp only [aux_sym_3628.map, auxDef_7157, map_mul, map_pow]
      rfl
    have aux_sym_600 : η i = τ ^ R * ε i := by rw [hη, h_step_7584]
    calc _ = ∑ j, WittVector.truncate (m + 1) (aux_sym_1951 i j) * WittVector.truncate (m + 1) (aux_sym_1326 ^ e j * Y
           j) := by
          rw [witt_ring_hom_of_matrix_lem_2, map_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_mul, witt_ring_hom_lem_6]
          rfl
      _ = ∑ j, (WittVector.truncate (m + 1) (aux_sym_1951 i j) * WittVector.truncate (m + 1) (aux_sym_1326 ^ e j * aux_sym_4653
          j) +
            WittVector.truncate (m + 1) (τ ^ R) *
              (WittVector.truncate (m + 1) (aux_sym_1951 i j) * WittVector.truncate (m + 1) (ε' j))) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [h_step_12338 j]
          ring
      _ = WittVector.truncate (m + 1) ((h_step_6189 + η) i) := by
          rw [Pi.add_apply, map_add, hz, aux_sym_600, map_mul, ← hinv i, map_sum, Finset.sum_add_distrib,
              Finset.mul_sum]
          simp only [map_mul]
  have hG : ev K (fun _ : Fin (N + 1) => m + 1) W Q = ev K (fun _ : Fin N => m + 1) (h_step_6189 + η) P := by
    rw [h_step_49587, aux_eq_lem_16167, aux_eq_lem_16167]
    exact DFunLike.congr_fun (aux_eq_lem_8218 aux_sym_2202) P
  have hgen : ev K (fun _ : Fin (N + 1) => m + 1) W (monomial (Finsupp.single (auxDef_1356 m N) k) 1) =
      C (monomial (Finsupp.single (auxDef_1356 m N) k) 1) := by
    rw [← X_pow_eq_monomial, map_pow, map_pow, aux_lem_23598]
    congr 1
  have h_step_54096 : ev K (fun _ : Fin N => m + 1) (h_step_6189 + η) P ∈
      Ideal.map (C : auxDef_7784 K m N →+* auxDef_367 K m N)
        (Ideal.span ((fun s => monomial s (1 : K)) '' {Finsupp.single (auxDef_1356 m N) k})) := by
    have h_step_25255 : ev K (fun _ : Fin (N + 1) => m + 1) W Q ∈
        Ideal.map (C : auxDef_7784 K m N →+* auxDef_367 K m N)
          (Ideal.span ((fun s => monomial s (1 : K)) '' {Finsupp.single (auxDef_1356 m N) k})) := by
      have hQs : Q ∈ Ideal.span {(monomial (Finsupp.single (auxDef_1356 m N) k) 1 : auxDef_7784 K m N)} := by
        rw [← Set.image_singleton (f := fun s => monomial s (1 : K))]
        exact hQa
      obtain ⟨f, hf⟩ := Ideal.mem_span_singleton'.1 hQs
      rw [show Q = f * monomial (Finsupp.single (auxDef_1356 m N) k) 1 from hf.symm, map_mul, hgen]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨_, rfl, rfl⟩))
    exact hG ▸ h_step_25255
  have h_step_45609 : ∀ J, ev K (fun _ : Fin N => m + 1) h_step_6189 (D p K J P) =
      ι₀ (ev K _ (auxDef_7157 p K m N e) (ev K _ (wittMatrixRingHomDef_4 p K m N aux_sym_2554) (D p K J P))) := by
    intro J
    rw [aux_eq_lem_16167 ι₀ (auxDef_7157 p K m N e), aux_eq_lem_16167]
  have h_step_22814 : ∀ J, ev K (fun _ : Fin N => m + 1) h_step_6189 (D p K J P) * ev K _ η (monomial J 1) =
      monomial J (ev K _ (auxDef_7157 p K m N e) (ev K _ (wittMatrixRingHomDef_4 p K m N aux_sym_2554) (D p K J P)) *
        (t ^ R) ^ finsuppDef_54 p J) := by
    intro J
    rw [h_step_45609, hη, witt_lem_10, h_step_27099, ← mul_assoc, ← map_mul, C_mul_monomial,
        mul_one]
  have h_step_36023 : (ev K (fun _ : Fin N => m + 1) (h_step_6189 + η) P).coeff I =
      ev K _ (auxDef_7157 p K m N e) (ev K _ (wittMatrixRingHomDef_4 p K m N aux_sym_2554) (D p K I P)) * (t ^
          R) ^ finsuppDef_54 p I := by
    rw [aux_decl_174 h_step_6189 η P (Finset.subset_insert I _), coeff_sum]
    simp only [h_step_22814, coeff_monomial, Finset.sum_ite_eq', Finset.mem_insert_self, if_true]
  have h_step_38780 := MvPolynomial.mem_map_C_iff.1 h_step_54096 I
  rw [h_step_36023, mem_ideal_span_monomial_image] at h_step_38780
  rw [submoduleDef_93, mem_restrictSupport_iff]
  intro a ha
  have hmem : a + Finsupp.single (auxDef_1356 m N) (R * finsuppDef_54 p I) ∈
      (ev K _ (auxDef_7157 p K m N e) (ev K _ (wittMatrixRingHomDef_4 p K m N aux_sym_2554) (D p K I P)) *
        (t ^ R) ^ finsuppDef_54 p I).support := by
    rw [mem_support_iff, ← pow_mul, ht, X_pow_eq_monomial, coeff_mul_monomial, mul_one]
    exact mem_support_iff.1 ha
  obtain ⟨s, hs, hle⟩ := h_step_38780 _ hmem
  rw [Set.mem_singleton_iff] at hs
  subst hs
  have hk' : k ≤ a (auxDef_1356 m N) + R * finsuppDef_54 p I := by
    simpa using Finsupp.single_le_iff.1 hle
  have h1 : σ * (p : ℝ) ^ m ≤ k := Nat.le_ceil _
  have h2 : (k : ℝ) ≤ a (auxDef_1356 m N) + ((m : ℝ) + 1) * r₁ * (aux_sym_377 p 1 I * (p : ℝ) ^ m) := by
    have h := (Nat.cast_le (α := ℝ)).2 hk'
    rw [Nat.cast_add, Nat.cast_mul, aux_eq_lem_3742, hR] at h
    push_cast at h
    linarith
  have aux_sym_8921 : ((m : ℝ) + 1) * r₁ * aux_sym_377 p 1 I ≤ (m + 1) * (r₁ + 1) * c := by
    have h0 : (0 : ℝ) ≤ ((m : ℝ) + 1) * r₁ := by positivity
    calc ((m : ℝ) + 1) * r₁ * aux_sym_377 p 1 I ≤ ((m : ℝ) + 1) * r₁ * c := mul_le_mul_of_nonneg_left hI h0
      _ ≤ _ := by nlinarith
  change _ ≤ (a (auxDef_1356 m N) : ℝ) / (p : ℝ) ^ m
  rw [le_div_iff₀ hp]
  nlinarith [mul_le_mul_of_nonneg_right aux_sym_8921 hp.le]

end aux_sym_4781.AuxNs4098
