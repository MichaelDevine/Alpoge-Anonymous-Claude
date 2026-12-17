module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation62
import Proofs.NumberField.NumberFieldPlaceFinrankLt5

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6255.AuxNs4171
open NumberField Module Polynomial IntermediateField aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_4157 AuxNs3019.aux_sym_2892

section AuxNs6858
variable {F : Type} [Field F] [NumberField F]

def polyCoeffDef_36 (p : F[X]) (D : ℕ) (c : ℝ) : Prop :=
  p.natDegree ≤ D ∧ ∀ j, ht (p.coeff j) ≤ c

def polyCoeffDef_24 (A : F[X][X]) (aux_sym_2073 AuxStruct54 : ℕ) (c : ℝ) : Prop :=
  A.natDegree ≤ aux_sym_2073 ∧ ∀ i, polyCoeffDef_36 (A.coeff i) AuxStruct54 c

theorem le_of_poly_lem_72 {p : F[X]} {D : ℕ} {c : ℝ} (h : polyCoeffDef_36 p D c) : 0 ≤ c :=
  (aux_sym_6339 _).trans (h.2 0)

theorem sum_le_of_finset_lem_102 {ι : Type} (s : Finset ι) (g : ι → F) :
    ht (∑ i ∈ s, g i) ≤ ∑ i ∈ s, (ht (g i) + 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have h2 := Real.log_two_lt_d9
    linarith [aux_le_lem_992 (g a) (∑ i ∈ s, g i)]

theorem aux_le_lem_6262 (n : ℕ) : ht (n : F) ≤ n := by
  have h := log_lem_44 (F := F) (n : ℤ)
  rw [Int.cast_natCast] at h
  rw [h]
  have h1 : (0 : ℝ) < max |((n : ℤ) : ℝ)| 1 := lt_max_of_lt_right one_pos
  refine (Real.log_le_sub_one_of_pos h1).trans ?_
  push_cast
  rw [abs_of_nonneg (Nat.cast_nonneg n)]
  rcases le_total (n : ℝ) 1 with h2 | h2
  · rw [max_eq_right h2]; simp
  · rw [max_eq_left h2]; linarith

theorem of_poly_lem_137 {p : F[X]} {D D' : ℕ} {c c' : ℝ} (h : polyCoeffDef_36 p D c) (hD : D ≤ D')
    (hc : c ≤ c') : polyCoeffDef_36 p D' c' := by
  exact ⟨h.1.trans hD, fun j => (h.2 j).trans hc⟩

theorem poly_lem_143 {D : ℕ} {c : ℝ} (hc : 0 ≤ c) : polyCoeffDef_36 (0 : F[X]) D c := by
  exact ⟨by simp, fun j => by simp [hc]⟩

theorem aux_lem_33322 {a : F} {D : ℕ} {c : ℝ} (ha : ht a ≤ c) (hc : 0 ≤ c) :
    polyCoeffDef_36 (C a) D c := by
  refine ⟨by simp, fun j => ?_⟩
  rw [coeff_C]
  split_ifs <;> simp [ha, hc]

theorem of_poly_lem_149 {p q : F[X]} {D : ℕ} {c c' : ℝ} (hp : polyCoeffDef_36 p D c)
    (hq : polyCoeffDef_36 q D c') : polyCoeffDef_36 (p - q) D (c + c' + 1) := by
  refine ⟨(natDegree_sub_le _ _).trans (max_le hp.1 hq.1), fun j => ?_⟩
  rw [coeff_sub]
  have := log_le_lem_657 (p.coeff j) (q.coeff j)
  have h2 := Real.log_two_lt_d9
  linarith [hp.2 j, hq.2 j]

theorem of_poly_lem_155 {p : F[X]} {D : ℕ} {c : ℝ} (hp : polyCoeffDef_36 p D c) :
    polyCoeffDef_36 (-p) D c := by
  exact ⟨(natDegree_neg p).le.trans hp.1, fun j => by rw [coeff_neg, aux_sym_1665]; exact hp.2 j⟩

theorem of_poly_lem_225 {p q : F[X]} {D E : ℕ} {c c' : ℝ} (hp : polyCoeffDef_36 p D c)
    (hq : polyCoeffDef_36 q E c') : polyCoeffDef_36 (p * q) (D + E) ((E + 1) * (c + c' + 1)) := by
  classical
  have hc := le_of_poly_lem_72 hp
  have hc' := le_of_poly_lem_72 hq
  refine ⟨natDegree_mul_le.trans (add_le_add hp.1 hq.1), fun j => ?_⟩
  rw [coeff_mul]
  rw [← Finset.sum_filter_of_ne (p := fun x : ℕ × ℕ => x.2 ≤ E) (fun x _ hx => by
    by_contra hlt
    exact hx (by rw [coeff_eq_zero_of_natDegree_lt (hq.1.trans_lt (not_le.1 hlt)), mul_zero]))]
  refine (sum_le_of_finset_lem_102 _ _).trans ?_
  set S := (Finset.HasAntidiagonal.antidiagonal j).filter (fun x : ℕ × ℕ => x.2 ≤ E) with hS
  have hcard : S.card ≤ E + 1 := by
    have := Finset.card_le_card_of_injOn (fun x : ℕ × ℕ => x.2) (s := S)
      (t := Finset.range (E + 1))
      (fun x hx => by
        simp only [hS, Finset.coe_filter, Set.mem_ofPred_eq] at hx
        simp only [Finset.coe_range, Set.mem_Iio]
        omega)
      (fun x hx x' hx' hxx => by
        have h1 := Finset.HasAntidiagonal.mem_antidiagonal.1
          (Finset.mem_filter.1 (Finset.mem_coe.1 hx)).1
        have h2 := Finset.HasAntidiagonal.mem_antidiagonal.1
          (Finset.mem_filter.1 (Finset.mem_coe.1 hx')).1
        simp only at hxx
        ext <;> omega)
    simpa using this
  calc ∑ x ∈ S, (ht (p.coeff x.1 * q.coeff x.2) + 1)
      ≤ ∑ _x ∈ S, (c + c' + 1) :=
        Finset.sum_le_sum fun x _ => by
          linarith [aux_sym_8418 (p.coeff x.1) (q.coeff x.2), hp.2 x.1, hq.2 x.2]
    _ = (S.card : ℝ) * (c + c' + 1) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (E + 1) * (c + c' + 1) := by
        apply mul_le_mul_of_nonneg_right _ (by linarith)
        exact_mod_cast hcard

theorem poly_lem_130 {p : F[X]} {D : ℕ} {c : ℝ} (n : ℕ) (hp : polyCoeffDef_36 p D c) :
    polyCoeffDef_36 ((n : F[X]) * p) D (c + n) := by
  have hC : ((n : F[X])) = C (n : F) := (map_natCast C n).symm
  rw [hC]
  refine ⟨(natDegree_C_mul_le _ _).trans hp.1, fun j => ?_⟩
  rw [coeff_C_mul]
  linarith [aux_sym_8418 (n : F) (p.coeff j), aux_le_lem_6262 (F := F) n, hp.2 j]

theorem card_sum_mem_of_poly_lem_2 {ι : Type} (s : Finset ι) (f : ι → F[X]) {D : ℕ} {c : ℝ}
    (h : ∀ i ∈ s, polyCoeffDef_36 (f i) D c) : polyCoeffDef_36 (∑ i ∈ s, f i) D (s.card * (c + 1)) := by
  refine ⟨natDegree_sum_le_of_forall_le _ _ fun i hi => (h i hi).1, fun j => ?_⟩
  rw [finsetSum_coeff]
  refine (sum_le_of_finset_lem_102 _ _).trans ?_
  have : ∑ i ∈ s, (ht ((f i).coeff j) + 1) ≤ ∑ _i ∈ s, (c + 1) :=
    Finset.sum_le_sum fun i hi => by linarith [(h i hi).2 j]
  rw [Finset.sum_const, nsmul_eq_mul] at this
  exact this

theorem card_prod_mem_of_poly_lem_3 {ι : Type} (s : Finset ι) (f : ι → F[X]) {D : ℕ} {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ i ∈ s, polyCoeffDef_36 (f i) D c) :
    polyCoeffDef_36 (∏ i ∈ s, f i) (s.card * D) ((2 * D + 4) ^ s.card * (c + 1)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.card_empty, zero_mul, pow_zero, one_mul]
    refine ⟨by simp, fun j => ?_⟩
    rw [coeff_one]
    split_ifs <;> simp <;> linarith
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, mul_comm, Finset.card_insert_of_notMem ha]
    have h1 := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have h2 := of_poly_lem_225 h1 (h a (Finset.mem_insert_self a s))
    refine of_poly_lem_137 h2 (by rw [add_mul, one_mul]) ?_
    have hX : (1 : ℝ) ≤ (2 * D + 4) ^ s.card := one_le_pow₀ (by linarith)
    rw [pow_succ]
    have hD : (0 : ℝ) ≤ D := Nat.cast_nonneg D
    nlinarith [mul_nonneg (mul_nonneg hD (sub_nonneg.2 hX)) (by linarith : (0 : ℝ) ≤ c + 1),
      mul_nonneg (sub_nonneg.2 hX) (by linarith : (0 : ℝ) ≤ c + 1)]

theorem det_of_poly_matrix_lem_2 {k : ℕ} (M : Matrix (Fin k) (Fin k) F[X]) {D : ℕ} {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ i j, polyCoeffDef_36 (M i j) D c) :
    polyCoeffDef_36 M.det (k * D) (k.factorial * ((2 * D + 4) ^ k * (c + 1) + 1)) := by
  rw [Matrix.det_apply]
  have hcard : ((Finset.univ : Finset (Equiv.Perm (Fin k))).card : ℝ) = k.factorial := by
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [← hcard]
  refine card_sum_mem_of_poly_lem_2 _ _ fun σ _ => ?_
  have hp : polyCoeffDef_36 (∏ i, M (σ i) i) (k * D) ((2 * D + 4) ^ k * (c + 1)) := by
    have := card_prod_mem_of_poly_lem_3 (Finset.univ : Finset (Fin k)) (fun i => M (σ i) i) hc
      (fun i _ => h (σ i) i)
    simpa [Finset.card_univ, Fintype.card_fin] using this
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
  · rw [hs, one_smul]; exact hp
  · rw [hs, Units.neg_smul, one_smul]; exact of_poly_lem_155 hp

theorem matrix_of_poly_lem_6 {k : ℕ} (M : Matrix (Fin k) (Fin k) F[X]) {D : ℕ} {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ i j, polyCoeffDef_36 (M i j) D c) (i j : Fin k) :
    polyCoeffDef_36 (M.adjugate i j) (k * D) (k.factorial * ((2 * D + 4) ^ k * (c + 1) + 1)) := by
  rw [Matrix.adjugate_apply]
  refine det_of_poly_matrix_lem_2 _ hc fun a b => ?_
  rw [Matrix.updateRow_apply]
  split_ifs
  · rcases eq_or_ne b i with hb | hb
    · subst hb
      rw [Pi.single_eq_same, ← C_1]
      exact aux_lem_33322 (by simpa using hc) hc
    · rw [Pi.single_eq_of_ne hb]
      exact poly_lem_143 hc
  · exact h a b

theorem of_poly_lem_174 {A B : F[X][X]} {aux_sym_2073 AuxStruct54 aux_sym_9597 aux_sym_9612 : ℕ} {c c' : ℝ} (hA : polyCoeffDef_24 A aux_sym_2073 AuxStruct54 c)
    (hB : polyCoeffDef_24 B aux_sym_9597 aux_sym_9612 c') :
    polyCoeffDef_24 (A * B) (aux_sym_2073 + aux_sym_9597) (AuxStruct54 + aux_sym_9612) ((aux_sym_2073 + aux_sym_9597 + 1) * ((aux_sym_9612 + 1) * (c + c' + 1) + 1)) := by
  have hc := le_of_poly_lem_72 (hA.2 0)
  have hc' := le_of_poly_lem_72 (hB.2 0)
  have aux_sym_8921 : (A * B).natDegree ≤ aux_sym_2073 + aux_sym_9597 :=
    natDegree_mul_le.trans (add_le_add hA.1 hB.1)
  refine ⟨aux_sym_8921, fun i => ?_⟩
  have hx : 0 ≤ (aux_sym_9612 + 1 : ℝ) * (c + c' + 1) := by positivity
  rcases le_or_gt i (aux_sym_2073 + aux_sym_9597) with hi | hi
  · rw [coeff_mul]
    refine of_poly_lem_137 (card_sum_mem_of_poly_lem_2 _ _ fun (x : ℕ × ℕ) _ => of_poly_lem_225 (hA.2 x.1) (hB.2 x.2))
      le_rfl ?_
    rw [Finset.Nat.card_antidiagonal]
    have : ((i + 1 : ℕ) : ℝ) ≤ (aux_sym_2073 + aux_sym_9597 + 1 : ℝ) := by exact_mod_cast Nat.succ_le_succ hi
    push_cast at this ⊢
    exact mul_le_mul_of_nonneg_right this (by positivity)
  · rw [coeff_eq_zero_of_natDegree_lt (aux_sym_8921.trans_lt hi)]
    exact poly_lem_143 (by positivity)

theorem of_poly_lem_274 {p : F[X]} {A : F[X][X]} {D aux_sym_2073 AuxStruct54 : ℕ} {c c' : ℝ}
    (hp : polyCoeffDef_36 p D c) (hA : polyCoeffDef_24 A aux_sym_2073 AuxStruct54 c') :
    polyCoeffDef_24 (C p * A) aux_sym_2073 (D + AuxStruct54) ((AuxStruct54 + 1) * (c + c' + 1)) :=
  ⟨(natDegree_C_mul_le p A).trans hA.1, fun i => by
    rw [coeff_C_mul]; exact of_poly_lem_225 hp (hA.2 i)⟩

theorem card_sum_mem_of_poly_lem {ι : Type} (s : Finset ι) (f : ι → F[X][X]) {aux_sym_2073 AuxStruct54 : ℕ} {c : ℝ}
    (h : ∀ i ∈ s, polyCoeffDef_24 (f i) aux_sym_2073 AuxStruct54 c) :
    polyCoeffDef_24 (∑ i ∈ s, f i) aux_sym_2073 AuxStruct54 (s.card * (c + 1)) :=
  ⟨natDegree_sum_le_of_forall_le _ _ fun i hi => (h i hi).1, fun j => by
    rw [finsetSum_coeff]; exact card_sum_mem_of_poly_lem_2 s _ fun i hi => (h i hi).2 j⟩

end AuxNs6858

section Trace
variable {F : Type} [Field F]

def aux_sym_8915 (P A : F[X][X]) : F[X] :=
  ∑ i ∈ Finset.range P.natDegree, ((X ^ i * A) %ₘ P).coeff i

theorem aeval_eq_of_poly_lem_9 {K : Type} [Field K] [Algebra F K] (t : K) (r : F[X]) :
    ((aeval (AdjoinSimple.gen F t) r : F⟮t⟯) : K) = aeval t r := by
  have h := aeval_algHom_apply (F⟮t⟯).val (AdjoinSimple.gen F t) r
  simp only [IntermediateField.coe_val, AdjoinSimple.coe_gen] at h
  exact h.symm

theorem poly_trace_lem_2 {K : Type} [Field K] [Algebra F K] {P : F[X][X]} {t y : K}
    (hM : AuxNs6188 P t y) (hm : P.Monic) (A : F[X][X]) :
    ((Algebra.trace F⟮t⟯ K
      (A.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y) : F⟮t⟯) : K) =
      aeval t (aux_sym_8915 P A) := by
  classical
  set φ : F[X] →+* K := (aeval t : F[X] →ₐ[F] K).toRingHom
  set ψ : F[X] → F⟮t⟯ := fun r => aeval (AdjoinSimple.gen F t) r
  have hψφ : ∀ r, ((ψ r : F⟮t⟯) : K) = φ r := fun r => aeval_eq_of_poly_lem_9 t r
  have hE : F⟮t⟯⟮y⟯ = ⊤ := by
    rw [← IntermediateField.restrictScalars_eq_top_iff (K := F),
      IntermediateField.adjoin_simple_adjoin_simple]
    exact hM.adjoin_eq
  have hn : 0 < finrank F⟮t⟯ K := hM.natDegree_eq ▸ hM.natDegree_pos
  have : FiniteDimensional F⟮t⟯ K := Module.finite_of_finrank_pos hn
  have hy : IsIntegral F⟮t⟯ y := Algebra.IsIntegral.isIntegral y
  set pb := PowerBasis.ofAdjoinSimpleEqTop hy hE
  have hdim : pb.dim = P.natDegree := by rw [hM.natDegree_eq, pb.finrank]
  have hgen : pb.gen = y := PowerBasis.ofAdjoinSimpleEqTop_gen hy hE
  have h_step_24246 : ∀ (R : F[X][X]), R.natDegree < P.natDegree → ∀ i : Fin pb.dim,
      pb.basis.repr (R.eval₂ φ y) i = ψ (R.coeff i) := by
    intro R hR i
    have hsum : R.eval₂ φ y = ∑ j : Fin pb.dim, ψ (R.coeff j) • pb.basis j := by
      rw [eval₂_eq_sum_range' φ (hdim ▸ hR), ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [PowerBasis.coe_basis, hgen, Algebra.smul_def]
      change φ _ * y ^ (j : ℕ) = algebraMap F⟮t⟯ K (ψ _) * y ^ (j : ℕ)
      rw [← hψφ]
      rfl
    rw [hsum, pb.basis.repr_sum_self]
  have aux_sym_5102 : P.eval₂ φ y = 0 := hM.root
  have hP1 : P ≠ 1 := by
    rintro rfl
    simpa using hM.natDegree_pos
  have hmul : ∀ i : ℕ, A.eval₂ φ y * y ^ i = ((X ^ i * A) %ₘ P).eval₂ φ y := by
    intro i
    have h := modByMonic_add_div (X ^ i * A) P
    conv_lhs => rw [← eval₂_X_pow (f := φ) (x := y) (n := i), mul_comm, ← eval₂_mul, ← h]
    rw [eval₂_add, eval₂_mul, aux_sym_5102, zero_mul, add_zero]
  rw [Algebra.trace_eq_matrix_trace pb.basis, Matrix.trace]
  simp only [Matrix.diag, Algebra.leftMulMatrix_eq_repr_mul]
  have h_step_12338 : ∀ i : Fin pb.dim, pb.basis.repr (A.eval₂ φ y * pb.basis i) i =
      ψ (((X ^ (i : ℕ) * A) %ₘ P).coeff i) := by
    intro i
    rw [PowerBasis.coe_basis, hgen]
    simp only
    rw [hmul, h_step_24246 _ (natDegree_modByMonic_lt _ hm hP1)]
  simp only [h_step_12338]
  rw [aux_sym_8915, map_sum, IntermediateField.coe_sum, ← hdim,
    ← Fin.sum_univ_eq_sum_range (fun i => aeval t (((X ^ i * A) %ₘ P).coeff i))]
  exact Finset.sum_congr rfl fun i _ => hψφ _

end Trace

section h_step_3088
variable {F : Type} [Field F] [NumberField F]

theorem poly_coeff_eq_lem_11 {R : Type} [CommRing R] [Nontrivial R] {P : R[X]} (hm : P.Monic)
    (hn : 0 < P.natDegree) (m : ℕ) :
    X ^ (m + 1) %ₘ P = X * (X ^ m %ₘ P) - C ((X ^ m %ₘ P).coeff (P.natDegree - 1)) * P := by
  have aux_sym_8921 : (X ^ m %ₘ P).degree < P.natDegree := by
    rw [← degree_eq_natDegree hm.ne_zero]; exact degree_modByMonic_lt _ hm
  have hlt : (X * (X ^ m %ₘ P) - C ((X ^ m %ₘ P).coeff (P.natDegree - 1)) * P).degree <
      P.degree := by
    rw [degree_eq_natDegree hm.ne_zero, degree_lt_iff_coeff_zero]
    intro k hk
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [coeff_sub, coeff_X_mul, coeff_C_mul]
    rcases (Nat.le_of_lt_succ (Nat.lt_succ_of_le hk)).eq_or_lt with h | h
    · have hk' : k = P.natDegree - 1 := by omega
      rw [← h, hm.coeff_natDegree, hk', mul_one, sub_self]
    · rw [coeff_eq_zero_of_natDegree_lt h, coeff_eq_zero_of_degree_lt
        (aux_sym_8921.trans_le (by exact_mod_cast (by omega : P.natDegree ≤ k))), mul_zero, sub_zero]
  have aux_sym_2075 := modByMonic_add_div (X ^ m) P
  rw [modByMonic_eq_of_dvd_sub hm (p₂ := X * (X ^ m %ₘ P) -
    C ((X ^ m %ₘ P).coeff (P.natDegree - 1)) * P), (modByMonic_eq_self_iff hm).2 hlt]
  exact ⟨X * (X ^ m /ₘ P) + C ((X ^ m %ₘ P).coeff (P.natDegree - 1)),
    by linear_combination (-X) * aux_sym_2075⟩

theorem coeff_of_poly_lem_10 {P : F[X][X]} {g : ℕ} {H : ℝ} (hm : P.Monic) (hn : 0 < P.natDegree)
    (aux_sym_8921 : auxDef_682 P g) (hH : ∀ i j, ht ((P.coeff i).coeff j) ≤ H) (h_step_8519 : 0 ≤ H)
    (m i : ℕ) :
    polyCoeffDef_36 ((X ^ m %ₘ P).coeff i) (m * g) ((2 * g + 6) ^ m * (1 + H)) := by
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have hpos : ∀ k : ℕ, (0 : ℝ) ≤ (2 * g + 6) ^ k * (1 + H) := fun k =>
    mul_nonneg (pow_nonneg (by linarith) k) (by linarith)
  induction m generalizing i with
  | zero =>
    have h1 : (X ^ 0 : F[X][X]) %ₘ P = 1 := by
      rw [pow_zero, modByMonic_eq_self_iff hm, degree_one, degree_eq_natDegree hm.ne_zero]
      exact_mod_cast hn
    rw [h1, coeff_one]
    split_ifs
    · have h := aux_lem_33322 (F := F) (a := 1) (D := 0 * g) (c := (2 * g + 6) ^ 0 * (1 + H))
        (by rw [aux_sym_7452]; exact hpos 0) (hpos 0)
      rwa [C_1] at h
    · exact poly_lem_143 (hpos 0)
  | succ m ih =>
    rw [poly_coeff_eq_lem_11 hm hn m, coeff_sub, coeff_C_mul]
    have hc := ih (P.natDegree - 1)
    have hPi : polyCoeffDef_36 (P.coeff i) g H := ⟨aux_sym_8921.2 i, hH i⟩
    have aux_sym_8200 := of_poly_lem_225 hc hPi
    have hb : (1 : ℝ) ≤ (2 * g + 6) ^ m := one_le_pow₀ (by linarith)
    have hX : polyCoeffDef_36 ((X * (X ^ m %ₘ P)).coeff i) (m * g) ((2 * g + 6) ^ m * (1 + H)) := by
      cases i with
      | zero => rw [coeff_X_mul_zero]; exact poly_lem_143 (hpos m)
      | succ i => rw [coeff_X_mul]; exact ih i
    have aux_sym_6613 : m * g ≤ (m + 1) * g := Nat.mul_le_mul_right _ (Nat.le_succ m)
    have h_step_45622 : m * g + g ≤ (m + 1) * g := by rw [add_mul, one_mul]
    have hs := of_poly_lem_149 (of_poly_lem_137 hX aux_sym_6613 le_rfl) (of_poly_lem_137 aux_sym_8200 h_step_45622 le_rfl)
    refine of_poly_lem_137 hs le_rfl ?_
    set X' := (2 * (g : ℝ) + 6) ^ m * (1 + H) with hX'
    have hu : 1 + H ≤ X' := by nlinarith
    have h1 : (1 : ℝ) ≤ X' := by linarith
    rw [pow_succ, mul_comm ((2 * (g : ℝ) + 6) ^ m) _, mul_assoc, ← hX']
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ g + 1)
      (by linarith : (0 : ℝ) ≤ X' - (1 + H))]

theorem finset_coeff_mem_of_poly_lem {R : Type} [CommRing R] {P A : R[X]} {aux_sym_2073 : ℕ}
    (hA : A.natDegree ≤ aux_sym_2073) (i k : ℕ) :
    ((X ^ i * A) %ₘ P).coeff k =
      ∑ j ∈ Finset.range (aux_sym_2073 + 1), A.coeff j * (X ^ (i + j) %ₘ P).coeff k := by
  have hsum : X ^ i * A = ∑ j ∈ Finset.range (aux_sym_2073 + 1), A.coeff j • X ^ (i + j) := by
    conv_lhs => rw [A.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hA)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_eq_C_mul, pow_add]; ring
  rw [hsum, ← modByMonicHom_apply, map_sum, finsetSum_coeff]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, modByMonicHom_apply, coeff_smul, smul_eq_mul]

theorem poly_of_coeff_lem_3 {P A : F[X][X]} {g aux_sym_2073 AuxStruct54 : ℕ} {H c : ℝ} (hm : P.Monic)
    (hn : 0 < P.natDegree) (aux_sym_8921 : auxDef_682 P g) (hH : ∀ i j, ht ((P.coeff i).coeff j) ≤ H)
    (h_step_8519 : 0 ≤ H) (hA : polyCoeffDef_24 A aux_sym_2073 AuxStruct54 c) :
    polyCoeffDef_36 (aux_sym_8915 P A) (AuxStruct54 + (P.natDegree + aux_sym_2073) * g)
      ((P.natDegree + 1) * (aux_sym_2073 + 2) * ((P.natDegree + aux_sym_2073) * g + 2) *
        (2 * g + 6) ^ (P.natDegree + aux_sym_2073) * (c + H + 2)) := by
  have hc : 0 ≤ c := le_of_poly_lem_72 (hA.2 0)
  set n := P.natDegree with hn'
  set b : ℝ := (2 * g + 6) ^ (n + aux_sym_2073) with hb'
  have hb : 1 ≤ b := one_le_pow₀ (by linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)])
  have h_step_1963 : ∀ i ∈ Finset.range n, ∀ j ∈ Finset.range (aux_sym_2073 + 1),
      polyCoeffDef_36 ((X ^ (i + j) %ₘ P).coeff i) ((n + aux_sym_2073) * g) (b * (1 + H)) := by
    intro i hi j hj
    rw [Finset.mem_range] at hi hj
    refine of_poly_lem_137 (coeff_of_poly_lem_10 hm hn aux_sym_8921 hH h_step_8519 (i + j) i)
      (Nat.mul_le_mul_right _ (by omega)) ?_
    have hg : (1 : ℝ) ≤ 2 * g + 6 := by linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hg (by omega)) (by linarith)
  have hinner : ∀ i ∈ Finset.range n, polyCoeffDef_36 (((X ^ i * A) %ₘ P).coeff i) (AuxStruct54 + (n + aux_sym_2073) * g)
      ((aux_sym_2073 + 1) * ((((n + aux_sym_2073) * g : ℕ) + 1) * (c + b * (1 + H) + 1) + 1)) := by
    intro i hi
    rw [finset_coeff_mem_of_poly_lem hA.1]
    have h := card_sum_mem_of_poly_lem_2 (Finset.range (aux_sym_2073 + 1)) _
      (fun j hj => of_poly_lem_225 (hA.2 j) (h_step_1963 i hi j hj))
    rwa [Finset.card_range, Nat.cast_add, Nat.cast_one] at h
  have h_step_25190 := card_sum_mem_of_poly_lem_2 (Finset.range n) _ hinner
  rw [Finset.card_range] at h_step_25190
  unfold aux_sym_8915
  refine of_poly_lem_137 h_step_25190 le_rfl ?_
  push_cast
  set Q : ℝ := ((n : ℝ) + aux_sym_2073) * g with hQ
  have h_step_17208 : 0 ≤ Q := by positivity
  set Z : ℝ := (Q + 2) * b * (c + H + 2) with aux_sym_5944
  have h1 : c + b * (1 + H) + 1 ≤ b * (c + H + 2) := by nlinarith
  have h2 : 1 ≤ b * (c + H + 2) := by nlinarith
  have hT : (Q + 1) * (c + b * (1 + H) + 1) + 1 ≤ Z := by
    rw [aux_sym_5944, mul_assoc]; nlinarith
  have aux_sym_1266 : 1 ≤ Z := by
    have : 2 ≤ Q + 2 := by linarith
    rw [aux_sym_5944, mul_assoc]; nlinarith
  have hS : ((aux_sym_2073 : ℝ) + 1) * ((Q + 1) * (c + b * (1 + H) + 1) + 1) + 1 ≤ (aux_sym_2073 + 2) * Z := by
    nlinarith [(Nat.cast_nonneg aux_sym_2073 : (0 : ℝ) ≤ aux_sym_2073)]
  have aux_sym_1930 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  calc (n : ℝ) * (((aux_sym_2073 : ℝ) + 1) * ((Q + 1) * (c + b * (1 + H) + 1) + 1) + 1)
      ≤ n * ((aux_sym_2073 + 2) * Z) := mul_le_mul_of_nonneg_left hS aux_sym_1930
    _ ≤ (n + 1) * ((aux_sym_2073 + 2) * Z) := by nlinarith [(Nat.cast_nonneg aux_sym_2073 : (0 : ℝ) ≤ aux_sym_2073)]
    _ = _ := by rw [aux_sym_5944]; ring

theorem log_sum_le_of_finset_lem_13 {ι : Type} (s : Finset ι) (f : ι → F) :
    ht (∑ i ∈ s, f i) ≤ ∑ i ∈ s, (ht (f i) + Real.log 2) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    linarith [aux_le_lem_992 (f a) (∑ i ∈ s, f i)]

omit [NumberField F] in
theorem finset_coeff_mem_of_poly_lem_3 (D Q : F[X]) (j : ℕ) :
    (D * Q).coeff (j + D.natTrailingDegree) =
      ∑ i ∈ Finset.range (j + 1), D.coeff (D.natTrailingDegree + i) * Q.coeff (j - i) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have h : (j + D.natTrailingDegree).succ = D.natTrailingDegree + (j + 1) := by omega
  rw [h, Finset.sum_range_add]
  have h0 : ∑ k ∈ Finset.range D.natTrailingDegree,
      D.coeff k * Q.coeff (j + D.natTrailingDegree - k) = 0 :=
    Finset.sum_eq_zero fun k hk => by
      rw [coeff_eq_zero_of_lt_natTrailingDegree (Finset.mem_range.mp hk), zero_mul]
  rw [h0, zero_add]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 2
  omega

theorem finset_sum_eq_lem_121 (j : ℕ) :
    ∑ i ∈ Finset.range j, (2 : ℝ) ^ (j - (i + 1)) = 2 ^ j - 1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ']
    have h : ∀ i ∈ Finset.range j, (2 : ℝ) ^ (j + 1 - (i + 1 + 1)) = 2 ^ (j - (i + 1)) := by
      intro i _
      congr 1
      omega
    rw [Finset.sum_congr rfl h, ih, show j + 1 - (0 + 1) = j by omega, pow_succ]
    ring

theorem of_poly_coeff_lem_19 {D N Q : F[X]} {e : ℕ} {c c' : ℝ} (hD0 : D ≠ 0)
    (hD : ∀ j, ht (D.coeff j) ≤ c) (hN : ∀ j, ht (N.coeff j) ≤ c') (hQ : Q.natDegree ≤ e)
    (h_step_36950 : D * Q = N) : polyCoeffDef_36 Q e (2 ^ e * (c' + (e + 1) * (c + 1) + 1)) := by
  set v := D.natTrailingDegree with aux_sym_6589
  have hd : D.coeff v ≠ 0 := mt trailingCoeff_eq_zero.mp hD0
  have hc : 0 ≤ c := (aux_sym_6339 _).trans (hD 0)
  have hc' : 0 ≤ c' := (aux_sym_6339 _).trans (hN 0)
  set K := c' + (e + 1) * (c + 1) + 1 with hK
  have hK0 : 0 ≤ K := by positivity
  have h_step_46413 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have aux_sym_5417 : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    norm_num at this
    linarith
  have key : ∀ j, j ≤ e → ht (Q.coeff j) ≤ 2 ^ j * K := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
    intro hj
    have aux_sym_8526 := finset_coeff_mem_of_poly_lem_3 D Q j
    rw [h_step_36950, Finset.sum_range_succ', Nat.add_zero, Nat.sub_zero] at aux_sym_8526
    set S := ∑ i ∈ Finset.range j, D.coeff (v + (i + 1)) * Q.coeff (j - (i + 1)) with hS
    have h_step_49126 : Q.coeff j = (N.coeff (j + v) - S) / D.coeff v := by
      rw [eq_div_iff hd, aux_sym_8526]
      ring
    have h_step_49971 : ht S ≤ ∑ i ∈ Finset.range j, (c + 2 ^ (j - (i + 1)) * K + Real.log 2) := by
      refine (log_sum_le_of_finset_lem_13 _ _).trans (Finset.sum_le_sum fun i hi => ?_)
      have hi' := Finset.mem_range.mp hi
      have h1 := aux_sym_8418 (D.coeff (v + (i + 1))) (Q.coeff (j - (i + 1)))
      have h2 := ih (j - (i + 1)) (by omega) (by omega)
      linarith [hD (v + (i + 1))]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, finset_sum_eq_lem_121,
      Finset.sum_const, Finset.sum_const, Finset.card_range, nsmul_eq_mul, nsmul_eq_mul] at h_step_49971
    have h1 := aux_le_lem_9477 (N.coeff (j + v) - S) (D.coeff v)
    have h2 := log_le_lem_657 (N.coeff (j + v)) S
    have h_step_48618 : (j : ℝ) + 1 ≤ e + 1 := by exact_mod_cast (by omega : j + 1 ≤ e + 1)
    have aux_sym_8200 : ((j : ℝ) + 1) * (c + Real.log 2) ≤ (e + 1) * (c + 1) :=
      mul_le_mul h_step_48618 (by linarith) (by positivity) (by positivity)
    rw [h_step_49126]
    nlinarith [hN (j + v), hD v]
  refine ⟨hQ, fun j => ?_⟩
  by_cases hj : j ≤ e
  · exact (key j hj).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hj) hK0)
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), aux_sym_2091]
    positivity

end h_step_3088

end AuxNs3019.AuxNs6255.AuxNs4171
