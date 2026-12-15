module
public import Proofs.ArtinGalois.CurvesDefsSubmoduleCoeffWitt
import Proofs.WittSubspace.CorollariesFinrankLt70

@[expose] public section

noncomputable section
namespace Corollaries.Curves.ArtinGaloisNs1906
open NumberField Module Polynomial IntermediateField Arithmetic2.V Arithmetic2.V.EffectiveForm AbcStatement Corollaries.CoreArithmeticNs1128

section ConvexMeasureNs2232
variable {F : Type} [Field F] [NumberField F]

def IsCoeffNatDegLePred8 (p : F[X]) (D : ℕ) (c : ℝ) : Prop :=
  p.natDegree ≤ D ∧ ∀ j, ht (p.coeff j) ≤ c

def IsCoeffNatDegLePred4 (A : F[X][X]) (CoreArithmeticNs834 PolynomialRingsNs280 : ℕ) (c : ℝ) : Prop :=
  A.natDegree ≤ CoreArithmeticNs834 ∧ ∀ i, IsCoeffNatDegLePred8 (A.coeff i) PolynomialRingsNs280 c

theorem sum_le_lem_812 {p : F[X]} {D : ℕ} {c : ℝ} (h : IsCoeffNatDegLePred8 p D c) : 0 ≤ c :=
  (log_height_le_lem_88 _).trans (h.2 0)

theorem sum_le_lem_1254 {ι : Type} (s : Finset ι) (g : ι → F) :
    ht (∑ i ∈ s, g i) ≤ ∑ i ∈ s, (ht (g i) + 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have h2 := Real.log_two_lt_d9
    linarith [log_le_lem_156 (g a) (∑ i ∈ s, g i)]

theorem combinatorics_graph_le_lem_1860 (n : ℕ) : ht (n : F) ≤ n := by
  have h := log_abs_le_lem_132 (F := F) (n : ℤ)
  rw [Int.cast_natCast] at h
  rw [h]
  have h1 : (0 : ℝ) < max |((n : ℤ) : ℝ)| 1 := lt_max_of_lt_right one_pos
  refine (Real.log_le_sub_one_of_pos h1).trans ?_
  push_cast
  rw [abs_of_nonneg (Nat.cast_nonneg n)]
  rcases le_total (n : ℝ) 1 with h2 | h2
  · rw [max_eq_right h2]; simp
  · rw [max_eq_left h2]; linarith

theorem combinatorics_graph_prop_lem_686 {p : F[X]} {D D' : ℕ} {c c' : ℝ} (h : IsCoeffNatDegLePred8 p D c) (hD : D ≤ D')
    (hc : c ≤ c') : IsCoeffNatDegLePred8 p D' c' := by
  exact ⟨h.1.trans hD, fun j => (h.2 j).trans hc⟩

theorem combinatorics_graph_le_lem_2644 {D : ℕ} {c : ℝ} (hc : 0 ≤ c) : IsCoeffNatDegLePred8 (0 : F[X]) D c := by
  exact ⟨by simp, fun j => by simp [hc]⟩

theorem combinatorics_graph_prop_lem_1650 {a : F} {D : ℕ} {c : ℝ} (ha : ht a ≤ c) (hc : 0 ≤ c) :
    IsCoeffNatDegLePred8 (C a) D c := by
  refine ⟨by simp, fun j => ?_⟩
  rw [coeff_C]
  split_ifs <;> simp [ha, hc]

theorem combinatorics_graph_prop_lem_740 {p q : F[X]} {D : ℕ} {c c' : ℝ} (hp : IsCoeffNatDegLePred8 p D c)
    (hq : IsCoeffNatDegLePred8 q D c') : IsCoeffNatDegLePred8 (p - q) D (c + c' + 1) := by
  refine ⟨(natDegree_sub_le _ _).trans (max_le hp.1 hq.1), fun j => ?_⟩
  rw [coeff_sub]
  have := abelian_heights_le_lem_870 (p.coeff j) (q.coeff j)
  have h2 := Real.log_two_lt_d9
  linarith [hp.2 j, hq.2 j]

theorem combinatorics_graph_prop_lem_796 {p : F[X]} {D : ℕ} {c : ℝ} (hp : IsCoeffNatDegLePred8 p D c) :
    IsCoeffNatDegLePred8 (-p) D c := by
  exact ⟨(natDegree_neg p).le.trans hp.1, fun j => by rw [coeff_neg, log_height_le_lem_20]; exact hp.2 j⟩

theorem combinatorics_graph_prop_lem_1226 {p q : F[X]} {D E : ℕ} {c c' : ℝ} (hp : IsCoeffNatDegLePred8 p D c)
    (hq : IsCoeffNatDegLePred8 q E c') : IsCoeffNatDegLePred8 (p * q) (D + E) ((E + 1) * (c + c' + 1)) := by
  classical
  have hc := sum_le_lem_812 hp
  have hc' := sum_le_lem_812 hq
  refine ⟨natDegree_mul_le.trans (add_le_add hp.1 hq.1), fun j => ?_⟩
  rw [coeff_mul]
  rw [← Finset.sum_filter_of_ne (p := fun x : ℕ × ℕ => x.2 ≤ E) (fun x _ hx => by
    by_contra hlt
    exact hx (by rw [coeff_eq_zero_of_natDegree_lt (hq.1.trans_lt (not_le.1 hlt)), mul_zero]))]
  refine (sum_le_lem_1254 _ _).trans ?_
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
          linarith [log_height_le_lem_132 (p.coeff x.1) (q.coeff x.2), hp.2 x.1, hq.2 x.2]
    _ = (S.card : ℝ) * (c + c' + 1) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (E + 1) * (c + c' + 1) := by
        apply mul_le_mul_of_nonneg_right _ (by linarith)
        exact_mod_cast hcard

theorem combinatorics_graph_prop_lem_1180 {p : F[X]} {D : ℕ} {c : ℝ} (n : ℕ) (hp : IsCoeffNatDegLePred8 p D c) :
    IsCoeffNatDegLePred8 ((n : F[X]) * p) D (c + n) := by
  have hC : ((n : F[X])) = C (n : F) := (map_natCast C n).symm
  rw [hC]
  refine ⟨(natDegree_C_mul_le _ _).trans hp.1, fun j => ?_⟩
  rw [coeff_C_mul]
  linarith [log_height_le_lem_132 (n : F) (p.coeff j), combinatorics_graph_le_lem_1860 (F := F) n, hp.2 j]

theorem card_sum_mem_lem_32 {ι : Type} (s : Finset ι) (f : ι → F[X]) {D : ℕ} {c : ℝ}
    (h : ∀ i ∈ s, IsCoeffNatDegLePred8 (f i) D c) : IsCoeffNatDegLePred8 (∑ i ∈ s, f i) D (s.card * (c + 1)) := by
  refine ⟨natDegree_sum_le_of_forall_le _ _ fun i hi => (h i hi).1, fun j => ?_⟩
  rw [finsetSum_coeff]
  refine (sum_le_lem_1254 _ _).trans ?_
  have : ∑ i ∈ s, (ht ((f i).coeff j) + 1) ≤ ∑ _i ∈ s, (c + 1) :=
    Finset.sum_le_sum fun i hi => by linarith [(h i hi).2 j]
  rw [Finset.sum_const, nsmul_eq_mul] at this
  exact this

theorem card_prod_mem_lem_18 {ι : Type} (s : Finset ι) (f : ι → F[X]) {D : ℕ} {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ i ∈ s, IsCoeffNatDegLePred8 (f i) D c) :
    IsCoeffNatDegLePred8 (∏ i ∈ s, f i) (s.card * D) ((2 * D + 4) ^ s.card * (c + 1)) := by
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
    have h2 := combinatorics_graph_prop_lem_1226 h1 (h a (Finset.mem_insert_self a s))
    refine combinatorics_graph_prop_lem_686 h2 (by rw [add_mul, one_mul]) ?_
    have hX : (1 : ℝ) ≤ (2 * D + 4) ^ s.card := one_le_pow₀ (by linarith)
    rw [pow_succ]
    have hD : (0 : ℝ) ≤ D := Nat.cast_nonneg D
    nlinarith [mul_nonneg (mul_nonneg hD (sub_nonneg.2 hX)) (by linarith : (0 : ℝ) ≤ c + 1),
      mul_nonneg (sub_nonneg.2 hX) (by linarith : (0 : ℝ) ≤ c + 1)]

theorem det_prop_of_matrix_lem_36 {k : ℕ} (M : Matrix (Fin k) (Fin k) F[X]) {D : ℕ} {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ i j, IsCoeffNatDegLePred8 (M i j) D c) :
    IsCoeffNatDegLePred8 M.det (k * D) (k.factorial * ((2 * D + 4) ^ k * (c + 1) + 1)) := by
  rw [Matrix.det_apply]
  have hcard : ((Finset.univ : Finset (Equiv.Perm (Fin k))).card : ℝ) = k.factorial := by
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [← hcard]
  refine card_sum_mem_lem_32 _ _ fun σ _ => ?_
  have hp : IsCoeffNatDegLePred8 (∏ i, M (σ i) i) (k * D) ((2 * D + 4) ^ k * (c + 1)) := by
    have := card_prod_mem_lem_18 (Finset.univ : Finset (Fin k)) (fun i => M (σ i) i) hc
      (fun i _ => h (σ i) i)
    simpa [Finset.card_univ, Fintype.card_fin] using this
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
  · rw [hs, one_smul]; exact hp
  · rw [hs, Units.neg_smul, one_smul]; exact combinatorics_graph_prop_lem_796 hp

theorem combinatorics_graph_prop_of_matrix_lem_22 {k : ℕ} (M : Matrix (Fin k) (Fin k) F[X]) {D : ℕ} {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ i j, IsCoeffNatDegLePred8 (M i j) D c) (i j : Fin k) :
    IsCoeffNatDegLePred8 (M.adjugate i j) (k * D) (k.factorial * ((2 * D + 4) ^ k * (c + 1) + 1)) := by
  rw [Matrix.adjugate_apply]
  refine det_prop_of_matrix_lem_36 _ hc fun a b => ?_
  rw [Matrix.updateRow_apply]
  split_ifs
  · rcases eq_or_ne b i with hb | hb
    · subst hb
      rw [Pi.single_eq_same, ← C_1]
      exact combinatorics_graph_prop_lem_1650 (by simpa using hc) hc
    · rw [Pi.single_eq_of_ne hb]
      exact combinatorics_graph_le_lem_2644 hc
  · exact h a b

theorem combinatorics_graph_prop_lem_898 {A B : F[X][X]} {CoreArithmeticNs834 PolynomialRingsNs280 IsCoreArithmeticExistsPred460 SchemesCurvesNs856 : ℕ} {c c' : ℝ} (hA : IsCoeffNatDegLePred4 A CoreArithmeticNs834 PolynomialRingsNs280 c)
    (hB : IsCoeffNatDegLePred4 B IsCoreArithmeticExistsPred460 SchemesCurvesNs856 c') :
    IsCoeffNatDegLePred4 (A * B) (CoreArithmeticNs834 + IsCoreArithmeticExistsPred460) (PolynomialRingsNs280 + SchemesCurvesNs856) ((CoreArithmeticNs834 + IsCoreArithmeticExistsPred460 + 1) * ((SchemesCurvesNs856 + 1) * (c + c' + 1) + 1)) := by
  have hc := sum_le_lem_812 (hA.2 0)
  have hc' := sum_le_lem_812 (hB.2 0)
  have IsPolyCoeffNatDegLePred6 : (A * B).natDegree ≤ CoreArithmeticNs834 + IsCoreArithmeticExistsPred460 :=
    natDegree_mul_le.trans (add_le_add hA.1 hB.1)
  refine ⟨IsPolyCoeffNatDegLePred6, fun i => ?_⟩
  have hx : 0 ≤ (SchemesCurvesNs856 + 1 : ℝ) * (c + c' + 1) := by positivity
  rcases le_or_gt i (CoreArithmeticNs834 + IsCoreArithmeticExistsPred460) with hi | hi
  · rw [coeff_mul]
    refine combinatorics_graph_prop_lem_686 (card_sum_mem_lem_32 _ _ fun (x : ℕ × ℕ) _ => combinatorics_graph_prop_lem_1226 (hA.2 x.1) (hB.2 x.2))
      le_rfl ?_
    rw [Finset.Nat.card_antidiagonal]
    have : ((i + 1 : ℕ) : ℝ) ≤ (CoreArithmeticNs834 + IsCoreArithmeticExistsPred460 + 1 : ℝ) := by exact_mod_cast Nat.succ_le_succ hi
    push_cast at this ⊢
    exact mul_le_mul_of_nonneg_right this (by positivity)
  · rw [coeff_eq_zero_of_natDegree_lt (IsPolyCoeffNatDegLePred6.trans_lt hi)]
    exact combinatorics_graph_le_lem_2644 (by positivity)

theorem combinatorics_graph_prop_lem_1534 {p : F[X]} {A : F[X][X]} {D CoreArithmeticNs834 PolynomialRingsNs280 : ℕ} {c c' : ℝ}
    (hp : IsCoeffNatDegLePred8 p D c) (hA : IsCoeffNatDegLePred4 A CoreArithmeticNs834 PolynomialRingsNs280 c') :
    IsCoeffNatDegLePred4 (C p * A) CoreArithmeticNs834 (D + PolynomialRingsNs280) ((PolynomialRingsNs280 + 1) * (c + c' + 1)) :=
  ⟨(natDegree_C_mul_le p A).trans hA.1, fun i => by
    rw [coeff_C_mul]; exact combinatorics_graph_prop_lem_1226 hp (hA.2 i)⟩

theorem card_sum_mem_lem_28 {ι : Type} (s : Finset ι) (f : ι → F[X][X]) {CoreArithmeticNs834 PolynomialRingsNs280 : ℕ} {c : ℝ}
    (h : ∀ i ∈ s, IsCoeffNatDegLePred4 (f i) CoreArithmeticNs834 PolynomialRingsNs280 c) :
    IsCoeffNatDegLePred4 (∑ i ∈ s, f i) CoreArithmeticNs834 PolynomialRingsNs280 (s.card * (c + 1)) :=
  ⟨natDegree_sum_le_of_forall_le _ _ fun i hi => (h i hi).1, fun j => by
    rw [finsetSum_coeff]; exact card_sum_mem_lem_32 s _ fun i hi => (h i hi).2 j⟩

end ConvexMeasureNs2232

section Trace
variable {F : Type} [Field F]

def coeffNatDegSumDef_16 (P A : F[X][X]) : F[X] :=
  ∑ i ∈ Finset.range P.natDegree, ((X ^ i * A) %ₘ P).coeff i

theorem combinatorics_graph_eq_lem_726 {K : Type} [Field K] [Algebra F K] (t : K) (r : F[X]) :
    ((aeval (AdjoinSimple.gen F t) r : F⟮t⟯) : K) = aeval t r := by
  have h := aeval_algHom_apply (F⟮t⟯).val (AdjoinSimple.gen F t) r
  simp only [IntermediateField.coe_val, AdjoinSimple.coe_gen] at h
  exact h.symm

theorem combinatorics_graph_eq_lem_720 {K : Type} [Field K] [Algebra F K] {P : F[X][X]} {t y : K}
    (hM : IsModel P t y) (hm : P.Monic) (A : F[X][X]) :
    ((Algebra.trace F⟮t⟯ K
      (A.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y) : F⟮t⟯) : K) =
      aeval t (coeffNatDegSumDef_16 P A) := by
  classical
  set φ : F[X] →+* K := (aeval t : F[X] →ₐ[F] K).toRingHom
  set ψ : F[X] → F⟮t⟯ := fun r => aeval (AdjoinSimple.gen F t) r
  have hψφ : ∀ r, ((ψ r : F⟮t⟯) : K) = φ r := fun r => combinatorics_graph_eq_lem_726 t r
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
  have h_step_hyp_27416 : ∀ (R : F[X][X]), R.natDegree < P.natDegree → ∀ i : Fin pb.dim,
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
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : P.eval₂ φ y = 0 := hM.root
  have hP1 : P ≠ 1 := by
    rintro rfl
    simpa using hM.natDegree_pos
  have hmul : ∀ i : ℕ, A.eval₂ φ y * y ^ i = ((X ^ i * A) %ₘ P).eval₂ φ y := by
    intro i
    have h := modByMonic_add_div (X ^ i * A) P
    conv_lhs => rw [← eval₂_X_pow (f := φ) (x := y) (n := i), mul_comm, ← eval₂_mul, ← h]
    rw [eval₂_add, eval₂_mul, witt_subspace_prop_of_mvpoly_poly_lem_138, zero_mul, add_zero]
  rw [Algebra.trace_eq_matrix_trace pb.basis, Matrix.trace]
  simp only [Matrix.diag, Algebra.leftMulMatrix_eq_repr_mul]
  have h_abs_hyp_36 : ∀ i : Fin pb.dim, pb.basis.repr (A.eval₂ φ y * pb.basis i) i =
      ψ (((X ^ (i : ℕ) * A) %ₘ P).coeff i) := by
    intro i
    rw [PowerBasis.coe_basis, hgen]
    simp only
    rw [hmul, h_step_hyp_27416 _ (natDegree_modByMonic_lt _ hm hP1)]
  simp only [h_abs_hyp_36]
  rw [coeffNatDegSumDef_16, map_sum, IntermediateField.coe_sum, ← hdim,
    ← Fin.sum_univ_eq_sum_range (fun i => aeval t (((X ^ i * A) %ₘ P).coeff i))]
  exact Finset.sum_congr rfl fun i _ => hψφ _

end Trace

section h_step_hyp_3512
variable {F : Type} [Field F] [NumberField F]

theorem coeff_nat_deg_eq_lem_20 {R : Type} [CommRing R] [Nontrivial R] {P : R[X]} (hm : P.Monic)
    (hn : 0 < P.natDegree) (m : ℕ) :
    X ^ (m + 1) %ₘ P = X * (X ^ m %ₘ P) - C ((X ^ m %ₘ P).coeff (P.natDegree - 1)) * P := by
  have IsPolyCoeffNatDegLePred6 : (X ^ m %ₘ P).degree < P.natDegree := by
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
        (IsPolyCoeffNatDegLePred6.trans_le (by exact_mod_cast (by omega : P.natDegree ≤ k))), mul_zero, sub_zero]
  have log_height_le_lem_26 := modByMonic_add_div (X ^ m) P
  rw [modByMonic_eq_of_dvd_sub hm (p₂ := X * (X ^ m %ₘ P) -
    C ((X ^ m %ₘ P).coeff (P.natDegree - 1)) * P), (modByMonic_eq_self_iff hm).2 hlt]
  exact ⟨X * (X ^ m /ₘ P) + C ((X ^ m %ₘ P).coeff (P.natDegree - 1)),
    by linear_combination (-X) * log_height_le_lem_26⟩

theorem coeff_prop_of_nat_deg_lem {P : F[X][X]} {g : ℕ} {H : ℝ} (hm : P.Monic) (hn : 0 < P.natDegree)
    (IsPolyCoeffNatDegLePred6 : DegreeLe P g) (hH : ∀ i j, ht ((P.coeff i).coeff j) ≤ H) (h_ne_zero_hyp_280 : 0 ≤ H)
    (m i : ℕ) :
    IsCoeffNatDegLePred8 ((X ^ m %ₘ P).coeff i) (m * g) ((2 * g + 6) ^ m * (1 + H)) := by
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
    · have h := combinatorics_graph_prop_lem_1650 (F := F) (a := 1) (D := 0 * g) (c := (2 * g + 6) ^ 0 * (1 + H))
        (by rw [log_height_log_eq_zero_lem_2]; exact hpos 0) (hpos 0)
      rwa [C_1] at h
    · exact combinatorics_graph_le_lem_2644 (hpos 0)
  | succ m ih =>
    rw [coeff_nat_deg_eq_lem_20 hm hn m, coeff_sub, coeff_C_mul]
    have hc := ih (P.natDegree - 1)
    have hPi : IsCoeffNatDegLePred8 (P.coeff i) g H := ⟨IsPolyCoeffNatDegLePred6.2 i, hH i⟩
    have mvpoly_poly_tot_deg_le_lem_206 := combinatorics_graph_prop_lem_1226 hc hPi
    have hb : (1 : ℝ) ≤ (2 * g + 6) ^ m := one_le_pow₀ (by linarith)
    have hX : IsCoeffNatDegLePred8 ((X * (X ^ m %ₘ P)).coeff i) (m * g) ((2 * g + 6) ^ m * (1 + H)) := by
      cases i with
      | zero => rw [coeff_X_mul_zero]; exact combinatorics_graph_le_lem_2644 (hpos m)
      | succ i => rw [coeff_X_mul]; exact ih i
    have ideal_iff_lem_88 : m * g ≤ (m + 1) * g := Nat.mul_le_mul_right _ (Nat.le_succ m)
    have h_step_hyp_51514 : m * g + g ≤ (m + 1) * g := by rw [add_mul, one_mul]
    have hs := combinatorics_graph_prop_lem_740 (combinatorics_graph_prop_lem_686 hX ideal_iff_lem_88 le_rfl) (combinatorics_graph_prop_lem_686 mvpoly_poly_tot_deg_le_lem_206 h_step_hyp_51514 le_rfl)
    refine combinatorics_graph_prop_lem_686 hs le_rfl ?_
    set X' := (2 * (g : ℝ) + 6) ^ m * (1 + H) with hX'
    have hu : 1 + H ≤ X' := by nlinarith
    have h1 : (1 : ℝ) ≤ X' := by linarith
    rw [pow_succ, mul_comm ((2 * (g : ℝ) + 6) ^ m) _, mul_assoc, ← hX']
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ g + 1)
      (by linarith : (0 : ℝ) ≤ X' - (1 + H))]

theorem coeff_sum_mem_of_nat_deg_lem {R : Type} [CommRing R] {P A : R[X]} {CoreArithmeticNs834 : ℕ}
    (hA : A.natDegree ≤ CoreArithmeticNs834) (i k : ℕ) :
    ((X ^ i * A) %ₘ P).coeff k =
      ∑ j ∈ Finset.range (CoreArithmeticNs834 + 1), A.coeff j * (X ^ (i + j) %ₘ P).coeff k := by
  have hsum : X ^ i * A = ∑ j ∈ Finset.range (CoreArithmeticNs834 + 1), A.coeff j • X ^ (i + j) := by
    conv_lhs => rw [A.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hA)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_eq_C_mul, pow_add]; ring
  rw [hsum, ← modByMonicHom_apply, map_sum, finsetSum_coeff]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, modByMonicHom_apply, coeff_smul, smul_eq_mul]

theorem nat_deg_prop_of_coeff_lem_6 {P A : F[X][X]} {g CoreArithmeticNs834 PolynomialRingsNs280 : ℕ} {H c : ℝ} (hm : P.Monic)
    (hn : 0 < P.natDegree) (IsPolyCoeffNatDegLePred6 : DegreeLe P g) (hH : ∀ i j, ht ((P.coeff i).coeff j) ≤ H)
    (h_ne_zero_hyp_280 : 0 ≤ H) (hA : IsCoeffNatDegLePred4 A CoreArithmeticNs834 PolynomialRingsNs280 c) :
    IsCoeffNatDegLePred8 (coeffNatDegSumDef_16 P A) (PolynomialRingsNs280 + (P.natDegree + CoreArithmeticNs834) * g)
      ((P.natDegree + 1) * (CoreArithmeticNs834 + 2) * ((P.natDegree + CoreArithmeticNs834) * g + 2) *
        (2 * g + 6) ^ (P.natDegree + CoreArithmeticNs834) * (c + H + 2)) := by
  have hc : 0 ≤ c := sum_le_lem_812 (hA.2 0)
  set n := P.natDegree with hn'
  set b : ℝ := (2 * g + 6) ^ (n + CoreArithmeticNs834) with hb'
  have hb : 1 ≤ b := one_le_pow₀ (by linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)])
  have h_eq_hyp_310 : ∀ i ∈ Finset.range n, ∀ j ∈ Finset.range (CoreArithmeticNs834 + 1),
      IsCoeffNatDegLePred8 ((X ^ (i + j) %ₘ P).coeff i) ((n + CoreArithmeticNs834) * g) (b * (1 + H)) := by
    intro i hi j hj
    rw [Finset.mem_range] at hi hj
    refine combinatorics_graph_prop_lem_686 (coeff_prop_of_nat_deg_lem hm hn IsPolyCoeffNatDegLePred6 hH h_ne_zero_hyp_280 (i + j) i)
      (Nat.mul_le_mul_right _ (by omega)) ?_
    have hg : (1 : ℝ) ≤ 2 * g + 6 := by linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hg (by omega)) (by linarith)
  have hinner : ∀ i ∈ Finset.range n, IsCoeffNatDegLePred8 (((X ^ i * A) %ₘ P).coeff i) (PolynomialRingsNs280 + (n + CoreArithmeticNs834) * g)
      ((CoreArithmeticNs834 + 1) * ((((n + CoreArithmeticNs834) * g : ℕ) + 1) * (c + b * (1 + H) + 1) + 1)) := by
    intro i hi
    rw [coeff_sum_mem_of_nat_deg_lem hA.1]
    have h := card_sum_mem_lem_32 (Finset.range (CoreArithmeticNs834 + 1)) _
      (fun j hj => combinatorics_graph_prop_lem_1226 (hA.2 j) (h_eq_hyp_310 i hi j hj))
    rwa [Finset.card_range, Nat.cast_add, Nat.cast_one] at h
  have h_le_hyp_7034 := card_sum_mem_lem_32 (Finset.range n) _ hinner
  rw [Finset.card_range] at h_le_hyp_7034
  unfold coeffNatDegSumDef_16
  refine combinatorics_graph_prop_lem_686 h_le_hyp_7034 le_rfl ?_
  push_cast
  set Q : ℝ := ((n : ℝ) + CoreArithmeticNs834) * g with hQ
  have h_ne_zero_hyp_604 : 0 ≤ Q := by positivity
  set Z : ℝ := (Q + 2) * b * (c + H + 2) with IsConvexMeasureExistsPred82
  have h1 : c + b * (1 + H) + 1 ≤ b * (c + H + 2) := by nlinarith
  have h2 : 1 ≤ b * (c + H + 2) := by nlinarith
  have hT : (Q + 1) * (c + b * (1 + H) + 1) + 1 ≤ Z := by
    rw [IsConvexMeasureExistsPred82, mul_assoc]; nlinarith
  have val_fld_588 : 1 ≤ Z := by
    have : 2 ≤ Q + 2 := by linarith
    rw [IsConvexMeasureExistsPred82, mul_assoc]; nlinarith
  have hS : ((CoreArithmeticNs834 : ℝ) + 1) * ((Q + 1) * (c + b * (1 + H) + 1) + 1) + 1 ≤ (CoreArithmeticNs834 + 2) * Z := by
    nlinarith [(Nat.cast_nonneg CoreArithmeticNs834 : (0 : ℝ) ≤ CoreArithmeticNs834)]
  have core_arithmetic_le_lem_1142 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  calc (n : ℝ) * (((CoreArithmeticNs834 : ℝ) + 1) * ((Q + 1) * (c + b * (1 + H) + 1) + 1) + 1)
      ≤ n * ((CoreArithmeticNs834 + 2) * Z) := mul_le_mul_of_nonneg_left hS core_arithmetic_le_lem_1142
    _ ≤ (n + 1) * ((CoreArithmeticNs834 + 2) * Z) := by nlinarith [(Nat.cast_nonneg CoreArithmeticNs834 : (0 : ℝ) ≤ CoreArithmeticNs834)]
    _ = _ := by rw [IsConvexMeasureExistsPred82]; ring

theorem log_sum_le_lem_40 {ι : Type} (s : Finset ι) (f : ι → F) :
    ht (∑ i ∈ s, f i) ≤ ∑ i ∈ s, (ht (f i) + Real.log 2) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    linarith [log_le_lem_156 (f a) (∑ i ∈ s, f i)]

omit [NumberField F] in
theorem coeff_sum_mem_lem_100 (D Q : F[X]) (j : ℕ) :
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

theorem sum_mem_lem_1436 (j : ℕ) :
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

theorem combinatorics_graph_prop_of_coeff_nat_deg_lem {D N Q : F[X]} {e : ℕ} {c c' : ℝ} (hD0 : D ≠ 0)
    (hD : ∀ j, ht (D.coeff j) ≤ c) (hN : ∀ j, ht (N.coeff j) ≤ c') (hQ : Q.natDegree ≤ e)
    (h_submodule_eq_hyp_14 : D * Q = N) : IsCoeffNatDegLePred8 Q e (2 ^ e * (c' + (e + 1) * (c + 1) + 1)) := by
  set v := D.natTrailingDegree with core_arithmetic_eq_lem_15176
  have hd : D.coeff v ≠ 0 := mt trailingCoeff_eq_zero.mp hD0
  have hc : 0 ≤ c := (log_height_le_lem_88 _).trans (hD 0)
  have hc' : 0 ≤ c' := (log_height_le_lem_88 _).trans (hN 0)
  set K := c' + (e + 1) * (c + 1) + 1 with hK
  have hK0 : 0 ≤ K := by positivity
  have h_log_le_hyp_998 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have diff_on_diff_exists_lem_8 : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    norm_num at this
    linarith
  have key : ∀ j, j ≤ e → ht (Q.coeff j) ≤ 2 ^ j * K := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
    intro hj
    have coreArithmeticDef_2274 := coeff_sum_mem_lem_100 D Q j
    rw [h_submodule_eq_hyp_14, Finset.sum_range_succ', Nat.add_zero, Nat.sub_zero] at coreArithmeticDef_2274
    set S := ∑ i ∈ Finset.range j, D.coeff (v + (i + 1)) * Q.coeff (j - (i + 1)) with hS
    have h_step_hyp_55480 : Q.coeff j = (N.coeff (j + v) - S) / D.coeff v := by
      rw [eq_div_iff hd, coreArithmeticDef_2274]
      ring
    have h_le_hyp_13786 : ht S ≤ ∑ i ∈ Finset.range j, (c + 2 ^ (j - (i + 1)) * K + Real.log 2) := by
      refine (log_sum_le_lem_40 _ _).trans (Finset.sum_le_sum fun i hi => ?_)
      have hi' := Finset.mem_range.mp hi
      have h1 := log_height_le_lem_132 (D.coeff (v + (i + 1))) (Q.coeff (j - (i + 1)))
      have h2 := ih (j - (i + 1)) (by omega) (by omega)
      linarith [hD (v + (i + 1))]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, sum_mem_lem_1436,
      Finset.sum_const, Finset.sum_const, Finset.card_range, nsmul_eq_mul, nsmul_eq_mul] at h_le_hyp_13786
    have h1 := log_height_le_lem_150 (N.coeff (j + v) - S) (D.coeff v)
    have h2 := abelian_heights_le_lem_870 (N.coeff (j + v)) S
    have h_le_hyp_13486 : (j : ℝ) + 1 ≤ e + 1 := by exact_mod_cast (by omega : j + 1 ≤ e + 1)
    have mvpoly_poly_tot_deg_le_lem_206 : ((j : ℝ) + 1) * (c + Real.log 2) ≤ (e + 1) * (c + 1) :=
      mul_le_mul h_le_hyp_13486 (by linarith) (by positivity) (by positivity)
    rw [h_step_hyp_55480]
    nlinarith [hN (j + v), hD v]
  refine ⟨hQ, fun j => ?_⟩
  by_cases hj : j ≤ e
  · exact (key j hj).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hj) hK0)
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), mvpoly_poly_sum_ne_zero_lem_2]
    positivity

end h_step_hyp_3512

end Corollaries.Curves.ArtinGaloisNs1906
