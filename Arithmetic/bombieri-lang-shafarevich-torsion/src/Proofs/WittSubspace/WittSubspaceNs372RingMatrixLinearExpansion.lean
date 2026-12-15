module
public import Proofs.WittSubspace.WittSubspaceNs1048Prime54
public import Proofs.WittSubspace.WittSubspaceNs372PrimeEqPred54

@[expose] public section

noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.WittSubspaceNs372
open MvPolynomial WittJetPolynomials

section sum_ne_zero_of_abs_lem
variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {Φ : WittJetPolynomials.FilteredRingGrading S} {m : ℕ} {a a' b b' : WittVector p S}

structure MatrixLinearExpansionNs (Φ : WittJetPolynomials.FilteredRingGrading S) (m : ℕ) (a b : WittVector p S) : Prop where
  base : LinearRecurrenceNs54 Φ 0 m b
  diff : LinearRecurrenceNs54 Φ (-1) m (a - b)

theorem MatrixLinearExpansionNs.left (hm : Monotone Φ.F) (h : MatrixLinearExpansionNs Φ m a b) : LinearRecurrenceNs54 Φ 0 m a := by
  simpa using (h.diff.mono hm (by norm_num : (-1 : ℤ) ≤ 0)).add h.base

theorem MatrixLinearExpansionNs.core_arithmetic_prop_lem_12 (h : MatrixLinearExpansionNs Φ m a b) (h' : MatrixLinearExpansionNs Φ m a' b') : MatrixLinearExpansionNs Φ m (a - a') (b - b') := by
  refine ⟨by simpa [sub_eq_add_neg] using h.base.add h'.base.mvpoly_poly_eq_lem_14, ?_⟩
  have : a - a' - (b - b') = a - b + -(a' - b') := by ring
  rw [this]
  exact h.diff.add h'.diff.mvpoly_poly_eq_lem_14

theorem MatrixLinearExpansionNs.mul (hm : Monotone Φ.F) (h : MatrixLinearExpansionNs Φ m a b) (h' : MatrixLinearExpansionNs Φ m a' b') : MatrixLinearExpansionNs Φ m (a * a') (b * b') := by
  refine ⟨(h.base.mul h'.base).core_arithmetic_eq_lem_216 (by simp), ?_⟩
  have : a * a' - b * b' = (a - b) * a' + b * (a' - b') := by ring
  rw [this]
  exact ((h.diff.mul (h'.left hm)).core_arithmetic_eq_lem_216 (by simp)).add ((h.base.mul h'.diff).core_arithmetic_eq_lem_216 (by simp))

theorem MatrixLinearExpansionNs.pow (hm : Monotone Φ.F) (h : MatrixLinearExpansionNs Φ m a b) (e : ℕ) : MatrixLinearExpansionNs Φ m (a ^ e) (b ^ e) := by
  induction e with
  | zero => exact ⟨by simpa using LinearRecurrenceNs54.mvpoly_poly_eq_lem, by simpa using LinearRecurrenceNs54.mvpoly_poly_eq_lem_20⟩
  | succ e ih => rw [pow_succ, pow_succ]; exact ih.mul hm h
end sum_ne_zero_of_abs_lem

def matrix_linear_eq_of_matrix_lem_4 (v : Fin 3) : Fin 3 → Fin 7 := ![![1, 0, 1] v, 4, 5]

def matrixLinearDef_184 : Fin 2 → Fin 7 := ![0, 1]

theorem core_arithmetic_ne_zero_lem_678 (v k : Fin 3) : matrix_linear_eq_of_matrix_lem_4 v k ≠ 6 := by revert v k; decide
theorem witt_subspace_ne_lem_12 (k : Fin 2) : matrixLinearDef_184 k ≠ 6 := by revert k; decide
theorem witt_subspace_mem_lem_272 (v k : Fin 3) : matrix_linear_eq_of_matrix_lem_4 v k ∈ mvpoly_poly_eq_lem := by revert v k; decide
theorem witt_subspace_ne_lem_16 (k : Fin 2) : matrixLinearDef_184 k ∈ mvpoly_poly_eq_lem := by revert k; decide

theorem witt_subspace_le_lem_1148 {n : ℕ} {l : Fin 7} (h : l ≠ 6) : wittSubspaceDef_1006 n l = n := ite_eq_right h
theorem witt_subspace_le_lem_692 (m : ℕ) (l : Fin 7) : wittSubspaceDef_1006 (m + 1) l ≤ m + 1 := by unfold wittSubspaceDef_1006; split_ifs <;> omega
theorem witt_subspace_eq_lem_1324 (n : ℕ) (v k : Fin 3) : primeDef_54 3 n k = wittSubspaceDef_1006 n (matrix_linear_eq_of_matrix_lem_4 v k) := (witt_subspace_le_lem_1148 (core_arithmetic_ne_zero_lem_678 v k)).symm
theorem witt_subspace_eq_lem_2092 (n : ℕ) (k : Fin 2) : primeDef_54 2 n k = wittSubspaceDef_1006 n (matrixLinearDef_184 k) := (witt_subspace_le_lem_1148 (witt_subspace_ne_lem_12 k)).symm

section ring
variable {A B : Type} [CommRing A] [CommRing B] (v : Fin 3) (e : ℕ)

def IsSchemesCurvesNeZeroPred (w : Fin 7 → A) (k : Fin 2) : A := sig v e (fun i => w (matrix_linear_eq_of_matrix_lem_4 v i)) (matrixLinearDef_184 k)

theorem convex_measure_eq_lem_454 (f : A →+* B) (z : Fin 3 → A) (k : Fin 2) :
    f (sig v e z (matrixLinearDef_184 k)) = sig v e (fun i => f (z i)) (matrixLinearDef_184 k) := by
  fin_cases v <;> fin_cases k <;> simp [sig, matrixLinearDef_184]

theorem witt_subspace_eq_lem_1200 (f : A →+* B) (w : Fin 7 → A) (k : Fin 2) : f (IsSchemesCurvesNeZeroPred v e w k) = IsSchemesCurvesNeZeroPred v e (fun l => f (w l)) k :=
  convex_measure_eq_lem_454 v e f _ k

theorem witt_subspace_eq_lem_132 (z : Fin 3 → A) (k : Fin 2) : IsSchemesCurvesNeZeroPred v e (sig v e z) k = sig v e z (matrixLinearDef_184 k) := by
  have : (fun i => sig v e z (matrix_linear_eq_of_matrix_lem_4 v i)) = z := by
    funext i
    fin_cases v <;> fin_cases i <;> rfl
  rw [IsSchemesCurvesNeZeroPred, this]
end ring

section convexMeasureDef_370
variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {Φ : WittJetPolynomials.FilteredRingGrading S} {m : ℕ} (v : Fin 3) (e : ℕ)

theorem witt_subspace_prop_of_witt_mono_lem_4 (hm : Monotone Φ.F) {z : Fin 3 → WittVector p S} (hz : ∀ i, LinearRecurrenceNs54 Φ 1 m (z i)) (k : Fin 2) :
    LinearRecurrenceNs54 Φ (e + 1 : ℕ) m (sig v e z (matrixLinearDef_184 k)) := by
  have h0 : LinearRecurrenceNs54 Φ (e + 1 : ℕ) m (z 0) := (hz 0).mono hm (by omega)
  have h1 : LinearRecurrenceNs54 Φ (e + 1 : ℕ) m (z 1 ^ e * z 2) := (((hz 1).pow e).mul (hz 2)).core_arithmetic_eq_lem_216 (by simp)
  have h2 : LinearRecurrenceNs54 Φ (e + 1 : ℕ) m (z 1 ^ e * z 2 - z 0) := by rw [sub_eq_add_neg]; exact h1.add h0.mvpoly_poly_eq_lem_14
  fin_cases v <;> fin_cases k <;> assumption

theorem witt_subspace_prop_of_witt_mono_lem_8 (hm : Monotone Φ.F) {z z' : Fin 3 → WittVector p S} (hz : ∀ i, MatrixLinearExpansionNs Φ m (z i) (z' i)) (k : Fin 2) :
    MatrixLinearExpansionNs Φ m (sig v e z (matrixLinearDef_184 k)) (sig v e z' (matrixLinearDef_184 k)) := by
  have h0 := hz 0
  have h1 := ((hz 1).pow hm e).mul hm (hz 2)
  have h2 := h1.core_arithmetic_prop_lem_12 h0
  fin_cases v <;> fin_cases k <;> assumption
end convexMeasureDef_370

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ} (v : Fin 3) (e : ℕ)

variable (p K m) in
def IsConvexMeasureLePred : ArtinGaloisNs1088 p (Fin 2) (CoreArithmeticNs16 K (wittSubspaceDef_1006 (m + 1))) :=
  fun k => threeSiteGhzOrWittVar p (wittSubspaceDef_1006 (m + 1)) K (matrixLinearDef_184 k) - IsSchemesCurvesNeZeroPred v e (threeSiteGhzOrWittVar p (wittSubspaceDef_1006 (m + 1)) K) k

variable (K m) in
def artinGaloisDef_1574 : CoreArithmeticNs16 K (primeDef_54 3 (m + 1)) →ₐ[K] CoreArithmeticNs16 K (wittSubspaceDef_1006 (m + 1)) := rename (IsPrimeEqPred54 (matrix_linear_eq_of_matrix_lem_4 v) (witt_subspace_eq_lem_1324 (m + 1) v))

theorem witt_subspace_eq_lem_2938 (Q : CoreArithmeticNs16 K (primeDef_54 2 (m + 1))) :
    artinGaloisDef_1574 K m v (ev K _ (wittSubspaceDef_382 p K m v e) Q) = ev K _ (IsSchemesCurvesNeZeroPred v e (threeSiteGhzOrWittVar p (wittSubspaceDef_1006 (m + 1)) K)) Q := by
  rw [witt_eq_lem_238]
  congr 2
  funext k
  have hx : wittSubspaceDef_382 p K m v e k = sig v e (threeSiteGhzOrWittVar p (primeDef_54 3 (m + 1)) K) (matrixLinearDef_184 k) := by fin_cases k <;> rfl
  rw [ArtinGaloisNs1088.map, hx, convex_measure_eq_lem_454, IsSchemesCurvesNeZeroPred]
  congr 1
  funext i
  exact witt_eq_lem_10 (witt_subspace_eq_lem_1324 (m + 1) v) i

theorem witt_subspace_eq_lem_2724 {l : Fin 7} (hl : l ≠ 6) :
    LinearRecurrenceNs54 (wittSubspaceDef_172 p (wittSubspaceDef_1006 (m + 1)) K (m + 1) Finset.univ) 1 m (threeSiteGhzOrWittVar p (wittSubspaceDef_1006 (m + 1)) K l) := by
  simpa [witt_subspace_le_lem_1148 hl] using witt_subspace_mem_lem_172 (p := p) (dep := wittSubspaceDef_1006 (m + 1)) (K := K) (n := m + 1) Finset.univ l m

theorem witt_subspace_prop_lem_192 (k : Fin 2) : LinearRecurrenceNs54 (wittSubspaceDef_172 p (wittSubspaceDef_1006 (m + 1)) K (m + 1) Finset.univ) (e + 1 : ℕ) m
    (IsSchemesCurvesNeZeroPred v e (threeSiteGhzOrWittVar p (wittSubspaceDef_1006 (m + 1)) K) k) :=
  witt_subspace_prop_of_witt_mono_lem_4 v e mono_mem_lem_16 (fun i => witt_subspace_eq_lem_2724 (core_arithmetic_ne_zero_lem_678 v i)) k

theorem witt_subspace_prop_lem_28 (k : Fin 2) :
    LinearRecurrenceNs54 (wittSubspaceDef_172 p (wittSubspaceDef_1006 (m + 1)) K (m + 1) Finset.univ) (e + 1 : ℕ) m (IsConvexMeasureLePred p K m v e k) := by
  rw [IsConvexMeasureLePred, sub_eq_add_neg]
  exact ((witt_subspace_eq_lem_2724 (witt_subspace_ne_lem_12 k)).mono mono_mem_lem_16 (by omega)).add (witt_subspace_prop_lem_192 v e k).mvpoly_poly_eq_lem_14

theorem witt_subspace_prop_lem_736 (y : ArtinGaloisNs1088 p (Fin 7) K) {l : Fin 7} (hl : l ≠ 6) (hl' : l ∈ mvpoly_poly_eq_lem) :
    MatrixLinearExpansionNs (wittSubspaceDef_78 (wittSubspaceDef_1006 (m + 1)) K (m + 1) mvpoly_poly_eq_lem y) m (threeSiteGhzOrWittVar p (wittSubspaceDef_1006 (m + 1)) K l)
      (ArtinGaloisNs1088.map (C : K →+* CoreArithmeticNs16 K (wittSubspaceDef_1006 (m + 1))) y l) := by
  refine ⟨LinearRecurrenceNs54.IsAbelianHeightsLePred24 (witt_subspace_le_lem_1150 y) (y l), ?_⟩
  simpa [witt_subspace_le_lem_1148 hl, hl'] using witt_subspace_mem_lem_446 (dep := wittSubspaceDef_1006 (m + 1)) (n := m + 1) mvpoly_poly_eq_lem y l (m := m)
    (by rw [witt_subspace_le_lem_1148 hl]; omega)

theorem witt_subspace_prop_lem_40 (z : Fin 3 → ℤ) (k : Fin 2) :
    LinearRecurrenceNs54 (wittSubspaceDef_78 (wittSubspaceDef_1006 (m + 1)) K (m + 1) mvpoly_poly_eq_lem (wittDef_82 p K (sig v e z))) (-1) m (IsConvexMeasureLePred p K m v e k) := by
  set y := wittDef_82 p K (sig v e z) with hy
  have h1 := witt_subspace_prop_lem_736 (m := m) y (witt_subspace_ne_lem_12 k) (witt_subspace_ne_lem_16 k)
  have h2 := witt_subspace_prop_of_witt_mono_lem_8 v e (mono_prop_lem_22 y) (fun i => witt_subspace_prop_lem_736 (m := m) y (core_arithmetic_ne_zero_lem_678 v i) (witt_subspace_mem_lem_272 v i)) k
  have h3 := (h1.core_arithmetic_prop_lem_12 h2).diff
  have h4 : IsSchemesCurvesNeZeroPred v e (ArtinGaloisNs1088.map (C : K →+* CoreArithmeticNs16 K (wittSubspaceDef_1006 (m + 1))) y) k = ArtinGaloisNs1088.map (C : K →+* CoreArithmeticNs16 K (wittSubspaceDef_1006 (m + 1))) y (matrixLinearDef_184 k) := by
    rw [hy, ArtinGaloisNs1088.witt_eq_lem_34]
    have := witt_subspace_eq_lem_1200 v e (Int.castRingHom (WittVector p (CoreArithmeticNs16 K (wittSubspaceDef_1006 (m + 1))))) (sig v e z) k
    rw [witt_subspace_eq_lem_132] at this
    exact this.symm
  rw [IsSchemesCurvesNeZeroPred] at h4
  rwa [h4, sub_self, sub_zero] at h3

theorem supp_sum_mem_lem_32 (P : CoreArithmeticNs16 K (primeDef_54 2 (m + 1))) :
    ev K _ (fun k => threeSiteGhzOrWittVar p (wittSubspaceDef_1006 (m + 1)) K (matrixLinearDef_184 k)) P = ∑ I ∈ (core_arithmetic_eq_of_prime_lem_4 p _ K P).support,
      artinGaloisDef_1574 K m v (ev K _ (wittSubspaceDef_382 p K m v e) (D p K I P)) * ev K _ (IsConvexMeasureLePred p K m v e) (monomial I 1) := by
  have : (fun k => threeSiteGhzOrWittVar p (wittSubspaceDef_1006 (m + 1)) K (matrixLinearDef_184 k)) = IsSchemesCurvesNeZeroPred v e (threeSiteGhzOrWittVar p (wittSubspaceDef_1006 (m + 1)) K) + IsConvexMeasureLePred p K m v e := by
    funext k; simp [IsConvexMeasureLePred]
  rw [this, deriv_sum_eq_of_mvpoly_poly_lem_4 _ _ P subset_rfl]
  simp only [witt_subspace_eq_lem_2938]

theorem witt_subspace_mem_lem_54 {P : CoreArithmeticNs16 K (primeDef_54 2 (m + 1))} {δ : ℝ} (hδ : P ∈ IsSubmoduleAbsLePred p _ K 1 δ) (I : CombinatoricsGraphNs4 (primeDef_54 2 (m + 1))) :
    artinGaloisDef_1574 K m v (ev K _ (wittSubspaceDef_382 p K m v e) (D p K I P)) * ev K _ (IsConvexMeasureLePred p K m v e) (monomial I 1) ∈
      IsSubmoduleAbsLePred p (wittSubspaceDef_1006 (m + 1)) K 1 ((e + 1) * δ) := by
  classical
  have h1 := witt_subspace_mem_of_coeff_lem_10 (witt_subspace_le_lem_692 m) (witt_subspace_prop_lem_192 v e) (witt_subspace_mem_lem_516 I hδ)
  have hI : (monomial I 1 : CoreArithmeticNs16 K (primeDef_54 2 (m + 1))) ∈ IsSubmoduleAbsLePred p _ K 1 (deg_ne_lem p 1 I) :=
    supp_iff_lem_50.2 fun a ha => by rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  have h2 := witt_subspace_mem_of_coeff_lem_10 (witt_subspace_le_lem_692 m) (witt_subspace_prop_lem_28 v e) hI
  rw [witt_subspace_eq_lem_2938]
  convert witt_subspace_mem_lem_190 h1 h2 using 2
  push_cast; ring

theorem witt_subspace_mem_lem_96 (z : Fin 3 → ℤ) {θ : ℝ} {I : CombinatoricsGraphNs4 (primeDef_54 2 (m + 1))} (hI : θ < deg_ne_lem p 1 I) :
    ev K _ (IsConvexMeasureLePred p K m v e) (monomial I 1) ∈ submoduleDef_36 _ K (wittDef_82 p K (sig v e z)) (wittSubspaceDef_564 mvpoly_poly_eq_lem) θ :=
  matrix_linear_le_lem_1962 (witt_subspace_mem_lem_246 (witt_subspace_le_lem_692 m) (witt_subspace_prop_lem_40 v e z) I) hI

end PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.WittSubspaceNs372
