module
public import Proofs.WittSubspace.Subspace2Witt76
public import Proofs.WittSubspace.WittSubspaceNs372PrimeEqPred54
public import Proofs.WittSubspace.WittSubspaceNs1048IdealEq354
public import Proofs.WittSubspace.WittSubspaceNs882WittSubspace22
public import Foundations.WittJets.WittJetPolynomialsPolynomialRingsEq

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth.Subspace2
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2

section General
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

private theorem witt_eq_lem_46 {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) {n : ℕ}
    {x y : WittVector p A} (h : WittVector.truncate n x = WittVector.truncate n y) :
    WittVector.truncate n (WittVector.map f x) = WittVector.truncate n (WittVector.map f y) := by
  rw [WittSubspaceNs882.witt_coeff_iff_lem_8] at h ⊢
  intro j hj
  rw [WittVector.map_coeff, WittVector.map_coeff, h j hj]

private theorem witt_eq_lem_194 {ι S : Type} [CommRing S] [Algebra K S] (n : ℕ) (z : ArtinGaloisNs1088 p ι S) (l : ι) :
    WittVector.truncate n (WittVector.map (ev K (fun _ : ι => n) z : CoreArithmeticNs16 K (fun _ : ι => n) →+* S)
      (threeSiteGhzOrWittVar p (fun _ : ι => n) K l)) = WittVector.truncate n (z l) := by
  refine WittSubspaceNs882.witt_coeff_iff_lem_8.2 fun j hj => ?_
  rw [WittVector.map_coeff]
  show ev K (fun _ : ι => n) z ((threeSiteGhzOrWittVar p (fun _ : ι => n) K l).coeff j) = _
  rw [show (threeSiteGhzOrWittVar p (fun _ : ι => n) K l).coeff j = X (⟨(l, j), hj⟩ : ConvexMeasureNs106 fun _ : ι => n) from dif_pos hj]
  exact ideal_eq_lem_354 z _

private theorem witt_eq_lem_156 {ι S : Type} [CommRing S] [Algebra K S] (dep : ι → ℕ) (z : ArtinGaloisNs1088 p ι S)
    (c : WittVector p K) :
    WittVector.map (ev K dep z : CoreArithmeticNs16 K dep →+* S) (WittVector.map (C : K →+* CoreArithmeticNs16 K dep) c) =
      WittVector.map (algebraMap K S) c := by
  refine WittVector.ext fun j => ?_
  rw [WittVector.map_coeff, WittVector.map_coeff, WittVector.map_coeff]
  exact aeval_C _ _

private theorem witt_mvpoly_poly_prop_lem_2 {ι : Type} {dep : ι → ℕ} (Φ : WittJetPolynomials.FilteredRingGrading (CoreArithmeticNs16 K dep)) (hΦ : ∀ c : K, C c ∈ Φ.F 0) (m : ℕ)
    (c : WittVector p K) : WittJetPolynomials.LinearRecurrenceNs54 Φ 0 m (WittVector.map (C : K →+* CoreArithmeticNs16 K dep) c) := fun j _ => by
  rw [WittVector.map_coeff, zero_mul]
  exact hΦ _

private theorem witt_sum_prop_lem {ι κ : Type} [Fintype κ] {dep : ι → ℕ} (Φ : WittJetPolynomials.FilteredRingGrading (CoreArithmeticNs16 K dep))
    (hΦ : ∀ c : K, C c ∈ Φ.F 0) {γ : ℤ} {m : ℕ} (c : κ → WittVector p K) (w : κ → WittVector p (CoreArithmeticNs16 K dep))
    (hw : ∀ b, WittJetPolynomials.LinearRecurrenceNs54 Φ γ m (w b)) : WittJetPolynomials.LinearRecurrenceNs54 Φ γ m (∑ b, WittVector.map (C : K →+* CoreArithmeticNs16 K dep) (c b) * w b) :=
  WittJetPolynomials.LinearRecurrenceNs54.core_arithmetic_prop_lem_8 fun b _ => ((witt_mvpoly_poly_prop_lem_2 Φ hΦ m (c b)).mul (hw b)).core_arithmetic_eq_lem_216 (zero_add γ)

private theorem witt_eq_lem_76 {ι ι' : Type} {h_step_hyp_6540 : ι' → ℕ} (Φ : WittJetPolynomials.FilteredRingGrading (CoreArithmeticNs16 K h_step_hyp_6540)) {γ : ℤ} {m : ℕ}
    (z : ArtinGaloisNs1088 p ι (CoreArithmeticNs16 K h_step_hyp_6540)) (l : ι) (h : WittJetPolynomials.LinearRecurrenceNs54 Φ γ m (z l)) :
    WittJetPolynomials.LinearRecurrenceNs54 Φ γ m (WittVector.map (ev K (fun _ : ι => m + 1) z : CoreArithmeticNs16 K (fun _ : ι => m + 1) →+* CoreArithmeticNs16 K h_step_hyp_6540)
      (threeSiteGhzOrWittVar p (fun _ : ι => m + 1) K l)) := fun j hj => by
  rw [WittSubspaceNs882.witt_coeff_iff_lem_8.1 (witt_eq_lem_194 (m + 1) z l) j (Nat.lt_succ_of_le hj)]
  exact h j hj

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private theorem witt_subspace_prop_lem_24 (m : ℕ) (l : ι) :
    WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_172 p (fun _ : ι => m + 1) K (m + 1) Finset.univ) 1 m (threeSiteGhzOrWittVar p (fun _ : ι => m + 1) K l) :=
  (witt_subspace_mem_lem_172 (p := p) (dep := fun _ : ι => m + 1) (K := K) Finset.univ l m).core_arithmetic_eq_lem_216 (by simp)

private theorem witt_subspace_eq_lem_3110 (m : ℕ) (l : ι) :
    WittJetPolynomials.LinearRecurrenceNs54 (WittJetPolynomials.mvpolyPolyDef_300 K fun v : ConvexMeasureNs106 (fun _ : ι => m + 1) => -(IsWittSubspaceLePred124 p (m + 1) Finset.univ v : ℤ)) (-1) m
      (threeSiteGhzOrWittVar p (fun _ : ι => m + 1) K l) := by
  intro j hj
  have hj' : j < m + 1 := Nat.lt_succ_of_le hj
  rw [show (threeSiteGhzOrWittVar p (fun _ : ι => m + 1) K l).coeff j = X (⟨(l, j), hj'⟩ : ConvexMeasureNs106 fun _ : ι => m + 1) from dif_pos hj']
  have h := WittJetPolynomials.polynomial_rings_mem_lem_580 (R := K) (fun v : ConvexMeasureNs106 (fun _ : ι => m + 1) => -(IsWittSubspaceLePred124 p (m + 1) Finset.univ v : ℤ))
    ⟨(l, j), hj'⟩
  have hw : (-(IsWittSubspaceLePred124 (dep := fun _ : ι => m + 1) p (m + 1) Finset.univ ⟨(l, j), hj'⟩ : ℤ)) = -1 * (p : ℤ) ^ j := by
    simp [IsWittSubspaceLePred124]
  rwa [hw] at h

private theorem witt_subspace_mem_lem_288 {m : ℕ} {P : CoreArithmeticNs16 K fun _ : ι => m + 1} {x : ℤ} {γ : ℝ}
    (hP : P ∈ (wittSubspaceDef_172 p (fun _ : ι => m + 1) K (m + 1) Finset.univ).F x) (hx : (x : ℝ) * p / (p : ℝ) ^ (m + 1) ≤ γ) :
    P ∈ IsSubmoduleAbsLePred p (fun _ : ι => m + 1) K 1 γ := by
  have h := WittSubspaceNs372.matrix_linear_mem_lem_2724 (p := p) (fun _ => le_rfl) hP
  simp only [WittSubspaceNs372.witt_subspace_eq_lem_980] at h
  exact supp_iff_lem_50.2 fun a ha => (supp_iff_lem_50.1 h a ha).trans hx

private theorem coeff_mem_of_witt_lem_4 {m : ℕ} {z : WittVector p (CoreArithmeticNs16 K fun _ : ι => m + 1)} {c : ℕ}
    (hz : WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_172 p (fun _ : ι => m + 1) K (m + 1) Finset.univ) (c : ℤ) m z) {l : ℕ} (hl : l < m + 1) :
    z.coeff l ∈ IsSubmoduleAbsLePred p (fun _ : ι => m + 1) K 1 (c * ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (m + 1))) :=
  witt_subspace_mem_lem_288 (hz l (Nat.le_of_lt_succ hl)) (le_of_eq (by push_cast; ring))

private theorem coeff_mem_of_witt_lem_2 {m : ℕ} {z : WittVector p (CoreArithmeticNs16 K fun _ : ι => m + 1)}
    (hu : WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_172 p (fun _ : ι => m + 1) K (m + 1) Finset.univ) 1 m z)
    (hd : WittJetPolynomials.LinearRecurrenceNs54 (WittJetPolynomials.mvpolyPolyDef_300 K fun v : ConvexMeasureNs106 (fun _ : ι => m + 1) => -(IsWittSubspaceLePred124 p (m + 1) Finset.univ v : ℤ)) (-1) m z)
    {l : ℕ} (hl : l < m + 1) :
    z.coeff l ∈ submoduleAbsDef_16 p (fun _ : ι => m + 1) K 1 ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (m + 1)) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have h1 := hu l (Nat.le_of_lt_succ hl)
  have h2 := hd l (Nat.le_of_lt_succ hl)
  rw [show (1 : ℤ) * (p : ℤ) ^ l = ((p ^ l : ℕ) : ℤ) by push_cast; ring] at h1
  rw [show (-1 : ℤ) * (p : ℤ) ^ l = -((p ^ l : ℕ) : ℤ) by push_cast; ring] at h2
  have h_eq_hyp_8490 := WittJetPolynomials.polynomial_rings_iff_of_mvpoly_poly_lem_46.1 h1
  have h2' := WittJetPolynomials.polynomial_rings_iff_of_mvpoly_poly_lem_128.1 h2
  refine supp_iff_lem_32.2 fun a ha => ?_
  have hw : Finsupp.weight (IsWittSubspaceLePred124 p (m + 1) Finset.univ) a = p ^ l := le_antisymm (h_eq_hyp_8490 a ha) (h2' a ha)
  have h3 := witt_subspace_eq_lem_3468 (p := p) (dep := fun _ : ι => m + 1) (n := m + 1) (fun _ => le_rfl) Finset.univ a
  simp only [WittSubspaceNs372.witt_subspace_eq_lem_980, hw] at h3
  push_cast at h3
  rw [eq_div_iff (by positivity), pow_succ]
  linear_combination (-1 : ℝ) * h3

private theorem witt_subspace_mem_lem_588 {ι' : Type} [Fintype ι'] [DecidableEq ι'] {m : ℕ}
    (z : ArtinGaloisNs1088 p ι (CoreArithmeticNs16 K fun _ : ι' => m + 1)) (c : ℕ)
    (hz : ∀ l, WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_172 p (fun _ : ι' => m + 1) K (m + 1) Finset.univ) (c : ℤ) m (z l))
    {Q : CoreArithmeticNs16 K fun _ : ι => m + 1} {γ : ℝ} (hQ : Q ∈ IsSubmoduleAbsLePred p (fun _ : ι => m + 1) K 1 γ) :
    ev K (fun _ : ι => m + 1) z Q ∈ IsSubmoduleAbsLePred p (fun _ : ι' => m + 1) K 1 (c * γ) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have hmem : ev K (fun _ : ι => m + 1) z Q ∈
      (wittSubspaceDef_172 p (fun _ : ι' => m + 1) K (m + 1) Finset.univ).F ((c : ℤ) * ⌊γ * (p : ℝ) ^ m⌋) := by
    show aeval (fun v : ConvexMeasureNs106 (fun _ : ι => m + 1) => (z v.1.1).coeff v.1.2) Q ∈ _
    refine WittJetPolynomials.FilteredRingGrading.mvpoly_poly_supp_le_lem_80 _ WittSubspaceNs372.mono_mem_lem_16 (fun c' => WittSubspaceNs372.mono_mem_lem_4 c')
      (fun v : ConvexMeasureNs106 (fun _ : ι => m + 1) => (c : ℤ) * (IsWittSubspaceLePred124 p (m + 1) Finset.univ v : ℤ)) _ _ Q
      (fun v _ => ?_) (fun a ha => ?_)
    · have h := hz v.1.1 v.1.2 (Nat.le_of_lt_succ v.2)
      have hw : (IsWittSubspaceLePred124 p (m + 1) Finset.univ v : ℤ) = (p : ℤ) ^ v.1.2 := by simp [IsWittSubspaceLePred124]
      rw [hw]
      exact h
    · have h1 := witt_subspace_eq_lem_3468 (p := p) (dep := fun _ : ι => m + 1) (n := m + 1) (fun _ => le_rfl) Finset.univ a
      simp only [WittSubspaceNs372.witt_subspace_eq_lem_980] at h1
      have h2 : deg_ne_lem p 1 a ≤ γ := supp_iff_lem_50.1 hQ a ha
      have h3 : (Finsupp.weight (IsWittSubspaceLePred124 p (m + 1) Finset.univ) a : ℝ) ≤ γ * (p : ℝ) ^ m := by
        have h4 : (Finsupp.weight (IsWittSubspaceLePred124 p (m + 1) Finset.univ) a : ℝ) * p ≤ γ * (p : ℝ) ^ m * p := by
          rw [h1, mul_assoc, ← pow_succ]
          exact mul_le_mul_of_nonneg_right h2 (by positivity)
        exact le_of_mul_le_mul_right h4 hp
      have h5 : (Finsupp.weight (IsWittSubspaceLePred124 p (m + 1) Finset.univ) a : ℤ) ≤ ⌊γ * (p : ℝ) ^ m⌋ :=
        Int.le_floor.2 (by exact_mod_cast h3)
      have core_arithmetic_eq_lem_23628 : Finsupp.weight (fun v : ConvexMeasureNs106 (fun _ : ι => m + 1) => (c : ℤ) * (IsWittSubspaceLePred124 p (m + 1) Finset.univ v : ℤ)) a =
          (c : ℤ) * (Finsupp.weight (IsWittSubspaceLePred124 p (m + 1) Finset.univ) a : ℤ) := by
        simp [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, Nat.cast_sum, mul_left_comm]
      rw [core_arithmetic_eq_lem_23628]
      exact mul_le_mul_of_nonneg_left h5 (by positivity)
  refine witt_subspace_mem_lem_288 hmem ?_
  have hf := Int.floor_le (γ * (p : ℝ) ^ m)
  push_cast
  calc (c : ℝ) * ⌊γ * (p : ℝ) ^ m⌋ * p / (p : ℝ) ^ (m + 1) ≤ c * (γ * (p : ℝ) ^ m) * p / (p : ℝ) ^ (m + 1) := by
        gcongr
    _ = c * γ := by field_simp; ring
end General

section h_step_hyp_17618
variable (p : ℕ) [Fact p.Prime] {K : Type} [Field K]

private theorem witt_eq_of_matrix_lem_10 {S : Type} [CommRing S] [Algebra K S] (m N : ℕ) (e : Fin N → ℕ)
    (MatrixLinearNs730 : Matrix (Fin N) (Fin N) (WittVector p K)) (z : ArtinGaloisNs1088 p (Fin (N + 1)) S) (j : Fin N) :
    WittVector.truncate (m + 1)
        (WittVector.map (ev K (fun _ : Fin (N + 1) => m + 1) z : CoreArithmeticNs16 K (fun _ : Fin (N + 1) => m + 1) →+* S)
          (WittVector.map (ev K (fun _ : Fin N => m + 1) (submoduleDef_178 p K m N e) :
              CoreArithmeticNs16 K (fun _ : Fin N => m + 1) →+* CoreArithmeticNs16 K (fun _ : Fin (N + 1) => m + 1))
            (wittMatrixDef_12 p K m N MatrixLinearNs730 j))) =
      WittVector.truncate (m + 1) (∑ k, WittVector.map (algebraMap K S) (MatrixLinearNs730 j k) * (z 0 ^ e k * z k.succ)) := by
  have hu : ∀ k, WittVector.truncate (m + 1)
      (WittVector.map (ev K (fun _ : Fin (N + 1) => m + 1) z : CoreArithmeticNs16 K (fun _ : Fin (N + 1) => m + 1) →+* S)
        (WittVector.map (ev K (fun _ : Fin N => m + 1) (submoduleDef_178 p K m N e) :
            CoreArithmeticNs16 K (fun _ : Fin N => m + 1) →+* CoreArithmeticNs16 K (fun _ : Fin (N + 1) => m + 1))
          (threeSiteGhzOrWittVar p (fun _ : Fin N => m + 1) K k))) = WittVector.truncate (m + 1) (z 0 ^ e k * z k.succ) := by
    intro k
    rw [witt_eq_lem_46 _ (witt_eq_lem_194 (m + 1) (submoduleDef_178 p K m N e) k)]
    simp only [submoduleDef_178, map_mul, map_pow, witt_eq_lem_194]
  have hsum : WittVector.map (ev K (fun _ : Fin (N + 1) => m + 1) z : CoreArithmeticNs16 K (fun _ : Fin (N + 1) => m + 1) →+* S)
        (WittVector.map (ev K (fun _ : Fin N => m + 1) (submoduleDef_178 p K m N e) :
            CoreArithmeticNs16 K (fun _ : Fin N => m + 1) →+* CoreArithmeticNs16 K (fun _ : Fin (N + 1) => m + 1))
          (wittMatrixDef_12 p K m N MatrixLinearNs730 j)) =
      ∑ k, WittVector.map (algebraMap K S) (MatrixLinearNs730 j k) *
        WittVector.map (ev K (fun _ : Fin (N + 1) => m + 1) z : CoreArithmeticNs16 K (fun _ : Fin (N + 1) => m + 1) →+* S)
          (WittVector.map (ev K (fun _ : Fin N => m + 1) (submoduleDef_178 p K m N e) :
              CoreArithmeticNs16 K (fun _ : Fin N => m + 1) →+* CoreArithmeticNs16 K (fun _ : Fin (N + 1) => m + 1))
            (threeSiteGhzOrWittVar p (fun _ : Fin N => m + 1) K k)) := by
    simp only [wittMatrixDef_12, map_sum, map_mul, witt_eq_lem_156, MvPolynomial.algebraMap_eq]
  rw [hsum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, map_mul, hu k]

variable {p}

private theorem witt_subspace_eq_of_witt_matrix_lem {m N : ℕ} (r : ℕ) (e : Fin N → ℕ) (he : ∀ k, e k ≤ r)
    (MatrixLinearNs730 : Matrix (Fin N) (Fin N) (WittVector p K)) (l : Fin N) :
    WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_172 p (fun _ : Fin (N + 1) => m + 1) K (m + 1) Finset.univ) ((r + 1 : ℕ) : ℤ) m
      (ArtinGaloisNs1088.map (ev K (fun _ : Fin N => m + 1) (submoduleDef_178 p K m N e) :
          CoreArithmeticNs16 K (fun _ : Fin N => m + 1) →+* CoreArithmeticNs16 K (fun _ : Fin (N + 1) => m + 1)) (wittMatrixDef_12 p K m N MatrixLinearNs730) l) := by
  show WittJetPolynomials.LinearRecurrenceNs54 _ _ m (WittVector.map _ (∑ k, _))
  rw [map_sum]
  refine WittJetPolynomials.LinearRecurrenceNs54.core_arithmetic_prop_lem_8 fun k _ => ?_
  rw [map_mul, witt_eq_lem_156, MvPolynomial.algebraMap_eq]
  refine (WittJetPolynomials.LinearRecurrenceNs54.mul (witt_mvpoly_poly_prop_lem_2 _ (fun c => WittJetPolynomials.polynomial_rings_mem_lem_514 _ c) m (MatrixLinearNs730 l k)) ?_).core_arithmetic_eq_lem_216 (zero_add _)
  refine witt_eq_lem_76 _ (submoduleDef_178 p K m N e) k ?_
  have h := ((witt_subspace_prop_lem_24 (p := p) (K := K) m (0 : Fin (N + 1))).pow (e k)).mul (witt_subspace_prop_lem_24 (p := p) (K := K) m k.succ)
  refine (h.mono WittSubspaceNs372.mono_mem_lem_16 ?_)
  have := he k
  push_cast
  omega
end h_step_hyp_17618

section H1
variable (p : ℕ) [Fact p.Prime] (N q d t : ℕ) {R : Type} [CommRing R]

theorem witt_subspace_mem_of_witt_matrix_lem_2 {K : Type} [Field K] (m : ℕ) (e : Fin N → ℕ) (he : ∀ k, e k ≤ kappa5 N t)
    (MatrixLinearNs730 : Matrix (Fin N) (Fin N) (WittVector p K)) {Q : CoreArithmeticNs16 K fun _ : Fin N => m + 1} {γ : ℝ}
    (hQ : Q ∈ IsSubmoduleAbsLePred p (fun _ : Fin N => m + 1) K 1 γ) :
    ev K (fun _ : Fin N => m + 1) (submoduleDef_178 p K m N e) (ev K (fun _ : Fin N => m + 1) (wittMatrixDef_12 p K m N MatrixLinearNs730) Q) ∈
      IsSubmoduleAbsLePred p (fun _ : Fin (N + 1) => m + 1) K 1 ((kappa5 N t + 1) * γ) := by
  rw [witt_eq_lem_238 (ev K (fun _ : Fin N => m + 1) (submoduleDef_178 p K m N e)) (wittMatrixDef_12 p K m N MatrixLinearNs730) Q]
  have h := witt_subspace_mem_lem_588 _ (kappa5 N t + 1) (witt_subspace_eq_of_witt_matrix_lem (kappa5 N t) e he MatrixLinearNs730) hQ
  push_cast at h
  exact h

private theorem det_prop_of_witt_matrix_lem (σ : Fin d → (R →+* WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (diff_det_eq_of_matrix_lem_6 : ∀ i f, (σ i (B f).det).coeff 0 ≠ 0) (i : Fin d) (f : Fin q) :
    IsUnit ((B f).map (σ i)).det := by
  have h : ((B f).map (σ i)).det = σ i (B f).det := ((σ i).map_det (B f)).symm
  rw [h]
  exact WittVector.isUnit_of_coeff_zero_ne_zero _ (diff_det_eq_of_matrix_lem_6 i f)

theorem det_coeff_ne_zero_of_witt_matrix_lem_6 (σ : Fin d → (R →+* WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (diff_det_eq_of_matrix_lem_6 : ∀ i f, (σ i (B f).det).coeff 0 ≠ 0) (i : Fin d) (f : Fin q) :
    (wittMatrixWittDef_6 p N q d σ B i f).det.coeff 0 ≠ 0 := by
  intro h0
  have h := congrArg (fun x : WittVector p (MatrixLinearNs370.AlgClosureLoc6 p) => x.coeff 0)
    (Matrix.det_nonsing_inv_mul_det _ (det_prop_of_witt_matrix_lem p N q d σ B diff_det_eq_of_matrix_lem_6 i f))
  simp only [WittVector.mul_coeff_zero, WittVector.one_coeff_zero] at h
  unfold wittMatrixWittDef_6 at h0
  rw [h0, zero_mul] at h
  exact zero_ne_one h

private theorem witt_subspace_eq_of_witt_lem_8 (M : ℤ) (i : Fin d) (g : MatrixLinearStruct60 N q (kappa5 N t))
    (a : Fin (N - 1) → WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)) (k : Fin (N + 1)) :
    WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_172 p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (kappa10 N q t + 1)
      Finset.univ) 1 (kappa10 N q t) (wittDef_86 p N q d t M i g a k) := by
  refine Fin.cases ?_ (fun k => ?_) k
  · simp only [wittDef_86, Fin.cases_zero]
    exact witt_subspace_prop_lem_24 _ _
  · simp only [wittDef_86, Fin.cases_succ]
    exact witt_sum_prop_lem _ (fun c => WittJetPolynomials.polynomial_rings_mem_lem_514 _ c) _ _ fun b => witt_subspace_prop_lem_24 _ _

theorem coeff_mem_of_witt_lem_28 (M : ℤ) (i : Fin d) (g : MatrixLinearStruct60 N q (kappa5 N t))
    (a : Fin (N - 1) → WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)) (k : Fin (N + 1)) {l : ℕ} (hl : l < kappa10 N q t + 1) :
    (wittDef_86 p N q d t M i g a k).coeff l ∈ IsSubmoduleAbsLePred p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1)
      (MatrixLinearNs370.AlgClosureLoc6 p) 1 ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (kappa10 N q t + 1)) := by
  have h := coeff_mem_of_witt_lem_4 (c := 1) (witt_subspace_eq_of_witt_lem_8 p N q d t M i g a k) hl
  rwa [Nat.cast_one, one_mul] at h

theorem coeff_mem_of_witt_lem_32 (i : Fin d) (a : Fin (N - 1) → WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)) (j : Fin N) {l : ℕ}
    (hl : l < kappa10 N q t + 1) :
    (wittDef_84 p N q d t (kappa10 N q t + 1) i a j).coeff l ∈
      IsSubmoduleAbsLePred p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) 1
        ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (kappa10 N q t + 1)) := by
  have h := coeff_mem_of_witt_lem_4 (c := 1)
    (witt_sum_prop_lem _ (fun c => WittJetPolynomials.polynomial_rings_mem_lem_514 _ c) a _ fun b => witt_subspace_prop_lem_24 (p := p) (K := MatrixLinearNs370.AlgClosureLoc6 p) (ι := MatrixLinearNs1618 N q d (kappa5 N t) × Fin d) _ (MatrixLinearNs1618.y b j, i)) hl
  rwa [Nat.cast_one, one_mul] at h

theorem coeff_mem_of_witt_matrix_lem_10 (σ : Fin d → (R →+* WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (M : ℤ) (i : Fin d) (g : MatrixLinearStruct60 N q (kappa5 N t))
    (a : Fin (N - 1) → WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)) (j : Fin N) {l : ℕ} (hl : l < kappa10 N q t + 1) :
    (wittMatrixDef_32 p N q d t σ B M i g a j).coeff l ∈
      submoduleAbsDef_16 p (fun _ : MvpolyPolyMatrixStruct60 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) 1
        ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (kappa10 N q t + 1)) :=
  coeff_mem_of_witt_lem_2
    (witt_sum_prop_lem _ (fun c => WittJetPolynomials.polynomial_rings_mem_lem_514 _ c) _ _ fun k =>
      witt_sum_prop_lem _ (fun c => WittJetPolynomials.polynomial_rings_mem_lem_514 _ c) a _ fun b => witt_subspace_prop_lem_24 (p := p) (K := MatrixLinearNs370.AlgClosureLoc6 p) (ι := MvpolyPolyMatrixStruct60 N q d (kappa5 N t) × Fin d) _ _)
    (witt_sum_prop_lem _ (fun c => WittJetPolynomials.polynomial_rings_mem_lem_514 _ c) _ _ fun k =>
      witt_sum_prop_lem _ (fun c => WittJetPolynomials.polynomial_rings_mem_lem_514 _ c) a _ fun b => witt_subspace_eq_lem_3110 (p := p) (K := MatrixLinearNs370.AlgClosureLoc6 p) (ι := MvpolyPolyMatrixStruct60 N q d (kappa5 N t) × Fin d) _ _) hl

theorem coeff_mem_of_witt_matrix_lem_4 (σ : Fin d → (R →+* WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (M : ℤ) (i : Fin d) (g : MatrixLinearStruct60 N q (kappa5 N t))
    (a : Fin (N - 1) → WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)) (j : Fin N) {l : ℕ} (hl : l < kappa10 N q t + 1) :
    (wittMatrixDef_4 p N q d t σ B M i g a j).coeff l ∈
      IsSubmoduleAbsLePred p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) 1
        ((kappa5 N t + 1) * ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (kappa10 N q t + 1))) := by
  have hX : X (⟨(j, l), hl⟩ : ConvexMeasureNs106 fun _ : Fin N => kappa10 N q t + 1) ∈
      IsSubmoduleAbsLePred p (fun _ : Fin N => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) 1 ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (kappa10 N q t + 1)) := by
    have h := WittJetPolynomials.polynomial_rings_mem_lem_580 (R := MatrixLinearNs370.AlgClosureLoc6 p)
      (fun v : ConvexMeasureNs106 (fun _ : Fin N => kappa10 N q t + 1) => (IsWittSubspaceLePred124 p (kappa10 N q t + 1) Finset.univ v : ℤ)) ⟨(j, l), hl⟩
    have hw : (IsWittSubspaceLePred124 (dep := fun _ : Fin N => kappa10 N q t + 1) p (kappa10 N q t + 1) Finset.univ ⟨(j, l), hl⟩ : ℤ) =
        (p : ℤ) ^ l := by
      simp [IsWittSubspaceLePred124]
    rw [hw] at h
    exact witt_subspace_mem_lem_288 (x := (p : ℤ) ^ l) h (le_of_eq (by push_cast; ring))
  have h1 := witt_subspace_mem_of_witt_matrix_lem_2 p N t (kappa10 N q t) (fun k => (g.2 k : ℕ)) (fun k => Nat.lt_succ_iff.mp (g.2 k).2)
    (wittMatrixWittDef_6 p N q d σ B i g.1) hX
  have h2 := witt_subspace_mem_lem_588 _ 1 (witt_subspace_eq_of_witt_lem_8 p N q d t M i g a) h1
  rw [Nat.cast_one, one_mul] at h2
  have he : (wittMatrixDef_4 p N q d t σ B M i g a j).coeff l =
      ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : Fin (N + 1) => kappa10 N q t + 1) (wittDef_86 p N q d t M i g a)
        (ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : Fin N => kappa10 N q t + 1)
          (submoduleDef_178 p (MatrixLinearNs370.AlgClosureLoc6 p) (kappa10 N q t) N fun k => (g.2 k : ℕ))
          (ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : Fin N => kappa10 N q t + 1)
            (wittMatrixDef_12 p (MatrixLinearNs370.AlgClosureLoc6 p) (kappa10 N q t) N (wittMatrixWittDef_6 p N q d σ B i g.1)) (X ⟨(j, l), hl⟩))) := by
    have hx : ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : Fin N => kappa10 N q t + 1)
        (wittMatrixDef_12 p (MatrixLinearNs370.AlgClosureLoc6 p) (kappa10 N q t) N (wittMatrixWittDef_6 p N q d σ B i g.1)) (X ⟨(j, l), hl⟩) =
        (wittMatrixDef_12 p (MatrixLinearNs370.AlgClosureLoc6 p) (kappa10 N q t) N (wittMatrixWittDef_6 p N q d σ B i g.1) j).coeff l := ideal_eq_lem_354 _ _
    rw [hx]
    simp only [wittMatrixDef_4, ArtinGaloisNs1088.map, WittVector.map_coeff]
    rfl
  rw [he]
  exact h2

private theorem sum_eq_lem_724 {A : Type} [CommRing A] {N n : ℕ} (c : Fin N → A) (β : Fin N → Fin N → A)
    (ideal_iff_lem_78 matrixDef_346 u : A) (e : Fin N → ℕ) (a : Fin n → A) (y : Fin n → Fin N → A) (y' : Fin N → Fin n → A) (j : Fin N)
    (hm : ideal_iff_lem_78 * matrixDef_346 = 1) (h_step_hyp_44044 : ∀ l, ∑ k, c k * β k l = if j = l then 1 else 0) :
    ∑ b, a b * y b j = ∑ k, c k * (u ^ e k * ∑ b, ideal_iff_lem_78 * a b * y' k b) +
      ∑ k, c k * ideal_iff_lem_78 * ∑ b, a b * (matrixDef_346 * ∑ l, β k l * y b l - u ^ e k * y' k b) := by
  have h1 : ∀ k, c k * (u ^ e k * ∑ b, ideal_iff_lem_78 * a b * y' k b) +
      c k * ideal_iff_lem_78 * ∑ b, a b * (matrixDef_346 * ∑ l, β k l * y b l - u ^ e k * y' k b) =
      ∑ b, a b * ∑ l, c k * β k l * y b l := by
    intro k
    have h2 : ∀ b, c k * (u ^ e k * (ideal_iff_lem_78 * a b * y' k b)) +
        c k * ideal_iff_lem_78 * (a b * (matrixDef_346 * ∑ l, β k l * y b l - u ^ e k * y' k b)) = a b * ∑ l, c k * β k l * y b l := by
      intro b
      have hs : ∑ l, c k * β k l * y b l = c k * ∑ l, β k l * y b l := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by ring
      rw [hs]
      linear_combination (c k * a b * ∑ l, β k l * y b l) * hm
    have e1 : c k * (u ^ e k * ∑ b, ideal_iff_lem_78 * a b * y' k b) = ∑ b, c k * (u ^ e k * (ideal_iff_lem_78 * a b * y' k b)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
    have e2 : c k * ideal_iff_lem_78 * ∑ b, a b * (matrixDef_346 * ∑ l, β k l * y b l - u ^ e k * y' k b) =
        ∑ b, c k * ideal_iff_lem_78 * (a b * (matrixDef_346 * ∑ l, β k l * y b l - u ^ e k * y' k b)) := by
      rw [Finset.mul_sum]
    rw [e1, e2, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ => h2 b
  rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun k _ => h1 k, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  have h3 : ∀ l, ∑ k, c k * β k l * y b l = (if j = l then 1 else 0) * y b l := by
    intro l
    rw [← Finset.sum_mul, h_step_hyp_44044 l]
  simp only [h3, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

private theorem witt_eq_of_matrix_lem_2 (σ : Fin d → (R →+* WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (val_fld_3768 : Fin d → Fin q) (M M₀ : ℤ) (combinatoricsGraphDef_306 : ℕ) (j₁ j₂ : Fin N) (i : Fin d)
    (g : MatrixLinearStruct60 N q (kappa5 N t)) (k : Fin N) (b : Fin (N - 1)) :
    wittMatrixDef_30 p N q d t σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ (kappa10 N q t + 1) (wittDef_76 N q d t g k b, i) =
      (M : WittVector p (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1)) ^ kappa5 N t *
          ∑ l, WittVector.map (C : MatrixLinearNs370.AlgClosureLoc6 p →+* CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p)
              fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (σ i (B g.1 k l)) *
            threeSiteGhzOrWittVar p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (MatrixLinearNs1618.y b l, i) -
        threeSiteGhzOrWittVar p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (MatrixLinearNs1618.u g, i) ^ (g.2 k : ℕ) *
          threeSiteGhzOrWittVar p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (MatrixLinearNs1618.y' g k b, i) := by
  simp only [wittMatrixDef_30, mvpolyPolyMatrixDef_46, mvpolyPolyAbsDef_54, wittDef_76, mvpolyPolyMatrixDef_118, eval₂_sub, eval₂_mul, eval₂_pow, eval₂_C, eval₂_X,
    eval₂_sum, RingHom.comp_apply]
  simp only [map_intCast]

private theorem witt_sum_eq_of_matrix_lem_6 (σ : Fin d → (R →+* WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (M : ℤ) (i : Fin d) (g : MatrixLinearStruct60 N q (kappa5 N t))
    (a : Fin (N - 1) → WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)) (j : Fin N) :
    WittVector.truncate (kappa10 N q t + 1) (wittMatrixDef_4 p N q d t σ B M i g a j) =
      WittVector.truncate (kappa10 N q t + 1) (∑ k, WittVector.map (C : MatrixLinearNs370.AlgClosureLoc6 p →+* CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (wittMatrixWittDef_6 p N q d σ B i g.1 j k) *
        (threeSiteGhzOrWittVar p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (MatrixLinearNs1618.u g, i) ^ (g.2 k : ℕ) *
          ∑ b, WittVector.map (C : MatrixLinearNs370.AlgClosureLoc6 p →+* CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (wittDef_98 p N t M) * WittVector.map (C : MatrixLinearNs370.AlgClosureLoc6 p →+* CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (a b) * threeSiteGhzOrWittVar p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (MatrixLinearNs1618.y' g k b, i))) := by
  have h := witt_eq_of_matrix_lem_10 p (kappa10 N q t) N (fun k => (g.2 k : ℕ)) (wittMatrixWittDef_6 p N q d σ B i g.1)
    (wittDef_86 p N q d t M i g a) j
  have e1 : wittMatrixDef_4 p N q d t σ B M i g a j =
      WittVector.map (ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : Fin (N + 1) => kappa10 N q t + 1) (wittDef_86 p N q d t M i g a) :
          CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : Fin (N + 1) => kappa10 N q t + 1) →+* CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1)
        (WittVector.map (ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : Fin N => kappa10 N q t + 1)
            (submoduleDef_178 p (MatrixLinearNs370.AlgClosureLoc6 p) (kappa10 N q t) N fun k => (g.2 k : ℕ)) :
            CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : Fin N => kappa10 N q t + 1) →+* CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : Fin (N + 1) => kappa10 N q t + 1))
          (wittMatrixDef_12 p (MatrixLinearNs370.AlgClosureLoc6 p) (kappa10 N q t) N (wittMatrixWittDef_6 p N q d σ B i g.1) j)) := by
    simp only [wittMatrixDef_4, ArtinGaloisNs1088.map, AlgHom.toRingHom_eq_coe]
  have e2 : ∑ k, WittVector.map (algebraMap (MatrixLinearNs370.AlgClosureLoc6 p) (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1)) (wittMatrixWittDef_6 p N q d σ B i g.1 j k) *
      (wittDef_86 p N q d t M i g a 0 ^ (g.2 k : ℕ) * wittDef_86 p N q d t M i g a k.succ) = ∑ k, WittVector.map (C : MatrixLinearNs370.AlgClosureLoc6 p →+* CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (wittMatrixWittDef_6 p N q d σ B i g.1 j k) *
        (threeSiteGhzOrWittVar p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (MatrixLinearNs1618.u g, i) ^ (g.2 k : ℕ) *
          ∑ b, WittVector.map (C : MatrixLinearNs370.AlgClosureLoc6 p →+* CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (wittDef_98 p N t M) * WittVector.map (C : MatrixLinearNs370.AlgClosureLoc6 p →+* CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (a b) * threeSiteGhzOrWittVar p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (MatrixLinearNs1618.y' g k b, i)) := by
    simp only [wittDef_86, Fin.cases_zero, Fin.cases_succ, MvPolynomial.algebraMap_eq, map_mul]
  rw [e1, h, e2]

private theorem witt_sum_eq_of_matrix_lem_8 (σ : Fin d → (R →+* WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (val_fld_3768 : Fin d → Fin q) (M M₀ : ℤ) (combinatoricsGraphDef_306 : ℕ) (j₁ j₂ : Fin N) (i : Fin d)
    (g : MatrixLinearStruct60 N q (kappa5 N t)) (a : Fin (N - 1) → WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)) (j : Fin N) :
    WittVector.truncate (kappa10 N q t + 1) (wittMatrixDef_34 p N q d t σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ i g a j) =
      WittVector.truncate (kappa10 N q t + 1) (∑ k, WittVector.map (C : MatrixLinearNs370.AlgClosureLoc6 p →+* CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (wittMatrixWittDef_6 p N q d σ B i g.1 j k) * WittVector.map (C : MatrixLinearNs370.AlgClosureLoc6 p →+* CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (wittDef_98 p N t M) *
        ∑ b, WittVector.map (C : MatrixLinearNs370.AlgClosureLoc6 p →+* CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (a b) * ((M : WittVector p (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1)) ^ kappa5 N t *
          ∑ l, WittVector.map (C : MatrixLinearNs370.AlgClosureLoc6 p →+* CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (σ i (B g.1 k l)) * threeSiteGhzOrWittVar p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (MatrixLinearNs1618.y b l, i) -
            threeSiteGhzOrWittVar p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (MatrixLinearNs1618.u g, i) ^ (g.2 k : ℕ) * threeSiteGhzOrWittVar p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (MatrixLinearNs1618.y' g k b, i))) := by
  have h_step_hyp_43844 : WittVector.truncate (kappa10 N q t + 1) (wittMatrixDef_34 p N q d t σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ i g a j) =
      WittVector.truncate (kappa10 N q t + 1)
        (∑ k, WittVector.map (C : MatrixLinearNs370.AlgClosureLoc6 p →+* CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (wittMatrixWittDef_6 p N q d σ B i g.1 j k * wittDef_98 p N t M) *
          ∑ b, WittVector.map (C : MatrixLinearNs370.AlgClosureLoc6 p →+* CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (a b) * wittMatrixDef_30 p N q d t σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ (kappa10 N q t + 1) (wittDef_76 N q d t g k b, i)) := by
    simp only [wittMatrixDef_34, wittMatrixDef_32, ArtinGaloisNs1088.map, AlgHom.toRingHom_eq_coe, map_sum, map_mul, witt_eq_lem_156,
      MvPolynomial.algebraMap_eq, witt_eq_lem_194]
  have matrix_linear_eq_lem_9940 : (∑ k, WittVector.map (C : MatrixLinearNs370.AlgClosureLoc6 p →+* CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (wittMatrixWittDef_6 p N q d σ B i g.1 j k * wittDef_98 p N t M) *
      ∑ b, WittVector.map (C : MatrixLinearNs370.AlgClosureLoc6 p →+* CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (a b) * wittMatrixDef_30 p N q d t σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ (kappa10 N q t + 1) (wittDef_76 N q d t g k b, i)) = ∑ k, WittVector.map (C : MatrixLinearNs370.AlgClosureLoc6 p →+* CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (wittMatrixWittDef_6 p N q d σ B i g.1 j k) * WittVector.map (C : MatrixLinearNs370.AlgClosureLoc6 p →+* CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (wittDef_98 p N t M) *
        ∑ b, WittVector.map (C : MatrixLinearNs370.AlgClosureLoc6 p →+* CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (a b) * ((M : WittVector p (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1)) ^ kappa5 N t *
          ∑ l, WittVector.map (C : MatrixLinearNs370.AlgClosureLoc6 p →+* CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (σ i (B g.1 k l)) * threeSiteGhzOrWittVar p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (MatrixLinearNs1618.y b l, i) -
            threeSiteGhzOrWittVar p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (MatrixLinearNs1618.u g, i) ^ (g.2 k : ℕ) * threeSiteGhzOrWittVar p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (MatrixLinearNs1618.y' g k b, i)) := by
    simp only [map_mul, witt_eq_of_matrix_lem_2]
  rw [h_step_hyp_43844, matrix_linear_eq_lem_9940]

theorem witt_eq_of_matrix_lem_4 (σ : Fin d → (R →+* WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (val_fld_3768 : Fin d → Fin q) (M M₀ : ℤ) (combinatoricsGraphDef_306 : ℕ) (j₁ j₂ : Fin N)
    (hM : ¬ (p : ℤ) ∣ M) (diff_det_eq_of_matrix_lem_6 : ∀ i f, (σ i (B f).det).coeff 0 ≠ 0) (i : Fin d) (g : MatrixLinearStruct60 N q (kappa5 N t))
    (a : Fin (N - 1) → WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)) (j : Fin N) :
    WittVector.truncate (kappa10 N q t + 1) (wittDef_84 p N q d t (kappa10 N q t + 1) i a j) =
      WittVector.truncate (kappa10 N q t + 1)
        ((wittMatrixDef_4 p N q d t σ B M i g a + wittMatrixDef_34 p N q d t σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ i g a) j) := by
  have prop_fld_1538 : (M : WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)).coeff 0 ≠ 0 := by
    have h : (M : WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)).coeff 0 = (M : MatrixLinearNs370.AlgClosureLoc6 p) :=
      map_intCast (WittVector.constantCoeff (p := p) (R := MatrixLinearNs370.AlgClosureLoc6 p)) M
    rw [h]
    exact fun h0 => hM ((CharP.intCast_eq_zero_iff (MatrixLinearNs370.AlgClosureLoc6 p) p M).1 h0)
  have hm : WittVector.map (C : MatrixLinearNs370.AlgClosureLoc6 p →+* CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (wittDef_98 p N t M) * (M : WittVector p (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1)) ^ kappa5 N t = 1 := by
    have h1 : wittDef_98 p N t M * (M : WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)) ^ kappa5 N t = 1 :=
      Ring.inverse_mul_cancel _ ((WittVector.isUnit_of_coeff_zero_ne_zero _ prop_fld_1538).pow _)
    have h2 := congrArg (WittVector.map (p := p) (C : MatrixLinearNs370.AlgClosureLoc6 p →+* CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1)) h1
    rwa [map_mul, map_pow, map_intCast, map_one] at h2
  have h_step_hyp_44044 : ∀ l, ∑ k, WittVector.map (C : MatrixLinearNs370.AlgClosureLoc6 p →+* CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (wittMatrixWittDef_6 p N q d σ B i g.1 j k) * WittVector.map (C : MatrixLinearNs370.AlgClosureLoc6 p →+* CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (σ i (B g.1 k l)) = if j = l then 1 else 0 := by
    intro l
    have hinv : wittMatrixWittDef_6 p N q d σ B i g.1 * (B g.1).map (σ i) = 1 :=
      Matrix.nonsing_inv_mul _ (det_prop_of_witt_matrix_lem p N q d σ B diff_det_eq_of_matrix_lem_6 i g.1)
    have h := congrArg (fun A => WittVector.map (C : MatrixLinearNs370.AlgClosureLoc6 p →+* CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (A j l)) hinv
    simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.one_apply, map_sum, map_mul] at h
    rw [h]
    split_ifs <;> simp
  have key : wittDef_84 p N q d t (kappa10 N q t + 1) i a j = (∑ k, WittVector.map (C : MatrixLinearNs370.AlgClosureLoc6 p →+* CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (wittMatrixWittDef_6 p N q d σ B i g.1 j k) *
        (threeSiteGhzOrWittVar p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (MatrixLinearNs1618.u g, i) ^ (g.2 k : ℕ) *
          ∑ b, WittVector.map (C : MatrixLinearNs370.AlgClosureLoc6 p →+* CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (wittDef_98 p N t M) * WittVector.map (C : MatrixLinearNs370.AlgClosureLoc6 p →+* CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (a b) * threeSiteGhzOrWittVar p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (MatrixLinearNs1618.y' g k b, i))) + (∑ k, WittVector.map (C : MatrixLinearNs370.AlgClosureLoc6 p →+* CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (wittMatrixWittDef_6 p N q d σ B i g.1 j k) * WittVector.map (C : MatrixLinearNs370.AlgClosureLoc6 p →+* CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (wittDef_98 p N t M) *
        ∑ b, WittVector.map (C : MatrixLinearNs370.AlgClosureLoc6 p →+* CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (a b) * ((M : WittVector p (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1)) ^ kappa5 N t *
          ∑ l, WittVector.map (C : MatrixLinearNs370.AlgClosureLoc6 p →+* CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (σ i (B g.1 k l)) * threeSiteGhzOrWittVar p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (MatrixLinearNs1618.y b l, i) -
            threeSiteGhzOrWittVar p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (MatrixLinearNs1618.u g, i) ^ (g.2 k : ℕ) * threeSiteGhzOrWittVar p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (MatrixLinearNs1618.y' g k b, i))) := by
    simp only [wittDef_84]
    exact sum_eq_lem_724 (fun k => WittVector.map (C : MatrixLinearNs370.AlgClosureLoc6 p →+* CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (wittMatrixWittDef_6 p N q d σ B i g.1 j k)) (fun k l => WittVector.map (C : MatrixLinearNs370.AlgClosureLoc6 p →+* CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (σ i (B g.1 k l)))
      (WittVector.map (C : MatrixLinearNs370.AlgClosureLoc6 p →+* CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (wittDef_98 p N t M)) ((M : WittVector p (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1)) ^ kappa5 N t) (threeSiteGhzOrWittVar p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (MatrixLinearNs1618.u g, i)) (fun k => (g.2 k : ℕ))
      (fun b => WittVector.map (C : MatrixLinearNs370.AlgClosureLoc6 p →+* CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (a b)) (fun b l => threeSiteGhzOrWittVar p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (MatrixLinearNs1618.y b l, i)) (fun k b => threeSiteGhzOrWittVar p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (MatrixLinearNs1618.y' g k b, i)) j hm h_step_hyp_44044
  rw [key, Pi.add_apply, map_add, map_add, witt_sum_eq_of_matrix_lem_6, witt_sum_eq_of_matrix_lem_8]

private theorem witt_sum_eq_lem {K : Type} [Field K] {ι ι' κ : Type} [Fintype κ] (dep : ι → ℕ) (h_step_hyp_6540 : ι' → ℕ)
    (z : ArtinGaloisNs1088 p ι (CoreArithmeticNs16 K h_step_hyp_6540)) (c : κ → WittVector p K) (w : κ → WittVector p (CoreArithmeticNs16 K dep)) :
    WittVector.map (ev K dep z : CoreArithmeticNs16 K dep →+* CoreArithmeticNs16 K h_step_hyp_6540) (∑ b, WittVector.map (C : K →+* CoreArithmeticNs16 K dep) (c b) * w b) =
      ∑ b, WittVector.map (C : K →+* CoreArithmeticNs16 K h_step_hyp_6540) (c b) * WittVector.map (ev K dep z : CoreArithmeticNs16 K dep →+* CoreArithmeticNs16 K h_step_hyp_6540) (w b) := by
  simp only [map_sum, map_mul, witt_eq_lem_156, MvPolynomial.algebraMap_eq]

private theorem witt_subspace_eq_of_witt_matrix_lem_24 (σ : Fin d → (R →+* WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (val_fld_3768 : Fin d → Fin q) (M M₀ : ℤ) (combinatoricsGraphDef_306 : ℕ) (j₁ j₂ : Fin N) (i : Fin d)
    (g : MatrixLinearStruct60 N q (kappa5 N t)) (k : Fin N) (b : Fin (N - 1)) :
    WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_172 p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (kappa10 N q t + 1)
      Finset.univ) ((kappa5 N t + 1 : ℕ) : ℤ) (kappa10 N q t)
      (wittMatrixDef_30 p N q d t σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ (kappa10 N q t + 1) (wittDef_76 N q d t g k b, i)) := by
  rw [witt_eq_of_matrix_lem_2, sub_eq_add_neg]
  have hM' : WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_172 p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p)
      (kappa10 N q t + 1) Finset.univ) 0 (kappa10 N q t)
      (M : WittVector p (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1)) := by
    rw [← map_intCast (WittVector.map (p := p) (C : MatrixLinearNs370.AlgClosureLoc6 p →+* CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p)
      fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1)) M]
    exact witt_mvpoly_poly_prop_lem_2 _ (fun c => WittJetPolynomials.polynomial_rings_mem_lem_514 _ c) _ _
  have h1 := (hM'.pow (kappa5 N t)).mul (witt_sum_prop_lem _ (fun c => WittJetPolynomials.polynomial_rings_mem_lem_514 _ c)
    (fun l => σ i (B g.1 k l)) _ fun l => witt_subspace_prop_lem_24 (p := p) (K := MatrixLinearNs370.AlgClosureLoc6 p) (ι := MatrixLinearNs1618 N q d (kappa5 N t) × Fin d) (kappa10 N q t) (MatrixLinearNs1618.y b l, i))
  have h2 := ((witt_subspace_prop_lem_24 (p := p) (K := MatrixLinearNs370.AlgClosureLoc6 p) (ι := MatrixLinearNs1618 N q d (kappa5 N t) × Fin d) (kappa10 N q t) (MatrixLinearNs1618.u g, i)).pow (g.2 k : ℕ)).mul
    (witt_subspace_prop_lem_24 (p := p) (K := MatrixLinearNs370.AlgClosureLoc6 p) (ι := MatrixLinearNs1618 N q d (kappa5 N t) × Fin d) (kappa10 N q t) (MatrixLinearNs1618.y' g k b, i))
  have hg : (g.2 k : ℕ) ≤ kappa5 N t := Nat.lt_succ_iff.mp (g.2 k).2
  refine (h1.mono WittSubspaceNs372.mono_mem_lem_16 ?_).add (h2.mono WittSubspaceNs372.mono_mem_lem_16 ?_).mvpoly_poly_eq_lem_14
  · push_cast
    omega
  · push_cast
    omega

theorem coeff_mem_of_witt_matrix_lem_6 (σ : Fin d → (R →+* WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (val_fld_3768 : Fin d → Fin q) (M M₀ : ℤ) (combinatoricsGraphDef_306 : ℕ) (j₁ j₂ : Fin N) (i : Fin d)
    (g : MatrixLinearStruct60 N q (kappa5 N t)) (a : Fin (N - 1) → WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)) (j : Fin N) {l : ℕ}
    (hl : l < kappa10 N q t + 1) :
    (wittMatrixDef_34 p N q d t σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ i g a j).coeff l ∈
      IsSubmoduleAbsLePred p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) 1
        ((kappa5 N t + 1) * ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (kappa10 N q t + 1))) := by
  have hz : WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_172 p (fun _ : MatrixLinearNs1618 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p)
      (kappa10 N q t + 1) Finset.univ) ((kappa5 N t + 1 : ℕ) : ℤ) (kappa10 N q t)
      (wittMatrixDef_34 p N q d t σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ i g a j) := by
    simp only [wittMatrixDef_34, wittMatrixDef_32, ArtinGaloisNs1088.map, AlgHom.toRingHom_eq_coe, witt_sum_eq_lem]
    exact witt_sum_prop_lem _ (fun c => WittJetPolynomials.polynomial_rings_mem_lem_514 _ c) _ _ fun k =>
      witt_sum_prop_lem _ (fun c => WittJetPolynomials.polynomial_rings_mem_lem_514 _ c) a _ fun b =>
        witt_eq_lem_76 _ _ _ (witt_subspace_eq_of_witt_matrix_lem_24 p N q d t σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ i g k b)
  have h := coeff_mem_of_witt_lem_4 hz hl
  push_cast at h
  exact h
end H1

end Arithmetic2.Roth.Subspace2
