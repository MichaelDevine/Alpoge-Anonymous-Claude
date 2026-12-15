import Proofs.WittSubspace.WittSubspaceFieldNsWitt22
import Proofs.WittSubspace.WittSubspaceNs372PrimeEqPred54
import Proofs.WittSubspace.WittSubspaceNs1048IdealEq354
import Proofs.WittSubspace.WittSubspaceNs882WittSubspace22
import Foundations.WittJets.WittJetPolynomialsPolynomialRingsEq

noncomputable section
namespace ExplicitBounds.WittSubspaceNs696.WittSubspaceFieldNs
open Arithmetic2 Arithmetic2.Roth Arithmetic2.Roth.Subspace2
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2

section General
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

private theorem witt_eq_lem_194 {ι S : Type} [CommRing S] [Algebra K S] (n : ℕ) (z : ArtinGaloisNs1088 p ι S)
    (l : ι) :
    WittVector.truncate n (WittVector.map (ev K (fun _ : ι => n) z : CoreArithmeticNs16 K (fun _ : ι => n) →+* S)
      (threeSiteGhzOrWittVar p (fun _ : ι => n) K l)) = WittVector.truncate n (z l) := by
  refine WittSubspaceNs882.witt_coeff_iff_lem_8.2 fun j hj => ?_
  rw [WittVector.map_coeff]
  show ev K (fun _ : ι => n) z ((threeSiteGhzOrWittVar p (fun _ : ι => n) K l).coeff j) = _
  rw [show (threeSiteGhzOrWittVar p (fun _ : ι => n) K l).coeff j =
      X (⟨(l, j), hj⟩ : ConvexMeasureNs106 fun _ : ι => n) from dif_pos hj]
  exact ideal_eq_lem_354 z _

private theorem witt_eq_lem_156 {ι S : Type} [CommRing S] [Algebra K S] (dep : ι → ℕ) (z : ArtinGaloisNs1088 p ι S)
    (c : WittVector p K) :
    WittVector.map (ev K dep z : CoreArithmeticNs16 K dep →+* S) (WittVector.map (C : K →+* CoreArithmeticNs16 K dep) c) =
      WittVector.map (algebraMap K S) c := by
  refine WittVector.ext fun j => ?_
  rw [WittVector.map_coeff, WittVector.map_coeff, WittVector.map_coeff]
  exact aeval_C _ _

private theorem witt_mvpoly_poly_prop_lem_2 {ι : Type} {dep : ι → ℕ} (Φ : WittJetPolynomials.FilteredRingGrading (CoreArithmeticNs16 K dep))
    (hΦ : ∀ c : K, C c ∈ Φ.F 0) (m : ℕ)
    (c : WittVector p K) : WittJetPolynomials.LinearRecurrenceNs54 Φ 0 m (WittVector.map (C : K →+* CoreArithmeticNs16 K dep) c) := fun j _ => by
  rw [WittVector.map_coeff, zero_mul]
  exact hΦ _

private theorem witt_sum_prop_lem {ι κ : Type} [Fintype κ] {dep : ι → ℕ} (Φ : WittJetPolynomials.FilteredRingGrading (CoreArithmeticNs16 K dep))
    (hΦ : ∀ c : K, C c ∈ Φ.F 0) {γ : ℤ} {m : ℕ} (c : κ → WittVector p K)
    (w : κ → WittVector p (CoreArithmeticNs16 K dep))
    (hw : ∀ b, WittJetPolynomials.LinearRecurrenceNs54 Φ γ m (w b)) : WittJetPolynomials.LinearRecurrenceNs54 Φ γ m
        (∑ b, WittVector.map (C : K →+* CoreArithmeticNs16 K dep) (c b) * w b) :=
  WittJetPolynomials.LinearRecurrenceNs54.core_arithmetic_prop_lem_8 fun b _ => ((witt_mvpoly_poly_prop_lem_2 Φ hΦ m (c b)).mul (hw b)).core_arithmetic_eq_lem_216 (zero_add γ)

private theorem witt_eq_lem_76 {ι ι' : Type} {h_step_hyp_6540 : ι' → ℕ} (Φ : WittJetPolynomials.FilteredRingGrading (CoreArithmeticNs16 K h_step_hyp_6540))
    {γ : ℤ} {m : ℕ}
    (z : ArtinGaloisNs1088 p ι (CoreArithmeticNs16 K h_step_hyp_6540)) (l : ι) (h : WittJetPolynomials.LinearRecurrenceNs54 Φ γ m (z l)) :
    WittJetPolynomials.LinearRecurrenceNs54 Φ γ m (WittVector.map (ev K (fun _ : ι => m + 1) z :
        CoreArithmeticNs16 K (fun _ : ι => m + 1) →+* CoreArithmeticNs16 K h_step_hyp_6540)
      (threeSiteGhzOrWittVar p (fun _ : ι => m + 1) K l)) := fun j hj => by
  rw [WittSubspaceNs882.witt_coeff_iff_lem_8.1 (witt_eq_lem_194 (m + 1) z l) j (Nat.lt_succ_of_le hj)]
  exact h j hj

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private theorem witt_subspace_prop_lem_24 (m : ℕ) (l : ι) :
    WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_172 p (fun _ : ι => m + 1) K (m + 1) Finset.univ) 1 m
        (threeSiteGhzOrWittVar p (fun _ : ι => m + 1) K l) :=
  (witt_subspace_mem_lem_172 (p := p) (dep := fun _ : ι => m + 1) (K := K) Finset.univ l m).core_arithmetic_eq_lem_216 (by simp)

private theorem witt_subspace_eq_lem_3110 (m : ℕ) (l : ι) :
    WittJetPolynomials.LinearRecurrenceNs54 (WittJetPolynomials.mvpolyPolyDef_300 K fun v : ConvexMeasureNs106 (fun _ : ι => m + 1) =>
        -(IsWittSubspaceLePred124 p (m + 1) Finset.univ v : ℤ)) (-1) m
      (threeSiteGhzOrWittVar p (fun _ : ι => m + 1) K l) := by
  intro j hj
  have hj' : j < m + 1 := Nat.lt_succ_of_le hj
  rw [show (threeSiteGhzOrWittVar p (fun _ : ι => m + 1) K l).coeff j =
      X (⟨(l, j), hj'⟩ : ConvexMeasureNs106 fun _ : ι => m + 1) from dif_pos hj']
  have h := WittJetPolynomials.polynomial_rings_mem_lem_580 (R := K) (fun v : ConvexMeasureNs106 (fun _ : ι => m + 1) =>
      -(IsWittSubspaceLePred124 p (m + 1) Finset.univ v : ℤ))
    ⟨(l, j), hj'⟩
  have hw : (-(IsWittSubspaceLePred124 (dep := fun _ : ι => m + 1) p (m + 1) Finset.univ ⟨(l, j), hj'⟩ : ℤ)) =
      -1 * (p : ℤ) ^ j := by
    simp [IsWittSubspaceLePred124]
  rwa [hw] at h

private theorem witt_subspace_mem_lem_288 {m : ℕ} {P : CoreArithmeticNs16 K fun _ : ι => m + 1} {x : ℤ} {γ : ℝ}
    (hP : P ∈ (wittSubspaceDef_172 p (fun _ : ι => m + 1) K (m + 1) Finset.univ).F x)
    (hx : (x : ℝ) * p / (p : ℝ) ^ (m + 1) ≤ γ) :
    P ∈ IsSubmoduleAbsLePred p (fun _ : ι => m + 1) K 1 γ := by
  have h := WittSubspaceNs372.matrix_linear_mem_lem_2724 (p := p) (fun _ => le_rfl) hP
  simp only [WittSubspaceNs372.witt_subspace_eq_lem_980] at h
  exact supp_iff_lem_50.2 fun a ha => (supp_iff_lem_50.1 h a ha).trans hx

private theorem coeff_mem_of_witt_lem_4 {m : ℕ} {z : WittVector p (CoreArithmeticNs16 K fun _ : ι => m + 1)} {c : ℕ}
    (hz : WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_172 p (fun _ : ι => m + 1) K (m + 1) Finset.univ) (c : ℤ) m z) {l : ℕ}
    (hl : l < m + 1) :
    z.coeff l ∈ IsSubmoduleAbsLePred p (fun _ : ι => m + 1) K 1 (c * ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (m + 1))) :=
  witt_subspace_mem_lem_288 (hz l (Nat.le_of_lt_succ hl)) (le_of_eq (by push_cast; ring))

private theorem coeff_mem_of_witt_lem_2 {m : ℕ} {z : WittVector p (CoreArithmeticNs16 K fun _ : ι => m + 1)}
    (hu : WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_172 p (fun _ : ι => m + 1) K (m + 1) Finset.univ) 1 m z)
    (hd : WittJetPolynomials.LinearRecurrenceNs54 (WittJetPolynomials.mvpolyPolyDef_300 K fun v : ConvexMeasureNs106 (fun _ : ι => m + 1) =>
        -(IsWittSubspaceLePred124 p (m + 1) Finset.univ v : ℤ)) (-1) m z)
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
  have hw : Finsupp.weight (IsWittSubspaceLePred124 p (m + 1) Finset.univ) a = p ^ l :=
      le_antisymm (h_eq_hyp_8490 a ha) (h2' a ha)
  have h3 := witt_subspace_eq_lem_3468 (p := p) (dep := fun _ : ι => m + 1) (n := m + 1)
      (fun _ => le_rfl) Finset.univ a
  simp only [WittSubspaceNs372.witt_subspace_eq_lem_980, hw] at h3
  push_cast at h3
  rw [eq_div_iff (by positivity), pow_succ]
  linear_combination (-1 : ℝ) * h3

end General

section Points
variable (p : ℕ) [Fact p.Prime] (N q d t : ℕ) {R : Type} [CommRing R]

private theorem det_prop_of_witt_matrix_lem (σ : Fin d → (R →+* WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (diff_det_eq_of_matrix_lem_6 : ∀ i f, (σ i (B f).det).coeff 0 ≠ 0) (i : Fin d)
    (f : Fin q) :
    IsUnit ((B f).map (σ i)).det := by
  have h : ((B f).map (σ i)).det = σ i (B f).det := ((σ i).map_det (B f)).symm
  rw [h]
  exact WittVector.isUnit_of_coeff_zero_ne_zero _ (diff_det_eq_of_matrix_lem_6 i f)

theorem det_coeff_ne_zero_of_witt_matrix_lem (σ : Fin d → (R →+* WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (diff_det_eq_of_matrix_lem_6 : ∀ i f, (σ i (B f).det).coeff 0 ≠ 0) (i : Fin d)
    (f : Fin q) :
    (wittMatrixWittDef_2 p N q d σ B i f).det.coeff 0 ≠ 0 := by
  intro h0
  have h := congrArg (fun x : WittVector p (MatrixLinearNs370.AlgClosureLoc6 p) => x.coeff 0)
    (Matrix.det_nonsing_inv_mul_det _ (det_prop_of_witt_matrix_lem p N q d σ B diff_det_eq_of_matrix_lem_6 i f))
  simp only [WittVector.mul_coeff_zero, WittVector.one_coeff_zero] at h
  unfold wittMatrixWittDef_2 at h0
  rw [h0, zero_mul] at h
  exact zero_ne_one h

private theorem witt_subspace_eq_of_witt_lem_18 (M : ℤ) (i : Fin d) (g : Fin q)
    (a : Fin (N - 1) → WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)) (k : Fin N) :
    WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_172 p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (coreArithmeticDef_1244 N q t + 1)
      Finset.univ) 1 (coreArithmeticDef_1244 N q t) (wittDef_8 p N q d t M i g a k) :=
  witt_sum_prop_lem _ (fun c => WittJetPolynomials.polynomial_rings_mem_lem_514 _ c) _ _ fun b => witt_subspace_prop_lem_24 _ _

theorem coeff_mem_of_witt_lem_12 (M : ℤ) (i : Fin d) (g : Fin q)
    (a : Fin (N - 1) → WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)) (k : Fin N) {l : ℕ} (hl : l < coreArithmeticDef_1244 N q t + 1) :
    (wittDef_8 p N q d t M i g a k).coeff l ∈ IsSubmoduleAbsLePred p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1)
      (MatrixLinearNs370.AlgClosureLoc6 p) 1 ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (coreArithmeticDef_1244 N q t + 1)) := by
  have h := coeff_mem_of_witt_lem_4 (c := 1) (witt_subspace_eq_of_witt_lem_18 p N q d t M i g a k) hl
  rwa [Nat.cast_one, one_mul] at h

theorem coeff_mem_of_witt_matrix_lem_20 {K : Type} [Field K] {m : ℕ}
    (MatrixLinearNs730 : Matrix (Fin N) (Fin N) (WittVector p K)) (k : Fin N) {l : ℕ}
    (hl : l < m + 1) :
    (wittMatrixDef_12 p K m N MatrixLinearNs730 k).coeff l ∈ IsSubmoduleAbsLePred p (fun _ : Fin N => m + 1) K 1
        ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (m + 1)) := by
  have h := coeff_mem_of_witt_lem_4 (c := 1)
    (witt_sum_prop_lem _ (fun c => WittJetPolynomials.polynomial_rings_mem_lem_514 _ c) (MatrixLinearNs730 k) _ fun b =>
        witt_subspace_prop_lem_24 (p := p) (K := K) m b) hl
  rwa [Nat.cast_one, one_mul] at h

theorem coeff_mem_of_witt_lem_10 (i : Fin d) (a : Fin (N - 1) → WittVector p (MatrixLinearNs370.AlgClosureLoc6 p))
    (j : Fin N) {l : ℕ}
    (hl : l < coreArithmeticDef_1244 N q t + 1) :
    (wittDef_112 p N q d (coreArithmeticDef_1244 N q t + 1) i a j).coeff l ∈
      IsSubmoduleAbsLePred p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) 1
        ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (coreArithmeticDef_1244 N q t + 1)) := by
  have h := coeff_mem_of_witt_lem_4 (c := 1)
    (witt_sum_prop_lem _ (fun c => WittJetPolynomials.polynomial_rings_mem_lem_514 _ c) a _ fun b =>
        witt_subspace_prop_lem_24 (p := p) (K := MatrixLinearNs370.AlgClosureLoc6 p) (ι := MatrixLinearNs966 N q d × Fin d) _ (MatrixLinearNs966.y b j, i)) hl
  rwa [Nat.cast_one, one_mul] at h

theorem coeff_mem_of_witt_matrix_lem (σ : Fin d → (R →+* WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (M : ℤ) (i : Fin d) (g : Fin q)
    (a : Fin (N - 1) → WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)) (j : Fin N) {l : ℕ} (hl : l < coreArithmeticDef_1244 N q t + 1) :
    (wittMatrixDef_2 p N q d t σ B M i g a j).coeff l ∈
      submoduleAbsDef_16 p (fun _ : MatrixLinearStruct120 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) 1
        ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (coreArithmeticDef_1244 N q t + 1)) :=
  coeff_mem_of_witt_lem_2
    (witt_sum_prop_lem _ (fun c => WittJetPolynomials.polynomial_rings_mem_lem_514 _ c) _ _ fun k =>
      witt_sum_prop_lem _ (fun c => WittJetPolynomials.polynomial_rings_mem_lem_514 _ c) a _ fun b =>
          witt_subspace_prop_lem_24 (p := p) (K := MatrixLinearNs370.AlgClosureLoc6 p) (ι := MatrixLinearStruct120 N q d × Fin d) _ _)
    (witt_sum_prop_lem _ (fun c => WittJetPolynomials.polynomial_rings_mem_lem_514 _ c) _ _ fun k =>
      witt_sum_prop_lem _ (fun c => WittJetPolynomials.polynomial_rings_mem_lem_514 _ c) a _ fun b =>
          witt_subspace_eq_lem_3110 (p := p) (K := MatrixLinearNs370.AlgClosureLoc6 p) (ι := MatrixLinearStruct120 N q d × Fin d) _ _) hl

private theorem witt_sum_eq_lem {K : Type} [Field K] {ι ι' κ : Type} [Fintype κ] (dep : ι → ℕ)
    (h_step_hyp_6540 : ι' → ℕ)
    (z : ArtinGaloisNs1088 p ι (CoreArithmeticNs16 K h_step_hyp_6540)) (c : κ → WittVector p K) (w : κ → WittVector p (CoreArithmeticNs16 K dep)) :
    WittVector.map (ev K dep z : CoreArithmeticNs16 K dep →+* CoreArithmeticNs16 K h_step_hyp_6540)
        (∑ b, WittVector.map (C : K →+* CoreArithmeticNs16 K dep) (c b) * w b) =
      ∑ b, WittVector.map (C : K →+* CoreArithmeticNs16 K h_step_hyp_6540) (c b) * WittVector.map
          (ev K dep z : CoreArithmeticNs16 K dep →+* CoreArithmeticNs16 K h_step_hyp_6540) (w b) := by
  simp only [map_sum, map_mul, witt_eq_lem_156, MvPolynomial.algebraMap_eq]

theorem coeff_mem_of_witt_matrix_lem_2 (σ : Fin d → (R →+* WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (M : ℤ) (i : Fin d) (g : Fin q)
    (a : Fin (N - 1) → WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)) (j : Fin N) {l : ℕ} (hl : l < coreArithmeticDef_1244 N q t + 1) :
    (wittMatrixDef_18 p N q d t σ B M i g a j).coeff l ∈
      IsSubmoduleAbsLePred p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) 1
        ((prod_eq_lem_196 N q t + 1) * ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (coreArithmeticDef_1244 N q t + 1))) := by
  have hz : WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_172 p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p)
      (coreArithmeticDef_1244 N q t + 1) Finset.univ)
      ((prod_eq_lem_196 N q t + 1 : ℕ) : ℤ) (coreArithmeticDef_1244 N q t) (wittMatrixDef_18 p N q d t σ B M i g a j) := by
    simp only [wittMatrixDef_18, wittMatrixDef_12, ArtinGaloisNs1088.map, AlgHom.toRingHom_eq_coe, witt_sum_eq_lem]
    exact witt_sum_prop_lem _ (fun c => WittJetPolynomials.polynomial_rings_mem_lem_514 _ c) _ _ fun k => witt_eq_lem_76 _ _ _
      ((((witt_subspace_prop_lem_24 _ _).pow _).mul (witt_subspace_eq_of_witt_lem_18 p N q d t M i g a k)).core_arithmetic_eq_lem_216
          (by push_cast; ring))
  have h := coeff_mem_of_witt_lem_4 hz hl
  push_cast at h
  exact h

private theorem sum_eq_lem_724 {A : Type} [CommRing A] {N n : ℕ} (c : Fin N → A)
    (β : Fin N → Fin N → A)
    (ideal_iff_lem_78 matrixDef_346 : A) (u : Fin N → A) (a : Fin n → A) (y : Fin n → Fin N → A) (y' : Fin N → Fin n → A)
    (j : Fin N)
    (hm : ideal_iff_lem_78 * matrixDef_346 = 1) (h_step_hyp_44044 : ∀ l, ∑ k, c k * β k l = if j = l then 1 else 0) :
    ∑ b, a b * y b j = ∑ k, c k * (u k * ∑ b, ideal_iff_lem_78 * a b * y' k b) +
      ∑ k, c k * ideal_iff_lem_78 * ∑ b, a b * (matrixDef_346 * ∑ l, β k l * y b l - u k * y' k b) := by
  have h1 : ∀ k, c k * (u k * ∑ b, ideal_iff_lem_78 * a b * y' k b) +
      c k * ideal_iff_lem_78 * ∑ b, a b * (matrixDef_346 * ∑ l, β k l * y b l - u k * y' k b) =
      ∑ b, a b * ∑ l, c k * β k l * y b l := by
    intro k
    have h2 : ∀ b, c k * (u k * (ideal_iff_lem_78 * a b * y' k b)) +
        c k * ideal_iff_lem_78 * (a b * (matrixDef_346 * ∑ l, β k l * y b l - u k * y' k b)) = a b * ∑ l,
            c k * β k l * y b l := by
      intro b
      have hs : ∑ l, c k * β k l * y b l = c k * ∑ l, β k l * y b l := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by ring
      rw [hs]
      linear_combination (c k * a b * ∑ l, β k l * y b l) * hm
    have e1 : c k * (u k * ∑ b, ideal_iff_lem_78 * a b * y' k b) = ∑ b, c k * (u k * (ideal_iff_lem_78 * a b * y' k b)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
    have e2 : c k * ideal_iff_lem_78 * ∑ b, a b * (matrixDef_346 * ∑ l, β k l * y b l - u k * y' k b) =
        ∑ b, c k * ideal_iff_lem_78 * (a b * (matrixDef_346 * ∑ l, β k l * y b l - u k * y' k b)) := by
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

private theorem witt_sum_eq_of_matrix_lem_10 (σ : Fin d → (R →+* WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (val_fld_3768 : Fin d → Fin q) (M M₀ : ℤ) (combinatoricsGraphDef_306 : ℕ) (j₁ j₂ : Fin N)
    (i : Fin d)
    (g : Fin q) (k : Fin N) (b : Fin (N - 1)) :
    wittMatrixDef_28 p N q d t σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ (coreArithmeticDef_1244 N q t + 1) (wittDef_22 N q d g k b, i) =
      (M : WittVector p (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1)) ^ prod_eq_lem_196 N q t *
          ∑ l, WittVector.map (C : MatrixLinearNs370.AlgClosureLoc6 p →+* CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p)
              fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (σ i (B g k l)) *
            threeSiteGhzOrWittVar p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (MatrixLinearNs966.y b l, i) -
        threeSiteGhzOrWittVar p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p)
                (MatrixLinearNs966.u g k, i) ^ prod_eq_lem_196 N q t *
          threeSiteGhzOrWittVar p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (MatrixLinearNs966.y' g k b, i) := by
  simp only [wittMatrixDef_28, mvpolyPolyMatrixDef_64, mvpolyPolyAbsDef_72, wittDef_22, monoDef_8, eval₂_sub, eval₂_mul, eval₂_pow, eval₂_C, eval₂_X,
    eval₂_sum, RingHom.comp_apply]
  simp only [map_intCast]

private theorem witt_sum_eq_of_matrix_lem_12 (σ : Fin d → (R →+* WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (M : ℤ) (i : Fin d) (g : Fin q)
    (a : Fin (N - 1) → WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)) (j : Fin N) :
    WittVector.truncate (coreArithmeticDef_1244 N q t + 1) (wittMatrixDef_18 p N q d t σ B M i g a j) =
      WittVector.truncate (coreArithmeticDef_1244 N q t + 1) (∑ k,
          WittVector.map (C : MatrixLinearNs370.AlgClosureLoc6 p →+* CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : MatrixLinearNs966 N q d × Fin d =>
              coreArithmeticDef_1244 N q t + 1) (wittMatrixWittDef_2 p N q d σ B i g j k) *
        (threeSiteGhzOrWittVar p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p)
            (MatrixLinearNs966.u g k, i) ^ prod_eq_lem_196 N q t *
          ∑ b, WittVector.map (C : MatrixLinearNs370.AlgClosureLoc6 p →+* CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ :
              MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (wittDef_100 p N q t M) * WittVector.map
                      (C : MatrixLinearNs370.AlgClosureLoc6 p →+* CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : MatrixLinearNs966 N q d × Fin d =>
                          coreArithmeticDef_1244 N q t + 1) (a b) * threeSiteGhzOrWittVar p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1)
                              (MatrixLinearNs370.AlgClosureLoc6 p) (MatrixLinearNs966.y' g k b, i))) := by
  simp only [wittMatrixDef_18, wittMatrixDef_12, ArtinGaloisNs1088.map, AlgHom.toRingHom_eq_coe, witt_sum_eq_lem]
  simp only [map_sum (WittVector.truncate _), map_mul (WittVector.truncate _), witt_eq_lem_194,
      wittDef_8,
    map_mul (WittVector.map _)]

private theorem witt_sum_eq_of_matrix_lem_2 (σ : Fin d → (R →+* WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (val_fld_3768 : Fin d → Fin q) (M M₀ : ℤ) (combinatoricsGraphDef_306 : ℕ) (j₁ j₂ : Fin N)
    (i : Fin d)
    (g : Fin q) (a : Fin (N - 1) → WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)) (j : Fin N) :
    WittVector.truncate (coreArithmeticDef_1244 N q t + 1) (wittMatrixDef_16 p N q d t σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ i g a j) =
      WittVector.truncate (coreArithmeticDef_1244 N q t + 1) (∑ k,
          WittVector.map (C : MatrixLinearNs370.AlgClosureLoc6 p →+* CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : MatrixLinearNs966 N q d × Fin d =>
              coreArithmeticDef_1244 N q t + 1) (wittMatrixWittDef_2 p N q d σ B i g j k) * WittVector.map
                  (C : MatrixLinearNs370.AlgClosureLoc6 p →+* CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : MatrixLinearNs966 N q d × Fin d =>
                      coreArithmeticDef_1244 N q t + 1) (wittDef_100 p N q t M) *
        ∑ b, WittVector.map (C : MatrixLinearNs370.AlgClosureLoc6 p →+* CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : MatrixLinearNs966 N q d × Fin d =>
            coreArithmeticDef_1244 N q t + 1) (a b) * ((M : WittVector p
                (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1)) ^ prod_eq_lem_196 N q t *
          ∑ l, WittVector.map (C : MatrixLinearNs370.AlgClosureLoc6 p →+* CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ :
              MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (σ i (B g k l)) * threeSiteGhzOrWittVar p
                      (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (MatrixLinearNs966.y b l, i) -
            threeSiteGhzOrWittVar p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p)
                    (MatrixLinearNs966.u g k, i) ^ prod_eq_lem_196 N q t * threeSiteGhzOrWittVar p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1)
                        (MatrixLinearNs370.AlgClosureLoc6 p) (MatrixLinearNs966.y' g k b, i))) := by
  have h_step_hyp_43844 : WittVector.truncate (coreArithmeticDef_1244 N q t + 1) (wittMatrixDef_16 p N q d t σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ i g a j) =
      WittVector.truncate (coreArithmeticDef_1244 N q t + 1)
        (∑ k, WittVector.map (C : MatrixLinearNs370.AlgClosureLoc6 p →+* CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : MatrixLinearNs966 N q d × Fin d =>
            coreArithmeticDef_1244 N q t + 1) (wittMatrixWittDef_2 p N q d σ B i g j k * wittDef_100 p N q t M) *
          ∑ b, WittVector.map (C : MatrixLinearNs370.AlgClosureLoc6 p →+* CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ :
              MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (a b) * wittMatrixDef_28 p N q d t σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂
                      (coreArithmeticDef_1244 N q t + 1) (wittDef_22 N q d g k b, i)) := by
    simp only [wittMatrixDef_16, wittMatrixDef_2, ArtinGaloisNs1088.map, AlgHom.toRingHom_eq_coe, map_sum, map_mul, witt_eq_lem_156,
      MvPolynomial.algebraMap_eq, witt_eq_lem_194]
  have matrix_linear_eq_lem_9940 : (∑ k, WittVector.map (C : MatrixLinearNs370.AlgClosureLoc6 p →+* CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ :
      MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (wittMatrixWittDef_2 p N q d σ B i g j k * wittDef_100 p N q t M) *
      ∑ b, WittVector.map (C : MatrixLinearNs370.AlgClosureLoc6 p →+* CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : MatrixLinearNs966 N q d × Fin d =>
          coreArithmeticDef_1244 N q t + 1) (a b) * wittMatrixDef_28 p N q d t σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ (coreArithmeticDef_1244 N q t + 1)
              (wittDef_22 N q d g k b, i)) = ∑ k,
                  WittVector.map (C : MatrixLinearNs370.AlgClosureLoc6 p →+* CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ :
                      MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1)
                              (wittMatrixWittDef_2 p N q d σ B i g j k) * WittVector.map
                              (C : MatrixLinearNs370.AlgClosureLoc6 p →+* CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : MatrixLinearNs966 N q d × Fin d =>
                                  coreArithmeticDef_1244 N q t + 1) (wittDef_100 p N q t M) *
        ∑ b, WittVector.map (C : MatrixLinearNs370.AlgClosureLoc6 p →+* CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : MatrixLinearNs966 N q d × Fin d =>
            coreArithmeticDef_1244 N q t + 1) (a b) * ((M : WittVector p
                (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1)) ^ prod_eq_lem_196 N q t *
          ∑ l, WittVector.map (C : MatrixLinearNs370.AlgClosureLoc6 p →+* CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ :
              MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (σ i (B g k l)) * threeSiteGhzOrWittVar p
                      (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (MatrixLinearNs966.y b l, i) -
            threeSiteGhzOrWittVar p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p)
                    (MatrixLinearNs966.u g k, i) ^ prod_eq_lem_196 N q t * threeSiteGhzOrWittVar p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1)
                        (MatrixLinearNs370.AlgClosureLoc6 p) (MatrixLinearNs966.y' g k b, i)) := by
    simp only [map_mul, witt_sum_eq_of_matrix_lem_10]
  rw [h_step_hyp_43844, matrix_linear_eq_lem_9940]

theorem witt_eq_of_matrix_lem_12 (σ : Fin d → (R →+* WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (val_fld_3768 : Fin d → Fin q) (M M₀ : ℤ) (combinatoricsGraphDef_306 : ℕ) (j₁ j₂ : Fin N)
    (hM : ¬ (p : ℤ) ∣ M) (diff_det_eq_of_matrix_lem_6 : ∀ i f, (σ i (B f).det).coeff 0 ≠ 0) (i : Fin d) (g : Fin q)
    (a : Fin (N - 1) → WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)) (j : Fin N) :
    WittVector.truncate (coreArithmeticDef_1244 N q t + 1) (wittDef_112 p N q d (coreArithmeticDef_1244 N q t + 1) i a j) =
      WittVector.truncate (coreArithmeticDef_1244 N q t + 1)
        ((wittMatrixDef_18 p N q d t σ B M i g a + wittMatrixDef_16 p N q d t σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ i g a) j) := by
  have prop_fld_1538 : (M : WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)).coeff 0 ≠ 0 := by
    have h : (M : WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)).coeff 0 = (M : MatrixLinearNs370.AlgClosureLoc6 p) :=
      map_intCast (WittVector.constantCoeff (p := p) (R := MatrixLinearNs370.AlgClosureLoc6 p)) M
    rw [h]
    exact fun h0 => hM ((CharP.intCast_eq_zero_iff (MatrixLinearNs370.AlgClosureLoc6 p) p M).1 h0)
  have hm : WittVector.map (C : MatrixLinearNs370.AlgClosureLoc6 p →+* CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : MatrixLinearNs966 N q d × Fin d =>
      coreArithmeticDef_1244 N q t + 1) (wittDef_100 p N q t M) * (M : WittVector p
          (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1)) ^ prod_eq_lem_196 N q t = 1 := by
    have h1 : wittDef_100 p N q t M * (M : WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)) ^ prod_eq_lem_196 N q t = 1 :=
      Ring.inverse_mul_cancel _ ((WittVector.isUnit_of_coeff_zero_ne_zero _ prop_fld_1538).pow _)
    have h2 := congrArg (WittVector.map (p := p)
        (C : MatrixLinearNs370.AlgClosureLoc6 p →+* CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1)) h1
    rwa [map_mul, map_pow, map_intCast, map_one] at h2
  have h_step_hyp_44044 : ∀ l, ∑ k, WittVector.map (C : MatrixLinearNs370.AlgClosureLoc6 p →+* CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ :
      MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (wittMatrixWittDef_2 p N q d σ B i g j k) * WittVector.map
              (C : MatrixLinearNs370.AlgClosureLoc6 p →+* CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1)
                  (σ i (B g k l)) = if j = l then 1 else 0 := by
    intro l
    have hinv : wittMatrixWittDef_2 p N q d σ B i g * (B g).map (σ i) = 1 :=
      Matrix.nonsing_inv_mul _ (det_prop_of_witt_matrix_lem p N q d σ B diff_det_eq_of_matrix_lem_6 i g)
    have h := congrArg (fun A => WittVector.map
        (C : MatrixLinearNs370.AlgClosureLoc6 p →+* CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1)
            (A j l)) hinv
    simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.one_apply, map_sum, map_mul] at h
    rw [h]
    split_ifs <;> simp
  have key : wittDef_112 p N q d (coreArithmeticDef_1244 N q t + 1) i a j =
      (∑ k, WittVector.map (C : MatrixLinearNs370.AlgClosureLoc6 p →+* CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : MatrixLinearNs966 N q d × Fin d =>
          coreArithmeticDef_1244 N q t + 1) (wittMatrixWittDef_2 p N q d σ B i g j k) *
        (threeSiteGhzOrWittVar p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p)
            (MatrixLinearNs966.u g k, i) ^ prod_eq_lem_196 N q t *
          ∑ b, WittVector.map (C : MatrixLinearNs370.AlgClosureLoc6 p →+* CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ :
              MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (wittDef_100 p N q t M) * WittVector.map
                      (C : MatrixLinearNs370.AlgClosureLoc6 p →+* CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : MatrixLinearNs966 N q d × Fin d =>
                          coreArithmeticDef_1244 N q t + 1) (a b) * threeSiteGhzOrWittVar p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1)
                              (MatrixLinearNs370.AlgClosureLoc6 p) (MatrixLinearNs966.y' g k b, i))) +
                                  (∑ k, WittVector.map
                                      (C : MatrixLinearNs370.AlgClosureLoc6 p →+* CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ :
                                          MatrixLinearNs966 N q d × Fin d =>
                                                  coreArithmeticDef_1244 N q t + 1)
                                                      (wittMatrixWittDef_2 p N q d σ B i g j k) * WittVector.map
                                                      (C : MatrixLinearNs370.AlgClosureLoc6 p →+* CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ :
                                                          MatrixLinearNs966 N q d × Fin d =>
                                                                  coreArithmeticDef_1244 N q t + 1) (wittDef_100 p N q t M) *
        ∑ b, WittVector.map (C : MatrixLinearNs370.AlgClosureLoc6 p →+* CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : MatrixLinearNs966 N q d × Fin d =>
            coreArithmeticDef_1244 N q t + 1) (a b) * ((M : WittVector p
                (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1)) ^ prod_eq_lem_196 N q t *
          ∑ l, WittVector.map (C : MatrixLinearNs370.AlgClosureLoc6 p →+* CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ :
              MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (σ i (B g k l)) * threeSiteGhzOrWittVar p
                      (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (MatrixLinearNs966.y b l, i) -
            threeSiteGhzOrWittVar p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p)
                    (MatrixLinearNs966.u g k, i) ^ prod_eq_lem_196 N q t * threeSiteGhzOrWittVar p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1)
                        (MatrixLinearNs370.AlgClosureLoc6 p) (MatrixLinearNs966.y' g k b, i))) := by
    simp only [wittDef_112]
    exact sum_eq_lem_724 (fun k => WittVector.map
        (C : MatrixLinearNs370.AlgClosureLoc6 p →+* CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1)
            (wittMatrixWittDef_2 p N q d σ B i g j k)) (fun k l =>
                WittVector.map (C : MatrixLinearNs370.AlgClosureLoc6 p →+* CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ :
                    MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (σ i (B g k l)))
      (WittVector.map (C : MatrixLinearNs370.AlgClosureLoc6 p →+* CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : MatrixLinearNs966 N q d × Fin d =>
          coreArithmeticDef_1244 N q t + 1) (wittDef_100 p N q t M)) ((M :
              WittVector p (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1)) ^ prod_eq_lem_196 N q
                  t) (fun k => threeSiteGhzOrWittVar p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p)
                      (MatrixLinearNs966.u g k, i) ^ prod_eq_lem_196 N q t)
      (fun b => WittVector.map (C : MatrixLinearNs370.AlgClosureLoc6 p →+* CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ :
          MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (a b))
                  (fun b l => threeSiteGhzOrWittVar p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p)
                      (MatrixLinearNs966.y b l, i)) (fun k b =>
                          threeSiteGhzOrWittVar p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p)
                                  (MatrixLinearNs966.y' g k b, i)) j hm h_step_hyp_44044
  rw [key, Pi.add_apply, map_add, map_add, witt_sum_eq_of_matrix_lem_12, witt_sum_eq_of_matrix_lem_2]

private theorem witt_subspace_eq_of_witt_matrix_lem_28 (σ : Fin d → (R →+* WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (val_fld_3768 : Fin d → Fin q) (M M₀ : ℤ) (combinatoricsGraphDef_306 : ℕ) (j₁ j₂ : Fin N)
    (i : Fin d)
    (g : Fin q) (k : Fin N) (b : Fin (N - 1)) :
    WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_172 p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (coreArithmeticDef_1244 N q t + 1)
      Finset.univ) ((prod_eq_lem_196 N q t + 1 : ℕ) : ℤ) (coreArithmeticDef_1244 N q t)
      (wittMatrixDef_28 p N q d t σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ (coreArithmeticDef_1244 N q t + 1) (wittDef_22 N q d g k b, i)) := by
  rw [witt_sum_eq_of_matrix_lem_10, sub_eq_add_neg]
  have hM' : WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_172 p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p)
      (coreArithmeticDef_1244 N q t + 1) Finset.univ) 0 (coreArithmeticDef_1244 N q t)
      (M : WittVector p (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1)) := by
    rw [← map_intCast (WittVector.map (p := p) (C : MatrixLinearNs370.AlgClosureLoc6 p →+* CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p)
      fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1)) M]
    exact witt_mvpoly_poly_prop_lem_2 _ (fun c => WittJetPolynomials.polynomial_rings_mem_lem_514 _ c) _ _
  have h1 := (hM'.pow (prod_eq_lem_196 N q t)).mul (witt_sum_prop_lem _ (fun c => WittJetPolynomials.polynomial_rings_mem_lem_514 _ c)
    (fun l => σ i (B g k l)) _ fun l => witt_subspace_prop_lem_24 (p := p) (K := MatrixLinearNs370.AlgClosureLoc6 p)
        (ι := MatrixLinearNs966 N q d × Fin d) (coreArithmeticDef_1244 N q t) (MatrixLinearNs966.y b l, i))
  have h2 := ((witt_subspace_prop_lem_24 (p := p) (K := MatrixLinearNs370.AlgClosureLoc6 p) (ι := MatrixLinearNs966 N q d × Fin d) (coreArithmeticDef_1244 N q t)
      (MatrixLinearNs966.u g k, i)).pow (prod_eq_lem_196 N q t)).mul
    (witt_subspace_prop_lem_24 (p := p) (K := MatrixLinearNs370.AlgClosureLoc6 p) (ι := MatrixLinearNs966 N q d × Fin d) (coreArithmeticDef_1244 N q t)
        (MatrixLinearNs966.y' g k b, i))
  refine (h1.mono WittSubspaceNs372.mono_mem_lem_16 ?_).add (h2.mono WittSubspaceNs372.mono_mem_lem_16 ?_).mvpoly_poly_eq_lem_14
  · push_cast
    omega
  · push_cast
    omega

theorem coeff_mem_of_witt_matrix_lem_14 (σ : Fin d → (R →+* WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (val_fld_3768 : Fin d → Fin q) (M M₀ : ℤ) (combinatoricsGraphDef_306 : ℕ) (j₁ j₂ : Fin N)
    (i : Fin d)
    (g : Fin q) (a : Fin (N - 1) → WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)) (j : Fin N) {l : ℕ}
    (hl : l < coreArithmeticDef_1244 N q t + 1) :
    (wittMatrixDef_16 p N q d t σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ i g a j).coeff l ∈
      IsSubmoduleAbsLePred p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) 1
        ((prod_eq_lem_196 N q t + 1) * ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (coreArithmeticDef_1244 N q t + 1))) := by
  have hz : WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_172 p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p)
      (coreArithmeticDef_1244 N q t + 1) Finset.univ) ((prod_eq_lem_196 N q t + 1 : ℕ) : ℤ) (coreArithmeticDef_1244 N q t)
      (wittMatrixDef_16 p N q d t σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ i g a j) := by
    simp only [wittMatrixDef_16, wittMatrixDef_2, ArtinGaloisNs1088.map, AlgHom.toRingHom_eq_coe, witt_sum_eq_lem]
    exact witt_sum_prop_lem _ (fun c => WittJetPolynomials.polynomial_rings_mem_lem_514 _ c) _ _ fun k =>
      witt_sum_prop_lem _ (fun c => WittJetPolynomials.polynomial_rings_mem_lem_514 _ c) a _ fun b =>
        witt_eq_lem_76 _ _ _ (witt_subspace_eq_of_witt_matrix_lem_28 p N q d t σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ i g k b)
  have h := coeff_mem_of_witt_lem_4 hz hl
  push_cast at h
  exact h
end Points

end ExplicitBounds.WittSubspaceNs696.WittSubspaceFieldNs
