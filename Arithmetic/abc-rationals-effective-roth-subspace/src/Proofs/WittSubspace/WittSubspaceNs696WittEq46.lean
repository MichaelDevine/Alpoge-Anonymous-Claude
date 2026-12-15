import Proofs.WittSubspace.WittSubspaceNs696Witt76
import Proofs.WittSubspace.WittSubspaceNs372PrimeEqPred54
import Proofs.WittSubspace.WittSubspaceNs1048IdealEq354
import Proofs.WittSubspace.WittSubspaceNs882WittSubspace22
import Foundations.WittJets.WittJetPolynomialsPolynomialRingsEq
section

noncomputable section
namespace ExplicitBounds.WittSubspaceNs696
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

section General
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem witt_eq_lem_46 {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) {n : ℕ}
    {x y : WittVector p A} (h : WittVector.truncate n x = WittVector.truncate n y) :
    WittVector.truncate n (WittVector.map f x) = WittVector.truncate n (WittVector.map f y) := by
  rw [WittSubspaceNs882.witt_coeff_iff_lem_8] at h ⊢
  intro j hj
  rw [WittVector.map_coeff, WittVector.map_coeff, h j hj]

theorem witt_eq_lem_194 {ι S : Type} [CommRing S] [Algebra K S] (n : ℕ) (z : ArtinGaloisNs1088 p ι
    S) (l : ι) :
    WittVector.truncate n (WittVector.map (ev K (fun _ : ι => n) z : CoreArithmeticNs16 K (fun _ : ι => n) →+* S)
      (threeSiteGhzOrWittVar p (fun _ : ι => n) K l)) = WittVector.truncate n (z l) := by
  refine WittSubspaceNs882.witt_coeff_iff_lem_8.2 fun j hj => ?_
  rw [WittVector.map_coeff]
  show ev K (fun _ : ι => n) z ((threeSiteGhzOrWittVar p (fun _ : ι => n) K l).coeff j) = _
  rw [show (threeSiteGhzOrWittVar p (fun _ : ι => n) K l).coeff j = X (⟨(l, j), hj⟩ : ConvexMeasureNs106 fun _ : ι => n) from
      dif_pos hj]
  exact ideal_eq_lem_354 z _

theorem witt_eq_lem_156 {ι S : Type} [CommRing S] [Algebra K S] (dep : ι → ℕ) (z : ArtinGaloisNs1088 p ι S)
    (c : WittVector p K) :
    WittVector.map (ev K dep z : CoreArithmeticNs16 K dep →+* S) (WittVector.map (C : K →+* CoreArithmeticNs16 K dep) c) =
      WittVector.map (algebraMap K S) c := by
  refine WittVector.ext fun j => ?_
  rw [WittVector.map_coeff, WittVector.map_coeff, WittVector.map_coeff]
  exact aeval_C _ _

theorem witt_mvpoly_poly_prop_lem_2 {ι : Type} {dep : ι → ℕ} (Φ : WittJetPolynomials.FilteredRingGrading (CoreArithmeticNs16 K dep)) (hΦ : ∀ c : K, C c ∈
    Φ.F 0) (m : ℕ)
    (c : WittVector p K) : WittJetPolynomials.LinearRecurrenceNs54 Φ 0 m (WittVector.map (C : K →+* CoreArithmeticNs16 K dep) c) := fun j _ => by
  rw [WittVector.map_coeff, zero_mul]
  exact hΦ _

theorem witt_sum_prop_lem {ι κ : Type} [Fintype κ] {dep : ι → ℕ} (Φ : WittJetPolynomials.FilteredRingGrading (CoreArithmeticNs16 K dep))
    (hΦ : ∀ c : K, C c ∈ Φ.F 0) {γ : ℤ} {m : ℕ} (c : κ → WittVector p K) (w : κ → WittVector p (CoreArithmeticNs16
        K dep))
    (hw : ∀ b, WittJetPolynomials.LinearRecurrenceNs54 Φ γ m (w b)) : WittJetPolynomials.LinearRecurrenceNs54 Φ γ m (∑ b, WittVector.map (C : K →+* CoreArithmeticNs16 K dep) (c b)
        * w b) :=
  WittJetPolynomials.LinearRecurrenceNs54.core_arithmetic_prop_lem_8 fun b _ => ((witt_mvpoly_poly_prop_lem_2 Φ hΦ m (c b)).mul (hw b)).core_arithmetic_eq_lem_216 (zero_add γ)

theorem witt_eq_lem_76 {ι ι' : Type} {h_step_hyp_6540 : ι' → ℕ} (Φ : WittJetPolynomials.FilteredRingGrading (CoreArithmeticNs16 K h_step_hyp_6540)) {γ : ℤ} {m :
    ℕ}
    (z : ArtinGaloisNs1088 p ι (CoreArithmeticNs16 K h_step_hyp_6540)) (l : ι) (h : WittJetPolynomials.LinearRecurrenceNs54 Φ γ m (z l)) :
    WittJetPolynomials.LinearRecurrenceNs54 Φ γ m (WittVector.map (ev K (fun _ : ι => m + 1) z : CoreArithmeticNs16 K (fun _ : ι => m + 1) →+* CoreArithmeticNs16 K
        h_step_hyp_6540)
      (threeSiteGhzOrWittVar p (fun _ : ι => m + 1) K l)) := fun j hj => by
  rw [WittSubspaceNs882.witt_coeff_iff_lem_8.1 (witt_eq_lem_194 (m + 1) z l) j (Nat.lt_succ_of_le hj)]
  exact h j hj

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem witt_subspace_prop_lem_24 (m : ℕ) (l : ι) :
    WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_172 p (fun _ : ι => m + 1) K (m + 1) Finset.univ) 1 m (threeSiteGhzOrWittVar p (fun _ : ι => m + 1)
        K l) :=
  (witt_subspace_mem_lem_172 (p := p) (dep := fun _ : ι => m + 1) (K := K) Finset.univ l m).core_arithmetic_eq_lem_216 (by simp)

omit [Fact p.Prime] in
theorem witt_subspace_eq_lem_3110 (m : ℕ) (l : ι) :
    WittJetPolynomials.LinearRecurrenceNs54 (WittJetPolynomials.mvpolyPolyDef_300 K fun v : ConvexMeasureNs106 (fun _ : ι => m + 1) => -(IsWittSubspaceLePred124 p (m + 1) Finset.univ v :
        ℤ)) (-1) m
      (threeSiteGhzOrWittVar p (fun _ : ι => m + 1) K l) := by
  intro j hj
  have hj' : j < m + 1 := Nat.lt_succ_of_le hj
  rw [show (threeSiteGhzOrWittVar p (fun _ : ι => m + 1) K l).coeff j = X (⟨(l, j), hj'⟩ : ConvexMeasureNs106 fun _ : ι => m + 1)
      from dif_pos hj']
  have h := WittJetPolynomials.polynomial_rings_mem_lem_580 (R := K) (fun v : ConvexMeasureNs106 (fun _ : ι => m + 1) => -(IsWittSubspaceLePred124 p (m + 1)
      Finset.univ v : ℤ))
    ⟨(l, j), hj'⟩
  have hw : (-(IsWittSubspaceLePred124 (dep := fun _ : ι => m + 1) p (m + 1) Finset.univ ⟨(l, j), hj'⟩ : ℤ)) = -1 * (p
      : ℤ) ^ j := by
    simp [IsWittSubspaceLePred124]
  rwa [hw] at h

theorem witt_subspace_mem_lem_288 {m : ℕ} {P : CoreArithmeticNs16 K fun _ : ι => m + 1} {x : ℤ} {γ : ℝ}
    (hP : P ∈ (wittSubspaceDef_172 p (fun _ : ι => m + 1) K (m + 1) Finset.univ).F x) (hx : (x : ℝ) * p / (p :
        ℝ) ^ (m + 1) ≤ γ) :
    P ∈ IsSubmoduleAbsLePred p (fun _ : ι => m + 1) K 1 γ := by
  have h := WittSubspaceNs372.matrix_linear_mem_lem_2724 (p := p) (fun _ => le_rfl) hP
  simp only [WittSubspaceNs372.witt_subspace_eq_lem_980] at h
  exact supp_iff_lem_50.2 fun a ha => (supp_iff_lem_50.1 h a ha).trans hx

theorem coeff_mem_of_witt_lem_4 {m : ℕ} {z : WittVector p (CoreArithmeticNs16 K fun _ : ι => m + 1)} {c : ℕ}
    (hz : WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_172 p (fun _ : ι => m + 1) K (m + 1) Finset.univ) (c : ℤ) m z) {l : ℕ} (hl :
        l < m + 1) :
    z.coeff l ∈ IsSubmoduleAbsLePred p (fun _ : ι => m + 1) K 1 (c * ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (m + 1))) :=
  witt_subspace_mem_lem_288 (hz l (Nat.le_of_lt_succ hl)) (le_of_eq (by push_cast; ring))

theorem coeff_mem_of_witt_lem_2 {m : ℕ} {z : WittVector p (CoreArithmeticNs16 K fun _ : ι => m + 1)}
    (hu : WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_172 p (fun _ : ι => m + 1) K (m + 1) Finset.univ) 1 m z)
    (hd : WittJetPolynomials.LinearRecurrenceNs54 (WittJetPolynomials.mvpolyPolyDef_300 K fun v : ConvexMeasureNs106 (fun _ : ι => m + 1) => -(IsWittSubspaceLePred124 p (m + 1) Finset.univ v :
        ℤ)) (-1) m z)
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
  have hw : Finsupp.weight (IsWittSubspaceLePred124 p (m + 1) Finset.univ) a = p ^ l := le_antisymm (h_eq_hyp_8490 a ha) (h2' a
      ha)
  have h3 := witt_subspace_eq_lem_3468 (p := p) (dep := fun _ : ι => m + 1) (n := m + 1) (fun _ =>
      le_rfl) Finset.univ a
  simp only [WittSubspaceNs372.witt_subspace_eq_lem_980, hw] at h3
  push_cast at h3
  rw [eq_div_iff (by positivity), pow_succ]
  linear_combination (-1 : ℝ) * h3

end General
end ExplicitBounds.WittSubspaceNs696
