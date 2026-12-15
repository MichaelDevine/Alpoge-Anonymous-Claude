import Proofs.MatrixLinear.AMvpolyPoly726
import Proofs.WittSubspace.WittSubspaceNs372PrimeEqPred54Part2
import Proofs.PolynomialRings.WittSubspaceNs70PolyPolynomialRingsPoly

noncomputable section
namespace Arithmetic2.A
open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.WittSubspaceNs70

namespace WittSubspaceMainNs4

section LinearRecurrenceNs54
variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {Φ : WittJetPolynomials.FilteredRingGrading S} {m : ℕ}

theorem witt_eq_lem_70 (c : ℤ) : WittJetPolynomials.LinearRecurrenceNs54 Φ 0 m ((c : WittVector p S)) := by
  induction c using Int.induction_on with
  | zero => rw [Int.cast_zero]; exact WittJetPolynomials.LinearRecurrenceNs54.mvpoly_poly_eq_lem_20
  | succ i ih => push_cast; exact ih.add WittJetPolynomials.LinearRecurrenceNs54.mvpoly_poly_eq_lem
  | pred i ih =>
    rw [Int.cast_sub, Int.cast_one, sub_eq_add_neg]
    exact ih.add WittJetPolynomials.LinearRecurrenceNs54.mvpoly_poly_eq_lem.mvpoly_poly_eq_lem_14

theorem sum_prod_mem_of_witt_lem_8 {ι : Type} (t : Finset ι) {c : ι → WittVector p S} {γ : ι → ℤ}
    (h : ∀ i ∈ t, WittJetPolynomials.LinearRecurrenceNs54 Φ (γ i) m (c i)) : WittJetPolynomials.LinearRecurrenceNs54 Φ (∑ i ∈ t, γ i) m (∏ i ∈ t, c i) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty]; exact WittJetPolynomials.LinearRecurrenceNs54.mvpoly_poly_eq_lem
  | insert i t mvpolyPolyMvpolyDef_162 ih =>
    rw [Finset.prod_insert mvpolyPolyMvpolyDef_162, Finset.sum_insert mvpolyPolyMvpolyDef_162]
    exact (h i (Finset.mem_insert_self _ _)).mul (ih fun l hl => h l (Finset.mem_insert_of_mem hl))

theorem witt_subspace_prop_of_witt_mvpoly_lem_64 (hm : Monotone Φ.F) {σ : Type} {U : σ → WittVector p S} {e : ℤ} (he : 0 ≤ e)
    (hU : ∀ s, WittJetPolynomials.LinearRecurrenceNs54 Φ e m (U s)) (f : MvPolynomial σ ℤ) :
    WittJetPolynomials.LinearRecurrenceNs54 Φ (f.totalDegree * e) m (aeval U f) := by
  classical
  have hs : aeval U f = ∑ a ∈ f.support, aeval U (monomial a (f.coeff a)) := by
    conv_lhs => rw [f.as_sum]
    rw [map_sum]
  rw [hs]
  refine WittJetPolynomials.LinearRecurrenceNs54.core_arithmetic_prop_lem_8 fun a ha => ?_
  rw [aeval_monomial]
  have h1 : WittJetPolynomials.LinearRecurrenceNs54 Φ (∑ n ∈ a.support, ((a n : ℕ) : ℤ) * e) m (∏ n ∈ a.support, U n ^ a n) :=
    sum_prod_mem_of_witt_lem_8 _ fun n _ => (hU n).pow (a n)
  have h2 := (witt_eq_lem_70 (Φ := Φ) (p := p) (m := m) (f.coeff a)).mul h1
  rw [zero_add] at h2
  have h3 : (∑ n ∈ a.support, ((a n : ℕ) : ℤ) * e) ≤ f.totalDegree * e := by
    rw [← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ he
    have := le_totalDegree ha
    simp only [Finsupp.sum] at this
    exact_mod_cast this
  refine WittJetPolynomials.LinearRecurrenceNs54.mono hm ?_ h3
  simpa [algebraMap_int_eq, Finsupp.prod] using h2

omit [Fact p.Prime] in
theorem polynomial_rings_eq_of_mvpoly_poly_lem_142 {σ A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (g : σ → A)
    (f : MvPolynomial σ ℤ) : φ (aeval g f) = aeval (fun s => φ (g s)) f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [algebraMap_int_eq]
  | add f f' hf hf' => simp [hf, hf']
  | mul_X f s hf => simp [hf]
end LinearRecurrenceNs54

section PolynomialRingsNs1702
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ)

def wittSubspaceDef_942 : ArtinGaloisNs1088 p (ArtinGaloisFramesNs r) (CoreArithmeticNs16 K (matrixLinearDef_134 r m)) := fun y => if y = ArtinGaloisFramesNs.absDef_20 then threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K ArtinGaloisFramesNs.absDef_20 + aeval (threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K) (mvpolyPolyDef_726 r)
    else if y = ArtinGaloisFramesNs.matrix_linear_eq_lem_4104 then threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K ArtinGaloisFramesNs.matrix_linear_eq_lem_4104 + aeval (threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K) (mvpolyPolyPrimeDef_4 r) else threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K y
def IsMatrixLinearExistsPred624 : ArtinGaloisNs1088 p (ArtinGaloisFramesNs r) (CoreArithmeticNs16 K (matrixLinearDef_134 r m)) := fun y => if y = ArtinGaloisFramesNs.absDef_20 then threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K ArtinGaloisFramesNs.absDef_20 - aeval (threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K) (mvpolyPolyDef_726 r)
    else if y = ArtinGaloisFramesNs.matrix_linear_eq_lem_4104 then threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K ArtinGaloisFramesNs.matrix_linear_eq_lem_4104 - aeval (threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K) (mvpolyPolyPrimeDef_4 r) else threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K y

theorem witt_subspace_eq_lem_622 : core_arithmetic_eq_lem_8322 p K r m = ev (p := p) K (matrixLinearDef_134 r m) (wittSubspaceDef_942 p K r m) := rfl
theorem witt_subspace_eq_lem_3344 : IsMvpolyPolyLtPred6 p K r m = ev (p := p) K (matrixLinearDef_134 r m) (IsMatrixLinearExistsPred624 p K r m) := rfl
end PolynomialRingsNs1702

theorem witt_subspace_eq_lem_578 (r : ℕ) : rel r 0 = X ArtinGaloisFramesNs.absDef_20 - mvpolyPolyDef_726 r := rfl
theorem witt_subspace_ne_lem_24 (r : ℕ) : rel r 1 = X ArtinGaloisFramesNs.matrix_linear_eq_lem_4104 - mvpolyPolyPrimeDef_4 r := rfl

theorem witt_subspace_eq_lem_60 {r : ℕ} {A : Type} [CommRing A] {f f' : ArtinGaloisFramesNs r → A}
    (h : ∀ y, y ≠ ArtinGaloisFramesNs.absDef_20 → y ≠ ArtinGaloisFramesNs.matrix_linear_eq_lem_4104 → f y = f' y) : aeval f (mvpolyPolyDef_726 r) = aeval f' (mvpolyPolyDef_726 r) ∧ aeval f (mvpolyPolyPrimeDef_4 r) = aeval f' (mvpolyPolyPrimeDef_4 r) := by
  have hu : ∀ v j, f (ArtinGaloisFramesNs.u v j) = f' (ArtinGaloisFramesNs.u v j) := fun v j => h _ (by simp) (by simp)
  have hq : ∀ i, f (ArtinGaloisFramesNs.q i) = f' (ArtinGaloisFramesNs.q i) := fun i => h _ (by simp) (by simp)
  have matrix_linear_ne_zero_lem_686 : f ArtinGaloisFramesNs.polynomial_rings_exists_lem_10 = f' ArtinGaloisFramesNs.polynomial_rings_exists_lem_10 := h _ (by simp) (by simp)
  have hbe : f ArtinGaloisFramesNs.artinGaloisDef_44 = f' ArtinGaloisFramesNs.artinGaloisDef_44 := h _ (by simp) (by simp)
  constructor <;> simp [mvpolyPolyDef_726, mvpolyPolyPrimeDef_4, tensorPower, map_prod, hu, hq, matrix_linear_ne_zero_lem_686, hbe]

end WittSubspaceMainNs4


namespace WittSubspaceMainNs4
section Main
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}

def wittSubspaceDef_820 (r : ℕ) : Finset (ArtinGaloisFramesNs r) := {ArtinGaloisFramesNs.absDef_20, ArtinGaloisFramesNs.matrix_linear_eq_lem_4104}
def wittSubspaceDef_936 (r : ℕ) (l : ArtinGaloisFramesNs r) : ℕ := if l ∈ wittSubspaceDef_820 r then 1 + 6 * r ^ 4 else 1
def wittSubspaceDef_254 (r : ℕ) (l : ArtinGaloisFramesNs r) : ℕ := if l ∈ wittSubspaceDef_820 r then 1 else 0

theorem witt_subspace_ne_lem_38 : (ArtinGaloisFramesNs.matrix_linear_eq_lem_4104 : ArtinGaloisFramesNs r) ≠ ArtinGaloisFramesNs.absDef_20 := by simp

theorem witt_subspace_ne_lem_2 {y : ArtinGaloisFramesNs r} (ha : y ≠ ArtinGaloisFramesNs.absDef_20) (hb : y ≠ ArtinGaloisFramesNs.matrix_linear_eq_lem_4104) : IsMatrixLinearExistsPred624 p K r m y = threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K y := by
  simp [IsMatrixLinearExistsPred624, ha, hb]
theorem witt_subspace_eq_lem_224 {y : ArtinGaloisFramesNs r} (ha : y ≠ ArtinGaloisFramesNs.absDef_20) (hb : y ≠ ArtinGaloisFramesNs.matrix_linear_eq_lem_4104) : wittSubspaceDef_942 p K r m y = threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K y := by
  simp [wittSubspaceDef_942, ha, hb]
theorem witt_subspace_eq_lem_1102 : IsMatrixLinearExistsPred624 p K r m ArtinGaloisFramesNs.absDef_20 = aeval (threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K) (rel r 0) := by
  simp [IsMatrixLinearExistsPred624, witt_subspace_eq_lem_578, map_sub]
theorem witt_subspace_eq_lem_1290 : IsMatrixLinearExistsPred624 p K r m ArtinGaloisFramesNs.matrix_linear_eq_lem_4104 = aeval (threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K) (rel r 1) := by
  simp [IsMatrixLinearExistsPred624, witt_subspace_ne_lem_24, map_sub, witt_subspace_ne_lem_38]
theorem witt_subspace_eq_lem_1436 : wittSubspaceDef_942 p K r m ArtinGaloisFramesNs.absDef_20 = threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K ArtinGaloisFramesNs.absDef_20 + aeval (threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K) (mvpolyPolyDef_726 r) := by
  simp [wittSubspaceDef_942]
theorem witt_subspace_eq_lem_3502 : wittSubspaceDef_942 p K r m ArtinGaloisFramesNs.matrix_linear_eq_lem_4104 = threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K ArtinGaloisFramesNs.matrix_linear_eq_lem_4104 + aeval (threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K) (mvpolyPolyPrimeDef_4 r) := by
  simp [wittSubspaceDef_942, witt_subspace_ne_lem_38]

theorem witt_subspace_eq_lem_2666 (Q : CoreArithmeticNs16 K (matrixLinearDef_134 r m)) : IsMvpolyPolyLtPred6 p K r m (core_arithmetic_eq_lem_8322 p K r m Q) = Q := by
  set φ : CoreArithmeticNs16 K (matrixLinearDef_134 r m) →+* CoreArithmeticNs16 K (matrixLinearDef_134 r m) := (IsMvpolyPolyLtPred6 p K r m : CoreArithmeticNs16 K (matrixLinearDef_134 r m) →+* CoreArithmeticNs16 K (matrixLinearDef_134 r m)) with hφ
  set U := threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K
  have hT : ∀ l, WittVector.truncate (m + 1) (WittVector.map φ (U l)) =
      WittVector.truncate (m + 1) (IsMatrixLinearExistsPred624 p K r m l) := fun l => witt_eq_lem_228 (K := K) (dep := matrixLinearDef_134 r m) (IsMatrixLinearExistsPred624 p K r m) l
  have hR : ∀ R : MvPolynomial (ArtinGaloisFramesNs r) ℤ, aeval (IsMatrixLinearExistsPred624 p K r m) R = aeval U R →
      WittVector.truncate (m + 1) (WittVector.map φ (aeval U R)) = WittVector.truncate (m + 1) (aeval U R) := by
    intro R h_norm_le_hyp_36
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_142 (WittVector.map φ) U R, polynomial_rings_eq_of_mvpoly_poly_lem_142 (WittVector.truncate (m + 1)) _ R]
    simp only [hT]
    rw [← polynomial_rings_eq_of_mvpoly_poly_lem_142 (WittVector.truncate (m + 1)) (IsMatrixLinearExistsPred624 p K r m) R, h_norm_le_hyp_36]
  have h_eq_hyp_5188 := (witt_subspace_eq_lem_60 (f := IsMatrixLinearExistsPred624 p K r m) (f' := U) fun y ha hb => witt_subspace_ne_lem_2 ha hb)
  have h : ∀ l, WittVector.truncate (matrixLinearDef_134 r m l) (ArtinGaloisNs1088.map φ (wittSubspaceDef_942 p K r m) l) =
      WittVector.truncate (matrixLinearDef_134 r m l) (U l) := by
    intro l
    show WittVector.truncate (m + 1) (WittVector.map φ (wittSubspaceDef_942 p K r m l)) = WittVector.truncate (m + 1) (U l)
    by_cases ha : l = ArtinGaloisFramesNs.absDef_20
    · subst ha
      rw [witt_subspace_eq_lem_1436, map_add, map_add, hR _ h_eq_hyp_5188.1, hT]
      rw [show IsMatrixLinearExistsPred624 p K r m ArtinGaloisFramesNs.absDef_20 = U ArtinGaloisFramesNs.absDef_20 - aeval U (mvpolyPolyDef_726 r) by simp [IsMatrixLinearExistsPred624, U], map_sub, sub_add_cancel]
    by_cases hb : l = ArtinGaloisFramesNs.matrix_linear_eq_lem_4104
    · subst hb
      rw [witt_subspace_eq_lem_3502, map_add, map_add, hR _ h_eq_hyp_5188.2, hT]
      rw [show IsMatrixLinearExistsPred624 p K r m ArtinGaloisFramesNs.matrix_linear_eq_lem_4104 = U ArtinGaloisFramesNs.matrix_linear_eq_lem_4104 - aeval U (mvpolyPolyPrimeDef_4 r) by simp [IsMatrixLinearExistsPred624, U, witt_subspace_ne_lem_38], map_sub, sub_add_cancel]
    rw [witt_subspace_eq_lem_224 ha hb, hT, witt_subspace_ne_lem_2 ha hb]
  calc IsMvpolyPolyLtPred6 p K r m (core_arithmetic_eq_lem_8322 p K r m Q) = ev K (matrixLinearDef_134 r m) (ArtinGaloisNs1088.map φ (wittSubspaceDef_942 p K r m)) Q := by
        rw [witt_subspace_eq_lem_622]; exact witt_eq_lem_238 _ _ _
    _ = ev K (matrixLinearDef_134 r m) U Q := by rw [combinatorics_graph_eq_of_supp_zmod_lem_2 h]
    _ = Q := witt_subspace_eq_lem_1172 Q

theorem coeff_eq_lem_668 (j : ℕ) (hj : j < m + 1) :
    IsMvpolyPolyLtPred6 p K r m (X ⟨(ArtinGaloisFramesNs.absDef_20, j), hj⟩) = (matrixLinearDef_780 p K r m 0).coeff j := by
  rw [witt_subspace_eq_lem_3344]
  refine (ideal_eq_lem_354 (p := p) (K := K) (dep := matrixLinearDef_134 r m) (IsMatrixLinearExistsPred624 p K r m) ⟨(ArtinGaloisFramesNs.absDef_20, j), hj⟩).trans ?_
  show (IsMatrixLinearExistsPred624 p K r m ArtinGaloisFramesNs.absDef_20).coeff j = _
  rw [witt_subspace_eq_lem_1102]; rfl

theorem coeff_eq_lem_74 (j : ℕ) (hj : j < m + 1) :
    IsMvpolyPolyLtPred6 p K r m (X ⟨(ArtinGaloisFramesNs.matrix_linear_eq_lem_4104, j), hj⟩) = (matrixLinearDef_780 p K r m 1).coeff j := by
  rw [witt_subspace_eq_lem_3344]
  refine (ideal_eq_lem_354 (p := p) (K := K) (dep := matrixLinearDef_134 r m) (IsMatrixLinearExistsPred624 p K r m) ⟨(ArtinGaloisFramesNs.matrix_linear_eq_lem_4104, j), hj⟩).trans ?_
  show (IsMatrixLinearExistsPred624 p K r m ArtinGaloisFramesNs.matrix_linear_eq_lem_4104).coeff j = _
  rw [witt_subspace_eq_lem_1290]; rfl

theorem witt_subspace_eq_lem_346 (y : ArtinGaloisFramesNs r) (j : ℕ) (hj : j < m + 1) (ha : y ≠ ArtinGaloisFramesNs.absDef_20) (hb : y ≠ ArtinGaloisFramesNs.matrix_linear_eq_lem_4104) :
    IsMvpolyPolyLtPred6 p K r m (X ⟨(y, j), hj⟩) = X ⟨(y, j), hj⟩ := by
  rw [witt_subspace_eq_lem_3344]
  refine (ideal_eq_lem_354 (p := p) (K := K) (dep := matrixLinearDef_134 r m) (IsMatrixLinearExistsPred624 p K r m) ⟨(y, j), hj⟩).trans ?_
  show (IsMatrixLinearExistsPred624 p K r m y).coeff j = _
  rw [witt_subspace_ne_lem_2 ha hb]
  exact PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.WittSubspaceNs882.witt_coeff_eq_lem_34 (p := p) (K := K) (dep := matrixLinearDef_134 r m) (l := y) hj

end Main
end WittSubspaceMainNs4

namespace WittSubspaceMainNs4
section PolynomialRingsLemmasNs
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}

theorem witt_subspace_prop_lem_1004 {T : Finset (ArtinGaloisFramesNs r)} {g : ArtinGaloisFramesNs r → ℕ} {z : ArtinGaloisNs1088 p (ArtinGaloisFramesNs r) (CoreArithmeticNs16 K (matrixLinearDef_134 r m))}
    (hz : ∀ l, WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_172 p (matrixLinearDef_134 r m) K (m + 1) T) (g l) m (z l))
    {A : CoreArithmeticNs16 K (matrixLinearDef_134 r m)} {γ : ℝ} (hA : A ∈ IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) K (fun l => (g l : ℝ)) γ) :
    ev (p := p) K (matrixLinearDef_134 r m) z A ∈ IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) K (wittSubspaceDef_564 T) γ := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h1 := witt_subspace_mem_of_mono_supp_lem (Q := A) (wittSubspaceDef_172 p (matrixLinearDef_134 r m) K (m + 1) T) WittSubspaceNs372.mono_mem_lem_16 WittSubspaceNs372.mono_mem_lem_4 (z := z)
    (g := fun l => (g l : ℤ)) (fun l j hj => hz l j (Nat.lt_succ_iff.1 hj))
    (x := ⌊γ * (p : ℝ) ^ (m + 1) / p⌋) fun a ha => by
      have h2 := supp_iff_lem_50.1 hA a ha
      rw [sum_eq_lem_1924] at h2
      have e : ∑ l, (g l : ℝ) * ((absDef_436 p a l : ℝ) * p / (p : ℝ) ^ (matrixLinearDef_134 r m l)) =
          (∑ l, (g l : ℝ) * (absDef_436 p a l : ℝ)) * p / (p : ℝ) ^ (m + 1) := by
        rw [Finset.sum_mul, Finset.sum_div]
        refine Finset.sum_congr rfl fun l _ => ?_
        simp only [matrixLinearDef_134]; ring
      rw [e, div_le_iff₀ (by positivity)] at h2
      rw [Int.le_floor, le_div_iff₀ hp]
      push_cast
      linarith
  have h3 := WittSubspaceNs372.matrix_linear_mem_lem_2724 (fun _ => le_rfl) h1
  refine supp_iff_lem_50.2 fun a ha => (supp_iff_lem_50.1 h3 a ha).trans ?_
  rw [div_le_iff₀ (by positivity), ← le_div_iff₀ hp]
  exact Int.floor_le _

theorem witt_subspace_eq_lem_2724 (T : Finset (ArtinGaloisFramesNs r)) (l : ArtinGaloisFramesNs r) :
    WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_172 p (matrixLinearDef_134 r m) K (m + 1) T) (if l ∈ T then 1 else 0) m (threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K l) :=
  (witt_subspace_mem_lem_172 (p := p) (dep := matrixLinearDef_134 r m) (K := K) (n := m + 1) T l m).core_arithmetic_eq_lem_216 (by split_ifs <;> simp)

theorem witt_subspace_prop_lem_954 (l : ArtinGaloisFramesNs r) :
    WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_172 p (matrixLinearDef_134 r m) K (m + 1) Finset.univ) 1 m (threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K l) :=
  (witt_subspace_eq_lem_2724 (p := p) (K := K) Finset.univ l).core_arithmetic_eq_lem_216 (by simp)

theorem tot_deg_le_lem_170 (hr : 2 ≤ r) : (mvpolyPolyDef_726 r).totalDegree ≤ 6 * r ^ 4 ∧ (mvpolyPolyPrimeDef_4 r).totalDegree ≤ 6 * r ^ 4 := by
  have h1 : 1 ≤ 6 * r ^ 4 := by have : 1 ≤ r ^ 4 := Nat.one_le_pow _ _ (by omega); omega
  have matrix_linear_eq_lem_13958 : mvpolyPolyDef_726 r = X ArtinGaloisFramesNs.absDef_20 - rel r 0 := by rw [witt_subspace_eq_lem_578]; ring
  have artin_galois_le_lem_2990 : mvpolyPolyPrimeDef_4 r = X ArtinGaloisFramesNs.matrix_linear_eq_lem_4104 - rel r 1 := by rw [witt_subspace_ne_lem_24]; ring
  constructor
  · rw [matrix_linear_eq_lem_13958]; refine (totalDegree_sub _ _).trans (max_le ?_ (polynomial_rings_le_lem_762 hr 0).1); rw [totalDegree_X]; exact h1
  · rw [artin_galois_le_lem_2990]; refine (totalDegree_sub _ _).trans (max_le ?_ (polynomial_rings_le_lem_762 hr 1).1); rw [totalDegree_X]; exact h1

theorem witt_subspace_prop_of_mvpoly_poly_lem_122 (f : MvPolynomial (ArtinGaloisFramesNs r) ℤ) {c : ℕ} (hf : f.totalDegree ≤ c) :
    WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_172 p (matrixLinearDef_134 r m) K (m + 1) Finset.univ) (c : ℤ) m (aeval (threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K) f) :=
  (witt_subspace_prop_of_witt_mvpoly_lem_64 WittSubspaceNs372.mono_mem_lem_16 zero_le_one witt_subspace_prop_lem_954 f).mono WittSubspaceNs372.mono_mem_lem_16
    (by rw [mul_one]; exact_mod_cast hf)

theorem witt_subspace_mem_lem_242 (hr : 2 ≤ r) (x : ℝ) (Q : CoreArithmeticNs16 K (matrixLinearDef_134 r m)) (hQ : Q ∈ IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) K 1 x) :
    IsMvpolyPolyLtPred6 p K r m Q ∈ IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) K 1 (6 * r ^ 4 * x) := by
  have h1 : (1 : ℤ) ≤ ((6 * r ^ 4 : ℕ) : ℤ) := by
    have : 1 ≤ r ^ 4 := Nat.one_le_pow _ _ (by omega); push_cast; zify at this; linarith
  have hz : ∀ l, WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_172 p (matrixLinearDef_134 r m) K (m + 1) Finset.univ) ((6 * r ^ 4 : ℕ) : ℤ) m (IsMatrixLinearExistsPred624 p K r m l) := by
    intro l
    by_cases ha : l = ArtinGaloisFramesNs.absDef_20
    · subst ha; rw [witt_subspace_eq_lem_1102]; exact witt_subspace_prop_of_mvpoly_poly_lem_122 _ (polynomial_rings_le_lem_762 hr 0).1
    by_cases hb : l = ArtinGaloisFramesNs.matrix_linear_eq_lem_4104
    · subst hb; rw [witt_subspace_eq_lem_1290]; exact witt_subspace_prop_of_mvpoly_poly_lem_122 _ (polynomial_rings_le_lem_762 hr 1).1
    rw [witt_subspace_ne_lem_2 ha hb]
    exact (witt_subspace_prop_lem_954 l).mono WittSubspaceNs372.mono_mem_lem_16 h1
  have := WittSubspaceNs372.witt_subspace_mem_of_coeff_lem_10 (fun _ => le_rfl) hz hQ
  rw [witt_subspace_eq_lem_3344]
  convert this using 2
  push_cast; ring

theorem witt_subspace_mem_lem_628 (hr : 2 ≤ r) (x y : ℝ) (Q : CoreArithmeticNs16 K (matrixLinearDef_134 r m)) (hy : 0 ≤ y) (hx : Q ∈ IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) K 1 x)
    (hab : Q ∈ IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) K (wittSubspaceDef_564 {ArtinGaloisFramesNs.absDef_20, ArtinGaloisFramesNs.matrix_linear_eq_lem_4104}) y) :
    core_arithmetic_eq_lem_8322 p K r m Q ∈ IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) K 1 (x + 6 * r ^ 4 * y) ∧
      core_arithmetic_eq_lem_8322 p K r m Q ∈ IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) K (wittSubspaceDef_564 {ArtinGaloisFramesNs.absDef_20, ArtinGaloisFramesNs.matrix_linear_eq_lem_4104}) y := by
  set U := threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K
  obtain ⟨h_eq_hyp_5188, hRb⟩ := tot_deg_le_lem_170 hr
  have core_arithmetic_eq_lem_23628 : (0 : ℤ) ≤ 6 * (r : ℤ) ^ 4 := by positivity
  constructor
  · have hz : ∀ l, WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_172 p (matrixLinearDef_134 r m) K (m + 1) Finset.univ) (wittSubspaceDef_936 r l) m (wittSubspaceDef_942 p K r m l) := by
      intro l
      by_cases ha : l = ArtinGaloisFramesNs.absDef_20
      · subst ha
        have hg : ((wittSubspaceDef_936 r ArtinGaloisFramesNs.absDef_20 : ℕ) : ℤ) = 1 + 6 * r ^ 4 := by simp [wittSubspaceDef_936, wittSubspaceDef_820]
        rw [hg, witt_subspace_eq_lem_1436]
        refine ((witt_subspace_prop_lem_954 _).mono WittSubspaceNs372.mono_mem_lem_16 (by linarith)).add
          ((witt_subspace_prop_of_mvpoly_poly_lem_122 (mvpolyPolyDef_726 r) h_eq_hyp_5188).mono WittSubspaceNs372.mono_mem_lem_16 (by push_cast; linarith))
      by_cases hb : l = ArtinGaloisFramesNs.matrix_linear_eq_lem_4104
      · subst hb
        have hg : ((wittSubspaceDef_936 r ArtinGaloisFramesNs.matrix_linear_eq_lem_4104 : ℕ) : ℤ) = 1 + 6 * r ^ 4 := by simp [wittSubspaceDef_936, wittSubspaceDef_820]
        rw [hg, witt_subspace_eq_lem_3502]
        refine ((witt_subspace_prop_lem_954 _).mono WittSubspaceNs372.mono_mem_lem_16 (by linarith)).add
          ((witt_subspace_prop_of_mvpoly_poly_lem_122 (mvpolyPolyPrimeDef_4 r) hRb).mono WittSubspaceNs372.mono_mem_lem_16 (by push_cast; linarith))
      have hg : ((wittSubspaceDef_936 r l : ℕ) : ℤ) = 1 := by simp [wittSubspaceDef_936, wittSubspaceDef_820, ha, hb]
      rw [hg, witt_subspace_eq_lem_224 ha hb]
      exact witt_subspace_prop_lem_954 l
    have hA : Q ∈ IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) K (fun l => ((wittSubspaceDef_936 r l : ℕ) : ℝ)) (x + 6 * r ^ 4 * y) := by
      refine supp_iff_lem_50.2 fun a ha => ?_
      have h1 := supp_iff_lem_50.1 hx a ha
      have h2 := supp_iff_lem_50.1 hab a ha
      have e : deg_ne_lem p (fun l => ((wittSubspaceDef_936 r l : ℕ) : ℝ)) a = deg_ne_lem p 1 a + 6 * (r : ℝ) ^ 4 * deg_ne_lem p (wittSubspaceDef_564 {ArtinGaloisFramesNs.absDef_20, ArtinGaloisFramesNs.matrix_linear_eq_lem_4104}) a := by
        rw [sum_eq_lem_1924, sum_eq_lem_1924, sum_eq_lem_1924, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l _ => ?_
        by_cases hl : l ∈ ({ArtinGaloisFramesNs.absDef_20, ArtinGaloisFramesNs.matrix_linear_eq_lem_4104} : Finset (ArtinGaloisFramesNs r)) <;> simp [wittSubspaceDef_936, wittSubspaceDef_820, wittSubspaceDef_564, hl] <;> ring
      rw [e]
      have : (0 : ℝ) ≤ 6 * (r : ℝ) ^ 4 := by positivity
      nlinarith
    have := witt_subspace_prop_lem_1004 hz hA
    rw [WittSubspaceNs372.witt_subspace_eq_lem_980] at this
    rw [witt_subspace_eq_lem_622]; exact this
  · set U' : ArtinGaloisFramesNs r → WittVector p (CoreArithmeticNs16 K (matrixLinearDef_134 r m)) := fun s => if s ∈ wittSubspaceDef_820 r then 0 else U s
    have hU' : ∀ s, WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_172 p (matrixLinearDef_134 r m) K (m + 1) (wittSubspaceDef_820 r)) 0 m (U' s) := by
      intro s
      by_cases hs : s ∈ wittSubspaceDef_820 r
      · simp only [U', if_pos hs]; exact WittJetPolynomials.LinearRecurrenceNs54.mvpoly_poly_eq_lem_20
      · simp only [U', if_neg hs]; exact (witt_subspace_eq_lem_2724 (wittSubspaceDef_820 r) s).core_arithmetic_eq_lem_216 (by simp [hs])
    have hcong : ∀ y, y ≠ ArtinGaloisFramesNs.absDef_20 → y ≠ ArtinGaloisFramesNs.matrix_linear_eq_lem_4104 → U y = U' y := fun y ha hb => by simp [U', wittSubspaceDef_820, ha, hb]
    have h0 : ∀ R : MvPolynomial (ArtinGaloisFramesNs r) ℤ, aeval U R = aeval U' R →
        WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_172 p (matrixLinearDef_134 r m) K (m + 1) (wittSubspaceDef_820 r)) 1 m (aeval U R) := by
      intro R hR
      rw [hR]
      exact (witt_subspace_prop_of_witt_mvpoly_lem_64 WittSubspaceNs372.mono_mem_lem_16 le_rfl hU' R).mono WittSubspaceNs372.mono_mem_lem_16 (by simp)
    have hc := witt_subspace_eq_lem_60 hcong
    have hz : ∀ l, WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_172 p (matrixLinearDef_134 r m) K (m + 1) (wittSubspaceDef_820 r)) (wittSubspaceDef_254 r l) m (wittSubspaceDef_942 p K r m l) := by
      intro l
      by_cases ha : l = ArtinGaloisFramesNs.absDef_20
      · subst ha
        have hg : ((wittSubspaceDef_254 r ArtinGaloisFramesNs.absDef_20 : ℕ) : ℤ) = 1 := by simp [wittSubspaceDef_254, wittSubspaceDef_820]
        rw [hg, witt_subspace_eq_lem_1436]
        exact ((witt_subspace_eq_lem_2724 (wittSubspaceDef_820 r) _).core_arithmetic_eq_lem_216 (by simp [wittSubspaceDef_820])).add (h0 _ hc.1)
      by_cases hb : l = ArtinGaloisFramesNs.matrix_linear_eq_lem_4104
      · subst hb
        have hg : ((wittSubspaceDef_254 r ArtinGaloisFramesNs.matrix_linear_eq_lem_4104 : ℕ) : ℤ) = 1 := by simp [wittSubspaceDef_254, wittSubspaceDef_820]
        rw [hg, witt_subspace_eq_lem_3502]
        exact ((witt_subspace_eq_lem_2724 (wittSubspaceDef_820 r) _).core_arithmetic_eq_lem_216 (by simp [wittSubspaceDef_820])).add (h0 _ hc.2)
      rw [witt_subspace_eq_lem_224 ha hb]
      exact (witt_subspace_eq_lem_2724 (wittSubspaceDef_820 r) l).core_arithmetic_eq_lem_216 (by simp [wittSubspaceDef_254])
    have hw : (fun l => ((wittSubspaceDef_254 r l : ℕ) : ℝ)) = wittSubspaceDef_564 (wittSubspaceDef_820 r) := by
      funext l; simp only [wittSubspaceDef_254, wittSubspaceDef_564]; split_ifs <;> simp
    have := witt_subspace_prop_lem_1004 hz (hw ▸ hab)
    rw [witt_subspace_eq_lem_622]; exact this

end PolynomialRingsLemmasNs
end WittSubspaceMainNs4

theorem witt_subspace_eq_lem_2134 : IsPrimeCoeffNePred := by
  intro p _ r m hr
  refine ⟨fun Q => WittSubspaceMainNs4.witt_subspace_eq_lem_2666 Q, fun j hj => ⟨WittSubspaceMainNs4.coeff_eq_lem_668 j hj, WittSubspaceMainNs4.coeff_eq_lem_74 j hj⟩,
    fun y j hj ha hb => WittSubspaceMainNs4.witt_subspace_eq_lem_346 y j hj ha hb, fun x Q _ hQ => WittSubspaceMainNs4.witt_subspace_mem_lem_242 hr x Q hQ,
    fun x y Q hy hx hab => WittSubspaceMainNs4.witt_subspace_mem_lem_628 hr x y Q hy hx hab⟩

end Arithmetic2.A
