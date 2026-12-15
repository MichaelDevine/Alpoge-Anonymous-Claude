import Proofs.MatrixLinear.CoreArithmeticNs1312MatrixLinear1212
import Proofs.MatrixLinear.WittSubspaceNs1048SuppSumMem
import Proofs.WittSubspace.WittSubspaceNs372PrimeEqPred54
import Proofs.WittSubspace.WittSubspaceNs882WittSubspace22
import Proofs.PolynomialRings.ExplicitBoundsPolynomialRingsNs2274

section

noncomputable section

namespace ExplicitBounds.CoreArithmeticNs1312

open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial ExplicitBounds.WittSubspaceNs1048
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6)

section h_step_hyp_23148

variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {Φ : WittJetPolynomials.FilteredRingGrading S} {m : ℕ}

private theorem witt_eq_lem_70 (c : ℤ) : WittJetPolynomials.LinearRecurrenceNs54 Φ 0 m (c : WittVector p S) := by
  induction c using Int.induction_on with
  | zero => simpa using WittJetPolynomials.LinearRecurrenceNs54.mvpoly_poly_eq_lem_20
  | succ i ih => push_cast; exact ih.add WittJetPolynomials.LinearRecurrenceNs54.mvpoly_poly_eq_lem
  | pred i ih => simpa [sub_eq_add_neg] using ih.add WittJetPolynomials.LinearRecurrenceNs54.mvpoly_poly_eq_lem.mvpoly_poly_eq_lem_14

private theorem sum_prod_mem_of_witt_lem_8 {ι : Type} (t : Finset ι) {c : ι → WittVector p S} {γ : ι → ℤ}
    (h : ∀ i ∈ t, WittJetPolynomials.LinearRecurrenceNs54 Φ (γ i) m (c i)) : WittJetPolynomials.LinearRecurrenceNs54 Φ (∑ i ∈ t, γ i) m (∏ i ∈ t, c i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using WittJetPolynomials.LinearRecurrenceNs54.mvpoly_poly_eq_lem
  | insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).mul (ih fun l hl => h l (Finset.mem_insert_of_mem hl))

private theorem witt_subspace_prop_of_witt_mvpoly_lem_64 (hm : Monotone Φ.F) {σ : Type} {U : σ → WittVector p S} {e : ℤ}
    (he : 0 ≤ e) (hU : ∀ s, WittJetPolynomials.LinearRecurrenceNs54 Φ e m (U s)) (f : MvPolynomial σ ℤ) :
    WittJetPolynomials.LinearRecurrenceNs54 Φ (f.totalDegree * e) m (aeval U f) := by
  classical
  rw [show aeval U f = ∑ a ∈ f.support, aeval U (monomial a (f.coeff a)) by
    conv_lhs => rw [f.as_sum]
    rw [map_sum]]
  refine WittJetPolynomials.LinearRecurrenceNs54.core_arithmetic_prop_lem_8 fun a ha => ?_
  rw [aeval_monomial]
  have h1 : WittJetPolynomials.LinearRecurrenceNs54 Φ (∑ n ∈ a.support, ((a n : ℕ) : ℤ) * e) m (∏ n ∈ a.support, U n ^ a n) :=
    sum_prod_mem_of_witt_lem_8 _ fun n _ => (hU n).pow (a n)
  have h2 := (witt_eq_lem_70 (Φ := Φ) (p := p) (m := m) (f.coeff a)).mul h1
  rw [zero_add] at h2
  have h3 : ∑ n ∈ a.support, ((a n : ℕ) : ℤ) * e ≤ f.totalDegree * e := by
    rw [← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ he
    have := le_totalDegree ha
    simp only [Finsupp.sum] at this
    exact_mod_cast this
  exact WittJetPolynomials.LinearRecurrenceNs54.mono hm (by simpa [algebraMap_int_eq, Finsupp.prod] using h2) h3

end h_step_hyp_23148

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_142 {σ A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (g : σ → A)
    (f : MvPolynomial σ ℤ) : φ (aeval g f) = aeval (fun s => φ (g s)) f :=
  AlgHom.congr_fun (comp_aeval g φ.toIntAlgHom) f

section Points

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ)

private def wittSubspaceDef_1032 : ArtinGaloisNs1088 p (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs r) (CoreArithmeticNs16 K (matrixLinearDef_1212 r m)) := fun y =>
  if y = Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.absDef_20 then
    threeSiteGhzOrWittVar p (matrixLinearDef_1212 r m) K Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.absDef_20 + aeval (threeSiteGhzOrWittVar p (matrixLinearDef_1212 r m) K) (mvpolyPolyDef_336
            r)
  else if y = Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.matrix_linear_eq_lem_4104 then
    threeSiteGhzOrWittVar p (matrixLinearDef_1212 r m) K Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.matrix_linear_eq_lem_4104 + aeval (threeSiteGhzOrWittVar p (matrixLinearDef_1212 r m) K) (mvpolyPolyPrimeDef_26
            r)
  else threeSiteGhzOrWittVar p (matrixLinearDef_1212 r m) K y

private def wittSubspaceDef_108 : ArtinGaloisNs1088 p (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs r) (CoreArithmeticNs16 K (matrixLinearDef_1212 r m)) := fun y =>
  if y = Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.absDef_20 then
    threeSiteGhzOrWittVar p (matrixLinearDef_1212 r m) K Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.absDef_20 - aeval (threeSiteGhzOrWittVar p (matrixLinearDef_1212 r m) K) (mvpolyPolyDef_336
            r)
  else if y = Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.matrix_linear_eq_lem_4104 then
    threeSiteGhzOrWittVar p (matrixLinearDef_1212 r m) K Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.matrix_linear_eq_lem_4104 - aeval (threeSiteGhzOrWittVar p (matrixLinearDef_1212 r m) K) (mvpolyPolyPrimeDef_26
            r)
  else threeSiteGhzOrWittVar p (matrixLinearDef_1212 r m) K y

private theorem witt_subspace_eq_lem_1126 :
    core_arithmetic_eq_lem_8322 p K r m = ev (p := p) K (matrixLinearDef_1212 r m) (wittSubspaceDef_1032 p K r m) := rfl

private theorem witt_subspace_eq_lem_2776 :
    matrixLinearDef_332 p K r m = ev (p := p) K (matrixLinearDef_1212 r m) (wittSubspaceDef_108 p K r m) := rfl

end Points

private theorem matrix_linear_eq_zero_lem_86 (r : ℕ) : Arithmetic2.WittSubspaceNs70.rel r 0 = X Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.absDef_20 - mvpolyPolyDef_336 r := rfl

private theorem matrix_eq_lem_2910 (r : ℕ) : Arithmetic2.WittSubspaceNs70.rel r 1 = X Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.matrix_linear_eq_lem_4104 - mvpolyPolyPrimeDef_26 r := rfl

private theorem witt_subspace_eq_lem_782 {r : ℕ} {A : Type} [CommRing A] {f f' : Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs r → A}
    (h : ∀ y, y ≠ Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.absDef_20 → y ≠ Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.matrix_linear_eq_lem_4104 → f y = f' y) :
    aeval f (mvpolyPolyDef_336 r) = aeval f' (mvpolyPolyDef_336 r) ∧
      aeval f (mvpolyPolyPrimeDef_26 r) = aeval f' (mvpolyPolyPrimeDef_26 r) := by
  have hu : ∀ v j, f (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.u v j) = f' (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.u v j) :=
      fun v j => h _ (by simp) (by simp)
  have hq : ∀ i, f (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.q i) = f' (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.q i) :=
      fun i => h _ (by simp) (by simp)
  have matrix_linear_ne_zero_lem_686 : f Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.polynomial_rings_exists_lem_10 = f' Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.polynomial_rings_exists_lem_10 := h _ (by simp) (by simp)
  have hbe : f Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.artinGaloisDef_44 = f' Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.artinGaloisDef_44 := h _ (by simp) (by simp)
  constructor <;> simp [mvpolyPolyDef_336, mvpolyPolyPrimeDef_26, Arithmetic2.WittSubspaceNs70.tensorPower, map_prod, hu, hq, matrix_linear_ne_zero_lem_686, hbe]

section Points

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}

private theorem witt_subspace_eq_lem_2358 {y : Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs r} (ha : y ≠ Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.absDef_20) (hb : y ≠
    Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.matrix_linear_eq_lem_4104) :
    wittSubspaceDef_1032 p K r m y = threeSiteGhzOrWittVar p (matrixLinearDef_1212 r m) K y ∧
      wittSubspaceDef_108 p K r m y = threeSiteGhzOrWittVar p (matrixLinearDef_1212 r m) K y := by
  simp [wittSubspaceDef_1032, wittSubspaceDef_108, ha, hb]

private theorem witt_subspace_eq_lem_956 :
    wittSubspaceDef_108 p K r m Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.absDef_20 = submoduleDef_218 p K r m 0 := by
  simp [wittSubspaceDef_108, submoduleDef_218, matrix_linear_eq_zero_lem_86, map_sub]

private theorem witt_subspace_eq_lem_2850 :
    wittSubspaceDef_108 p K r m Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.matrix_linear_eq_lem_4104 = submoduleDef_218 p K r m 1 := by
  simp [wittSubspaceDef_108, submoduleDef_218, matrix_eq_lem_2910, map_sub]

end Points

theorem witt_subspace_eq_of_prime_lem_126 (p : ℕ) [Fact p.Prime] (r m : ℕ) (Q : CoreArithmeticNs16 (AlgClosureLoc6 p) (matrixLinearDef_1212 r m)) :
    matrixLinearDef_332 p (AlgClosureLoc6 p) r m (core_arithmetic_eq_lem_8322 p (AlgClosureLoc6 p) r m Q) = Q := by
  set K := AlgClosureLoc6 p
  set φ : CoreArithmeticNs16 K (matrixLinearDef_1212 r m) →+* CoreArithmeticNs16 K (matrixLinearDef_1212 r m) := (matrixLinearDef_332 p K r m).toRingHom
  set U := threeSiteGhzOrWittVar p (matrixLinearDef_1212 r m) K
  set z := wittSubspaceDef_108 p K r m
  have hT : ∀ l, WittVector.truncate (m + 1) (WittVector.map φ (U l)) =
      WittVector.truncate (m + 1) (z l) := witt_eq_lem_228 (K := K) z
  have hR : ∀ R : MvPolynomial (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs r) ℤ, aeval z R = aeval U R →
      WittVector.truncate (m + 1) (WittVector.map φ (aeval U R)) =
        WittVector.truncate (m + 1) (aeval U R) := by
    intro R h_norm_le_hyp_36
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_142, polynomial_rings_eq_of_mvpoly_poly_lem_142 (WittVector.truncate (m + 1))]
    simp only [hT]
    rw [← polynomial_rings_eq_of_mvpoly_poly_lem_142 (WittVector.truncate (m + 1)) z R, h_norm_le_hyp_36]
  have hc := witt_subspace_eq_lem_782 (f := z) (f' := U) fun y ha hb =>
    (witt_subspace_eq_lem_2358 ha hb).2
  have h : ∀ l, WittVector.truncate (matrixLinearDef_1212 r m l) (ArtinGaloisNs1088.map φ (wittSubspaceDef_1032 p K r m) l) =
      WittVector.truncate (matrixLinearDef_1212 r m l) (U l) := by
    intro l
    change WittVector.truncate (m + 1) (WittVector.map φ (wittSubspaceDef_1032 p K r m l)) = _
    by_cases ha : l = Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.absDef_20
    · subst ha
      rw [show wittSubspaceDef_1032 p K r m Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.absDef_20 = U Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.absDef_20 + aeval U
          (mvpolyPolyDef_336 r) by simp [wittSubspaceDef_1032, U],
        map_add, map_add, hR _ hc.1, hT,
        show z Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.absDef_20 = U Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.absDef_20 - aeval U (mvpolyPolyDef_336 r)
            by simp [z, wittSubspaceDef_108, U],
        map_sub, sub_add_cancel]
    by_cases hb : l = Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.matrix_linear_eq_lem_4104
    · subst hb
      rw [show wittSubspaceDef_1032 p K r m Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.matrix_linear_eq_lem_4104 = U Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.matrix_linear_eq_lem_4104 + aeval U
          (mvpolyPolyPrimeDef_26 r) by
          simp [wittSubspaceDef_1032, U],
        map_add, map_add, hR _ hc.2, hT,
        show z Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.matrix_linear_eq_lem_4104 = U Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.matrix_linear_eq_lem_4104 - aeval U (mvpolyPolyPrimeDef_26 r)
            by simp [z, wittSubspaceDef_108, U],
        map_sub, sub_add_cancel]
    rw [(witt_subspace_eq_lem_2358 ha hb).1, hT]
    exact congrArg _ (witt_subspace_eq_lem_2358 ha hb).2
  calc matrixLinearDef_332 p K r m (core_arithmetic_eq_lem_8322 p K r m Q)
      = ev K (matrixLinearDef_1212 r m) (ArtinGaloisNs1088.map φ (wittSubspaceDef_1032 p K r m)) Q := by
        rw [witt_subspace_eq_lem_1126]; exact witt_eq_lem_238 _ _ _
    _ = ev K (matrixLinearDef_1212 r m) U Q := by rw [combinatorics_graph_eq_of_supp_zmod_lem_2 h]
    _ = Q := witt_subspace_eq_lem_1172 Q

theorem coeff_eq_of_prime_lem_14 (p : ℕ) [Fact p.Prime] (r m j : ℕ) (hj : j < m + 1) :
    matrixLinearDef_332 p (AlgClosureLoc6 p) r m (X ⟨(Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.absDef_20, j), hj⟩) = (submoduleDef_218 p _ r m 0).coeff
        j := by
  refine (ideal_eq_lem_354 (p := p) (K := AlgClosureLoc6 p) (dep := matrixLinearDef_1212 r m) _ ⟨(Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.absDef_20, j),
      hj⟩).trans ?_
  change (wittSubspaceDef_108 p (AlgClosureLoc6 p) r m Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.absDef_20).coeff j = _
  rw [witt_subspace_eq_lem_956]

theorem coeff_eq_of_prime_lem_8 (p : ℕ) [Fact p.Prime] (r m j : ℕ) (hj : j < m + 1) :
    matrixLinearDef_332 p (AlgClosureLoc6 p) r m (X ⟨(Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.matrix_linear_eq_lem_4104, j), hj⟩) = (submoduleDef_218 p _ r m 1).coeff
        j := by
  refine (ideal_eq_lem_354 (p := p) (K := AlgClosureLoc6 p) (dep := matrixLinearDef_1212 r m) _ ⟨(Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.matrix_linear_eq_lem_4104, j),
      hj⟩).trans ?_
  change (wittSubspaceDef_108 p (AlgClosureLoc6 p) r m Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.matrix_linear_eq_lem_4104).coeff j = _
  rw [witt_subspace_eq_lem_2850]

theorem witt_subspace_eq_of_prime_lem_54 (p : ℕ) [Fact p.Prime] (r m : ℕ) (y : Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs r) (j : ℕ) (hj : j <
    m + 1)
    (ha : y ≠ Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.absDef_20) (hb : y ≠ Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.matrix_linear_eq_lem_4104) :
    matrixLinearDef_332 p (AlgClosureLoc6 p) r m (X ⟨(y, j), hj⟩) = X ⟨(y, j), hj⟩ := by
  refine (ideal_eq_lem_354 (p := p) (K := AlgClosureLoc6 p) (dep := matrixLinearDef_1212 r m) _ ⟨(y, j), hj⟩).trans ?_
  change (wittSubspaceDef_108 p (AlgClosureLoc6 p) r m y).coeff j = _
  rw [(witt_subspace_eq_lem_2358 ha hb).2]
  exact WittSubspaceNs882.witt_coeff_eq_lem_34 (p := p) (K := AlgClosureLoc6 p) (dep := matrixLinearDef_1212 r m) (l := y) hj

section Degrees

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}

private theorem witt_subspace_prop_lem_422 {T : Finset (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs r)} {g : Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs r → ℕ}
    {z : ArtinGaloisNs1088 p (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs r) (CoreArithmeticNs16 K (matrixLinearDef_1212 r m))}
    (hz : ∀ l, WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_172 p (matrixLinearDef_1212 r m) K (m + 1) T) (g l) m (z l))
    {A : CoreArithmeticNs16 K (matrixLinearDef_1212 r m)} {γ : ℝ}
    (hA : A ∈ IsSubmoduleAbsLePred p (matrixLinearDef_1212 r m) K (fun l => (g l : ℝ)) γ) :
    ev (p := p) K (matrixLinearDef_1212 r m) z A ∈ IsSubmoduleAbsLePred p (matrixLinearDef_1212 r m) K (wittSubspaceDef_564 T) γ := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h1 := witt_subspace_mem_of_mono_supp_lem (Q := A) (wittSubspaceDef_172 p (matrixLinearDef_1212 r m) K (m + 1) T)
    WittSubspaceNs372.mono_mem_lem_16 WittSubspaceNs372.mono_mem_lem_4 (z := z) (g := fun l => (g l : ℤ))
    (fun l j hj => hz l j (Nat.lt_succ_iff.1 hj)) (x := ⌊γ * (p : ℝ) ^ (m + 1) / p⌋)
    fun a ha => by
      have h2 := supp_iff_lem_50.1 hA a ha
      rw [sum_eq_lem_1924] at h2
      have e : ∑ l, (g l : ℝ) * ((absDef_436 p a l : ℝ) * p / (p : ℝ) ^ (matrixLinearDef_1212 r m l)) =
          (∑ l, (g l : ℝ) * (absDef_436 p a l : ℝ)) * p / (p : ℝ) ^ (m + 1) := by
        rw [Finset.sum_mul, Finset.sum_div]
        exact Finset.sum_congr rfl fun l _ => by ring
      rw [e, div_le_iff₀ (by positivity)] at h2
      rw [Int.le_floor, le_div_iff₀ hp]
      push_cast
      linarith
  refine supp_iff_lem_50.2 fun a ha =>
    (supp_iff_lem_50.1 (WittSubspaceNs372.matrix_linear_mem_lem_2724 (fun _ => le_rfl) h1) a ha).trans ?_
  rw [div_le_iff₀ (by positivity), ← le_div_iff₀ hp]
  exact Int.floor_le _

private theorem witt_subspace_eq_lem_2724 (T : Finset (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs r)) (l : Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs r) :
    WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_172 p (matrixLinearDef_1212 r m) K (m + 1) T) (if l ∈ T then 1 else 0) m
      (threeSiteGhzOrWittVar p (matrixLinearDef_1212 r m) K l) :=
  (witt_subspace_mem_lem_172 (p := p) (K := K) T l m).core_arithmetic_eq_lem_216 (by split_ifs <;> simp)

private theorem witt_subspace_prop_lem_954 (l : Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs r) :
    WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_172 p (matrixLinearDef_1212 r m) K (m + 1) Finset.univ) 1 m
      (threeSiteGhzOrWittVar p (matrixLinearDef_1212 r m) K l) := by
  simpa using witt_subspace_eq_lem_2724 (p := p) (K := K) (m := m) Finset.univ l

private theorem witt_subspace_prop_of_mvpoly_poly_lem_182 (f : MvPolynomial (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs r) ℤ) {c : ℕ} (hf : f.totalDegree ≤ c)
    :
    WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_172 p (matrixLinearDef_1212 r m) K (m + 1) Finset.univ) c m
      (aeval (threeSiteGhzOrWittVar p (matrixLinearDef_1212 r m) K) f) :=
  (witt_subspace_prop_of_witt_mvpoly_lem_64 WittSubspaceNs372.mono_mem_lem_16 zero_le_one witt_subspace_prop_lem_954 f).mono
    WittSubspaceNs372.mono_mem_lem_16 (by rw [mul_one]; exact_mod_cast hf)

private theorem tot_deg_le_lem_148 (hr : 2 ≤ r) :
    (mvpolyPolyDef_336 r).totalDegree ≤ 6 * r ^ 4 ∧ (mvpolyPolyPrimeDef_26 r).totalDegree ≤ 6 * r ^ 4 := by
  have h1 : 1 ≤ 6 * r ^ 4 := by have := Nat.one_le_pow 4 r (by omega); omega
  have hX (y : Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs r) := (totalDegree_X (R := ℤ) y).trans_le h1
  constructor
  · rw [show mvpolyPolyDef_336 r = X Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.absDef_20 - Arithmetic2.WittSubspaceNs70.rel r 0 by rw [matrix_linear_eq_zero_lem_86]; ring]
    exact (totalDegree_sub _ _).trans (max_le (hX _) (polynomial_rings_prop_lem_1190 hr 0).1)
  · rw [show mvpolyPolyPrimeDef_26 r = X Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.matrix_linear_eq_lem_4104 - Arithmetic2.WittSubspaceNs70.rel r 1 by rw [matrix_eq_lem_2910]; ring]
    exact (totalDegree_sub _ _).trans (max_le (hX _) (polynomial_rings_prop_lem_1190 hr 1).1)

end Degrees

theorem witt_subspace_mem_of_prime_lem_10 (p : ℕ) [Fact p.Prime] (r m : ℕ) (hr : 2 ≤ r) (x : ℝ)
    (Q : CoreArithmeticNs16 (AlgClosureLoc6 p) (matrixLinearDef_1212 r m)) (hQ : Q ∈ IsSubmoduleAbsLePred p (matrixLinearDef_1212 r m) _ 1 x) :
    matrixLinearDef_332 p (AlgClosureLoc6 p) r m Q ∈ IsSubmoduleAbsLePred p (matrixLinearDef_1212 r m) _ 1 (6 * r ^ 4 * x) := by
  have h1 : (1 : ℤ) ≤ ((6 * r ^ 4 : ℕ) : ℤ) := by
    exact_mod_cast (show 1 ≤ 6 * r ^ 4 by have := Nat.one_le_pow 4 r (by omega); omega)
  have hz : ∀ l, WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_172 p (matrixLinearDef_1212 r m) (AlgClosureLoc6 p) (m + 1) Finset.univ)
      ((6 * r ^ 4 : ℕ) : ℤ) m (wittSubspaceDef_108 p (AlgClosureLoc6 p) r m l) := by
    intro l
    by_cases ha : l = Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.absDef_20
    · subst ha; rw [witt_subspace_eq_lem_956]; exact witt_subspace_prop_of_mvpoly_poly_lem_182 _ (polynomial_rings_prop_lem_1190 hr 0).1
    by_cases hb : l = Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.matrix_linear_eq_lem_4104
    · subst hb; rw [witt_subspace_eq_lem_2850]; exact witt_subspace_prop_of_mvpoly_poly_lem_182 _ (polynomial_rings_prop_lem_1190 hr 1).1
    rw [(witt_subspace_eq_lem_2358 ha hb).2]
    exact witt_subspace_prop_lem_954 l |>.mono WittSubspaceNs372.mono_mem_lem_16 h1
  have := WittSubspaceNs372.witt_subspace_mem_of_coeff_lem_10 (fun _ => le_rfl) hz hQ
  rw [witt_subspace_eq_lem_2776]
  convert this using 2
  push_cast; ring

theorem witt_subspace_mem_of_prime_lem_34 (p : ℕ) [Fact p.Prime] (r m : ℕ) (hr : 2 ≤ r) (x y : ℝ)
    (Q : CoreArithmeticNs16 (AlgClosureLoc6 p) (matrixLinearDef_1212 r m)) (hy : 0 ≤ y) (hx : Q ∈ IsSubmoduleAbsLePred p (matrixLinearDef_1212 r m) _ 1 x)
    (hQ : Q ∈ IsSubmoduleAbsLePred p (matrixLinearDef_1212 r m) _ (wittSubspaceDef_564 {Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.absDef_20, Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.matrix_linear_eq_lem_4104}) y) :
    core_arithmetic_eq_lem_8322 p (AlgClosureLoc6 p) r m Q ∈ IsSubmoduleAbsLePred p (matrixLinearDef_1212 r m) _ 1 (x + 6 * r ^ 4 * y) ∧
      core_arithmetic_eq_lem_8322 p (AlgClosureLoc6 p) r m Q ∈ IsSubmoduleAbsLePred p (matrixLinearDef_1212 r m) _ (wittSubspaceDef_564 {Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.absDef_20,
          Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.matrix_linear_eq_lem_4104}) y := by
  set K := AlgClosureLoc6 p
  set T : Finset (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs r) := {Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.absDef_20, Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.matrix_linear_eq_lem_4104}
  set U := threeSiteGhzOrWittVar p (matrixLinearDef_1212 r m) K
  set z := wittSubspaceDef_1032 p K r m
  obtain ⟨hA, hB⟩ := tot_deg_le_lem_148 hr
  rw [witt_subspace_eq_lem_1126]
  constructor
  ·
    set g : Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs r → ℕ := fun l => if l ∈ T then 1 + 6 * r ^ 4 else 1
    have hz : ∀ l, WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_172 p (matrixLinearDef_1212 r m) K (m + 1) Finset.univ) (g l) m (z l) := by
      intro l
      have hU := witt_subspace_prop_lem_954 (p := p) (K := K) (m := m) l
      by_cases ha : l = Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.absDef_20
      · subst ha
        simp only [g, z, wittSubspaceDef_1032, T, Finset.mem_insert_self, ↓reduceIte]
        push_cast
        exact (hU.mono WittSubspaceNs372.mono_mem_lem_16 (by simp)).add
          ((witt_subspace_prop_of_mvpoly_poly_lem_182 _ hA).mono WittSubspaceNs372.mono_mem_lem_16 (by simp))
      by_cases hb : l = Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.matrix_linear_eq_lem_4104
      · subst hb
        simp only [g, z, wittSubspaceDef_1032, T, ha, Finset.mem_insert, Finset.mem_singleton, or_true,
          ↓reduceIte]
        push_cast
        exact (hU.mono WittSubspaceNs372.mono_mem_lem_16 (by simp)).add
          ((witt_subspace_prop_of_mvpoly_poly_lem_182 _ hB).mono WittSubspaceNs372.mono_mem_lem_16 (by simp))
      simpa [g, z, T, ha, hb, (witt_subspace_eq_lem_2358 ha hb).1] using hU
    have hg : Q ∈ IsSubmoduleAbsLePred p (matrixLinearDef_1212 r m) K (fun l => (g l : ℝ)) (x + 6 * r ^ 4 * y) := by
      refine supp_iff_lem_50.2 fun a ha => ?_
      have e : deg_ne_lem p (fun l => (g l : ℝ)) a = deg_ne_lem p 1 a + 6 * (r : ℝ) ^ 4 * deg_ne_lem p (wittSubspaceDef_564 T) a := by
        rw [sum_eq_lem_1924, sum_eq_lem_1924, sum_eq_lem_1924, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l _ => ?_
        by_cases hl : l ∈ T
        · simp [g, wittSubspaceDef_564, hl]; ring
        · simp [g, wittSubspaceDef_564, hl]
      rw [e]
      have := supp_iff_lem_50.1 hx a ha
      have := supp_iff_lem_50.1 hQ a ha
      have : (0 : ℝ) ≤ 6 * (r : ℝ) ^ 4 := by positivity
      nlinarith
    simpa [WittSubspaceNs372.witt_subspace_eq_lem_980] using witt_subspace_prop_lem_422 hz hg
  ·
    set U' : Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs r → WittVector p (CoreArithmeticNs16 K (matrixLinearDef_1212 r m)) :=
        fun s => if s ∈ T then 0 else U s
    have hU' : ∀ s, WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_172 p (matrixLinearDef_1212 r m) K (m + 1) T) 0 m (U' s) := by
      intro s
      by_cases hs : s ∈ T
      · simpa [U', hs] using WittJetPolynomials.LinearRecurrenceNs54.mvpoly_poly_eq_lem_20
      · simpa [U', hs] using witt_subspace_eq_lem_2724 (p := p) (K := K) (m := m) T s
    have hc := witt_subspace_eq_lem_782 (f := U) (f' := U') fun s ha hb => by simp [U', T, ha, hb]
    have h0 : ∀ R : MvPolynomial (Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs r) ℤ, aeval U R = aeval U' R →
        WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_172 p (matrixLinearDef_1212 r m) K (m + 1) T) 1 m (aeval U R) := by
      intro R hR
      rw [hR]
      exact (witt_subspace_prop_of_witt_mvpoly_lem_64 WittSubspaceNs372.mono_mem_lem_16 le_rfl hU' R).mono WittSubspaceNs372.mono_mem_lem_16 (by simp)
    set w : Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs r → ℕ := fun l => if l ∈ T then 1 else 0
    have hz : ∀ l, WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_172 p (matrixLinearDef_1212 r m) K (m + 1) T) (w l) m (z l) := by
      intro l
      by_cases ha : l = Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.absDef_20
      · subst ha
        simpa [w, z, wittSubspaceDef_1032, T] using
          (witt_subspace_eq_lem_2724 (p := p) (K := K) (m := m) T Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.absDef_20).add (h0 _ hc.1)
      by_cases hb : l = Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.matrix_linear_eq_lem_4104
      · subst hb
        simpa [w, z, wittSubspaceDef_1032, T, ha] using
          (witt_subspace_eq_lem_2724 (p := p) (K := K) (m := m) T Arithmetic2.WittSubspaceNs70.ArtinGaloisFramesNs.matrix_linear_eq_lem_4104).add (h0 _ hc.2)
      simpa [w, z, (witt_subspace_eq_lem_2358 ha hb).1] using witt_subspace_eq_lem_2724 (p := p) (K := K) (m := m) T l
    refine witt_subspace_prop_lem_422 (g := w) hz ?_
    convert hQ using 2
    funext l
    simp only [w, wittSubspaceDef_564]
    split_ifs <;> simp

end ExplicitBounds.CoreArithmeticNs1312
