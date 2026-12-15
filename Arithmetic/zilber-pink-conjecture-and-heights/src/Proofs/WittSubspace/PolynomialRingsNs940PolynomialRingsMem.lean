module
public import Proofs.WittSubspace.PolynomialRingsNs940WittSubspaceLe

@[expose] public section

noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.PolynomialRingsNs940
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ}

omit [Fact p.Prime] in
private theorem polynomial_rings_mem_lem_580 {σ : Type} (u : σ → ℤ) (v : σ) {x : ℤ} (h : u v ≤ x) :
    (X v : MvPolynomial σ K) ∈ (WittJetPolynomials.mvpolyPolyDef_300 K u).F x := by
  change ∀ a ∈ (X v : MvPolynomial σ K).support, Finsupp.weight u a ≤ x
  intro a ha
  rw [support_X, Finset.mem_singleton] at ha
  simpa [ha, Finsupp.weight_apply, Finsupp.sum_single_index] using h

variable (p K m) in
def wittSubspaceDef_484 : ArtinGaloisNs1088 p (Fin 2) (CoreArithmeticNs16 K (wittSubspaceDef_1006 (m + 1))) := ![threeSiteGhzOrWittVar p (wittSubspaceDef_1006 (m + 1)) K 2, threeSiteGhzOrWittVar p (wittSubspaceDef_1006 (m + 1)) K 3]

variable (p K m) in
def IsConvexMeasureLePred : ArtinGaloisNs1088 p (Fin 2) (CoreArithmeticNs16 K (wittSubspaceDef_1006 (m + 1))) :=
  ![threeSiteGhzOrWittVar p (wittSubspaceDef_1006 (m + 1)) K 0 - threeSiteGhzOrWittVar p (wittSubspaceDef_1006 (m + 1)) K 2, threeSiteGhzOrWittVar p (wittSubspaceDef_1006 (m + 1)) K 1 - threeSiteGhzOrWittVar p (wittSubspaceDef_1006 (m + 1)) K 3]

theorem witt_subspace_prop_of_witt_lem_28 {S : Type} [CommRing S] {Φ : WittJetPolynomials.FilteredRingGrading S} {g : ℤ} {a b : WittVector p S} (ha : WittJetPolynomials.LinearRecurrenceNs54 Φ g m a)
    (hb : WittJetPolynomials.LinearRecurrenceNs54 Φ g m b) : WittJetPolynomials.LinearRecurrenceNs54 Φ g m (a - b) := by
  rw [sub_eq_add_neg]; exact ha.add hb.mvpoly_poly_eq_lem_14

theorem witt_subspace_prop_lem_778 {T : Finset (Fin 7)} {l : Fin 7} (hl : l ≠ 6) (h : l ∈ T) :
    WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_172 p _ K (m + 1) T) 1 m (threeSiteGhzOrWittVar p (wittSubspaceDef_1006 (m + 1)) K l) := by
  intro j hj
  have hd : wittSubspaceDef_1006 (m + 1) l = m + 1 := ite_eq_right hl
  simp only [threeSiteGhzOrWittVar, WittVector.coeff_mk, show j < wittSubspaceDef_1006 (m + 1) l by omega, ↓reduceDIte]
  exact polynomial_rings_mem_lem_580 _ _ (by simp [IsWittSubspaceLePred124, h, hd])

theorem witt_subspace_prop_lem_430 {T : Finset (Fin 7)} {l : Fin 7} (h : l ∉ T) :
    WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_172 p _ K (m + 1) T) 0 m (threeSiteGhzOrWittVar p (wittSubspaceDef_1006 (m + 1)) K l) := by
  intro j _
  by_cases hj : j < wittSubspaceDef_1006 (m + 1) l
  · simp only [threeSiteGhzOrWittVar, WittVector.coeff_mk, hj, ↓reduceDIte]
    exact polynomial_rings_mem_lem_580 _ _ (by simp [IsWittSubspaceLePred124, h])
  · simp only [threeSiteGhzOrWittVar, WittVector.coeff_mk, hj, ↓reduceDIte]
    exact zero_mem _

theorem witt_subspace_prop_lem_624 {y : ArtinGaloisNs1088 p (Fin 7) K} {l : Fin 7} (hl : l ≠ 6) :
    WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_78 _ K (m + 1) Finset.univ y) (-1) m
      (threeSiteGhzOrWittVar p (wittSubspaceDef_1006 (m + 1)) K l - ArtinGaloisNs1088.map (C : K →+* CoreArithmeticNs16 K (wittSubspaceDef_1006 (m + 1))) y l) := by
  intro j hj
  have hd : wittSubspaceDef_1006 (m + 1) l = m + 1 := ite_eq_right hl
  set τ := (mvpoly_poly_eq_lem_4 (wittSubspaceDef_1006 (m + 1)) K y).toRingHom
  have hC : WittVector.map τ (ArtinGaloisNs1088.map (C : K →+* CoreArithmeticNs16 K (wittSubspaceDef_1006 (m + 1))) y l) = ArtinGaloisNs1088.map C y l := by
    refine WittVector.ext fun n => ?_
    simp only [ArtinGaloisNs1088.map, WittVector.map_coeff]; exact (mvpoly_poly_eq_lem_4 _ K y).commutes _
  have h1 : ∀ i ≤ m, (WittVector.map τ (threeSiteGhzOrWittVar p _ K l)).coeff i =
      ((ArtinGaloisNs1088.map (C : K →+* CoreArithmeticNs16 K (wittSubspaceDef_1006 (m + 1))) y + threeSiteGhzOrWittVar p (wittSubspaceDef_1006 (m + 1)) K) l).coeff i := fun i hi => by
      rw [WittVector.map_coeff]
      simp only [threeSiteGhzOrWittVar, WittVector.coeff_mk, show i < wittSubspaceDef_1006 (m + 1) l by omega, ↓reduceDIte]
      exact ideal_eq_lem_354 _ _
  have hc : τ ((threeSiteGhzOrWittVar p _ K l - ArtinGaloisNs1088.map C y l).coeff j) = (threeSiteGhzOrWittVar p (wittSubspaceDef_1006 (m + 1)) K l).coeff j := by
    rw [← WittVector.map_coeff, map_sub, hC]
    refine WittJetPolynomials.witt_coeff_iff_lem_8.mp ?_ j hj
    rw [map_sub, WittJetPolynomials.witt_coeff_iff_lem_8.mpr h1, ← map_sub, Pi.add_apply, add_sub_cancel_left]
  refine AddSubgroup.mem_comap.mpr ?_
  change τ _ ∈ _
  rw [hc]
  simp only [threeSiteGhzOrWittVar, WittVector.coeff_mk, show j < wittSubspaceDef_1006 (m + 1) l by omega, ↓reduceDIte]
  exact polynomial_rings_mem_lem_580 _ _ (by simp [IsWittSubspaceLePred124, hd])

theorem witt_subspace_eq_lem_2318 (l : Fin 2) : WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_172 p _ K (m + 1) Finset.univ) 1 m (wittSubspaceDef_484 p K m l) := by
  fin_cases l
  exacts [witt_subspace_prop_lem_778 (l := 2) (by decide) (Finset.mem_univ _),
    witt_subspace_prop_lem_778 (l := 3) (by decide) (Finset.mem_univ _)]

theorem witt_subspace_prop_lem_46 {T : Finset (Fin 7)} (h2 : 2 ∉ T) (h3 : 3 ∉ T) (l : Fin 2) :
    WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_172 p _ K (m + 1) T) 0 m (wittSubspaceDef_484 p K m l) := by
  fin_cases l
  exacts [witt_subspace_prop_lem_430 (l := 2) h2, witt_subspace_prop_lem_430 (l := 3) h3]

theorem witt_subspace_ne_lem_20 (l : Fin 2) : WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_172 p _ K (m + 1) Finset.univ) 1 m (IsConvexMeasureLePred p K m l) := by
  have h (a b : Fin 7) (ha : a ≠ 6) (hb : b ≠ 6) :=
    witt_subspace_prop_of_witt_lem_28 (witt_subspace_prop_lem_778 (p := p) (K := K) (m := m) ha (Finset.mem_univ a))
      (WittJetPolynomials.LinearRecurrenceNs54.mono (WittJetPolynomials.mono_mem_lem_14 _) (witt_subspace_prop_lem_778 hb (Finset.mem_univ b)) le_rfl)
  fin_cases l
  exacts [h 0 2 (by decide) (by decide), h 1 3 (by decide) (by decide)]

theorem witt_subspace_eq_lem_3128 (l : Fin 2) : WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_172 p _ K (m + 1) {4, 5, 6}) 0 m (IsConvexMeasureLePred p K m l) := by
  fin_cases l
  exacts [witt_subspace_prop_of_witt_lem_28 (witt_subspace_prop_lem_430 (l := 0) (by decide)) (witt_subspace_prop_lem_430 (l := 2) (by decide)),
    witt_subspace_prop_of_witt_lem_28 (witt_subspace_prop_lem_430 (l := 1) (by decide)) (witt_subspace_prop_lem_430 (l := 3) (by decide))]

theorem witt_subspace_prop_lem_238 {y : ArtinGaloisNs1088 p (Fin 7) K} (h0 : y 2 = y 0) (h1 : y 3 = y 1) (l : Fin 2) :
    WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_78 _ K (m + 1) Finset.univ y) (-1) m (IsConvexMeasureLePred p K m l) := by
  have h (a b : Fin 7) (ha : a ≠ 6) (hb : b ≠ 6) (hab : y b = y a) :
      WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_78 _ K (m + 1) Finset.univ y) (-1) m (threeSiteGhzOrWittVar p (wittSubspaceDef_1006 (m + 1)) K a - threeSiteGhzOrWittVar p _ K b) := by
    have e : threeSiteGhzOrWittVar p (wittSubspaceDef_1006 (m + 1)) K a - threeSiteGhzOrWittVar p _ K b =
        (threeSiteGhzOrWittVar p _ K a - ArtinGaloisNs1088.map C y a) - (threeSiteGhzOrWittVar p _ K b - ArtinGaloisNs1088.map C y b) := by
      simp only [ArtinGaloisNs1088.map, hab]; ring
    rw [e]; exact witt_subspace_prop_of_witt_lem_28 (witt_subspace_prop_lem_624 ha) (witt_subspace_prop_lem_624 hb)
  fin_cases l
  exacts [h 0 2 (by decide) (by decide) h0, h 1 3 (by decide) (by decide) h1]

theorem witt_subspace_mem_lem_344 (v : Fin 3) {θ : ℝ} {I : CombinatoricsGraphNs4 (primeDef_54 2 (m + 1))} (hI : θ < deg_ne_lem p 1 I) :
    ev K _ (IsConvexMeasureLePred p K m) (monomial I 1) ∈ submodulePrimeDef_12 p K m v θ := by
  refine Submodule.mem_iInf _ |>.mpr fun z => ?_
  exact matrix_linear_mem_lem_834 witt_subspace_le_lem_692 (witt_subspace_prop_lem_238 (y := wittDef_82 p K (coreArithmeticDef_2004 v z)) rfl rfl) hI

theorem supp_sum_mem_lem_14 (A : CoreArithmeticNs16 K (primeDef_54 2 (m + 1))) :
    IsCoreArithmeticEqPred10 p K m A = ∑ I ∈ (core_arithmetic_eq_of_prime_lem_4 p _ K A).support,
      ev K _ (wittSubspaceDef_484 p K m) (D p K I A) * ev K _ (IsConvexMeasureLePred p K m) (monomial I 1) := by
  have e : (![threeSiteGhzOrWittVar p (wittSubspaceDef_1006 (m + 1)) K 0, threeSiteGhzOrWittVar p (wittSubspaceDef_1006 (m + 1)) K 1] : ArtinGaloisNs1088 p (Fin 2) (CoreArithmeticNs16 K (wittSubspaceDef_1006 (m + 1)))) =
      wittSubspaceDef_484 p K m + IsConvexMeasureLePred p K m := by
    funext l; fin_cases l <;> simp [wittSubspaceDef_484, IsConvexMeasureLePred]
  show ev K _ ![threeSiteGhzOrWittVar p (wittSubspaceDef_1006 (m + 1)) K 0, threeSiteGhzOrWittVar p (wittSubspaceDef_1006 (m + 1)) K 1] A = _
  rw [e]
  exact deriv_sum_eq_of_mvpoly_poly_lem_4 _ _ _ subset_rfl

theorem witt_subspace_mem_of_submodule_lem_38 (v : Fin 3) {γ μ θ N : ℝ} {𝒦 : Submodule K (CoreArithmeticNs16 K (wittSubspaceDef_1006 (m + 1)))} {P A : CoreArithmeticNs16 K (primeDef_54 2 (m + 1))}
    (hP : P ∈ IsSubmoduleAbsLePred p _ K 1 μ) (hA : A ∈ IsSubmoduleAbsLePred p _ K 1 γ)
    (hK : ∀ R, R ∈ IsSubmoduleAbsLePred p _ K 1 (γ + θ) → R ∈ IsSubmoduleAbsLtPred2 p _ K (wittSubspaceDef_564 {4, 5, 6}) θ →
      R ∈ IsSubmoduleAbsLePred p _ K (wittSubspaceDef_564 {0, 1}) (4 * θ) → IsCoreArithmeticEqPred10 p K m P * R ∈ 𝒦)
    (hN : μ + γ + θ ≤ N) {Q : CoreArithmeticNs16 K (wittSubspaceDef_1006 (m + 1))} (hQ : Q ∈ IsSubmoduleAbsLtPred2 p _ K 1 θ) :
    IsCoreArithmeticEqPred10 p K m (P * A) * Q ∈ 𝒦 ⊔ (submodulePrimeDef_12 p K m v (3 * θ) ⊓ submoduleDef_258 p _ K N) := by
  rw [map_mul, mul_assoc, supp_sum_mem_lem_14 A, Finset.sum_mul, Finset.mul_sum]
  refine Submodule.sum_mem _ fun I _ => ?_
  set d := deg_ne_lem p 1 I
  set E := ev K _ (wittSubspaceDef_484 p K m) (D p K I A)
  set H := ev K _ (IsConvexMeasureLePred p K m) (monomial I 1)
  have hD := witt_subspace_mem_lem_516 I hA
  have hE : E ∈ IsSubmoduleAbsLePred p _ K 1 (γ - d) := by
    simpa only [witt_subspace_eq_lem_980, Int.cast_one, one_mul] using witt_subspace_mem_of_coeff_lem_10 witt_subspace_le_lem_692 zero_le_one witt_subspace_eq_lem_2318 hD
  have hI1 : (monomial I 1 : CoreArithmeticNs16 K (primeDef_54 2 (m + 1))) ∈ IsSubmoduleAbsLePred p _ K 1 d := supp_iff_lem_50.mpr fun a ha => by
    rw [Finset.mem_singleton.mp (support_monomial_subset ha)]
  have hH : H ∈ IsSubmoduleAbsLePred p _ K 1 d := by
    simpa only [witt_subspace_eq_lem_980, Int.cast_one, one_mul] using witt_subspace_mem_of_coeff_lem_10 witt_subspace_le_lem_692 zero_le_one witt_subspace_ne_lem_20 hI1
  by_cases hI : 3 * θ < d
  ·
    refine Submodule.mem_sup_right ⟨?_, ?_⟩
    · rw [show IsCoreArithmeticEqPred10 p K m P * (E * H * Q) = H * (IsCoreArithmeticEqPred10 p K m P * E * Q) by ring]
      exact witt_subspace_mem_lem_58 (witt_subspace_mem_lem_344 v hI) _
    · exact matrix_linear_mem_lem_702 (fun _ => le_rfl) (by linarith)
        (witt_subspace_mem_lem_596 (witt_subspace_mem_lem_464 hP) (witt_subspace_mem_lem_596 (witt_subspace_mem_lem_190 hE hH) hQ))
  ·
    refine Submodule.mem_sup_left (hK _ ?_ ?_ ?_)
    · exact matrix_linear_mem_lem_974 (fun _ => le_rfl) (by linarith) (matrix_linear_mem_lem_746 (witt_subspace_mem_lem_596 (witt_subspace_mem_lem_190 hE hH) hQ))
    · have := witt_subspace_mem_lem_596 (witt_subspace_mem_lem_190 (witt_subspace_mem_of_coeff_lem_10 witt_subspace_le_lem_692 le_rfl (witt_subspace_prop_lem_46 (by decide) (by decide)) hD)
        (witt_subspace_mem_of_coeff_lem_10 witt_subspace_le_lem_692 le_rfl witt_subspace_eq_lem_3128 hI1)) (matrix_linear_mem_lem_702 (matrix_linear_le_lem_280 {4, 5, 6}) le_rfl hQ)
      exact matrix_linear_mem_lem_702 (fun _ => le_rfl) (by simp) this
    · have := witt_subspace_mem_lem_190 (witt_subspace_mem_lem_190 (witt_subspace_mem_of_coeff_lem_10 (T := {0, 1}) witt_subspace_le_lem_692 le_rfl (witt_subspace_prop_lem_46 (by decide) (by decide)) hD)
        (matrix_linear_mem_lem_974 (matrix_linear_le_lem_280 {0, 1}) le_rfl hH)) (matrix_linear_mem_lem_746 (matrix_linear_mem_lem_702 (matrix_linear_le_lem_280 {0, 1}) le_rfl hQ))
      exact matrix_linear_mem_lem_974 (fun _ => le_rfl) (by push_cast; linarith) this

end PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.PolynomialRingsNs940
