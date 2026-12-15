module
public import Proofs.SchemesCurves.PolynomialRingsNs1904MvpolyPolyIdeal
import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySuppPart2

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.PolynomialRingsNs1904
open MvPolynomial Arithmetic2.V.EffectiveForm Arithmetic2.ArtinGaloisNs1256 Fintype
open scoped Nat

variable {g M : ℕ}

private theorem mvpoly_poly_le_lem_296 {σ : Type} {b b' : ℕ} {p : MvPolynomial σ ℤ} (h : b ≤ b') (hp : Bounded2 b p) :
    Bounded2 b' p :=
  (combinatorics_graph_eq_lem_6106 σ σ b b' p p).1 h hp

private theorem supp_subset_of_mvpoly_poly_lem_10 {σ : Type} (w : σ → ℕ) (m : ℕ) (p : MvPolynomial σ ℤ) :
    (weightedHomogeneousComponent w m p).support ⊆ p.support := by
  classical
  intro d hd
  rw [mem_support_iff, coeff_weightedHomogeneousComponent] at hd
  rw [mem_support_iff]
  split_ifs at hd
  · exact hd
  · exact absurd rfl hd

private theorem witt_subspace_prop_of_mvpoly_poly_lem_356 {σ : Type} (w : σ → ℕ) (m : ℕ) {b : ℕ} {p : MvPolynomial σ ℤ}
    (hp : Bounded2 b p) : Bounded2 b (weightedHomogeneousComponent w m p) := by
  classical
  refine ⟨(totalDegree_le_of_support_subset (supp_subset_of_mvpoly_poly_lem_10 w m p)).trans hp.1, le_trans ?_ hp.2⟩
  refine (Finset.sum_le_sum fun d _ => ?_).trans
    (Finset.sum_le_sum_of_subset (f := fun d => (p.coeff d).natAbs) (supp_subset_of_mvpoly_poly_lem_10 w m p))
  rw [coeff_weightedHomogeneousComponent]
  split_ifs <;> simp

private theorem exp_le_lem_82 {σ : Type} {w : σ → ℕ} {c : ℕ} (hw : ∀ i, w i ≤ c) {p : MvPolynomial σ ℤ}
    {d : σ →₀ ℕ} (hd : d ∈ p.support) : Finsupp.weight w d ≤ c * p.totalDegree := by
  rw [Finsupp.weight_apply]
  calc (d.sum fun i e => e • w i) ≤ d.sum fun _ e => c * e := by
        simp only [Finsupp.sum]
        exact Finset.sum_le_sum fun i _ => by rw [smul_eq_mul, mul_comm]; exact Nat.mul_le_mul_right _ (hw i)
    _ = c * d.sum fun _ e => e := by simp only [Finsupp.sum, Finset.mul_sum]
    _ ≤ c * p.totalDegree := Nat.mul_le_mul_left _ (le_totalDegree hd)

private theorem ideal_mem_of_mvpoly_poly_lem_72 {σ : Type} (w : σ → ℕ) {K : ℕ} {p : MvPolynomial σ ℤ}
    (hK : ∀ d ∈ p.support, Finsupp.weight w d ≤ K) {S : Set (MvPolynomial σ ℤ)}
    (hS : ∀ k ≤ K, weightedHomogeneousComponent w k p ∈ Ideal.span S) : p ∈ Ideal.span S := by
  classical
  have hsub : Function.support (fun k => weightedHomogeneousComponent w k p) ⊆
      ((Finset.range (K + 1) : Finset ℕ) : Set ℕ) := fun k hk => by
    by_contra matrix_linear_exists_of_surj_lem
    refine hk (weightedHomogeneousComponent_eq_zero' k p fun d hd hdk => matrix_linear_exists_of_surj_lem ?_)
    exact Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le (hdk ▸ hK d hd)))
  have hp := finsum_weightedHomogeneousComponent w p
  rw [finsum_eq_sum_of_support_subset _ hsub] at hp
  rw [← hp]
  exact Ideal.sum_mem _ fun k hk => hS k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))

private theorem mvpoly_poly_prop_lem_376 {P : PolynomialRingsNs1208 g M} {s : ℕ} (y : P.η)
    {q : Polynomial (MvPolynomial (CoreArithmeticNs3768 g M) ℤ)} (hq : PolynomialRingsNs1488 s q) :
    Bounded2 (3 * s + 1) (q.eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y) : MvPolynomial P.WittSubspaceNs16 ℤ)) := by
  rw [Polynomial.eval₂_eq_sum_range]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  have h_abs_hyp_36 : ∀ k ∈ Finset.range (q.natDegree + 1),
      Bounded2 (s + s) (rename Sum.inl (q.coeff k) * (X (Sum.inr y) : MvPolynomial P.WittSubspaceNs16 ℤ) ^ k) := by
    intro k hk
    have hk' : k ≤ s := by have := Finset.mem_range.mp hk; have := hq.1; omega
    have hc : Bounded2 s (rename Sum.inl (q.coeff k) : MvPolynomial P.WittSubspaceNs16 ℤ) :=
      (combinatorics_graph_eq_lem_6106 (CoreArithmeticNs3768 g M) P.WittSubspaceNs16 s s (q.coeff k) (q.coeff k)).2.2.2.2.2.2.2.2.2.1 (hq.2 k) Sum.inl
    have hX : Bounded2 1 (X (Sum.inr y) : MvPolynomial P.WittSubspaceNs16 ℤ) :=
      (combinatorics_graph_eq_lem_6106 P.WittSubspaceNs16 P.WittSubspaceNs16 1 1 0 0).2.2.1 (Sum.inr y)
    have h_step_hyp_7792 : Bounded2 s ((X (Sum.inr y) : MvPolynomial P.WittSubspaceNs16 ℤ) ^ k) :=
      mvpoly_poly_le_lem_296 (by omega) ((combinatorics_graph_eq_lem_6106 P.WittSubspaceNs16 P.WittSubspaceNs16 1 1 (X (Sum.inr y)) 0).2.2.2.2.2.2.2.1 hX k)
    exact (combinatorics_graph_eq_lem_6106 P.WittSubspaceNs16 P.WittSubspaceNs16 s s _ _).2.2.2.2.2.2.1 hc h_step_hyp_7792
  have hsum := ((combinatorics_graph_eq_lem_6106 P.WittSubspaceNs16 ℕ (s + s) 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 (Finset.range (q.natDegree + 1))
    (fun k => rename Sum.inl (q.coeff k) * (X (Sum.inr y) : MvPolynomial P.WittSubspaceNs16 ℤ) ^ k) h_abs_hyp_36).1
  refine mvpoly_poly_le_lem_296 ?_ hsum
  rw [Finset.card_range]
  have := hq.1
  omega

theorem mvpoly_poly_prop_lem_8 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (hT : IsWittSubspaceEqPred448 G) {P : PolynomialRingsNs1208 g M}
    {s : ℕ} (hP : PolynomialRingsNs894 P s) :
    ∃ f : Fin (G^[2] s) → MvPolynomial P.WittSubspaceNs16 ℤ,
      (∀ j, f j ∈ P.mvpolyPolyIdealDef_2 ∧ Bounded2 (G^[2] s) (f j) ∧ ∃ e, (f j).IsWeightedHomogeneous P.mvpolyPolyIdealDef e) ∧
      (∀ F ∈ P.mvpolyPolyIdealDef_2, ∃ a : ℕ, (G^[2] s)! ^ a • F ∈ Ideal.span (Set.range f)) ∧
      ∀ y, ∃ q : Polynomial (MvPolynomial (CoreArithmeticNs3768 g M) ℤ), q.Monic ∧ PolynomialRingsNs1488 (G^[2] s) q ∧
        q.eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y) : MvPolynomial P.WittSubspaceNs16 ℤ) ∈ Ideal.span (Set.range f) := by
  classical
  have hx : (s + 2) ^ (s + 2) ≤ G s := hG.2 s
  have det_eq_lem_132 : (s + 2) ^ 2 ≤ (s + 2) ^ (s + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have hsx : 3 * s + 2 ≤ G s := by nlinarith
  have h_step_hyp_56972 : G s ≤ G^[2] s := by
    have h1 : G s + 2 ≤ (G s + 2) ^ (G s + 2) := Nat.le_self_pow (by omega) _
    have h2 := hG.2 (G s)
    show G s ≤ G (G s)
    omega
  obtain ⟨τ, _, yb, hyb, sumDef_588⟩ := hP.sized
  let w : P.WittSubspaceNs16 → CoreArithmeticStruct348 g := fun l => coreArithmeticDef_1292 g (P.wittSubspaceDef_824 l)
  have hcard : Fintype.card P.η ≤ s := by
    have h2 := sumDef_588.2.1
    rw [Fintype.card_sum, Fintype.card_sum] at h2
    omega
  have h_eq_hyp_4286 : (ArtinGaloisNs758.mk (CoreArithmeticStruct348 g) τ yb hyb).ConvexMeasureNs1988 s w := by
    refine ⟨sumDef_588.1, le_trans ?_ sumDef_588.2.1, fun l => sumDef_588.2.2 (Sum.inl l)⟩
    rw [Fintype.card_sum (α := P.WittSubspaceNs16)]
    exact Nat.le_add_right _ _
  let wittSubspaceDef_670 : WittSubspaceStruct322 g →+* CoreArithmeticStruct348 g := coreArithmeticDef_1292 g
  have key : ∀ F : MvPolynomial P.WittSubspaceNs16 ℤ, aeval w F = wittSubspaceDef_670 (aeval P.wittSubspaceDef_824 F) := fun F => by
    rw [aeval_def, aeval_def, eval₂_comp_left wittSubspaceDef_670]
    congr 1
    exact RingHom.ext_int _ _
  have hmem : ∀ F, F ∈ primePrimeDef (K := (ArtinGaloisNs758.mk (CoreArithmeticStruct348 g) τ yb hyb).K) w ↔ F ∈ P.mvpolyPolyIdealDef_2 := fun F => by
    rw [RingHom.mem_ker, PolynomialRingsNs1208.mvpolyPolyIdealDef_2, RingHom.mem_ker]
    change aeval w F = 0 ↔ _
    rw [key]
    exact map_eq_zero_iff wittSubspaceDef_670 (coreArithmeticDef_1292 g).injective
  obtain ⟨f₀, hf₀, h_exists_hyp_278⟩ := hT.2.2.1 (ArtinGaloisNs758.mk (CoreArithmeticStruct348 g) τ yb hyb) s P.WittSubspaceNs16 w h_eq_hyp_4286
  choose q hqm hqb h_mem_hyp_2904 using hP.integral
  let base : Fin (G s) ⊕ P.η → MvPolynomial P.WittSubspaceNs16 ℤ :=
    Sum.elim f₀ fun y => (q y).eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y))
  have h_mem_hyp_4082 : ∀ b, base b ∈ P.mvpolyPolyIdealDef_2 := by
    rintro (j | y)
    · exact (hmem _).1 (hf₀ j).1
    · exact h_mem_hyp_2904 y
  have hbase : ∀ b, Bounded2 (G s) (base b) := by
    rintro (j | y)
    · exact (hf₀ j).2
    · exact mvpoly_poly_le_lem_296 (by omega) (mvpoly_poly_prop_lem_376 y (hqb y))
  have hw : ∀ i, P.mvpolyPolyIdealDef i ≤ s + 1 := by
    rintro (a | y)
    · show 1 ≤ s + 1
      omega
    · exact (hP.weight y).trans (Nat.le_succ s)
  let ι := (Fin (G s) ⊕ P.η) × Fin ((s + 1) * G s + 1)
  let comp : ι → MvPolynomial P.WittSubspaceNs16 ℤ := fun i => weightedHomogeneousComponent P.mvpolyPolyIdealDef (i.2 : ℕ) (base i.1)
  have h_card_le_hyp_66 : Fintype.card ι ≤ G^[2] s := by
    have hc : Fintype.card ι = (G s + Fintype.card P.η) * ((s + 1) * G s + 1) := by
      simp [ι, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
    rw [hc]
    set x := G s
    have h1 : x + Fintype.card P.η ≤ (x + 2) ^ 2 := by nlinarith
    have h2 : (s + 1) * x + 1 ≤ (x + 2) ^ 2 := by nlinarith
    have h3 : (x + 2) ^ 2 * (x + 2) ^ 2 ≤ (x + 2) ^ (x + 2) := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    have h4 := hG.2 x
    show _ ≤ G x
    exact (Nat.mul_le_mul h1 h2).trans (h3.trans h4)
  let e := Fintype.equivFin ι
  let f : Fin (G^[2] s) → MvPolynomial P.WittSubspaceNs16 ℤ := fun j =>
    if h : (j : ℕ) < Fintype.card ι then comp (e.symm ⟨j, h⟩) else 0
  have hf_comp : ∀ i, comp i ∈ Set.range f := fun i => by
    refine ⟨⟨e i, (e i).2.trans_le h_card_le_hyp_66⟩, ?_⟩
    show (if h : ((e i : ℕ)) < Fintype.card ι then comp (e.symm ⟨e i, h⟩) else 0) = comp i
    rw [dite_eq_left (e i).2]
    simp
  have h_ideal_mem_hyp_24 : ∀ b, base b ∈ Ideal.span (Set.range f) := fun b =>
    ideal_mem_of_mvpoly_poly_lem_72 P.mvpolyPolyIdealDef (K := (s + 1) * G s)
      (fun d hd => (exp_le_lem_82 hw hd).trans (Nat.mul_le_mul_left _ (hbase b).1))
      fun k hk => Ideal.subset_span (hf_comp (b, ⟨k, Nat.lt_succ_of_le hk⟩))
  refine ⟨f, fun j => ?_, fun F hF => ?_, fun y => ?_⟩
  · by_cases h : (j : ℕ) < Fintype.card ι
    · have h_step_hyp_20038 : f j = comp (e.symm ⟨j, h⟩) := dite_eq_left h
      rw [h_step_hyp_20038]
      exact ⟨P.witt_subspace_mem_of_mvpoly_poly_lem_38 (h_mem_hyp_4082 _) _,
        witt_subspace_prop_of_mvpoly_poly_lem_356 _ _ (mvpoly_poly_le_lem_296 h_step_hyp_56972 (hbase _)),
        ⟨_, weightedHomogeneousComponent_isWeightedHomogeneous _ _⟩⟩
    · have h_step_hyp_20038 : f j = 0 := dite_eq_right h
      rw [h_step_hyp_20038]
      exact ⟨zero_mem _, (combinatorics_graph_eq_lem_6106 P.WittSubspaceNs16 P.WittSubspaceNs16 (G^[2] s) 0 0 0).2.1,
        ⟨0, isWeightedHomogeneous_zero _ _ _⟩⟩
  · obtain ⟨a, ha⟩ := h_exists_hyp_278 F ((hmem F).2 hF)
    obtain ⟨c, hc⟩ : (G s)! ∣ (G^[2] s)! := Nat.factorial_dvd_factorial h_step_hyp_56972
    have hle : Ideal.span (Set.range f₀) ≤ Ideal.span (Set.range f) :=
      Ideal.span_le.2 (Set.range_subset_iff.2 fun j => h_ideal_mem_hyp_24 (Sum.inl j))
    refine ⟨a, ?_⟩
    rw [hc, mul_pow, mul_comm ((G s)! ^ a), mul_smul]
    exact nsmul_mem (hle ha) _
  · exact ⟨q y, hqm y, ⟨(hqb y).1.trans (by omega), fun k => mvpoly_poly_le_lem_296 (by omega) ((hqb y).2 k)⟩,
      h_ideal_mem_hyp_24 (Sum.inr y)⟩

end Arithmetic2.AbelianHeights.PolynomialRingsNs1904
