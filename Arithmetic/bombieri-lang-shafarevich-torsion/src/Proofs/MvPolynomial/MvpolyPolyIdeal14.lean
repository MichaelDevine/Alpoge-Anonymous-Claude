module
public import Proofs.Derivation.DerivationKaehlerMvpoly7
import Proofs.MvPolynomial.MvpolyPolyMatrix83

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs5683
open MvPolynomial aux_sym_5167.V.aux_sym_7037 aux_sym_5167.AuxNs2876 Fintype
open scoped Nat

variable {g M : ℕ}

private theorem aux_lem_27466 {σ : Type} {b b' : ℕ} {p : MvPolynomial σ ℤ} (h : b ≤ b') (hp : aux_sym_388 b p) :
    aux_sym_388 b' p :=
  (aux_lem_31905 σ σ b b' p p).1 h hp

private theorem subset_of_mvpoly_lem_5 {σ : Type} (w : σ → ℕ) (m : ℕ) (p : MvPolynomial σ ℤ) :
    (weightedHomogeneousComponent w m p).support ⊆ p.support := by
  classical
  intro d hd
  rw [mem_support_iff, coeff_weightedHomogeneousComponent] at hd
  rw [mem_support_iff]
  split_ifs at hd
  · exact hd
  · exact absurd rfl hd

private theorem of_mvpoly_lem_451 {σ : Type} (w : σ → ℕ) (m : ℕ) {b : ℕ} {p : MvPolynomial σ ℤ}
    (hp : aux_sym_388 b p) : aux_sym_388 b (weightedHomogeneousComponent w m p) := by
  classical
  refine ⟨(totalDegree_le_of_support_subset (subset_of_mvpoly_lem_5 w m p)).trans hp.1, le_trans ?_ hp.2⟩
  refine (Finset.sum_le_sum fun d _ => ?_).trans
    (Finset.sum_le_sum_of_subset (f := fun d => (p.coeff d).natAbs) (subset_of_mvpoly_lem_5 w m p))
  rw [coeff_weightedHomogeneousComponent]
  split_ifs <;> simp

private theorem aux_le_lem_1310 {σ : Type} {w : σ → ℕ} {c : ℕ} (hw : ∀ i, w i ≤ c) {p : MvPolynomial σ ℤ}
    {d : σ →₀ ℕ} (hd : d ∈ p.support) : Finsupp.weight w d ≤ c * p.totalDegree := by
  rw [Finsupp.weight_apply]
  calc (d.sum fun i e => e • w i) ≤ d.sum fun _ e => c * e := by
        simp only [Finsupp.sum]
        exact Finset.sum_le_sum fun i _ => by rw [smul_eq_mul, mul_comm]; exact Nat.mul_le_mul_right _ (hw i)
    _ = c * d.sum fun _ e => e := by simp only [Finsupp.sum, Finset.mul_sum]
    _ ≤ c * p.totalDegree := Nat.mul_le_mul_left _ (le_totalDegree hd)

private theorem ideal_mem_of_mvpoly_finsupp_lem {σ : Type} (w : σ → ℕ) {K : ℕ} {p : MvPolynomial σ ℤ}
    (hK : ∀ d ∈ p.support, Finsupp.weight w d ≤ K) {S : Set (MvPolynomial σ ℤ)}
    (hS : ∀ k ≤ K, weightedHomogeneousComponent w k p ∈ Ideal.span S) : p ∈ Ideal.span S := by
  classical
  have hsub : Function.support (fun k => weightedHomogeneousComponent w k p) ⊆
      ((Finset.range (K + 1) : Finset ℕ) : Set ℕ) := fun k hk => by
    by_contra aux_sym_1427
    refine hk (weightedHomogeneousComponent_eq_zero' k p fun d hd hdk => aux_sym_1427 ?_)
    exact Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le (hdk ▸ hK d hd)))
  have hp := finsum_weightedHomogeneousComponent w p
  rw [finsum_eq_sum_of_support_subset _ hsub] at hp
  rw [← hp]
  exact Ideal.sum_mem _ fun k hk => hS k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))

private theorem eval_of_mvpoly_poly_lem_4 {P : AuxNs3551 g M} {s : ℕ} (y : P.η)
    {q : Polynomial (MvPolynomial (aux_sym_10374 g M) ℤ)} (hq : AuxNs4315 s q) :
    aux_sym_388 (3 * s + 1) (q.eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y) : MvPolynomial P.AuxNs73 ℤ)) := by
  rw [Polynomial.eval₂_eq_sum_range]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  have h_step_12338 : ∀ k ∈ Finset.range (q.natDegree + 1),
      aux_sym_388 (s + s) (rename Sum.inl (q.coeff k) * (X (Sum.inr y) : MvPolynomial P.AuxNs73 ℤ) ^ k) := by
    intro k hk
    have hk' : k ≤ s := by have := Finset.mem_range.mp hk; have := hq.1; omega
    have hc : aux_sym_388 s (rename Sum.inl (q.coeff k) : MvPolynomial P.AuxNs73 ℤ) :=
      (aux_lem_31905 (aux_sym_10374 g M) P.AuxNs73 s s (q.coeff k) (q.coeff k)).2.2.2.2.2.2.2.2.2.1 (hq.2 k) Sum.inl
    have hX : aux_sym_388 1 (X (Sum.inr y) : MvPolynomial P.AuxNs73 ℤ) :=
      (aux_lem_31905 P.AuxNs73 P.AuxNs73 1 1 0 0).2.2.1 (Sum.inr y)
    have h_step_6856 : aux_sym_388 s ((X (Sum.inr y) : MvPolynomial P.AuxNs73 ℤ) ^ k) :=
      aux_lem_27466 (by omega) ((aux_lem_31905 P.AuxNs73 P.AuxNs73 1 1 (X (Sum.inr y)) 0).2.2.2.2.2.2.2.1 hX k)
    exact (aux_lem_31905 P.AuxNs73 P.AuxNs73 s s _ _).2.2.2.2.2.2.1 hc h_step_6856
  have hsum := ((aux_lem_31905 P.AuxNs73 ℕ (s + s) 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 (Finset.range (q.natDegree + 1))
    (fun k => rename Sum.inl (q.coeff k) * (X (Sum.inr y) : MvPolynomial P.AuxNs73 ℤ) ^ k) h_step_12338).1
  refine aux_lem_27466 ?_ hsum
  rw [Finset.card_range]
  have := hq.1
  omega

theorem mvpoly_poly_mem_lem {G : ℕ → ℕ} (hG : aux_sym_8606 G) (hT : auxDef_3832 G) {P : AuxNs3551 g M}
    {s : ℕ} (hP : AuxNs2734 P s) :
    ∃ f : Fin (G^[2] s) → MvPolynomial P.AuxNs73 ℤ,
      (∀ j, f j ∈ P.aux_decl_323 ∧ aux_sym_388 (G^[2] s) (f j) ∧ ∃ e, (f j).IsWeightedHomogeneous P.aux_sym_257 e) ∧
      (∀ F ∈ P.aux_decl_323, ∃ a : ℕ, (G^[2] s)! ^ a • F ∈ Ideal.span (Set.range f)) ∧
      ∀ y, ∃ q : Polynomial (MvPolynomial (aux_sym_10374 g M) ℤ), q.Monic ∧ AuxNs4315 (G^[2] s) q ∧
        q.eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y) : MvPolynomial P.AuxNs73 ℤ) ∈ Ideal.span (Set.range f) := by
  classical
  have hx : (s + 2) ^ (s + 2) ≤ G s := hG.2 s
  have aux_sym_4074 : (s + 2) ^ 2 ≤ (s + 2) ^ (s + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have hsx : 3 * s + 2 ≤ G s := by nlinarith
  have h_step_50430 : G s ≤ G^[2] s := by
    have h1 : G s + 2 ≤ (G s + 2) ^ (G s + 2) := Nat.le_self_pow (by omega) _
    have h2 := hG.2 (G s)
    show G s ≤ G (G s)
    omega
  obtain ⟨τ, _, yb, hyb, aux_sym_9871⟩ := hP.sized
  let w : P.AuxNs73 → auxDef_9557 g := fun l => localizationRingHomDef_4 g (P.auxDef_10981 l)
  have hcard : Fintype.card P.η ≤ s := by
    have h2 := aux_sym_9871.2.1
    rw [Fintype.card_sum, Fintype.card_sum] at h2
    omega
  have h_step_24304 : (AuxNs1828.mk (auxDef_9557 g) τ yb hyb).AuxStruct302 s w := by
    refine ⟨aux_sym_9871.1, le_trans ?_ aux_sym_9871.2.1, fun l => aux_sym_9871.2.2 (Sum.inl l)⟩
    rw [Fintype.card_sum (α := P.AuxNs73)]
    exact Nat.le_add_right _ _
  let aux_sym_6816 : aux_sym_10545 g →+* auxDef_9557 g := localizationRingHomDef_4 g
  have key : ∀ F : MvPolynomial P.AuxNs73 ℤ, aeval w F = aux_sym_6816 (aeval P.auxDef_10981 F) := fun F => by
    rw [aeval_def, aeval_def, eval₂_comp_left aux_sym_6816]
    congr 1
    exact RingHom.ext_int _ _
  have hmem : ∀ F, F ∈ aux_decl_31 (K := (AuxNs1828.mk (auxDef_9557 g) τ yb hyb).K) w ↔ F ∈ P.aux_decl_323 := fun F => by
    rw [RingHom.mem_ker, AuxNs3551.aux_decl_323, RingHom.mem_ker]
    change aeval w F = 0 ↔ _
    rw [key]
    exact map_eq_zero_iff aux_sym_6816 (localizationRingHomDef_4 g).injective
  obtain ⟨f₀, hf₀, h_step_32556⟩ := hT.2.2.1 (AuxNs1828.mk (auxDef_9557 g) τ yb hyb) s P.AuxNs73 w h_step_24304
  choose q hqm hqb h_step_37704 using hP.integral
  let base : Fin (G s) ⊕ P.η → MvPolynomial P.AuxNs73 ℤ :=
    Sum.elim f₀ fun y => (q y).eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y))
  have h_step_52512 : ∀ b, base b ∈ P.aux_decl_323 := by
    rintro (j | y)
    · exact (hmem _).1 (hf₀ j).1
    · exact h_step_37704 y
  have hbase : ∀ b, aux_sym_388 (G s) (base b) := by
    rintro (j | y)
    · exact (hf₀ j).2
    · exact aux_lem_27466 (by omega) (eval_of_mvpoly_poly_lem_4 y (hqb y))
  have hw : ∀ i, P.aux_sym_257 i ≤ s + 1 := by
    rintro (a | y)
    · show 1 ≤ s + 1
      omega
    · exact (hP.weight y).trans (Nat.le_succ s)
  let ι := (Fin (G s) ⊕ P.η) × Fin ((s + 1) * G s + 1)
  let comp : ι → MvPolynomial P.AuxNs73 ℤ := fun i => weightedHomogeneousComponent P.aux_sym_257 (i.2 : ℕ) (base i.1)
  have h_step_10088 : Fintype.card ι ≤ G^[2] s := by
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
  let f : Fin (G^[2] s) → MvPolynomial P.AuxNs73 ℤ := fun j =>
    if h : (j : ℕ) < Fintype.card ι then comp (e.symm ⟨j, h⟩) else 0
  have hf_comp : ∀ i, comp i ∈ Set.range f := fun i => by
    refine ⟨⟨e i, (e i).2.trans_le h_step_10088⟩, ?_⟩
    show (if h : ((e i : ℕ)) < Fintype.card ι then comp (e.symm ⟨e i, h⟩) else 0) = comp i
    rw [dite_eq_left (e i).2]
    simp
  have h_step_17089 : ∀ b, base b ∈ Ideal.span (Set.range f) := fun b =>
    ideal_mem_of_mvpoly_finsupp_lem P.aux_sym_257 (K := (s + 1) * G s)
      (fun d hd => (aux_le_lem_1310 hw hd).trans (Nat.mul_le_mul_left _ (hbase b).1))
      fun k hk => Ideal.subset_span (hf_comp (b, ⟨k, Nat.lt_succ_of_le hk⟩))
  refine ⟨f, fun j => ?_, fun F hF => ?_, fun y => ?_⟩
  · by_cases h : (j : ℕ) < Fintype.card ι
    · have h_step_17731 : f j = comp (e.symm ⟨j, h⟩) := dite_eq_left h
      rw [h_step_17731]
      exact ⟨P.mem_of_mvpoly_lem_28 (h_step_52512 _) _,
        of_mvpoly_lem_451 _ _ (aux_lem_27466 h_step_50430 (hbase _)),
        ⟨_, weightedHomogeneousComponent_isWeightedHomogeneous _ _⟩⟩
    · have h_step_17731 : f j = 0 := dite_eq_right h
      rw [h_step_17731]
      exact ⟨zero_mem _, (aux_lem_31905 P.AuxNs73 P.AuxNs73 (G^[2] s) 0 0 0).2.1,
        ⟨0, isWeightedHomogeneous_zero _ _ _⟩⟩
  · obtain ⟨a, ha⟩ := h_step_32556 F ((hmem F).2 hF)
    obtain ⟨c, hc⟩ : (G s)! ∣ (G^[2] s)! := Nat.factorial_dvd_factorial h_step_50430
    have hle : Ideal.span (Set.range f₀) ≤ Ideal.span (Set.range f) :=
      Ideal.span_le.2 (Set.range_subset_iff.2 fun j => h_step_17089 (Sum.inl j))
    refine ⟨a, ?_⟩
    rw [hc, mul_pow, mul_comm ((G s)! ^ a), mul_smul]
    exact nsmul_mem (hle ha) _
  · exact ⟨q y, hqm y, ⟨(hqb y).1.trans (by omega), fun k => aux_lem_27466 (by omega) ((hqb y).2 k)⟩,
      h_step_17089 (Sum.inr y)⟩

end aux_sym_5167.aux_sym_6953.AuxNs5683
