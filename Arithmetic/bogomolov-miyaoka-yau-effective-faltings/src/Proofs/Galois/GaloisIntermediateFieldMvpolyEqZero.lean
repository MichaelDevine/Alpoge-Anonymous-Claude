module
public import Proofs.Galois.GaloisIntermediateFieldNumberField31
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationIff2

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs5671
open MvPolynomial Pointwise

variable (S : AuxNs1802) {K : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]

private theorem aeval_eq_zero_of_mvpoly_lem_11 {P : S.G.AuxStruct13 K} {q : MvPolynomial (Fin (S.r + 1)) S.E} {e : ℕ}
    (hq : q.IsHomogeneous e) (h : ∀ p ∈ S.aux_sym_2671 P, aeval p.1.rep q = 0) : aeval P.1.rep q = 0 :=
  (S.aux_iff_lem_537 P P).2 (fun _ _ _ h0 => h0) q e hq h

private theorem aeval_eq_zero_of_mvpoly_finset_lem {P : S.G.AuxStruct13 K} {ι : Type} (s : Finset ι)
    (f : ι → MvPolynomial (Fin (S.r + 1)) S.E) (e : ι → ℕ) (hf : ∀ i ∈ s, (f i).IsHomogeneous (e i))
    (h : ∀ p ∈ S.aux_sym_2671 P, aeval p.1.rep (∏ i ∈ s, f i) = 0) :
    ∃ i ∈ s, ∀ p ∈ S.aux_sym_2671 P, aeval p.1.rep (f i) = 0 := by
  have h0 := aeval_eq_zero_of_mvpoly_lem_11 S (IsHomogeneous.prod s f e hf) h
  rw [map_prod, Finset.prod_eq_zero_iff] at h0
  obtain ⟨i, hi, h0⟩ := h0
  exact ⟨i, hi, fun p hp => hp (f i) (e i) (hf i hi) h0⟩

private theorem mvpoly_aeval_ne_zero_lem_50 {P : S.G.AuxStruct13 K} {p : S.G.AuxStruct13 S.E} (hp : p ∉ S.aux_sym_2671 P) :
    ∃ (q : MvPolynomial (Fin (S.r + 1)) S.E) (e : ℕ), q.IsHomogeneous e ∧
      (∀ p' ∈ S.aux_sym_2671 P, aeval p'.1.rep q = 0) ∧ aeval p.1.rep q ≠ 0 := by
  have h : ¬ S.mvpolyAevalDef_87 (S.aux_sym_2671 P) p := fun h => hp ((S.aux_iff_lem_537 P p).1 h)
  unfold AuxNs1802.mvpolyAevalDef_87 at h
  push_neg at h
  exact h

private theorem ring_hom_alg_hom_eq_of_mvpoly_lem (τ : S.E ≃ₐ[S.k] S.E) (x : Fin (S.r + 1) → S.E)
    (q : MvPolynomial (Fin (S.r + 1)) S.E) :
    aeval (fun l => (τ : S.E →ₐ[S.k] S.E) (x l)) (map (τ : S.E →+* S.E) q) = τ (aeval x q) := by
  have h := eval₂_comp_left (τ : S.E →+* S.E) (algebraMap S.E S.E) x q
  rw [aeval_def, aeval_def, eval₂_map]
  refine Eq.trans ?_ h.symm
  congr 1

private theorem ring_hom_aeval_iff_of_mvpoly_lem (τ : S.E ≃ₐ[S.k] S.E) (p : S.G.AuxStruct13 S.E)
    {q : MvPolynomial (Fin (S.r + 1)) S.E} {e : ℕ} (hq : q.IsHomogeneous e) :
    aeval (S.aux_sym_47 τ p).1.rep (map (τ : S.E →+* S.E) q) = 0 ↔ aeval p.1.rep q = 0 := by
  have hx : (S.aux_sym_47 τ p).AuxNs346 fun l => (τ : S.E →ₐ[S.k] S.E) (p.1.rep l) :=
    S.G.aux_lem_17408 S.homogeneous _ (AuxNs3590.AuxStruct13.aux_lem_21389 p)
  obtain ⟨u, hu, hrep⟩ := AuxNs3590.AuxStruct13.AuxNs346.aux_lem_11091 hx (AuxNs3590.AuxStruct13.aux_lem_21389 (S.aux_sym_47 τ p))
  rw [hrep, AuxNs6160.aeval_eq_of_mvpoly_lem_114 (hq.map _), mul_eq_zero,
    or_iff_right (pow_ne_zero _ hu)]
  rw [ring_hom_alg_hom_eq_of_mvpoly_lem, map_eq_zero_iff _ τ.injective]

private theorem aux_lem_26260 {q : MvPolynomial (Fin (S.r + 1)) S.E} {e : ℕ} (hq : q.IsHomogeneous e) :
    ∃ (O : Finset (MvPolynomial (Fin (S.r + 1)) S.E)) (N : MvPolynomial (Fin (S.r + 1)) S.k) (d : ℕ),
      q ∈ O ∧ (∀ q' ∈ O, ∃ τ : S.E ≃ₐ[S.k] S.E, q' = map (τ : S.E →+* S.E) q) ∧ N.IsHomogeneous d ∧
      map (algebraMap S.k S.E) N = ∏ q' ∈ O, q' := by
  classical
  have hfin : (Set.range fun τ : S.E ≃ₐ[S.k] S.E => map (τ : S.E →+* S.E) q).Finite := by
    refine Set.Finite.of_injOn (f := fun q' (m : q.support) => q'.coeff m.1)
      (t := Set.pi Set.univ fun m : q.support => (minpoly S.k (q.coeff m.1)).rootSet S.E) ?_ ?_
      (Set.Finite.pi fun _ => Polynomial.rootSet_finite _ _)
    · rintro _ ⟨τ, rfl⟩ m _
      have hint : IsIntegral S.k (q.coeff m.1) := Algebra.IsIntegral.isIntegral _
      rw [Polynomial.mem_rootSet]
      refine ⟨minpoly.ne_zero hint, ?_⟩
      have h := Polynomial.aeval_algHom_apply (τ : S.E →ₐ[S.k] S.E) (q.coeff m.1) (minpoly S.k (q.coeff m.1))
      rw [minpoly.aeval, map_zero] at h
      simpa [coeff_map] using h
    · rintro _ ⟨σ, rfl⟩ _ ⟨τ, rfl⟩ h
      ext m
      by_cases hm : m ∈ q.support
      · exact congrFun h ⟨m, hm⟩
      · rw [notMem_support_iff] at hm
        simp [coeff_map, hm]
  set O := hfin.toFinset with hO
  have hmem : ∀ q', q' ∈ O ↔ ∃ τ : S.E ≃ₐ[S.k] S.E, map (τ : S.E →+* S.E) q = q' := fun q' => by
    rw [hO, Set.Finite.mem_toFinset, Set.mem_range]
  have h_step_54392 : q ∈ O := (hmem q).2 ⟨1, by ext m; simp [coeff_map]⟩
  have aux_sym_5060 : ∀ σ : S.E ≃ₐ[S.k] S.E, ∀ q' ∈ O, map (σ : S.E →+* S.E) q' ∈ O := by
    intro σ q' hq'
    obtain ⟨τ, rfl⟩ := (hmem q').1 hq'
    exact (hmem _).2 ⟨σ * τ, by ext m; simp [coeff_map]⟩
  have hfix : ∀ σ : S.E ≃ₐ[S.k] S.E, map (σ : S.E →+* S.E) (∏ q' ∈ O, q') = ∏ q' ∈ O, q' := by
    intro σ
    rw [map_prod]
    exact Finset.prod_nbij' (fun q' => map (σ : S.E →+* S.E) q') (fun q' => map ((σ⁻¹ : S.E ≃ₐ[S.k] S.E) : S.E →+* S.E) q')
      (aux_sym_5060 σ) (aux_sym_5060 σ⁻¹) (fun q' _ => by ext m; simp [coeff_map]) (fun q' _ => by ext m; simp [coeff_map])
      (fun _ _ => rfl)
  haveI : IsGalois S.k S.E := IsAlgClosure.isGalois S.k S.E
  obtain ⟨N, hN⟩ : (∏ q' ∈ O, q') ∈ Set.range (map (algebraMap S.k S.E)) := by
    rw [mem_range_map_iff_coeffs_subset]
    intro c hc
    obtain ⟨m, -, rfl⟩ := mem_coeffs_iff.1 hc
    have h1 : (∏ q' ∈ O, q').coeff m ∈ (⊥ : IntermediateField S.k S.E) := by
      rw [← InfiniteGalois.fixedField_fixingSubgroup ⊥, IntermediateField.mem_fixedField_iff]
      intro σ _
      have h := congrArg (fun P => P.coeff m) (hfix σ)
      simp only [coeff_map] at h
      exact h
    exact IntermediateField.mem_bot.1 h1
  have hhom : (∏ q' ∈ O, q').IsHomogeneous (∑ _q' ∈ O, e) :=
    IsHomogeneous.prod O (fun q' => q') (fun _ => e) fun q' hq' => by
      obtain ⟨τ, rfl⟩ := (hmem q').1 hq'
      exact hq.map _
  refine ⟨O, N, ∑ _q' ∈ O, e, h_step_54392, fun q' hq' => ?_, ?_, hN⟩
  · obtain ⟨τ, rfl⟩ := (hmem q').1 hq'
    exact ⟨τ, rfl⟩
  · intro m hm
    refine hhom ?_
    rw [← hN, coeff_map]
    exact (map_ne_zero_iff _ (algebraMap S.k S.E).injective).2 hm

theorem alg_hom_eq_of_mvpoly_aeval_lem_2 (hC : AuxNs2887) {P : S.G.AuxStruct13 K}
    (hk : ∀ (q : MvPolynomial (Fin (S.r + 1)) S.k) (m : ℕ), q.IsHomogeneous m → aeval P.1.rep q = 0 →
      ∀ p : S.G.AuxStruct13 S.E, aeval p.1.rep q = 0) :
    ∃ H : AddSubgroup (S.G.AuxStruct13 S.E), S.aux_sym_2671 P = (H : Set (S.G.AuxStruct13 S.E)) ∧
      ∀ τ : S.E ≃ₐ[S.k] S.E, ∀ p ∈ H, S.aux_sym_47 τ p ∈ H := by
  classical
  obtain ⟨G₀, hG₀⟩ := hC S ⊤ fun p _ => AddSubgroup.mem_top p
  obtain ⟨n, hn, h_step_22317⟩ := AuxNs1802.AuxNs3413.aux_ne_zero_lem_470 S hG₀
  obtain ⟨-, hfi, aux_sym_2075, K₀, _, _, _, _, Z, -, aux_sym_5944⟩ := hG₀
  have hstab : ∀ τ : S.E ≃ₐ[S.k] S.E, ∀ p ∈ G₀, S.aux_sym_47 τ p ∈ G₀ := by
    intro τ p hp
    obtain ⟨p', -, rfl⟩ := aux_sym_2075 n hn p hp
    rw [map_nsmul]
    exact h_step_22317 _ (AddSubgroup.mem_top _)
  have h_step_17180 : ∀ (q : MvPolynomial (Fin (S.r + 1)) S.E) (e : ℕ), q.IsHomogeneous e → aeval P.1.rep q = 0 →
      ∀ g ∈ G₀, aeval g.1.rep q = 0 := by
    intro q e hq hP0 g hg
    obtain ⟨O, N, d, h_step_54392, hO, hN, hNO⟩ := aux_lem_26260 S hq
    have h_step_208 : aeval P.1.rep N = 0 := by
      have h := aeval_map_algebraMap (R := S.k) (A := S.E) P.1.rep N
      rw [← h, hNO, map_prod]
      exact Finset.prod_eq_zero h_step_54392 hP0
    have aux_sym_8200 : ∀ p ∈ S.aux_sym_2671 Z, aeval p.1.rep (∏ q' ∈ O, q') = 0 := fun p _ => by
      rw [← hNO, aeval_map_algebraMap]
      exact hk N d hN h_step_208 p
    obtain ⟨q', h_step_26748, hq'⟩ := aeval_eq_zero_of_mvpoly_finset_lem S O (fun q' => q') (fun _ => e)
      (fun q' h => by obtain ⟨τ, rfl⟩ := hO q' h; exact hq.map _) aux_sym_8200
    obtain ⟨τ, rfl⟩ := hO q' h_step_26748
    rw [← ring_hom_aeval_iff_of_mvpoly_lem S τ g hq]
    refine hq' _ ?_
    rw [aux_sym_5944]
    exact hstab τ g hg
  have hsub : ∀ g ∈ G₀, g ∈ S.aux_sym_2671 P := by
    intro g hg
    by_contra h_step_12339
    obtain ⟨q, e, hq, h_step_40341, h_step_21268⟩ := mvpoly_aeval_ne_zero_lem_50 S h_step_12339
    exact h_step_21268 (h_step_17180 q e hq (aeval_eq_zero_of_mvpoly_lem_11 S hq h_step_40341) g hg)
  have hrel : G₀.relIndex ⊤ ≠ 0 := hfi.index_ne_zero
  rw [AddSubgroup.relIndex_top_right] at hrel
  haveI : G₀.FiniteIndex := ⟨hrel⟩
  haveI : Fintype (S.G.AuxStruct13 S.E ⧸ G₀) := Fintype.ofFinite _
  have h_step_23741 : ∀ c p : S.G.AuxStruct13 S.E, p ∈ S.aux_sym_2671 (Z + S.const K₀ c) ↔ -c + p ∈ G₀ := by
    intro c p
    rw [AuxNs1802.IntermediateFieldNumberFieldNs34.aux_eq_lem_2865, aux_sym_5944]
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa using hx
    · intro h
      exact ⟨-c + p, h, by simp⟩
  have aux_sym_3753 : ∃ c : S.G.AuxStruct13 S.E, ∀ y ∈ S.aux_sym_2671 P, -c + y ∈ G₀ := by
    by_contra hno
    push_neg at hno
    choose y h_step_49800 hyc using hno
    choose q e hq hqc h_step_31961 using fun c => mvpoly_aeval_ne_zero_lem_50 S ((h_step_23741 c (y c)).not.2 (hyc c))
    let T := (Finset.univ : Finset (S.G.AuxStruct13 S.E ⧸ G₀)).image Quotient.out
    have aux_sym_8200 : ∀ p ∈ S.aux_sym_2671 P, aeval p.1.rep (∏ c ∈ T, q c) = 0 := by
      intro p _
      rw [map_prod]
      refine Finset.prod_eq_zero (Finset.mem_image_of_mem _ (Finset.mem_univ (p : S.G.AuxStruct13 S.E ⧸ G₀)))
        (hqc _ p ((h_step_23741 _ p).2 ?_))
      exact QuotientAddGroup.eq.1 (QuotientAddGroup.out_eq' _)
    obtain ⟨c, -, hc⟩ := aeval_eq_zero_of_mvpoly_finset_lem S T q e (fun c _ => hq c) aux_sym_8200
    exact h_step_31961 c (hc _ (h_step_49800 c))
  obtain ⟨c, hc⟩ := aux_sym_3753
  have hc0 : -c ∈ G₀ := by simpa using hc 0 (hsub 0 G₀.zero_mem)
  refine ⟨G₀, Set.Subset.antisymm (fun y hy => ?_) hsub, hstab⟩
  simpa using G₀.add_mem (G₀.neg_mem hc0) (hc y hy)

end AuxNs3019.AuxNs3294.AuxNs5671
