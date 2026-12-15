module
public import Proofs.WittSubspace.PolynomialRingsNs106System

@[expose] public section

noncomputable section
namespace Arithmetic2.V.PolynomialRingsNs106
open WittSubspaceNs424 NumberField Height MvPolynomial Module

theorem weighted_homog_prop_of_mvpoly_poly_lem_68 {ι M N : Type*} [AddCommMonoid M] [AddCommMonoid N] {w : ι → M}
    {φ : MvPolynomial ι ℤ} {k : M} (f : M →+ N) (h : φ.IsWeightedHomogeneous w k) :
    φ.IsWeightedHomogeneous (f ∘ w) (f k) := by
  intro d hd
  rw [← h hd, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, map_sum]
  simp only [Function.comp_apply, map_nsmul]

theorem weighted_homog_prop_of_mvpoly_poly_lem_94 {ι κ M : Type*} [AddCommMonoid M] (e : ι ≃ κ) {w : ι → M}
    {φ : MvPolynomial ι ℤ} {k : M} (h : φ.IsWeightedHomogeneous w k) :
    (rename e φ).IsWeightedHomogeneous (w ∘ e.symm) k := by
  intro d hd
  have hd' : d = (d.mapDomain e.symm).mapDomain e := by
    rw [← Finsupp.mapDomain_comp, e.self_comp_symm, Finsupp.mapDomain_id]
  rw [hd', coeff_rename_mapDomain e e.injective] at hd
  rw [hd', ← h hd, Finsupp.weight_apply, Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index (h := fun i c => c • (w ∘ e.symm) i) (fun _ => zero_smul _ _)
      (fun _ _ _ => add_smul _ _ _)]
  simp

theorem polynomial_rings_prop_of_mvpoly_poly_lem_816 {ι κ B B' : Type} [DecidableEq B] [DecidableEq B'] {β : ι → B} {β' : κ → B'} {n : ℕ}
    {G : MvPolynomial ι ℤ} (e : ι ≃ κ) (f : (B → ℕ) →+ (B' → ℕ))
    (hf : ∀ l, f (Pi.single (β l) 1) = Pi.single (β' (e l)) 1) (h : WittSubspaceNs424.ConvexMeasurePermNs β n G) :
    WittSubspaceNs424.ConvexMeasurePermNs β' n (rename e G) := by
  unfold WittSubspaceNs424.ConvexMeasurePermNs at h ⊢
  obtain ⟨⟨k, hk⟩, IsPolyCoeffNatDegLePred6, hc⟩ := h
  refine ⟨⟨f k, ?_⟩, (totalDegree_rename_le _ _).trans IsPolyCoeffNatDegLePred6, fun α => ?_⟩
  · have hw : (fun l => Pi.single (β' l) 1 : κ → B' → ℕ) = (f ∘ fun l => Pi.single (β l) 1) ∘ e.symm := by
      funext l
      simp [hf]
    rw [hw]
    exact weighted_homog_prop_of_mvpoly_poly_lem_94 e (weighted_homog_prop_of_mvpoly_poly_lem_68 f hk)
  · by_cases hα : ∃ u : ι →₀ ℕ, Finsupp.mapDomain e u = α
    · obtain ⟨u, rfl⟩ := hα
      rw [coeff_rename_mapDomain _ e.injective]
      exact hc u
    · rw [coeff_rename_eq_zero _ _ _ fun u hu => (hα ⟨u, hu⟩).elim]
      simp

theorem core_arithmetic_le_lem_6308 {ι B : Type} [DecidableEq B] {β : ι → B} {m n : ℕ} {G : MvPolynomial ι ℤ} (hmn : m ≤ n)
    (h : WittSubspaceNs424.ConvexMeasurePermNs β m G) : WittSubspaceNs424.ConvexMeasurePermNs β n G := by
  unfold WittSubspaceNs424.ConvexMeasurePermNs at h ⊢
  exact ⟨h.1, h.2.1.trans hmn, fun α => (h.2.2 α).trans hmn⟩

theorem mvpoly_poly_coeff_le_lem_120 (ι : Type) [Fintype ι] (n : ℕ) :
    {G : MvPolynomial ι ℤ | G.totalDegree ≤ n ∧ ∀ α, (G.coeff α).natAbs ≤ n}.Finite := by
  classical
  let code : MvPolynomial ι ℤ → (ι → Fin (n + 1)) → ℤ :=
    fun G α => G.coeff (Finsupp.equivFunOnFinite.symm fun i => (α i : ℕ))
  refine Set.Finite.of_finite_image (f := code) ?_ ?_
  · refine (Set.Finite.pi (t := fun _ => Set.Icc (-(n : ℤ)) n) fun _ => Set.finite_Icc _ _).subset ?_
    rintro _ ⟨G, hG, rfl⟩
    refine Set.mem_univ_pi.mpr fun α => Set.mem_Icc.mpr ?_
    have h1 : ((G.coeff (Finsupp.equivFunOnFinite.symm fun i => (α i : ℕ))).natAbs : ℤ) ≤ n := by
      exact_mod_cast hG.2 _
    rw [Int.natCast_natAbs] at h1
    exact abs_le.mp h1
  · intro G hG G' hG' h_exp_eq_hyp_4
    ext α
    by_cases hα : ∀ i, α i ≤ n
    · have h1 := congrFun h_exp_eq_hyp_4 fun i => ⟨α i, Nat.lt_succ_of_le (hα i)⟩
      simpa [code] using h1
    · push_neg at hα
      obtain ⟨i, hi⟩ := hα
      have hz : ∀ H : MvPolynomial ι ℤ, H.totalDegree ≤ n → H.coeff α = 0 := by
        intro H hH
        by_contra coeff_ne_zero_of_val_lem
        have h2 := (monomial_le_degreeOf i (mem_support_iff.mpr coeff_ne_zero_of_val_lem)).trans
          ((degreeOf_le_totalDegree H i).trans hH)
        omega
      rw [hz G hG.1, hz G' hG'.1]

def IsMvpolyPolyAbsEqPred (n a c m : ℕ) : Set ((Fin a ⊕ Fin c → Fin m) × (Fin c → MvPolynomial (Fin a ⊕ Fin c) ℤ)) :=
  {p | ∀ i, WittSubspaceNs424.ConvexMeasurePermNs p.1 n (p.2 i)}

theorem witt_subspace_eq_lem_2344 (n a c m : ℕ) : (IsMvpolyPolyAbsEqPred n a c m).Finite := by
  refine (Set.finite_univ.prod (Set.Finite.pi (t := fun _ => {G : MvPolynomial (Fin a ⊕ Fin c) ℤ |
    G.totalDegree ≤ n ∧ ∀ α, (G.coeff α).natAbs ≤ n}) fun _ =>
      mvpoly_poly_coeff_le_lem_120 _ n)).subset ?_
  intro p hp
  have hp' : ∀ i, WittSubspaceNs424.ConvexMeasurePermNs p.1 n (p.2 i) := hp
  refine Set.mem_prod.mpr ⟨Set.mem_univ _, Set.mem_univ_pi.mpr fun i => ?_⟩
  have hi := hp' i
  unfold WittSubspaceNs424.ConvexMeasurePermNs at hi
  exact ⟨hi.2.1, hi.2.2⟩

def System.schemesCurvesDef_140 {n a c m : ℕ} (p : (Fin a ⊕ Fin c → Fin m) × (Fin c → MvPolynomial (Fin a ⊕ Fin c) ℤ))
    (hp : p ∈ IsMvpolyPolyAbsEqPred n a c m) : System where
  σ := Fin a
  ν := Fin c
  B := Fin m
  β := p.1
  ρ := p.2
  homogeneous i := by
    have h : WittSubspaceNs424.ConvexMeasurePermNs p.1 n (p.2 i) := (show ∀ i, WittSubspaceNs424.ConvexMeasurePermNs p.1 n (p.2 i) from hp) i
    unfold WittSubspaceNs424.ConvexMeasurePermNs at h
    exact h.1

def wittSubspaceDef_830 {B B' : Type} (P : Set B) (eB : P ≃ B') : (B → ℕ) →+ (B' → ℕ) where
  toFun g j := g (eB.symm j).1
  map_zero' := rfl
  map_add' _ _ := rfl

theorem witt_subspace_eq_lem_2774 {B B' : Type} (P : Set B) (eB : P ≃ B') (g : B → ℕ) (j : B') :
    wittSubspaceDef_830 P eB g j = g (eB.symm j).1 := rfl

open Classical in
def wittSubspaceDef_470 {ι B B' : Type} (β : ι → B) (eB : Set.range β ≃ B') : (B' → ℕ) →+ (B → ℕ) where
  toFun g b := if h : b ∈ Set.range β then g (eB ⟨b, h⟩) else 0
  map_zero' := by funext b; simp
  map_add' g g' := by
    funext b
    by_cases h : b ∈ Set.range β
    · simp only [Pi.add_apply, dif_pos h]
    · simp only [Pi.add_apply, dif_neg h, add_zero]

open Classical in
theorem witt_subspace_mem_lem_174 {ι B B' : Type} (β : ι → B) (eB : Set.range β ≃ B') (g : B' → ℕ) (b : B) :
    wittSubspaceDef_470 β eB g b = if h : b ∈ Set.range β then g (eB ⟨b, h⟩) else 0 := rfl

theorem System.ConvexMeasureNs48.mono {S : System} {ε : ℝ} {e e' : ℕ} {C C' : ℕ → ℝ} (h : S.ConvexMeasureNs48 ε e C) (he : e ≤ e')
    (hC : ∀ d, C d ≤ C' d) : S.ConvexMeasureNs48 ε e' C' := by
  intro F _ _ x v hx
  rcases h F x v hx with ⟨H, coeff_ne_zero_of_val_lem, hs, hz⟩ | hle
  · exact Or.inl ⟨H, coeff_ne_zero_of_val_lem, core_arithmetic_le_lem_6308 he hs, hz⟩
  · refine Or.inr (hle.trans ?_)
    have hd : (1 : ℝ) ≤ |(discr F : ℝ)| := by
      have h1 := Int.one_le_abs (discr_ne_zero F)
      exact_mod_cast h1
    have h0 : 0 ≤ 1 + Real.log |(discr F : ℝ)| := by
      have h2 := Real.log_nonneg hd
      linarith
    unfold System.rhs
    have h3 := mul_le_mul_of_nonneg_right (hC (finrank ℚ F)) h0
    linarith

theorem System.ConvexMeasureNs48.witt_subspace_prop_lem_398 {S T : System} (h_step_hyp_6698 : S.σ ≃ T.σ) (h_step_hyp_30360 : S.ν ≃ T.ν) (eB : Set.range S.β ≃ T.B)
    (hβ : ∀ l, T.β (Equiv.sumCongr h_step_hyp_6698 h_step_hyp_30360 l) = eB ⟨S.β l, Set.mem_range_self l⟩)
    (hρ : ∀ i, T.ρ (h_step_hyp_30360 i) = rename (Equiv.sumCongr h_step_hyp_6698 h_step_hyp_30360) (S.ρ i)) {ε : ℝ} (hε : 0 ≤ ε) {e : ℕ}
    {C : ℕ → ℝ} (hT : T.ConvexMeasureNs48 ε e C) : S.ConvexMeasureNs48 ε e C := by
  set E := Equiv.sumCongr h_step_hyp_6698 h_step_hyp_30360 with hE
  have h_step_hyp_4898 : ∀ s, E (.inl s) = .inl (h_step_hyp_6698 s) := fun _ => rfl
  have h_step_hyp_27616 : ∀ t, E.symm (.inl t) = .inl (h_step_hyp_6698.symm t) := fun _ => rfl
  have h_step_hyp_63058 : ∀ j, E.symm (.inr j) = .inr (h_step_hyp_30360.symm j) := fun _ => rfl
  have h_le_hyp_10960 : ∀ i, T.ρ i = rename E (S.ρ (h_step_hyp_30360.symm i)) := fun i => by
    rw [← hρ, Equiv.apply_symm_apply]
  have hβ' : ∀ l, T.β l = eB ⟨S.β (E.symm l), Set.mem_range_self _⟩ := fun l => by
    rw [← hβ, Equiv.apply_symm_apply]
  have h_step_hyp_50030 : ∀ s, T.β (.inl (h_step_hyp_6698 s)) = eB ⟨S.β (.inl s), Set.mem_range_self _⟩ := fun s => by
    rw [← h_step_hyp_4898, hβ]
  have h_mem_hyp_1354 : ∀ t, T.β (.inl t) = eB ⟨S.β (.inl (h_step_hyp_6698.symm t)), Set.mem_range_self _⟩ := fun t => by
    rw [← h_step_hyp_50030, Equiv.apply_symm_apply]
  intro F _ _ x v hx
  obtain ⟨h0, diff_det_eq_of_matrix_lem_6, h_sum_hyp_218, htan⟩ := hx
  obtain ⟨x', hx'⟩ : ∃ x' : T.σ ⊕ T.ν → F, x' = x ∘ E.symm := ⟨_, rfl⟩
  obtain ⟨v', hv'⟩ : ∃ v' : T.σ → T.σ ⊕ T.ν → F, ∀ s l, v' s l = v (h_step_hyp_6698.symm s) (E.symm l) :=
    ⟨_, fun _ _ => rfl⟩
  have hxE : x' ∘ E = x := by
    rw [hx']
    funext l
    simp
  have hpd : ∀ i l, aeval x' (pderiv l (T.ρ i)) = aeval x (pderiv (E.symm l) (S.ρ (h_step_hyp_30360.symm i))) := by
    intro i l
    obtain ⟨l, rfl⟩ := E.surjective l
    rw [h_le_hyp_10960 i, pderiv_rename E.injective, aeval_rename, hxE, E.symm_apply_apply]
  have h_step_hyp_16180 : T.MatrixLinearNs104 x' v' := by
    refine ⟨fun i => ?_, ?_, fun s t => ?_, fun s i => ?_⟩
    · rw [h_le_hyp_10960 i, aeval_rename, hxE]
      exact h0 _
    · have hm : (Matrix.of fun i j => aeval x' (pderiv (.inr j) (T.ρ i))) =
          (Matrix.of fun i j => aeval x (pderiv (.inr j) (S.ρ i))).submatrix h_step_hyp_30360.symm h_step_hyp_30360.symm := by
        ext i j
        simp [hpd, h_step_hyp_63058]
      rw [hm, Matrix.det_submatrix_equiv_self]
      exact diff_det_eq_of_matrix_lem_6
    · rw [hv', h_step_hyp_27616, h_sum_hyp_218]
      simp
    · calc ∑ l, v' s l * aeval x' (pderiv l (T.ρ i))
          = ∑ l, v (h_step_hyp_6698.symm s) (E.symm l) * aeval x (pderiv (E.symm l) (S.ρ (h_step_hyp_30360.symm i))) := by
            simp only [hv', hpd]
        _ = ∑ l, v (h_step_hyp_6698.symm s) l * aeval x (pderiv l (S.ρ (h_step_hyp_30360.symm i))) :=
            Equiv.sum_comp E.symm (fun l => v (h_step_hyp_6698.symm s) l * aeval x (pderiv l (S.ρ (h_step_hyp_30360.symm i))))
        _ = 0 := htan _ _
  rcases hT F x' v' h_step_hyp_16180 with ⟨H, coeff_ne_zero_of_val_lem, hs, hz⟩ | hle
  · left
    have hL : ∀ t, wittSubspaceDef_470 S.β eB (Pi.single (T.β (.inl t)) 1) =
        Pi.single (S.β (.inl (h_step_hyp_6698.symm t))) 1 := by
      intro t
      funext b
      rw [witt_subspace_mem_lem_174, h_mem_hyp_1354]
      by_cases hb : b ∈ Set.range S.β
      · rw [dif_pos hb, Pi.single_apply, Pi.single_apply]
        simp only [eB.apply_eq_iff_eq, Subtype.mk.injEq]
      · rw [dif_neg hb, Pi.single_apply, if_neg]
        rintro rfl
        exact hb ⟨_, rfl⟩
    refine ⟨rename h_step_hyp_6698.symm H, fun h => coeff_ne_zero_of_val_lem (rename_injective _ h_step_hyp_6698.symm.injective (by rw [h, map_zero])),
      polynomial_rings_prop_of_mvpoly_poly_lem_816 h_step_hyp_6698.symm (wittSubspaceDef_470 S.β eB) hL hs, ?_⟩
    have hc : (x ∘ Sum.inl) ∘ h_step_hyp_6698.symm = x' ∘ Sum.inl := by
      funext t
      simp [hx', h_step_hyp_27616]
    rw [aeval_rename, hc]
    exact hz
  · right
    have hJ1 : ∀ I : {I : S.σ → S.σ ⊕ S.ν // S.β ∘ I = S.β ∘ Sum.inl},
        T.β ∘ (E ∘ I.1 ∘ h_step_hyp_6698.symm) = T.β ∘ Sum.inl := by
      intro I
      funext t
      have h1 := congrFun I.2 (h_step_hyp_6698.symm t)
      simp only [Function.comp_apply] at h1 ⊢
      rw [hβ, h_mem_hyp_1354]
      exact congrArg eB (Subtype.ext h1)
    have hJ2 : ∀ I : {I : T.σ → T.σ ⊕ T.ν // T.β ∘ I = T.β ∘ Sum.inl},
        S.β ∘ (E.symm ∘ I.1 ∘ h_step_hyp_6698) = S.β ∘ Sum.inl := by
      intro I
      funext s
      have h1 := congrFun I.2 (h_step_hyp_6698 s)
      simp only [Function.comp_apply] at h1 ⊢
      rw [hβ' (I.1 (h_step_hyp_6698 s)), h_step_hyp_50030] at h1
      have h2 := congrArg Subtype.val (eB.injective h1)
      simpa using h2
    let J : {I : S.σ → S.σ ⊕ S.ν // S.β ∘ I = S.β ∘ Sum.inl} ≃
        {I : T.σ → T.σ ⊕ T.ν // T.β ∘ I = T.β ∘ Sum.inl} :=
      { toFun := fun I => ⟨E ∘ I.1 ∘ h_step_hyp_6698.symm, hJ1 I⟩
        invFun := fun I => ⟨E.symm ∘ I.1 ∘ h_step_hyp_6698, hJ2 I⟩
        left_inv := fun I => Subtype.ext (funext fun s => by simp)
        right_inv := fun I => Subtype.ext (funext fun t => by simp) }
    have matrix_eq_zero_lem_168 : ∀ I, (J I).1 = E ∘ I.1 ∘ h_step_hyp_6698.symm := fun _ => rfl
    have matrix_linear_eq_lem_8968 : T.wittSubspaceDef_430 v' ∘ J = S.wittSubspaceDef_430 v := by
      funext I
      simp only [Function.comp_apply]
      unfold System.wittSubspaceDef_430
      rw [← Matrix.det_submatrix_equiv_self h_step_hyp_6698.symm (Matrix.of fun s t => v s (I.1 t))]
      congr 1
      ext s t
      simp [matrix_eq_zero_lem_168, hv']
    have hlh : logHeight (S.wittSubspaceDef_430 v) = logHeight (T.wittSubspaceDef_430 v') := by
      rw [← matrix_linear_eq_lem_8968, logHeight_comp_equiv]
    have h_step_hyp_9594 : ∀ b (hb : b ∈ Set.range S.β), logHeightDef T.β x' (eB ⟨b, hb⟩) = logHeightDef S.β x b := by
      intro b hb
      unfold WittSubspaceNs424.logHeightDef
      let K : {l // S.β l = b} ≃ {l // T.β l = eB ⟨b, hb⟩} :=
        E.subtypeEquiv fun l => by rw [hβ, eB.apply_eq_iff_eq, Subtype.mk.injEq]
      rw [← logHeight_comp_equiv K]
      congr 1
      funext l
      simp [K, hx']
    have h_step_hyp_44948 : ∑ t, logHeightDef T.β x' (T.β (.inl t)) = ∑ s, logHeightDef S.β x (S.β (.inl s)) := by
      rw [← Equiv.sum_comp h_step_hyp_6698]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [h_step_hyp_50030, h_step_hyp_9594]
    have h_eq_hyp_1790 : ∑ b, logHeightDef T.β x' b ≤ ∑ b, logHeightDef S.β x b := by
      rw [← Equiv.sum_comp eB]
      calc ∑ r : Set.range S.β, logHeightDef T.β x' (eB r)
          = ∑ r : Set.range S.β, logHeightDef S.β x r.1 := Finset.sum_congr rfl fun r _ => h_step_hyp_9594 r.1 r.2
        _ = ∑ b ∈ Finset.univ.map (Function.Embedding.subtype _), logHeightDef S.β x b :=
            (Finset.sum_map Finset.univ (Function.Embedding.subtype (· ∈ Set.range S.β))
              (logHeightDef S.β x)).symm
        _ ≤ ∑ b, logHeightDef S.β x b :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => logHeight_nonneg _
    rw [hlh]
    refine hle.trans ?_
    unfold System.rhs
    rw [h_step_hyp_44948]
    have h3 := mul_le_mul_of_nonneg_left h_eq_hyp_1790 hε
    linarith

theorem absDef_402 : PolynomialRingsNs246 := by
  intro h
  have key : ∀ (n a c m : ℕ) (p : (Fin a ⊕ Fin c → Fin m) × (Fin c → MvPolynomial (Fin a ⊕ Fin c) ℤ))
      (hp : p ∈ IsMvpolyPolyAbsEqPred n a c m), ∃ (e : ℕ) (C : ℕ → ℝ), (System.schemesCurvesDef_140 p hp).ConvexMeasureNs48 (1 / ((n : ℝ) + 1)) e C :=
    fun n a c m p hp => h _ _ (by positivity)
  choose E Cb h_step_hyp_22614 using key
  obtain ⟨artin_galois_le_lem_2990, h_step_hyp_48370⟩ : ∃ artin_galois_le_lem_2990 : ℕ → ℕ, ∀ n a c m p hp, a ≤ n → c ≤ n → m ≤ n → E n a c m p hp ≤ artin_galois_le_lem_2990 n := by
    refine ⟨fun n => ∑ a ∈ Finset.range (n + 1), ∑ c ∈ Finset.range (n + 1), ∑ m ∈ Finset.range (n + 1),
      ∑ q ∈ (witt_subspace_eq_lem_2344 n a c m).toFinset.attach,
        E n a c m q.1 ((witt_subspace_eq_lem_2344 n a c m).mem_toFinset.mp q.2), fun n a c m p hp ha hc hm => ?_⟩
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le ha)))
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hc)))
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hm)))
    exact Finset.single_le_sum (f := fun q : (witt_subspace_eq_lem_2344 n a c m).toFinset =>
      E n a c m q.1 ((witt_subspace_eq_lem_2344 n a c m).mem_toFinset.mp q.2)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_attach _ ⟨p, (witt_subspace_eq_lem_2344 n a c m).mem_toFinset.mpr hp⟩)
  obtain ⟨ArtinGaloisNs2926, h_le_hyp_2696⟩ : ∃ ArtinGaloisNs2926 : ℕ → ℕ → ℕ, ∀ n a c m p hp d, a ≤ n → c ≤ n → m ≤ n →
      Cb n a c m p hp d ≤ (ArtinGaloisNs2926 n d : ℝ) := by
    refine ⟨fun n d => ⌈∑ a ∈ Finset.range (n + 1), ∑ c ∈ Finset.range (n + 1), ∑ m ∈ Finset.range (n + 1),
      ∑ q ∈ (witt_subspace_eq_lem_2344 n a c m).toFinset.attach,
        |Cb n a c m q.1 ((witt_subspace_eq_lem_2344 n a c m).mem_toFinset.mp q.2) d|⌉₊,
      fun n a c m p hp d ha hc hm => ?_⟩
    refine (le_abs_self _).trans (le_trans ?_ (Nat.le_ceil _))
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => by positivity)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le ha)))
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => by positivity)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hc)))
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => by positivity)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hm)))
    exact Finset.single_le_sum (f := fun q : (witt_subspace_eq_lem_2344 n a c m).toFinset =>
      |Cb n a c m q.1 ((witt_subspace_eq_lem_2344 n a c m).mem_toFinset.mp q.2) d|) (fun _ _ => abs_nonneg _)
      (Finset.mem_attach _ ⟨p, (witt_subspace_eq_lem_2344 n a c m).mem_toFinset.mpr hp⟩)
  refine ⟨artin_galois_le_lem_2990, ArtinGaloisNs2926, ?_⟩
  intro n σ ν B _ _ _ _ _ _ β ρ hcard h_step_hyp_47216 F _ _ x v h0 diff_det_eq_of_matrix_lem_6 h_sum_hyp_218 htan
  let S : System :=
    { σ := σ, ν := ν, B := B, β := β, ρ := ρ
      homogeneous := fun i => by
        have hs := h_step_hyp_47216 i
        unfold WittSubspaceNs424.ConvexMeasurePermNs at hs
        exact hs.1 }
  obtain ⟨h_step_hyp_6698⟩ : Nonempty (σ ≃ Fin (Fintype.card σ)) := ⟨Fintype.equivFin σ⟩
  obtain ⟨h_step_hyp_30360⟩ : Nonempty (ν ≃ Fin (Fintype.card ν)) := ⟨Fintype.equivFin ν⟩
  obtain ⟨eB⟩ : Nonempty (Set.range β ≃ Fin (Fintype.card (Set.range β))) := ⟨Fintype.equivFin _⟩
  have hcards : Fintype.card σ + Fintype.card ν ≤ n := by
    rw [← Fintype.card_sum]
    exact hcard
  have hm : Fintype.card (Set.range β) ≤ n := (Fintype.card_range_le β).trans hcard
  obtain ⟨β', hβ'⟩ : ∃ β' : Fin (Fintype.card σ) ⊕ Fin (Fintype.card ν) → Fin (Fintype.card (Set.range β)),
      ∀ l, β' l = eB ⟨β ((Equiv.sumCongr h_step_hyp_6698 h_step_hyp_30360).symm l), Set.mem_range_self _⟩ := ⟨_, fun _ => rfl⟩
  obtain ⟨ρ', h_le_hyp_10960⟩ : ∃ ρ' : Fin (Fintype.card ν) → MvPolynomial (Fin (Fintype.card σ) ⊕ Fin (Fintype.card ν)) ℤ,
      ∀ i, ρ' i = rename (Equiv.sumCongr h_step_hyp_6698 h_step_hyp_30360) (ρ (h_step_hyp_30360.symm i)) := ⟨_, fun _ => rfl⟩
  have hp : (β', ρ') ∈ IsMvpolyPolyAbsEqPred n _ _ _ := by
    rw [IsMvpolyPolyAbsEqPred, Set.mem_setOf_eq]
    intro i
    show WittSubspaceNs424.ConvexMeasurePermNs β' n (ρ' i)
    rw [h_le_hyp_10960 i]
    refine polynomial_rings_prop_of_mvpoly_poly_lem_816 _ (wittSubspaceDef_830 (Set.range β) eB) (fun l => ?_) (h_step_hyp_47216 (h_step_hyp_30360.symm i))
    have hb : β' (Equiv.sumCongr h_step_hyp_6698 h_step_hyp_30360 l) = eB ⟨β l, Set.mem_range_self l⟩ := by
      rw [hβ', Equiv.symm_apply_apply]
    rw [hb]
    funext j
    rw [witt_subspace_eq_lem_2774, Pi.single_apply, Pi.single_apply]
    by_cases hj : j = eB ⟨β l, Set.mem_range_self l⟩
    · subst hj
      simp
    · rw [if_neg hj, if_neg]
      intro h1
      exact hj ((Equiv.symm_apply_eq eB).mp (Subtype.ext h1))
  have hS : S.ConvexMeasureNs48 (1 / ((n : ℝ) + 1)) (E n _ _ _ (β', ρ') hp) (Cb n _ _ _ (β', ρ') hp) :=
    System.ConvexMeasureNs48.witt_subspace_prop_lem_398 (S := S) (T := System.schemesCurvesDef_140 (β', ρ') hp) h_step_hyp_6698 h_step_hyp_30360 eB
      (fun l => (hβ' (Equiv.sumCongr h_step_hyp_6698 h_step_hyp_30360 l)).trans
        (congrArg eB (Subtype.ext (congrArg β (Equiv.symm_apply_apply _ l)))))
      (fun i => (h_le_hyp_10960 (h_step_hyp_30360 i)).trans (congrArg (rename _) (congrArg ρ (Equiv.symm_apply_apply h_step_hyp_30360 i))))
      (by positivity) (h_step_hyp_22614 n _ _ _ (β', ρ') hp)
  have hS' := hS.mono (h_step_hyp_48370 n _ _ _ _ hp (by omega) (by omega) hm)
    (fun d => h_le_hyp_2696 n _ _ _ _ hp d (by omega) (by omega) hm)
  have hx : S.MatrixLinearNs104 x v := ⟨h0, diff_det_eq_of_matrix_lem_6, h_sum_hyp_218, htan⟩
  exact hS' F x v hx

end Arithmetic2.V.PolynomialRingsNs106
