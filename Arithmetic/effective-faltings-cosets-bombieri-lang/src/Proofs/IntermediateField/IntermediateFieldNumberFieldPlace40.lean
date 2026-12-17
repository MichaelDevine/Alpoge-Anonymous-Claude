module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace35
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly83

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
open NumberField Height Module MvPolynomial aux_sym_5167.V.aux_sym_7037

namespace IntermediateFieldNumberFieldNs13

private theorem aux_lem_24726 {S : AuxNs1802} {g g' : ℕ} {θ : S.k} (h : g ≤ g') (hS : S.AuxNs3915 g θ) :
    S.AuxNs3915 g' θ := by
  obtain ⟨inst, ⟨h1, ⟨μ, hμ, h_step_34433, h_step_41775⟩, hι, hr, hM, hg, hρ, hc⟩, hL⟩ := hS
  refine ⟨inst, ⟨h1, ⟨μ, hμ, h_step_34433.mono h, h_step_41775⟩, hι.trans h, hr.trans h, hM.trans h, hg.trans h,
    fun i => ?_, fun a b l => ?_⟩, fun j l => ?_⟩
  · obtain ⟨p, hp, hp'⟩ := hρ i
    exact ⟨p, hp.mono h, hp'⟩
  · obtain ⟨p, hp, hp'⟩ := hc a b l
    exact ⟨p, hp.mono h, hp'⟩
  · obtain ⟨p, hp, hp'⟩ := hL j l
    exact ⟨p, hp.mono h, hp'⟩

private theorem aux_lem_7501 {σ F : Type} [CommRing F] {e e' : ℕ} {t : σ → F} (he : e ≤ e')
    (ht : aux_sym_6190 e t) : aux_sym_6190 e' t := by
  obtain ⟨H, h0, hb, hH⟩ := ht
  exact ⟨H, h0, hb.mono he, hH⟩

private theorem aux_sym_3880 {τ K : Type} [CommRing K] {e e' : ℕ} {w : τ → K} {t : K} (he : e ≤ e')
    (ht : AuxNs6360 e w t) : AuxNs6360 e' w t := by
  obtain ⟨a, b, ha, hb, h0, hab⟩ := ht
  exact ⟨a, b, ha.mono he, hb.mono he, h0, hab⟩

private theorem aeval_eval_eq_zero_of_mvpoly_lem {K L κ : Type} [CommRing K] [CommRing L] {t : κ → K} {c : K} {t' : κ → L}
    {c' : L} (h : AuxNs3351 (fun i : Option κ => i.elim c t) fun i => i.elim c' t')
    (R : Polynomial (MvPolynomial κ ℤ)) (hR : R.eval₂ (aeval t).toRingHom c = 0) :
    R.eval₂ (aeval t').toRingHom c' = 0 := by
  let aux_sym_9758 : MvPolynomial κ ℤ →+* MvPolynomial (Option κ) ℤ := (rename some).toRingHom
  have key : ∀ {M : Type} [CommRing M] (s : κ → M) (d : M),
      aeval (fun i : Option κ => i.elim d s) (R.eval₂ aux_sym_9758 (X none)) =
        R.eval₂ (aeval s).toRingHom d := by
    intro M _ s d
    have e1 : (aeval (fun i : Option κ => i.elim d s)).toRingHom.comp aux_sym_9758 =
        (aeval s).toRingHom := RingHom.ext fun p => by
      show aeval _ (rename some p) = aeval s p
      rw [aeval_rename]
      rfl
    calc aeval (fun i : Option κ => i.elim d s) (R.eval₂ aux_sym_9758 (X none))
        = (aeval (fun i : Option κ => i.elim d s)).toRingHom (R.eval₂ aux_sym_9758 (X none)) := rfl
      _ = R.eval₂ ((aeval (fun i : Option κ => i.elim d s)).toRingHom.comp aux_sym_9758)
            ((aeval (fun i : Option κ => i.elim d s)).toRingHom (X none)) := Polynomial.hom_eval₂ _ _ _ _
      _ = R.eval₂ (aeval s).toRingHom d := by
        rw [e1]
        simp
  have h' := h _ (by rw [key]; exact hR)
  rwa [key] at h'

private def finsuppDef_43 {κ : Type} [Fintype κ] (d : ℕ) (m : κ →₀ ℕ) : κ ⊕ κ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Sum.elim (fun j => m j) fun j => d - m j)

private theorem aux_eq_lem_5301 {κ : Type} [Fintype κ] (d : ℕ) (m : κ →₀ ℕ) (j : κ) : finsuppDef_43 d m (Sum.inl j) = m j :=
  rfl

private theorem aux_eq_lem_496 {κ : Type} [Fintype κ] (d : ℕ) (m : κ →₀ ℕ) (j : κ) :
    finsuppDef_43 d m (Sum.inr j) = d - m j :=
  rfl

private def aux_sym_5556 {κ : Type} [Fintype κ] (d : ℕ) (f : MvPolynomial κ ℤ) : MvPolynomial (κ ⊕ κ) ℤ :=
  ∑ m ∈ f.support, monomial (finsuppDef_43 d m) (f.coeff m)

private theorem aux_le_lem_5949 {κ : Type} [Fintype κ] {d : ℕ} {f : MvPolynomial κ ℤ} (hf : f.totalDegree ≤ d)
    {m : κ →₀ ℕ} (hm : m ∈ f.support) : ∑ j, m j ≤ d := by
  have h := (le_totalDegree hm).trans hf
  rwa [Finsupp.sum_fintype _ _ fun _ => rfl] at h

private theorem aeval_eq_lem_34 {κ F : Type} [Fintype κ] [CommRing F] {d : ℕ} {f : MvPolynomial κ ℤ}
    (hf : f.totalDegree ≤ d) (A B u : κ → F) (hAB : ∀ j, A j = B j * u j) :
    aeval (Sum.elim A B) (aux_sym_5556 d f) = (∏ j, B j ^ d) * aeval u f := by
  conv_rhs => rw [f.as_sum]
  rw [aux_sym_5556, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have h_step_13601 : ∀ j, m j ≤ d := fun j =>
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans (aux_le_lem_5949 hf hm)
  rw [aeval_monomial, aeval_monomial, Finsupp.prod_fintype _ _ fun _ => pow_zero _,
    Finsupp.prod_fintype _ _ fun _ => pow_zero _, Fintype.prod_sum_type]
  simp only [aux_eq_lem_5301, aux_eq_lem_496, Sum.elim_inl, Sum.elim_inr, hAB]
  have : (∏ j, (B j * u j) ^ m j) * ∏ j, B j ^ (d - m j) = (∏ j, B j ^ d) * ∏ j, u j ^ m j := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [mul_pow, mul_right_comm, ← pow_add, Nat.add_sub_cancel' (h_step_13601 j)]
  rw [this]
  ring

private theorem aeval_of_mvpoly_lem_39 {ι κ K L : Type} [Field K] [Field L] [Fintype κ] {W : ι → K} {x : ι → L}
    (hWx : AuxNs3351 W x) (a b : κ → MvPolynomial ι ℤ) (w : κ → K) (hb : ∀ j, aeval x (b j) ≠ 0)
    (hw : ∀ j, aeval W (b j) * w j = aeval W (a j)) :
    AuxNs3351 w fun j => aeval x (a j) / aeval x (b j) := by
  intro f hf
  have hcomp : ∀ {M : Type} [CommRing M] (v : ι → M), aeval v (aeval (Sum.elim a b) (aux_sym_5556 f.totalDegree f)) =
      aeval (Sum.elim (fun j => aeval v (a j)) fun j => aeval v (b j)) (aux_sym_5556 f.totalDegree f) := by
    intro M _ v
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    exact congrArg (fun g => aeval g (aux_sym_5556 f.totalDegree f)) (funext fun n => by cases n <;> rfl)
  have hW : aeval W (aeval (Sum.elim a b) (aux_sym_5556 f.totalDegree f)) = 0 := by
    rw [hcomp, aeval_eq_lem_34 le_rfl _ _ w fun j => (hw j).symm, hf, mul_zero]
  have hx := hWx _ hW
  rw [hcomp, aeval_eq_lem_34 le_rfl _ _ (fun j => aeval x (a j) / aeval x (b j)) fun j => by
    have := hb j
    field_simp] at hx
  exact (mul_eq_zero.1 hx).resolve_left (Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (hb j))

private theorem aux_eq_lem_10345 {τ K L : Type} [CommRing K] [CommRing L] {w : τ → K} {w' : τ → L}
    (h : AuxNs3351 w w') {i j : τ} (hij : w i = w j) : w' i = w' j := by
  have h' := h (X i - X j) (by simp [hij])
  simpa [sub_eq_zero] using h'

end IntermediateFieldNumberFieldNs13

open IntermediateFieldNumberFieldNs13 AuxNs5908 in
theorem finrank_alg_hom_le_of_intermediate_field_lem {G : ℕ → ℕ} (hG : aux_sym_8606 G) (hT : AuxNs210 G) (h_step_39906 : AuxNs3112 G) (h_step_33947 : derivationAlgHomFinsetDef_2 G)
    (h_step_32104 : numberFieldPlaceDerivationDef_2 G) (S : AuxNs1802) (hΛ : ∀ b, S.ω.Λ b = ∅) {m : ℕ} {θ : S.k} (hS : S.AuxNs3915 m θ)
    (K : Type) [Field K] [Algebra S.k K] (o₁ : Fin (S.r + 1)) (ζ : Fin (S.r + 1) → K)
    (hgen : S.ω.intermediateFieldMvpolyAevalDef o₁ ζ) {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra S.k Ω]
    [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] {P : S.G.AuxStruct13 Ω} {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → Ω}
    {C : IntermediateField S.E Ω} (Γ : S.AuxNs5504 (G m) θ P o ξ C) (F : Type) [Field F] [NumberField F]
    [Algebra S.k F] (x : Fin (S.r + 1) → F)
    (hspec : AuxNs3351 (fun i : Option (Fin (S.r + 1)) => i.elim (algebraMap S.k Ω θ) ξ)
      fun i => i.elim (algebraMap S.k F θ) x)
    (h_step_7366 : ∀ h : MvPolynomial (Option (Fin (S.r + 1))) ℤ, aux_sym_388 (G^[50] m) h →
      aeval (fun i : Option (Fin (S.r + 1)) => i.elim (algebraMap S.k Ω θ) ξ) h ≠ 0 →
        aeval (fun i : Option (Fin (S.r + 1)) => i.elim (algebraMap S.k F θ) x) h ≠ 0)
    (t : Ω) (ht : t = algebraMap S.k Ω θ ∨ (∃ i, t = algebraMap C Ω (Γ.u i)) ∨ ∃ i b, t = algebraMap S.E Ω (Γ.lam i b))
    (a b : MvPolynomial (Option (Fin (S.r + 1))) ℤ) (ha : aux_sym_388 (G^[5] m) a) (hb : aux_sym_388 (G^[5] m) b)
    (h_step_55926 : aeval (fun i : Option (Fin (S.r + 1)) => i.elim (algebraMap S.k Ω θ) ξ) b ≠ 0)
    (h_step_44581 : aeval (fun i : Option (Fin (S.r + 1)) => i.elim (algebraMap S.k Ω θ) ξ) b * t =
      aeval (fun i : Option (Fin (S.r + 1)) => i.elim (algebraMap S.k Ω θ) ξ) a) :
    logHeight₁ (aeval (fun i : Option (Fin (S.r + 1)) => i.elim (algebraMap S.k F θ) x) a /
        aeval (fun i : Option (Fin (S.r + 1)) => i.elim (algebraMap S.k F θ) x) b) ≤
      (G^[30] (m + finrank ℚ F) : ℝ) * (1 + Real.log |(discr F : ℝ)|) := by
  classical
  obtain ⟨hlt, -, -, h_step_25556, hsum, -⟩ := aux_lem_6251 G hG
  haveI : IsScalarTower S.k C Ω := IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply S.k S.E Ω, IsScalarTower.algebraMap_apply S.k S.E C,
      ← IsScalarTower.algebraMap_apply S.E C Ω]
  haveI : Algebra.IsAlgebraic ℚ S.E := Algebra.IsAlgebraic.trans ℚ S.k S.E
  letI : Algebra F Ω := (IsAlgClosed.lift (M := Ω) (R := ℚ) (S := F)).toRingHom.toAlgebra
  have h_step_34780 : S.AuxNs3915 (G m) θ := aux_lem_24726 (hlt m).le hS
  obtain ⟨K₀, _, _, _, _, Z, h_step_41578, h_step_10285, T₀, aux_sym_5944, h_step_18853⟩ := h_step_39906 S m θ hS K o₁ ζ hgen
  obtain ⟨N, n, h_step_39265, y, h_step_41110, hy, hint⟩ := h_step_33947 S (G m) θ h_step_34780 K₀ Z h_step_41578 h_step_10285 T₀ aux_sym_5944 h_step_18853 Ω C P o ξ Γ
  have hN : 0 < N := by
    obtain ⟨j, -⟩ := hint ⊤ (fun _ => ValuationSubring.mem_top _)
      ⟨o, Γ.aux_sym_9201.1, by rw [Γ.aux_sym_9201.2.1]; exact one_ne_zero, fun _ => ValuationSubring.mem_top _⟩
    exact j.pos
  obtain ⟨h_step_13229, h_step_32807, h_step_16251⟩ := derivation_of_intermediate_field_alg_hom_lem S C Γ hN n h_step_39265 y (fun j => (hy j).1) (fun j => (hy j).2.2.2.2)
  have h13 : G m ≤ G^[3] m := h_step_25556 1 3 m m (by norm_num) le_rfl
  have h23 : G (G m) ≤ G^[3] m := h_step_25556 2 3 m m (by norm_num) le_rfl
  have h_step_24143 : G m ≤ G^[4] m := h_step_25556 1 4 m m (by norm_num) le_rfl
  have h_step_43846 : G (G m) ≤ G^[4] m := h_step_25556 2 4 m m (by norm_num) le_rfl
  have h_step_8262 : G m ≤ G^[5] m := h_step_25556 1 5 m m (by norm_num) le_rfl
  have h_step_13364 : G (G^[4] m) ≤ G^[5] m := (Function.iterate_succ_apply' G 4 m).symm.le
  have h_step_22576 : 1 ≤ G^[2] m := (Nat.zero_lt_of_lt (hlt m)).trans_le (h_step_25556 1 2 m m (by norm_num) le_rfl)
  have h_step_3479 : G^[5] m ≤ G^[50] m := h_step_25556 5 50 m m (by norm_num) le_rfl
  have hr1 : S.r + 1 ≤ m := by
    obtain ⟨_, h_step_15124, -⟩ := hS
    exact h_step_15124.2.2.2.1
  have hg1 : S.ω.g ≤ m := by
    obtain ⟨_, h_step_15124, -⟩ := hS
    exact h_step_15124.2.2.2.2.2.1
  have h_step_37089 : Γ.a + N + Γ.p ≤ G^[3] m := by
    have h1 : Γ.a + Γ.p ≤ G^[2] m := (by have := Γ.card; omega : Γ.a + Γ.p ≤ G m).trans
      (h_step_25556 1 2 m m (by norm_num) le_rfl)
    have h3 : Γ.a + Γ.p + N ≤ G^[3] m := (hsum 2 m (Γ.a + Γ.p) N h1 h_step_41110).1
    omega
  have hu : AlgebraicIndependent ℚ Γ.u :=
    AlgebraicIndependent.of_comp (algebraMap C Ω).toRatAlgHom
      (Γ.basis.1.comp Sum.inl Sum.inl_injective)
  obtain ⟨hh, h_step_28942, h_step_10539, h_step_8524⟩ := h_step_32104 S (G^[3] m) θ (aux_lem_24726 ((hlt m).le.trans h13) hS) C Γ.a N Γ.p Γ.u n h_step_39265
    (fun i => y i.1 i.2) (fun i => Γ.lam i.1 i.2) _ hN h_step_37089 hu
    (fun i => ((hy i.1).2.2.2.1 i.2).1.mono h23) (fun i => aux_lem_7501 h13 (Γ.fld_125 i.1 i.2).1)
    (fun j => ⟨(hy j).1, ((hy j).2.1).trans h23, (hy j).2.2.1, fun D i => h_step_13229 j D i⟩) h_step_32807
  let v : Fin Γ.a ⊕ Γ.T → Ω := Sum.elim (fun i => algebraMap C Ω (Γ.u i)) fun t : Γ.T => ξ t
  let EB : AuxNs1828 := { K := Ω, τ := Fin Γ.a ⊕ Γ.T, y := v, indep := Γ.basis.1 }
  have h_step_19443 : Fintype.card (Fin Γ.a ⊕ Γ.T) ≤ G^[4] m := by
    have hT : Γ.T.card ≤ S.r + 1 := by simpa using Γ.T.card_le_univ
    have := Γ.card
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe]
    omega
  set W : Option (Fin (S.r + 1)) → Ω := fun i => i.elim (algebraMap S.k Ω θ) ξ
  set aux_sym_10451 : Option (Fin (S.r + 1)) → F := fun i => i.elim (algebraMap S.k F θ) x
  have h_step_40478 : EB.AuxStruct302 (G^[4] m) W := by
    refine ⟨h_step_19443, ?_, fun i => ?_⟩
    · rw [Fintype.card_option, Fintype.card_fin]
      have := hlt m
      omega
    · rcases i with _ | l
      · exact (S.alg_hom_lem_173 hS v).mono (((hlt m).le.trans h_step_24143))
      · exact (Γ.size l).mono h_step_24143
  let W' : Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) → C :=
    fun i => i.elim (algebraMap S.k C θ) (Sum.elim (fun i => algebraMap S.E C (Γ.lam i.1 i.2)) fun i => y i.1 i.2)
  let aux_sym_7043 : Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) ⊕ Fin Γ.a → Ω :=
    Sum.elim (fun i => algebraMap C Ω (W' i)) fun i => algebraMap C Ω (Γ.u i)
  have hquot : ∀ q, AuxNs6360 (G^[5] m) W (aux_sym_7043 q) := by
    rintro ((_ | (⟨i, c⟩ | ⟨j, l⟩)) | i)
    · refine ⟨X none, 1, ((aux_lem_31905 (Option (Fin (S.r + 1))) (Option (Fin (S.r + 1))) 0 0 0 0).2.2.1 none).mono
        (h_step_22576.trans (h_step_25556 2 5 m m (by norm_num) le_rfl)), ?_, by simp, ?_⟩
      · simpa using (aux_lem_31905 (Option (Fin (S.r + 1))) (Option (Fin (S.r + 1))) (G^[5] m) 0 0 0).2.2.2.1 1
          (by simp [Nat.one_le_two_pow])
      · simp only [map_one, one_mul, aeval_X]
        exact (IsScalarTower.algebraMap_apply S.k C Ω θ).symm
    · have e : aux_sym_7043 (Sum.inl (some (Sum.inl (i, c)))) = algebraMap S.E Ω (Γ.lam i c) :=
        (IsScalarTower.algebraMap_apply S.E C Ω _).symm
      rw [e]
      exact aux_sym_3880 h_step_8262 (Γ.fld_125 i c).2
    · exact aux_sym_3880 h_step_13364 (hT.1.2.2.2.2.1 EB (G^[4] m) _ W _ h_step_40478
        ((aux_lem_27106 _ ((hy j).2.2.2.1 l).1).mono h_step_43846) ((hy j).2.2.2.1 l).2)
    · exact aux_sym_3880 h_step_8262 (Γ.quot i)
  choose aux_sym_4055 aux_sym_5581 hqa hqb h_step_4304 h_step_29398 using hquot
  let wt : Option (Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) ⊕ Fin Γ.a) → Ω :=
    fun q => q.elim t aux_sym_7043
  let aux_sym_10951 : Option (Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) ⊕ Fin Γ.a) →
    MvPolynomial (Option (Fin (S.r + 1))) ℤ := fun q => q.elim a aux_sym_4055
  let dens : Option (Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) ⊕ Fin Γ.a) →
    MvPolynomial (Option (Fin (S.r + 1))) ℤ := fun q => q.elim b aux_sym_5581
  have h_step_12540 : ∀ q, aux_sym_388 (G^[5] m) (aux_sym_10951 q) ∧ aux_sym_388 (G^[5] m) (dens q) := by
    rintro (_ | q)
    · exact ⟨ha, hb⟩
    · exact ⟨hqa q, hqb q⟩
  have h_step_23971 : ∀ q, aeval W (dens q) ≠ 0 := by
    rintro (_ | q)
    · exact h_step_55926
    · exact h_step_4304 q
  have hwt : ∀ q, aeval W (dens q) * wt q = aeval W (aux_sym_10951 q) := by
    rintro (_ | q)
    · exact h_step_44581
    · exact h_step_29398 q
  have hbx : ∀ q, aeval aux_sym_10451 (dens q) ≠ 0 := fun q => h_step_7366 _ ((h_step_12540 q).2.mono h_step_3479) (h_step_23971 q)
  let aux_sym_5996 : Option (Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) ⊕ Fin Γ.a) → F :=
    fun q => aeval aux_sym_10451 (aux_sym_10951 q) / aeval aux_sym_10451 (dens q)
  have h_step_36323 : AuxNs3351 wt aux_sym_5996 := aeval_of_mvpoly_lem_39 hspec aux_sym_10951 dens wt hbx hwt
  have hsub : ∀ {ι₀ : Type} (e : ι₀ → Option (Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) ⊕ Fin Γ.a)),
      AuxNs3351 (wt ∘ e) (aux_sym_5996 ∘ e) := by
    intro ι₀ e f hf
    have h := h_step_36323 (rename e f) (by rw [aeval_rename]; exact hf)
    rwa [aeval_rename] at h
  have h_step_46564 : Fintype.card (Option (Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) ⊕ Fin Γ.a)) ≤
      G^[6] m := by
    have hp : Γ.p ≤ G m := by have := Γ.card; omega
    have h_step_14340 : S.ω.g ≤ G m := hg1.trans (hlt m).le
    have h1 : Γ.p * S.ω.g ≤ G^[2] m := (hsum 1 m Γ.p S.ω.g hp h_step_14340).2.1
    have aux_sym_4352 : S.r + 1 ≤ G^[2] m := hr1.trans ((hlt m).le.trans (h_step_25556 1 2 m m (by norm_num) le_rfl))
    have h2 : N * (S.r + 1) ≤ G^[3] m := (hsum 2 m N (S.r + 1) h_step_41110 aux_sym_4352).2.1
    have h3 : Γ.p * S.ω.g + N * (S.r + 1) ≤ G^[4] m :=
      (hsum 3 m _ _ (h1.trans (h_step_25556 2 3 m m (by norm_num) le_rfl)) h2).1
    have ha' : Γ.a + (S.r + 1) + 1 ≤ G^[4] m := by
      have hca := Γ.card
      have := (hsum 1 m (Γ.a + (S.r + 1)) 1 (show Γ.a + (S.r + 1) ≤ G m by omega) ((Nat.zero_lt_of_lt (hlt m)))).1
      exact this.trans (h_step_25556 2 4 m m (by norm_num) le_rfl)
    have h5 : Γ.p * S.ω.g + N * (S.r + 1) + (Γ.a + (S.r + 1) + 1) ≤ G^[5] m := (hsum 4 m _ _ h3 ha').1
    simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
    have h_step_1224 : G^[5] m ≤ G^[6] m := h_step_25556 5 6 m m (by norm_num) le_rfl
    linarith
  have hM : ∀ g'', g'' ≤ G^[6] m → G (G^[5] m + g'' + Fintype.card
      (Option (Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) ⊕ Fin Γ.a))) ≤ G^[50] m := by
    intro g'' h_step_27729
    have aux_sym_10106 := (hsum 6 m _ _ (h_step_25556 5 6 m m (by norm_num) le_rfl) h_step_27729).1
    have h7 := (hsum 7 m _ _ aux_sym_10106 (h_step_46564.trans (h_step_25556 6 7 m m (by norm_num) le_rfl))).1
    calc _ ≤ G (G^[8] m) := hG.1 h7
      _ = G^[9] m := (Function.iterate_succ_apply' G 8 m).symm
      _ ≤ G^[50] m := h_step_25556 9 50 m m (by norm_num) le_rfl
  have aux_sym_8036 : ∀ (f : MvPolynomial (Option (Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) ⊕ Fin Γ.a)) ℤ)
      (g'' : ℕ), g'' ≤ G^[6] m → aux_sym_388 g'' f → aeval wt f ≠ 0 → aeval aux_sym_5996 f ≠ 0 :=
    fun f g'' hg hf hfw => aeval_ne_zero_of_mvpoly_card_lem hG (hM g'' hg) W aux_sym_10451 h_step_7366 aux_sym_10951 dens h_step_12540 wt h_step_23971 hwt f hf hfw
  let x' : Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) → F := fun i => aux_sym_5996 (some (Sum.inl i))
  have h_step_45923 : AuxNs3351 W' x' := by
    intro f hf
    have h := h_step_36323 (rename (some ∘ Sum.inl) f) (by
      rw [aeval_rename]
      change aeval (algebraMap C Ω ∘ W') f = 0
      rw [aeval_algebraMap_apply, hf, map_zero])
    rwa [aeval_rename] at h
  have h_step_18467 : G (G^[3] m) ≤ G^[5] m := by
    rw [← Function.iterate_succ_apply' G 3 m]
    exact h_step_25556 4 5 m m (by norm_num) le_rfl
  have h_step_16883 : aeval x' hh ≠ 0 := by
    have h := aux_sym_8036 (rename (some ∘ Sum.inl) hh) (G (G^[3] m)) (h_step_18467.trans (h_step_25556 5 6 m m (by norm_num) le_rfl))
      (h_step_28942.rename _) (by
        rw [aeval_rename]
        change aeval (algebraMap C Ω ∘ W') hh ≠ 0
        rw [aeval_algebraMap_apply]
        exact fun h => h_step_10539 ((map_eq_zero_iff _ (algebraMap C Ω).injective).1 h))
    rwa [aeval_rename] at h
  have h_step_707 : ∀ w ∉ (∅ : Finset (FinitePlace F)),
      ∃ j, numberFieldPlaceFinsetDef_3 S.ω.Λ w fun l => x' (some (.inr (j, l))) := by
    intro w _
    refine ⟨⟨0, hN⟩, ?_⟩
    have h1 : x' (some (.inr (⟨0, hN⟩, h_step_39265 ⟨0, hN⟩))) = 1 := by
      have h := h_step_45923 (X (some (.inr (⟨0, hN⟩, h_step_39265 ⟨0, hN⟩))) - 1) (by
        simp only [map_sub, aeval_X, map_one]
        exact sub_eq_zero.2 (hy ⟨0, hN⟩).2.2.1.2.1)
      simpa [sub_eq_zero] using h
    obtain ⟨l, -, hl⟩ := Finset.exists_max_image Finset.univ
      (fun l => w (x' (some (.inr (⟨0, hN⟩, l))))) Finset.univ_nonempty
    refine ⟨l, hΛ l, fun h0 => ?_, fun l' => hl l' (Finset.mem_univ _)⟩
    have h_step_51736 : x' (some (.inr (⟨0, hN⟩, l))) = 0 := h0
    have h2 := hl (h_step_39265 ⟨0, hN⟩) (Finset.mem_univ _)
    rw [h1, h_step_51736, map_one, map_zero] at h2
    norm_num at h2
  have hbound := h_step_8524 F x' h_step_45923 h_step_16883 ∅ h_step_707
  rw [Finset.sum_empty, mul_zero, zero_add] at hbound
  set d := finrank ℚ F
  have hD : (1 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)| := by
    have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
    linarith [Real.log_nonneg h1]
  have h_step_35987 : d ≤ G^[5] (m + d) := (by omega : d ≤ m + d).trans (h_step_25556 0 5 (m + d) (m + d) (by norm_num) le_rfl)
  have h_step_43943 : G (G^[3] m + d) ≤ G^[5] (m + d) := by
    have h3 : G^[3] m ≤ G^[3] (m + d) := h_step_25556 3 3 m (m + d) le_rfl (by omega)
    have h_step_56180 : d ≤ G^[3] (m + d) := (by omega : d ≤ m + d).trans (h_step_25556 0 3 (m + d) (m + d) (by norm_num) le_rfl)
    have h4 := (hsum 3 (m + d) _ _ h3 h_step_56180).1
    exact (hsum 4 (m + d) _ _ h4 h4).2.2.2.2.2
  have hB : ∀ i, logHeight₁ (x' i) ≤ (G (G^[3] m + d) : ℝ) * (1 + Real.log |(discr F : ℝ)|) := fun i =>
    (Finset.single_le_sum (fun j _ => Height.zero_le_logHeight₁ (x' j)) (Finset.mem_univ i)).trans hbound
  have h_step_40804 : (G (G^[3] m + d) : ℝ) * (1 + Real.log |(discr F : ℝ)|) ≤
      (G^[30] (m + d) : ℝ) * (1 + Real.log |(discr F : ℝ)|) := by
    refine mul_le_mul_of_nonneg_right ?_ (by linarith)
    exact_mod_cast h_step_43943.trans (h_step_25556 5 30 (m + d) (m + d) (by norm_num) le_rfl)
  have heq : ∀ q q', wt q = wt q' → aux_sym_5996 q = aux_sym_5996 q' := fun q q' h => aux_eq_lem_10345 h_step_36323 h
  show logHeight₁ (aux_sym_5996 none) ≤ _
  rcases ht with rfl | ⟨i, rfl⟩ | ⟨i, c, rfl⟩
  · rw [heq none (some (Sum.inl none)) (IsScalarTower.algebraMap_apply S.k C Ω θ)]
    exact (hB none).trans h_step_40804
  swap
  · rw [heq none (some (Sum.inl (some (Sum.inl (i, c))))) (IsScalarTower.algebraMap_apply S.E C Ω (Γ.lam i c))]
    exact (hB _).trans h_step_40804
  ·
    rw [heq none (some (Sum.inr i)) rfl]
    let aux_sym_7699 : Fin N × Fin (S.r + 1) → Option (Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) ⊕ Fin Γ.a) :=
      fun q => some (Sum.inl (some (Sum.inr q)))
    have h_step_17277 : Γ.a + Fintype.card (Fin N × Fin (S.r + 1)) + 1 ≤ G^[4] m := by
      have aux_sym_4352 : S.r + 1 ≤ G^[2] m := hr1.trans ((hlt m).le.trans (h_step_25556 1 2 m m (by norm_num) le_rfl))
      have h2 : N * (S.r + 1) ≤ G^[3] m := (hsum 2 m N (S.r + 1) h_step_41110 aux_sym_4352).2.1
      have hca := Γ.card
      have ha' : Γ.a + 1 ≤ G^[3] m :=
        ((hsum 1 m Γ.a 1 (show Γ.a ≤ G m by omega) (Nat.zero_lt_of_lt (hlt m))).1).trans
          (h_step_25556 2 3 m m (by norm_num) le_rfl)
      have h4 : N * (S.r + 1) + (Γ.a + 1) ≤ G^[4] m := (hsum 3 m _ _ h2 ha').1
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      linarith
    obtain ⟨h_step_15821, h_step_18495, h_step_51656, h_step_16104⟩ := mvpoly_poly_ne_zero_of_derivation_lem_3 hT.1 hG (E := S.E) Γ.u hu
      (fun q : Fin N × Fin (S.r + 1) => y q.1 q.2) h_step_17277
      (fun q => ((hy q.1).2.2.2.1 q.2).1.mono h_step_43846) (fun D hD => h_step_16251 D fun j l => hD (j, l)) i
    have h_step_12529 : G (G (G^[4] m)) ≤ G^[6] m := by
      rw [← Function.iterate_succ_apply' G 4 m, ← Function.iterate_succ_apply' G 5 m]
    have h_step_21580 : aux_sym_4157.ht (aux_sym_5996 (some (Sum.inr i))) ≤
        G (G (G (G^[4] m))) * (1 + ∑ q, aux_sym_4157.ht (aux_sym_5996 (aux_sym_7699 q))) := by
      refine hT.2.2.2.2.2.2.1 _ F _ (fun q => aux_sym_5996 (aux_sym_7699 q)) _ h_step_15821 h_step_18495 ?_ ?_
      · obtain ⟨k, hk⟩ := h_step_51656
        refine ⟨k, ?_⟩
        have h := aux_sym_8036 (rename aux_sym_7699 (h_step_15821.coeff k)) _ h_step_12529 ((h_step_18495.2 k).rename _) (by
          rw [aeval_rename]
          change aeval (algebraMap C Ω ∘ fun q : Fin N × Fin (S.r + 1) => y q.1 q.2) _ ≠ 0
          rw [aeval_algebraMap_apply]
          exact fun h => hk ((map_eq_zero_iff _ (algebraMap C Ω).injective).1 h))
        rwa [aeval_rename] at h
      · have h_step_54887 := eval₂_map (algebraMap C Ω) (fun q : Fin N × Fin (S.r + 1) => y q.1 q.2) h_step_15821 (Γ.u i) h_step_16104
        have hs := hsub (fun o : Option (Fin N × Fin (S.r + 1)) => o.elim (some (Sum.inr i)) aux_sym_7699)
        rw [show wt ∘ (fun o : Option (Fin N × Fin (S.r + 1)) => o.elim (some (Sum.inr i)) aux_sym_7699) =
            fun o => o.elim (wt (some (Sum.inr i))) (wt ∘ aux_sym_7699) from funext fun o => by cases o <;> rfl,
          show aux_sym_5996 ∘ (fun o : Option (Fin N × Fin (S.r + 1)) => o.elim (some (Sum.inr i)) aux_sym_7699) =
            fun o => o.elim (aux_sym_5996 (some (Sum.inr i))) (aux_sym_5996 ∘ aux_sym_7699) from funext fun o => by cases o <;> rfl] at hs
        exact aeval_eval_eq_zero_of_mvpoly_lem hs h_step_15821 h_step_54887
    have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
    have hdl : ∀ z : F, logHeight₁ z = (d : ℝ) * aux_sym_4157.ht z := fun z => by
      show _ = (d : ℝ) * (logHeight₁ z / d)
      field_simp
    have hY : (d : ℝ) * ∑ q, aux_sym_4157.ht (aux_sym_5996 (aux_sym_7699 q)) ≤ (G (G^[3] m + d) : ℝ) * (1 + Real.log |(discr F : ℝ)|) := by
      have aux_sym_755 : (d : ℝ) * ∑ q, aux_sym_4157.ht (aux_sym_5996 (aux_sym_7699 q)) = ∑ q, logHeight₁ (x' (some (Sum.inr q))) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun q _ => (hdl _).symm
      have h_step_19447 : ∑ q, logHeight₁ (x' (some (Sum.inr q))) ≤ ∑ j, logHeight₁ (x' j) := by
        rw [Fintype.sum_option, Fintype.sum_sum_type]
        have h1 := Height.zero_le_logHeight₁ (x' none)
        have h2 : 0 ≤ ∑ c, logHeight₁ (x' (some (Sum.inl c))) :=
          Finset.sum_nonneg fun _ _ => Height.zero_le_logHeight₁ _
        linarith
      rw [aux_sym_755]
      exact h_step_19447.trans hbound
    have h7 : G (G (G (G^[4] m))) ≤ G^[7] (m + d) := by
      rw [← Function.iterate_succ_apply' G 4 m, ← Function.iterate_succ_apply' G 5 m,
        ← Function.iterate_succ_apply' G 6 m]
      exact h_step_25556 7 7 m (m + d) le_rfl (by omega)
    have h_step_53967 : d + G (G^[3] m + d) ≤ G^[7] (m + d) :=
      ((hsum 5 (m + d) _ _ h_step_35987 h_step_43943).1).trans (h_step_25556 6 7 (m + d) (m + d) (by norm_num) le_rfl)
    have aux_sym_8200 : G (G (G (G^[4] m))) * (d + G (G^[3] m + d)) ≤ G^[30] (m + d) :=
      ((hsum 7 (m + d) _ _ h7 h_step_53967).2.1).trans (h_step_25556 8 30 (m + d) (m + d) (by norm_num) le_rfl)
    have h_step_52613 : ((G (G (G (G^[4] m))) : ℕ) : ℝ) * ((d : ℝ) + G (G^[3] m + d)) ≤ G^[30] (m + d) := by
      exact_mod_cast aux_sym_8200
    set L := 1 + Real.log |(discr F : ℝ)|
    set aux_sym_421 : ℝ := ((G (G (G (G^[4] m))) : ℕ) : ℝ)
    have h_step_46240 : 0 ≤ aux_sym_421 := Nat.cast_nonneg _
    have aux_sym_6653 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
    calc logHeight₁ (aux_sym_5996 (some (Sum.inr i))) = (d : ℝ) * aux_sym_4157.ht (aux_sym_5996 (some (Sum.inr i))) := hdl _
      _ ≤ (d : ℝ) * (aux_sym_421 * (1 + ∑ q, aux_sym_4157.ht (aux_sym_5996 (aux_sym_7699 q)))) := mul_le_mul_of_nonneg_left h_step_21580 aux_sym_6653
      _ = aux_sym_421 * ((d : ℝ) + (d : ℝ) * ∑ q, aux_sym_4157.ht (aux_sym_5996 (aux_sym_7699 q))) := by ring
      _ ≤ aux_sym_421 * ((d : ℝ) * L + (G (G^[3] m + d) : ℝ) * L) := by
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ hY) h_step_46240
        nlinarith
      _ = (aux_sym_421 * ((d : ℝ) + G (G^[3] m + d))) * L := by ring
      _ ≤ (G^[30] (m + d) : ℝ) * L := mul_le_mul_of_nonneg_right h_step_52613 (by linarith)

end AuxNs3019.AuxNs3294
