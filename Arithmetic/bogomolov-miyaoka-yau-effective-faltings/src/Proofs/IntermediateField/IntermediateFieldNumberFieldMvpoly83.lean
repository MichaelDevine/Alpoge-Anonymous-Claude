module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace53
public import Proofs.MvPolynomial.MvpolyAlgHomFinsetLe6
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationIff2
public import Proofs.MvPolynomial.MvpolyPolyMatrix83
public import Proofs.MvPolynomial.MvpolyRingHomAlgHomEq26
public import Proofs.MvPolynomial.MvpolyPolyIdealEq14
public import Proofs.NumberField.NumberFieldPlaceMvpolyIff
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPolyLe5
public import Proofs.MvPolynomial.MvpolyAlgHomSubalgebraMem2
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyNeZero12
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyEq42
public import Proofs.NumberField.NumberFieldFinrankAlgHomEq3
public import Proofs.General.LogLe15
public import Proofs.MvPolynomial.MvpolyPolyRingHomEq25

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
open NumberField Height Module MvPolynomial aux_sym_5167.V.aux_sym_7037

namespace AuxNs5908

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

private theorem aeval_eq_zero_of_mvpoly_alg_hom_lem_4 {E Ω n : Type} [Field E] [Field Ω] [Algebra E Ω] (A : Subalgebra E Ω)
    (φ : A →ₐ[E] E) (t : n → Ω) (ht : ∀ i, t i ∈ A) (q : MvPolynomial n E) (hq : aeval t q = 0) :
    aeval (fun i => φ ⟨t i, ht i⟩) q = 0 := by
  have h2 : A.val (aeval (fun i => (⟨t i, ht i⟩ : A)) q) = aeval t q :=
    DFunLike.congr_fun (MvPolynomial.comp_aeval (fun i => (⟨t i, ht i⟩ : A)) A.val) q
  have h1 : aeval (fun i => (⟨t i, ht i⟩ : A)) q = 0 := Subtype.val_injective (by
    change A.val (aeval (fun i => (⟨t i, ht i⟩ : A)) q) = A.val 0
    rw [h2, hq, map_zero])
  have h3 : φ (aeval (fun i => (⟨t i, ht i⟩ : A)) q) = aeval (fun i => φ ⟨t i, ht i⟩) q :=
    DFunLike.congr_fun (MvPolynomial.comp_aeval (fun i => (⟨t i, ht i⟩ : A)) φ) q
  rw [← h3, h1, map_zero]

set_option maxHeartbeats 1000000 in
theorem intermediate_field_number_field_le_of_mvpoly_lem_2 {G G' G'' : ℕ → ℕ} (aux_sym_5952 : AuxNs156 1 G G') (hJ' : AuxNs156 1 G' G'') (hT : AuxNs210 G)
    (h_step_52494 : AuxNs2489 G G') (h_step_39906 : AuxNs3112 G) (h_step_21301 : intermediateFieldFinsetDef_2 G) (h_step_10666 : auxDef_4734 G)
    (h_step_33947 : derivationAlgHomFinsetDef_2 G) (h_step_12641 : AuxNs2302 G) (h_step_32104 : numberFieldPlaceDerivationDef_2 G) (S : AuxNs1802) {g : ℕ} {θ : S.k}
    (hS : S.AuxNs3915 g θ) (K : Type) [Field K] [Algebra S.k K] (o₁ : Fin (S.r + 1)) (ζ : Fin (S.r + 1) → K)
    (hgen : S.ω.intermediateFieldMvpolyAevalDef o₁ ζ) {ι' : Type} {σ : ι' → MvPolynomial (Fin (S.r + 1)) S.k} (hσ : AuxNs70 σ)
    (h_step_34880 : ∀ i, AuxNs302 g θ (σ i)) (F : Type) [Field F] [NumberField F] [Algebra S.k F] [Algebra F S.E]
    [IsScalarTower S.k F S.E] [IsAlgClosure F S.E] (z : Fin (S.r + 1) → F) (P : S.G.AuxStruct13 S.E)
    (hP : P.AuxNs346 fun l => algebraMap F S.E (z l)) (h_step_20619 : P.aux_sym_7508 σ) :
    ∃ (H : AddSubgroup (S.G.AuxStruct13 S.E)) (Q : S.G.AuxStruct13 S.E) (F' : IntermediateField F S.E) (_ : NumberField F')
      (y : Fin (S.r + 1) → F'), S.G.mvpolyFinsetDef_13 (G'' g) H ∧ Q.AuxNs346 (fun l => (y l : S.E)) ∧ P - Q ∈ H ∧
        (∀ b ∈ H, (Q + b).aux_sym_7508 σ) ∧ finrank F F' ≤ G'' g ∧
        logHeight y ≤ G'' g * S.ω.aux_sym_2182 z + auxDef_4561 G'' g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) := by
  classical
  have hG : aux_sym_8606 G := aux_sym_5952.1
  obtain ⟨hlt, -, -, h_step_25556, hsum, -⟩ := aux_lem_6251 G hG
  obtain ⟨o, hΛ, ho⟩ := hP.aux_lem_175
  have h_step_49849 : z o ≠ 0 := fun h => ho (by simp [h])
  set x : Fin (S.r + 1) → S.E := fun l => algebraMap F S.E (z l / z o) with h_step_5469
  have hPx : P.AuxNs346 x := by
    convert hP.smul (inv_ne_zero ho) using 1
    funext l
    simp [x, div_eq_inv_mul]
  have hx : S.ω.auxDef_5983 o x := ⟨hΛ, by simp [x, h_step_49849], fun i => hPx.aeval_lem_2 S.homogeneous i⟩
  have h_step_38859 : ∀ i, aeval x (σ i) = 0 := (hPx.aux_sym_7477 hσ).1 h_step_20619
  obtain ⟨m, Ω, _, _, _, _, _, ξ, T, hgm, h_step_44385, hξ, h_step_44027, hbasis, h_step_18957, hspec, h_step_7366⟩ :=
    aux_lem_15065 hG h_step_52494 S hS h_step_34880 hx h_step_38859 le_rfl
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap S.E Ω).injective
  obtain ⟨aux_sym_1448, h_step_42658⟩ : ∃ aux_sym_1448 : S.G.AuxStruct13 Ω, aux_sym_1448.AuxNs346 ξ :=
    AuxNs3590.AuxStruct13.aux_sym_4080 (ω := S.ω) S.homogeneous hξ.2.2 ⟨o, hξ.1, by rw [hξ.2.1]; exact one_ne_zero⟩
  have hSP : S.AuxNs3565 m aux_sym_1448 o ξ T := ⟨hξ, h_step_42658, hbasis.1, h_step_18957⟩
  have h_step_50624 : S.AuxNs3915 m θ := aux_lem_24726 hgm hS
  have h_step_34780 : S.AuxNs3915 (G m) θ := aux_lem_24726 (hlt m).le h_step_50624
  obtain ⟨C, ⟨Γ⟩⟩ := h_step_21301 S m θ h_step_50624 Ω aux_sym_1448 o ξ T hSP hbasis
  haveI : IsScalarTower S.k C Ω := IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply S.k S.E Ω, IsScalarTower.algebraMap_apply S.k S.E C,
      ← IsScalarTower.algebraMap_apply S.E C Ω]
  obtain ⟨aux_sym_3882, η, H, δ, o', b, T', hη, h_step_34479, h_step_27620, h_step_30771, hδ, h_step_47954, hstab, h_step_22722⟩ :=
    h_step_10666 S (G m) θ h_step_34780 Ω C aux_sym_1448 o ξ Γ
  obtain ⟨K₀, _, _, _, _, Z, h_step_41578, h_step_10285, T₀, aux_sym_5944, h_step_18853⟩ := h_step_39906 S m θ h_step_50624 K o₁ ζ hgen
  obtain ⟨N, n, h_step_39265, y, h_step_41110, hy, hint⟩ := h_step_33947 S (G m) θ h_step_34780 K₀ Z h_step_41578 h_step_10285 T₀ aux_sym_5944 h_step_18853 Ω C aux_sym_1448 o ξ Γ
  have hN : 0 < N := by
    obtain ⟨j, -⟩ := hint ⊤ (fun _ => ValuationSubring.mem_top _)
      ⟨o, hξ.1, by rw [hξ.2.1]; exact one_ne_zero, fun _ => ValuationSubring.mem_top _⟩
    exact j.pos
  obtain ⟨h_step_13229, h_step_32807, h_step_16251⟩ := derivation_of_intermediate_field_alg_hom_lem S C Γ hN n h_step_39265 y (fun j => (hy j).1) (fun j => (hy j).2.2.2.2)
  have h13 : G m ≤ G^[3] m := h_step_25556 1 3 m m (by norm_num) le_rfl
  have h23 : G (G m) ≤ G^[3] m := h_step_25556 2 3 m m (by norm_num) le_rfl
  have h_step_37089 : Γ.a + N + Γ.p ≤ G^[3] m := by
    have h1 : Γ.a + Γ.p ≤ G^[2] m := (by have := Γ.card; omega : Γ.a + Γ.p ≤ G m).trans
      (h_step_25556 1 2 m m (by norm_num) le_rfl)
    have h3 : Γ.a + Γ.p + N ≤ G^[3] m := (hsum 2 m (Γ.a + Γ.p) N h1 h_step_41110).1
    omega
  have hu : AlgebraicIndependent ℚ Γ.u :=
    AlgebraicIndependent.of_comp (algebraMap C Ω).toRatAlgHom
      (Γ.basis.1.comp Sum.inl Sum.inl_injective)
  obtain ⟨hh, h_step_28942, h_step_10539, h_step_8524⟩ := h_step_32104 S (G^[3] m) θ (aux_lem_24726 (hgm.trans ((hlt m).le.trans h13)) hS) C Γ.a N Γ.p Γ.u n h_step_39265
    (fun i => y i.1 i.2) (fun i => Γ.lam i.1 i.2) _ hN h_step_37089 hu
    (fun i => ((hy i.1).2.2.2.1 i.2).1.mono h23) (fun i => aux_lem_7501 h13 (Γ.fld_125 i.1 i.2).1)
    (fun j => ⟨(hy j).1, ((hy j).2.1).trans h23, (hy j).2.2.1, fun D i => h_step_13229 j D i⟩) h_step_32807
  have hr1 : S.r + 1 ≤ m := by
    obtain ⟨_, h_step_15124, -⟩ := hS
    exact h_step_15124.2.2.2.1.trans hgm
  have h_step_24143 : G m ≤ G^[4] m := h_step_25556 1 4 m m (by norm_num) le_rfl
  have h_step_43846 : G (G m) ≤ G^[4] m := h_step_25556 2 4 m m (by norm_num) le_rfl
  have h_step_22576 : 1 ≤ G^[2] m := (Nat.zero_lt_of_lt (hlt m)).trans_le (h_step_25556 1 2 m m (by norm_num) le_rfl)
  let v : Fin Γ.a ⊕ Γ.T → Ω := Sum.elim (fun i => algebraMap C Ω (Γ.u i)) fun t : Γ.T => ξ t
  let EB : AuxNs1828 := { K := Ω, τ := Fin Γ.a ⊕ Γ.T, y := v, indep := Γ.basis.1 }
  let h_step_19399 : Option (Fin N) × Fin (S.r + 1) → Ω := fun q => q.1.elim (ξ q.2) fun j => algebraMap C Ω (y j q.2)
  have h_step_19443 : Fintype.card (Fin Γ.a ⊕ Γ.T) ≤ G^[4] m := by
    have hT : Γ.T.card ≤ S.r + 1 := by simpa using Γ.T.card_le_univ
    have := Γ.card
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe]
    omega
  have h_step_24155 : Fintype.card (Option (Fin N) × Fin (S.r + 1)) ≤ G^[4] m := by
    have hN1 : N + 1 ≤ G^[3] m := (hsum 2 m N 1 h_step_41110 h_step_22576).1
    have h_step_19514 : S.r + 1 ≤ G^[3] m := hr1.trans ((hlt m).le.trans h13)
    have := (hsum 3 m (N + 1) (S.r + 1) hN1 h_step_19514).2.1
    simpa [Fintype.card_prod, Fintype.card_option] using this
  have aux_sym_10797 : EB.AuxStruct302 (G^[4] m) h_step_19399 := by
    refine ⟨h_step_19443, h_step_24155, fun q => ?_⟩
    rcases q with ⟨_ | j, l⟩
    · exact (Γ.size l).mono h_step_24143
    · exact (aux_lem_27106 _ ((hy j).2.2.2.1 l).1).mono h_step_43846
  haveI : Algebra.IsAlgebraic ℚ S.E := Algebra.IsAlgebraic.trans ℚ S.k S.E
  obtain ⟨hpS, aux_sym_5292, h_step_52184, h_step_50788, h_step_12408, h_step_31068, h_step_37212⟩ := h_step_12641 EB (G^[4] m) S.r N S.ω.Λ h_step_19399 aux_sym_10797 fun O hO h_step_27837 => by
    obtain ⟨j, hj⟩ := hint O (fun c => alg_hom_mem_lem_69 O hO c) h_step_27837
    exact ⟨j, hj⟩
  set W : Option (Fin (S.r + 1)) → Ω := fun i => i.elim (algebraMap S.k Ω θ) ξ with h_step_33335
  set h_step_15380 : Option (Fin (S.r + 1)) → S.E := fun i => i.elim (algebraMap S.k S.E θ) x with h_step_46963
  set aux_sym_10451 : Option (Fin (S.r + 1)) → F := fun i => i.elim (algebraMap S.k F θ) fun l => z l / z o with h_step_13999
  have hxF : h_step_15380 = fun i => algebraMap F S.E (aux_sym_10451 i) := by
    funext i
    rcases i with _ | l
    · exact IsScalarTower.algebraMap_apply S.k F S.E θ
    · rfl
  have hWx : AuxNs2546 S.E W h_step_15380 := by
    have h := alg_hom_option_lem (algebraMap S.k S.E θ) hspec
    have e : W = fun i : Option (Fin (S.r + 1)) => i.elim (algebraMap S.E Ω (algebraMap S.k S.E θ)) ξ := by
      funext i
      rcases i with _ | l
      · exact IsScalarTower.algebraMap_apply S.k S.E Ω θ
      · rfl
    rw [e]
    exact h
  let W' : Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) → C :=
    fun i => i.elim (algebraMap S.k C θ) (Sum.elim (fun i => algebraMap S.E C (Γ.lam i.1 i.2)) fun i => y i.1 i.2)
  let aux_sym_7043 : Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) ⊕ (Fin Γ.a ⊕ Fin (S.r + 1)) → Ω :=
    Sum.elim (fun i => algebraMap C Ω (W' i)) (Sum.elim (fun i => algebraMap C Ω (Γ.u i)) ξ)
  have h_step_8262 : G m ≤ G^[5] m := h_step_25556 1 5 m m (by norm_num) le_rfl
  have h_step_13364 : G (G^[4] m) ≤ G^[5] m := (Function.iterate_succ_apply' G 4 m).symm.le
  have h_step_40478 : EB.AuxStruct302 (G^[4] m) W := by
    refine ⟨h_step_19443, ?_, fun i => ?_⟩
    · rw [Fintype.card_option, Fintype.card_fin]
      have := hlt m
      omega
    · rcases i with _ | l
      · exact (S.alg_hom_lem_173 h_step_50624 v).mono (((hlt m).le.trans h_step_24143))
      · exact (Γ.size l).mono h_step_24143
  have hquot : ∀ q, AuxNs6360 (G^[5] m) W (aux_sym_7043 q) := by
    rintro ((_ | (⟨i, b⟩ | ⟨j, l⟩)) | (i | l))
    · refine ⟨X none, 1, ((aux_lem_31905 (Option (Fin (S.r + 1))) (Option (Fin (S.r + 1))) 0 0 0 0).2.2.1 none).mono
        (h_step_22576.trans (h_step_25556 2 5 m m (by norm_num) le_rfl)), ?_, by simp, ?_⟩
      · simpa using (aux_lem_31905 (Option (Fin (S.r + 1))) (Option (Fin (S.r + 1))) (G^[5] m) 0 0 0).2.2.2.1 1
          (by simp [Nat.one_le_two_pow])
      · simp only [map_one, one_mul, aeval_X]
        exact (IsScalarTower.algebraMap_apply S.k C Ω θ).symm
    · have e : aux_sym_7043 (Sum.inl (some (Sum.inl (i, b)))) = algebraMap S.E Ω (Γ.lam i b) :=
        (IsScalarTower.algebraMap_apply S.E C Ω _).symm
      rw [e]
      exact aux_sym_3880 h_step_8262 (Γ.fld_125 i b).2
    · exact aux_sym_3880 h_step_13364 (hT.1.2.2.2.2.1 EB (G^[4] m) _ W _ h_step_40478
        ((aux_lem_27106 _ ((hy j).2.2.2.1 l).1).mono h_step_43846) ((hy j).2.2.2.1 l).2)
    · exact aux_sym_3880 h_step_8262 (Γ.quot i)
    · refine ⟨X (some l), 1, ((aux_lem_31905 (Option (Fin (S.r + 1))) (Option (Fin (S.r + 1))) 0 0 0 0).2.2.1 _).mono
        (h_step_22576.trans (h_step_25556 2 5 m m (by norm_num) le_rfl)), ?_, by simp, ?_⟩
      · simpa using (aux_lem_31905 (Option (Fin (S.r + 1))) (Option (Fin (S.r + 1))) (G^[5] m) 0 0 0).2.2.2.1 1
          (by simp [Nat.one_le_two_pow])
      · simp only [map_one, one_mul, aeval_X]
        rfl
  choose aux_sym_4055 aux_sym_5581 hqa hqb h_step_4304 h_step_29398 using hquot
  choose h_step_48415 h_step_359 h_step_46032 h_step_20430 using fun l => mvpoly_poly_ne_zero_lem_28 hu (h_step_27620 l)
  let aux_sym_9758 : MvPolynomial (Fin Γ.a) ℤ →+*
      MvPolynomial (Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) ⊕ (Fin Γ.a ⊕ Fin (S.r + 1))) ℤ :=
    (rename (Sum.inr ∘ Sum.inl)).toRingHom
  let h_step_53225 := fun l => (h_step_48415 l).map aux_sym_9758
  have hg1 : S.ω.g ≤ m := by
    obtain ⟨_, h_step_15124, -⟩ := hS
    exact h_step_15124.2.2.2.2.2.1.trans hgm
  have h_step_46564 : Fintype.card (Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) ⊕ (Fin Γ.a ⊕ Fin (S.r + 1))) ≤ G^[6] m := by
    have hp : Γ.p ≤ G m := by have := Γ.card; omega
    have h_step_14340 : S.ω.g ≤ G m := hg1.trans (hlt m).le
    have h1 : Γ.p * S.ω.g ≤ G^[2] m := (hsum 1 m Γ.p S.ω.g hp h_step_14340).2.1
    have aux_sym_4352 : S.r + 1 ≤ G^[2] m := hr1.trans ((hlt m).le.trans (h_step_25556 1 2 m m (by norm_num) le_rfl))
    have h2 : N * (S.r + 1) ≤ G^[3] m := (hsum 2 m N (S.r + 1) h_step_41110 aux_sym_4352).2.1
    have h3 : Γ.p * S.ω.g + N * (S.r + 1) ≤ G^[4] m :=
      (hsum 3 m _ _ (h1.trans (h_step_25556 2 3 m m (by norm_num) le_rfl)) h2).1
    have ha : Γ.a + (S.r + 1) + 1 ≤ G^[4] m := by
      have hca := Γ.card
      have := (hsum 1 m (Γ.a + (S.r + 1)) 1 (show Γ.a + (S.r + 1) ≤ G m by omega) ((Nat.zero_lt_of_lt (hlt m)))).1
      exact this.trans (h_step_25556 2 4 m m (by norm_num) le_rfl)
    have h5 : Γ.p * S.ω.g + N * (S.r + 1) + (Γ.a + (S.r + 1) + 1) ≤ G^[5] m := (hsum 4 m _ _ h3 ha).1
    simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
    have h_step_1224 : G^[5] m ≤ G^[6] m := h_step_25556 5 6 m m (by norm_num) le_rfl
    linarith
  have h_step_3479 : G^[5] m ≤ G^[50] m := h_step_25556 5 50 m m (by norm_num) le_rfl
  have hM : ∀ g'', g'' ≤ G^[6] m → G (G^[5] m + g'' + Fintype.card
      (Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) ⊕ (Fin Γ.a ⊕ Fin (S.r + 1)))) ≤ G^[50] m := by
    intro g'' h_step_27729
    have aux_sym_10106 := (hsum 6 m _ _ (h_step_25556 5 6 m m (by norm_num) le_rfl) h_step_27729).1
    have h7 := (hsum 7 m _ _ aux_sym_10106 (h_step_46564.trans (h_step_25556 6 7 m m (by norm_num) le_rfl))).1
    calc _ ≤ G (G^[8] m) := hG.1 h7
      _ = G^[9] m := (Function.iterate_succ_apply' G 8 m).symm
      _ ≤ G^[50] m := h_step_25556 9 50 m m (by norm_num) le_rfl
  have hbx : ∀ q, aeval h_step_15380 (aux_sym_5581 q) ≠ 0 := fun q => h_step_7366 _ ((hqb q).mono h_step_3479) (h_step_4304 q)
  have hR : ∀ l, (h_step_53225 l).eval₂ (aeval aux_sym_7043).toRingHom (algebraMap C Ω (η l)) = 0 := by
    intro l
    rw [Polynomial.eval₂_map]
    have e : (aeval aux_sym_7043).toRingHom.comp aux_sym_9758 =
        (aeval fun i => algebraMap C Ω (Γ.u i)).toRingHom := by
      refine RingHom.ext fun p => ?_
      show aeval aux_sym_7043 (rename (Sum.inr ∘ Sum.inl) p) = aeval (fun i => algebraMap C Ω (Γ.u i)) p
      rw [aeval_rename]
      rfl
    rw [e]
    exact eval₂_map (algebraMap C Ω) Γ.u (h_step_48415 l) (η l) (h_step_20430 l)
  have hlead : ∀ l, aeval (fun q => aeval h_step_15380 (aux_sym_4055 q) / aeval h_step_15380 (aux_sym_5581 q)) (h_step_53225 l).leadingCoeff ≠ 0 := by
    intro l
    rw [Polynomial.leadingCoeff_map_of_injective (rename_injective _ (Sum.inr_injective.comp Sum.inl_injective))]
    refine aeval_ne_zero_of_mvpoly_card_lem hG (hM _ (h_step_25556 2 6 m m (by norm_num) le_rfl)) W h_step_15380 h_step_7366 aux_sym_4055 aux_sym_5581 (fun q => ⟨hqa q, hqb q⟩) aux_sym_7043 h_step_4304 h_step_29398 _
      (((h_step_359 l).2 _).rename _) ?_
    change aeval aux_sym_7043 (rename (Sum.inr ∘ Sum.inl) (h_step_48415 l).leadingCoeff) ≠ 0
    rw [aeval_rename]
    have e : aeval (aux_sym_7043 ∘ (Sum.inr ∘ Sum.inl)) (h_step_48415 l).leadingCoeff = algebraMap C Ω (aeval Γ.u (h_step_48415 l).leadingCoeff) := by
      rw [← aeval_algebraMap_apply]
      rfl
    rw [e]
    exact fun h => h_step_46032 l ((map_eq_zero_iff _ (algebraMap C Ω).injective).1 h)
  obtain ⟨A, φ, h_step_40153, h_step_3140, h_step_19991, h_step_28984, hφw, h_step_13340⟩ :=
    aux_lem_29186 W h_step_15380 hWx aux_sym_4055 aux_sym_5581 aux_sym_7043 hbx h_step_29398 (fun l => algebraMap C Ω (η l)) h_step_53225 hR hlead
  have aux_sym_8653 : ∀ p : MvPolynomial (Option (Fin (S.r + 1))) ℤ, aeval h_step_15380 p = algebraMap F S.E (aeval aux_sym_10451 p) := by
    intro p
    rw [hxF, ← aeval_algebraMap_apply]
    rfl
  let aux_sym_5996 : Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) ⊕ (Fin Γ.a ⊕ Fin (S.r + 1)) → F := fun q => aeval aux_sym_10451 (aux_sym_4055 q) / aeval aux_sym_10451 (aux_sym_5581 q)
  have h_step_10959 : ∀ q, φ ⟨aux_sym_7043 q, h_step_3140 q⟩ = algebraMap F S.E (aux_sym_5996 q) := fun q => by rw [hφw q, aux_sym_8653, aux_sym_8653, map_div₀]
  have h_step_36323 : AuxNs3351 aux_sym_7043 aux_sym_5996 := aux_sym_1130 A φ aux_sym_7043 h_step_3140 aux_sym_5996 h_step_10959
  have aux_sym_8036 : ∀ (f : MvPolynomial (Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) ⊕ (Fin Γ.a ⊕ Fin (S.r + 1))) ℤ) (g'' : ℕ), g'' ≤ G^[6] m → aux_sym_388 g'' f → aeval aux_sym_7043 f ≠ 0 →
      aeval aux_sym_5996 f ≠ 0 := by
    intro f g'' hg hf hfw h0
    refine aeval_ne_zero_of_mvpoly_card_lem hG (hM g'' hg) W h_step_15380 h_step_7366 aux_sym_4055 aux_sym_5581 (fun q => ⟨hqa q, hqb q⟩) aux_sym_7043 h_step_4304 h_step_29398 f hf hfw ?_
    have e : (fun q => aeval h_step_15380 (aux_sym_4055 q) / aeval h_step_15380 (aux_sym_5581 q)) = algebraMap F S.E ∘ aux_sym_5996 :=
      funext fun q => by rw [Function.comp_apply, aux_sym_8653, aux_sym_8653, map_div₀]
    rw [e, aeval_algebraMap_apply, h0, map_zero]
  have h_step_20538 : ∀ l, aux_sym_5996 (Sum.inr (Sum.inr l)) = z l / z o := fun l =>
    (algebraMap F S.E).injective (by rw [← h_step_10959]; exact h_step_28984 (some l))
  let x' : Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) → F := fun i => aux_sym_5996 (Sum.inl i)
  have h_step_45923 : AuxNs3351 W' x' := by
    intro f hf
    have h := h_step_36323 (rename Sum.inl f) (by
      rw [aeval_rename]
      change aeval (algebraMap C Ω ∘ W') f = 0
      rw [aeval_algebraMap_apply, hf, map_zero])
    rwa [aeval_rename] at h
  have h_step_18467 : G (G^[3] m) ≤ G^[5] m := by
    rw [← Function.iterate_succ_apply' G 3 m]
    exact h_step_25556 4 5 m m (by norm_num) le_rfl
  have h_step_16883 : aeval x' hh ≠ 0 := by
    have h := aux_sym_8036 (rename Sum.inl hh) (G (G^[3] m)) (h_step_18467.trans (h_step_25556 5 6 m m (by norm_num) le_rfl)) (h_step_28942.rename _) (by
      rw [aeval_rename]
      change aeval (algebraMap C Ω ∘ W') hh ≠ 0
      rw [aeval_algebraMap_apply]
      exact fun h => h_step_10539 ((map_eq_zero_iff _ (algebraMap C Ω).injective).1 h))
    rwa [aeval_rename] at h
  let aux_sym_5370 : Option (Fin N) × Fin (S.r + 1) → Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) ⊕ (Fin Γ.a ⊕ Fin (S.r + 1)) :=
    fun q => q.1.elim (Sum.inr (Sum.inr q.2)) fun j => Sum.inl (some (Sum.inr (j, q.2)))
  have h_step_17568 : h_step_19399 = aux_sym_7043 ∘ aux_sym_5370 := by
    funext q
    rcases q with ⟨_ | j, l⟩ <;> rfl
  have h_step_18363 : AuxNs3351 h_step_19399 (aux_sym_5996 ∘ aux_sym_5370) := by
    intro f hf
    have h := h_step_36323 (rename aux_sym_5370 f) (by rw [aeval_rename, ← h_step_17568]; exact hf)
    rwa [aeval_rename] at h
  have h_step_21193 : aeval (aux_sym_5996 ∘ aux_sym_5370) hpS ≠ 0 := by
    have h := aux_sym_8036 (rename aux_sym_5370 hpS) (G (G^[4] m)) (h_step_13364.trans (h_step_25556 5 6 m m (by norm_num) le_rfl)) (h_step_52184.rename _) (by rw [aeval_rename, ← h_step_17568]; exact h_step_50788)
    rwa [aeval_rename] at h
  obtain ⟨aux_sym_4952, h_step_18917, h_step_31346⟩ := aux_lem_15662 S.ω z hΛ h_step_49849 aux_sym_5292 h_step_12408
  have h_step_707 : ∀ v ∉ aux_sym_4952, ∃ j, numberFieldPlaceFinsetDef_3 S.ω.Λ v fun l => x' (some (.inr (j, l))) := by
    intro v aux_sym_6589
    obtain ⟨h_step_51284, h_step_23704⟩ := h_step_18917 v aux_sym_6589
    have e : (fun l => (aux_sym_5996 ∘ aux_sym_5370) (none, l)) = fun l => z l / z o := funext fun l => h_step_20538 l
    obtain ⟨j, hj⟩ := h_step_37212 F (aux_sym_5996 ∘ aux_sym_5370) h_step_18363 h_step_21193 v h_step_51284 (by rw [e]; exact h_step_23704)
    exact ⟨j, hj⟩
  have hbound := h_step_8524 F x' h_step_45923 h_step_16883 aux_sym_4952 h_step_707
  have hsub : ∀ {ι₀ : Type} (e : ι₀ → Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) ⊕ (Fin Γ.a ⊕ Fin (S.r + 1))), AuxNs3351 (aux_sym_7043 ∘ e) (aux_sym_5996 ∘ e) := by
    intro ι₀ e f hf
    have h := h_step_36323 (rename e f) (by rw [aeval_rename]; exact hf)
    rwa [aeval_rename] at h
  let aux_sym_7699 : Fin N × Fin (S.r + 1) → Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) ⊕ (Fin Γ.a ⊕ Fin (S.r + 1)) := fun q => Sum.inl (some (Sum.inr q))
  have h_step_17277 : Γ.a + Fintype.card (Fin N × Fin (S.r + 1)) + 1 ≤ G^[4] m := by
    have aux_sym_4352 : S.r + 1 ≤ G^[2] m := hr1.trans ((hlt m).le.trans (h_step_25556 1 2 m m (by norm_num) le_rfl))
    have h2 : N * (S.r + 1) ≤ G^[3] m := (hsum 2 m N (S.r + 1) h_step_41110 aux_sym_4352).2.1
    have hca := Γ.card
    have ha : Γ.a + 1 ≤ G^[3] m :=
      ((hsum 1 m Γ.a 1 (show Γ.a ≤ G m by omega) (Nat.zero_lt_of_lt (hlt m))).1).trans
        (h_step_25556 2 3 m m (by norm_num) le_rfl)
    have h4 : N * (S.r + 1) + (Γ.a + 1) ≤ G^[4] m := (hsum 3 m _ _ h2 ha).1
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    linarith
  choose h_step_15821 h_step_18495 h_step_51656 h_step_16104 using fun i => mvpoly_poly_ne_zero_of_derivation_lem_3 hT.1 hG (E := S.E) Γ.u hu
    (fun q : Fin N × Fin (S.r + 1) => y q.1 q.2) h_step_17277
    (fun q => ((hy q.1).2.2.2.1 q.2).1.mono h_step_43846) (fun D hD => h_step_16251 D fun j l => hD (j, l)) i
  have h_step_12529 : G (G (G^[4] m)) ≤ G^[6] m := by
    rw [← Function.iterate_succ_apply' G 4 m, ← Function.iterate_succ_apply' G 5 m]
  have root := hT.2.2.2.2.2.2.1
  have h_step_21580 : ∀ i, aux_sym_4157.ht (aux_sym_5996 (Sum.inr (Sum.inl i))) ≤
      G (G (G (G^[4] m))) * (1 + ∑ q, aux_sym_4157.ht (aux_sym_5996 (aux_sym_7699 q))) := by
    intro i
    refine root _ F _ (fun q => aux_sym_5996 (aux_sym_7699 q)) _ (h_step_15821 i) (h_step_18495 i) ?_ ?_
    · obtain ⟨k, hk⟩ := h_step_51656 i
      refine ⟨k, ?_⟩
      have h := aux_sym_8036 (rename aux_sym_7699 ((h_step_15821 i).coeff k)) _ h_step_12529 (((h_step_18495 i).2 k).rename _) (by
        rw [aeval_rename]
        change aeval (algebraMap C Ω ∘ fun q : Fin N × Fin (S.r + 1) => y q.1 q.2) _ ≠ 0
        rw [aeval_algebraMap_apply]
        exact fun h => hk ((map_eq_zero_iff _ (algebraMap C Ω).injective).1 h))
      rwa [aeval_rename] at h
    · have h_step_54887 := eval₂_map (algebraMap C Ω) (fun q : Fin N × Fin (S.r + 1) => y q.1 q.2) (h_step_15821 i) (Γ.u i) (h_step_16104 i)
      have hs := hsub (fun o : Option (Fin N × Fin (S.r + 1)) => o.elim (Sum.inr (Sum.inl i)) aux_sym_7699)
      rw [show aux_sym_7043 ∘ (fun o : Option (Fin N × Fin (S.r + 1)) => o.elim (Sum.inr (Sum.inl i)) aux_sym_7699) =
          fun o => o.elim (aux_sym_7043 (Sum.inr (Sum.inl i))) (aux_sym_7043 ∘ aux_sym_7699) from funext fun o => by cases o <;> rfl,
        show aux_sym_5996 ∘ (fun o : Option (Fin N × Fin (S.r + 1)) => o.elim (Sum.inr (Sum.inl i)) aux_sym_7699) =
          fun o => o.elim (aux_sym_5996 (Sum.inr (Sum.inl i))) (aux_sym_5996 ∘ aux_sym_7699) from funext fun o => by cases o <;> rfl] at hs
      exact aeval_eval_eq_zero_of_mvpoly_lem hs (h_step_15821 i) h_step_54887
  let e : Fin (S.r + 1) → S.E := fun l => φ ⟨algebraMap C Ω (η l), h_step_19991 l⟩
  have h_step_31512 : (fun q => φ ⟨aux_sym_7043 q, h_step_3140 q⟩) = algebraMap F S.E ∘ aux_sym_5996 := funext h_step_10959
  have h_step_3232 : (fun q => aeval h_step_15380 (aux_sym_4055 q) / aeval h_step_15380 (aux_sym_5581 q)) = algebraMap F S.E ∘ aux_sym_5996 :=
    funext fun q => by rw [Function.comp_apply, aux_sym_8653, aux_sym_8653, map_div₀]
  have h_step_46597 : ∀ l, aeval aux_sym_5996 (h_step_53225 l).leadingCoeff ≠ 0 := by
    intro l h0
    apply hlead l
    rw [h_step_3232, aeval_algebraMap_apply, h0, map_zero]
  have h_step_54274 : ∀ l, Polynomial.aeval (e l) ((h_step_53225 l).map (aeval aux_sym_5996).toRingHom) = 0 := by
    intro l
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have e1 : (algebraMap F S.E).comp (aeval (R := ℤ) aux_sym_5996).toRingHom =
        (aeval (R := ℤ) fun q => φ ⟨aux_sym_7043 q, h_step_3140 q⟩).toRingHom := by
      rw [h_step_31512]
      refine RingHom.ext fun p => ?_
      show algebraMap F S.E (aeval aux_sym_5996 p) = aeval (algebraMap F S.E ∘ aux_sym_5996) p
      rw [aeval_algebraMap_apply]
    rw [e1]
    exact h_step_13340 l
  obtain ⟨F', hF', h_step_16242, aux_sym_8921⟩ := intermediate_field_number_field_le_of_poly_lem_2 e (fun _ => G (G m)) fun l =>
    ⟨_, fun h0 => h_step_46597 l (by
        have h := Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero (aeval (R := ℤ) aux_sym_5996).toRingHom (h_step_46597 l)
        rw [h0, Polynomial.leadingCoeff_zero] at h
        exact h.symm),
      Polynomial.natDegree_map_le.trans (Polynomial.natDegree_map_le.trans (h_step_359 l).1), h_step_54274 l⟩
  let yQ : Fin (S.r + 1) → F' := fun l => ⟨e l, h_step_16242 l⟩
  have h_step_5636 : ∀ q : MvPolynomial (Fin (S.r + 1)) S.k, aeval η q = 0 → aeval e q = 0 := by
    intro q hq
    have h_step_27604 : aeval (fun l => algebraMap C Ω (η l)) (map (algebraMap S.k S.E) q) = 0 := by
      rw [aeval_map_algebraMap, show (fun l => algebraMap C Ω (η l)) = algebraMap C Ω ∘ η from rfl,
        aeval_algebraMap_apply, hq, map_zero]
    have h := aeval_eq_zero_of_mvpoly_alg_hom_lem_4 A φ (fun l => algebraMap C Ω (η l)) h_step_19991 _ h_step_27604
    rwa [aeval_map_algebraMap] at h
  have h_step_34659 : e o = 1 := by
    have h := h_step_5636 (X o - 1) (by simp [hη.2.1])
    simpa [sub_eq_zero] using h
  obtain ⟨Q, hQ⟩ : ∃ Q : S.G.AuxStruct13 S.E, Q.AuxNs346 e :=
    AuxNs3590.AuxStruct13.aux_sym_4080 (ω := S.ω) S.homogeneous (fun i => h_step_5636 _ (hη.2.2 i))
      ⟨o, hη.1, by rw [h_step_34659]; exact one_ne_zero⟩
  have h_step_34380 : P.AuxNs346 fun l => φ ⟨ξ l, h_step_40153 (some l)⟩ := by
    have e2 : (fun l => φ ⟨ξ l, h_step_40153 (some l)⟩) = x := funext fun l => h_step_28984 (some l)
    rw [e2]
    exact hPx
  obtain ⟨hPQ, h_step_270⟩ := mem_of_mvpoly_alg_hom_lem_7 S h_step_42658 h_step_34479 h_step_30771 (by rw [← hδ]; exact h_step_47954) hstab hσ
    ((h_step_42658.aux_sym_7477 hσ).2 h_step_44027) A φ (fun l => h_step_40153 (some l)) h_step_19991 h_step_34380 hQ
  obtain ⟨hlt', -, -, h_step_23235, -⟩ := aux_lem_6251 G' hJ'.1
  have h_step_28784 : ∀ b, G' b ≤ G'' b := fun b =>
    (h_step_23235 1 (G'^[99] b) b b ((Nat.zero_lt_of_lt (hlt' b)).trans_le (h_step_23235 1 99 b b (by norm_num) le_rfl))
      le_rfl).trans (hJ'.2 b)
  have hto : ∀ i, i ≤ 50 → G^[i] m ≤ G'' g := fun i hi =>
    ((h_step_25556 i 50 m m hi le_rfl).trans h_step_44385).trans (h_step_28784 g)
  have h_step_42554 : ∀ i, i ≤ 10 → G^[i] m ≤ G^[10] m := fun i hi => h_step_25556 i 10 m m hi le_rfl
  haveI := hF'
  let aux_sym_6147 : Fin Γ.a → F := fun i => aux_sym_5996 (Sum.inr (Sum.inl i))
  have h_step_16571 : ∀ l, aux_sym_4157.ht (yQ l) ≤ G (G (G m)) * (1 + ∑ i, aux_sym_4157.ht (aux_sym_6147 i)) := by
    intro l
    have h := root (G (G m)) F' (Fin Γ.a) (fun i => algebraMap F F' (aux_sym_6147 i)) (yQ l) (h_step_48415 l) (h_step_359 l) ?_ ?_
    · simpa only [alg_hom_eq_of_number_field_lem_2] using h
    · refine ⟨(h_step_48415 l).natDegree, ?_⟩
      change aeval (algebraMap F F' ∘ aux_sym_6147) (h_step_48415 l).leadingCoeff ≠ 0
      rw [aeval_algebraMap_apply]
      refine (map_ne_zero _).2 ?_
      have h1 := h_step_46597 l
      rw [Polynomial.leadingCoeff_map_of_injective
        (rename_injective _ (Sum.inr_injective.comp Sum.inl_injective))] at h1
      change aeval aux_sym_5996 (rename (Sum.inr ∘ Sum.inl) (h_step_48415 l).leadingCoeff) ≠ 0 at h1
      rwa [aeval_rename] at h1
    · apply (algebraMap F' S.E).injective
      rw [map_zero, Polynomial.hom_eval₂]
      have aux_sym_7858 : (algebraMap F' S.E).comp (aeval (R := ℤ) fun i => algebraMap F F' (aux_sym_6147 i)).toRingHom =
          (aeval (R := ℤ) fun q => φ ⟨aux_sym_7043 q, h_step_3140 q⟩).toRingHom.comp aux_sym_9758 := by
        refine RingHom.ext fun p => ?_
        show algebraMap F' S.E (aeval (algebraMap F F' ∘ aux_sym_6147) p) =
          aeval (fun q => φ ⟨aux_sym_7043 q, h_step_3140 q⟩) (rename (Sum.inr ∘ Sum.inl) p)
        rw [aeval_rename, aeval_algebraMap_apply, ← IsScalarTower.algebraMap_apply F F' S.E, h_step_31512,
          ← aeval_algebraMap_apply]
        rfl
      rw [aux_sym_7858, ← Polynomial.eval₂_map]
      exact h_step_13340 l
  have h_step_29833 : finrank F F' ≤ G^[3] m := by
    have aux_sym_4352 : S.r + 1 ≤ G^[2] m := hr1.trans ((hlt m).le.trans (h_step_25556 1 2 m m (by norm_num) le_rfl))
    have aux_sym_5406 : (G (G m)) ^ (S.r + 1) ≤ G^[3] m := (hsum 2 m (G^[2] m) (S.r + 1) le_rfl aux_sym_4352).2.2.1
    calc finrank F F' ≤ ∏ _l : Fin (S.r + 1), G (G m) := aux_sym_8921
      _ = (G (G m)) ^ (S.r + 1) := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ G^[3] m := aux_sym_5406
  refine ⟨H, Q, F', hF', yQ, ⟨Ω, inferInstance, inferInstance, inferInstance, inferInstance, δ, o', b, T',
    h_step_22722.2.1, h_step_22722.1.2.1, h_step_22722.2.2.1, fun l => (h_step_22722.2.2.2 l).mono (hto 2 (by norm_num)),
    fun p => by rw [← SetLike.mem_coe, ← h_step_47954]; rfl⟩, hQ, hPQ, h_step_270, ?_, ?_⟩
  · exact h_step_29833.trans (hto 3 (by norm_num))
  set d := finrank ℚ F with h_step_14440
  have hD : (1 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)| := by
    have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
    linarith [Real.log_nonneg h1]
  have hc : 0 ≤ S.ω.aux_sym_2182 z := by
    unfold AuxNs3590.aux_sym_2182
    refine finsum_nonneg fun v => finsum_nonneg fun _ => Real.log_nonneg ?_
    have h0 : Ideal.absNorm v.asIdeal ≠ 0 := by
      rw [Ne, Ideal.absNorm_eq_zero_iff]
      exact v.ne_bot
    exact_mod_cast Nat.one_le_iff_ne_zero.2 h0
  have h_step_43670 : ∀ {L : Type} [Field L] [NumberField L] (t : L), 0 ≤ aux_sym_4157.ht t := fun t =>
    div_nonneg (Height.zero_le_logHeight₁ t) (Nat.cast_nonneg _)
  have h_step_33655 : 0 ≤ ∑ q, aux_sym_4157.ht (aux_sym_5996 (aux_sym_7699 q)) := Finset.sum_nonneg fun _ _ => h_step_43670 _
  have h_step_23455 : 0 ≤ ∑ i, aux_sym_4157.ht (aux_sym_6147 i) := Finset.sum_nonneg fun _ _ => h_step_43670 _
  have hY : (d : ℝ) * ∑ q, aux_sym_4157.ht (aux_sym_5996 (aux_sym_7699 q)) ≤ (G^[10] m : ℝ) * (S.ω.aux_sym_2182 z + d * Real.log aux_sym_5292) +
      (G (G^[10] m + d) : ℝ) * (1 + Real.log |(discr F : ℝ)|) := by
    have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
    have aux_sym_755 : (d : ℝ) * ∑ q, aux_sym_4157.ht (aux_sym_5996 (aux_sym_7699 q)) = ∑ q, Height.logHeight₁ (x' (some (Sum.inr q))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      show (d : ℝ) * (Height.logHeight₁ (aux_sym_5996 (aux_sym_7699 q)) / d) = _
      field_simp
      rfl
    have h_step_19447 : ∑ q, Height.logHeight₁ (x' (some (Sum.inr q))) ≤ ∑ i, Height.logHeight₁ (x' i) := by
      rw [Fintype.sum_option, Fintype.sum_sum_type]
      have h1 := Height.zero_le_logHeight₁ (x' none)
      have h2 : 0 ≤ ∑ a, Height.logHeight₁ (x' (some (Sum.inl a))) :=
        Finset.sum_nonneg fun _ _ => Height.zero_le_logHeight₁ _
      linarith
    have hR1 : 0 ≤ Real.log aux_sym_5292 := Real.log_nonneg (by exact_mod_cast h_step_12408)
    have aux_sym_7114 : (G (G^[3] m) : ℝ) ≤ G^[10] m := by
      exact_mod_cast (show G (G^[3] m) ≤ G^[10] m from
        (Function.iterate_succ_apply' G 3 m).symm.le.trans (h_step_42554 4 (by norm_num)))
    have h_step_46058 : (G (G^[3] m + d) : ℝ) ≤ G (G^[10] m + d) := by
      exact_mod_cast hG.1 (Nat.add_le_add_right (h_step_42554 3 (by norm_num)) d)
    have hcs : 0 ≤ S.ω.aux_sym_2182 z + d * Real.log aux_sym_5292 := by positivity
    have aux_sym_4786 := mul_le_mul_of_nonneg_left h_step_31346 (Nat.cast_nonneg (G (G^[3] m)) : (0 : ℝ) ≤ G (G^[3] m))
    have aux_sym_9572 := mul_le_mul_of_nonneg_right aux_sym_7114 hcs
    have aux_sym_10464 := mul_le_mul_of_nonneg_right h_step_46058 (show (0 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)| by linarith)
    rw [aux_sym_755]
    linarith [h_step_19447, hbound]
  have hU : ∑ i, aux_sym_4157.ht (aux_sym_6147 i) ≤ (Γ.a : ℝ) * (G^[10] m : ℝ) * (1 + ∑ q, aux_sym_4157.ht (aux_sym_5996 (aux_sym_7699 q))) := by
    have h7 : (G (G (G (G^[4] m))) : ℝ) ≤ G^[10] m := by exact_mod_cast (h_step_42554 7 (by norm_num))
    calc ∑ i, aux_sym_4157.ht (aux_sym_6147 i) ≤ ∑ _i : Fin Γ.a, (G^[10] m : ℝ) * (1 + ∑ q, aux_sym_4157.ht (aux_sym_5996 (aux_sym_7699 q))) :=
          Finset.sum_le_sum fun i _ => (h_step_21580 i).trans (mul_le_mul_of_nonneg_right h7 (by linarith))
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hV : ∑ l, aux_sym_4157.ht (yQ l) ≤ ((S.r + 1 : ℕ) : ℝ) * (G^[10] m : ℝ) * (1 + ∑ i, aux_sym_4157.ht (aux_sym_6147 i)) := by
    have h3 : (G (G (G m)) : ℝ) ≤ G^[10] m := by exact_mod_cast (h_step_42554 3 (by norm_num))
    calc ∑ l, aux_sym_4157.ht (yQ l) ≤ ∑ _l : Fin (S.r + 1), (G^[10] m : ℝ) * (1 + ∑ i, aux_sym_4157.ht (aux_sym_6147 i)) :=
          Finset.sum_le_sum fun l _ => (h_step_16571 l).trans (mul_le_mul_of_nonneg_right h3 (by linarith))
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hL : logHeight yQ ≤ (finrank F F' : ℝ) * d * ∑ l, aux_sym_4157.ht (yQ l) := by
    calc logHeight yQ ≤ (finrank ℚ F' : ℝ) * ∑ l, aux_sym_4157.ht (yQ l) := finrank_sum_le_of_number_field_lem_6 yQ
      _ = _ := by rw [← Module.finrank_mul_finrank ℚ F F']; push_cast; ring
  have ha : Γ.a ≤ G^[10] m := (by have := Γ.card; omega : Γ.a ≤ G m).trans (h_step_42554 1 (by norm_num))
  have hn : S.r + 1 ≤ G^[10] m := hr1.trans ((hlt m).le.trans (h_step_42554 1 (by norm_num)))
  have hR' : aux_sym_5292 ≤ G^[10] m := h_step_31068.trans (h_step_13364.trans (h_step_42554 5 (by norm_num)))
  exact le_of_log_lem_21 aux_sym_5952 hJ' h_step_44385 hc hD (h_step_29833.trans (h_step_42554 3 (by norm_num))) ha hn h_step_12408 hR' hY hU hV hL

end AuxNs5908

open AuxNs5908 in
theorem aux_lem_16448 : AuxNs5908 := by
  intro G G' G'' aux_sym_5952 hJ' hT h_step_52494 h_step_39906 h_step_21301 h_step_10666 h_step_33947 h_step_12641 h_step_32104 g k _ _ θ r ι ι' _ ρ hρ ω G₀ aux_sym_2720 aux_sym_446 hsize h_step_25479 K _ _ o ζ
    hgen σ hσ h_step_34880 F E _ _ _ _ _ _ _ _ z P hP h_step_20619
  haveI : Module.Finite k F := Module.Finite.of_restrictScalars_finite ℚ k F
  haveI : IsAlgClosure k E := IsAlgClosure.ofAlgebraic k F E
  exact intermediate_field_number_field_le_of_mvpoly_lem_2 aux_sym_5952 hJ' hT h_step_52494 h_step_39906 h_step_21301 h_step_10666 h_step_33947 h_step_12641 h_step_32104 ⟨k, r, ι, ρ, hρ, ω, G₀, aux_sym_2720, aux_sym_446, E⟩
    ⟨inferInstance, hsize, h_step_25479⟩ K o ζ hgen hσ h_step_34880 F z P hP h_step_20619

end AuxNs3019.AuxNs3294
