module
public import Proofs.Derivation.DerivationMvpolyMatrixMem9
public import Proofs.MvPolynomial.MvpolyIdealLocalizationEq3
public import Proofs.MvPolynomial.MvpolyRingHomAlgHomEq24

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
open MvPolynomial

namespace AuxNs4532

theorem aux_sym_8037 {E L σ : Type} [Field E] [Field L] [Algebra E L] (O : ValuationSubring L)
    (hE : ∀ c, algebraMap E L c ∈ O) (y : σ → L) (hy : ∀ v, y v ∈ O) (P : MvPolynomial σ E) : aeval y P ∈ O := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using hE a
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p v hp => rw [map_mul, aeval_X]; exact mul_mem hp (hy v)

theorem alg_hom_aeval_eq_of_mvpoly_lem_28 {E A : Type} [CommRing E] [CommRing A] [Algebra E A] {m n : ℕ} (c : Fin m → E)
    (y : Fin n → A) (F : MvPolynomial (Fin m ⊕ Fin n) E) :
    aeval y (aeval (Sum.elim (fun s => C (c s)) X) F) = aeval (Sum.elim (fun s => algebraMap E A (c s)) y) F := by
  rw [← AlgHom.comp_apply, comp_aeval]
  congr 2
  funext v
  cases v <;> simp

theorem ne_zero_of_alg_hom_subalgebra_lem {E K₂ L : Type} [Field E] [Field K₂] [Field L] [Algebra E K₂] [Algebra E L]
    {S : Subalgebra E K₂} (ψ : S →ₐ[E] L) (s : S) (hs : (s : K₂)⁻¹ ∈ S) (h0 : (s : K₂) ≠ 0) : ψ s ≠ 0 := by
  intro h
  have h1 : s * ⟨_, hs⟩ = 1 := Subtype.ext (mul_inv_cancel₀ h0)
  have h2 := congrArg ψ h1
  rw [map_mul, h, zero_mul, map_one] at h2
  exact zero_ne_one h2

theorem sum_eq_lem_337 {R' : Type} [CommRing R'] {n p m' : ℕ} (l : Fin n) (h_step_27054 : Fin p → R')
    (coef : Fin p → Fin n → R') (σ : Fin m' → Fin n) (h_step_41407 : Fin m' → R') (aux_sym_1382 : Fin n → R') :
    ∑ l', ((if l' = l then 1 else 0) - ∑ j, h_step_27054 j * coef j l' - ∑ s, if σ s = l' then h_step_41407 s else 0) * aux_sym_1382 l' =
      aux_sym_1382 l - ∑ j, h_step_27054 j * ∑ l', coef j l' * aux_sym_1382 l' - ∑ s, h_step_41407 s * aux_sym_1382 (σ s) := by
  simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    if_true, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm (f := fun l' j => h_step_27054 j * (coef j l' * aux_sym_1382 l'))]
  congr 1
  rw [Finset.sum_comm]
  simp [Finset.sum_ite_eq]

theorem eq_of_derivation_lem_243 {E K₂ L : Type} [Field E] [Field K₂] [Field L] [Algebra E K₂] [Algebra E L]
    {n p m' : ℕ} (S : Subalgebra E K₂) (ψ : S →ₐ[E] L) (w : Fin n → K₂) (hw : ∀ l, w l ∈ S)
    (h_step_27417 : ∀ a : Fin n → S, (∀ D₀ : Derivation E K₂ K₂, ∑ l, (a l : K₂) * D₀ (w l) = 0) →
      ∀ D : Derivation E L L, ∑ l, ψ (a l) * D (ψ ⟨w l, hw l⟩) = 0)
    (l : Fin n) (h_step_27054 : Fin p → S) (coef : Fin p → Fin n → S) (σ : Fin m' → Fin n) (h_step_41407 : Fin m' → S)
    (hK : ∀ D₀ : Derivation E K₂ K₂, D₀ (w l) =
      ∑ j, (h_step_27054 j : K₂) * ∑ l', (coef j l' : K₂) * D₀ (w l') + ∑ s, (h_step_41407 s : K₂) * D₀ (w (σ s)))
    (D : Derivation E L L) :
    D (ψ ⟨w l, hw l⟩) = ∑ j, ψ (h_step_27054 j) * ∑ l', ψ (coef j l') * D (ψ ⟨w l', hw l'⟩) +
      ∑ s, ψ (h_step_41407 s) * D (ψ ⟨w (σ s), hw (σ s)⟩) := by
  classical
  let a' : Fin n → S := fun l' =>
    (if l' = l then 1 else 0) - ∑ j, h_step_27054 j * coef j l' - ∑ s, if σ s = l' then h_step_41407 s else 0
  have h := h_step_27417 a' (fun D₀ => ?_) D
  · have e := sum_eq_lem_337 l (fun j => ψ (h_step_27054 j)) (fun j l' => ψ (coef j l')) σ (fun s => ψ (h_step_41407 s))
      (fun l' => D (ψ ⟨w l', hw l'⟩))
    beta_reduce at e
    simp only [a', map_sub, map_sum, map_mul, apply_ite ψ, map_one, map_zero] at h
    linear_combination h - e
  · have e := sum_eq_lem_337 l (fun j => (h_step_27054 j : K₂)) (fun j l' => (coef j l' : K₂)) σ (fun s => (h_step_41407 s : K₂))
      (fun l' => D₀ (w l'))
    beta_reduce at e
    have hc : ∀ l', (a' l' : K₂) = (if l' = l then 1 else 0) - ∑ j, (h_step_27054 j : K₂) * coef j l' -
        ∑ s, if σ s = l' then (h_step_41407 s : K₂) else 0 := by
      intro l'
      simp [a', apply_ite Subtype.val]
    simp only [hc]
    linear_combination e + hK D₀

end AuxNs4532

theorem aux_lem_21397 : AuxNs4532 := by
  intro h_step_14043 k _ _ r ι ρ hρ ω G aux_sym_2720 E K K₀ _ _ _ _ _ _ _ _ _ _ _ m p e lam h_step_35436 o β hβ h1 h2 h_step_41578 ζ hζ _
  classical
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  obtain ⟨K₂, _, _, _, _, i, β₂, z', o', j₀, m', σ, A, B, h_step_44594, h_step_19524, hB, hℓ, h_step_25479, hinj, aux_sym_8526⟩ :=
    AuxNs4532.aux_lem_9777 hρ G aux_sym_2720 e lam h_step_35436 hβ h1 h2 hζ
  set ζ₂ : Fin (r + 1) → K₂ := fun l => i (ζ l)
  have hζ₂ : ω.auxDef_5983 h_step_41578 ζ₂ := AuxNs4532.of_alg_hom_lem_196 (i.restrictScalars k) hζ
  set t : Fin m' → K₂ := fun s => z' (σ s)
  set ℓ := aeval (Sum.elim ζ₂ β₂) (G.law j₀ o')
  obtain ⟨hb, -, h_step_12829⟩ := AuxNs4532.derivation_mvpoly_ne_zero_lem (E := E) β₂
  obtain ⟨hz, -, h_step_50803⟩ := AuxNs4532.derivation_mvpoly_ne_zero_lem (E := E) z'
  let aux_sym_1281 : Set K₂ := Set.range ζ₂ ∪ Set.range β₂ ∪ Set.range z' ∪
    Set.range (fun x : Fin (r + 1) × Fin p => A x.1 x.2) ∪ Set.range (fun x : Fin (r + 1) × Fin m' => B x.1 x.2) ∪
    Set.range (fun l => (aeval β₂ (hb l))⁻¹) ∪ Set.range (fun l => (aeval z' (hz l))⁻¹) ∪ {ℓ⁻¹}
  let S : Subalgebra E K₂ := Algebra.adjoin E aux_sym_1281
  have h_step_2469 : ∀ x ∈ aux_sym_1281, x ∈ S := fun x hx => Algebra.subset_adjoin hx
  have h_step_24343 : ∀ l, ζ₂ l ∈ S := fun l => h_step_2469 _ (by simp [aux_sym_1281])
  have h_step_13205 : ∀ l, β₂ l ∈ S := fun l => h_step_2469 _ (by simp [aux_sym_1281])
  have h_step_3067 : ∀ l, z' l ∈ S := fun l => h_step_2469 _ (by simp [aux_sym_1281])
  have h_step_109 : ∀ l j, A l j ∈ S := fun l j => h_step_2469 _ (by simp [aux_sym_1281])
  have hBS : ∀ l s, B l s ∈ S := fun l s => h_step_2469 _ (by simp [aux_sym_1281])
  have h_step_23559 : ∀ l, (aeval β₂ (hb l))⁻¹ ∈ S := fun l => h_step_2469 _ (by simp [aux_sym_1281])
  have h_step_46212 : ∀ l, (aeval z' (hz l))⁻¹ ∈ S := fun l => h_step_2469 _ (by simp [aux_sym_1281])
  have h_step_24290 : ℓ⁻¹ ∈ S := h_step_2469 _ (by simp [aux_sym_1281])
  have hfin : aux_sym_1281.Finite :=
    (((((((Set.finite_range _).union (Set.finite_range _)).union (Set.finite_range _)).union
      (Set.finite_range _)).union (Set.finite_range _)).union (Set.finite_range _)).union
      (Set.finite_range _)).union (Set.finite_singleton _)
  haveI : Algebra.FiniteType E S := (Subalgebra.fg_iff_finiteType S).1 ⟨hfin.toFinset, by simp [S]⟩
  let R : Subalgebra E K₂ := (aeval (Sum.elim t ζ₂) : MvPolynomial (Fin m' ⊕ Fin (r + 1)) E →ₐ[E] K₂).range
  have hRS : R ≤ S := by
    rintro _ ⟨F, rfl⟩
    show aeval (Sum.elim t ζ₂) F ∈ S
    induction F using MvPolynomial.induction_on with
    | C a => rw [aeval_C]; exact S.algebraMap_mem a
    | add p q hp hq => rw [map_add]; exact S.add_mem hp hq
    | mul_X p v hp =>
      rw [map_mul, aeval_X]
      refine S.mul_mem hp ?_
      rcases v with s | l
      · exact h_step_3067 (σ s)
      · exact h_step_24343 l
  letI : Algebra R S := (Subalgebra.inclusion hRS).toRingHom.toAlgebra
  haveI : IsScalarTower E R S := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : Algebra.FiniteType R S := Algebra.FiniteType.of_restrictScalars_finiteType E R S
  obtain ⟨f, aux_sym_706, hf⟩ := h_step_14043 R S (Subalgebra.inclusion_injective hRS)
  obtain ⟨F, hF⟩ := f.2
  have hF0 : aeval (Sum.elim t fun l => i (ζ l)) F ≠ 0 := fun h => aux_sym_706 (Subtype.ext (hF.symm.trans h))
  obtain ⟨c, hc⟩ := AuxNs4532.aeval_ne_zero_lem_5 i t ζ F hF0
  refine ⟨aeval (Sum.elim (fun s => C (c s)) X) F, by rwa [AuxNs4532.alg_hom_aeval_eq_of_mvpoly_lem_28], ?_⟩
  intro L _ _ _ _ _ x hx h_step_14307
  rw [AuxNs4532.alg_hom_aeval_eq_of_mvpoly_lem_28] at h_step_14307 ⊢
  obtain ⟨φ, hφ⟩ := AuxNs6160.mvpoly_alg_hom_eq_lem_9 (E := E) (Sum.elim t ζ₂)
    (Sum.elim (fun s => algebraMap E L (c s)) x)
    fun G' hG' => AuxNs4532.alg_hom_aeval_eq_zero_of_mvpoly_lem i t hinj ζ x hx c G' hG'
  have h_step_10959 : ∀ G' : MvPolynomial (Fin m' ⊕ Fin (r + 1)) E,
      φ ((aeval (Sum.elim t ζ₂)).rangeRestrict G') = aeval (Sum.elim (fun s => algebraMap E L (c s)) x) G' := by
    intro G'
    rw [← AlgHom.comp_apply]
    refine DFunLike.congr_fun (MvPolynomial.algHom_ext fun v => ?_) G'
    rw [AlgHom.comp_apply, aeval_X, ← hφ v]
    congr 1
    exact Subtype.ext (by simp)
  have h_step_20863 : f = (aeval (Sum.elim t ζ₂)).rangeRestrict F := Subtype.ext hF.symm
  have h_step_16012 : φ f = aeval (Sum.elim (fun s => algebraMap E L (c s)) x) F := by rw [h_step_20863, h_step_10959]
  obtain ⟨ψ, hψ, h_step_331⟩ := hf L φ.toRingHom (by show φ f ≠ 0; rw [h_step_16012]; exact h_step_14307)
  have h_step_29662 : ∀ y : R, ψ (Subalgebra.inclusion hRS y) = φ y := fun y => RingHom.congr_fun hψ y
  let h_step_24260 : S →ₐ[E] L :=
    { ψ with commutes' := fun a => (congrArg ψ (Subtype.ext rfl)).trans ((h_step_29662 (algebraMap E R a)).trans (φ.commutes a)) }
  let h_step_26214 : Fin (r + 1) → S := fun l => ⟨ζ₂ l, h_step_24343 l⟩
  let h_step_33359 : Fin (r + 1) → S := fun l => ⟨β₂ l, h_step_13205 l⟩
  let h_step_56103 : Fin (r + 1) → S := fun l => ⟨z' l, h_step_3067 l⟩
  have h_step_27250 : ∀ l, h_step_24260 (h_step_26214 l) = x l := by
    intro l
    have h := (h_step_29662 ((aeval (Sum.elim t ζ₂)).rangeRestrict (X (Sum.inr l)))).trans (h_step_10959 _)
    rw [aeval_X, Sum.elim_inr] at h
    exact (congrArg ψ (Subtype.ext (by
      show ζ₂ l = aeval (Sum.elim t ζ₂) (X (Sum.inr l))
      rw [aeval_X]; rfl))).trans h
  have h_step_1804 : ∀ s, h_step_24260 (h_step_56103 (σ s)) = algebraMap E L (c s) := by
    intro s
    have h := (h_step_29662 ((aeval (Sum.elim t ζ₂)).rangeRestrict (X (Sum.inl s)))).trans (h_step_10959 _)
    rw [aeval_X, Sum.elim_inl] at h
    exact (congrArg ψ (Subtype.ext (by
      show z' (σ s) = aeval (Sum.elim t ζ₂) (X (Sum.inl s))
      rw [aeval_X]; rfl))).trans h
  have tr : ∀ {σ' : Type} (u : σ' → S) (P : MvPolynomial σ' k),
      h_step_24260 (aeval u (map (algebraMap k E) P)) = aeval (fun v => h_step_24260 (u v)) P := fun u P => by
    rw [← aeval_map_algebraMap E (fun v => h_step_24260 (u v)) P, AuxNs6160.aeval_eq_of_mvpoly_alg_hom_lem_5]
  have aux_sym_2787 : ∀ {σ' : Type} (u : σ' → S) (P : MvPolynomial σ' k),
      ((aeval u (map (algebraMap k E) P) : S) : K₂) = aeval (fun v => (u v : K₂)) P := fun u P => by
    rw [← aeval_map_algebraMap E (fun v => (u v : K₂)) P]
    exact (AuxNs6160.aeval_eq_of_mvpoly_alg_hom_lem_5 S.val u _).symm
  have h_step_206 : ∀ {h_step_39265 : Fin (r + 1)} (u : Fin (r + 1) → S), ω.auxDef_5983 h_step_39265 (fun l => (u l : K₂)) →
      ω.auxDef_5983 h_step_39265 (fun l => h_step_24260 (u l)) := by
    intro h_step_39265 u hu
    refine ⟨hu.1, ?_, fun j => ?_⟩
    · show h_step_24260 (u h_step_39265) = 1
      rw [show u h_step_39265 = 1 from Subtype.ext hu.2.1, map_one]
    · rw [← tr, show aeval u (map (algebraMap k E) (ρ j)) = 0 from
        Subtype.ext ((aux_sym_2787 u (ρ j)).trans (hu.2.2 j)), map_zero]
  have hxc : ω.auxDef_5983 h_step_41578 x := by
    have h := h_step_206 h_step_26214 hζ₂
    rwa [show (fun l => h_step_24260 (h_step_26214 l)) = x from funext h_step_27250] at h
  have hbc : ω.auxDef_5983 o (fun l => h_step_24260 (h_step_33359 l)) := h_step_206 h_step_33359 h_step_44594
  have h_step_29796 : ω.auxDef_5983 o' (fun l => h_step_24260 (h_step_56103 l)) := h_step_206 h_step_56103 h_step_19524
  have hint : ∀ {h_step_39265 : Fin (r + 1)} {v : Fin (r + 1) → L}, ω.auxDef_5983 h_step_39265 v → InteriorInternal ω.Λ v :=
    fun h => ⟨_, h.1, by rw [h.2.1]; exact one_ne_zero⟩
  obtain ⟨aux_sym_3843, hpx⟩ := AuxNs3590.AuxStruct13.aux_sym_4080 (ω := ω) hρ hxc.2.2 (hint hxc)
  obtain ⟨pb, hpb⟩ := AuxNs3590.AuxStruct13.aux_sym_4080 (ω := ω) hρ hbc.2.2 (hint hbc)
  let uS : Fin (r + 1) ⊕ Fin (r + 1) → S := Sum.elim h_step_26214 h_step_33359
  have h_step_35209 : (fun v => (uS v : K₂)) = Sum.elim ζ₂ β₂ := funext fun v => by cases v <;> rfl
  have h_step_35218 : (fun v => h_step_24260 (uS v)) = Sum.elim x fun l => h_step_24260 (h_step_33359 l) :=
    funext fun v => by cases v <;> simp [uS, h_step_27250]
  let h_step_26872 : Fin (r + 1) → S := fun l => aeval uS (map (algebraMap k E) (G.law j₀ l))
  have h_step_21584 : ∀ l, (h_step_26872 l : K₂) = aeval (Sum.elim ζ₂ β₂) (G.law j₀ l) := fun l => by
    rw [aux_sym_2787, h_step_35209]
  have h_step_20407 : ∀ l, h_step_24260 (h_step_26872 l) = aeval (Sum.elim x fun l => h_step_24260 (h_step_33359 l)) (G.law j₀ l) := fun l => by
    rw [tr, h_step_35218]
  have h_step_25557 : h_step_24260 (h_step_26872 o') ≠ 0 :=
    AuxNs4532.ne_zero_of_alg_hom_subalgebra_lem h_step_24260 (h_step_26872 o') (by rw [h_step_21584]; exact h_step_24290) (by rw [h_step_21584]; exact hℓ)
  have h_step_54055 : ∀ l, h_step_24260 (h_step_56103 l) * h_step_24260 (h_step_26872 o') = h_step_24260 (h_step_26872 l) := fun l => by
    rw [← map_mul]
    congr 1
    apply Subtype.ext
    rw [Subalgebra.coe_mul, h_step_21584, h_step_21584]
    exact h_step_25479 l
  have hsub := G.sound L aux_sym_3843 pb x _ hpx hpb j₀ o' (by rw [← h_step_20407]; exact h_step_25557)
  have hη : ((G.group L).sub aux_sym_3843 pb).AuxNs346 fun l => h_step_24260 (h_step_56103 l) := by
    have h := hsub.smul (inv_ne_zero h_step_25557)
    convert h using 1
    funext l
    show h_step_24260 (h_step_56103 l) = (h_step_24260 (h_step_26872 o'))⁻¹ * aeval (Sum.elim x fun l => h_step_24260 (h_step_33359 l)) (G.law j₀ l)
    rw [← h_step_20407, ← h_step_54055 l, mul_comm (h_step_24260 (h_step_56103 l)), ← mul_assoc, inv_mul_cancel₀ h_step_25557, one_mul]
  have h_step_15495 : ∀ (D : Derivation E L L) a, ω.aux_sym_42 a o' (fun l => h_step_24260 (h_step_56103 l)) D =
      ω.aux_sym_42 a h_step_41578 x D - ω.aux_sym_42 a o (fun l => h_step_24260 (h_step_33359 l)) D :=
    fun D a => G.invariant L aux_sym_3843 pb x _ _ h_step_41578 o o' hpx hpb hη hxc hbc h_step_29796 a (D.restrictScalars k)
  have hbL : ∀ (D : Derivation E L L) j, ∑ a, lam j a • ω.aux_sym_42 a o (fun l => h_step_24260 (h_step_33359 l)) D = 0 := by
    intro D j
    have hs := h_step_12829 S h_step_13205 h_step_23559
      (fun l => ∑ a, lam j a • aeval h_step_33359 (map (algebraMap k E) (ω.c a o l))) (fun D₀ => ?_) L h_step_24260 D
    · rw [AuxNs4532.aeval_sum_eq_lem_8]
      simp only [map_sum, map_smul, tr] at hs
      exact hs
    · have h := hB D₀ j
      rw [AuxNs4532.aeval_sum_eq_lem_8] at h
      simpa [aux_sym_2787, h_step_33359] using h
  have h_step_15859 : ∀ (D : Derivation E L L) l, D (h_step_24260 (h_step_56103 l)) = ∑ j, h_step_24260 ⟨A l j, h_step_109 l j⟩ *
      ∑ a, lam j a • ω.aux_sym_42 a o' (fun l => h_step_24260 (h_step_56103 l)) D + ∑ s, h_step_24260 ⟨B l s, hBS l s⟩ * D (h_step_24260 (h_step_56103 (σ s))) := by
    intro D l
    let h_step_37765 : Fin p → Fin (r + 1) → S := fun j l' =>
      ∑ a, lam j a • aeval h_step_56103 (map (algebraMap k E) (ω.c a o' l'))
    have h := AuxNs4532.eq_of_derivation_lem_243 S h_step_24260 z' h_step_3067 (fun a' ha' D => h_step_50803 S h_step_3067 h_step_46212 a' ha' L h_step_24260 D) l
      (fun j => ⟨A l j, h_step_109 l j⟩) h_step_37765 σ (fun s => ⟨B l s, hBS l s⟩) (fun D₀ => ?_) D
    · simp only [h_step_37765, map_sum, map_smul, tr] at h
      simp only [AuxNs4532.aeval_sum_eq_lem_8]
      exact h
    · rw [aux_sym_8526 D₀ l]
      simp only [h_step_37765, AuxNs4532.aeval_sum_eq_lem_8, AddSubmonoidClass.coe_finset_sum, SetLike.val_smul, aux_sym_2787]
      rfl
  refine ⟨o', fun l => h_step_24260 (h_step_56103 l), h_step_29796, fun O hE h_step_30374 h_step_54392 l => ?_, fun D => ⟨fun j => ?_, fun hD l => ?_⟩⟩
  · refine h_step_331 O (fun y => ?_) ?_ (h_step_56103 l)
    · obtain ⟨G', hG'⟩ := y.2
      have hy : y = (aeval (Sum.elim t ζ₂)).rangeRestrict G' := Subtype.ext hG'.symm
      show φ y ∈ O
      rw [hy, h_step_10959]
      exact AuxNs4532.aux_sym_8037 O hE _ (fun v => by rcases v with s | l'; exacts [hE (c s), h_step_30374 l']) G'
    · show (φ f)⁻¹ ∈ O
      rw [h_step_16012]
      exact h_step_54392
  · simp only [h_step_15495, smul_sub, Finset.sum_sub_distrib, hbL D j, sub_zero]
  · have hθ : ∀ j, ∑ a, lam j a • ω.aux_sym_42 a o' (fun l => h_step_24260 (h_step_56103 l)) D = 0 := fun j => by
      simp only [h_step_15495, smul_sub, Finset.sum_sub_distrib, hbL D j, sub_zero]
      exact hD j
    have aux_sym_9449 : ∀ s, D (h_step_24260 (h_step_56103 (σ s))) = 0 := fun s => by rw [h_step_1804 s]; exact D.map_algebraMap _
    show D (h_step_24260 (h_step_56103 l)) = 0
    rw [h_step_15859 D l]
    simp [hθ, aux_sym_9449]

end AuxNs3019.AuxNs3294
