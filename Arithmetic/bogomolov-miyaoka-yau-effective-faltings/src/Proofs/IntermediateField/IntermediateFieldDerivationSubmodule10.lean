module
public import Proofs.Galois.GaloisIntermediateFieldNumberField24
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly70
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation47

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs2694
open aux_sym_5167.V.aux_sym_7037

section Conj
variable {S : AuxNs1802} {Ω : Type} [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω]

private def derivationRingHomAlgHomDef_3 (σ : Ω ≃ₐ[S.E] Ω) (D : Derivation S.E Ω Ω) : Derivation S.E Ω Ω where
  toFun x := σ (D (σ.symm x))
  map_add' x y := by simp only [map_add]
  map_smul' c x := by simp only [map_smul, Derivation.map_smul, RingHom.id_apply]
  map_one_eq_zero' := by simp
  leibniz' x y := by
    show σ (D (σ.symm (x * y))) = x * σ (D (σ.symm y)) + y * σ (D (σ.symm x))
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, AlgEquiv.apply_symm_apply]

private theorem alg_hom_of_derivation_lem_25 (σ : Ω ≃ₐ[S.E] Ω) (D : Derivation S.E Ω Ω) (Q : S.G.AuxStruct13 Ω) (b : Fin S.ω.g) :
    S.derivationDef_128 (derivationRingHomAlgHomDef_3 σ D) (S.G.map S.homogeneous ((σ : Ω →ₐ[S.E] Ω).restrictScalars S.k) Q) b =
      σ (S.derivationDef_128 D Q b) :=
  S.G.aux_lem_3786 S.homogeneous ((σ : Ω →ₐ[S.E] Ω).restrictScalars S.k) b (D.restrictScalars S.k)
    ((derivationRingHomAlgHomDef_3 σ D).restrictScalars S.k) (fun t => by
      show σ (D (σ.symm (σ t))) = σ (D t)
      rw [AlgEquiv.symm_apply_apply]) Q

private theorem eq_of_derivation_lem_697 (D : Derivation S.E Ω Ω) (A B : S.G.AuxStruct13 Ω) :
    S.derivationDef_128 D (A + B) = S.derivationDef_128 D A + S.derivationDef_128 D B := by
  funext a
  simp [AuxNs1802.derivationDef_128, map_add]

end Conj

open AuxNs3388 in
theorem alg_hom_le_of_intermediate_field_finset_lem {G : ℕ → ℕ} (hG : aux_sym_8606 G) (hT : AuxNs210 G) {S : AuxNs1802} {g : ℕ} {θ : S.k}
    (hS : S.AuxNs3915 g θ) {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] {P : S.G.AuxStruct13 Ω} {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → Ω}
    {T : Finset (Fin (S.r + 1))} (hP : S.AuxNs3565 g P o ξ T) (hbasis : IsTranscendenceBasis S.E fun t : T => ξ t)
    {C : IntermediateField S.E Ω} (Γ : S.AuxNs5504 (G g) θ P o ξ C) :
    ∃ (a : ℕ) (w : Fin a → Ω), AlgebraicIndependent ℚ w ∧
      (∀ (σ : Ω ≃ₐ[S.E] Ω) (s : S.G.AuxStruct13 S.E),
        S.G.map S.homogeneous ((σ : Ω →ₐ[S.E] Ω).restrictScalars S.k) P = P + S.const Ω s → ∀ i, σ (w i) = w i) ∧
      ∀ (m : ℕ) (x : C), g ≤ m → aux_sym_9536 m (fun t : T => ξ t) (algebraMap C Ω x) →
        aux_sym_9536 (G^[40] m) w (algebraMap C Ω x) := by
  classical
  obtain ⟨hch, h_step_23195, -, aux_sym_2965⟩ := hP
  obtain ⟨_, h_step_10988, -⟩ := id hS
  have hr : S.r + 1 ≤ g := h_step_10988.2.2.2.1
  have hL : AuxNs32.AuxNs263 G := hT.1
  have : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  have : Algebra.IsAlgebraic ℚ S.E := Algebra.IsAlgebraic.trans ℚ S.k S.E
  have h_step_4604 : IsTranscendenceBasis ℚ (fun t : T => ξ t) := aux_lem_8605 hbasis
  have hy₁ : AlgebraicIndependent ℚ (fun t : T => ξ t) := h_step_4604.1
  have hTcard : Fintype.card T ≤ S.r + 1 := by
    rw [Fintype.card_coe]
    simpa using T.card_le_univ
  have aux_sym_10764 : ∀ {x : ℕ} (k : ℕ), 1 ≤ k → x ≤ g + 1 → x ≤ G^[k] g := fun k hk hx =>
    hx.trans ((hG.aux_le_lem_9459 1 g).trans (hG.aux_sym_3857 hk le_rfl))
  have hgk : ∀ k : ℕ, g ≤ G^[k] g := fun k => hG.aux_sym_582 k g
  let W : Option (Fin (S.r + 1)) → Ω := fun j => j.elim (algebraMap S.k Ω θ) ξ
  let K0 : IntermediateField ℚ Ω := gen W
  have h_step_52575 : algebraMap S.k Ω θ ∈ K0 := IntermediateField.subset_adjoin _ _ ⟨none, rfl⟩
  have h_step_16011 : ∀ l, ξ l ∈ K0 := fun l => IntermediateField.subset_adjoin _ _ ⟨some l, rfl⟩
  have hg3 : 3 ≤ G g := by have := hG.aux_le_lem_2123 g; omega
  obtain ⟨b, hb⟩ := IntermediateFieldDerivationNs38.aux_lem_33423 (K := Ω) hbasis
  have hd : ∀ t l, b t (ξ l) ∈ K0 ∧ aux_sym_9536 (G (G g)) (fun t : T => ξ t) (b t (ξ l)) := by
    intro t l
    refine mem_of_intermediate_field_derivation_lem_14 hL hy₁ (g := G g) (aux_sym_10764 1 le_rfl (by omega)) K0 (fun s => h_step_16011 s)
      ((b t).restrictScalars ℚ) (fun s => ?_) (h_step_16011 l) ((aux_sym_2965 l).mono (hG.aux_sym_117 g).le)
    show b t (ξ s) ∈ K0 ∧ aux_sym_9536 (G g) (fun t : T => ξ t) (b t (ξ s))
    rw [hb t s]
    split_ifs
    · exact ⟨one_mem _, aux_lem_10910 _ hg3 (mul_one 1)⟩
    · exact ⟨zero_mem _, aux_lem_10910 _ hg3 (mul_zero 0)⟩
  let aux_sym_4028 := AuxNs1822.derivationLinearMapFinsetDef_2 (E := S.E) S.ω o ξ
  have h_step_48668 : ∀ D, S.derivationDef_128 D P = aux_sym_4028 D := eq_of_derivation_lem_104 S h_step_23195 hch
  have hV₁ : ∀ (t : T) a, S.derivationDef_128 (b t) P a ∈ K0 ∧
      aux_sym_9536 (G^[2] (G (G g))) (fun t : T => ξ t) (S.derivationDef_128 (b t) P a) := by
    intro t a
    have h := mem_of_intermediate_field_alg_hom_lem_6 hL hG S hS hy₁ (m := G (G g)) (hgk 2) K0 h_step_52575 o ξ
      (fun l => ⟨h_step_16011 l, (aux_sym_2965 l).mono (hgk 2)⟩) (b t) (hd t) a
    rw [h_step_48668]
    exact h
  have h_step_53189 : ∀ D : Derivation S.E Ω Ω, D = ∑ t : T, D (ξ t) • b t := fun D =>
    sum_eq_of_derivation_lem_3 hbasis (fun t => b t) hb D
  have hrange : LinearMap.range aux_sym_4028 = Submodule.span Ω (Set.range fun (t : T) a => S.derivationDef_128 (b t) P a) := by
    apply le_antisymm
    · rintro _ ⟨D, rfl⟩
      rw [h_step_53189 D, map_sum]
      refine Submodule.sum_mem _ fun t _ => ?_
      rw [map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, by funext a; simp only [h_step_48668]⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨t, rfl⟩
      exact ⟨b t, by funext a; simp only [h_step_48668]⟩
  obtain ⟨q, e, h_step_16659, he, hδ, aux_sym_2720⟩ := IntermediateFieldDerivationNs38.aux_lem_4888 (LinearMap.range aux_sym_4028)
  obtain ⟨-, hY⟩ := sum_eq_of_intermediate_field_submodule_lem hL hG hy₁ (m := G^[2] (G (G g))) K0
    (fun (t : T) a => S.derivationDef_128 (b t) P a) (aux_sym_10764 4 (by norm_num) (by omega)) hV₁ e h_step_16659
    (fun s => by rw [← hrange]; exact he s) hδ (fun v aux_sym_6589 => aux_sym_2720 v (by rw [hrange]; exact aux_sym_6589))
  obtain ⟨A, T', -, hcard, hB, halg⟩ :=
    finset_card_eq_lem_24 (fun p : Fin q × Fin S.ω.g => e p.1 p.2) ξ T h_step_4604
  let a := A.card
  let w : Fin a → Ω := fun i => e (A.equivFin.symm i).1.1 (A.equivFin.symm i).1.2
  have hgen : gen w = gen (fun j : A => e j.1.1 j.1.2) := by
    show IntermediateField.adjoin ℚ (Set.range w) = IntermediateField.adjoin ℚ (Set.range fun j : A => e j.1.1 j.1.2)
    congr 1
    exact A.equivFin.symm.surjective.range_comp (fun j : A => e j.1.1 j.1.2)
  have h_step_11964 : AlgebraicIndependent ℚ w :=
    hB.1.comp (Sum.inl ∘ A.equivFin.symm) (Sum.inl_injective.comp A.equivFin.symm.injective)
  have ha : a ≤ Fintype.card T := by
    rw [Fintype.card_coe]
    omega
  have h_step_3772 : ∀ s a', IsAlgebraic (gen w) (e s a') := fun s a' => hgen ▸ halg (s, a')
  have h_step_41040 : ∀ D : Derivation ℚ Ω Ω, (∀ i, D (w i) = 0) → ∀ s a', D (e s a') = 0 := fun D hD s a' =>
    IntermediateFieldDerivationNs38.eq_zero_of_intermediate_field_derivation_lem_14 D (S := Set.range w) (by rintro _ ⟨i, rfl⟩; exact hD i)
      (h_step_3772 s a')
  have h_step_46923 : ∀ D : Derivation ℚ Ω Ω, (∀ i, D (w i) = 0) → ∀ x : C, D (algebraMap C Ω x) = 0 := by
    intro D hD x
    have hE : ∀ c : S.E, D (algebraMap S.E Ω c) = 0 := fun c => IntermediateFieldDerivationNs38.eq_zero_of_derivation_lem_96 D
      (IsAlgebraic.algHom (IsScalarTower.toAlgHom ℚ S.E Ω) (Algebra.IsAlgebraic.isAlgebraic c))
    obtain ⟨D', hD'⟩ := IntermediateFieldDerivationNs38.aux_lem_5192 (E := ℚ) (C := S.E) (K := Ω) D hE
    have hu : ∀ i, D (algebraMap C Ω (Γ.u i)) = 0 := by
      intro i
      rw [← hD']
      refine (Γ.stationary D').1 ((derivation_iff_of_linear_map_sum_lem S h_step_23195 hch e h_step_16659 he hδ aux_sym_2720 D').2 fun s a' => ?_) i
      rw [hD']
      exact h_step_41040 D hD s a'
    exact IntermediateFieldDerivationNs38.eq_zero_of_intermediate_field_derivation_lem_14 D
      (S := Set.range fun i => algebraMap C Ω (Γ.u i)) (by rintro _ ⟨i, rfl⟩; exact hu i) ((Γ.closure _).1 ⟨x, rfl⟩)
  have h_step_46792 : ∀ x : C, IsAlgebraic (Algebra.adjoin ℚ (Set.range w)) (algebraMap C Ω x) := by
    intro x
    have h : IsAlgebraic (gen w) (algebraMap C Ω x) := by
      refine IntermediateFieldDerivationNs38.of_derivation_lem_247 fun D => ?_
      have h_step_37703 : ∀ i, D.restrictScalars ℚ (w i) = 0 := fun i =>
        D.map_algebraMap (⟨w i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩ : gen w)
      exact h_step_46923 (D.restrictScalars ℚ) h_step_37703 x
    rwa [gen, IntermediateField.isAlgebraic_adjoin_iff] at h
  have hinv : ∀ (τ : Ω ≃ₐ[S.E] Ω) (s₀ : S.G.AuxStruct13 S.E),
      S.G.map S.homogeneous ((τ : Ω →ₐ[S.E] Ω).restrictScalars S.k) P = P + S.const Ω s₀ →
        ∀ s a', τ (e s a') = e s a' := by
    intro τ s₀ hτ
    have hmem : ∀ v ∈ LinearMap.range aux_sym_4028, (fun a' => τ (v a')) ∈ LinearMap.range aux_sym_4028 := by
      rintro _ ⟨D, rfl⟩
      refine ⟨derivationRingHomAlgHomDef_3 τ D, funext fun a' => ?_⟩
      rw [← h_step_48668 (derivationRingHomAlgHomDef_3 τ D), ← h_step_48668 D]
      have h1 := alg_hom_of_derivation_lem_25 τ D P a'
      rw [hτ, eq_of_derivation_lem_697, AuxNs1802.IntermediateFieldNumberFieldNs20.eq_zero_of_derivation_lem_93, add_zero] at h1
      exact h1
    intro s a'
    have h_step_5134 : ∀ s', τ (e s (h_step_16659 s')) = if s = s' then 1 else 0 := by
      intro s'
      rw [hδ]
      split_ifs <;> simp
    rw [congrFun (aux_sym_2720 _ (hmem _ (he s))) a']
    simp [Finset.sum_apply, h_step_5134, ite_apply]
  have hsize : ∀ s a' m, g ≤ m → aux_sym_9536 (G^[8] m) (fun t : T => ξ t) (e s a') := by
    intro s a' m hgm
    have h7 : G^[3] (G^[2] (G (G g))) = G^[7] g := rfl
    exact ((hY s a').2).mono (by rw [h7]; exact hG.aux_sym_3857 (by norm_num) hgm)
  refine ⟨a, w, h_step_11964, fun τ s₀ hτ i => hinv τ s₀ hτ _ _, fun m x hgm hx => ?_⟩
  have h_step_38544 := hG.aux_le_lem_9459 8 m
  have hD := (hL.2.2.1 : AuxNs32.auxDef_230 G) { K := Ω, τ := T, y := fun t : T => ξ t, indep := hy₁ } (G^[8] m)
    (Option (Fin a)) (fun o => o.elim (algebraMap C Ω x) w) ⟨by
      show Fintype.card T ≤ G^[8] m
      omega, by
      rw [Fintype.card_option, Fintype.card_fin]
      omega, by
      rintro (_ | i)
      · exact hx.mono (hG.aux_sym_582 8 m)
      · exact hsize _ _ m hgm⟩
    fun h => ((h_step_11964.option_iff_transcendental _).1 h) (h_step_46792 x)
  have h_step_54381 : G (G^[8] m) ≤ G^[40] m := by
    rw [← Function.iterate_succ_apply' G 8 m]
    exact hG.aux_sym_3857 (by norm_num) le_rfl
  exact aux_sym_9536.mono h_step_54381 hD

end AuxNs3019.AuxNs3294.AuxNs2694
