module
public import Proofs.Derivation.DerivationMvpolySubmodule10
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyEq30
public import Proofs.Galois.GaloisIntermediateFieldMvpolyNeZero
public import Proofs.Derivation.DerivationMvpolySubmoduleIff3

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
open MvPolynomial

open AuxNs1822 AuxNs5074 AuxNs4455 AuxNs3120 in
theorem aux_lem_22629 : AuxNs3120 := by
  intro hCK h_step_8570 hSI h_step_22190 _ S K _ _ _ _ P hP S₀ h_step_11691 aux_sym_2075 F hF T A hA hx
  classical
  obtain ⟨o, ξ, h, h_step_39708, hξ⟩ := id hP
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap S.E K).injective
  have h_step_48668 : ∀ (D : Derivation S.E K K) a, S.derivationDef_128 D P a = S.ω.aux_sym_42 a o ξ D := fun D a =>
    S.G.aux_lem_11449 S.homogeneous a (D.restrictScalars S.k) h_step_39708 h
  obtain ⟨⟨m, e, he⟩, C, hN, h_step_20122⟩ := hCK S.k S.r S.ι S.ρ S.homogeneous S.ω S.spanning S.closed S.E K o ξ h hξ
  have hN' : ∀ D : Derivation S.E K K, AuxNs2099 (derivationLinearMapFinsetDef_2 (E := S.E) S.ω o ξ) D ↔ ∀ f ∈ C, D f = 0 := hN
  have aux_sym_7719 : ∀ t, (∃ D, AuxNs2099 (derivationLinearMapFinsetDef_2 (E := S.E) S.ω o ξ) D ∧ derivationLinearMapFinsetDef_2 S.ω o ξ D = t) ↔
      t ∈ Submodule.span K (Set.range fun j a => algebraMap S.E K (e j a)) := he
  intro lam aux_sym_6910 D
  have h_step_54970 : ∀ j, ∑ a, lam a * e j a = 0 := fun j => by
    obtain ⟨D₀, -, h_step_19176⟩ := (aux_sym_7719 _).2 (Submodule.subset_span ⟨j, rfl⟩)
    exact aux_sym_6910 (e j) ⟨D₀, funext fun a => (h_step_48668 D₀ a).trans (congrFun h_step_19176 a)⟩
  have h_step_26873 : ∀ t ∈ Submodule.span K (Set.range fun j a => algebraMap S.E K (e j a)),
      ∑ a, lam a • t a = 0 := by
    intro t ht
    induction ht using Submodule.span_induction with
    | mem t ht =>
      obtain ⟨j, rfl⟩ := ht
      have h1 := congrArg (algebraMap S.E K) (h_step_54970 j)
      simpa only [map_sum, map_mul, map_zero, Algebra.smul_def] using h1
    | zero => simp
    | add t t' _ _ ht ht' => simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib, ht, ht', add_zero]
    | smul c t _ ht =>
      have h1 : ∑ a, lam a • (c • t) a = c * ∑ a, lam a • t a := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [Pi.smul_apply, smul_eq_mul, Algebra.smul_def]
        ring
      rw [h1, ht, mul_zero]
  suffices hst : AuxNs2099 (derivationLinearMapFinsetDef_2 (E := S.E) S.ω o ξ) D by
    have h1 := h_step_26873 _ ((aux_sym_7719 _).1 ⟨D, hst, rfl⟩)
    simpa only [eq_of_derivation_lem_365, h_step_48668] using h1
  by_contra h_step_35025
  have aux_sym_3246 : ∃ D' : Derivation S.E C C, D' ≠ 0 := by
    by_contra aux_sym_3246
    push_neg at aux_sym_3246
    refine h_step_35025 ((hN' D).2 fun f hf => ?_)
    obtain ⟨c, hc⟩ := alg_hom_eq_lem_324 (C := C)
      (IntermediateFieldDerivationNs38.of_derivation_lem_247 (K := C) (x := ⟨f, hf⟩) fun D' => by rw [aux_sym_3246 D']; rfl)
    have hfc : f = algebraMap S.E K c := by
      rw [IsScalarTower.algebraMap_apply S.E C K, hc]
      rfl
    rw [hfc, D.map_algebraMap]
  obtain ⟨D', hD'⟩ := aux_sym_3246
  have hmax : ∀ f : K, (∀ v : Derivation C K K, v f = 0) → f ∈ (algebraMap C K).range := by
    intro f hf
    refine ⟨⟨f, h_step_20122 f fun D hD => ?_⟩, rfl⟩
    obtain ⟨v, aux_sym_6589⟩ := IntermediateFieldDerivationNs38.aux_lem_5192 (C := C) D fun c => (hN' D).1 hD _ c.2
    rw [← aux_sym_6589]
    exact hf v
  obtain ⟨aux_sym_10535, h_step_25084, h_step_7183⟩ := submodule_alg_hom_iff_lem_2 e
  have h_step_51435 : ∀ t : Fin S.ω.g → K, (∀ i, ∑ a, h_step_25084 i a • t a = 0) →
      ∃ D, AuxNs2099 (derivationLinearMapFinsetDef_2 (E := S.E) S.ω o ξ) D ∧ derivationLinearMapFinsetDef_2 S.ω o ξ D = t :=
    fun t ht => (aux_sym_7719 t).2 ((h_step_7183 K t).1 ht)
  have h_step_35436 : ∀ (v : Derivation C K K) i, ∑ a, h_step_25084 i a • S.ω.aux_sym_42 a o ξ v = 0 := by
    intro v i
    have h_step_54789 : AuxNs2099 (derivationLinearMapFinsetDef_2 (E := S.E) S.ω o ξ) (v.restrictScalars S.E) :=
      (hN' _).2 fun f hf => v.map_algebraMap ⟨f, hf⟩
    exact (h_step_7183 K _).2 ((aux_sym_7719 _).1 ⟨_, h_step_54789, rfl⟩) i
  have h_step_2499 : ∀ t : Fin S.ω.g → S.E, (∀ i, ∑ a, h_step_25084 i a * t a = 0) → t ∈ Submodule.span S.E (Set.range e) := by
    intro t ht
    have h1 := (h_step_7183 S.E t).1 fun i => by simpa [smul_eq_mul] using ht i
    simpa using h1
  have aux_sym_398 : ∀ j, ∃ v : Derivation C K K, ∀ a, S.ω.aux_sym_42 a o ξ v = algebraMap S.E K (e j a) := by
    intro j
    obtain ⟨D, hD, h_step_41706⟩ := (aux_sym_7719 _).2 (Submodule.subset_span ⟨j, rfl⟩)
    obtain ⟨v, aux_sym_6589⟩ := IntermediateFieldDerivationNs38.aux_lem_5192 (C := C) D fun c => (hN' D).1 hD _ c.2
    refine ⟨v, fun a => ?_⟩
    rw [show (⇑v : K → K) = ⇑D from funext aux_sym_6589]
    exact (eq_of_derivation_lem_365 S.ω o ξ D a).symm.trans (congrFun h_step_41706 a)
  obtain ⟨N, n, o', y, hy, hcov⟩ := h_step_8570 S.k S.r S.ι S.ρ S.homogeneous S.ω S.G S.spanning S.closed S.E C K o ξ h hξ
    hmax m aux_sym_10535 e h_step_25084 h_step_2499 h_step_35436 aux_sym_398
  obtain ⟨j₀, -⟩ := hcov ⊤ (fun _ => ValuationSubring.mem_top _)
    ⟨o, h.1, by rw [h.2.1]; exact one_ne_zero, fun _ => ValuationSubring.mem_top _⟩
  set w : Derivation S.E C C → Fin aux_sym_10535 → C :=
    fun D i => (n j₀ : C)⁻¹ * ∑ a, h_step_25084 i a • S.ω.aux_sym_42 a (o' j₀) (y j₀) D
  have hrel : ∀ (D : Derivation S.E K K) (D' : Derivation S.E C C),
      (∀ f, D (algebraMap C K f) = algebraMap C K (D' f)) →
      ∀ i, algebraMap C K (w D' i) = 1 • ∑ a, h_step_25084 i a • S.ω.aux_sym_42 a o ξ D := by
    intro D D' hD i
    have h1 := (hy j₀).2.2 D D' hD i
    have aux_sym_1930 : (n j₀ : K) ≠ 0 := Nat.cast_ne_zero.2 (hy j₀).1.ne'
    show algebraMap C K ((n j₀ : C)⁻¹ * ∑ a, h_step_25084 i a • S.ω.aux_sym_42 a (o' j₀) (y j₀) D') = _
    rw [map_mul, map_inv₀, map_natCast, h1, one_smul, nsmul_eq_mul, inv_mul_cancel_left₀ aux_sym_1930]
  have h_step_28796 : ∀ j (D' : Derivation S.E C C) i,
      ∑ a, h_step_25084 i a • S.ω.aux_sym_42 a (o' j) (y j) D' = n j • w D' i := by
    intro j D' i
    apply (algebraMap C K).injective
    obtain ⟨D, hD⟩ := IntermediateFieldDerivationNs38.derivation_alg_hom_eq_lem_13 (K := K) D'
    rw [(hy j).2.2 D D' hD i, map_nsmul, hrel D D' hD i, one_smul]
  have hY : ∀ s ∈ S₀, ∃ τ : K →ₐ[S.E] K, S.G.map S.homogeneous (τ.restrictScalars S.k) P = P + S.const K s ∧
      ∀ j l, τ (algebraMap C K (y j l)) = algebraMap C K (y j l) := by
    intro s hs
    obtain ⟨τ, hτ⟩ := AuxNs1802.AuxNs48.aux_lem_14754 S hP
    exact ⟨(τ (.ofAdd ⟨s, h_step_11691 hs⟩) : K →ₐ[S.E] K), hτ _, fun j l =>
      eq_of_intermediate_field_derivation_lem_2 S hP h_step_11691 aux_sym_2075 h h_step_39708 C hN hs _ (hτ _) _ (y j l).2⟩
  obtain ⟨F', h_step_38775, h_step_1991⟩ :=
    galois_intermediate_field_ne_zero_of_alg_hom_lem S h_step_39708 h.2.1 hξ (fun j l => algebraMap C K (y j l)) hY F hF
  obtain ⟨T₂, hT₂⟩ := hSI S.r N S.ω.Λ S.E K (aux_sym_9001 ξ fun j l => algebraMap C K (y j l)) fun O hO hint =>
    hcov O hO hint
  obtain ⟨q, hq, h_step_50983⟩ := h_step_22190 S.k S.r S.ι S.ρ S.homogeneous S.ω S.E C N aux_sym_10535 n o' (fun i => y i.1 i.2) h_step_25084 w
    (fun j => ⟨(hy j).1, (hy j).2.1, h_step_28796 j⟩) ⟨D', hD'⟩
    (fun _ h0 => eq_zero_of_intermediate_field_derivation_lem_2 (w' := w) hN' h_step_51435 one_pos hrel S.spanning h hξ h0)
    (fun _ hs => eq_zero_of_intermediate_field_derivation_lem_11 (w' := w) hN' h_step_51435 one_pos hrel S.spanning S.closed h hξ hs) F' h_step_38775
    (T ∪ T₂)
  have h_step_55918 : ∀ q₁ : MvPolynomial (Fin N × Fin (S.r + 1)) S.E,
      aeval (aux_sym_9001 ξ fun j l => algebraMap C K (y j l)) (rename (fun i => (some i.1, i.2)) q₁) =
        algebraMap C K (aeval (fun i => y i.1 i.2) q₁) := by
    intro q₁
    rw [aeval_rename, ← aeval_algebraMap_apply]
    rfl
  obtain ⟨q₀, hq₀, hx₀⟩ := h_step_1991 (rename (fun i => (some i.1, i.2)) q) (by
    rw [h_step_55918]
    exact (map_ne_zero _).2 hq)
  obtain ⟨p, h_step_47421, x, hpx, hxo, hxq⟩ : ∃ p ∈ A, ∃ x, p.AuxNs346 x ∧ x o = 1 ∧ eval x q₀ ≠ 0 := by
    by_contra hno
    push_neg at hno
    exact hq₀ (AuxNs855.aeval_eq_zero_of_mvpoly_lem_28 S hA.2 h_step_39708 h.2.1 q₀ fun p hp x hx hxo => by
      exact hno p hp x hx hxo)
  have h_step_23867 : ∀ q' : MvPolynomial (Fin (S.r + 1)) S.E, aeval ξ q' = 0 → eval x q' = 0 := fun q' hq' => by
    have h1 := (AuxNs3590.AuxStruct13.mvpoly_aeval_iff_lem_9 h_step_39708 hpx h.2.1 hxo).1 (hA.1 h_step_47421) q' hq'
    exact h1
  obtain ⟨x', h_step_14787, h_step_50451, h_step_6482, h_step_32467, h_step_47683⟩ := hx₀ p x hpx hxo h_step_23867
    (fun σ hσ => by simpa only [one_smul] using (hx p h_step_47421).1 σ hσ) hxq
  obtain ⟨O, h_step_50906, hnot⟩ := h_step_50983 (fun i => x' (some i.1, i.2)) (fun i => h_step_50451 _ _)
    (fun q₁ hq₁ => by
      have h1 := h_step_6482 (rename (fun i => (some i.1, i.2)) q₁) (by rw [h_step_55918, hq₁, map_zero])
      rw [aeval_rename] at h1
      exact h1)
    (by
      rw [aeval_rename] at h_step_47683
      exact h_step_47683)
  have hint : AuxNs5239 S.ω.Λ O x := (S.aux_iff_lem_1041 O hpx).1 (by
    simpa only [one_smul] using (hx p h_step_47421).2 O fun t ht => h_step_50906 t (Finset.mem_union_left _ ht))
  have hint' : AuxNs5239 S.ω.Λ O fun l => x' (none, l) := by
    have h1 : (fun l => x' (none, l)) = x := funext h_step_14787
    rw [h1]
    exact hint
  obtain ⟨j, hj⟩ := hT₂ x' h_step_6482 h_step_32467 O (fun t ht => h_step_50906 t (Finset.mem_union_right _ ht)) hint'
  exact hnot j hj

end AuxNs3019.AuxNs3294
