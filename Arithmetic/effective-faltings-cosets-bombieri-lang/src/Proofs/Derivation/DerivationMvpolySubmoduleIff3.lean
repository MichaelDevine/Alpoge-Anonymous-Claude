module
public import Proofs.Submodule.SubmoduleAlgHomFinsetMem
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyEq45
public import Proofs.IntermediateField.IntermediateFieldMvpolyFinsetNeZero
public import Proofs.Derivation.DerivationMvpolyAlgHomEq5

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
open MvPolynomial

namespace AuxNs4455
open AuxNs5074

theorem submodule_alg_hom_iff_lem_2 {E : Type} [Field E] {g m : ℕ} (e : Fin m → Fin g → E) :
    ∃ (p : ℕ) (lam : Fin p → Fin g → E), ∀ (L : Type) [Field L] [Algebra E L] (t : Fin g → L),
      (∀ i, ∑ a, lam i a • t a = 0) ↔ t ∈ Submodule.span L (Set.range fun j a => algebraMap E L (e j a)) := by
  classical
  obtain ⟨m', e', σ, aux_sym_7719, -, h_step_26873⟩ := IntermediateFieldDerivationNs38.aux_lem_4888 (Submodule.span E (Set.range e))
  refine ⟨g, fun i a => (if a = i then 1 else 0) - ∑ s, if a = σ s then e' s i else 0, fun L _ _ t => ?_⟩
  have aux_sym_4200 : ∀ (t : Fin g → L) (i : Fin g),
      ∑ a, ((if a = i then 1 else 0) - ∑ s, if a = σ s then e' s i else 0) • t a =
        t i - ∑ s, e' s i • t (σ s) := by
    intro t i
    simp only [sub_smul, Finset.sum_smul, ite_smul, one_smul, zero_smul, Finset.sum_sub_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  refine ⟨fun ht => ?_, fun ht => ?_⟩
  · have key : t = ∑ s, t (σ s) • fun a => algebraMap E L (e' s a) := by
      funext i
      have hi := ht i
      rw [aux_sym_4200, sub_eq_zero] at hi
      rw [hi, Finset.sum_apply]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Pi.smul_apply, smul_eq_mul, Algebra.smul_def, mul_comm]
    rw [key]
    exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (aux_mem_lem_1580 (aux_sym_7719 s))
  · intro i
    rw [aux_sym_4200]
    induction ht using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      have hj := congrFun (h_step_26873 (e j) (Submodule.subset_span ⟨j, rfl⟩)) i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hj
      show algebraMap E L (e j i) - ∑ s, e' s i • algebraMap E L (e j (σ s)) = 0
      rw [sub_eq_zero, hj, map_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [map_mul, Algebra.smul_def, mul_comm]
    | zero => simp
    | add x y _ _ hx hy =>
      simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]
      rw [add_sub_add_comm, hx, hy, add_zero]
    | smul c x _ hx =>
      have hc : ∀ s, e' s i • (c • x) (σ s) = c * (e' s i • x (σ s)) := fun s => by
        rw [Pi.smul_apply, smul_eq_mul, mul_smul_comm]
      simp only [hc, ← Finset.mul_sum]
      rw [Pi.smul_apply, smul_eq_mul, ← mul_sub, hx, mul_zero]

theorem finset_mem_of_mvpoly_lem_5 (hIS : AuxNs5615) {k : Type} [Field k] {r : ℕ} {ι : Type}
    {ρ : ι → MvPolynomial (Fin (r + 1)) k} (hρ : AuxNs70 ρ) (ω : AuxNs3590 ρ) (G : ω.AuxNs4382)
    (E : Type) [Field E] [Algebra k E] (Γ : AddSubgroup (G.AuxStruct13 E)) (hΓ : Γ.FG) :
    ∃ T : Finset E, ∀ O : ValuationSubring E, (∀ t ∈ T, t ∈ O) →
      ∀ γ ∈ Γ, ∀ x, AuxNs3590.AuxStruct13.AuxNs346 γ x → AuxNs5239 ω.Λ O x := by
  classical
  obtain ⟨T₀, hT₀⟩ := hIS k r ι ρ hρ ω G
  obtain ⟨S, hS⟩ := hΓ
  have hch : ∀ P : G.AuxStruct13 E, ∃ (o : Fin (r + 1)) (x : Fin (r + 1) → E), ω.auxDef_5983 o x ∧ AuxNs3590.AuxStruct13.AuxNs346 P x :=
    fun P => AuxNs3590.AuxStruct13.aux_exists_lem_557 hρ (P : ω.AuxStruct13 E)
  choose aux_sym_1860 aux_sym_10735 hxc using hch
  refine ⟨T₀.image (algebraMap k E) ∪ S.biUnion fun P => Finset.univ.image (aux_sym_10735 P), fun O hO γ hγ x hx => ?_⟩
  obtain ⟨H, hH⟩ := hT₀ E O fun t ht => hO _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ ht))
  have hle : Γ ≤ H := by
    rw [← hS, AddSubgroup.closure_le]
    intro P hP
    refine (hH P (aux_sym_10735 P) (hxc P).2).2 ⟨aux_sym_1860 P, (hxc P).1.1, by rw [(hxc P).1.2.1]; exact one_ne_zero, fun l => ?_⟩
    rw [(hxc P).1.2.1, div_one]
    exact hO _ (Finset.mem_union_right _
      (Finset.mem_biUnion.2 ⟨P, hP, Finset.mem_image_of_mem _ (Finset.mem_univ l)⟩))
  exact (hH γ x hx).1 (hle hγ)

end AuxNs4455

open AuxNs1822 AuxNs5074 AuxNs4455

theorem aux_lem_20635 : AuxNs4455 := by
  intro hCK h_step_8570 hSI hIS hFG h_step_22190 k _ _ r ι ρ hρ ω G hSp h_step_8071 _ E K _ _ _ _ _ _ _ o ξ h hξ Γ hΓ hd
  classical
  haveI : IsAlgClosed E := IsAlgClosure.isAlgClosed k
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  obtain ⟨⟨m, e, he⟩, C, hN, h_step_20122⟩ := hCK k r ι ρ hρ ω hSp h_step_8071 E K o ξ h hξ
  have hN' : ∀ D : Derivation E K K, AuxNs2099 (derivationLinearMapFinsetDef_2 (E := E) ω o ξ) D ↔ ∀ f ∈ C, D f = 0 := hN
  have aux_sym_7719 : ∀ t, (∃ D, AuxNs2099 (derivationLinearMapFinsetDef_2 (E := E) ω o ξ) D ∧ derivationLinearMapFinsetDef_2 ω o ξ D = t) ↔
      t ∈ Submodule.span K (Set.range fun j a => algebraMap E K (e j a)) := he
  obtain ⟨p, lam, aux_sym_6910⟩ := submodule_alg_hom_iff_lem_2 e
  have h_step_51435 : ∀ t : Fin ω.g → K, (∀ i, ∑ a, lam i a • t a = 0) →
      ∃ D, AuxNs2099 (derivationLinearMapFinsetDef_2 (E := E) ω o ξ) D ∧ derivationLinearMapFinsetDef_2 ω o ξ D = t :=
    fun t ht => (aux_sym_7719 t).2 ((aux_sym_6910 K t).1 ht)
  by_cases aux_sym_3246 : ∀ D' : Derivation E C C, D' = 0
  · have h_step_12634 : ∀ D : Derivation E K K, AuxNs2099 (derivationLinearMapFinsetDef_2 (E := E) ω o ξ) D := fun D => (hN' D).2 fun f hf => by
      obtain ⟨c, hc⟩ := alg_hom_eq_lem_324 (C := C)
        (IntermediateFieldDerivationNs38.of_derivation_lem_247 (K := C) (x := ⟨f, hf⟩) fun D' => by rw [aux_sym_3246 D']; rfl)
      have hfc : f = algebraMap E K c := by
        rw [IsScalarTower.algebraMap_apply E C K, hc]
        rfl
      rw [hfc, D.map_algebraMap]
    refine ⟨m, e, fun t => ?_⟩
    rw [← aux_sym_7719 t]
    exact ⟨fun ⟨D, _, hD⟩ => ⟨D, h_step_12634 D, hD⟩, fun ⟨D, _, hD⟩ => ⟨D, trivial, hD⟩⟩
  · push_neg at aux_sym_3246
    obtain ⟨D', hD'⟩ := aux_sym_3246
    have hmax : ∀ f : K, (∀ v : Derivation C K K, v f = 0) → f ∈ (algebraMap C K).range := by
      intro f hf
      refine ⟨⟨f, h_step_20122 f fun D hD => ?_⟩, rfl⟩
      obtain ⟨v, aux_sym_6589⟩ := IntermediateFieldDerivationNs38.aux_lem_5192 (C := C) D fun c => (hN' D).1 hD _ c.2
      rw [← aux_sym_6589]
      exact hf v
    have h_step_35436 : ∀ (v : Derivation C K K) i, ∑ a, lam i a • ω.aux_sym_42 a o ξ v = 0 := by
      intro v i
      have h_step_54789 : AuxNs2099 (derivationLinearMapFinsetDef_2 (E := E) ω o ξ) (v.restrictScalars E) :=
        (hN' _).2 fun f hf => v.map_algebraMap ⟨f, hf⟩
      exact (aux_sym_6910 K _).2 ((aux_sym_7719 _).1 ⟨_, h_step_54789, rfl⟩) i
    have h_step_2499 : ∀ t : Fin ω.g → E, (∀ i, ∑ a, lam i a * t a = 0) → t ∈ Submodule.span E (Set.range e) := by
      intro t ht
      have h1 := (aux_sym_6910 E t).1 fun i => by simpa [smul_eq_mul] using ht i
      simpa using h1
    have aux_sym_398 : ∀ j, ∃ v : Derivation C K K, ∀ a, ω.aux_sym_42 a o ξ v = algebraMap E K (e j a) := by
      intro j
      obtain ⟨D, hD, h_step_41706⟩ := (aux_sym_7719 _).2 (Submodule.subset_span ⟨j, rfl⟩)
      obtain ⟨v, aux_sym_6589⟩ := IntermediateFieldDerivationNs38.aux_lem_5192 (C := C) D fun c => (hN' D).1 hD _ c.2
      refine ⟨v, fun a => ?_⟩
      rw [show (⇑v : K → K) = ⇑D from funext aux_sym_6589]
      exact (eq_of_derivation_lem_365 ω o ξ D a).symm.trans (congrFun h_step_41706 a)
    obtain ⟨N, n, o', y, hy, hcov⟩ := h_step_8570 k r ι ρ hρ ω G hSp h_step_8071 E C K o ξ h hξ hmax m p e lam h_step_2499 h_step_35436 aux_sym_398
    obtain ⟨j₀, -⟩ := hcov ⊤ (fun _ => ValuationSubring.mem_top _)
      ⟨o, h.1, by rw [h.2.1]; exact one_ne_zero, fun _ => ValuationSubring.mem_top _⟩
    haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap E K).injective
    set w : Derivation E C C → Fin p → C :=
      fun D i => (n j₀ : C)⁻¹ * ∑ a, lam i a • ω.aux_sym_42 a (o' j₀) (y j₀) D
    have hrel : ∀ (D : Derivation E K K) (D' : Derivation E C C),
        (∀ f, D (algebraMap C K f) = algebraMap C K (D' f)) →
        ∀ i, algebraMap C K (w D' i) = 1 • ∑ a, lam i a • ω.aux_sym_42 a o ξ D := by
      intro D D' hD i
      have h1 := (hy j₀).2.2 D D' hD i
      have aux_sym_1930 : (n j₀ : K) ≠ 0 := Nat.cast_ne_zero.2 (hy j₀).1.ne'
      show algebraMap C K ((n j₀ : C)⁻¹ * ∑ a, lam i a • ω.aux_sym_42 a (o' j₀) (y j₀) D') = _
      rw [map_mul, map_inv₀, map_natCast, h1, one_smul, nsmul_eq_mul, inv_mul_cancel_left₀ aux_sym_1930]
    have h_step_28796 : ∀ j (D' : Derivation E C C) i,
        ∑ a, lam i a • ω.aux_sym_42 a (o' j) (y j) D' = n j • w D' i := by
      intro j D' i
      apply (algebraMap C K).injective
      obtain ⟨D, hD⟩ := IntermediateFieldDerivationNs38.derivation_alg_hom_eq_lem_13 (K := K) D'
      rw [(hy j).2.2 D D' hD i, map_nsmul, hrel D D' hD i, one_smul]
    obtain ⟨F, h_step_55963, h_step_51716⟩ := hFG k r ι ρ hρ ω G E Γ hΓ
    obtain ⟨F', h_step_38775, -, h_step_1991⟩ := aux_lem_8981 ξ hξ (fun j l => algebraMap C K (y j l)) F h_step_55963
    obtain ⟨T₁, hT₁⟩ := finset_mem_of_mvpoly_lem_5 hIS hρ ω G E Γ hΓ
    obtain ⟨T₂, hT₂⟩ := hSI r N ω.Λ E K (aux_sym_9001 ξ fun j l => algebraMap C K (y j l)) fun O hO hint => hcov O hO hint
    obtain ⟨q, hq, h_step_50983⟩ := h_step_22190 k r ι ρ hρ ω E C N p n o' (fun i => y i.1 i.2) lam w
      (fun j => ⟨(hy j).1, (hy j).2.1, h_step_28796 j⟩) ⟨D', hD'⟩
      (fun _ h0 => eq_zero_of_intermediate_field_derivation_lem_2 (w' := w) hN' h_step_51435 one_pos hrel hSp h hξ h0)
      (fun _ hs => eq_zero_of_intermediate_field_derivation_lem_11 (w' := w) hN' h_step_51435 one_pos hrel hSp h_step_8071 h hξ hs) F' h_step_38775 (T₁ ∪ T₂)
    have h_step_55918 : ∀ q₁ : MvPolynomial (Fin N × Fin (r + 1)) E,
        aeval (aux_sym_9001 ξ fun j l => algebraMap C K (y j l)) (rename (fun i => (some i.1, i.2)) q₁) =
          algebraMap C K (aeval (fun i => y i.1 i.2) q₁) := by
      intro q₁
      rw [aeval_rename, ← aeval_algebraMap_apply]
      rfl
    obtain ⟨q₀, hq₀, hx₀⟩ := h_step_1991 (rename (fun i => (some i.1, i.2)) q) (by
      rw [h_step_55918]
      exact (map_ne_zero _).2 hq)
    obtain ⟨γ, hγ, x, hx, hxq, h_step_23867⟩ := hd q₀ hq₀
    have hxo : x o = 1 := by
      have h1 := h_step_23867 (X o - 1) (by simp [h.2.1])
      simpa [sub_eq_zero] using h1
    obtain ⟨x', h_step_14787, h_step_50451, h_step_6482, h_step_32467, h_step_47683⟩ := hx₀ x (fun l => h_step_51716 γ hγ x o hx hxo l) hxq h_step_23867
    obtain ⟨O, h_step_50906, hnot⟩ := h_step_50983 (fun i => x' (some i.1, i.2)) (fun i => h_step_50451 _)
      (fun q₁ hq₁ => by
        have h1 := h_step_6482 (rename (fun i => (some i.1, i.2)) q₁) (by rw [h_step_55918, hq₁, map_zero])
        rw [aeval_rename] at h1
        exact h1)
      (by
        rw [aeval_rename] at h_step_47683
        exact h_step_47683)
    have hint : AuxNs5239 ω.Λ O x := hT₁ O (fun t ht => h_step_50906 t (Finset.mem_union_left _ ht)) γ hγ x hx
    have hint' : AuxNs5239 ω.Λ O fun l => x' (none, l) := by
      have h1 : (fun l => x' (none, l)) = x := funext h_step_14787
      rw [h1]
      exact hint
    obtain ⟨j, hj⟩ := hT₂ x' h_step_6482 h_step_32467 O (fun t ht => h_step_50906 t (Finset.mem_union_right _ ht)) hint'
    exact (hnot j hj).elim

end AuxNs3019.AuxNs3294
