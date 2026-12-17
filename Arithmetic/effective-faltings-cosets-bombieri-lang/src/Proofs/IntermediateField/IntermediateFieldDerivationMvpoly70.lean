module
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyMem14
public import Proofs.IntermediateField.IntermediateFieldMvpolyAlgHom19
public import Proofs.IntermediateField.IntermediateFieldMvpolyMatrixMem2
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly77
public import Proofs.IntermediateField.IntermediateFieldFinsetCard2
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly107
public import Proofs.General.AuxLeLemmas21
public import Proofs.MvPolynomial.MvpolyAlgHomFinsetLe6
public import Proofs.MvPolynomial.MvpolyMatrixDet143

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
open MvPolynomial aux_sym_5167.V.aux_sym_7037

namespace AuxNs3388

section Linear
variable {E : Type} [Field E] {g m : ℕ}

def sumDef_29 (e : Fin m → Fin g → E) (σ : Fin m → Fin g) (i a : Fin g) : E :=
  (if a = i then 1 else 0) - ∑ s, e s i * if a = σ s then 1 else 0

theorem submodule_alg_hom_iff_lem_3 (e : Fin m → Fin g → E) (σ : Fin m → Fin g)
    (hδ : ∀ s s', e s (σ s') = if s = s' then 1 else 0) (M : Type) [Field M] [Algebra E M] (v : Fin g → M) :
    (∀ i, ∑ a, sumDef_29 e σ i a • v a = 0) ↔
      v ∈ Submodule.span M (Set.range fun j a => algebraMap E M (e j a)) := by
  classical
  have aux_sym_6910 : ∀ i, ∑ a, sumDef_29 e σ i a • v a = v i - ∑ s, e s i • v (σ s) := by
    intro i
    simp only [sumDef_29, sub_smul, Finset.sum_sub_distrib, Finset.sum_smul, ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [aux_sym_6910, sub_eq_zero]
  constructor
  · intro h
    have aux_sym_6589 : v = ∑ s, v (σ s) • fun a => algebraMap E M (e s a) := by
      funext a
      rw [h a]
      simp [Finset.sum_apply, Algebra.smul_def, mul_comm]
    rw [aux_sym_6589]
    exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)
  · intro aux_sym_6589
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun M).1 aux_sym_6589
    have hc : ∀ s', (∑ s, c s • fun a => algebraMap E M (e s a)) (σ s') = c s' := by
      intro s'
      simp [Finset.sum_apply, hδ]
    intro a
    simp only [hc]
    simp [Finset.sum_apply, Algebra.smul_def, mul_comm]

end Linear

theorem sum_eq_of_derivation_lem_32 {R A M ι : Type} [CommSemiring R] [CommSemiring A] [Algebra R A] [AddCommMonoid M]
    [Module A M] [Module R M] (t : Finset ι) (f : ι → Derivation R A M) (x : A) :
    (∑ i ∈ t, f i) x = ∑ i ∈ t, f i x := by
  induction t using Finset.cons_induction with
  | empty => simp
  | cons i t hi ih => rw [Finset.sum_cons, Finset.sum_cons, Derivation.add_apply, ih]

theorem intermediate_field_mem_of_alg_hom_option_lem (S : AuxNs1802) {Ω : Type} [Field Ω] [CharZero Ω] [Algebra S.k Ω] [Algebra S.E Ω]
    [IsScalarTower S.k S.E Ω] (θ : S.k) (ξ : Fin (S.r + 1) → Ω) {x : Ω}
    (hx : x ∈ gen fun j : Option (Fin (S.r + 1)) => j.elim (algebraMap S.k Ω θ) ξ) :
    x ∈ IntermediateField.adjoin S.E (Set.range ξ) := by
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  have hle : gen (fun j : Option (Fin (S.r + 1)) => j.elim (algebraMap S.k Ω θ) ξ) ≤
      (IntermediateField.adjoin S.E (Set.range ξ)).restrictScalars ℚ := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨j, rfl⟩
    rcases j with _ | l
    · change algebraMap S.k Ω θ ∈ IntermediateField.adjoin S.E (Set.range ξ)
      rw [IsScalarTower.algebraMap_apply S.k S.E Ω]
      exact IntermediateField.algebraMap_mem _ _
    · change ξ l ∈ IntermediateField.adjoin S.E (Set.range ξ)
      exact IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩
  exact hle hx

theorem sum_eq_of_submodule_lem_5 {E K : Type} [Field E] [Field K] [Algebra E K] {g m q : ℕ} (f : Fin m → Fin g → E)
    (e' : Fin q → Fin g → E) (σ' : Fin q → Fin g) (hf : ∀ j, f j = ∑ s, f j (σ' s) • e' s) {v : Fin g → K}
    (aux_sym_6589 : v ∈ Submodule.span K (Set.range fun j a => algebraMap E K (f j a))) :
    v = ∑ s, v (σ' s) • fun a => algebraMap E K (e' s a) := by
  induction aux_sym_6589 using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    funext a
    have ha := congrArg (algebraMap E K) (congrFun (hf j) a)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul] at ha ⊢
    exact ha
  | zero => simp
  | add x y _ _ hx hy =>
    calc x + y = (∑ s, x (σ' s) • fun a => algebraMap E K (e' s a)) +
          ∑ s, y (σ' s) • fun a => algebraMap E K (e' s a) := congrArg₂ (· + ·) hx hy
      _ = _ := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  | smul c x _ hx =>
    calc c • x = c • ∑ s, x (σ' s) • fun a => algebraMap E K (e' s a) := congrArg _ hx
      _ = _ := by simp only [Pi.smul_apply, smul_eq_mul, Finset.smul_sum, mul_smul]

theorem sum_eq_of_derivation_lem_3 {F K : Type} [Field F] [Field K] [CharZero F] [Algebra F K] {σ : Type} [Fintype σ] [DecidableEq σ]
    {y : σ → K} (hy : IsTranscendenceBasis F y) (b : σ → Derivation F K K)
    (hb : ∀ i j, b i (y j) = if i = j then 1 else 0) (D : Derivation F K K) : D = ∑ i, D (y i) • b i := by
  classical
  ext f
  have h := IntermediateFieldDerivationNs38.eq_zero_of_intermediate_field_derivation_lem_14 (D - ∑ i, D (y i) • b i) (S := Set.range y) (by
    rintro _ ⟨j, rfl⟩
    simp [Finset.sum_apply, hb]) (hy.isAlgebraic_field.isAlgebraic f)
  rw [Derivation.sub_apply, sub_eq_zero] at h
  exact h

theorem aux_lem_10910 {K : Type} [Field K] [CharZero K] {τ : Type} (y : τ → K) {n : ℕ} (hn : 3 ≤ n)
    {c : K} (hc : c * c = c) : aux_sym_9536 n y c := by
  refine ⟨X none * X none - X none, fun h => ?_, ?_, by simp [hc]⟩
  · have := congrArg (eval fun _ => (2 : ℤ)) h
    simp at this
  · exact (((mvpoly_lem_226 _).mul (mvpoly_lem_226 _)).aux_sym_60 ((mvpoly_lem_226 _).mono (by norm_num))).mono (by omega)

variable (S : AuxNs1802) {Ω : Type} [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω]
  {P : S.G.AuxStruct13 Ω} {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → Ω}

theorem eq_of_derivation_lem_104 (hP : P.AuxNs346 ξ) (ho : S.ω.auxDef_5983 o ξ) (D : Derivation S.E Ω Ω) :
    S.derivationDef_128 D P = AuxNs1822.derivationLinearMapFinsetDef_2 (E := S.E) S.ω o ξ D := by
  funext a
  rw [AuxNs1802.derivationDef_128, AuxNs3590.AuxNs4382.aux_lem_11449 S.G S.homogeneous a _ hP ho]
  rfl

theorem derivation_iff_of_linear_map_sum_lem (hP : P.AuxNs346 ξ) (ho : S.ω.auxDef_5983 o ξ) {q : ℕ} (e : Fin q → Fin S.ω.g → Ω)
    (σ : Fin q → Fin S.ω.g) (he : ∀ s, e s ∈ LinearMap.range (AuxNs1822.derivationLinearMapFinsetDef_2 (E := S.E) S.ω o ξ))
    (hδ : ∀ s s', e s (σ s') = if s = s' then 1 else 0)
    (h_step_26873 : ∀ v ∈ LinearMap.range (AuxNs1822.derivationLinearMapFinsetDef_2 (E := S.E) S.ω o ξ), v = ∑ s, v (σ s) • e s)
    (D : Derivation S.E Ω Ω) :
    AuxNs2099 (fun D : Derivation S.E Ω Ω => S.derivationDef_128 D P) D ↔ ∀ s a, D (e s a) = 0 := by
  have hw : (fun D : Derivation S.E Ω Ω => S.derivationDef_128 D P) = ⇑(AuxNs1822.derivationLinearMapFinsetDef_2 (E := S.E) S.ω o ξ) :=
    funext fun D => eq_of_derivation_lem_104 S hP ho D
  rw [hw]
  constructor
  · intro hD s a
    refine AuxNs1822.eq_zero_of_derivation_sum_lem_2 he hδ h_step_26873 D (fun x hx => ?_) s a
    obtain ⟨U, rfl⟩ := hx
    obtain ⟨s', hs'⟩ := hD U
    exact ⟨s', hs'.symm⟩
  · intro hD U
    obtain ⟨s', hs'⟩ := AuxNs1822.mem_of_derivation_sum_lem he h_step_26873 D hD (LinearMap.mem_range_self _ U)
    exact ⟨s', hs'.symm⟩

theorem derivation_of_alg_hom_lem (hP : P.AuxNs346 ξ) (ho : S.ω.auxDef_5983 o ξ) (D : Derivation S.E Ω Ω)
    (v : Fin S.ω.g → S.E) (aux_sym_6589 : S.derivationDef_128 D P = fun a => algebraMap S.E Ω (v a)) :
    AuxNs2099 (fun D : Derivation S.E Ω Ω => S.derivationDef_128 D P) D := by
  have hw : (fun D : Derivation S.E Ω Ω => S.derivationDef_128 D P) = ⇑(AuxNs1822.derivationLinearMapFinsetDef_2 (E := S.E) S.ω o ξ) :=
    funext fun D => eq_of_derivation_lem_104 S hP ho D
  rw [hw, AuxNs1822.derivation_iff_lem S.closed ho]
  intro t
  refine ⟨0, funext fun a => ?_⟩
  rw [← eq_of_derivation_lem_104 S hP ho, aux_sym_6589, map_zero]
  simp

theorem intermediate_field_mem_of_derivation_lem_4 (D : Derivation S.E Ω Ω)
    (h : ∀ l, D (ξ l) ∈ IntermediateField.adjoin S.E (Set.range ξ)) {x : Ω}
    (hx : x ∈ IntermediateField.adjoin S.E (Set.range ξ)) : D x ∈ IntermediateField.adjoin S.E (Set.range ξ) := by
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨l, rfl⟩ := hx
    exact h l
  | algebraMap x => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | inv x hx' hx =>
    rw [Derivation.leibniz_inv, smul_eq_mul]
    exact mul_mem (neg_mem (pow_mem (inv_mem hx') 2)) hx
  | mul x y hx' hy' hx hy =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem hx' hy) (mul_mem hy' hx)

end AuxNs3388

open AuxNs3388 in
theorem aux_lem_25895 : AuxNs3388 := by
  classical
  intro hCK G G' aux_sym_5952 h_step_14103 S g θ hS Ω _ _ _ _ _ _ P o ξ T hP hT
  obtain ⟨_, h_step_10988, -⟩ := id hS
  have hr : S.r + 1 ≤ g := h_step_10988.2.2.2.1
  have h_step_39204 : S.ω.g ≤ g := h_step_10988.2.2.2.2.2.1
  have hL : AuxNs32.AuxNs263 G := h_step_14103.1
  have hG : aux_sym_8606 G := aux_sym_5952.1
  have h_step_51950 : Lift G G' := aux_sym_5952.lift
  have hfin : ∀ {x : ℕ} (k : ℕ), x = G^[k] g → k ≤ 99 → x ≤ G' g := fun k hx hk => h_step_51950.le hx.le hk
  have aux_sym_10764 : ∀ {x : ℕ} (k : ℕ), 1 ≤ k → x ≤ g + 1 → x ≤ G^[k] g := fun k hk hx =>
    hx.trans ((hG.aux_le_lem_9459 1 g).trans (hG.aux_sym_3857 hk le_rfl))
  have hgk : ∀ k : ℕ, g ≤ G^[k] g := fun k => hG.aux_sym_582 k g
  obtain ⟨hch, h_step_23195, -, aux_sym_2965⟩ := hP
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  haveI : Algebra.IsAlgebraic ℚ S.E := Algebra.IsAlgebraic.trans ℚ S.k S.E
  have h_step_4604 : IsTranscendenceBasis ℚ (fun t : T => ξ t) := aux_lem_8605 hT
  have hy₁ : AlgebraicIndependent ℚ (fun t : T => ξ t) := h_step_4604.1
  have hTcard : Fintype.card T ≤ S.r + 1 := by
    rw [Fintype.card_coe]
    simpa using T.card_le_univ
  let W : Option (Fin (S.r + 1)) → Ω := fun j => j.elim (algebraMap S.k Ω θ) ξ
  let K0 : IntermediateField ℚ Ω := gen W
  have h_step_52575 : algebraMap S.k Ω θ ∈ K0 := IntermediateField.subset_adjoin _ _ ⟨none, rfl⟩
  have h_step_16011 : ∀ l, ξ l ∈ K0 := fun l => IntermediateField.subset_adjoin _ _ ⟨some l, rfl⟩
  have hg3 : 3 ≤ G g := by have := hG.aux_le_lem_2123 g; omega
  obtain ⟨b, hb⟩ := IntermediateFieldDerivationNs38.aux_lem_33423 (K := Ω) hT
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
  have h_step_53189 : ∀ D : Derivation S.E Ω Ω, D = ∑ t : T, D (ξ t) • b t := fun D => sum_eq_of_derivation_lem_3 hT (fun t => b t) hb D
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
  obtain ⟨q, e, σ, he, hδ, aux_sym_2720⟩ := IntermediateFieldDerivationNs38.aux_lem_4888 (LinearMap.range aux_sym_4028)
  obtain ⟨hc, hY⟩ := sum_eq_of_intermediate_field_submodule_lem hL hG hy₁ (m := G^[2] (G (G g))) K0
    (fun (t : T) a => S.derivationDef_128 (b t) P a) (aux_sym_10764 4 (by norm_num) (by omega)) hV₁ e σ
    (fun s => by rw [← hrange]; exact he s) hδ (fun v aux_sym_6589 => aux_sym_2720 v (by rw [hrange]; exact aux_sym_6589))
  obtain ⟨A, T', h_step_52583, hcard, hB, halg⟩ :=
    finset_card_eq_lem_24 (fun p : Fin q × Fin S.ω.g => e p.1 p.2) ξ T h_step_4604
  let a := A.card
  let h_step_13982 : Fin a → Ω := fun i => e (A.equivFin.symm i).1.1 (A.equivFin.symm i).1.2
  have hgen : gen h_step_13982 = gen (fun j : A => e j.1.1 j.1.2) := by
    show IntermediateField.adjoin ℚ (Set.range h_step_13982) = IntermediateField.adjoin ℚ (Set.range fun j : A => e j.1.1 j.1.2)
    congr 1
    exact A.equivFin.symm.surjective.range_comp (fun j : A => e j.1.1 j.1.2)
  have h_step_3772 : ∀ s a', IsAlgebraic (gen h_step_13982) (e s a') := fun s a' => hgen ▸ halg (s, a')
  have h_step_12634 : ∀ D : Derivation S.E Ω Ω, (∀ i, D (h_step_13982 i) = 0) → ∀ s a', D (e s a') = 0 := by
    intro D hD s a'
    exact IntermediateFieldDerivationNs38.eq_zero_of_intermediate_field_derivation_lem_14 (D.restrictScalars ℚ) (S := Set.range h_step_13982)
      (by rintro _ ⟨i, rfl⟩; exact hD i) (h_step_3772 s a')
  have h_step_48534 : ∀ D : Derivation S.E Ω Ω,
      AuxNs2099 (fun D : Derivation S.E Ω Ω => S.derivationDef_128 D P) D ↔ ∀ i, D (h_step_13982 i) = 0 := by
    intro D
    rw [derivation_iff_of_linear_map_sum_lem S h_step_23195 hch e σ he hδ aux_sym_2720 D]
    exact ⟨fun h i => h _ _, h_step_12634 D⟩
  have h_step_56117 : ∀ x : S.E, algebraMap S.E Ω x ∈ (algebraicClosure (gen h_step_13982) Ω).toSubfield := by
    intro x
    show algebraMap S.E Ω x ∈ algebraicClosure (gen h_step_13982) Ω
    rw [mem_algebraicClosure_iff]
    exact IsAlgebraic.tower_top (gen h_step_13982) (IsAlgebraic.algHom (IsScalarTower.toAlgHom ℚ S.E Ω) (Algebra.IsAlgebraic.isAlgebraic x))
  let C : IntermediateField S.E Ω := (algebraicClosure (gen h_step_13982) Ω).toSubfield.toIntermediateField h_step_56117
  have h_step_22649 : ∀ x, x ∈ C ↔ IsAlgebraic (gen h_step_13982) x := fun x => mem_algebraicClosure_iff
  let u : Fin a → C := fun i => ⟨h_step_13982 i, (h_step_22649 _).2 (isAlgebraic_algebraMap
    (⟨h_step_13982 i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩ : gen h_step_13982))⟩
  have hB' : IsTranscendenceBasis ℚ (Sum.elim h_step_13982 fun t : T' => ξ t) := by
    have := hB.comp_equiv (Equiv.sumCongr A.equivFin.symm (Equiv.refl T'))
    convert this using 1
    funext x
    cases x <;> rfl
  let y₂ : Fin a ⊕ T' → Ω := Sum.elim h_step_13982 fun t : T' => ξ t
  have hy₂ : AlgebraicIndependent ℚ y₂ := hB'.1
  have h_step_48151 : a + Fintype.card T' = Fintype.card T := by simpa [Fintype.card_coe] using hcard
  have h_step_53024 : Fintype.card (Fin a ⊕ T') ≤ S.r + 1 := by simp only [Fintype.card_sum, Fintype.card_fin]; omega
  have h_step_35843 : ∀ l, aux_sym_9536 (G (G^[7] g)) y₂ (ξ l) := by
    intro l
    refine (hL.2.2.1 : AuxNs32.auxDef_230 G) { K := Ω, τ := T, y := fun t : T => ξ t, indep := hy₁ } (G^[7] g)
      (Option (Fin a ⊕ T')) (fun o => o.elim (ξ l) y₂) ⟨aux_sym_10764 7 (by norm_num) (show Fintype.card T ≤ g + 1 by omega), ?_, ?_⟩ ?_
    · rw [Fintype.card_option]
      exact aux_sym_10764 7 (by norm_num) (by omega)
    · rintro (_ | i | t)
      · exact (aux_sym_2965 l).mono (hgk 7)
      · exact (hY _ _).2
      · exact (aux_sym_2965 t).mono (hgk 7)
    · intro h
      haveI := hB'.isAlgebraic
      exact ((hy₂.option_iff_transcendental (ξ l)).1 h) (Algebra.IsAlgebraic.isAlgebraic (ξ l))
  obtain ⟨β, hβ⟩ := IntermediateFieldDerivationNs38.aux_lem_33423 (E := ℚ) (K := Ω) hB'
  have h_step_8540 : ∀ j (c : S.E), β j (algebraMap S.E Ω c) = 0 := fun j c =>
    IntermediateFieldDerivationNs38.eq_zero_of_derivation_lem_96 (β j)
      (IsAlgebraic.algHom (IsScalarTower.toAlgHom ℚ S.E Ω) (Algebra.IsAlgebraic.isAlgebraic c))
  choose b₂ hb₂ using fun j => IntermediateFieldDerivationNs38.aux_lem_5192 (E := ℚ) (C := S.E) (K := Ω) (β j) (h_step_8540 j)
  have h_step_20699 : ∀ D : Derivation S.E Ω Ω, (∀ i, D (h_step_13982 i) = 0) → D = ∑ t : T', D (ξ t) • b₂ (Sum.inr t) := by
    intro D hD
    have h := sum_eq_of_derivation_lem_3 hB' (fun j => β j) hβ (D.restrictScalars ℚ)
    ext x
    have hx : D x = ∑ j, D (y₂ j) * β j x := by
      have := congrArg (fun D' : Derivation ℚ Ω Ω => D' x) h
      simpa only [sum_eq_of_derivation_lem_32, Derivation.smul_apply, smul_eq_mul, Derivation.coe_restrictScalars]
        using this
    rw [Fintype.sum_sum_type] at hx
    simp only [y₂, Sum.elim_inl, Sum.elim_inr, hD, zero_mul, Finset.sum_const_zero, zero_add] at hx
    rw [sum_eq_of_derivation_lem_32]
    simp only [Derivation.smul_apply, smul_eq_mul, hb₂]
    exact hx
  have h_step_37581 : ∀ j j', b₂ j (y₂ j') = if j = j' then 1 else 0 := fun j j' => (hb₂ j _).trans (hβ j j')
  have h_step_21021 : ∀ j, y₂ j ∈ K0 := by
    rintro (i | t)
    · exact (hY _ _).1
    · exact h_step_16011 _
  let n₂ := G (G^[7] g)
  have h_step_10601 : g ≤ n₂ := hgk 8
  have h_step_53713 : 3 ≤ n₂ := hg3.trans (hG.aux_sym_3857 (i := 1) (j := 8) (by norm_num) le_rfl)
  have hd₂ : ∀ (t : T') l, b₂ (Sum.inr t) (ξ l) ∈ K0 ∧ aux_sym_9536 (G n₂) y₂ (b₂ (Sum.inr t) (ξ l)) := by
    intro t l
    rw [hb₂]
    refine mem_of_intermediate_field_derivation_lem_14 hL hy₂ (g := n₂) (h_step_53024.trans (by omega)) K0 h_step_21021 (β (Sum.inr t))
      (fun j => ?_) (h_step_16011 l) (h_step_35843 l)
    rw [hβ]
    split_ifs
    · exact ⟨one_mem _, aux_lem_10910 _ h_step_53713 (mul_one 1)⟩
    · exact ⟨zero_mem _, aux_lem_10910 _ h_step_53713 (mul_zero 0)⟩
  have h_step_53983 : Fintype.card T' ≤ g := by
    simp only [Fintype.card_sum, Fintype.card_fin] at h_step_53024
    omega
  have hV₂ : ∀ (t : T') a, S.derivationDef_128 (b₂ (Sum.inr t)) P a ∈ K0 ∧
      aux_sym_9536 (G^[2] (G n₂)) y₂ (S.derivationDef_128 (b₂ (Sum.inr t)) P a) := by
    intro t a
    have h := mem_of_intermediate_field_alg_hom_lem_6 hL hG S hS hy₂ (m := G n₂) (h_step_10601.trans (hG.aux_sym_117 _).le) K0 h_step_52575 o ξ
      (fun l => ⟨h_step_16011 l, (h_step_35843 l).mono (hG.aux_sym_117 _).le⟩) (b₂ (Sum.inr t)) (hd₂ t) a
    rw [h_step_48668]
    exact h
  let K' := IntermediateField.adjoin S.E (Set.range ξ)
  have h_step_30184 : ∀ x ∈ K0, x ∈ K' := fun x hx => intermediate_field_mem_of_alg_hom_option_lem S θ ξ hx
  have hpres : ∀ D : Derivation S.E Ω Ω, (∀ l, D (ξ l) ∈ K0) → ∀ x ∈ K', D x ∈ K' :=
    fun D h x hx => intermediate_field_mem_of_derivation_lem_4 S D (fun l => h_step_30184 _ (h l)) hx
  obtain ⟨aux_sym_2417, f, hfv, h_step_5007⟩ := intermediate_field_derivation_eq_zero_of_sum_lem hCK S hch h_step_23195 e σ (fun s => by
      obtain ⟨c, h_step_55273, hce⟩ := hc s
      refine ⟨∑ t, c t • b t, hpres _ (fun l => ?_), ?_⟩
      · rw [sum_eq_of_derivation_lem_32]
        simp only [Derivation.smul_apply, smul_eq_mul]
        exact sum_mem fun t _ => mul_mem (h_step_55273 t) (hd t l).1
      · rw [h_step_48668, map_sum, hce]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [map_smul]
        congr 1
        funext a'
        simp only [h_step_48668])
    (fun D => by rw [h_step_48668]; exact aux_sym_2720 _ (LinearMap.mem_range_self _ _))
  have h_step_24960 : ∀ (t : T') i, b₂ (Sum.inr t) (h_step_13982 i) = 0 := by
    intro t i
    have := h_step_37581 (Sum.inr t) (Sum.inl i)
    simpa [y₂] using this
  have h_step_50918 : ∀ t : T', S.derivationDef_128 (b₂ (Sum.inr t)) P ∈
      Submodule.span Ω (Set.range fun j a => algebraMap S.E Ω (f j a)) :=
    fun t => h_step_5007 _ (hpres _ fun l => (hd₂ t l).1) (h_step_12634 _ (h_step_24960 t))
  let aux_sym_3583 : Submodule S.E (Fin S.ω.g → S.E) :=
    { carrier := {v | ∃ D : Derivation S.E Ω Ω, S.derivationDef_128 D P = fun a => algebraMap S.E Ω (v a)}
      add_mem' := by
        rintro v w ⟨D, hD⟩ ⟨D', hD'⟩
        refine ⟨D + D', ?_⟩
        rw [h_step_48668, map_add, ← h_step_48668, ← h_step_48668, hD, hD']
        funext a
        simp
      zero_mem' := ⟨0, by rw [h_step_48668, map_zero]; funext a; simp⟩
      smul_mem' := by
        rintro c v ⟨D, hD⟩
        refine ⟨algebraMap S.E Ω c • D, ?_⟩
        rw [h_step_48668, map_smul, ← h_step_48668, hD]
        funext a
        simp [Algebra.smul_def] }
  obtain ⟨q', e', σ', h_step_16004, aux_sym_5513, h_step_33386⟩ := IntermediateFieldDerivationNs38.aux_lem_4888 aux_sym_3583
  have hconst : ∀ (D : Derivation S.E Ω Ω) (v : Fin S.ω.g → S.E),
      S.derivationDef_128 D P = (fun a => algebraMap S.E Ω (v a)) → ∀ i, D (h_step_13982 i) = 0 :=
    fun D v aux_sym_6589 => (h_step_48534 D).1 (derivation_of_alg_hom_lem S h_step_23195 hch D v aux_sym_6589)
  have h_step_13219 : ∀ s, (fun a => algebraMap S.E Ω (e' s a)) ∈
      Submodule.span Ω (Set.range fun (t : T') a => S.derivationDef_128 (b₂ (Sum.inr t)) P a) := by
    intro s
    obtain ⟨D, hD⟩ := h_step_16004 s
    rw [← hD, h_step_20699 D (hconst D _ hD), h_step_48668, map_sum]
    refine Submodule.sum_mem _ fun t _ => ?_
    rw [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, by funext a; simp only [h_step_48668]⟩)
  have h_step_34741 : ∀ s s', (fun a => algebraMap S.E Ω (e' s a)) (σ' s') = if s = s' then 1 else 0 := by
    intro s s'
    simp only [aux_sym_5513]
    split_ifs <;> simp
  have h_step_2030 : ∀ v ∈ Submodule.span Ω (Set.range fun j a => algebraMap S.E Ω (f j a)),
      v = ∑ s, v (σ' s) • fun a => algebraMap S.E Ω (e' s a) :=
    fun v aux_sym_6589 => sum_eq_of_submodule_lem_5 f e' σ' (fun j => h_step_33386 (f j) (hfv j)) aux_sym_6589
  have h_step_3524 : ∀ v ∈ Submodule.span Ω (Set.range fun (t : T') a => S.derivationDef_128 (b₂ (Sum.inr t)) P a),
      v = ∑ s, v (σ' s) • fun a => algebraMap S.E Ω (e' s a) := fun v aux_sym_6589 =>
    h_step_2030 v (Submodule.span_le.2 (by rintro _ ⟨t, rfl⟩; exact h_step_50918 t) aux_sym_6589)
  obtain ⟨-, h_step_42058⟩ := sum_eq_of_intermediate_field_submodule_lem hL hG hy₂ (m := G^[2] (G n₂)) K0
    (fun (t : T') a => S.derivationDef_128 (b₂ (Sum.inr t)) P a) (h_step_53983.trans (hgk 11)) hV₂
    (fun s a => algebraMap S.E Ω (e' s a)) σ' h_step_13219 h_step_34741 h_step_3524
  have h_step_25961 : Function.Injective σ' := by
    intro s s' h
    by_contra aux_sym_8036
    have := aux_sym_5513 s s'
    rw [← h, aux_sym_5513 s s, if_pos rfl, if_neg aux_sym_8036] at this
    exact one_ne_zero this
  have hq' : q' ≤ S.ω.g := by simpa using Fintype.card_le_of_injective σ' h_step_25961
  let m₃ := G^[3] (G^[2] (G n₂))
  have h_step_7522 : g + 14 ≤ m₃ := hG.aux_le_lem_9459 14 g
  let h_step_46638 : Fin S.ω.g → Fin S.ω.g → MvPolynomial (Fin q' × Fin S.ω.g) ℤ := fun i c =>
    MvPolynomial.C (if c = i then 1 else 0) - ∑ s, if c = σ' s then X (s, i) else 0
  have h_step_19462 : ∀ i c, aux_sym_388 m₃ (h_step_46638 i c) := by
    intro i c
    have h1 := aux_sym_388.aux_sym_39 Finset.univ
      (fun s => if c = σ' s then (X (s, i) : MvPolynomial (Fin q' × Fin S.ω.g) ℤ) else 0) (g := 1)
      (fun s _ => by split_ifs; exacts [mvpoly_lem_226 _, mvpoly_lem_83 1])
    rw [Finset.card_univ, Fintype.card_fin] at h1
    have h0 : aux_sym_388 (1 + q') (MvPolynomial.C (if c = i then (1 : ℤ) else 0) : MvPolynomial (Fin q' × Fin S.ω.g) ℤ) :=
      mvpoly_lem_66 _ (by split_ifs <;> simp [Nat.one_le_two_pow])
    exact (h0.aux_sym_60 h1).mono (by omega)
  have h_step_47698 : ∀ i c, algebraMap S.E Ω (sumDef_29 e' σ' i c) =
      aeval (fun p : Fin q' × Fin S.ω.g => algebraMap S.E Ω (e' p.1 p.2)) (h_step_46638 i c) := by
    intro i c
    simp [h_step_46638, sumDef_29, apply_ite, mul_ite]
  have h_step_3865 : ∀ i c, algebraMap S.E Ω (sumDef_29 e' σ' i c) ∈ K0 := by
    intro i c
    rw [h_step_47698]
    exact aeval_mem_of_mvpoly_lem_35 K0 (fun p : Fin q' × Fin S.ω.g => algebraMap S.E Ω (e' p.1 p.2))
      (fun p => (h_step_42058 p.1 p.2).1) (h_step_46638 i c)
  have h_step_30687 : ∀ i c, aux_sym_9536 (G m₃) y₂ (algebraMap S.E Ω (sumDef_29 e' σ' i c)) := by
    intro i c
    refine ((hL.2.1 : AuxNs32.aux_sym_309 G) { K := Ω, τ := Fin a ⊕ T', y := y₂, indep := hy₂ } m₃
      (Fin q' × Fin S.ω.g)).1 (fun p => algebraMap S.E Ω (e' p.1 p.2)) (algebraMap S.E Ω (sumDef_29 e' σ' i c))
      (fun p => (h_step_42058 p.1 p.2).2)
      ⟨h_step_46638 i c, 1, h_step_19462 i c, aux_sym_413 _, by simp, by rw [map_one, one_mul, h_step_47698]⟩
  have hW : ∀ {τ : Type} [Fintype τ] (y : τ → Ω) (m : ℕ), g ≤ m → (∀ l, aux_sym_9536 m y (ξ l)) → ∀ j, aux_sym_9536 m y (W j) := by
    intro τ _ y m hm hξ j
    rcases j with _ | l
    · exact (AuxNs1802.alg_hom_lem_173 S hS y).mono hm
    · exact hξ l
  have h_step_34603 : Fintype.card (Option (Fin (S.r + 1))) ≤ g + 1 := by simp; omega
  have hquot : ∀ i, AuxNs6360 (G (G^[7] g)) W (h_step_13982 i) := fun i =>
    (hL.2.2.2.2.1 : AuxNs32.Quot G) { K := Ω, τ := T, y := fun t : T => ξ t, indep := hy₁ } (G^[7] g)
      (Option (Fin (S.r + 1))) W (h_step_13982 i)
      ⟨aux_sym_10764 7 (by norm_num) (show Fintype.card T ≤ g + 1 by omega), aux_sym_10764 7 (by norm_num) h_step_34603,
        hW _ _ (hgk 7) fun l => (aux_sym_2965 l).mono (hgk 7)⟩ (hY _ _).2 (hY _ _).1
  have h_step_27056 : Fintype.card (Fin a ⊕ T') ≤ G m₃ := by
    have : Fintype.card (Fin a ⊕ T') ≤ g := by omega
    exact this.trans (hgk 15)
  have h_step_36500 : ∀ i c, aux_sym_6190 (G (G m₃)) (fun _ : Unit => sumDef_29 e' σ' i c) := by
    intro i c
    obtain ⟨H, hH, h_step_53716, h_step_21811⟩ := (hL.2.2.1 : AuxNs32.auxDef_230 G)
      { K := Ω, τ := Fin a ⊕ T', y := y₂, indep := hy₂ } (G m₃) Unit
      (fun _ => algebraMap S.E Ω (sumDef_29 e' σ' i c))
      ⟨h_step_27056, by simp; exact (hgk 15).trans' (by omega), fun _ => h_step_30687 i c⟩
      (fun h => (algebraicIndependent_unique_type_iff.1 h)
        (IsAlgebraic.algHom (IsScalarTower.toAlgHom ℚ S.E Ω)
          (Algebra.IsAlgebraic.isAlgebraic (sumDef_29 e' σ' i c))))
    refine ⟨H, hH, h_step_53716, (algebraMap S.E Ω).injective ?_⟩
    rw [map_zero, ← h_step_21811, ← MvPolynomial.aeval_algebraMap_apply]
    rfl
  have h_step_21248 : ∀ i c, AuxNs6360 (G (G m₃)) W (algebraMap S.E Ω (sumDef_29 e' σ' i c)) := fun i c =>
    (hL.2.2.2.2.1 : AuxNs32.Quot G) { K := Ω, τ := Fin a ⊕ T', y := y₂, indep := hy₂ } (G m₃)
      (Option (Fin (S.r + 1))) W _
      ⟨h_step_27056, h_step_34603.trans (((by omega : g + 1 ≤ g + 14).trans h_step_7522).trans (hG.aux_sym_117 _).le), hW _ _ (hgk 15)
        fun l => (h_step_35843 l).mono (hG.aux_sym_3857 (i := 8) (j := 15) (by norm_num) le_rfl)⟩
      (h_step_30687 i c) (h_step_3865 i c)
  have h_step_40029 : G (G^[7] g) ≤ G' g := hfin 8 rfl (by norm_num)
  have h_step_21921 : G (G m₃) ≤ G' g := hfin 16 rfl (by norm_num)
  have h_step_35666 : a + S.ω.g + S.r + 1 ≤ G' g := by
    have ha : a ≤ g := by omega
    have h1 : a + S.ω.g ≤ G^[1] g := hG.aux_sym_266 (i := 0) ha h_step_39204
    have h2 : (a + S.ω.g) + (S.r + 1) ≤ G^[2] g := hG.aux_sym_266 (i := 1) h1 ((hr.trans (hgk 1)))
    have := hfin 2 rfl (by norm_num) |>.trans' h2
    omega
  refine ⟨C, ⟨AuxNs1802.AuxNs5504.mk a u T' S.ω.g (sumDef_29 e' σ') hch h_step_23195 h_step_35666 hB' ?_
    (fun l => (h_step_35843 l).mono h_step_40029) (fun i => (hquot i).mono h_step_40029)
    (fun i b => ⟨(h_step_36500 i b).mono h_step_21921, (h_step_21248 i b).mono h_step_21921⟩) h_step_48534 ?_ ?_⟩⟩
  · intro x
    constructor
    · rintro ⟨c, rfl⟩
      exact (h_step_22649 _).1 c.2
    · intro hx
      exact ⟨⟨x, (h_step_22649 x).2 hx⟩, rfl⟩
  · intro D
    constructor
    · intro hD i
      have h1 : S.derivationDef_128 D P ∈
          Submodule.span Ω (Set.range fun (t : T') a => S.derivationDef_128 (b₂ (Sum.inr t)) P a) := by
        rw [h_step_20699 D hD, h_step_48668, map_sum]
        refine Submodule.sum_mem _ fun t _ => ?_
        rw [map_smul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, by funext a; simp only [h_step_48668]⟩)
      have h2 : S.derivationDef_128 D P ∈ Submodule.span Ω (Set.range fun j a => algebraMap S.E Ω (e' j a)) := by
        rw [h_step_3524 _ h1]
        exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)
      exact (submodule_alg_hom_iff_lem_3 e' σ' aux_sym_5513 Ω _).2 h2 i
    · intro h
      obtain ⟨c, hc'⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1
        ((submodule_alg_hom_iff_lem_3 e' σ' aux_sym_5513 Ω (S.derivationDef_128 D P)).1 h)
      choose aux_sym_9779 hDs using fun s => (h_step_16004 s : ∃ D : Derivation S.E Ω Ω, _)
      have h0 : aux_sym_4028 (D - ∑ s, c s • aux_sym_9779 s) = 0 := by
        have h1 : aux_sym_4028 D = ∑ s, c s • aux_sym_4028 (aux_sym_9779 s) := by
          rw [← h_step_48668 D, ← hc']
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [← h_step_48668 (aux_sym_9779 s), hDs s]
        rw [map_sub, map_sum, h1]
        simp only [map_smul, sub_self]
      have h_step_51736 : S.derivationDef_128 (D - ∑ s, c s • aux_sym_9779 s) P = fun a => algebraMap S.E Ω ((0 : Fin S.ω.g → S.E) a) := by
        rw [h_step_48668, h0]
        funext a
        simp
      intro i
      have hi := hconst _ _ h_step_51736 i
      rw [Derivation.sub_apply, sum_eq_of_derivation_lem_32] at hi
      simp only [Derivation.smul_apply, smul_eq_mul, fun s => hconst _ _ (hDs s) i, mul_zero,
        Finset.sum_const_zero, sub_zero] at hi
      exact hi
  · intro v
    have h1 := submodule_alg_hom_iff_lem_3 e' σ' aux_sym_5513 S.E v
    simp only [smul_eq_mul, Algebra.algebraMap_self, RingHom.id_apply] at h1
    rw [h1]
    constructor
    · intro aux_sym_6589
      exact (Submodule.span_le.2 (by rintro _ ⟨s, rfl⟩; exact h_step_16004 s) : Submodule.span S.E (Set.range e') ≤ aux_sym_3583) aux_sym_6589
    · intro aux_sym_6589
      rw [h_step_33386 v aux_sym_6589]
      exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)

end AuxNs3019.AuxNs3294
