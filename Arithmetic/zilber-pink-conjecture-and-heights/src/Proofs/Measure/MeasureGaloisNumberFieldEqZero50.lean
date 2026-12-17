module
public import Proofs.Measure.MeasureGaloisNumberField304
public import Proofs.Measure.MeasureGaloisNumberField354
public import Proofs.Measure.MeasureGaloisNumberField253
public import Proofs.Measure.MeasureGaloisNumberFieldLe304
public import Proofs.Measure.MeasureGaloisNumberFieldLe350
public import Proofs.Measure.MeasureZmodNnrealLe14

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field

namespace AuxNs503
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : AuxNs1686 L)

theorem eq_zero_of_alg_hom_nnreal_lem_3 {sc' : AuxStruct286} {ν : Type} {aux_sym_4014 : ν → ℕ} [∀ γ, NeZero (aux_sym_4014 γ)]
    {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (aux_sym_4525 : Finset (ν × (L ≃ₐ[ℚ] L)))
    (J : ∀ i : aux_sym_4525, w.AuxNs3805 sc' i.1.2 (aux_sym_4014 i.1.1) (a i.1)) {γ : ν} (hγ : ∀ τ', (γ, τ') ∉ aux_sym_4525) :
    w.algHomNnrealFinsetDef_3 aux_sym_4525 J γ = 0 := by
  funext X
  rw [Pi.zero_apply]
  unfold AuxNs1686.algHomNnrealFinsetDef_3
  simp only [hγ, dif_neg, not_false_eq_true]
  exact aux_sym_9833.eq_zero_of_finset_lem_21 _

def algHomNnrealDef_4 {sc : AuxStruct286} {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {b b' : ℕ → ℝ → ℝ≥0} (h : b = b')
    (J : w.AuxNs3805 sc β q b) : w.AuxNs3805 sc β q b' :=
  h ▸ J

theorem eq_of_alg_hom_nnreal_lem_13 {sc : AuxStruct286} {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {b b' : ℕ → ℝ → ℝ≥0} (h : b = b')
    (J : w.AuxNs3805 sc β q b) : (algHomNnrealDef_4 w h J).Y = J.Y := by
  subst h
  rfl

end AuxNs503

namespace AuxNs1686
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : AuxNs1686 L)

theorem AuxStruct302.eq_zero_of_alg_hom_exp_lem {sc sc' : AuxStruct286} {ν : Type} [Fintype ν] [DecidableEq ν] {aux_sym_4014 : ν → ℕ} [∀ γ, NeZero (aux_sym_4014 γ)]
    {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (aux_sym_4525 : Finset (ν × (L ≃ₐ[ℚ] L))) (ha0 : ∀ i ∉ aux_sym_4525, a i = 0)
    (J : ∀ i : aux_sym_4525, w.AuxNs3805 sc' i.1.2 (aux_sym_4014 i.1.1) (a i.1)) (hω : w.AuxStruct101 sc.ω) (hc : w.aux_sym_9065 ≤ sc'.T)
    (h_step_48508 : sc'.ω = sc.ω) (hn : sc'.n = sc.n) (hτ : sc'.τ = sc.τ) (hY : sc'.Y = sc.Y) (hT : sc.T ≤ sc'.T)
    (hs : ∀ i, AuxNs5949 sc.n (a i)) (hε : aux_sym_4525.card * sc'.e + sc.e / 2 ≤ 1 / 10)
    (he : 3600 * aux_sym_4525.card * sc'.e ≤ sc.e) (h_step_23409 : Real.log (sc'.G / sc'.e) ≤ sc.T)
    (hN : (aux_sym_4525.card : ℝ) ≤ Real.exp sc.T) (hG : (50 * w.aux_sym_9065 * (aux_sym_4525.card : ℝ) ^ 2 * sc.T) ^ 2 * sc'.G ≤ sc.G) {o : ℝ} (h_step_6791 : o ≤ 1)
    (ho : 1000 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ^ 2 * sc'.e * sc'.T ^ 2 ≤ o) :
    ∃ Λ : w.AuxStruct302 sc ν aux_sym_4014 a o, (∀ γ X, Λ.part γ X = w.algHomNnrealFinsetDef_3 aux_sym_4525 J γ X) ∧
      ∀ γ, (∀ τ', (γ, τ') ∉ aux_sym_4525) → Λ.part γ = 0 := by
  classical
  have hfm : ∀ γ, algHomNnrealSumDef sc a γ = algHomNnrealSumDef sc' a γ := fun γ => by simp only [algHomNnrealSumDef, hn]
  have hfg : ∀ γ, algHomNnrealSumDef_2 sc a γ = algHomNnrealSumDef_2 sc' a γ := fun γ => by simp only [algHomNnrealSumDef_2, hn]
  have aux_sym_4786 : 0 ≤ sc.T := by have := sc.aux_sym_5686; linarith
  refine ⟨{ part := fun γ => w.algHomNnrealFinsetDef_3 aux_sym_4525 J γ
            eqv := fun γ => ?_
            aux_sym_3123 := fun γ X hX => AuxNs503.of_alg_hom_nnreal_lem_19 w aux_sym_4525 ha0 J hc ho γ hX
            fix := fun γ X hX => ?_
            fld_2934 := fun X hX => w.finset_of_alg_hom_exp_lem hω aux_sym_4525 ha0 hs J h_step_48508 hn hτ hY hε he h_step_23409 hN hG X hX
            fld_2005 := fun γ X hX => by rw [hfm]; exact AuxNs503.le_of_alg_hom_nnreal_lem_8 w aux_sym_4525 ha0 J hc ho γ hX
            neg_le := fun γ X hX B hB => by
              rw [hfm]
              exact AuxNs503.le_of_alg_hom_nnreal_lem_4 w aux_sym_4525 ha0 J hc ho γ hX B
                (hB.trans (pow_le_pow_left₀ aux_sym_4786 hT 2))
            gram := fun γ X hX => by rw [hfg]; exact AuxNs503.le_of_alg_hom_nnreal_lem_6 w aux_sym_4525 ha0 J hc ho γ hX
            aux_sym_9005 := fun γ X hX => by
              rw [← hn, ← hY]
              exact AuxNs503.log_card_le_of_alg_hom_lem w aux_sym_4525 ha0 J hc ho γ hX h_step_6791 }, fun γ X => rfl,
    fun γ hγ => AuxNs503.eq_zero_of_alg_hom_nnreal_lem_3 w aux_sym_4525 J hγ⟩
  · intro g E hE
    unfold AuxNs1686.algHomNnrealFinsetDef_3
    rw [eq_of_finset_lem_52]
    congr 1
    funext τ'
    split_ifs with h
    · exact (J ⟨(γ, τ'), h⟩).eqv g E hE
    · exact aux_sym_9332 g
  · intro g hg
    unfold AuxNs1686.algHomNnrealFinsetDef_3
    rw [eq_of_finset_lem_52]
    congr 1
    funext τ'
    split_ifs with h
    · exact (J ⟨(γ, τ'), h⟩).fix X hX g hg
    · exact aux_sym_9332 g

open Classical in
def algHomNnrealDef_2 {κ ν : Type} (pos : κ → ν) (σ : L ≃ₐ[ℚ] L) (aux_sym_744 : κ → ℕ → ℝ → ℝ≥0) :
    ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0 :=
  fun i => if i.2 = σ then Function.extend pos aux_sym_744 0 i.1 else 0

end AuxNs1686

namespace AuxNs503
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : AuxNs1686 L)

open Classical in
def algHomFinsetDef_18 {κ ν : Type} [Fintype κ] (pos : κ → ν) (σ : L ≃ₐ[ℚ] L) : Finset (ν × (L ≃ₐ[ℚ] L)) :=
  Finset.univ.image fun α => (pos α, σ)

theorem iff_of_alg_hom_lem_29 {κ ν : Type} [Fintype κ] (pos : κ → ν) (σ : L ≃ₐ[ℚ] L) (i : ν × (L ≃ₐ[ℚ] L)) :
    i ∈ algHomFinsetDef_18 pos σ ↔ ∃ α, (pos α, σ) = i := by
  classical
  unfold algHomFinsetDef_18
  simp only [Finset.mem_image, Finset.mem_univ, true_and]

theorem card_eq_of_alg_hom_lem {κ ν : Type} [Fintype κ] {pos : κ → ν} (hpos : Function.Injective pos)
    (σ : L ≃ₐ[ℚ] L) : (algHomFinsetDef_18 pos σ).card = Fintype.card κ := by
  classical
  unfold algHomFinsetDef_18
  rw [Finset.card_image_of_injective _ fun α α' h => hpos (congrArg Prod.fst h), Finset.card_univ]

theorem eq_of_alg_hom_nnreal_lem_11 {κ ν : Type} {pos : κ → ν} (hpos : Function.Injective pos) (σ : L ≃ₐ[ℚ] L)
    (aux_sym_744 : κ → ℕ → ℝ → ℝ≥0) (α : κ) : AuxNs1686.algHomNnrealDef_2 pos σ aux_sym_744 (pos α, σ) = aux_sym_744 α := by
  unfold AuxNs1686.algHomNnrealDef_2
  rw [if_pos rfl]
  exact hpos.extend_apply aux_sym_744 0 α

theorem eq_zero_of_alg_hom_nnreal_lem_2 {κ ν : Type} [Fintype κ] (pos : κ → ν) (σ : L ≃ₐ[ℚ] L) (aux_sym_744 : κ → ℕ → ℝ → ℝ≥0) :
    ∀ i ∉ algHomFinsetDef_18 pos σ, AuxNs1686.algHomNnrealDef_2 pos σ aux_sym_744 i = 0 := by
  intro i hi
  unfold AuxNs1686.algHomNnrealDef_2
  split_ifs with h
  · rw [Function.extend_apply' _ _ _ ?_]
    · rfl
    rintro ⟨α, hα⟩
    exact hi ((iff_of_alg_hom_lem_29 pos σ i).2 ⟨α, Prod.ext hα h.symm⟩)
  · rfl

def algHomNnrealDef {aux_sym_7801 : AuxStruct286} {σ : L ≃ₐ[ℚ] L} {κ : Type} {aux_sym_744 : κ → ℕ → ℝ → ℝ≥0} {β c : ℝ}
    (U : w.AuxNs4423 aux_sym_7801 σ κ aux_sym_744 β c) {ν : Type} {aux_sym_4014 : ν → ℕ} [∀ γ, NeZero (aux_sym_4014 γ)] {pos : κ → ν}
    (hpos : Function.Injective pos) (hN : U.aux_sym_7570 fun α => aux_sym_4014 (pos α)) (α : κ) (p : ν × (L ≃ₐ[ℚ] L))
    (hp : (pos α, σ) = p) : w.AuxNs3805 aux_sym_7801 p.2 (aux_sym_4014 p.1) (AuxNs1686.algHomNnrealDef_2 pos σ aux_sym_744 p) := by
  subst hp
  exact algHomNnrealDef_4 w (eq_of_alg_hom_nnreal_lem_11 hpos σ aux_sym_744 α).symm (U.aux_sym_3394 α (aux_sym_4014 (pos α)) (hN α).2.1 (hN α).2.2)

def algHomNnrealDef_6 {aux_sym_7801 : AuxStruct286} {σ : L ≃ₐ[ℚ] L} {κ : Type} [Fintype κ] {aux_sym_744 : κ → ℕ → ℝ → ℝ≥0} {β c : ℝ}
    (U : w.AuxNs4423 aux_sym_7801 σ κ aux_sym_744 β c) {ν : Type} {aux_sym_4014 : ν → ℕ} [∀ γ, NeZero (aux_sym_4014 γ)] {pos : κ → ν}
    (hpos : Function.Injective pos) (hN : U.aux_sym_7570 fun α => aux_sym_4014 (pos α)) :
    ∀ i : algHomFinsetDef_18 pos σ, w.AuxNs3805 aux_sym_7801 i.1.2 (aux_sym_4014 i.1.1) (AuxNs1686.algHomNnrealDef_2 pos σ aux_sym_744 i.1) := fun i =>
  algHomNnrealDef w U hpos hN ((iff_of_alg_hom_lem_29 pos σ i.1).1 i.2).choose i.1 ((iff_of_alg_hom_lem_29 pos σ i.1).1 i.2).choose_spec

theorem eq_of_alg_hom_nnreal_lem_16 {aux_sym_7801 : AuxStruct286} {σ : L ≃ₐ[ℚ] L} {κ : Type} [Fintype κ] {aux_sym_744 : κ → ℕ → ℝ → ℝ≥0} {β c : ℝ}
    (U : w.AuxNs4423 aux_sym_7801 σ κ aux_sym_744 β c) {ν : Type} {aux_sym_4014 : ν → ℕ} [∀ γ, NeZero (aux_sym_4014 γ)] {pos : κ → ν}
    (hpos : Function.Injective pos) (hN : U.aux_sym_7570 fun α => aux_sym_4014 (pos α)) (α : κ) (h : (pos α, σ) ∈ algHomFinsetDef_18 pos σ) :
    (algHomNnrealDef_6 w U hpos hN ⟨(pos α, σ), h⟩).Y = (U.aux_sym_3394 α (aux_sym_4014 (pos α)) (hN α).2.1 (hN α).2.2).Y := by
  have key : ∀ (α' : κ) (hp : (pos α', σ) = (pos α, σ)),
      (algHomNnrealDef w U hpos hN α' (pos α, σ) hp).Y = (U.aux_sym_3394 α (aux_sym_4014 (pos α)) (hN α).2.1 (hN α).2.2).Y := by
    intro α' hp
    obtain rfl : α' = α := hpos (congrArg Prod.fst hp)
    exact eq_of_alg_hom_nnreal_lem_13 w _ _
  exact key _ _

end AuxNs503

namespace AuxNs1686
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : AuxNs1686 L)

theorem AuxNs4423.aux_sym_425 {sc aux_sym_7801 : AuxStruct286} {σ : L ≃ₐ[ℚ] L} {κ : Type} [Fintype κ] [DecidableEq κ]
    {aux_sym_744 : κ → ℕ → ℝ → ℝ≥0} {β c : ℝ} (U : w.AuxNs4423 aux_sym_7801 σ κ aux_sym_744 β c) {ν : Type} [Fintype ν] [DecidableEq ν]
    {aux_sym_4014 : ν → ℕ} [∀ γ, NeZero (aux_sym_4014 γ)] (pos : κ → ν) (hpos : Function.Injective pos)
    (hN : U.aux_sym_7570 fun α => aux_sym_4014 (pos α)) (hω : w.AuxStruct101 sc.ω) (hc : w.aux_sym_9065 ≤ aux_sym_7801.T)
    (h_step_48508 : aux_sym_7801.ω = sc.ω) (hn : aux_sym_7801.n = sc.n) (hτ : aux_sym_7801.τ = sc.τ) (hY : aux_sym_7801.Y = sc.Y) (hT : sc.T ≤ aux_sym_7801.T)
    (hs : ∀ α, AuxNs5949 sc.n (aux_sym_744 α)) (hε : Fintype.card κ * aux_sym_7801.e + sc.e / 2 ≤ 1 / 10)
    (he : 3600 * Fintype.card κ * aux_sym_7801.e ≤ sc.e) (h_step_23409 : Real.log (aux_sym_7801.G / aux_sym_7801.e) ≤ sc.T)
    (h_step_38920 : (Fintype.card κ : ℝ) ≤ Real.exp sc.T)
    (hG : (50 * w.aux_sym_9065 * (Fintype.card κ : ℝ) ^ 2 * sc.T) ^ 2 * aux_sym_7801.G ≤ sc.G) {o : ℝ} (h_step_6791 : o ≤ 1)
    (ho : 1000 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ^ 2 * aux_sym_7801.e * aux_sym_7801.T ^ 2 ≤ o) :
    ∃ Λ : w.AuxStruct302 sc ν aux_sym_4014 (algHomNnrealDef_2 pos σ aux_sym_744) o,
      (∀ X : ∀ γ, aux_sym_1797 → aux_sym_8728 w.D (aux_sym_4014 γ), AuxNs2909 (fun t α => X (pos α) t) →
        Λ.aux_sym_283 X = U.aux_sym_10815 (fun α => aux_sym_4014 (pos α)) hN fun α => X (pos α)) ∧
      ∀ γ, γ ∉ Set.range pos → Λ.part γ = 0 := by
  classical
  have hcard := AuxNs503.card_eq_of_alg_hom_lem (L := L) hpos σ
  have hs' : ∀ i, AuxNs5949 sc.n (algHomNnrealDef_2 pos σ aux_sym_744 i) := by
    intro i
    by_cases hi : i ∈ AuxNs503.algHomFinsetDef_18 pos σ
    · obtain ⟨α, rfl⟩ := (AuxNs503.iff_of_alg_hom_lem_29 pos σ i).1 hi
      rw [AuxNs503.eq_of_alg_hom_nnreal_lem_11 hpos σ aux_sym_744 α]
      exact hs α
    · rw [AuxNs503.eq_zero_of_alg_hom_nnreal_lem_2 pos σ aux_sym_744 i hi]
      exact ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩
  have h_step_15267 : ∀ γ, γ ∉ Set.range pos → ∀ τ', (γ, τ') ∉ AuxNs503.algHomFinsetDef_18 pos σ := by
    intro γ hγ τ' hm
    obtain ⟨α, hα⟩ := (AuxNs503.iff_of_alg_hom_lem_29 pos σ _).1 hm
    exact hγ ⟨α, congrArg Prod.fst hα⟩
  obtain ⟨Λ, aux_sym_11019, aux_sym_6647⟩ := AuxStruct302.eq_zero_of_alg_hom_exp_lem w (AuxNs503.algHomFinsetDef_18 pos σ) (AuxNs503.eq_zero_of_alg_hom_nnreal_lem_2 pos σ aux_sym_744)
    (AuxNs503.algHomNnrealDef_6 w U hpos hN) hω hc h_step_48508 hn hτ hY hT hs' (by rw [hcard]; exact hε)
    (by rw [hcard]; exact he) h_step_23409 (by rw [hcard]; exact h_step_38920) (by rw [hcard]; exact hG) h_step_6791 ho
  refine ⟨Λ, fun X hX => ?_, fun γ hγ => aux_sym_6647 γ (h_step_15267 γ hγ)⟩
  set y : κ → w.W.M.F := fun α => (U.aux_sym_3394 α (aux_sym_4014 (pos α)) (hN α).2.1 (hN α).2.2).Y (X (pos α)) with hy
  haveI : w.W.IsDense := Ext.aux_lem_6289 w.toAuxStruct6.toExt
  have h_step_45997 := (aux_iff_lem_1763 (E := fun α => X (pos α))).1 hX
  obtain ⟨𝒦, h_step_11735, hmem, -⟩ := aux_mem_lem_1470 h_step_45997.2 (x := y) fun α =>
    ⟨(U.aux_sym_3394 α (aux_sym_4014 (pos α)) (hN α).2.1 (hN α).2.2).aux_sym_3123 _ (h_step_45997.1 α),
      (U.aux_sym_3394 α (aux_sym_4014 (pos α)) (hN α).2.1 (hN α).2.2).fix _ (h_step_45997.1 α)⟩
  set f : ν → w.W.M.F := fun γ => w.algHomNnrealFinsetDef_3 (AuxNs503.algHomFinsetDef_18 pos σ) (AuxNs503.algHomNnrealDef_6 w U hpos hN) γ (X γ)
    with hf
  have h_step_34814 : ∀ α, f (pos α) = y α := by
    intro α
    have aux_sym_9320 : ∀ τ', ((pos α, τ') ∈ AuxNs503.algHomFinsetDef_18 pos σ ↔ τ' = σ) := by
      intro τ'
      rw [AuxNs503.iff_of_alg_hom_lem_29]
      constructor
      · rintro ⟨α', h'⟩
        exact (congrArg Prod.snd h').symm
      · rintro rfl
        exact ⟨α, rfl⟩
    show aux_sym_4518 Finset.univ _ = y α
    refine (congrArg (aux_sym_4518 Finset.univ) (funext fun τ' => ?_)).trans (?_ : aux_sym_4518 Finset.univ
      (fun τ' : L ≃ₐ[ℚ] L => if τ' = σ then y α else 0) = y α)
    · by_cases h : τ' = σ
      · subst h
        rw [dif_pos ((aux_sym_9320 _).2 rfl), if_pos rfl, AuxNs503.eq_of_alg_hom_nnreal_lem_16]
      · rw [dif_neg (fun h' => h ((aux_sym_9320 _).1 h')), if_neg h]
    have hK : ∀ τ' : L ≃ₐ[ℚ] L, (if τ' = σ then y α else 0) ∈ 𝒦 := by
      intro τ'
      split_ifs
      · exact hmem α
      · exact h_step_11735.zero
    rw [aux_sym_9833.finset_card_eq_zero_lem_2 h_step_11735 _ hK _ Finset.univ {σ} rfl (Finset.subset_univ _)
      (fun i _ hi => if_neg (by simpa using hi))]
    simp [aux_sym_4518]
  have hfK : ∀ γ, f γ ∈ 𝒦 := by
    intro γ
    by_cases hγ : γ ∈ Set.range pos
    · obtain ⟨α, rfl⟩ := hγ
      rw [h_step_34814]
      exact hmem α
    · rw [hf]
      simp only
      rw [AuxNs503.eq_zero_of_alg_hom_nnreal_lem_3 w _ _ (h_step_15267 γ hγ)]
      exact h_step_11735.zero
  have aux_sym_2202 : Λ.aux_sym_283 X = aux_sym_4518 Finset.univ f := by
    unfold AuxStruct302.aux_sym_283
    simp only [aux_sym_11019, hf]
  rw [aux_sym_2202, aux_sym_9833.finset_card_eq_zero_lem_2 h_step_11735 f hfK _ Finset.univ (Finset.univ.image pos) rfl (Finset.subset_univ _)
    (fun γ _ hγ => ?_), ← aux_sym_9833.finset_eq_lem_154 h_step_11735 f hfK pos Finset.univ (fun i _ j _ h => hpos h)]
  · unfold AuxNs4423.aux_sym_10815
    exact congrArg _ (funext h_step_34814)
  · rw [hf]
    simp only
    have hr : γ ∉ Set.range pos := by
      rintro ⟨α, rfl⟩
      exact hγ (Finset.mem_image_of_mem _ (Finset.mem_univ α))
    rw [AuxNs503.eq_zero_of_alg_hom_nnreal_lem_3 w _ _ (h_step_15267 γ hr)]
    rfl

variable {w} in
def AuxNs4423.aux_sym_8606 {aux_sym_7801 : AuxStruct286} {σ : L ≃ₐ[ℚ] L} {κ : Type} [Fintype κ] [DecidableEq κ] {aux_sym_744 : κ → ℕ → ℝ → ℝ≥0} {β c : ℝ}
    (U : w.AuxNs4423 aux_sym_7801 σ κ aux_sym_744 β c) (sc : AuxStruct286) (o : ℝ) : Prop :=
  ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (aux_sym_4014 : ν → ℕ) [∀ γ, NeZero (aux_sym_4014 γ)] (pos : κ → ν),
    Function.Injective pos → ∀ hN : U.aux_sym_7570 fun α => aux_sym_4014 (pos α),
    ∃ Λ : w.AuxStruct302 sc ν aux_sym_4014 (algHomNnrealDef_2 pos σ aux_sym_744) o,
      (∀ X : ∀ γ, aux_sym_1797 → aux_sym_8728 w.D (aux_sym_4014 γ), AuxNs2909 (fun t α => X (pos α) t) →
        Λ.aux_sym_283 X = U.aux_sym_10815 (fun α => aux_sym_4014 (pos α)) hN fun α => X (pos α)) ∧
      ∀ γ, γ ∉ Set.range pos → Λ.part γ = 0

theorem AuxNs4423.aux_decl_173 {sc aux_sym_7801 : AuxStruct286} {σ : L ≃ₐ[ℚ] L} {κ : Type} [Fintype κ] [DecidableEq κ]
    {aux_sym_744 : κ → ℕ → ℝ → ℝ≥0} {β c : ℝ} (U : w.AuxNs4423 aux_sym_7801 σ κ aux_sym_744 β c) (hω : w.AuxStruct101 sc.ω) (hc : w.aux_sym_9065 ≤ aux_sym_7801.T)
    (h_step_48508 : aux_sym_7801.ω = sc.ω) (hn : aux_sym_7801.n = sc.n) (hτ : aux_sym_7801.τ = sc.τ) (hY : aux_sym_7801.Y = sc.Y) (hT : sc.T ≤ aux_sym_7801.T)
    (hs : ∀ α, AuxNs5949 sc.n (aux_sym_744 α)) (hε : Fintype.card κ * aux_sym_7801.e + sc.e / 2 ≤ 1 / 10)
    (he : 3600 * Fintype.card κ * aux_sym_7801.e ≤ sc.e) (h_step_23409 : Real.log (aux_sym_7801.G / aux_sym_7801.e) ≤ sc.T)
    (h_step_38920 : (Fintype.card κ : ℝ) ≤ Real.exp sc.T)
    (hG : (50 * w.aux_sym_9065 * (Fintype.card κ : ℝ) ^ 2 * sc.T) ^ 2 * aux_sym_7801.G ≤ sc.G) {o : ℝ} (h_step_6791 : o ≤ 1)
    (ho : 1000 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ^ 2 * aux_sym_7801.e * aux_sym_7801.T ^ 2 ≤ o) :
    U.aux_sym_8606 sc o := by
  intro ν _ _ aux_sym_4014 _ pos hpos hN
  exact AuxNs4423.aux_sym_425 w U pos hpos hN hω hc h_step_48508 hn hτ hY hT hs hε he h_step_23409 h_step_38920 hG h_step_6791 ho

end AuxNs1686

end aux_sym_9833.Field.AuxNs305
