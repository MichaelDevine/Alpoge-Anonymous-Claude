module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618Sum86
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois2216
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisCard
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisLePart2
public import Proofs.ArtinGalois.CombinatoricsGraphNs618LogLePrime
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureNe

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field

namespace ArtinGaloisNs104
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : CombinatoricsGraphNs232 L)

theorem artin_galois_eq_zero_lem_576 {sc' : CoreArithmeticNs3364} {ν : Type} {AlgebraicNumbers : ν → ℕ} [∀ γ, NeZero (AlgebraicNumbers γ)]
    {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (injSumDef_2 : Finset (ν × (L ≃ₐ[ℚ] L)))
    (J : ∀ i : injSumDef_2, w.ConvexMeasureNs1206 sc' i.1.2 (AlgebraicNumbers i.1.1) (a i.1)) {γ : ν} (hγ : ∀ τ', (γ, τ') ∉ injSumDef_2) :
    w.artinGaloisDef_1486 injSumDef_2 J γ = 0 := by
  funext X
  rw [Pi.zero_apply]
  unfold CombinatoricsGraphNs232.artinGaloisDef_1486
  simp only [hγ, dif_neg, not_false_eq_true]
  exact AnalyticZeroFree.convex_measure_eq_zero_lem_460 _

def artinGaloisDef_380 {sc : CoreArithmeticNs3364} {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {b b' : ℕ → ℝ → ℝ≥0} (h : b = b')
    (J : w.ConvexMeasureNs1206 sc β q b) : w.ConvexMeasureNs1206 sc β q b' :=
  h ▸ J

theorem artin_galois_eq_lem_8762 {sc : CoreArithmeticNs3364} {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {b b' : ℕ → ℝ → ℝ≥0} (h : b = b')
    (J : w.ConvexMeasureNs1206 sc β q b) : (artinGaloisDef_380 w h J).Y = J.Y := by
  subst h
  rfl

end ArtinGaloisNs104

namespace CombinatoricsGraphNs232
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : CombinatoricsGraphNs232 L)

theorem ConvexMeasureNs1988.artin_galois_prop_of_card_lem_14 {sc sc' : CoreArithmeticNs3364} {ν : Type} [Fintype ν] [DecidableEq ν] {AlgebraicNumbers : ν → ℕ} [∀ γ, NeZero (AlgebraicNumbers γ)]
    {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (injSumDef_2 : Finset (ν × (L ≃ₐ[ℚ] L))) (ha0 : ∀ i ∉ injSumDef_2, a i = 0)
    (J : ∀ i : injSumDef_2, w.ConvexMeasureNs1206 sc' i.1.2 (AlgebraicNumbers i.1.1) (a i.1)) (hω : w.ArtinGaloisNs846 sc.ω) (hc : w.artinGaloisDef_1328 ≤ sc'.T)
    (h_step_hyp_54782 : sc'.ω = sc.ω) (hn : sc'.n = sc.n) (hτ : sc'.τ = sc.τ) (hY : sc'.Y = sc.Y) (hT : sc.T ≤ sc'.T)
    (hs : ∀ i, ConvexMeasureNs1910 sc.n (a i)) (hε : injSumDef_2.card * sc'.e + sc.e / 2 ≤ 1 / 10)
    (he : 3600 * injSumDef_2.card * sc'.e ≤ sc.e) (h_step_hyp_26470 : Real.log (sc'.G / sc'.e) ≤ sc.T)
    (hN : (injSumDef_2.card : ℝ) ≤ Real.exp sc.T) (hG : (50 * w.artinGaloisDef_1328 * (injSumDef_2.card : ℝ) ^ 2 * sc.T) ^ 2 * sc'.G ≤ sc.G) {o : ℝ} (h_le_hyp_1830 : o ≤ 1)
    (ho : 1000 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ^ 2 * sc'.e * sc'.T ^ 2 ≤ o) :
    ∃ Λ : w.ConvexMeasureNs1988 sc ν AlgebraicNumbers a o, (∀ γ X, Λ.part γ X = w.artinGaloisDef_1486 injSumDef_2 J γ X) ∧
      ∀ γ, (∀ τ', (γ, τ') ∉ injSumDef_2) → Λ.part γ = 0 := by
  classical
  have hfm : ∀ γ, sumDef_86 sc a γ = sumDef_86 sc' a γ := fun γ => by simp only [sumDef_86, hn]
  have hfg : ∀ γ, IsSumEqPred42 sc a γ = IsSumEqPred42 sc' a γ := fun γ => by simp only [IsSumEqPred42, hn]
  have val_fld_2864 : 0 ≤ sc.T := by have := sc.artin_galois_le_lem_1846; linarith
  refine ⟨{ part := fun γ => w.artinGaloisDef_1486 injSumDef_2 J γ
            eqv := fun γ => ?_
            coreArithmeticDef_824 := fun γ X hX => ArtinGaloisNs104.artin_galois_prop_of_card_lem_58 w injSumDef_2 ha0 J hc ho γ hX
            fix := fun γ X hX => ?_
            prop_fld_2346 := fun X hX => w.artin_galois_prop_of_card_lem_24 hω injSumDef_2 ha0 hs J h_step_hyp_54782 hn hτ hY hε he h_step_hyp_26470 hN hG X hX
            prop_fld_1568 := fun γ X hX => by rw [hfm]; exact ArtinGaloisNs104.abs_prop_of_card_lem_2 w injSumDef_2 ha0 J hc ho γ hX
            neg_le := fun γ X hX B hB => by
              rw [hfm]
              exact ArtinGaloisNs104.artin_galois_prop_of_card_lem_64 w injSumDef_2 ha0 J hc ho γ hX B
                (hB.trans (pow_le_pow_left₀ val_fld_2864 hT 2))
            gram := fun γ X hX => by rw [hfg]; exact ArtinGaloisNs104.abs_prop_of_card_lem w injSumDef_2 ha0 J hc ho γ hX
            finrank_abs_zmod_eq_lem := fun γ X hX => by
              rw [← hn, ← hY]
              exact ArtinGaloisNs104.artin_galois_le_of_card_lem_6 w injSumDef_2 ha0 J hc ho γ hX h_le_hyp_1830 }, fun γ X => rfl,
    fun γ hγ => ArtinGaloisNs104.artin_galois_eq_zero_lem_576 w injSumDef_2 J hγ⟩
  · intro g E hE
    unfold CombinatoricsGraphNs232.artinGaloisDef_1486
    rw [abs_eq_lem_178]
    congr 1
    funext τ'
    split_ifs with h
    · exact (J ⟨(γ, τ'), h⟩).eqv g E hE
    · exact convex_measure_eq_zero_lem_972 g
  · intro g hg
    unfold CombinatoricsGraphNs232.artinGaloisDef_1486
    rw [abs_eq_lem_178]
    congr 1
    funext τ'
    split_ifs with h
    · exact (J ⟨(γ, τ'), h⟩).fix X hX g hg
    · exact convex_measure_eq_zero_lem_972 g

open Classical in
def artinGaloisDef_306 {κ ν : Type} (pos : κ → ν) (σ : L ≃ₐ[ℚ] L) (IsComplexAnalyticMemPred2 : κ → ℕ → ℝ → ℝ≥0) :
    ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0 :=
  fun i => if i.2 = σ then Function.extend pos IsComplexAnalyticMemPred2 0 i.1 else 0

end CombinatoricsGraphNs232

namespace ArtinGaloisNs104
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : CombinatoricsGraphNs232 L)

open Classical in
def IsArtinGaloisIffPred122 {κ ν : Type} [Fintype κ] (pos : κ → ν) (σ : L ≃ₐ[ℚ] L) : Finset (ν × (L ≃ₐ[ℚ] L)) :=
  Finset.univ.image fun α => (pos α, σ)

theorem artin_galois_iff_lem_580 {κ ν : Type} [Fintype κ] (pos : κ → ν) (σ : L ≃ₐ[ℚ] L) (i : ν × (L ≃ₐ[ℚ] L)) :
    i ∈ IsArtinGaloisIffPred122 pos σ ↔ ∃ α, (pos α, σ) = i := by
  classical
  unfold IsArtinGaloisIffPred122
  simp only [Finset.mem_image, Finset.mem_univ, true_and]

theorem card_eq_of_inj_lem_2 {κ ν : Type} [Fintype κ] {pos : κ → ν} (hpos : Function.Injective pos)
    (σ : L ≃ₐ[ℚ] L) : (IsArtinGaloisIffPred122 pos σ).card = Fintype.card κ := by
  classical
  unfold IsArtinGaloisIffPred122
  rw [Finset.card_image_of_injective _ fun α α' h => hpos (congrArg Prod.fst h), Finset.card_univ]

theorem artin_galois_eq_of_inj_lem_44 {κ ν : Type} {pos : κ → ν} (hpos : Function.Injective pos) (σ : L ≃ₐ[ℚ] L)
    (IsComplexAnalyticMemPred2 : κ → ℕ → ℝ → ℝ≥0) (α : κ) : CombinatoricsGraphNs232.artinGaloisDef_306 pos σ IsComplexAnalyticMemPred2 (pos α, σ) = IsComplexAnalyticMemPred2 α := by
  unfold CombinatoricsGraphNs232.artinGaloisDef_306
  rw [if_pos rfl]
  exact hpos.extend_apply IsComplexAnalyticMemPred2 0 α

theorem artin_galois_eq_zero_lem_240 {κ ν : Type} [Fintype κ] (pos : κ → ν) (σ : L ≃ₐ[ℚ] L) (IsComplexAnalyticMemPred2 : κ → ℕ → ℝ → ℝ≥0) :
    ∀ i ∉ IsArtinGaloisIffPred122 pos σ, CombinatoricsGraphNs232.artinGaloisDef_306 pos σ IsComplexAnalyticMemPred2 i = 0 := by
  intro i hi
  unfold CombinatoricsGraphNs232.artinGaloisDef_306
  split_ifs with h
  · rw [Function.extend_apply' _ _ _ ?_]
    · rfl
    rintro ⟨α, hα⟩
    exact hi ((artin_galois_iff_lem_580 pos σ i).2 ⟨α, Prod.ext hα h.symm⟩)
  · rfl

def injDef_14 {prop_fld_1632 : CoreArithmeticNs3364} {σ : L ≃ₐ[ℚ] L} {κ : Type} {IsComplexAnalyticMemPred2 : κ → ℕ → ℝ → ℝ≥0} {β c : ℝ}
    (U : w.ArtinGaloisNs2060 prop_fld_1632 σ κ IsComplexAnalyticMemPred2 β c) {ν : Type} {AlgebraicNumbers : ν → ℕ} [∀ γ, NeZero (AlgebraicNumbers γ)] {pos : κ → ν}
    (hpos : Function.Injective pos) (hN : U.ConvexMeasureNs1540 fun α => AlgebraicNumbers (pos α)) (α : κ) (p : ν × (L ≃ₐ[ℚ] L))
    (hp : (pos α, σ) = p) : w.ConvexMeasureNs1206 prop_fld_1632 p.2 (AlgebraicNumbers p.1) (CombinatoricsGraphNs232.artinGaloisDef_306 pos σ IsComplexAnalyticMemPred2 p) := by
  subst hp
  exact artinGaloisDef_380 w (artin_galois_eq_of_inj_lem_44 hpos σ IsComplexAnalyticMemPred2 α).symm (U.IsPolyLtPred α (AlgebraicNumbers (pos α)) (hN α).2.1 (hN α).2.2)

def injDef_64 {prop_fld_1632 : CoreArithmeticNs3364} {σ : L ≃ₐ[ℚ] L} {κ : Type} [Fintype κ] {IsComplexAnalyticMemPred2 : κ → ℕ → ℝ → ℝ≥0} {β c : ℝ}
    (U : w.ArtinGaloisNs2060 prop_fld_1632 σ κ IsComplexAnalyticMemPred2 β c) {ν : Type} {AlgebraicNumbers : ν → ℕ} [∀ γ, NeZero (AlgebraicNumbers γ)] {pos : κ → ν}
    (hpos : Function.Injective pos) (hN : U.ConvexMeasureNs1540 fun α => AlgebraicNumbers (pos α)) :
    ∀ i : IsArtinGaloisIffPred122 pos σ, w.ConvexMeasureNs1206 prop_fld_1632 i.1.2 (AlgebraicNumbers i.1.1) (CombinatoricsGraphNs232.artinGaloisDef_306 pos σ IsComplexAnalyticMemPred2 i.1) := fun i =>
  injDef_14 w U hpos hN ((artin_galois_iff_lem_580 pos σ i.1).1 i.2).choose i.1 ((artin_galois_iff_lem_580 pos σ i.1).1 i.2).choose_spec

theorem artin_galois_eq_of_inj_lem_56 {prop_fld_1632 : CoreArithmeticNs3364} {σ : L ≃ₐ[ℚ] L} {κ : Type} [Fintype κ] {IsComplexAnalyticMemPred2 : κ → ℕ → ℝ → ℝ≥0} {β c : ℝ}
    (U : w.ArtinGaloisNs2060 prop_fld_1632 σ κ IsComplexAnalyticMemPred2 β c) {ν : Type} {AlgebraicNumbers : ν → ℕ} [∀ γ, NeZero (AlgebraicNumbers γ)] {pos : κ → ν}
    (hpos : Function.Injective pos) (hN : U.ConvexMeasureNs1540 fun α => AlgebraicNumbers (pos α)) (α : κ) (h : (pos α, σ) ∈ IsArtinGaloisIffPred122 pos σ) :
    (injDef_64 w U hpos hN ⟨(pos α, σ), h⟩).Y = (U.IsPolyLtPred α (AlgebraicNumbers (pos α)) (hN α).2.1 (hN α).2.2).Y := by
  have key : ∀ (α' : κ) (hp : (pos α', σ) = (pos α, σ)),
      (injDef_14 w U hpos hN α' (pos α, σ) hp).Y = (U.IsPolyLtPred α (AlgebraicNumbers (pos α)) (hN α).2.1 (hN α).2.2).Y := by
    intro α' hp
    obtain rfl : α' = α := hpos (congrArg Prod.fst hp)
    exact artin_galois_eq_lem_8762 w _ _
  exact key _ _

end ArtinGaloisNs104

namespace CombinatoricsGraphNs232
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : CombinatoricsGraphNs232 L)

theorem ArtinGaloisNs2060.lin_indep_exists_lem {sc prop_fld_1632 : CoreArithmeticNs3364} {σ : L ≃ₐ[ℚ] L} {κ : Type} [Fintype κ] [DecidableEq κ]
    {IsComplexAnalyticMemPred2 : κ → ℕ → ℝ → ℝ≥0} {β c : ℝ} (U : w.ArtinGaloisNs2060 prop_fld_1632 σ κ IsComplexAnalyticMemPred2 β c) {ν : Type} [Fintype ν] [DecidableEq ν]
    {AlgebraicNumbers : ν → ℕ} [∀ γ, NeZero (AlgebraicNumbers γ)] (pos : κ → ν) (hpos : Function.Injective pos)
    (hN : U.ConvexMeasureNs1540 fun α => AlgebraicNumbers (pos α)) (hω : w.ArtinGaloisNs846 sc.ω) (hc : w.artinGaloisDef_1328 ≤ prop_fld_1632.T)
    (h_step_hyp_54782 : prop_fld_1632.ω = sc.ω) (hn : prop_fld_1632.n = sc.n) (hτ : prop_fld_1632.τ = sc.τ) (hY : prop_fld_1632.Y = sc.Y) (hT : sc.T ≤ prop_fld_1632.T)
    (hs : ∀ α, ConvexMeasureNs1910 sc.n (IsComplexAnalyticMemPred2 α)) (hε : Fintype.card κ * prop_fld_1632.e + sc.e / 2 ≤ 1 / 10)
    (he : 3600 * Fintype.card κ * prop_fld_1632.e ≤ sc.e) (h_step_hyp_26470 : Real.log (prop_fld_1632.G / prop_fld_1632.e) ≤ sc.T)
    (h_step_hyp_44056 : (Fintype.card κ : ℝ) ≤ Real.exp sc.T)
    (hG : (50 * w.artinGaloisDef_1328 * (Fintype.card κ : ℝ) ^ 2 * sc.T) ^ 2 * prop_fld_1632.G ≤ sc.G) {o : ℝ} (h_le_hyp_1830 : o ≤ 1)
    (ho : 1000 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ^ 2 * prop_fld_1632.e * prop_fld_1632.T ^ 2 ≤ o) :
    ∃ Λ : w.ConvexMeasureNs1988 sc ν AlgebraicNumbers (artinGaloisDef_306 pos σ IsComplexAnalyticMemPred2) o,
      (∀ X : ∀ γ, towerBound → convexMeasureDef_696 w.D (AlgebraicNumbers γ), MatrixLinearNs1134 (fun t α => X (pos α) t) →
        Λ.IsConvexMeasureExistsPred2 X = U.artinGaloisDef_1594 (fun α => AlgebraicNumbers (pos α)) hN fun α => X (pos α)) ∧
      ∀ γ, γ ∉ Set.range pos → Λ.part γ = 0 := by
  classical
  have hcard := ArtinGaloisNs104.card_eq_of_inj_lem_2 (L := L) hpos σ
  have hs' : ∀ i, ConvexMeasureNs1910 sc.n (artinGaloisDef_306 pos σ IsComplexAnalyticMemPred2 i) := by
    intro i
    by_cases hi : i ∈ ArtinGaloisNs104.IsArtinGaloisIffPred122 pos σ
    · obtain ⟨α, rfl⟩ := (ArtinGaloisNs104.artin_galois_iff_lem_580 pos σ i).1 hi
      rw [ArtinGaloisNs104.artin_galois_eq_of_inj_lem_44 hpos σ IsComplexAnalyticMemPred2 α]
      exact hs α
    · rw [ArtinGaloisNs104.artin_galois_eq_zero_lem_240 pos σ IsComplexAnalyticMemPred2 i hi]
      exact ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩
  have h_step_hyp_17306 : ∀ γ, γ ∉ Set.range pos → ∀ τ', (γ, τ') ∉ ArtinGaloisNs104.IsArtinGaloisIffPred122 pos σ := by
    intro γ hγ τ' hm
    obtain ⟨α, hα⟩ := (ArtinGaloisNs104.artin_galois_iff_lem_580 pos σ _).1 hm
    exact hγ ⟨α, congrArg Prod.fst hα⟩
  obtain ⟨Λ, core_arithmetic_le_lem_6836, witt_subspace_eq_zero_lem_174⟩ := ConvexMeasureNs1988.artin_galois_prop_of_card_lem_14 w (ArtinGaloisNs104.IsArtinGaloisIffPred122 pos σ) (ArtinGaloisNs104.artin_galois_eq_zero_lem_240 pos σ IsComplexAnalyticMemPred2)
    (ArtinGaloisNs104.injDef_64 w U hpos hN) hω hc h_step_hyp_54782 hn hτ hY hT hs' (by rw [hcard]; exact hε)
    (by rw [hcard]; exact he) h_step_hyp_26470 (by rw [hcard]; exact h_step_hyp_44056) (by rw [hcard]; exact hG) h_le_hyp_1830 ho
  refine ⟨Λ, fun X hX => ?_, fun γ hγ => witt_subspace_eq_zero_lem_174 γ (h_step_hyp_17306 γ hγ)⟩
  set y : κ → w.W.M.F := fun α => (U.IsPolyLtPred α (AlgebraicNumbers (pos α)) (hN α).2.1 (hN α).2.2).Y (X (pos α)) with hy
  haveI : w.W.IsDense := Ext.artin_galois_eq_lem_1964 w.toConvexMeasureReductionNs.toExt
  have h_det_hyp_82 := (convex_measure_iff_lem_316 (E := fun α => X (pos α))).1 hX
  obtain ⟨𝒦, h_step_hyp_13302, hmem, -⟩ := convex_measure_mem_lem_294 h_det_hyp_82.2 (x := y) fun α =>
    ⟨(U.IsPolyLtPred α (AlgebraicNumbers (pos α)) (hN α).2.1 (hN α).2.2).coreArithmeticDef_824 _ (h_det_hyp_82.1 α),
      (U.IsPolyLtPred α (AlgebraicNumbers (pos α)) (hN α).2.1 (hN α).2.2).fix _ (h_det_hyp_82.1 α)⟩
  set f : ν → w.W.M.F := fun γ => w.artinGaloisDef_1486 (ArtinGaloisNs104.IsArtinGaloisIffPred122 pos σ) (ArtinGaloisNs104.injDef_64 w U hpos hN) γ (X γ)
    with hf
  have h_finrank_le_hyp_114 : ∀ α, f (pos α) = y α := by
    intro α
    have val_fld_5684 : ∀ τ', ((pos α, τ') ∈ ArtinGaloisNs104.IsArtinGaloisIffPred122 pos σ ↔ τ' = σ) := by
      intro τ'
      rw [ArtinGaloisNs104.artin_galois_iff_lem_580]
      constructor
      · rintro ⟨α', h'⟩
        exact (congrArg Prod.snd h').symm
      · rintro rfl
        exact ⟨α, rfl⟩
    show core_arithmetic_prop_lem_1546 Finset.univ _ = y α
    refine (congrArg (core_arithmetic_prop_lem_1546 Finset.univ) (funext fun τ' => ?_)).trans (?_ : core_arithmetic_prop_lem_1546 Finset.univ
      (fun τ' : L ≃ₐ[ℚ] L => if τ' = σ then y α else 0) = y α)
    · by_cases h : τ' = σ
      · subst h
        rw [dif_pos ((val_fld_5684 _).2 rfl), if_pos rfl, ArtinGaloisNs104.artin_galois_eq_of_inj_lem_56]
      · rw [dif_neg (fun h' => h ((val_fld_5684 _).1 h')), if_neg h]
    have hK : ∀ τ' : L ≃ₐ[ℚ] L, (if τ' = σ then y α else 0) ∈ 𝒦 := by
      intro τ'
      split_ifs
      · exact hmem α
      · exact h_step_hyp_13302.zero
    rw [AnalyticZeroFree.card_eq_zero_lem_10 h_step_hyp_13302 _ hK _ Finset.univ {σ} rfl (Finset.subset_univ _)
      (fun i _ hi => if_neg (by simpa using hi))]
    simp [core_arithmetic_prop_lem_1546]
  have hfK : ∀ γ, f γ ∈ 𝒦 := by
    intro γ
    by_cases hγ : γ ∈ Set.range pos
    · obtain ⟨α, rfl⟩ := hγ
      rw [h_finrank_le_hyp_114]
      exact hmem α
    · rw [hf]
      simp only
      rw [ArtinGaloisNs104.artin_galois_eq_zero_lem_576 w _ _ (h_step_hyp_17306 γ hγ)]
      exact h_step_hyp_13302.zero
  have matrix_linear_exists_lem_288 : Λ.IsConvexMeasureExistsPred2 X = core_arithmetic_prop_lem_1546 Finset.univ f := by
    unfold ConvexMeasureNs1988.IsConvexMeasureExistsPred2
    simp only [core_arithmetic_le_lem_6836, hf]
  rw [matrix_linear_exists_lem_288, AnalyticZeroFree.card_eq_zero_lem_10 h_step_hyp_13302 f hfK _ Finset.univ (Finset.univ.image pos) rfl (Finset.subset_univ _)
    (fun γ _ hγ => ?_), ← AnalyticZeroFree.convex_measure_mem_lem_464 h_step_hyp_13302 f hfK pos Finset.univ (fun i _ j _ h => hpos h)]
  · unfold ArtinGaloisNs2060.artinGaloisDef_1594
    exact congrArg _ (funext h_finrank_le_hyp_114)
  · rw [hf]
    simp only
    have hr : γ ∉ Set.range pos := by
      rintro ⟨α, rfl⟩
      exact hγ (Finset.mem_image_of_mem _ (Finset.mem_univ α))
    rw [ArtinGaloisNs104.artin_galois_eq_zero_lem_576 w _ _ (h_step_hyp_17306 γ hr)]
    rfl

variable {w} in
def ArtinGaloisNs2060.CoreArithmeticNs3170 {prop_fld_1632 : CoreArithmeticNs3364} {σ : L ≃ₐ[ℚ] L} {κ : Type} [Fintype κ] [DecidableEq κ] {IsComplexAnalyticMemPred2 : κ → ℕ → ℝ → ℝ≥0} {β c : ℝ}
    (U : w.ArtinGaloisNs2060 prop_fld_1632 σ κ IsComplexAnalyticMemPred2 β c) (sc : CoreArithmeticNs3364) (o : ℝ) : Prop :=
  ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (AlgebraicNumbers : ν → ℕ) [∀ γ, NeZero (AlgebraicNumbers γ)] (pos : κ → ν),
    Function.Injective pos → ∀ hN : U.ConvexMeasureNs1540 fun α => AlgebraicNumbers (pos α),
    ∃ Λ : w.ConvexMeasureNs1988 sc ν AlgebraicNumbers (artinGaloisDef_306 pos σ IsComplexAnalyticMemPred2) o,
      (∀ X : ∀ γ, towerBound → convexMeasureDef_696 w.D (AlgebraicNumbers γ), MatrixLinearNs1134 (fun t α => X (pos α) t) →
        Λ.IsConvexMeasureExistsPred2 X = U.artinGaloisDef_1594 (fun α => AlgebraicNumbers (pos α)) hN fun α => X (pos α)) ∧
      ∀ γ, γ ∉ Set.range pos → Λ.part γ = 0

theorem ArtinGaloisNs2060.IsMatrixLinearPropPred {sc prop_fld_1632 : CoreArithmeticNs3364} {σ : L ≃ₐ[ℚ] L} {κ : Type} [Fintype κ] [DecidableEq κ]
    {IsComplexAnalyticMemPred2 : κ → ℕ → ℝ → ℝ≥0} {β c : ℝ} (U : w.ArtinGaloisNs2060 prop_fld_1632 σ κ IsComplexAnalyticMemPred2 β c) (hω : w.ArtinGaloisNs846 sc.ω) (hc : w.artinGaloisDef_1328 ≤ prop_fld_1632.T)
    (h_step_hyp_54782 : prop_fld_1632.ω = sc.ω) (hn : prop_fld_1632.n = sc.n) (hτ : prop_fld_1632.τ = sc.τ) (hY : prop_fld_1632.Y = sc.Y) (hT : sc.T ≤ prop_fld_1632.T)
    (hs : ∀ α, ConvexMeasureNs1910 sc.n (IsComplexAnalyticMemPred2 α)) (hε : Fintype.card κ * prop_fld_1632.e + sc.e / 2 ≤ 1 / 10)
    (he : 3600 * Fintype.card κ * prop_fld_1632.e ≤ sc.e) (h_step_hyp_26470 : Real.log (prop_fld_1632.G / prop_fld_1632.e) ≤ sc.T)
    (h_step_hyp_44056 : (Fintype.card κ : ℝ) ≤ Real.exp sc.T)
    (hG : (50 * w.artinGaloisDef_1328 * (Fintype.card κ : ℝ) ^ 2 * sc.T) ^ 2 * prop_fld_1632.G ≤ sc.G) {o : ℝ} (h_le_hyp_1830 : o ≤ 1)
    (ho : 1000 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ^ 2 * prop_fld_1632.e * prop_fld_1632.T ^ 2 ≤ o) :
    U.CoreArithmeticNs3170 sc o := by
  intro ν _ _ AlgebraicNumbers _ pos hpos hN
  exact ArtinGaloisNs2060.lin_indep_exists_lem w U pos hpos hN hω hc h_step_hyp_54782 hn hτ hY hT hs hε he h_step_hyp_26470 h_step_hyp_44056 hG h_le_hyp_1830 ho

end CombinatoricsGraphNs232

end AnalyticZeroFree.Field.Quantitative
