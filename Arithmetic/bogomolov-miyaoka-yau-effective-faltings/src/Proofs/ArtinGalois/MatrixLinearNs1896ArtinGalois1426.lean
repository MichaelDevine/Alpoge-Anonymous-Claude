import Proofs.ArtinGalois.MatrixLinearNs1896NormMatrixLinearEq
import Proofs.ArtinGalois.MatrixLinearNs1896SubadditiveTensorNorm

noncomputable section

namespace Arithmetic2.Parshin.MatrixLinearNs1896

open Module CoreArithmeticNs3662 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

section h_step_hyp_27576

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

def artinGaloisDef_1426 (hb : CoreArithmeticValuesNs L t) (a : Ω) : CoreArithmeticNs172 L t :=
  ⟨IntermediateField.adjoin L⟮t⟯ {a},
    IntermediateField.adjoin.finiteDimensional (hb.alg.isAlgebraic a).isIntegral⟩

theorem artin_galois_le_lem_1678 (hb : CoreArithmeticValuesNs L t) (a : Ω) : a ∈ (artinGaloisDef_1426 hb a).1 :=
  IntermediateField.mem_adjoin_simple_self _ a

theorem artin_galois_le_lem_1698 (hb : CoreArithmeticValuesNs L t) {a : Ω} {N : CoreArithmeticNs172 L t} (ha : a ∈ N.1) :
    (artinGaloisDef_1426 hb a).1 ≤ N.1 :=
  IntermediateField.adjoin_simple_le_iff.mpr ha

theorem artin_galois_mem_lem_530 (N : CoreArithmeticNs172 L t) : t ∈ N.1 :=
  N.1.algebraMap_mem (⟨t, IntermediateField.mem_adjoin_simple_self L t⟩ : L⟮t⟯)

theorem surj_iff_lem_22 (N : CoreArithmeticNs172 L t) (c : L) : algebraMap L Ω c ∈ N.1 :=
  N.1.algebraMap_mem (algebraMap L L⟮t⟯ c)

theorem surj_iff_lem_24 (hc : LinearRecurrenceNs64) (hm : ArtinGaloisStruct332 L t) (N : CoreArithmeticNs172 L t) :
    ∃ π : ArtinGaloisDefsNs6 L t → Place L N.1, Function.Surjective π ∧
      (∀ b b', π b = π b' ↔ ArtinGaloisDefsNs6.CombinatoricsGraphNs772 N b b') ∧ MatrixLinearNs232 L N.1 ∧
      ∀ b (a : N.1), (a ∈ (π b).R ↔ b.1 a ≤ 1) := by
  obtain ⟨h_mem_hyp_2336, π, hs, h_step_hyp_50286, h_step_hyp_30152, -⟩ := hm.card_le_lem_860 N
  refine ⟨π, hs, h_step_hyp_50286, h_mem_hyp_2336, fun b a => ?_⟩
  rw [hc.val_fld_892 L N.1 (π b) a]
  by_cases ha : a = 0
  · subst ha
    simp [Place.suppSumProdDef]
  · rw [Place.matrix_linear_iff_lem_570 (π b) ha]
    have hu := (hm.deriv_norm_eventually_lem N b).1
    have h := h_step_hyp_30152 b a
    have e1 : (0 : ℤ) ≤ (π b).nat_deg_exists_lem a ↔ 0 ≤ matrixLinearDef_900 (b.1 a) := by
      rw [h, mul_nonneg_iff_of_pos_right hu]
      exact Int.cast_nonneg_iff.symm
    rw [e1, matrixLinearDef_900, neg_nonneg, Real.log_nonpos_iff (NNReal.coe_nonneg _)]
    exact NNReal.coe_le_one

def IsArtinGaloisIffPred34 (V : ValuationSubring Ω) (N : CoreArithmeticNs172 L t) (b : ArtinGaloisDefsNs6 L t) : Prop :=
  ∀ a ∈ N.1, (b.1 a ≤ 1 ↔ a ∈ V)

theorem artin_galois_exists_lem_844 (hb : CoreArithmeticValuesNs L t) (hc : LinearRecurrenceNs64) (hm : ArtinGaloisStruct332 L t)
    (V : ValuationSubring Ω) (hV : ∀ c : L, algebraMap L Ω c ∈ V) (coeff_ne_zero_of_val_lem : V ≠ ⊤)
    (N : CoreArithmeticNs172 L t) : ∃ b, IsArtinGaloisIffPred34 V N b := by
  obtain ⟨π, hs, -, h_mem_hyp_2336, hr⟩ := surj_iff_lem_24 hc hm N
  have := h_mem_hyp_2336
  let R : ValuationSubring N.1 := V.comap (algebraMap N.1 Ω)
  have h_step_hyp_2792 : ∀ c : L, algebraMap L N.1 c ∈ R := fun c =>
    ValuationSubring.mem_comap.mpr (hV c)
  have h_ne_hyp_14 : R ≠ ⊤ := by
    intro h
    apply coeff_ne_zero_of_val_lem
    have hF : ∀ a : N.1, algebraMap N.1 Ω a ∈ V := fun a => by
      have : a ∈ R := by rw [h]; exact ValuationSubring.mem_top a
      exact ValuationSubring.mem_comap.mp this
    let _ : Algebra N.1 V := ((algebraMap N.1 Ω).codRestrict V hF).toAlgebra
    have : IsScalarTower N.1 V Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have := hb.alg
    have : Algebra.IsAlgebraic N.1 Ω := Algebra.IsAlgebraic.tower_top (K := L⟮t⟯) N.1
    rw [eq_top_iff]
    intro e _
    have hi : IsIntegral N.1 e := (Algebra.IsAlgebraic.isAlgebraic e).isIntegral
    have hi' : IsIntegral V e := hi.tower_top
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi'
    rw [← hy]
    exact y.2
  obtain ⟨b, hb'⟩ := hs ⟨R, h_step_hyp_2792, h_ne_hyp_14⟩
  refine ⟨b, fun a ha => ?_⟩
  rw [← hr b ⟨a, ha⟩, hb']
  exact ValuationSubring.mem_comap

theorem artin_galois_mem_lem_268 (hc : LinearRecurrenceNs64) (hm : ArtinGaloisStruct332 L t) {V : ValuationSubring Ω}
    {N : CoreArithmeticNs172 L t} {b b' : ArtinGaloisDefsNs6 L t} (h : IsArtinGaloisIffPred34 V N b) (h' : IsArtinGaloisIffPred34 V N b') :
    ∀ a ∈ N.1, b.1 a = b'.1 a := by
  obtain ⟨π, -, h_step_hyp_50286, h_mem_hyp_2336, hr⟩ := surj_iff_lem_24 hc hm N
  have := h_mem_hyp_2336
  have e : π b = π b' := by
    apply Place.matrix_linear_eq_lem_12806
    ext x
    rw [hr b x, hr b' x, h x x.2, h' x x.2]
  exact (h_step_hyp_50286 b b').1 e

theorem artin_galois_mem_lem_1390 (hb : CoreArithmeticValuesNs L t) (hc : LinearRecurrenceNs64) (hm : ArtinGaloisStruct332 L t)
    (V : ValuationSubring Ω) (hV : ∀ c : L, algebraMap L Ω c ∈ V) (coeff_ne_zero_of_val_lem : V ≠ ⊤) :
    ∃ v : Valuation Ω ℝ≥0, ∀ (N : CoreArithmeticNs172 L t) (b : ArtinGaloisDefsNs6 L t), IsArtinGaloisIffPred34 V N b →
      ∀ a ∈ N.1, v a = b.1 a := by
  have good := artin_galois_exists_lem_844 hb hc hm V hV coeff_ne_zero_of_val_lem
  choose bN h_le_hyp_5800 using good
  let f : Ω → ℝ≥0 := fun a => (bN (artinGaloisDef_1426 hb a)).1 a
  have key : ∀ (N : CoreArithmeticNs172 L t) (b : ArtinGaloisDefsNs6 L t), IsArtinGaloisIffPred34 V N b → ∀ a ∈ N.1, f a = b.1 a := by
    intro N b h a ha
    exact artin_galois_mem_lem_268 hc hm (h_le_hyp_5800 (artinGaloisDef_1426 hb a))
      (fun x hx => h x (artin_galois_le_lem_1698 hb ha hx)) a (artin_galois_le_lem_1678 hb a)
  have two : ∀ a a' : Ω, ∃ N : CoreArithmeticNs172 L t, a ∈ N.1 ∧ a' ∈ N.1 := by
    intro a a'
    obtain ⟨N', hle, hs, -⟩ := hm.level (artinGaloisDef_1426 hb a) {a'}
    exact ⟨N', hle (artin_galois_le_lem_1678 hb a), hs a' (Finset.mem_singleton_self a')⟩
  refine ⟨{
      toFun := f
      map_zero' := ?_
      map_one' := ?_
      map_mul' := ?_
      map_add_le_max' := ?_ }, ?_⟩
  · rw [key _ _ (h_le_hyp_5800 (artinGaloisDef_1426 hb 0)) 0 (artin_galois_le_lem_1678 hb 0)]
    exact map_zero _
  · rw [key _ _ (h_le_hyp_5800 (artinGaloisDef_1426 hb 1)) 1 (artin_galois_le_lem_1678 hb 1)]
    exact map_one _
  · intro a a'
    obtain ⟨N, ha, ha'⟩ := two a a'
    have hG := h_le_hyp_5800 N
    rw [key N _ hG _ (N.1.mul_mem ha ha'), key N _ hG a ha, key N _ hG a' ha']
    exact map_mul _ _ _
  · intro a a'
    obtain ⟨N, ha, ha'⟩ := two a a'
    have hG := h_le_hyp_5800 N
    rw [key N _ hG _ (N.1.add_mem ha ha'), key N _ hG a ha, key N _ hG a' ha']
    exact Valuation.map_add _ _ _
  · exact key

end h_step_hyp_27576

theorem artin_galois_eq_lem_9240 : IsArtinGaloisEqPred1900 := by
  rintro ⟨hc, hA⟩ L Ω _ _ _ t hb V hV
  have hm := hA.mean L Ω t hb
  by_cases coeff_ne_zero_of_val_lem : V = ⊤
  · obtain ⟨π, hs, -, h_mem_hyp_2336, -⟩ := surj_iff_lem_24 hc hm (artinGaloisDef_1426 hb t)
    have := h_mem_hyp_2336
    have := hc.val_fld_5518 L (artinGaloisDef_1426 hb t).1
    obtain ⟨P⟩ := (inferInstance : Nonempty (Place L (artinGaloisDef_1426 hb t).1))
    obtain ⟨b, -⟩ := hs P
    exact ⟨b, fun a _ => coeff_ne_zero_of_val_lem ▸ ValuationSubring.mem_top a⟩
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := artin_galois_mem_lem_1390 hb hc hm V hV coeff_ne_zero_of_val_lem
  have good := artin_galois_exists_lem_844 hb hc hm V hV coeff_ne_zero_of_val_lem
  obtain ⟨b₀, h₀⟩ := good (artinGaloisDef_1426 hb t)
  have e₀ := core_arithmetic_eq_lem_15176 _ _ h₀
  refine ⟨⟨v, fun c hc0 => ?_, ?_⟩, fun a ha => ?_⟩
  · rw [e₀ _ (surj_iff_lem_22 _ c)]
    exact b₀.2.1 c hc0
  · rcases b₀.2.2 with h | ⟨c, h⟩
    · left
      rw [e₀ _ (artin_galois_mem_lem_530 _)]
      exact h
    · right
      refine ⟨c, ?_⟩
      rw [e₀ _ (IntermediateField.sub_mem _ (artin_galois_mem_lem_530 _) (surj_iff_lem_22 _ c))]
      exact h
  · obtain ⟨b, hG⟩ := good (artinGaloisDef_1426 hb a)
    have e := core_arithmetic_eq_lem_15176 _ _ hG a (artin_galois_le_lem_1678 hb a)
    exact (hG a (artin_galois_le_lem_1678 hb a)).1 (e ▸ ha)

end Arithmetic2.Parshin.MatrixLinearNs1896
