import Proofs.IntermediateField.IntermediateFieldValuationMvpolyEqZero3
import Proofs.IntermediateField.IntermediateFieldMvpolyFinrank21

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs4727

open Module AuxNs6291 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

section h_step_24392

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

def intermediateFieldDef_71 (hb : AuxNs311 L t) (a : Ω) : AuxNs345 L t :=
  ⟨IntermediateField.adjoin L⟮t⟯ {a},
    IntermediateField.adjoin.finiteDimensional (hb.alg.isAlgebraic a).isIntegral⟩

theorem aux_mem_lem_1271 (hb : AuxNs311 L t) (a : Ω) : a ∈ (intermediateFieldDef_71 hb a).1 :=
  IntermediateField.mem_adjoin_simple_self _ a

theorem aux_le_lem_4936 (hb : AuxNs311 L t) {a : Ω} {N : AuxNs345 L t} (ha : a ∈ N.1) :
    (intermediateFieldDef_71 hb a).1 ≤ N.1 :=
  IntermediateField.adjoin_simple_le_iff.mpr ha

theorem aux_mem_lem_1099 (N : AuxNs345 L t) : t ∈ N.1 :=
  N.1.algebraMap_mem (⟨t, IntermediateField.mem_adjoin_simple_self L t⟩ : L⟮t⟯)

theorem alg_hom_mem_lem_30 (N : AuxNs345 L t) (c : L) : algebraMap L Ω c ∈ N.1 :=
  N.1.algebraMap_mem (algebraMap L L⟮t⟯ c)

theorem aux_iff_lem_1023 (hc : AuxNs2638) (hm : GaloisFinrankAlgHomStruct L t) (N : AuxNs345 L t) :
    ∃ π : aux_sym_3292 L t → aux_sym_9762 L N.1, Function.Surjective π ∧
      (∀ b b', π b = π b' ↔ aux_sym_3292.aux_sym_7859 N b b') ∧ AuxNs699 L N.1 ∧
      ∀ b (a : N.1), (a ∈ (π b).R ↔ b.1 a ≤ 1) := by
  obtain ⟨h_step_30410, π, hs, h_step_44515, h_step_26621, -⟩ := hm.aux_sym_7738 N
  refine ⟨π, hs, h_step_44515, h_step_30410, fun b a => ?_⟩
  rw [hc.aux_sym_1768 L N.1 (π b) a]
  by_cases ha : a = 0
  · subst ha
    simp [aux_sym_9762.aux_decl_218]
  · rw [aux_sym_9762.aux_iff_lem_967 (π b) ha]
    have hu := (hm.aux_sym_4795 N b).1
    have h := h_step_26621 b a
    have e1 : (0 : ℤ) ≤ (π b).aux_sym_61 a ↔ 0 ≤ aux_sym_6360 (b.1 a) := by
      rw [h, mul_nonneg_iff_of_pos_right hu]
      exact Int.cast_nonneg_iff.symm
    rw [e1, aux_sym_6360, neg_nonneg, Real.log_nonpos_iff (NNReal.coe_nonneg _)]
    exact NNReal.coe_le_one

def auxDef_4186 (V : ValuationSubring Ω) (N : AuxNs345 L t) (b : aux_sym_3292 L t) : Prop :=
  ∀ a ∈ N.1, (b.1 a ≤ 1 ↔ a ∈ V)

theorem exists_of_alg_hom_lem_13 (hb : AuxNs311 L t) (hc : AuxNs2638) (hm : GaloisFinrankAlgHomStruct L t)
    (V : ValuationSubring Ω) (hV : ∀ c : L, algebraMap L Ω c ∈ V) (aux_sym_8036 : V ≠ ⊤)
    (N : AuxNs345 L t) : ∃ b, auxDef_4186 V N b := by
  obtain ⟨π, hs, -, h_step_30410, hr⟩ := aux_iff_lem_1023 hc hm N
  have := h_step_30410
  let R : ValuationSubring N.1 := V.comap (algebraMap N.1 Ω)
  have h_step_2400 : ∀ c : L, algebraMap L N.1 c ∈ R := fun c =>
    ValuationSubring.mem_comap.mpr (hV c)
  have h_step_1793 : R ≠ ⊤ := by
    intro h
    apply aux_sym_8036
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
  obtain ⟨b, hb'⟩ := hs ⟨R, h_step_2400, h_step_1793⟩
  refine ⟨b, fun a ha => ?_⟩
  rw [← hr b ⟨a, ha⟩, hb']
  exact ValuationSubring.mem_comap

theorem aux_eq_lem_3142 (hc : AuxNs2638) (hm : GaloisFinrankAlgHomStruct L t) {V : ValuationSubring Ω}
    {N : AuxNs345 L t} {b b' : aux_sym_3292 L t} (h : auxDef_4186 V N b) (h' : auxDef_4186 V N b') :
    ∀ a ∈ N.1, b.1 a = b'.1 a := by
  obtain ⟨π, -, h_step_44515, h_step_30410, hr⟩ := aux_iff_lem_1023 hc hm N
  have := h_step_30410
  have e : π b = π b' := by
    apply aux_sym_9762.aux_eq_lem_15170
    ext x
    rw [hr b x, hr b' x, h x x.2, h' x x.2]
  exact (h_step_44515 b b').1 e

theorem valuation_nnreal_eq_of_alg_hom_lem (hb : AuxNs311 L t) (hc : AuxNs2638) (hm : GaloisFinrankAlgHomStruct L t)
    (V : ValuationSubring Ω) (hV : ∀ c : L, algebraMap L Ω c ∈ V) (aux_sym_8036 : V ≠ ⊤) :
    ∃ v : Valuation Ω ℝ≥0, ∀ (N : AuxNs345 L t) (b : aux_sym_3292 L t), auxDef_4186 V N b →
      ∀ a ∈ N.1, v a = b.1 a := by
  have good := exists_of_alg_hom_lem_13 hb hc hm V hV aux_sym_8036
  choose bN h_step_20824 using good
  let f : Ω → ℝ≥0 := fun a => (bN (intermediateFieldDef_71 hb a)).1 a
  have key : ∀ (N : AuxNs345 L t) (b : aux_sym_3292 L t), auxDef_4186 V N b → ∀ a ∈ N.1, f a = b.1 a := by
    intro N b h a ha
    exact aux_eq_lem_3142 hc hm (h_step_20824 (intermediateFieldDef_71 hb a))
      (fun x hx => h x (aux_le_lem_4936 hb ha hx)) a (aux_mem_lem_1271 hb a)
  have two : ∀ a a' : Ω, ∃ N : AuxNs345 L t, a ∈ N.1 ∧ a' ∈ N.1 := by
    intro a a'
    obtain ⟨N', hle, hs, -⟩ := hm.level (intermediateFieldDef_71 hb a) {a'}
    exact ⟨N', hle (aux_mem_lem_1271 hb a), hs a' (Finset.mem_singleton_self a')⟩
  refine ⟨{
      toFun := f
      map_zero' := ?_
      map_one' := ?_
      map_mul' := ?_
      map_add_le_max' := ?_ }, ?_⟩
  · rw [key _ _ (h_step_20824 (intermediateFieldDef_71 hb 0)) 0 (aux_mem_lem_1271 hb 0)]
    exact map_zero _
  · rw [key _ _ (h_step_20824 (intermediateFieldDef_71 hb 1)) 1 (aux_mem_lem_1271 hb 1)]
    exact map_one _
  · intro a a'
    obtain ⟨N, ha, ha'⟩ := two a a'
    have hG := h_step_20824 N
    rw [key N _ hG _ (N.1.mul_mem ha ha'), key N _ hG a ha, key N _ hG a' ha']
    exact map_mul _ _ _
  · intro a a'
    obtain ⟨N, ha, ha'⟩ := two a a'
    have hG := h_step_20824 N
    rw [key N _ hG _ (N.1.add_mem ha ha'), key N _ hG a ha, key N _ hG a' ha']
    exact Valuation.map_add _ _ _
  · exact key

end h_step_24392

theorem aux_lem_29254 : auxDef_12015 := by
  rintro ⟨hc, hA⟩ L Ω _ _ _ t hb V hV
  have hm := hA.mean L Ω t hb
  by_cases aux_sym_8036 : V = ⊤
  · obtain ⟨π, hs, -, h_step_30410, -⟩ := aux_iff_lem_1023 hc hm (intermediateFieldDef_71 hb t)
    have := h_step_30410
    have := hc.fld_2430 L (intermediateFieldDef_71 hb t).1
    obtain ⟨P⟩ := (inferInstance : Nonempty (aux_sym_9762 L (intermediateFieldDef_71 hb t).1))
    obtain ⟨b, -⟩ := hs P
    exact ⟨b, fun a _ => aux_sym_8036 ▸ ValuationSubring.mem_top a⟩
  obtain ⟨v, aux_sym_6589⟩ := valuation_nnreal_eq_of_alg_hom_lem hb hc hm V hV aux_sym_8036
  have good := exists_of_alg_hom_lem_13 hb hc hm V hV aux_sym_8036
  obtain ⟨b₀, h₀⟩ := good (intermediateFieldDef_71 hb t)
  have e₀ := aux_sym_6589 _ _ h₀
  refine ⟨⟨v, fun c hc0 => ?_, ?_⟩, fun a ha => ?_⟩
  · rw [e₀ _ (alg_hom_mem_lem_30 _ c)]
    exact b₀.2.1 c hc0
  · rcases b₀.2.2 with h | ⟨c, h⟩
    · left
      rw [e₀ _ (aux_mem_lem_1099 _)]
      exact h
    · right
      refine ⟨c, ?_⟩
      rw [e₀ _ (IntermediateField.sub_mem _ (aux_mem_lem_1099 _) (alg_hom_mem_lem_30 _ c))]
      exact h
  · obtain ⟨b, hG⟩ := good (intermediateFieldDef_71 hb a)
    have e := aux_sym_6589 _ _ hG a (aux_mem_lem_1271 hb a)
    exact (hG a (aux_mem_lem_1271 hb a)).1 (e ▸ ha)

end aux_sym_5167.AuxNs6225.AuxNs4727
