import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace75

noncomputable section
namespace aux_sym_5167.AuxNs99.AuxNs4949
open aux_sym_6463.V WithZero AuxNs2369 AuxNs2369.AuxNs409 AuxNs2369.aux_sym_126 aux_sym_5586
open scoped Classical

namespace DerivationAlgHomNs7
variable {K L : Type} [Field K] [Field L] [Algebra K L]

theorem aux_lem_535 (U : ValuationSubring L) {γ : L} (h : γ ≠ 0) (κ : L) : κ / γ ∈ U ↔ U.valuation κ ≤ U.valuation γ := by
  rw [← U.valuation_le_one_iff, map_div₀, div_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 h))]

theorem aux_sym_302 (U : ValuationSubring L) {η κ γ : L} (n : ℕ) (h : κ ≠ 0) (a : η / κ ^ n ∈ U) (b : κ / γ ∈ U) :
    η / γ ^ n ∈ U := by
  have : η / γ ^ n = η / κ ^ n * (κ / γ) ^ n := by
    rw [div_pow, div_mul_div_cancel₀ (pow_ne_zero _ h)]
  exact this ▸ mul_mem a (pow_mem b n)

theorem ne_zero_of_derivation_sum_lem_2 [IsAlgClosed K] [aux_sym_6047 K L] {Φ : AuxStruct308} {d : Derivation K L L} {S : AuxNs421 Φ d} {m : ℕ}
    {y : Fin m → aux_sym_360 K L} (hy : Function.Injective y) (low : AuxNs1402 S y) (d0 : d ≠ 0) {C : aux_sym_4569 K L} (hC : AuxNs5102 d C)
    {n : ℕ} {η : L} (hη : η ∈ aux_sym_2217 (n • (C + ∑ j, aux_sym_283 (y j)))) (P : aux_sym_360 K L) :
    ∃ κ ≠ 0, AuxNs144 S {z | P.1 z ≤ 1} κ ∧ P.1 (η / κ ^ n) ≤ 1 := by
  obtain ⟨u1, aux_sym_8753, u0⟩ := P.exp_ne_zero_lem_2
  have du := (ne_zero_of_derivation_lem_38 d0 P aux_sym_8753).1
  have e : P.1 (d P.u) = exp (C P) := by rw [hC P, P.aux_eq_lem_12141 du]
  have key : ∀ κ ≠ 0, P.1 κ = exp ((C + ∑ j, aux_sym_283 (y j)) P) → P.1 (η / κ ^ n) ≤ 1 := fun κ aux_sym_5270 hk => by
    rw [map_div₀, map_pow, div_le_one₀ (pow_pos (zero_lt_iff.2 ((map_ne_zero _).2 aux_sym_5270)) _), hk, ← exp_nsmul]
    exact exp_iff_lem_10.1 hη P
  by_cases hP : P ∈ Set.range y
  · obtain ⟨j, rfl⟩ := hP
    refine ⟨_, div_ne_zero du u0, low.2 j _, key _ (div_ne_zero du u0) ?_⟩
    rw [map_div₀, e, u1, ← exp_sub, Finsupp.add_apply, Finsupp.finsetSum_apply,
      Finset.sum_eq_single j (fun i _ ne => Finsupp.single_eq_of_ne (hy.ne ne).symm) (by simp)]
    simp
  · refine ⟨_, du, low.1 P _ (by rw [u1, ← exp_zero, exp_le_exp]; omega), key _ du ?_⟩
    rw [e, Finsupp.add_apply, Finsupp.finsetSum_apply,
      Finset.sum_eq_zero fun i _ => Finsupp.single_eq_of_ne fun c => hP ⟨i, c.symm⟩, add_zero]

end DerivationAlgHomNs7
open DerivationAlgHomNs7

theorem aux_lem_9043 (h : AuxStruct84) : AuxNs4949.AuxNs4199 := by
  intro K L _ _ _ _ _ _ W hW Φ d S m x y ap hg low
  obtain ⟨aux_sym_1303, hs⟩ := (h.basic K L W hW).2.2.2.2 x
  have rat : ∀ V : ValuationSubring L, (∀ a ∈ W, algebraMap K L a ∈ V) → AuxNs243 V := fun V hV q => by
    rw [← map_ratCast (algebraMap K L)]
    exact hV _ (hW q)
  have hU : AuxNs243 (aux_sym_4787 W x) := rat _ fun a => (aux_sym_1303 a).2
  obtain ⟨s, γ, sU, ⟨x₀, m₀, d₀⟩, lw⟩ := h.fld_837 K L Φ d S _ hU
  have d0 : d ≠ 0 := fun e => d₀ (by simp [e])
  obtain ⟨C, hC⟩ := exists_of_derivation_lem_6 d0
  obtain ⟨Δ, good, wi, η, hη, one, all⟩ := h.fld_1049 K L W hW m x y d C ap hg d0 hC
  refine ⟨Δ, good, wi, ?_⟩
  have h_step_18614 : γ ≠ 0 := (lw _ hU sU).1.1
  have aux_sym_4847 : {z | x.1 z ≤ 1 ∧ x.ev z ∈ (W : Set K)} = (aux_sym_4787 W x : Set L) := Set.ext fun z => (hs z).2.1.symm
  have main : η / γ ^ 16 ∈ aux_sym_4787 W x := by
    refine h.fld_1551 K L W hW _ s _ aux_sym_1303 sU ⟨x₀, m₀, alg_hom_iff_lem_7.2 ?_⟩ (fun O o aux_sym_2887 => ?_) fun V sV t mt mv => ?_
    · rintro ⟨c, rfl⟩
      exact d₀ (d.map_algebraMap c)
    · by_cases top : O = ⊤
      · exact top ▸ ValuationSubring.mem_top _
      obtain ⟨P, hP⟩ := aux_lem_11728 O top o
      obtain ⟨κ, aux_sym_5270, un, le⟩ := ne_zero_of_derivation_sum_lem_2 ap.2 low d0 hC hη P
      have aux_sym_2833 : {z | P.1 z ≤ 1} = (O : Set L) := Set.ext fun z => (hP z).symm
      exact aux_sym_302 O 16 aux_sym_5270 ((hP _).2 le) ((aux_lem_535 O h_step_18614 κ).2
        ((h.fld_1007 K L Φ d S O γ κ (lw O (rat O fun a _ => o a) aux_sym_2887).1).1 (aux_sym_2833 ▸ un)))
    · exact aux_sym_302 V.V 16 (h.derive K L W hW d d0 V t mv).1 (all V t mv)
        ((aux_lem_535 _ h_step_18614 _).2 ((lw _ (rat _ fun a => (V.above a).2) sV).2 t mt))
  rw [AuxNs1035, aux_sym_4847, h.fld_1007 K L Φ d S _ γ _ (lw _ hU sU).1,
    ← pow_le_pow_iff_left₀ zero_le zero_le (by omega : 16 ≠ 0), ← map_pow, ← map_pow _ γ]
  rw [map_div₀] at one
  rw [← eq_of_div_eq_one one]
  exact (aux_lem_535 _ (pow_ne_zero _ h_step_18614) _).1 main

end aux_sym_5167.AuxNs99.AuxNs4949
