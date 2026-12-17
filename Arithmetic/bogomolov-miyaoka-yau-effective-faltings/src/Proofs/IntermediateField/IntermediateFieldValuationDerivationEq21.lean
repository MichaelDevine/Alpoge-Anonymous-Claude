import Proofs.IntermediateField.IntermediateFieldDerivationPolyEq6

noncomputable section
namespace aux_sym_5167.AuxNs99.AuxNs1199
open aux_sym_6463.V IsLocalRing Polynomial IntermediateField Module AuxNs2047
open scoped Classical Polynomial.Bivariate
set_option linter.unusedSectionVars false

variable {K L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [aux_sym_6047 K L]
  {W : ValuationSubring K} [H : aux_sym_190 W] {f x y z : L} {U U' : ValuationSubring L} {b b' : AuxNs364 L W} {V : AuxNs5 L W}
  {m : ℕ} {Q : Fin m → aux_sym_360 K L} (ν : AuxNs6813 W f Q)

theorem aux_eq_lem_12414 (hf : Transcendental K f) : aux_decl_481 W f⁻¹ = aux_decl_481 W f := (H.h.closure K L W H.rat f hf).2.2.1

theorem aux_lem_12478 (T : ν.AuxNs627) : ∃ ν' : AuxNs6813 W f⁻¹ Q, ν'.N = ν.N ∧ ν'.aux_sym_6215 = ν.aux_sym_6215 ∧ ν'.AuxNs627 := by
  obtain ⟨ν', h1, h2⟩ := (H.h.exact K L W H.rat f m Q ν).2.2.2
  have u {V : AuxNs5 L W} (hV : V ∈ aux_decl_481 W f) : V.aux_sym_27 f ≠ 0 := by simpa using alg_hom_ne_zero_lem_5 hV 0
  refine ⟨ν', h1, h2, fun b s => ?_, fun b hb => ?_⟩
  · rw [h1, h2] at s
    have hb : b.1 ∈ aux_decl_481 W f := s.elim (ν.on b) fun ⟨j, e⟩ => e ▸ ν.fld_797 j
    obtain ⟨a, a1, o⟩ := T.1 b s
    refine ⟨a⁻¹, by simp [a1], ?_⟩
    lift a to W using (W.valuation_le_one_iff _).1 a1.le
    have a0 : residue W a ≠ 0 := by rw [Ne, residue_eq_zero_iff, W.valuation_lt_one_iff, a1]; exact lt_irrefl _
    have a2 := b.2.2.2 _ a0
    have a3 : algebraMap _ b.1.auxDef_206 (residue W a) ≠ 0 := by simpa using a0
    have aux_sym_6438 := b.1.aux_iff_lem_786.1 (b.1.aux_sym_4371 a ▸ a3)
    rw [alg_hom_eq_lem_328 hb.1] at o
    have f1 := (b.2.1.map_eq_of_sub_lt ((exp_ne_zero_lem_3 o).2.2.trans_eq a2.symm)).trans a2
    rw [map_inv₀, b.1.aux_eq_lem_5028 (aux_eq_lem_12414 (W := W) ν.tr ▸ hb :).1 (aux_sym_85.1 (by simp [aux_sym_6438])), b.1.aux_eq_lem_11444 aux_sym_6438,
      b.1.aux_eq_lem_11444 (b.1.aux_iff_lem_786.1 (u hb)), b.1.aux_sym_4371, inv_sub_inv (u hb) a3, ← o]
    exact aux_lem_32089 (by rw [map_div₀, map_mul, f1, a2, mul_one, div_one, Valuation.map_sub_swap])
  · rw [aux_eq_lem_12414 ν.tr] at hb
    rw [b.1.aux_eq_lem_11444 (b.1.aux_iff_lem_786.1 (u hb)), ← zpow_neg_one, aux_sym_360.aux_eq_lem_11419, neg_one_mul, abs_neg]
    exact T.2 b hb

variable {d : Derivation K L L} {C : aux_sym_4569 K L}

theorem aux_lem_7490 (T : ν.AuxNs627) (hd : d ≠ 0) (hC : AuxNs5102 d C) (hU : AuxNs4698 W U) (s : ∀ x, ¬ AuxNs3684 K U x) :
    ∃ l, AuxStruct27 ν d C (aux_decl_367 W f U) l := by
  rcases U.mem_or_inv_mem f with hr | hr
  · obtain ⟨b, z, a, G, h, c, e⟩ := aux_lem_4759 ν T hU (s _) hr
    exact ⟨_, e ▸ aux_lem_644 ν c T hd hC⟩
  · obtain ⟨ν', h1, h2, T'⟩ := aux_lem_12478 ν T
    obtain ⟨b, z, a, G, h, c, e⟩ := aux_lem_4759 ν' T' hU (s _) hr
    obtain ⟨g1, g2, aux_sym_8244⟩ := aux_lem_644 ν' c T' hd hC
    rw [e, aux_lem_27802 ν.tr hU] at g2 aux_sym_8244
    refine ⟨_, g1, fun P i => g2 P ((aux_lem_27802 ν.tr (aux_lem_22721 W P)).trans i), fun b' hb i => ?_⟩
    rw [← h1, ← h2]
    exact aux_sym_8244 b' (aux_eq_lem_12414 (W := W) ν.tr ▸ hb :) ((aux_lem_27802 ν.tr (aux_lem_11360 b')).trans i)

def auxDef_3906 (V : AuxNs5 L W) (b : AuxNs364 L W) : aux_sym_4569 (ResidueField W) V.auxDef_206 := if h : b.1 = V then aux_sym_283 (h ▸ b.2) else 0

theorem aux_eq_lem_2332 : auxDef_3906 b.1 b' b.2 = if b' = b then 1 else 0 := by
  obtain ⟨V, P⟩ := b
  obtain ⟨V', P'⟩ := b'
  rcases eq_or_ne V' V with rfl | n
  · simp [auxDef_3906, Finsupp.single_apply]
  · simp [auxDef_3906, n]

theorem aux_eq_lem_7007 : (auxDef_3906 V b).degree = if b.1 = V then 1 else 0 := by
  rw [auxDef_3906]; split_ifs <;> simp

theorem sum_eq_lem_707 (T : ν.AuxNs627) (hd : d ≠ 0) (hC : AuxNs5102 d C) : ∃ c : AuxNs4263 W f,
    c.D = C + ∑ j, aux_sym_283 (Q j) + aux_sym_3308 K (d f) ∧ ∀ V ∈ aux_decl_481 W f, (c.E V).degree = 2 * V.g - 2 + ν.aux_sym_2069 V := by
  have (V : AuxNs5 L W) : ∃ δ E, V ∈ aux_decl_481 W f → aux_sym_1806 d f V δ ∧ AuxNs5102 δ E := by
    by_cases hV : V ∈ aux_decl_481 W f
    · obtain ⟨δ, -, D⟩ := eq_of_derivation_lem_187 hd hV
      exact ⟨δ, _, fun _ => ⟨D, (exists_of_derivation_lem_6 D.1).choose_spec⟩⟩
    · exact ⟨0, 0, fun i => (hV i).elim⟩
  choose δ E hE using this
  have g (U) (hU : AuxNs4698 W U) (s) := Classical.epsilon_spec (aux_lem_7490 ν T hd hC hU s)
  refine ⟨⟨fun O => Classical.epsilon (fun l => AuxStruct27 ν d C O l) / d f, _,
    fun V => E V + ∑ b ∈ ν.N, auxDef_3906 V b + ∑ j, auxDef_3906 V (ν.aux_sym_6215 j),
    fun b hb => (g _ (aux_lem_11360 b) (aux_lem_23005 b)).aux_sym_303 ν hd hb rfl, fun P => ?_, fun b hb => ?_⟩,
    rfl, fun V hV => ?_⟩
  · have k := g _ (aux_lem_22721 W P) (aux_lem_33459 W P)
    rw [aux_eq_lem_10546 _ k.ne (aux_ne_zero_lem_975 hd ν.tr), k.aux_sym_7162 P rfl, Finsupp.add_apply, aux_eq_lem_1001]; ring
  · refine Eq.trans ?_ (congrArg Neg.neg ((g _ (aux_lem_11360 b) (aux_lem_23005 b)).closed b hb rfl f _ (hE _ hb).1).2).symm
    simp only [Finsupp.add_apply, Finsupp.finsetSum_apply, aux_eq_lem_2332, (hE _ hb).2 b.2, Finset.sum_ite_eq']
    ring
  · simp only [map_add, map_sum, aux_eq_lem_7007, ((hE V hV).2.aux_decl_273 (hE V hV).1.1).aux_sym_377.1, Finset.sum_boole, add_assoc]
    rfl

end aux_sym_5167.AuxNs99.AuxNs1199

namespace aux_sym_5167.AuxNs99
open AuxNs2047 AuxNs1199

theorem aux_lem_29460 (h : AuxStruct31) : AuxNs6103 := by
  intro K L _ _ _ _ _ _ W hW f m Q ν T d C hd hC
  have := aux_decl_285 L h.toAuxStruct261 hW
  exact ⟨aux_lem_12478 ν T, sum_eq_lem_707 ν T hd hC, fun k η hη U hU s hr => eq_of_sum_lem_4 ν T hd hC hη hU s hr⟩

end aux_sym_5167.AuxNs99
