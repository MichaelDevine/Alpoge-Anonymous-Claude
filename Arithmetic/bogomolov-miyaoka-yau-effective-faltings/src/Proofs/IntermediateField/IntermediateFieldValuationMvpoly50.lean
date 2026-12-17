import Proofs.IntermediateField.IntermediateFieldMvpolyFinrank26
import Proofs.IntermediateField.IntermediateFieldMvpolyFinrankEqZero
import Proofs.IntermediateField.IntermediateFieldValuationAlgHomNeZero
import Proofs.IntermediateField.IntermediateFieldMatrixNnreal7

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs4727

open Module AuxNs6291 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

set_option linter.unusedSectionVars false

namespace aux_sym_141

open Inter

variable {L Ω K F : Type} [Field L] [Field Ω] [Field K] [Field F] [Algebra L Ω] [Algebra Ω K] [Algebra Ω F]
  [Algebra F K] [AuxNs699 Ω F] {t : Ω}

def aux_decl_142 (b : Valuation Ω ℝ≥0) (P : aux_sym_9762 Ω F) (g : F) : ℝ≥0 := b (P.val (g / P.aux_sym_350 ^ P.aux_sym_61 g))

variable (hC : AuxNs2638) {b : Valuation Ω ℝ≥0} {P : aux_sym_9762 Ω F}
include hC

theorem aux_ne_zero_lem_519 {g : F} (hg : g ≠ 0) : aux_decl_142 b P g ≠ 0 := (map_ne_zero b).2 (aux_ne_zero_lem_462 hC P hg).2.2

theorem aux_eq_lem_10503 {g g' : F} (hg : g ≠ 0) (hg' : g' ≠ 0) : aux_decl_142 b P (g * g') = aux_decl_142 b P g * aux_decl_142 b P g' := by
  unfold aux_decl_142
  rw [hC.aux_sym_7194 Ω F P g g' hg hg', zpow_add₀ (P.aux_ne_zero_lem_266 hC.fld_1474), mul_div_mul_comm,
    P.aux_lem_585 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926 (Or.inr (aux_ne_zero_lem_462 hC P hg).2.1.ge)
      (Or.inr (aux_ne_zero_lem_462 hC P hg').2.1.ge), map_mul]

theorem aux_lem_18101 (hm : GaloisFinrankAlgHomStruct L t) {ι : Type} [Fintype ι] {s : ι → F} (hs : s ≠ 0) (P : aux_sym_9762 Ω F) :
    AuxNs46 fun b : aux_sym_3292 L t => aux_sym_6360 (aux_decl_367 s P b.1) := by
  obtain ⟨i, hi, h⟩ := aux_ne_zero_lem_446 hs P
  simp only [aux_decl_367, finset_ne_zero_of_valuation_nnreal_lem_3 _ fun i => P.val (s i / P.aux_sym_350 ^ low s P)]
  exact finset_ne_zero_lem_8 hm _ _ ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, h ▸ (aux_ne_zero_lem_462 hC P hi).2.2⟩⟩
    fun j hj => (Finset.mem_filter.1 hj).2

variable {V : ValuationSubring K} (hV : ∀ a : F, algebraMap F K a ∈ V ↔ P.aux_decl_218 0 a ∧ b (P.val a) ≤ 1)
include hV

theorem le {a g : F} (hg : g ≠ 0) (h : V.valuation (algebraMap F K a) ≤ V.valuation (algebraMap F K g)) :
    P.aux_decl_218 (P.aux_sym_61 g) a ∧ b (P.val (a / P.aux_sym_350 ^ P.aux_sym_61 g)) ≤ aux_decl_142 b P g := by
  obtain ⟨h1, h2⟩ := (hV (a / g)).1 ((V.valuation_le_one_iff _).1 (by
    rw [map_div₀, map_div₀]
    exact div_le_one_of_le₀ h zero_le'))
  refine ⟨by simpa [hg] using P.aux_sym_1014 hC.aux_sym_7194 h1 (b := g) (Or.inr le_rfl), ?_⟩
  rw [← div_mul_div_cancel₀ hg, P.aux_lem_585 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926 h1
    (Or.inr (aux_ne_zero_lem_462 hC P hg).2.1.ge), map_mul]
  exact mul_le_of_le_one_left' h2

theorem eq {g g' : F} (hg : g ≠ 0) (hg' : g' ≠ 0)
    (h : V.valuation (algebraMap F K g) = V.valuation (algebraMap F K g')) :
    P.aux_sym_61 g = P.aux_sym_61 g' ∧ aux_decl_142 b P g = aux_decl_142 b P g' := by
  obtain ⟨a1, a2⟩ := le hC hV hg' h.le
  obtain ⟨aux_sym_8407, aux_sym_6691⟩ := le hC hV hg h.ge
  have e : P.aux_sym_61 g = P.aux_sym_61 g' := le_antisymm ((P.aux_iff_lem_967 hg').1 aux_sym_8407) ((P.aux_iff_lem_967 hg).1 a1)
  exact ⟨e, le_antisymm (by rwa [← e] at a2) (by rwa [e] at aux_sym_6691)⟩

theorem top [IsAlgClosed K] {S : Finset F} (hS : aux_sym_6166 S) : ∃ g, g ≠ 0 ∧ V.valuation (algebraMap F K g) = aux_decl_53 (aux_decl_224 K S) V ∧
    P.aux_sym_61 g = -aux_sym_3308 Ω S P ∧ aux_decl_142 b P g = aux_decl_367 (fun s : S => (s : F)) P b := by
  obtain ⟨g, hg, e⟩ := alg_hom_eq_of_finset_lem_5 (K := K) hS V
  have h0 : g ≠ 0 := fun h => aux_ne_zero_lem_924 (aux_decl_224 K S) V (by simp [← e, h])
  have h1 := fun s : S => le hC hV h0 (e ▸ alg_hom_le_of_finset_lem hS V s.2)
  have h2 : P.aux_sym_61 g = low (fun s : S => (s : F)) P := by
    obtain ⟨i, hi, h⟩ := aux_ne_zero_lem_446 hS.aux_sym_82 P
    exact le_antisymm (h ▸ (P.aux_iff_lem_967 hi).1 (h1 i).1) (aux_le_lem_8135 (s := fun s : S => (s : F)) P (i := ⟨g, hg⟩) h0)
  refine ⟨g, h0, e, by rw [aux_sym_3308, aux_eq_lem_1949 hC hS.aux_sym_82, neg_neg, h2], ?_⟩
  rw [aux_decl_367, ← h2, aux_decl_142]
  exact le_antisymm (Finset.le_sup (f := fun s : S => b (P.val (s / P.aux_sym_350 ^ P.aux_sym_61 g))) (Finset.mem_univ (⟨g, hg⟩ : S)))
    (Finset.sup_le fun s _ => (h1 s).2)

end aux_sym_141

theorem aux_lem_8603 : auxDef_789 := by
  intro ⟨hC, hA⟩ h_step_29643 _ hK L Ω K _ _ _ _ _ t x ht hx B hB F _ _ _ _ _ y hy
  have := hx.closed
  have hm := hA.mean L Ω t ht
  obtain ⟨b₀, -⟩ := h_step_29643 L Ω t ht ⊤ fun _ => trivial
  choose V v1 v2 using hK L Ω K t x ht hx F
  have hD : ∀ N : AuxNs190 K, AuxNs111 L Ω F N → ∃ S T : Finset F, aux_sym_6166 S ∧ aux_sym_6166 T ∧ aux_sym_7859 L Ω N (aux_decl_224 K S - aux_decl_224 K T) := fun _ h => h
  choose! S T hS hT hN using hD
  have ex : ∀ N, AuxNs111 L Ω F N → ∀ P b, ∃ g, g ≠ 0 ∧ (V P b).valuation (algebraMap F K g) = aux_decl_53 N (V P b) ∧
      P.aux_sym_61 g = -(aux_sym_3308 Ω (S N) - aux_sym_3308 Ω (T N)) P ∧ aux_sym_141.aux_decl_142 b.1 P g =
        aux_decl_367 (fun s : S N => (s : F)) P b.1 / aux_decl_367 (fun s : T N => (s : F)) P b.1 := fun N h P b => by
    obtain ⟨g, a0, a1, a2, a3⟩ := aux_sym_141.top hC (v2 P b) (hS N h)
    obtain ⟨g', aux_sym_3389, aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := aux_sym_141.top hC (v2 P b) (hT N h)
    refine ⟨g / g', div_ne_zero a0 aux_sym_3389, by rw [hN N h _ (v1 P b).over, aux_eq_lem_4440, map_div₀, map_div₀, a1, aux_sym_8407], ?_, ?_⟩
    · rw [P.aux_eq_lem_10546 hC.aux_sym_7194 a0 aux_sym_3389, a2, aux_sym_6691, Finsupp.sub_apply]
      ring
    · rw [← a3, ← aux_sym_5404, eq_div_iff (aux_sym_141.aux_ne_zero_lem_519 hC aux_sym_3389), ← aux_sym_141.aux_eq_lem_10503 hC (div_ne_zero a0 aux_sym_3389) aux_sym_3389, div_mul_cancel₀ _ aux_sym_3389]
  refine ⟨fun N => aux_sym_3308 Ω (S N) - aux_sym_3308 Ω (T N),
    fun N P b => aux_decl_367 (fun s : S N => (s : F)) P b.1 / aux_decl_367 (fun s : T N => (s : F)) P b.1, fun N N' N'' h h' e => ?_,
    fun R hR => ?_, fun N h P => ⟨fun b => ?_, ?_⟩, fun N h => ?_, fun N h b a ha => ?_⟩
  · suffices key : ∀ P b, _ ∧ _ from
      ⟨Finsupp.ext fun P => (key P b₀).1, funext fun P => funext fun b => (key P b).2⟩
    intro P b
    obtain ⟨g, a0, a1, a2, a3⟩ := ex N h P b
    obtain ⟨g', aux_sym_3389, aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := ex N' h' P b
    obtain ⟨g'', c0, c1, c2, aux_sym_10146⟩ := ex N'' ((h.add h').congr e) P b
    have := aux_sym_141.eq hC (v2 P b) c0 (mul_ne_zero a0 aux_sym_3389) (by
      rw [c1, e _ (v1 P b).over, aux_lem_32305, map_mul, map_mul, a1, aux_sym_8407])
    rw [hC.aux_sym_7194 Ω F P _ _ a0 aux_sym_3389, aux_sym_141.aux_eq_lem_10503 hC a0 aux_sym_3389, a2, a3, aux_sym_6691, aux_sym_5404, c2, aux_sym_10146, ← neg_add, neg_inj] at this
    exact this
  · suffices key : ∀ P b, _ ∧ _ from
      ⟨Finsupp.ext fun P => (key P b₀).1, fun P b => (key P b).2⟩
    intro P b
    obtain ⟨g, a0, a1, a2, a3⟩ := aux_sym_141.top hC (v2 P b) hR
    obtain ⟨g', aux_sym_3389, aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := ex _ (of_finset_lem_265 hR) P b
    have := aux_sym_141.eq hC (v2 P b) aux_sym_3389 a0 (aux_sym_8407.trans a1.symm)
    rw [a2, a3, aux_sym_6691, aux_sym_5404, neg_inj] at this
    exact this
  · obtain ⟨g, a0, -, -, a3⟩ := ex N h P b
    exact ⟨_, (Inter.aux_ne_zero_lem_462 hC P a0).2.2, a3⟩
  · have := hm.map₂ (· - ·) _ _ (by simp) (aux_sym_141.aux_lem_18101 hC hm (hS N h).aux_sym_82 P) (aux_sym_141.aux_lem_18101 hC hm (hT N h).aux_sym_82 P)
    refine (congrArg AuxNs46 (funext fun b => ?_)).mp this
    beta_reduce
    rw [div_eq_mul_inv, aux_lem_10854 (Inter.ne_zero_of_valuation_nnreal_lem hC (hS N h).aux_sym_82 P _)
      (inv_ne_zero (Inter.ne_zero_of_valuation_nnreal_lem hC (hT N h).aux_sym_82 P _)), aux_eq_lem_503, sub_eq_add_neg]
  · rw [aux_decl_262, aux_sym_9993.right hB (hN N h).aux_sym_378, map_sub, mul_sub, AuxNs84.aux_lem_22815, Int.cast_sub]
    exact congrArg₂ _ (hB.aux_sym_5632 F y hy _ _ (hS N h).aux_sym_82).fibre (hB.aux_sym_5632 F y hy _ _ (hT N h).aux_sym_82).fibre
  · suffices key : ∀ P, _ ∧ _ from
      ⟨(hC.aux_sym_3971 Ω F _ _).2 fun P => (key P).1, fun P => (key P).2⟩
    intro P
    obtain ⟨g, a0, a1, a2, a3⟩ := ex N h P b
    have := aux_sym_141.le hC (v2 P b) a0 (le_of_le_of_eq (ha _ (v1 P b)) a1.symm)
    rw [a3, a2, zpow_neg, div_inv_eq_mul] at this
    exact this

end aux_sym_5167.AuxNs6225.AuxNs4727
