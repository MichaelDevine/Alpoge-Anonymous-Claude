import Proofs.Calculus.TracePrimeDeriv
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace12

namespace aux_sym_5167.aux_sym_10058.aux_sym_5681.AuxNs3439
open aux_sym_5167.V
open aux_sym_5167.V.aux_sym_7037 (aux_sym_8606 aux_sym_1727 Lift AuxNs156 AuxNs5983 numberFieldDef_146 AuxNs510 AuxNs3416)

def auxDef_499 : Prop := ∀ G G', AuxNs156 3 G G' → auxDef_14062 G → numberFieldMvpolyFinrankDef_95 G'
def auxDef_13895 : Prop := ∀ G G', AuxNs156 1 G G' → AuxNs5983 G aux_sym_7037.AuxNs32.AuxNs263 → AuxNs5983 G numberFieldMvpolyFinrankDef_95 → numberFieldMvpolyCardDef_4 G'
def auxDef_12397 : Prop := ∀ G G', AuxNs156 2 G G' → numberFieldDef_146 G → numberFieldMvpolyCardDef_4 G → numberFieldMvpolyCardDef G'
def auxDef_4969 : Prop := ∀ G G', AuxNs156 1 G G' → AuxNs5983 G aux_sym_7037.AuxNs32.AuxNs263 → AuxNs5983 G numberFieldMvpolyCardDef → AuxNs6293 G'

structure AuxNs4628 : Prop where
  aux_sym_7170 : numberFieldDef_42
  remainder : numberFieldPlaceDef_8
  denominator : AuxNs866
  cancel : numberFieldDef_156
  aux_sym_654 : numberFieldTraceDef
  aux_sym_1740 : numberFieldPlaceFinrankDef_59
  aux_sym_4199 : numberFieldPlaceCardDef
  place : numberFieldPlaceFinsetDef
  choice : AuxNs6374

open aux_sym_7037.AuxNs207 in
theorem of_trace_prime_lem (f : AuxNs4628) (aux_sym_6476 : aux_sym_10678.AuxNs243.AuxNs210) (aux_sym_7162 : aux_sym_280.AuxNs6245) (fixed : AuxNs272.AuxNs229)
    (aux_sym_4325 : AuxNs272.AuxNs4139) (clear : AuxNs272.wittPrimeCoeffDef_6) (h_step_23878 : aux_sym_286.wittMvpolyIdealDef_8)
    (aux_sym_6581 : ∀ (p : ℕ) [Fact p.Prime], aux_sym_10678.AuxNs5246.auxDef_12423 p (aux_sym_4249.aux_sym_1256.aux_sym_7932 p)) (height : AuxNs510)
    (aux_sym_2069 : AuxNs2467) (aux_sym_4487 : AuxNs4694) (aux_sym_2690 : AuxNs6702)
    (input : auxDef_5168) (aux_sym_5969 : AuxNs3065) (trace : auxDef_8610) (weights : AuxNs516)
    (base : AuxNs494) (aux_sym_9318 : auxDef_2026) (aux_sym_5997 : AuxNs6383) (taylor : AuxNs5293)
    (aux_sym_723 : AuxNs3801) (family : AuxNs3755) (aux_sym_10631 : AuxNs1894)
    (classes : AuxNs2632) (count : AuxNs2357) (aux_sym_4531 : primeDef_156) (wide : auxDef_3524)
    (short : AuxNs3437) (algebra : AuxNs3439.auxDef_7171) (aux_sym_7389 : AuxNs3439.auxDef_7936)
    (aux_sym_8214 : AuxNs917) (merge : AuxNs3439.AuxNs4001) (aux_sym_1628 : AuxNs3439.AuxNs3555)
    (lifts : AuxNs3439.mvpolyIdealDef_8) (cover : AuxNs3439.AuxNs4566) (formula : AuxNs3439.AuxNs2647)
    (gate : auxDef_9902) : auxDef_499 := by
  intro G G' hG hc
  have h₀ := hG.1
  have h₁ := h₀.aux_sym_1727
  have h₂ := h₁.aux_sym_1727
  have wi := h₀.aux_lem_28837 0 fun _ h => wide f.aux_sym_7170 _ _ h hc
  have al := h₀.aux_lem_28837 0 fun _ h => algebra aux_sym_6476 _ _ h
  have sp := h₀.aux_lem_28837 0 fun _ h => aux_sym_2069 _ _ h
  have sh := h₀.aux_lem_28837 0 fun _ h => short f.aux_sym_654 f.remainder _ _ h
  have st := h₀.aux_lem_28837 1 fun _ h => aux_sym_7389 f.aux_sym_7170 f.cancel _ _ h (wi.at h₀ 1) (al.at h₀ 1) (sh.at h₀ 1) (sp.at h₀ 1)
  replace st := (st.next h₀).next h₁
  replace sp := (sp.next h₀).next h₁
  have rj := h₁.aux_lem_2203 fun _ h => aux_sym_5969 _ _ h
  have ws := h₁.aux_lem_2203 fun _ h => weights _ _ h
  have el := h₁.aux_lem_2203 fun _ h => aux_sym_723 clear _ _ h
  have he := h₂.aux_lem_28837 0 fun _ h => height _ _ h
  have aux_sym_5736 := h₂.aux_lem_28837 0 fun _ h => aux_sym_4487 aux_sym_6476 _ _ h
  have aux_sym_9440 := h₂.aux_lem_28837 1 fun _ h => aux_sym_8214 f.aux_sym_7170 _ _ h (aux_sym_5736.at h₂ 1) (sp.at h₂ 1) (st.at h₂ 1)
  have aux_sym_5495 := h₂.aux_lem_28837 0 fun _ h => merge f.aux_sym_1740 f.aux_sym_4199 f.place _ _ h
  have aux_sym_4960 := h₂.aux_lem_28837 0 fun _ h => aux_sym_2690 _ _ h
  have aux_sym_6129 := h₂.aux_lem_28837 0 fun _ h => input aux_sym_6476 _ _ h (sp.at h₂ 0)
  have aux_sym_5026 := h₂.aux_lem_28837 2 fun _ h =>
    aux_sym_1628 f.aux_sym_7170 f.denominator _ _ h (aux_sym_9440.at h₂ 2) (aux_sym_5495.at h₂ 2) (aux_sym_4960.at h₂ 2) (aux_sym_6129.at h₂ 2) (he.at h₂ 2)
  have tr := h₂.aux_lem_28837 0 fun _ h => trace _ _ h (rj.at h₂ 0)
  have aux_sym_10261 := h₂.aux_lem_28837 0 fun _ h => base _ _ h
  have fd := h₂.aux_lem_28837 1 fun _ h => aux_sym_9318 aux_sym_7162 _ _ h (tr.at h₂ 1)
  have pf := h₂.aux_lem_28837 3 fun _ h => cover f.aux_sym_7170 lifts _ _ h (ws.at h₂ 3) (aux_sym_10261.at h₂ 3) (fd.at h₂ 3) (aux_sym_5026.at h₂ 3)
  have aux_sym_3724 := h₂.aux_lem_28837 0 fun _ h => aux_sym_5997 fixed aux_sym_4325 _ _ h
  have ta := h₂.aux_lem_28837 1 fun _ h => taylor clear _ _ h (aux_sym_3724.at h₂ 1)
  have fa := h₂.aux_lem_28837 2 fun _ h => family _ _ h (ta.at h₂ 2) (el.at h₂ 2)
  have un := h₂.aux_lem_28837 0 fun _ h => aux_sym_10631 _ _ h
  have cc := h₂.aux_lem_28837 0 fun _ h => classes _ _ h
  have cn := h₂.aux_lem_28837 0 fun _ h => count _ _ h
  have aux_sym_6762 := h₂.aux_lem_28837 1 fun _ h => aux_sym_4531 h_step_23878 aux_sym_6581 _ _ h (un.at h₂ 1)
  have cf := h₂.aux_lem_28837 4 fun _ h => formula f.aux_sym_7170 _ _ h (fa.at h₂ 4) (cc.at h₂ 4) (cn.at h₂ 4) (pf.at h₂ 4)
  exact ((h₂.aux_lem_28837 5 fun _ h => gate f.aux_sym_7170 f.choice _ _ h (aux_sym_6762.at h₂ 5) (cf.at h₂ 5)).next h₂) _ hG.2

open aux_sym_7037.Field in
theorem of_deriv_lem_2 (aux_sym_8186 : numberFieldFinrankLogDef_28) (aux_sym_7170 : numberFieldDef_42) (dual : auxDef_12438) (aux_sym_6266 : AuxNs5957.intermediateFieldDerivationDef_9)
    (ext : AuxNs5957.intermediateFieldDerivationDef_13) (h_step_17585 : AuxNs5957.intermediateFieldDerivationSubmoduleDef) (minor : AuxNs5957.derivationDef_89)
    (aux_sym_900 : AuxNs6735.matrixDetDef_24) (free : AuxNs6735.auxDef_8132) (covers : AuxNs6735.mvpolyPolyDef_6)
    (identities : AuxNs6735.auxDef_6305) (compare : AuxNs296.numberFieldFinrankSumDef_6) (height : AuxNs510)
    (tangent : AuxNs3416) (lift : AuxNs5184) (etale : AuxNs6622) (aux_sym_4530 : AuxNs6691)
    (basis : AuxNs5794) (point : AuxNs6760) (aux_sym_1762 : AuxNs6318) (deriv : AuxNs3016)
    (generator : AuxNs847) (exchange : AuxNs5014) (tree : auxDef_5348)
    (model : AuxNs1354) (choice : AuxNs1143) (root : AuxNs5221) (contraction : auxDef_341)
    (gate : AuxNs3439.auxDef_1600) (relation : AuxNs3439.auxDef_8337) (step : AuxNs3439.auxDef_3836) : auxDef_13895 := by
  intro G G' hG (la : AuxNs5983 G^[99 ^ 0] _) (aux_sym_9945 : AuxNs5983 G^[99 ^ 0] _)
  have h₀ := hG.1
  have he := h₀.aux_lem_28837 0 fun _ h => height _ _ h
  have ta := h₀.aux_lem_28837 0 fun _ h => tangent _ _ h
  have aux_sym_4494 := h₀.aux_lem_28837 0 fun _ h => aux_sym_4530 dual lift etale _ _ h (la.at h₀ 0)
  have aux_sym_6979 := h₀.aux_lem_28837 0 fun _ h => point _ _ h (la.at h₀ 0)
  have aux_sym_2058 := h₀.aux_lem_28837 1 fun _ h => aux_sym_1762 _ _ h (la.at h₀ 1) (he.at h₀ 1)
  have de := h₀.aux_lem_28837 0 fun _ h => deriv _ _ h (la.at h₀ 0)
  have ge := h₀.aux_lem_28837 0 fun _ h => generator _ _ h (la.at h₀ 0)
  have ex := h₀.aux_lem_28837 0 fun _ h => exchange _ _ h (la.at h₀ 0)
  have aux_sym_1403 := h₀.aux_lem_28837 1 fun _ h =>
    model free covers identities (tree aux_sym_900) _ _ h (la.at h₀ 1) (de.at h₀ 1) (ge.at h₀ 1) (ex.at h₀ 1)
  have ga := h₀.aux_lem_28837 2 fun _ h => gate aux_sym_7170 _ _ h (la.at h₀ 2) (aux_sym_1403.at h₀ 2) (aux_sym_9945.at h₀ 2)
  have aux_sym_8154 := h₀.aux_lem_28837 0 fun _ h => root _ _ h (la.at h₀ 0)
  have co := h₀.aux_lem_28837 1 fun _ h =>
    contraction (choice aux_sym_6266 ext) h_step_17585 minor ext _ _ h (la.at h₀ 1) (de.at h₀ 1) (aux_sym_8154.at h₀ 1)
  have sr := h₀.aux_lem_28837 3 fun _ h => relation aux_sym_8186 compare _ _ h (la.at h₀ 3) (aux_sym_2058.at h₀ 3) (co.at h₀ 3) (ga.at h₀ 3)
  exact ((h₀.aux_lem_28837 4 fun _ h => step aux_sym_8186 (basis dual ext) _ _ h (la.at h₀ 4) (ta.at h₀ 4) (aux_sym_4494.at h₀ 4) (aux_sym_6979.at h₀ 4)
    (sr.at h₀ 4)).next h₀) _ hG.2

theorem aux_lem_25772 (aux_sym_8186 : numberFieldFinrankLogDef_28) (aux_sym_5639 : aux_sym_7037.auxDef_9374) (level : auxDef_9135) (final : auxDef_3368) :
    auxDef_12397 := fun G _ h next step =>
  final aux_sym_8186 _ _ ((aux_sym_5639 G h.1).2.2.2.2.2.2.2.2.2.2 1 _ h).2 (level aux_sym_8186 G _ ⟨h.1, fun _ => le_rfl⟩ next step)

theorem aux_lem_4506 (aux_sym_8186 : numberFieldFinrankLogDef_28) (dual : auxDef_12438) (ext : AuxNs5957.intermediateFieldDerivationDef_13) (le : AuxNs296.numberFieldSumDef_6)
    (euler : AuxNs417.auxDef_6606) (sum : AuxNs6103.AuxNs5265) (count : AuxNs6103.numberFieldFinrankAevalDef_3)
    (height : AuxNs510) (tangent : AuxNs3416) (point : aux_sym_7037.Field.AuxNs6760)
    (aux_sym_1762 : aux_sym_7037.Field.AuxNs6318) (aux_sym_7738 : aux_sym_7037.aux_sym_8946.auxDef_1643)
    (aux_sym_7374 : aux_sym_7037.aux_sym_8946.auxDef_11156) (zero : aux_sym_7037.aux_sym_8946.auxDef_9880) (aux_sym_4531 : aux_sym_7037.aux_sym_8946.auxDef_12287)
    (aux_sym_5639 : aux_sym_7037.aux_sym_8946.auxDef_11587) (frames : auxDef_4750) (quot : auxDef_10179) (normal : AuxNs971)
    (aux_sym_3533 : AuxNs5556) (aux_sym_10853 : auxDef_838) (aux_sym_10294 : AuxNs5655) (field : AuxNs5156)
    (aux_sym_1833 : AuxNs900) (aux_sym_4057 : auxDef_12237) : auxDef_4969 := by
  intro G G' hG (la : AuxNs5983 G^[99 ^ 0] _) (aux_sym_8261 : AuxNs5983 G^[99 ^ 0] _)
  have h₀ := hG.1
  have he := h₀.aux_lem_28837 0 fun _ h => height _ _ h
  have ta := h₀.aux_lem_28837 0 fun _ h => tangent _ _ h
  have aux_sym_6979 := h₀.aux_lem_28837 0 fun _ h => point _ _ h (la.at h₀ 0)
  have aux_sym_2058 := h₀.aux_lem_28837 1 fun _ h => aux_sym_1762 _ _ h (la.at h₀ 1) (he.at h₀ 1)
  have fr := h₀.aux_lem_28837 1 fun _ h => frames aux_sym_8186 le _ _ h (he.at h₀ 1) (ta.at h₀ 1) (aux_sym_8261.at h₀ 1)
  have aux_sym_9137 := h₀.aux_lem_28837 2 fun _ h => quot aux_sym_8186 _ _ h (he.at h₀ 2) (fr.at h₀ 2)
  have pl := h₀.aux_lem_28837 0 fun _ h => aux_sym_7738 _ _ h
  have ho := h₀.aux_lem_28837 0 fun _ h => aux_sym_7374 _ _ h
  have nb := h₀.aux_lem_28837 3 fun _ h => normal aux_sym_8186 euler _ _ h (aux_sym_9137.at h₀ 3) (pl.at h₀ 3) (ho.at h₀ 3)
  have ga := h₀.aux_lem_28837 4 fun _ h => aux_sym_3533 aux_sym_8186 _ _ h (nb.at h₀ 4)
  have aux_sym_7413 := h₀.aux_lem_28837 3 fun _ h => aux_sym_10853 aux_sym_8186 _ _ h (aux_sym_9137.at h₀ 3)
  have nz := h₀.aux_lem_28837 0 fun _ h => zero _ _ h (la.at h₀ 0)
  have aux_sym_10434 := h₀.aux_lem_28837 1 fun _ h => aux_sym_4531 _ _ h (nz.at h₀ 1)
  have hy := h₀.aux_lem_28837 5 fun _ h => aux_sym_10294 aux_sym_8186 _ _ h (aux_sym_10434.at h₀ 5) (ga.at h₀ 5)
  have aux_sym_5926 := h₀.aux_lem_28837 2 fun _ h => field aux_sym_8186 _ _ h (la.at h₀ 2) (aux_sym_2058.at h₀ 2) (fr.at h₀ 2)
  have aux_sym_10091 := h₀.aux_lem_28837 0 fun _ h => aux_sym_5639 _ _ h (la.at h₀ 0)
  have aux_sym_10892 := h₀.aux_lem_28837 3 fun _ h =>
    aux_sym_1833 aux_sym_8186 sum count _ _ h (la.at h₀ 3) (aux_sym_6979.at h₀ 3) (aux_sym_10091.at h₀ 3) (aux_sym_5926.at h₀ 3)
  exact ⟨(fr.next h₀) _ hG.2, (ga.next h₀) _ hG.2, (aux_sym_7413.next h₀) _ hG.2, (hy.next h₀) _ hG.2,
    aux_sym_4057 dual ext _ ((aux_sym_10892.next h₀) _ hG.2)⟩

theorem aux_lem_11105 (aux_sym_8186 : numberFieldFinrankLogDef_28) (aux_sym_5639 : aux_sym_7037.auxDef_9374) (base : AuxNs4113) (next : aux_sym_7037.auxDef_11361)
    (size : aux_sym_7037.auxDef_8560) (gate : auxDef_499) (step : auxDef_13895) (aux_sym_7831 : auxDef_12397) (aux_sym_1114 : auxDef_4969) {B : ℕ → ℕ}
    (aux_sym_2185 : auxDef_14062 B) : AuxNs6293 (auxDef_3659 B) := by
  obtain ⟨h₀, hc⟩ := base aux_sym_8186 B aux_sym_2185
  unfold auxDef_3659
  generalize finsetSumDef_54 B = G at h₀ hc
  have up : ∀ i j, AuxNs156 i G (aux_sym_1727^[i + j] G) := (aux_sym_5639 _ h₀).2.2.2.2.2.2.2.2.2.1
  have good : ∀ i, aux_sym_8606 (aux_sym_1727^[i] G) := fun i => by
    induction i with
    | zero => exact h₀
    | succ i ih => rw [Function.iterate_succ_apply']; exact (aux_sym_5639 _ ih).2.2.1
  have mid : ∀ i j, AuxNs156 j (aux_sym_1727^[i] G) (aux_sym_1727^[j + i] G) := fun i j =>
    ⟨good i, fun b => by rw [Function.iterate_add_apply]⟩
  have hs : numberFieldMvpolyCardDef_4 (aux_sym_1727^[4] G) :=
    step _ _ (mid 3 1) (fun _ h => size _ _ ⟨h₀, h⟩) fun _ h => gate _ _ ⟨h₀, h⟩ hc
  have hn : numberFieldDef_146 (aux_sym_1727^[4] G) := next _ _ ((aux_sym_5639 _ h₀).2.2.2.2.2.2.2.2.2.2 0 _ (up 1 3)).1
  exact aux_sym_1114 _ _ (mid 6 1) (fun _ h => size _ _ ⟨h₀, fun b => ((up 3 3).2 b).trans (h b)⟩)
    fun _ h => aux_sym_7831 _ _ ⟨good 4, fun b => ((mid 4 2).2 b).trans (h b)⟩ hn hs

end aux_sym_5167.aux_sym_10058.aux_sym_5681.AuxNs3439
