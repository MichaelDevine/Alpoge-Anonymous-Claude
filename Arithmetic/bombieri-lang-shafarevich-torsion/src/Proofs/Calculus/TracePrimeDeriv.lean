module
public import Proofs.General.AuxLeLemmas21
public import Proofs.NumberField.NumberFieldPlaceMvpoly14
public import Proofs.WittVector.WittNumberFieldPlace

@[expose] public section

namespace aux_sym_5167.V.aux_sym_7037
variable {G : ℕ → ℕ} {P : (ℕ → ℕ) → Prop}

theorem AuxNs5983.at {i : ℕ} (h : AuxNs5983 G^[99 ^ i] P) (hG : aux_sym_8606 G) (j : ℕ) (hij : i ≤ j := by norm_num) : P G^[99 ^ j] :=
  h _ (hG.aux_sym_10940 hij)

theorem AuxNs5983.next {i : ℕ} (h : AuxNs5983 G^[99 ^ i] P) (hG : aux_sym_8606 G) (hi : i ≤ 99 := by norm_num) :
    AuxNs5983 (aux_sym_1727 G)^[99 ^ 0] P := fun _ h' => h _ fun b => (hG.aux_sym_1554 hi b).trans (h' b)

theorem aux_sym_8606.aux_lem_28837 (hG : aux_sym_8606 G) (i : ℕ) (h : ∀ G', Lift G^[99 ^ i] G' → P G') : AuxNs5983 G^[99 ^ (i + 1)] P :=
  fun _ h' => h _ (hG.aux_sym_1034 i h')

theorem aux_sym_8606.aux_lem_2203 (hG : aux_sym_8606 G) (h : ∀ G', AuxNs156 1 G^[99 ^ 0] G' → P G') : AuxNs5983 (aux_sym_7037.aux_sym_1727 G)^[99 ^ 0] P :=
  fun _ h' => h _ ⟨hG, h'⟩

open AuxNs32 in
theorem aux_lem_21601 : auxDef_12623 := by
  intro aux_sym_5779 aux_sym_1762 count dependent relative root base cramer above quot span simple deriv norm relation h_step_41756 etale
    normal minpoly integral aux_sym_2013 G G' hG
  have h₀ := hG.1
  have h₁ := h₀.aux_sym_1727
  have h₂ := h₁.aux_sym_1727
  have am := h₀.aux_lem_28837 0 fun _ h => aux_sym_5779 _ _ h
  have co := h₀.aux_lem_28837 0 fun _ h => count _ _ h
  have de := h₀.aux_lem_28837 1 fun _ h => dependent _ _ h (am.at h₀ 1) (co.at h₀ 1)
  have aux_sym_7136 := h₀.aux_lem_28837 2 fun _ h => relative _ _ h (de.at h₀ 2)
  have aux_sym_5026 := h₁.aux_lem_2203 fun _ h => aux_sym_1762 _ _ h ((am.next h₀).at h₁ 0)
  have no := h₁.aux_lem_2203 fun _ h => normal _ _ h ((am.next h₀).at h₁ 0) ((aux_sym_7136.next h₀).at h₁ 0)
  replace am := (am.next h₀).next h₁
  replace co := (co.next h₀).next h₁
  replace de := (de.next h₀).next h₁
  replace aux_sym_7136 := (aux_sym_7136.next h₀).next h₁
  have aux_sym_8154 := h₂.aux_lem_28837 0 fun _ h => root _ _ h
  have aux_sym_10261 := h₂.aux_lem_28837 1 fun _ h => base _ _ h (aux_sym_8154.at h₂ 1)
  have cr := h₂.aux_lem_28837 0 fun _ h => cramer _ _ h (am.at h₂ 0) (aux_sym_5026.at h₂ 0)
  have aux_sym_1303 := h₂.aux_lem_28837 1 fun _ h => above _ _ h (am.at h₂ 1) (cr.at h₂ 1)
  have aux_sym_7971 := h₂.aux_lem_28837 2 fun _ h => quot _ _ h (aux_sym_5026.at h₂ 2) (de.at h₂ 2) (aux_sym_10261.at h₂ 2) (aux_sym_1303.at h₂ 2)
  have sp := h₂.aux_lem_28837 3 fun _ h =>
    span _ _ h (am.at h₂ 3) (aux_sym_5026.at h₂ 3) (de.at h₂ 3) (cr.at h₂ 3) (aux_sym_1303.at h₂ 3) (aux_sym_7971.at h₂ 3)
  have aux_sym_2891 := h₂.aux_lem_28837 0 fun _ h => simple _ _ h
  have aux_sym_3308 := h₂.aux_lem_28837 1 fun _ h => deriv _ _ h (am.at h₂ 1) (aux_sym_5026.at h₂ 1) (aux_sym_2891.at h₂ 1)
  have nm := h₂.aux_lem_28837 0 fun _ h => norm _ _ h (aux_sym_5026.at h₂ 0)
  have re := h₂.aux_lem_28837 0 fun _ h => relation _ _ h (co.at h₂ 0)
  have aux_sym_4369 := h₂.aux_lem_28837 1 fun _ h => etale _ _ h h_step_41756 (re.at h₂ 1)
  have it := h₂.aux_lem_28837 4 fun _ h => integral _ _ h minpoly (aux_sym_5026.at h₂ 4) (aux_sym_7136.at h₂ 4) (sp.at h₂ 4) (no.at h₂ 4)
  have pr := h₂.aux_lem_28837 0 fun _ h => aux_sym_2013 _ _ h (aux_sym_5026.at h₂ 0) (aux_sym_7136.at h₂ 0)
  exact ⟨(am.next h₂) _ hG.2, (aux_sym_5026.next h₂) _ hG.2, (de.next h₂) _ hG.2, (aux_sym_7136.next h₂) _ hG.2, (aux_sym_7971.next h₂) _ hG.2,
    (sp.next h₂) _ hG.2, (aux_sym_2891.next h₂) _ hG.2, (aux_sym_3308.next h₂) _ hG.2, (nm.next h₂) _ hG.2, (aux_sym_4369.next h₂) _ hG.2,
    (it.next h₂) _ hG.2, (pr.next h₂) _ hG.2⟩

open AuxNs207 in
theorem of_trace_prime_lem (aux_sym_6476 : aux_sym_10678.AuxNs243.AuxNs210) (lattice : aux_sym_10678.Core.matrixDetCardDef)
    (aux_sym_4647 : aux_sym_309.AuxNs770) (denominator : aux_sym_309.auxDef_6669) (aux_sym_7162 : aux_sym_280.AuxNs6245)
    (fixed : AuxNs272.AuxNs229) (aux_sym_4325 : AuxNs272.AuxNs4139) (clear : AuxNs272.wittPrimeCoeffDef_6) (h_step_23878 : aux_sym_286.wittMvpolyIdealDef_8)
    (aux_sym_6581 : ∀ (p : ℕ) [Fact p.Prime], aux_sym_10678.AuxNs5246.auxDef_12423 p (aux_sym_4249.aux_sym_1256.aux_sym_7932 p)) (choice : aux_sym_286.AuxNs6374)
    (height : AuxNs510) (wide : auxDef_11394) (aux_sym_7831 : auxDef_6136) (algebra : auxDef_7171)
    (aux_sym_2069 : AuxNs2467) (aux_sym_2240 : auxDef_8171) (aux_sym_7389 : auxDef_7936)
    (aux_sym_4487 : AuxNs4694) (aux_sym_8214 : AuxNs1132) (merge : AuxNs4001) (aux_sym_2690 : AuxNs6702)
    (input : auxDef_5168) (aux_sym_1628 : AuxNs3555) (aux_sym_5969 : AuxNs3065) (trace : auxDef_8610)
    (weights : AuxNs516) (base : AuxNs494) (aux_sym_9318 : auxDef_2026) (lifts : mvpolyIdealDef_8)
    (cover : AuxNs4566) (aux_sym_5997 : AuxNs6383) (taylor : AuxNs5293)
    (aux_sym_723 : AuxNs3801) (family : AuxNs3755) (aux_sym_10631 : AuxNs1894)
    (classes : AuxNs2632) (count : AuxNs2357) (aux_sym_4531 : primeDef_156) (formula : AuxNs2647)
    (gate : auxDef_12810) : auxDef_499 := by
  intro G G' hG hc
  have h₀ := hG.1
  have h₁ := h₀.aux_sym_1727
  have h₂ := h₁.aux_sym_1727
  have wi := h₀.aux_lem_28837 0 fun _ h => wide _ _ h hc
  have aux_sym_4711 := h₀.aux_lem_28837 0 fun _ h => aux_sym_7831 _ _ h
  have al := h₀.aux_lem_28837 1 fun _ h => algebra aux_sym_6476 _ _ h (aux_sym_4711.at h₀ 1)
  have sp := h₀.aux_lem_28837 0 fun _ h => aux_sym_2069 _ _ h
  have sh := h₀.aux_lem_28837 0 fun _ h => (aux_sym_2240 lattice _ _ h).2
  have st := h₁.aux_lem_2203 fun _ h => aux_sym_7389 aux_sym_4647 _ _ h ((wi.next h₀).at h₁ 0) ((al.next h₀).at h₁ 0)
    ((sh.next h₀).at h₁ 0) ((sp.next h₀).at h₁ 0)
  replace sp := (sp.next h₀).next h₁
  have rj := h₁.aux_lem_2203 fun _ h => aux_sym_5969 _ _ h
  have ws := h₁.aux_lem_2203 fun _ h => weights _ _ h
  have el := h₁.aux_lem_2203 fun _ h => aux_sym_723 clear _ _ h
  have he := h₂.aux_lem_28837 0 fun _ h => height _ _ h
  have re := h₂.aux_lem_28837 0 fun _ h => (aux_sym_2240 lattice _ _ h).1
  have aux_sym_5736 := h₂.aux_lem_28837 0 fun _ h => aux_sym_4487 aux_sym_6476 _ _ h
  have aux_sym_9440 := h₂.aux_lem_28837 1 fun _ h => aux_sym_8214 _ _ h (aux_sym_5736.at h₂ 1) (sp.at h₂ 1) (st.at h₂ 1)
  have aux_sym_5495 := h₂.aux_lem_28837 1 fun _ h => merge aux_sym_4647 denominator _ _ h (re.at h₂ 1)
  have aux_sym_4960 := h₂.aux_lem_28837 0 fun _ h => aux_sym_2690 _ _ h
  have aux_sym_6129 := h₂.aux_lem_28837 0 fun _ h => input aux_sym_6476 _ _ h (sp.at h₂ 0)
  have aux_sym_5026 := h₂.aux_lem_28837 2 fun _ h => aux_sym_1628 denominator _ _ h (aux_sym_9440.at h₂ 2) (aux_sym_5495.at h₂ 2) (aux_sym_4960.at h₂ 2) (aux_sym_6129.at h₂ 2)
    (sp.at h₂ 2) (he.at h₂ 2)
  have tr := h₂.aux_lem_28837 0 fun _ h => trace _ _ h (rj.at h₂ 0)
  have aux_sym_10261 := h₂.aux_lem_28837 0 fun _ h => base _ _ h
  have fd := h₂.aux_lem_28837 1 fun _ h => aux_sym_9318 aux_sym_7162 _ _ h (tr.at h₂ 1)
  have pf := h₂.aux_lem_28837 3 fun _ h => cover lifts _ _ h (ws.at h₂ 3) (aux_sym_10261.at h₂ 3) (fd.at h₂ 3) (aux_sym_5026.at h₂ 3)
  have aux_sym_3724 := h₂.aux_lem_28837 0 fun _ h => aux_sym_5997 fixed aux_sym_4325 _ _ h
  have ta := h₂.aux_lem_28837 1 fun _ h => taylor clear _ _ h (aux_sym_3724.at h₂ 1)
  have fa := h₂.aux_lem_28837 2 fun _ h => family _ _ h (ta.at h₂ 2) (el.at h₂ 2)
  have un := h₂.aux_lem_28837 0 fun _ h => aux_sym_10631 _ _ h
  have cc := h₂.aux_lem_28837 0 fun _ h => classes _ _ h
  have cn := h₂.aux_lem_28837 0 fun _ h => count _ _ h
  have aux_sym_6762 := h₂.aux_lem_28837 1 fun _ h => aux_sym_4531 h_step_23878 aux_sym_6581 _ _ h (un.at h₂ 1)
  have cf := h₂.aux_lem_28837 4 fun _ h => formula _ _ h (fa.at h₂ 4) (cc.at h₂ 4) (cn.at h₂ 4) (pf.at h₂ 4)
  exact ((h₂.aux_lem_28837 5 fun _ h => gate choice _ _ h (aux_sym_6762.at h₂ 5) (cf.at h₂ 5)).next h₂) _ hG.2

open Field in
theorem of_deriv_lem_2 (dual : auxDef_12438) (aux_sym_6266 : AuxNs5957.intermediateFieldDerivationDef_9) (ext : AuxNs5957.intermediateFieldDerivationDef_13)
    (h_step_17585 : AuxNs5957.intermediateFieldDerivationSubmoduleDef) (minor : AuxNs5957.derivationDef_89) (aux_sym_900 : AuxNs6735.matrixDetDef_24)
    (free : AuxNs6735.auxDef_8132) (covers : AuxNs6735.mvpolyPolyDef_6)
    (identities : AuxNs6735.auxDef_6305) (compare : AuxNs296.numberFieldFinrankSumDef_6) (height : AuxNs510)
    (tangent : AuxNs3416) (lift : AuxNs5184) (etale : AuxNs6622) (aux_sym_4530 : AuxNs6691)
    (basis : AuxNs5794) (point : AuxNs6760) (aux_sym_1762 : AuxNs6318) (deriv : AuxNs3016)
    (generator : AuxNs847) (exchange : AuxNs5014) (tree : auxDef_5348)
    (model : AuxNs1354) (gate : auxDef_1600) (choice : AuxNs1143) (root : AuxNs5221)
    (contraction : auxDef_341) (relation : auxDef_8337) (step : auxDef_3836) : auxDef_13895 := by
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
  have ga := h₀.aux_lem_28837 2 fun _ h => gate _ _ h (la.at h₀ 2) (aux_sym_1403.at h₀ 2) (aux_sym_9945.at h₀ 2)
  have aux_sym_8154 := h₀.aux_lem_28837 0 fun _ h => root _ _ h (la.at h₀ 0)
  have co := h₀.aux_lem_28837 1 fun _ h =>
    contraction (choice aux_sym_6266 ext) h_step_17585 minor ext _ _ h (la.at h₀ 1) (de.at h₀ 1) (aux_sym_8154.at h₀ 1)
  have sr := h₀.aux_lem_28837 3 fun _ h => relation compare _ _ h (la.at h₀ 3) (aux_sym_2058.at h₀ 3) (co.at h₀ 3) (ga.at h₀ 3)
  exact ((h₀.aux_lem_28837 4 fun _ h => step (basis dual ext) _ _ h (la.at h₀ 4) (ta.at h₀ 4) (aux_sym_4494.at h₀ 4) (aux_sym_6979.at h₀ 4)
    (sr.at h₀ 4)).next h₀) _ hG.2

open aux_sym_8946 in
theorem aux_lem_4506 (dual : auxDef_12438) (ext : AuxNs5957.intermediateFieldDerivationDef_13) (le : AuxNs296.numberFieldSumDef_6)
    (euler : AuxNs417.auxDef_6606) (sum : AuxNs6103.AuxNs5265) (count : AuxNs6103.numberFieldFinrankAevalDef_3)
    (height : AuxNs510) (tangent : AuxNs3416) (point : Field.AuxNs6760)
    (aux_sym_1762 : Field.AuxNs6318) (frames : auxDef_4750) (quot : auxDef_10179)
    (aux_sym_7738 : auxDef_1643) (aux_sym_7374 : auxDef_11156) (normal : AuxNs971) (aux_sym_10934 : AuxNs1745)
    (aux_sym_3533 : AuxNs5556) (aux_sym_10853 : auxDef_838) (integers : auxDef_12539) (zero : auxDef_9880)
    (aux_sym_4531 : auxDef_12287) (aux_sym_10294 : AuxNs5655) (field : AuxNs5156)
    (aux_sym_5639 : auxDef_11587) (aux_sym_1833 : AuxNs900) (aux_sym_4057 : auxDef_12237) : auxDef_4969 := by
  intro G G' hG (la : AuxNs5983 G^[99 ^ 0] _) (aux_sym_8261 : AuxNs5983 G^[99 ^ 0] _)
  have h₀ := hG.1
  have he := h₀.aux_lem_28837 0 fun _ h => height _ _ h
  have ta := h₀.aux_lem_28837 0 fun _ h => tangent _ _ h
  have aux_sym_6979 := h₀.aux_lem_28837 0 fun _ h => point _ _ h (la.at h₀ 0)
  have aux_sym_2058 := h₀.aux_lem_28837 1 fun _ h => aux_sym_1762 _ _ h (la.at h₀ 1) (he.at h₀ 1)
  have fr := h₀.aux_lem_28837 1 fun _ h => frames le _ _ h (he.at h₀ 1) (ta.at h₀ 1) (aux_sym_8261.at h₀ 1)
  have aux_sym_9137 := h₀.aux_lem_28837 2 fun _ h => quot _ _ h (he.at h₀ 2) (fr.at h₀ 2)
  have pl := h₀.aux_lem_28837 0 fun _ h => aux_sym_7738 _ _ h
  have ho := h₀.aux_lem_28837 0 fun _ h => aux_sym_7374 _ _ h
  have nb := h₀.aux_lem_28837 3 fun _ h => normal euler _ _ h (aux_sym_9137.at h₀ 3) (pl.at h₀ 3) (ho.at h₀ 3)
  have ga := h₀.aux_lem_28837 4 fun _ h => aux_sym_3533 aux_sym_10934 _ _ h (nb.at h₀ 4)
  have aux_sym_7413 := h₀.aux_lem_28837 3 fun _ h => aux_sym_10853 _ _ h (aux_sym_9137.at h₀ 3)
  have it := h₀.aux_lem_28837 4 fun _ h => integers _ _ h (aux_sym_7413.at h₀ 4)
  have nz := h₀.aux_lem_28837 0 fun _ h => zero _ _ h (la.at h₀ 0)
  have aux_sym_10434 := h₀.aux_lem_28837 1 fun _ h => aux_sym_4531 _ _ h (nz.at h₀ 1)
  have hy := h₀.aux_lem_28837 5 fun _ h => aux_sym_10294 _ _ h (aux_sym_10434.at h₀ 5) (ga.at h₀ 5)
  have aux_sym_5926 := h₀.aux_lem_28837 2 fun _ h => field _ _ h (la.at h₀ 2) (aux_sym_2058.at h₀ 2) (fr.at h₀ 2)
  have aux_sym_10091 := h₀.aux_lem_28837 0 fun _ h => aux_sym_5639 _ _ h (la.at h₀ 0)
  have aux_sym_10892 := h₀.aux_lem_28837 3 fun _ h => aux_sym_1833 sum count _ _ h (la.at h₀ 3) (aux_sym_6979.at h₀ 3) (aux_sym_10091.at h₀ 3) (aux_sym_5926.at h₀ 3)
  exact ⟨(fr.next h₀) _ hG.2, (ga.next h₀) _ hG.2, (aux_sym_7413.next h₀) _ hG.2, (it.next h₀) _ hG.2, (hy.next h₀) _ hG.2,
    aux_sym_4057 dual ext _ ((aux_sym_10892.next h₀) _ hG.2)⟩

end aux_sym_5167.V.aux_sym_7037
