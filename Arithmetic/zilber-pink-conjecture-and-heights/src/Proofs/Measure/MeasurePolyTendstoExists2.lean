module
public import Proofs.Measure.MeasurePolyFilter6
import Proofs.Topology.TendstoNhdsFilterLe23
import Proofs.General.AuxLeLemmas180

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355
namespace aux_sym_10033
variable {K : Type} [Field K] [Infinite K] {Λ : AuxNs1460 K} {M : aux_sym_3844.{0} K}

namespace aux_sym_8690
theorem aux_exists_lem_167 (S : Set (aux_sym_8690 Λ M)) : ∃ b, IsLUB S b := AuxNs1795.aux_lem_298 S
instance : SupSet (aux_sym_8690 Λ M) := ⟨fun S => (aux_exists_lem_167 S).choose⟩
instance : CompleteLattice (aux_sym_8690 Λ M) := completeLatticeOfSup _ fun S => (aux_exists_lem_167 S).choose_spec
theorem aux_eq_lem_15020 (x y : aux_sym_8690 Λ M) : aux_sym_332 (x ⊔ y) + aux_sym_332 (x ⊓ y) = aux_sym_332 x + aux_sym_332 y :=
  AuxNs1795.aux_eq_lem_15020 isLUB_pair isGLB_pair
set_option linter.unusedSectionVars false in
theorem aux_lem_25534 : StrictMono (aux_sym_332 : aux_sym_8690 Λ M → ℝ) := AuxNs1795.aux_lem_25534
set_option linter.unusedSectionVars false in
set_option linter.unusedVariables false in
theorem aux_lem_20438 (a : ℕ → aux_sym_8690 Λ M) (h : Monotone a) (hb : BddAbove (Set.range fun n => aux_sym_332 (a n))) :
    ∃ b, (∀ n, a n ≤ b) ∧ Tendsto (fun n => aux_sym_332 (a n)) atTop (𝓝 (aux_sym_332 b)) := AuxNs1795.aux_lem_20438 a h
set_option linter.unusedSectionVars false in
set_option linter.unusedVariables false in
theorem tendsto_nhds_le_lem_18 (a : ℕ → aux_sym_8690 Λ M) (h : Antitone a) (hb : BddBelow (Set.range fun n => aux_sym_332 (a n))) :
    ∃ b, (∀ n, b ≤ a n) ∧ Tendsto (fun n => aux_sym_332 (a n)) atTop (𝓝 (aux_sym_332 b)) := AuxNs1795.tendsto_nhds_le_lem_18 a h
private theorem aux_eq_lem_5641 (s : OnePoint K) : (⊥ : aux_sym_8690 Λ M).1 s = ⊥ :=
  le_antisymm (@bot_le (aux_sym_8690 Λ M) _ _ ⟨fun _ => ⊥, AuxNs1795.aux_lem_3718 ⊥⟩ s) bot_le
theorem aux_eq_zero_lem_1615 : aux_sym_332 (⊥ : aux_sym_8690 Λ M) = 0 :=
  (congrArg aux_sym_3844.aux_sym_6360 (aux_eq_lem_5641 _)).trans (aux_sym_7861.val_bot (L := M.Sub Unit))
instance : aux_sym_7861 (aux_sym_8690 Λ M) where
  val := aux_sym_332
  aux_sym_4634 := aux_eq_lem_15020
  strict := aux_lem_25534
  up := aux_lem_20438
  down := tendsto_nhds_le_lem_18
  val_bot := aux_eq_zero_lem_1615

theorem aux_sym_4922 (s : OnePoint K) (x : aux_sym_8690 Λ M) : val (x.1 s) = val x := AuxNs1795.aux_sym_4922 x s
theorem aux_eq_lem_975 (s : OnePoint K) : (⊤ : aux_sym_8690 Λ M).1 s = ⊤ :=
  le_antisymm le_top (@le_top (aux_sym_8690 Λ M) _ _ ⟨fun _ => ⊤, AuxNs1795.aux_lem_3718 ⊤⟩ s)
theorem aux_eq_lem_6889 (s : OnePoint K) : (⊥ : aux_sym_8690 Λ M).1 s = ⊥ := aux_eq_lem_5641 s
theorem aux_sym_10508 : aux_sym_127 (aux_sym_8690 Λ M) = M.aux_sym_127 := congrArg aux_sym_3844.aux_sym_6360 (aux_eq_lem_975 OnePoint.infty)
def ev (s : OnePoint K) : aux_sym_8690 Λ M →o M.Sub Unit := ⟨fun x => x.1 s, fun _ _ h => h s⟩
theorem tendsto_nhds_lem_5 (x y : aux_sym_8690 Λ M) : Tendsto (fun s => val (x.1 s ⊓ y.1 s)) cofinite (𝓝 (val (x ⊓ y))) :=
  AuxNs1795.tendsto_nhds_lem_150 (AuxNs1795.tendsto_nhds_lem_309 isGLB_pair)
theorem aux_iff_lem_1894 (x y : aux_sym_8690 Λ M) (ε : ℝ) : AuxStruct315.aux_decl_247 x y ≤ ε ↔ ∀ s, AuxStruct315.aux_decl_247 (x.1 s) (y.1 s) ≤ ε :=
  by
  have e s : AuxStruct315.aux_decl_247 (x.1 s) (y.1 s) = val x + val y - 2 * val (x.1 s ⊓ y.1 s) := by
    rw [AuxStruct315.aux_eq_lem_1684, aux_sym_4922, aux_sym_4922]
  have : Infinite (OnePoint K) := Infinite.of_injective _ OnePoint.coe_injective
  simp only [AuxStruct315.aux_eq_lem_1684 x, e]
  refine ⟨fun h s => ?_, fun h => le_of_tendsto (((tendsto_nhds_lem_5 x y).const_mul 2).const_sub _) (.of_forall h)⟩
  have := AuxStruct315.aux_le_lem_5883 (le_inf ((inf_le_left : x ⊓ y ≤ x) s) ((inf_le_right : x ⊓ y ≤ y) s))
  rw [aux_sym_4922] at this
  linarith
theorem aux_eq_lem_5225 (f : ℕ) (𝔟 : AuxNs4727 M) (h : 𝔟.AuxNs586) : val (gen Λ f 𝔟 h) = 𝔟.aux_sym_332 :=
  AuxNs1795.aux_eq_lem_13133 (Λ := Λ) 𝔟 f OnePoint.infty
theorem aux_eq_lem_1029 (f : ℕ) {𝔟 h_step_20252 : AuxNs4727 M} (h : 𝔟.AuxNs586) (h' : h_step_20252.AuxNs586) :
    gen Λ f (𝔟.aux_decl_208 h_step_20252) (h.aux_decl_208 h') = gen Λ f 𝔟 h ⊓ gen Λ f h_step_20252 h' :=
  (AuxNs1795.of_tendsto_nhds_lem_25 (x := gen Λ f 𝔟 h) (y := gen Λ f h_step_20252 h') (m := gen Λ f _ (h.aux_decl_208 h'))
    (AuxNs1795.tendsto_nhds_lem_17 h h' f)).unique isGLB_pair
theorem aux_eq_lem_9138 (f : ℕ) {𝔟 h_step_20252 : AuxNs4727 M} (h : 𝔟.AuxNs586) (h' : h_step_20252.AuxNs586) :
    gen Λ f (𝔟.aux_decl_351 h_step_20252) (h.aux_decl_351 h') = gen Λ f 𝔟 h ⊔ gen Λ f h_step_20252 h' :=
  (AuxNs1795.of_tendsto_nhds_lem_2 (x := gen Λ f 𝔟 h) (y := gen Λ f h_step_20252 h') (j := gen Λ f _ (h.aux_decl_351 h'))
    (AuxNs1795.tendsto_nhds_lem_76 h h' f)).unique isLUB_pair
set_option linter.unusedSectionVars false in
theorem aux_lem_31100 (f : ℕ) {𝔟 : AuxNs4727 M} (h : 𝔟.AuxNs586) :
    gen Λ (f + 1) (𝔟.pull Λ) ((𝔟.aux_lem_3952 Λ).2.1.2 h) = gen Λ f 𝔟 h :=
      Subtype.ext (AuxNs1795.aux_eq_lem_11362 𝔟 f)
set_option linter.unusedSectionVars false in
theorem aux_lem_3718 (S : M.Sub Unit) : auxDef_10640 Λ fun _ => S := AuxNs1795.aux_lem_3718 S
def aux_sym_2745 (Λ : AuxNs1460 K) (S : M.Sub Unit) : aux_sym_8690 Λ M := ⟨_, aux_lem_3718 S⟩
theorem aux_eq_lem_15572 (S T : M.Sub Unit) : aux_sym_2745 Λ (S ⊓ T) = aux_sym_2745 Λ S ⊓ aux_sym_2745 Λ T :=
  (AuxNs1795.of_tendsto_nhds_lem_25 (x := aux_sym_2745 Λ S) (y := aux_sym_2745 Λ T) (m := aux_sym_2745 Λ (S ⊓ T))
    (tendsto_const_nhds.congr fun _ => (AuxStruct315.aux_sym_5233 _).symm)).unique isGLB_pair
theorem aux_eq_lem_1901 (S T : M.Sub Unit) : aux_sym_2745 Λ (S ⊔ T) = aux_sym_2745 Λ S ⊔ aux_sym_2745 Λ T :=
  (AuxNs1795.of_tendsto_nhds_lem_2 (x := aux_sym_2745 Λ S) (y := aux_sym_2745 Λ T) (j := aux_sym_2745 Λ (S ⊔ T))
    (tendsto_const_nhds.congr fun _ => (AuxStruct315.aux_sym_5233 _).symm)).unique isLUB_pair
theorem aux_eq_lem_1504 : aux_sym_2745 Λ (⊤ : M.Sub Unit) = ⊤ := le_antisymm le_top fun _ => le_top
theorem aux_eq_lem_16445 : aux_sym_2745 Λ (⊥ : M.Sub Unit) = ⊥ := le_antisymm (fun _ => bot_le) bot_le
def auxDef_12519 (Λ : AuxNs1460 K) (M : aux_sym_3844.{0} K) : BoundedLatticeHom (M.Sub Unit) (aux_sym_8690 Λ M) where
  toFun := aux_sym_2745 Λ
  map_sup' := aux_eq_lem_1901
  map_inf' := aux_eq_lem_15572
  map_top' := aux_eq_lem_1504
  map_bot' := aux_eq_lem_16445

theorem le_of_tendsto_nhds_lem_21 {x y : aux_sym_8690 Λ M} (h : Tendsto (fun s => AuxStruct315.rel (x.1 s) (y.1 s)) cofinite (𝓝 0)) :
    x ≤ y := AuxNs1795.le_of_tendsto_nhds_lem_21 h fun _ => le_rfl
theorem aux_lem_9777 {g : OnePoint K → M.Sub Unit}
    (h : ∀ ε > 0, ∃ c : aux_sym_8690 Λ M, ∀ᶠ s in cofinite, AuxStruct315.aux_decl_247 (c.1 s) (g s) ≤ ε) :
    ∃ c : aux_sym_8690 Λ M, Tendsto (fun s => AuxStruct315.aux_decl_247 (c.1 s) (g s)) cofinite (𝓝 0) :=
  AuxNs1795.aux_lem_9777 h
theorem aux_le_lem_6252 (x y : aux_sym_8690 Λ M) {ε : ℝ} (hε : 0 < ε) : ∃ f 𝔞 𝔟 ha hb,
    AuxStruct315.aux_decl_247 x (gen Λ f 𝔞 ha) ≤ ε ∧ AuxStruct315.aux_decl_247 y (gen Λ f 𝔟 hb) ≤ ε :=
  let ⟨f, 𝔞, 𝔟, ha, hb⟩ := AuxNs1795.aux_exists_lem_287 x y hε
  ⟨f, 𝔞, 𝔟, ha.1, hb.1, (aux_iff_lem_1894 _ _ _).2 ha.2, (aux_iff_lem_1894 _ _ _).2 hb.2⟩

end aux_sym_8690
end aux_sym_10033
end aux_sym_4249
