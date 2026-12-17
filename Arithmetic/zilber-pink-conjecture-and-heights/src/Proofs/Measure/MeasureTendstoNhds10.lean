module

public import Proofs.Measure.MeasureMatrixDetLt2
public import Proofs.Measure.MeasureIntegralFilterExists2
import Proofs.Measure.MeasureMatrixTendstoLe6
import Proofs.Measure.MeasureMatrixEventuallyLe3
import Proofs.Measure.MeasureIntegrableIntegralLe42

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355
namespace AuxNs2098
open aux_sym_279
variable {A : aux_sym_279} {σ : AuxNs4239} {d : AuxNs273 A} (R : (aux_sym_376 d σ).Real)

theorem tendsto_nhds_lem_7 (S : ℕ → A.M.Sub Unit) (h : ∀ J, A.AuxNs457 (S J)) :
    R.C.AuxNs94 (R.U (aux_sym_60 S h)) ∧
      Tendsto (fun J => aux_sym_3844.aux_sym_6360 (S J)) σ.𝒰 (𝓝 (R.C.aux_sym_332 (R.U (aux_sym_60 S h)))) := by
  exact ⟨aux_lem_5845 R h, aux_eq_lem_9965 R h ▸ tendsto_nhds_lem_231 S⟩
theorem le_of_tendsto_nhds_lem_2 {S S' : ℕ → A.M.Sub Unit} (h : ∀ J, A.AuxNs457 (S J)) (h' : ∀ J, A.AuxNs457 (S' J))
    (e : Tendsto (fun J => AuxStruct315.rel (S J) (S' J)) σ.𝒰 (𝓝 0)) :
    R.U (aux_sym_60 S h) ≤ R.U (aux_sym_60 S' h') := by
  exact eq_of_tendsto_nhds_lem_14 R h h' e ▸ R.mono (aux_le_lem_37 _ _ fun _ => inf_le_right)
theorem aux_sym_475 {l : AuxNs2098 A σ} (h : l.AuxNs6333) (l' : AuxNs2098 A σ) :
    ∃ l'' : AuxNs2098 A σ, l''.AuxNs6333 ∧ R.U l'' = R.U l ⊔ R.U l' := by
  exact ⟨aux_decl_306 l l', h.mono (aux_le_lem_6672 l l'), aux_eq_lem_4849 R l l'⟩
theorem aux_sym_1234 {l l' : AuxNs2098 A σ} (h : l.AuxNs6333) (h' : l'.AuxNs6333) :
    ∃ l'' : AuxNs2098 A σ, l''.AuxNs6333 ∧ R.U l'' = R.U l ⊓ R.U l' := by
  exact ⟨aux_decl_243 l l', h.aux_decl_243 h', aux_eq_lem_13985 R h h'⟩
theorem AuxNs6333.aux_sym_76 {l : AuxNs2098 A σ} (h : l.AuxNs6333) (ϑ : ℝ) : (aux_sym_76 ϑ l).AuxNs6333 := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨φ - ϑ, by rw [neg_sub', sub_neg_eq_add]; exact (aux_sym_9039 (-φ) ϑ o).2.trans (aux_sym_449 ϑ hφ)⟩
theorem AuxNs6333.aux_sym_192 {l : AuxNs2098 A σ} (h : l.AuxNs6333) (g : ℕ → aux_sym_4202 aux_sym_247) : (aux_sym_192 g l).AuxNs6333 := by
  exact h.imp fun φ hφ => (aux_le_lem_6549 g hφ).trans' (congrArg (AuxNs2098.aux_sym_76 (-φ)) (aux_sym_4827 g)).ge
def aux_decl_252 : Set R.C.X := {x | ∃ l : AuxNs2098 A σ, l.AuxNs6333 ∧ x.pt.1 = R.U l}
private theorem aux_sym_940 : R.C.AuxNs99 {n | ∃ l : AuxNs2098 A σ, l.AuxNs6333 ∧ n = R.U l} := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ⟨_, o, aux_lem_23278, rfl⟩⟩ <;> rintro _ ⟨l, h, rfl⟩
  · exact (h.U R).1
  · exact (h.U R).2.1
  · rintro _ ⟨l', -, rfl⟩
    exact (aux_sym_475 R h l').imp fun _ ⟨h, e⟩ => ⟨h, e.symm⟩
  · rintro _ ⟨l', h', rfl⟩
    exact (aux_sym_1234 R h h').imp fun _ ⟨h, e⟩ => ⟨h, e.symm⟩
  · exact fun ϑ => ⟨_, h.aux_sym_76 (-ϑ), (neg_neg ϑ ▸ R.aux_sym_6494 (-ϑ) l).symm⟩
theorem aux_lem_7471 : AuxNs2133 (closure (aux_decl_252 R)) := by
  exact (aux_sym_940 R).aux_mem_lem_1577
theorem aux_eq_zero_lem_1394 {x : R.C.X} (hx : x ∈ closure (aux_decl_252 R))
    (h0 : R.C.toAuxStruct262.aux_sym_10069 x.pt.1 = 0) :
    x ∈ closure {x' ∈ aux_decl_252 R | R.C.toAuxStruct262.aux_sym_10069 x'.pt.1 = 0} := by
  exact (aux_sym_940 R).aux_eq_zero_lem_1394 hx h0
variable {𝔏 : Type} [aux_sym_7861 𝔏] (𝔘 : aux_sym_7861.AuxNs398 σ.𝒰 (fun _ => A.M.Sub Unit) 𝔏)
include 𝔘 in
theorem aux_eq_lem_14888 : aux_sym_127 𝔏 = 1 := by
  exact tendsto_nhds_unique 𝔘.tendsto_nhds_lem_223 (tendsto_const_nhds.congr fun _ => A.mass.symm)
theorem aux_eq_lem_10231 (S : 𝔏) : ∃ S' : ℕ → A.M.Sub Unit, (∀ J, A.AuxNs457 (S' J)) ∧ 𝔘.cls S' = S := by
  obtain ⟨S₀, rfl⟩ := 𝔘.surj S
  choose S' hw hd using fun J => A.dense Unit (S₀ J) (|σ.u J| + 1)⁻¹ (by positivity)
  refine ⟨S', hw, (AuxStruct315.aux_eq_lem_553 (tendsto_nhds_unique (𝔘.tendsto_nhds_lem_300 S₀ S') ?_)).symm⟩
  refine squeeze_zero' (.of_forall fun J => AuxStruct315.aux_le_lem_7355 _ _) ?_
    (by simpa using σ.tendsto_nhds_lem_10 1)
  filter_upwards [σ.eventually_filter_lt_lem_2] with J aux_sym_5952
  refine (hd J).le.trans ?_
  rw [abs_of_pos aux_sym_5952]
  exact inv_anti₀ aux_sym_5952 (by linarith)
theorem aux_eq_lem_10353 : ∃ aux_sym_2528 : 𝔏 →o R.C.Sub Unit, (∀ S, R.C.AuxNs94 (aux_sym_2528 S)) ∧
    (∀ S, R.C.aux_sym_332 (aux_sym_2528 S) = val S) ∧
    ∀ S (h : ∀ J, A.AuxNs457 (S J)), aux_sym_2528 (𝔘.cls S) = R.U (aux_sym_60 S h) := by
  choose rep hw hc using aux_eq_lem_10231 𝔘
  exact ⟨⟨fun S => R.U (aux_sym_60 (rep S) (hw S)), fun S S' hS => le_of_tendsto_nhds_lem_2 R _ _
    (𝔘.tendsto_nhds_iff_lem_5.1 (by simpa only [hc] using hS))⟩, fun S => aux_lem_5845 R _,
    fun S => (aux_eq_lem_9965 R _).trans ((𝔘.fld_534 _).symm.trans (congrArg val (hc S))),
    fun S h => le_antisymm (le_of_tendsto_nhds_lem_2 R _ _ (𝔘.tendsto_nhds_iff_lem_5.1 (hc _).le))
      (le_of_tendsto_nhds_lem_2 R _ _ (𝔘.tendsto_nhds_iff_lem_5.1 (hc _).ge))⟩
def auxDef_11357 : aux_sym_9762 𝔏 := aux_sym_9762.auxDef_4783 R.C (aux_eq_lem_14888 𝔘) (aux_eq_lem_10353 R 𝔘).choose
  (aux_eq_lem_10353 R 𝔘).choose_spec.1
  (aux_eq_lem_10353 R 𝔘).choose_spec.2.1
private theorem aux_eq_lem_8887 (β : ℝ) (S : 𝔏) : ∃ l, R.C.aux_sym_9569 (-β) ((auxDef_11357 R 𝔘).aux_sym_2528 S) = R.U l := by
  obtain ⟨S', h, rfl⟩ := aux_eq_lem_10231 𝔘 S
  exact ⟨aux_sym_76 β (aux_sym_60 S' h),
    (congrArg _ ((aux_eq_lem_10353 R 𝔘).choose_spec.2.2 S' h)).trans (R.aux_sym_6494 β _).symm⟩
private theorem aux_mem_lem_1935 {y : aux_sym_6440 𝔏} (hy : (Set.range y.step).Finite)
    {r : ℝ} (hr : y.AuxNs381 r) :
    (auxDef_11357 R 𝔘).fld_2693 y ∈ closure (aux_decl_252 R) := by
  have h_step_51810 : ∀ ϑ (l : AuxNs2098 A σ), R.U (aux_sym_76 ϑ l) = R.C.aux_sym_9569 (-ϑ) (R.U l) := R.aux_sym_6494
  have aux_sym_8452 : R.U (o : AuxNs2098 A σ) = R.C.o := R.fld_718
  have lub := (auxDef_11357 R 𝔘).fld_791 y hy
  have lo : R.U (aux_sym_76 (-r) o) ≤ ((auxDef_11357 R 𝔘).fld_2693 y).pt.1 := lub.1 ⟨-r, by
    simp only [hr.low _ le_rfl, (auxDef_11357 R 𝔘).aux_eq_lem_9487, h_step_51810, aux_sym_8452] <;> rfl⟩
  refine (aux_sym_940 R).aux_lem_88 (φ := r) (lub.2 ?_) ⟨_, ⟨_, ⟨r, le_rfl⟩, rfl⟩, lo⟩
    fun b hb => lub.2 ?_ <;> rintro _ ⟨β, rfl⟩
  · show R.C.aux_sym_9569 (-β) ((aux_eq_lem_10353 R 𝔘).choose (y.step β)) ≤ R.C.aux_sym_9569 (-r) R.C.o
    by_cases hβ : β ≤ r
    · obtain ⟨S, h, e⟩ := aux_eq_lem_10231 𝔘 (y.step β)
      rw [← e, (aux_eq_lem_10353 R 𝔘).choose_spec.2.2 S h, ← h_step_51810, ← aux_sym_8452, ← h_step_51810]
      exact R.mono ((aux_sym_449 β (aux_le_lem_6626 h)).trans (aux_le_lem_8669 o hβ))
    · rw [hr.high β (lt_of_not_ge hβ)]
      exact ((congrArg _ (auxDef_11357 R 𝔘).aux_eq_lem_7196).trans (aux_sym_223.aux_eq_lem_13946 _)).le.trans bot_le
  · obtain ⟨l, e⟩ := aux_eq_lem_8887 R 𝔘 β (y.step β)
    obtain ⟨l'', h'', e''⟩ := aux_sym_475 R ⟨r, le_rfl⟩ l
    exact (e.trans_le (le_sup_right.trans e''.ge)).trans (hb _ ⟨l'', h'', rfl⟩ (by
      rw [e'', ← e]
      exact sup_le lo (lub.1 ⟨β, rfl⟩)))
theorem aux_mem_lem_61 (y : aux_sym_6440 𝔏) : (auxDef_11357 R 𝔘).fld_2693 y ∈ closure (aux_decl_252 R) := by
  have cl : IsClosed {y | (auxDef_11357 R 𝔘).fld_2693 y ∈ closure (aux_decl_252 R)} :=
    isClosed_closure.preimage (auxDef_11357 R 𝔘).continuous_fld
  exact cl.closure_subset (Metric.mem_closure_iff.2 fun ε hε =>
    let ⟨z, _, hz, hr, d⟩ := aux_sym_6440.dist_lt_lem y hε; ⟨z, aux_mem_lem_1935 R 𝔘 hz hr, d⟩)
def aux_sym_195 : aux_sym_9762 𝔏 :=
  { auxDef_11357 R 𝔘 with
    B := closure (aux_decl_252 R), aux_sym_571 := aux_lem_7471 R, aux_sym_7501 := aux_mem_lem_61 R 𝔘 }
theorem aux_eq_lem_8129 (S : ℕ → A.M.Sub Unit) (h : ∀ J, A.AuxNs457 (S J)) :
    (aux_sym_195 R 𝔘).aux_sym_2528 (𝔘.cls S) = R.U (aux_sym_60 S h) := by
  exact (aux_eq_lem_10353 R 𝔘).choose_spec.2.2 S h
private theorem aux_eq_lem_13178 (g : ℕ → aux_sym_4202 aux_sym_247) : ∃ γ₀ : 𝔏 →o 𝔏,
    (∀ S, γ₀ (𝔘.cls S) = 𝔘.cls fun J => (A.act.hom (g J)).app Unit (S J)) ∧
    (∀ S, val (γ₀ S) = val S) ∧
      γ₀ ⊤ = ⊤ ∧ ∀ S S', γ₀ (S ⊓ S') = γ₀ S ⊓ γ₀ S' := by
  obtain ⟨F, hF, -⟩ := 𝔘.aux_lem_12589 𝔘 (fun J => (A.act.hom (g J)).app Unit) 1 (.of_forall fun J =>
    ⟨OrderHomClass.mono _, fun S S' _ => by simp only [aux_sym_3844.aux_eq_lem_4150, A.fld_1840, one_mul, le_rfl]⟩)
  refine ⟨F, hF, fun S => ?_, ?_, fun S S' => ?_⟩
  · obtain ⟨S, rfl⟩ := 𝔘.surj S
    simp only [hF, 𝔘.fld_534, aux_sym_3844.aux_eq_lem_4150, A.fld_1840]
  · rw [← 𝔘.aux_sym_3237, hF]
    exact congrArg 𝔘.cls (funext fun J => ((A.act.hom (g J)).app Unit).map_top')
  · obtain ⟨S, rfl⟩ := 𝔘.surj S
    obtain ⟨S', rfl⟩ := 𝔘.surj S'
    simp only [← InfHomClass.map_inf 𝔘.cls, hF]
    exact congrArg 𝔘.cls (funext fun J => InfHomClass.map_inf _ (S J) (S' J))
theorem aux_eq_lem_2706 (a : R.C.AuxStruct247 (ℕ → aux_sym_4202 aux_sym_247)) (ha : ∀ g l, a.app g (R.U l) = R.U (aux_sym_192 g l))
    (g : ℕ → aux_sym_4202 aux_sym_247) :
    ∃ (γ₀ : 𝔏 → 𝔏) (γ : aux_sym_6440 𝔏 → aux_sym_6440 𝔏),
      (∀ S, γ₀ (𝔘.cls S) = 𝔘.cls fun J => (A.act.hom (g J)).app Unit (S J)) ∧
      (∀ y β, (γ y).step β = γ₀ (y.step β)) ∧ Isometry γ ∧
      ∀ y n, (aux_sym_195 R 𝔘).aux_sym_344 (γ y) = a.aux_decl_812 g ((aux_sym_195 R 𝔘).aux_sym_344 y) ∧
        (aux_sym_195 R 𝔘).b (γ y) (a.aux_decl_812 g n) = (aux_sym_195 R 𝔘).b y n := by
  obtain ⟨γ₀, h₀, aux_sym_6589, ht, hi⟩ := aux_eq_lem_13178 𝔘 g
  have h_step_36098 : ∀ S, (aux_sym_195 R 𝔘).aux_sym_2528 (γ₀ S) = a.app g ((aux_sym_195 R 𝔘).aux_sym_2528 S) := fun S => by
    obtain ⟨S, h, rfl⟩ := aux_eq_lem_10231 𝔘 S
    rw [h₀, aux_eq_lem_8129 R 𝔘 _ (fun J => aux_lem_15512 _ (h J)), aux_eq_lem_8129 R 𝔘 S h, ha, aux_lem_5827]
  refine ⟨γ₀, aux_sym_6440.aux_decl_211 γ₀ aux_sym_6589 ht, h₀, fun _ _ => rfl, aux_sym_6440.aux_lem_12860 γ₀ aux_sym_6589 ht hi,
    fun y n => (aux_sym_195 R 𝔘).aux_sym_7223 _ (a.aux_lem_24831 g) _
      (aux_sym_6440.aux_lem_12860 γ₀ aux_sym_6589 ht hi).continuous
      (aux_sym_6440.eq_of_nnreal_lem_495 _ _ _) (fun y => ?_) (fun y hy => ?_) y n⟩
  · rw [aux_sym_6440.aux_sym_2728, aux_sym_6440.aux_sym_2728, aux_sym_6440.aux_eq_lem_4859]
    rfl
  · have hy' : (Set.range (aux_sym_6440.aux_decl_211 γ₀ aux_sym_6589 ht y).step).Finite :=
      (hy.image γ₀).subset (Set.range_subset_iff.2 fun β => ⟨_, ⟨β, rfl⟩, rfl⟩)
    refine AuxNs423.ext (Subtype.ext (a.aux_eq_lem_13191 g
      (fun β => R.C.aux_sym_7336 _ _ ((aux_sym_195 R 𝔘).pure _).1)
      (R.C.fld_1412 _ ((aux_sym_195 R 𝔘).fld_2693 y).pt.2) (R.C.fld_1412 _ ((aux_sym_195 R 𝔘).fld_2693 _).pt.2)
      ((aux_sym_195 R 𝔘).fld_791 y hy) ?_))
    simp only [a.aux_sym_9569 g _ _ ((aux_sym_195 R 𝔘).pure _).1, ← h_step_36098]
    exact (aux_sym_195 R 𝔘).fld_791 _ hy'
theorem aux_mem_lem_758 (a : R.C.AuxStruct247 (ℕ → aux_sym_4202 aux_sym_247)) (ha : ∀ g l, a.app g (R.U l) = R.U (aux_sym_192 g l))
    (g : ℕ → aux_sym_4202 aux_sym_247)
    {x : R.C.X} (hx : x ∈ closure (aux_decl_252 R)) : a.aux_decl_812 g x ∈ closure (aux_decl_252 R) := by
  exact map_mem_closure (a.aux_lem_24831 g).continuous hx fun x ⟨l, hl, e⟩ =>
    ⟨_, hl.aux_sym_192 g, by rw [← ha, ← e]; rfl⟩
end AuxNs2098
end aux_sym_4249
