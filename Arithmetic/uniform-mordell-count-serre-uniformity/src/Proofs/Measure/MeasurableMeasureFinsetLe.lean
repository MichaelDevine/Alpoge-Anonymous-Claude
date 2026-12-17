module

public import Proofs.General.AuxModule58

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs325

variable {Γ Δ Θ : Type}

theorem aux_sym_9130 (A : aux_sym_1797 → Prop) : 0 ≤ aux_sym_297 A := measureReal_nonneg
theorem aux_sym_607 (A : aux_sym_1797 → Prop) : aux_sym_297 A ≤ 1 := measureReal_le_one
theorem aux_le_lem_3747 {A B : aux_sym_1797 → Prop} (h : ∀ ω, A ω → B ω) : aux_sym_297 A ≤ aux_sym_297 B := measureReal_mono h
theorem aux_eq_lem_4678 {A B : aux_sym_1797 → Prop} (h : ∀ ω, A ω ↔ B ω) : aux_sym_297 A = aux_sym_297 B := congrArg aux_sym_297 (funext fun ω => propext (h ω))
theorem aux_eq_zero_lem_490 {A : aux_sym_1797 → Prop} (h : ∀ ω, ¬A ω) : aux_sym_297 A = 0 := by
  rw [aux_sym_297, show {ω | A ω} = ∅ from Set.eq_empty_of_forall_notMem h, measureReal_empty]
theorem aux_eq_lem_11241 : aux_sym_297 (fun _ => True) = 1 := by simp [aux_sym_297]
theorem aux_le_lem_3536 {A B : aux_sym_1797 → Prop} {τ : ℝ} (hB : aux_sym_297 (fun ω => ¬B ω) ≤ τ) (h : ∀ ω, B ω → A ω) :
    aux_sym_297 (fun ω => ¬A ω) ≤ τ := (aux_le_lem_3747 fun ω => mt (h ω)).trans hB
theorem aux_le_lem_2945 {A B C : aux_sym_1797 → Prop} (h : ∀ ω, ¬B ω → ¬C ω → ¬A ω) : aux_sym_297 A ≤ aux_sym_297 B + aux_sym_297 C :=
  calc aux_sym_297 A ≤ aux_sym_297 fun ω => B ω ∨ C ω := aux_le_lem_3747 fun ω hA => by_contra fun hn => h ω (hn ∘ .inl) (hn ∘ .inr) hA
    _ ≤ aux_sym_297 B + aux_sym_297 C := measureReal_union_le {ω | B ω} {ω | C ω}
theorem aux_le_lem_2517 (Z Z' : aux_sym_1797 → Γ) (P : Γ → Prop) :
    aux_sym_297 (fun ω => P (Z ω)) ≤ aux_sym_297 (fun ω => P (Z' ω)) + aux_sym_297 fun ω => Z ω ≠ Z' ω :=
  aux_le_lem_2945 fun _ h h' => not_not.1 h' ▸ h
theorem aux_le_lem_7304 (Z Z' : aux_sym_1797 → Γ) (P : Γ → Prop) :
    |aux_sym_297 (fun ω => P (Z ω)) - aux_sym_297 fun ω => P (Z' ω)| ≤ aux_sym_297 fun ω => Z ω ≠ Z' ω := by
  have h := aux_le_lem_2517 Z' Z P
  rw [aux_eq_lem_4678 (A := fun ω => Z' ω ≠ Z ω) fun _ => ne_comm] at h
  exact abs_sub_le_iff.2 ⟨by linarith [aux_le_lem_2517 Z Z' P], by linarith⟩

theorem aux_sym_9630 {Z : aux_sym_1797 → Γ} {Z' : aux_sym_1797 → Δ} (h : Loc Z) (h' : Loc Z') (f : Γ → Δ → Θ) :
    Loc fun ω => f (Z ω) (Z' ω) := (h.aux_sym_352 h').comp fun c => f c.1 c.2
theorem aux_lem_10750 (c : Γ) : Loc fun _ : aux_sym_1797 => c := ⟨∅, fun _ _ _ => rfl⟩
theorem measurable_lem_141 {A : aux_sym_1797 → Prop} (h : Loc A) : MeasurableSet {ω | A ω} := by
  obtain ⟨I, hI⟩ := h
  obtain ⟨g, rfl⟩ := dependsOn_iff_exists_comp.1 hI
  exact (Measurable.of_eval fun n => measurable_pi_apply n.1) (MeasurableSet.of_discrete (s := {x | g x}))
theorem aux_eq_lem_6518 (A : aux_sym_1797 → Prop) {B : aux_sym_1797 → Prop} (hB : Loc B) :
    aux_sym_297 A = aux_sym_297 (fun ω => A ω ∧ B ω) + aux_sym_297 fun ω => A ω ∧ ¬B ω :=
  (measureReal_inter_add_sdiff (s := {ω | A ω}) (measurable_lem_141 hB)).symm
theorem sum_eq_of_finset_lem_107 {A : aux_sym_1797 → Prop} {W : aux_sym_1797 → Γ} (hA : Loc A) (hW : Loc W) {s : Finset Γ} (hs : ∀ ω, W ω ∈ s) :
    aux_sym_297 A = ∑ w ∈ s, aux_sym_297 fun ω => A ω ∧ W ω = w := by
  have e : {ω | A ω} = ⋃ w ∈ s, {ω | A ω ∧ W ω = w} := by
    ext ω
    simp [hs ω]
  rw [aux_sym_297, e, measureReal_biUnion_finset]
  · rfl
  · exact fun w _ w' _ aux_sym_8036 => Set.disjoint_left.2 fun ω h h' => aux_sym_8036 (h.2.symm.trans h'.2)
  · exact fun w _ => measurable_lem_141 (aux_sym_9630 hA hW fun a b => a ∧ b = w)
theorem aux_lem_6477 {Z : aux_sym_1797 → Γ} {Z' : aux_sym_1797 → Δ} (h : Loc Z) (h' : Loc Z') :
    ∃ I : Finset aux_sym_247, DependsOn Z (I : Set aux_sym_247) ∧ DependsOn Z' (I : Set aux_sym_247) :=
  let ⟨I, hI⟩ := h.aux_sym_352 h'
  ⟨I, fun _ _ e => congrArg Prod.fst (hI e), fun _ _ e => congrArg Prod.snd (hI e)⟩

theorem aux_lem_29309 {Z : aux_sym_1797 → Γ} (h : Loc Z) : Indep Z fun _ => () :=
  ⟨h, aux_lem_10750 _, fun _ _ => by simp [aux_sym_297]⟩
theorem aux_lem_28188 {Z : aux_sym_1797 → Γ} {Z' : aux_sym_1797 → Δ} {Y : aux_sym_1797 → Θ} (h : Indep Z Z') (hY : auxDef_10189 Y Z) : Indep Y Z' :=
  h.mono hY fun _ _ e => e
theorem aux_lem_22720 {Z : aux_sym_1797 → Γ} {Z' : aux_sym_1797 → Δ} {Y : aux_sym_1797 → Θ} (h : Indep Z Z') (hY : auxDef_10189 Y Z') : Indep Z Y :=
  h.mono (fun _ _ e => e) hY
theorem aux_eq_lem_13949 {Z : aux_sym_1797 → Γ} {Z' : aux_sym_1797 → Δ} (h : Indep Z Z') (P : Γ → Prop) (z : Δ) :
    aux_sym_297 (fun ω => P (Z ω) ∧ Z' ω = z) = aux_sym_297 (fun ω => P (Z ω)) * aux_sym_297 fun ω => Z' ω = z := by
  simpa using (aux_lem_28188 h (Y := fun ω => P (Z ω)) fun _ _ e => congrArg P e).2.2 True z
theorem aux_eq_lem_14091 [Fintype Γ] {E : aux_sym_1797 → Γ} {Z : aux_sym_1797 → Δ} (hE : AuxNs2909 E) (h : Indep E Z) (P : Δ → Γ → Prop) :
    aux_sym_297 (fun ω => P (Z ω) (E ω)) = 𝔼 c, aux_sym_297 fun ω => P (Z ω) c := by
  rw [sum_eq_of_finset_lem_107 (aux_sym_9630 h.2.1 h.1 P) h.1 fun ω => Finset.mem_univ (E ω), Fintype.expect_eq_sum_div_card,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [aux_eq_lem_4678 (B := fun ω => P (Z ω) c ∧ E ω = c) fun ω => and_congr_left fun e => by rw [e],
    aux_eq_lem_13949 h.symm (P · c) c, hE.2, mul_one_div]
open Classical in
theorem aux_eq_lem_7618 [Fintype Γ] {E : aux_sym_1797 → Γ} (hE : AuxNs2909 E) (P : Γ → Prop) :
    aux_sym_297 (fun ω => P (E ω)) = 𝔼 c, if P c then (1 : ℝ) else 0 := by
  rw [aux_eq_lem_14091 hE (aux_lem_29309 hE.1) fun _ c => P c]
  refine Finset.expect_congr rfl fun c _ => ?_
  by_cases hc : P c <;> simp [aux_sym_297, hc]
open Classical in
theorem le_of_finset_card_lem_19 [Fintype Γ] {E : aux_sym_1797 → Γ} {Z : aux_sym_1797 → Δ} (hE : AuxNs2909 E) (h : Indep E Z) (P : Δ → Γ → Prop)
    {m : ℝ} (hm : ∀ ω, ((Finset.univ.filter (P (Z ω))).card : ℝ) ≤ m) :
    aux_sym_297 (fun ω => P (Z ω) (E ω)) ≤ m / Fintype.card Γ := by
  have hs : ∀ ω, Z ω ∈ h.2.1.aux_lem_204.toFinset := fun ω => by simp
  have aux_sym_3753 := sum_eq_of_finset_lem_107 (aux_lem_10750 True) h.2.1 hs
  rw [aux_eq_lem_11241] at aux_sym_3753
  rw [sum_eq_of_finset_lem_107 (aux_sym_9630 h.2.1 h.1 P) h.2.1 hs, ← mul_one (m / _), aux_sym_3753, Finset.mul_sum]
  refine Finset.sum_le_sum fun z hz => ?_
  obtain ⟨h_step_36316, rfl⟩ : z ∈ Set.range Z := by simpa using hz
  rw [aux_eq_lem_4678 (B := fun ω => P (Z h_step_36316) (E ω) ∧ Z ω = Z h_step_36316) fun ω => and_congr_left fun e => by rw [e],
    aux_eq_lem_13949 h, aux_eq_lem_7618 hE, Fintype.expect_eq_sum_div_card, Finset.sum_boole]
  simp only [true_and]
  gcongr
  · exact aux_sym_9130 _
  · exact hm h_step_36316

open Classical in
theorem aux_le_lem_9096 {Z : aux_sym_1797 → Δ} {V V' : aux_sym_1797 → Γ} (aux_sym_5944 : Loc Z) (hV : Loc V) (hV' : Loc V') {τ : ℝ}
    (h : ∀ A : Set (Δ × Γ), aux_sym_297 (fun ω => (Z ω, V ω) ∈ A) - aux_sym_297 (fun ω => (Z ω, V' ω) ∈ A) ≤ τ) :
    ∃ k : auxDef_4947, aux_decl_574 k Z = Z ∧ aux_sym_297 (fun ω => aux_decl_574 k V' ω ≠ V ω) ≤ τ := by
  obtain ⟨I, hI, hI'⟩ := aux_lem_6477 (aux_sym_5944.aux_sym_352 hV) (aux_sym_5944.aux_sym_352 hV')
  obtain ⟨g, -, hg⟩ := le_of_finset_lem_128 hI hI' h
  obtain ⟨good, h_step_52168⟩ : ∃ good : aux_sym_1797 → Prop, good = fun ω => aux_decl_574 g (aux_sym_352 Z V) ω = aux_sym_352 Z V' ω := ⟨_, rfl⟩
  have h_step_27900 : Loc good := h_step_52168 ▸ aux_sym_9630 ((aux_sym_5944.aux_sym_352 hV).aux_decl_574 g) (aux_sym_5944.aux_sym_352 hV') Eq
  set h_step_1163 : aux_sym_1797 → Prop := aux_decl_574 g⁻¹ good
  have h_step_27349 : Loc h_step_1163 := h_step_27900.aux_decl_574 g⁻¹
  have move : ∀ P : Δ × Γ → Prop, aux_sym_297 (fun ω => P (Z ω, V' ω) ∧ good ω) = aux_sym_297 fun ω => P (Z ω, V ω) ∧ h_step_1163 ω := by
    intro P
    rw [← aux_eq_lem_7317 g⁻¹ (aux_sym_9630 (aux_sym_5944.aux_sym_352 hV') h_step_27900 fun c b => P c ∧ b)]
    refine aux_eq_lem_4678 fun ω => and_congr_left fun e => ?_
    have e' : aux_sym_352 Z V (g.1.symm (g.1 ω)) = aux_sym_352 Z V' (g.1 ω) := by
      rw [h_step_52168] at e
      exact e
    rw [Equiv.symm_apply_apply] at e'
    exact (iff_of_eq (congrArg P e')).symm
  have law : AuxNs2429 (fun ω => (Z ω, if good ω then some (V' ω) else none))
      fun ω => (Z ω, if h_step_1163 ω then some (V ω) else none) := by
    rintro ⟨z, _ | c⟩
    · have h₁ := aux_eq_lem_6518 (fun ω => Z ω = z) h_step_27900
      have h₂ := aux_eq_lem_6518 (fun ω => Z ω = z) h_step_27349
      have h₃ := move fun c => c.1 = z
      simp only [Prod.mk.injEq, ite_eq_right_iff, reduceCtorEq, imp_false]
      linarith
    · simpa [and_assoc, and_comm, and_left_comm] using move fun c' => c' = (z, c)
  obtain ⟨k, hk⟩ := conj' (aux_sym_9630 (aux_sym_5944.aux_sym_352 hV') h_step_27900 fun c b => (c.1, if b then some c.2 else none))
    (aux_sym_9630 (aux_sym_5944.aux_sym_352 hV) h_step_27349 fun c b => (c.1, if b then some c.2 else none)) law
  refine ⟨k, funext fun ω => congrArg Prod.fst (congrFun hk ω), ?_⟩
  have h_step_21078 : aux_sym_297 (fun ω => ¬h_step_1163 ω) ≤ τ := (aux_eq_lem_7317 g⁻¹ (h_step_27900.comp Not)).trans_le (h_step_52168 ▸ hg)
  refine aux_le_lem_3536 h_step_21078 fun ω hω => ?_
  have e := congrArg Prod.snd (congrFun hk ω)
  simp only [Function.comp, ite_eq_left (show h_step_1163 ω from hω), Option.ite_none_right_eq_some, Option.some.injEq] at e
  exact e.2

theorem aux_lem_21860 [Fintype Γ] [Nonempty Γ] {Z : aux_sym_1797 → Δ} {V : aux_sym_1797 → Γ} (aux_sym_5944 : Loc Z) (hV : Loc V) {τ : ℝ}
    (h : ∀ A : Set (Δ × Γ), aux_sym_297 (fun ω => (Z ω, V ω) ∈ A) ≤ (𝔼 c : Γ, aux_sym_297 fun ω => (Z ω, c) ∈ A) + τ) :
    ∃ E : aux_sym_1797 → Γ, AuxNs2909 E ∧ Indep E Z ∧ aux_sym_297 (fun ω => E ω ≠ V ω) ≤ τ := by
  obtain ⟨E, hE, hi⟩ := aux_lem_9289 Γ aux_sym_5944
  obtain ⟨k, hk, hτ⟩ := aux_le_lem_9096 aux_sym_5944 hV hE.1 (τ := τ) fun A => by
    rw [aux_eq_lem_14091 hE hi fun z c => (z, c) ∈ A]
    linarith [h A]
  exact ⟨aux_decl_574 k E, hE.aux_decl_574 k, hk ▸ hi.aux_decl_574 k, hτ⟩

theorem aux_le_lem_8576 [Fintype Γ] [Nonempty Γ] {L L' : aux_sym_1797 → Δ} {V E : aux_sym_1797 → Γ} (hL : Loc L) (hV : Loc V)
    (hE : AuxNs2909 E) (hi : Indep E L') : ∃ E' : aux_sym_1797 → Γ, AuxNs2909 E' ∧ Indep E' L ∧
      aux_sym_297 (fun ω => E' ω ≠ V ω) ≤ aux_sym_297 (fun ω => E ω ≠ V ω) + 2 * aux_sym_297 fun ω => L ω ≠ L' ω := by
  refine aux_lem_21860 hL hV fun A => ?_
  have h₁ : aux_sym_297 (fun ω => (L ω, V ω) ∈ A) ≤ aux_sym_297 (fun ω => (L' ω, V ω) ∈ A) + aux_sym_297 fun ω => L ω ≠ L' ω :=
    aux_le_lem_2945 fun _ h h' => not_not.1 h' ▸ h
  have h₂ : aux_sym_297 (fun ω => (L' ω, V ω) ∈ A) ≤ aux_sym_297 (fun ω => (L' ω, E ω) ∈ A) + aux_sym_297 fun ω => E ω ≠ V ω :=
    aux_le_lem_2945 fun _ h h' => not_not.1 h' ▸ h
  have h₃ : (𝔼 c : Γ, aux_sym_297 fun ω => (L' ω, c) ∈ A) ≤
      𝔼 c : Γ, ((aux_sym_297 fun ω => (L ω, c) ∈ A) + aux_sym_297 fun ω => L ω ≠ L' ω) :=
    Finset.expect_le_expect fun c _ => aux_le_lem_2945 fun _ h h' => not_not.1 h' ▸ h
  rw [Finset.expect_add_distrib, Fintype.expect_const] at h₃
  rw [aux_eq_lem_14091 hE hi fun z c => (z, c) ∈ A] at h₂
  linarith

theorem finset_le_lem_22 [Fintype Γ] {Z : aux_sym_1797 → Δ} {V E₀ : aux_sym_1797 → Γ} (hV : Loc V) (h₀ : AuxNs2909 E₀) (hi : Indep E₀ Z)
    (I : Finset aux_sym_247) : ∃ (E : aux_sym_1797 → Γ) (U : Finset aux_sym_247), Disjoint I U ∧ AuxNs2909 E ∧ Indep E Z ∧
      aux_sym_297 (fun ω => E ω ≠ V ω) ≤ aux_sym_297 (fun ω => E₀ ω ≠ V ω) ∧ auxDef_10189 E (aux_sym_352 (aux_sym_352 Z V) (aux_sym_9859 U)) := by
  have hW := hi.2.1.aux_sym_352 hV
  have hc : AuxNs6388 (aux_sym_352 Z V) E₀ (aux_sym_352 Z V) := by
    refine ⟨hW, h₀.1, hW, fun c z e => ?_⟩
    rcases eq_or_ne c e with rfl | aux_sym_8036
    · rw [aux_eq_lem_4678 (B := fun ω => E₀ ω = z ∧ aux_sym_352 Z V ω = c) (by tauto), mul_comm]
      simp only [and_self]
    · rw [aux_eq_zero_lem_490 fun ω h => aux_sym_8036 (h.1.symm.trans h.2.2),
        aux_eq_zero_lem_490 (A := fun ω => aux_sym_352 Z V ω = c ∧ aux_sym_352 Z V ω = e) fun ω h => aux_sym_8036 (h.1.symm.trans h.2),
        zero_mul, zero_mul]
  obtain ⟨I', hI'⟩ := hW
  obtain ⟨g, U, hU, hg, hf⟩ := hc.aux_lem_28708 (fun _ _ e => e) (I := I ∪ I') (hI'.mono (by simp))
  have aux_sym_5944 : aux_decl_574 g Z = Z := funext fun ω => congrArg Prod.fst (congrFun hg ω)
  have h_step_7513 : aux_decl_574 g V = V := funext fun ω => congrArg Prod.snd (congrFun hg ω)
  refine ⟨aux_decl_574 g E₀, U, hU.mono_left Finset.subset_union_left, h₀.aux_decl_574 g, aux_sym_5944 ▸ hi.aux_decl_574 g, ?_, hf⟩
  rw [← aux_eq_lem_7317 g (aux_sym_9630 h₀.1 hV Ne)]
  exact aux_le_lem_3747 fun ω h e => h (e.trans (congrFun h_step_7513 ω))

end aux_sym_4249.aux_sym_1256.AuxNs325
