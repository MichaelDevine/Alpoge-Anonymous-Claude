import Proofs.General.AuxDefs10
import Proofs.NumberField.NumberFieldPlaceMvpolyEq12
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpolyLe8
set_option autoImplicit false

noncomputable section
open MvPolynomial NumberField Height IntermediateField
namespace aux_sym_7646.D

namespace aux_sym_3199
variable {E K F ι : Type} [Field E] [CharZero E] [Field K] [CharZero K] [Field F]

theorem clear {x : ι → E} (t : adjoin ℚ (Set.range x) = ⊤) (T : Finset E) : ∃ (u : MvPolynomial ι ℚ) (n : E → MvPolynomial ι ℚ),
    aeval x u ≠ 0 ∧ ∀ g ∈ T, aeval x u * g = aeval x (n g) := by
  classical
  choose p q n e using IntermediateFieldNumberFieldNs27.aux_sym_10745 t
  refine ⟨∏ w ∈ T, q w, fun w => (∏ w ∈ T.erase w, q w) * p w, by
    rw [map_prod]; exact Finset.prod_ne_zero_iff.2 fun w _ => n w, fun w hw => ?_⟩
  rw [← Finset.prod_erase_mul T q hw, map_mul, map_mul, mul_assoc, e]

theorem lift {x : ι → E} {y : ι → K} {u : MvPolynomial ι ℚ} (s : AuxNs4126 x y) (n : aeval y u ≠ 0) {B : Subalgebra ℚ K} {ev : K → F}
    (h : ringHomSubalgebraDef B ev) (d : ∀ g, g ∈ B ∨ g⁻¹ ∈ B ∧ ev g⁻¹ = 0) : ∃ (A : Subalgebra ℚ E) (e : E → F), ringHomSubalgebraDef A e ∧
      (∀ (g : E) (P : MvPolynomial ι ℚ) (v : K), aeval x u * g = aeval x P → aeval y P = aeval y u * v → v ∈ B → g ∈ A ∧ e g = ev v) ∧
      ∀ (g : E) (P P' : MvPolynomial ι ℚ), aeval x u * g = aeval x P → aeval x u * g⁻¹ = aeval x P' → g ∈ A ∨ g⁻¹ ∈ A ∧ e g⁻¹ = 0 := by
  have k : ∃ φ : IntermediateFieldNumberFieldNs27.aux_decl_367 x u →+* K, ∀ a : IntermediateFieldNumberFieldNs27.aux_decl_367 x u, IntermediateFieldNumberFieldNs27.ev x y a = φ a := ⟨IntermediateFieldNumberFieldNs27.hom s n, fun _ => rfl⟩
  obtain ⟨A, m, i⟩ := comp h k
  have l : ∀ (g : E) (P : MvPolynomial ι ℚ), aeval x u * g = aeval x P → g ∈ IntermediateFieldNumberFieldNs27.aux_decl_367 x u := fun g P e => ⟨P, 1, by rwa [pow_one]⟩
  refine ⟨A, _, i, fun g P v e f b => ?_, fun g P P' e e' => ?_⟩
  · have o : IntermediateFieldNumberFieldNs27.ev x y g = v := IntermediateFieldNumberFieldNs27.aux_sym_4299 s ⟨P, u, n, e, f.symm⟩
    exact ⟨(m g).2 ⟨l g P e, by rwa [o]⟩, congrArg ev o⟩
  · have o := aux_eq_lem_1141 k (l g P e) (l _ P' e')
    exact (d (IntermediateFieldNumberFieldNs27.ev x y g)).imp (fun b => (m g).2 ⟨l g P e, b⟩) fun b =>
      ⟨(m _).2 ⟨l _ P' e', by rw [o]; exact b.1⟩, (congrArg ev o).trans b.2⟩

end aux_sym_3199

open aux_sym_3199 in
theorem aux_lem_17555 : AuxStruct216 → numberFieldFinrankSubalgebraDef → intermediateFieldNumberFieldFinrankDef → mvpolyDef_130 := by
  intro _ aux_sym_2211 no E ι _ _ _ s p x ψ τ t aux_sym_4184 K _ _ T fg
  classical
  obtain ⟨r, q, b, tb, no⟩ := no K fg
  obtain ⟨T₀, T₁, c, l₀, aux_sym_4184⟩ := aux_sym_4184 r
  obtain ⟨T', c', s', τ', l', h_step_5013, h'⟩ := aux_sym_2211 E p τ T₀ l₀
  obtain ⟨U, d, sU, -, -, d0, hU⟩ := aux_sym_2211 K q b T fun z _ => tb.isAlgebraic_field.isAlgebraic z
  obtain ⟨u, n, u0, hn⟩ := clear t (T' ∪ (T₁ ∪ T₁.image (·⁻¹)))
  obtain ⟨z, aux_sym_10578, aux_sym_7081, aux_sym_9445⟩ : ∃ z : Fin p ⊕ Fin T'.card → E, (∀ a, z (.inl a) = τ a) ∧ (∀ i, z i ∈ T') ∧ ∀ g ∈ T', ∃ i, z i = g :=
    ⟨Sum.elim τ fun i => T'.equivFin.symm i, fun _ => rfl, Sum.rec τ' fun i => (T'.equivFin.symm i).2,
      fun g m => ⟨.inr (T'.equivFin ⟨g, m⟩), congrArg Subtype.val (T'.equivFin.symm_apply_apply ⟨g, m⟩)⟩⟩
  have aux_sym_5690 : ∀ i, aeval x u * z i = aeval x (n (z i)) := fun i => hn _ (Finset.mem_union_left _ (aux_sym_7081 i))
  refine ⟨T'.card, u, fun i => n (z i), u0, fun a => by rw [← aux_sym_5690, aux_sym_10578], fun i => by
    rw [← aux_sym_5690, mul_div_cancel_left₀ _ u0]; exact l' _ (aux_sym_7081 i), ?_⟩
  refine Set.Finite.of_injOn (f := fun v => Sum.elim v (Subtype.val : U → K)) ?_
    (fun v _ v' _ e => funext fun i => congrFun e (.inl i)) (no ((Fin p ⊕ Fin T'.card) ⊕ U)
      (max (c' * (r + p * (|c| * (1 + T.card * (d * (r + 1)))))) (d * (r + 1))))
  intro v aux_sym_6589 F _ _ B ev fr aux_sym_1850 dec aux_sym_5718 h_step_47585
  have aux_sym_7769 : ∀ g, g ∈ B ∨ g⁻¹ ∈ B ∧ ev g⁻¹ = 0 := fun g => dec {g} g (Finset.mem_singleton_self g)
  have aux_sym_1531 := aux_sym_8326 (F := F)
  have S0 : 0 ≤ ∑ j, logHeight₁ (ev (b j)) := Finset.sum_nonneg fun _ _ => zero_le_logHeight₁ _
  have P0 : 0 ≤ 1 + Real.log |(discr F : ℝ)| + ∑ j, logHeight₁ (ev (b j)) := by linarith
  have aux_sym_6612 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have fr' : (Module.finrank ℚ F : ℝ) ≤ r := Nat.cast_le.2 fr
  have aux_sym_9017 : (U : Set K) ⊆ B := fun g m => h_step_47585 (.inr ⟨g, m⟩)
  have hU' := fun g (m : g ∈ U) => (hU F B ev aux_sym_9017 aux_sym_1850 g m).trans (aux_le_lem_2576 d0 aux_sym_6612 fr' aux_sym_1531 S0)
  obtain ⟨M, M0, aux_sym_2908, hM⟩ := den T ev
  have h_step_49172 : Real.log M ≤ T.card * (d * (r + 1)) * (1 + Real.log |(discr F : ℝ)| + ∑ j, logHeight₁ (ev (b j))) := by
    refine aux_sym_2908.trans ((Finset.sum_le_card_nsmul _ _ _ fun g m => hU' g (sU m)).trans_eq ?_)
    rw [nsmul_eq_mul, ← mul_assoc]
  have L : ∀ y : ι → K, AuxNs4126 x y → aeval y u ≠ 0 → (∀ i, aeval y (n (z i)) = aeval y u * v i) → ∃ (A : Subalgebra ℚ E) (e : E → F),
      ringHomSubalgebraDef A e ∧ AuxNs998 A e T₁ ∧ (∀ i, z i ∈ A ∧ e (z i) = ev (v i)) ∧ ∀ i, y i ∈ B → x i ∈ A ∧ e (x i) = ev (y i) := fun y aux_sym_4960 ny aux_sym_5223 => by
    obtain ⟨A, e, i, f, g⟩ := lift aux_sym_4960 ny aux_sym_1850 aux_sym_7769
    exact ⟨A, e, i, fun a m => g a _ _ (hn _ (Finset.mem_union_right _ (Finset.mem_union_left _ m)))
      (hn _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ m)))),
      fun j => f _ _ _ (aux_sym_5690 j) (aux_sym_5223 j) (h_step_47585 (.inl j)), fun j m => f _ (u * X j) _ (by rw [map_mul, aeval_X]) (by rw [map_mul, aeval_X]) m⟩
  obtain ⟨y₀, s₀, n₀, -, e₀⟩ := aux_sym_6589 ⊤ fun _ _ => ValuationSubring.mem_top _
  obtain ⟨A₀, h_step_6852, i₀, -, z₀, -⟩ := L y₀ s₀ n₀ e₀
  have aux_sym_9778 : (T' : Set E) ⊆ A₀ := fun g m => by
    obtain ⟨i, rfl⟩ := aux_sym_9445 g m
    exact (z₀ i).1
  have hτ := aux_sym_4184 F M A₀ h_step_6852 fr M0 (fun g m => aux_sym_9778 (s' m)) i₀ fun w e => by
    obtain ⟨O, h_step_53953, aux_sym_4387⟩ := ring aux_sym_1850 aux_sym_7769 w
    obtain ⟨y, aux_sym_4960, ny, ⟨gy, l, aux_sym_8265⟩, aux_sym_5223⟩ := aux_sym_6589 O fun g m => (h_step_53953 g).2 ⟨aux_sym_9017 (sU m), hM w e g m⟩
    obtain ⟨A, e, iA, dA, aux_sym_5491, xA⟩ := L y aux_sym_4960 ny aux_sym_5223
    have aux_sym_2552 := fun i => (h_step_53953 _).1 (gy i)
    refine ⟨A, e, iA, dA, fun g m => ?_, fun i => ⟨(xA i (aux_sym_2552 i).1).1, by rw [(xA i (aux_sym_2552 i).1).2]; exact (aux_sym_2552 i).2⟩, l, ?_⟩
    · obtain ⟨i, rfl⟩ := aux_sym_9445 g (s' m)
      exact ⟨(aux_sym_5491 i).1, (aux_sym_5491 i).2.trans (z₀ i).2.symm⟩
    · have o : e ∘ x = ev ∘ y := funext fun i => (xA i (aux_sym_2552 i).1).2
      rw [o, ← (aeval_lem_50 aux_sym_1850 (fun i => (aux_sym_2552 i).1) _).2]
      exact aux_sym_4387 _ aux_sym_8265
  rintro (i | g)
  · refine ((congrArg logHeight₁ (z₀ i).2).ge.trans (h' F A₀ h_step_6852 aux_sym_9778 i₀ _ (aux_sym_7081 i))).trans
      ((aux_lem_22738 h_step_5013 aux_sym_6612 fr' aux_sym_1531 S0 ?_).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) P0))
    refine (Finset.sum_le_card_nsmul _ _ _ fun a _ => (hτ a).trans (aux_lem_805 (Real.log_natCast_nonneg M) aux_sym_1531 S0 h_step_49172)).trans_eq ?_
    rw [nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, ← mul_assoc]
  · exact (hU' g g.2).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) P0)

end aux_sym_7646.D
