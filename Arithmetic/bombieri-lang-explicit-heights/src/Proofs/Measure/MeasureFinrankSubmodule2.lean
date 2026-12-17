import Proofs.Measure.MeasureFinrankFilter

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.aux_sym_5792
open aux_sym_4249 aux_sym_4249.AuxNs4096 aux_sym_4249.AuxNs4096.AuxNs5507
open aux_sym_3844 AuxStruct26

theorem aux_lem_31844 : auxDef_718 := by
  intro h_step_8558 h_step_31355 aux_sym_5614
  intro ι _ _ dep C₀ S hε t h z T θ hT
  have hτ := AuxNs4360.of_finset_lem_172 hT
  have wide : (Fintype.card (aux_sym_9450.aux_sym_384 dep) : ℝ) * 1 ≤ Fintype.card (aux_sym_9450.aux_sym_384 dep) * S.P.Δ :=
    mul_le_mul_of_nonneg_left (by linarith [S.aux_le_lem_3918]) (Nat.cast_nonneg _)
  have nonneg : (0 : ℝ) ≤ Fintype.card (aux_sym_9450.aux_sym_384 dep) := Nat.cast_nonneg _
  set θ' := θ - 3 * Fintype.card (aux_sym_9450.aux_sym_384 dep) * S.P.Δ with h_step_23956
  have below := S.card_le_of_finset_lem_50 h z T θ
  have h_step_36613 := AuxNs4360.le_of_submodule_lem_18 S t (AuxNs4360.le_of_finset_lem_135 S z T (show θ' ≤ θ by linarith))
  have aux_sym_9805 := AuxStruct315.aux_le_lem_7107 (S.aux_sym_7112 t (S.finsetCardDef_74 z T θ)) (S.aux_decl_364 t (S.submoduleFinsetDef_7 z T θ')) (S.aux_decl_364 t (S.submoduleFinsetDef_7 z T θ))
  rw [AuxStruct315.aux_eq_lem_10867 _ (S.aux_decl_364 t (S.submoduleFinsetDef_7 z T θ')), AuxStruct315.aux_eq_lem_3923 below, AuxStruct315.aux_eq_lem_3923 h_step_36613] at aux_sym_9805
  simp only [aux_eq_lem_4150, AuxNs4360.finrank_eq_lem_38, AuxNs4360.finrank_eq_of_finset_lem] at aux_sym_9805
  have len := (abs_le.1 (h_step_8558 dep C₀ S hε t h _ (S.le_of_finset_lem_7 z T θ).1 (S.le_of_finset_lem_7 z T θ).2)).2
  have aux_sym_2394 := S.card_le_of_finset_lem_39 z T θ
  have flat := (abs_le.1 (AuxNs4360.aux_le_lem_1186 S (fun β => aux_sym_4076 (aux_sym_325 dep T) β)
    (θ + Fintype.card (aux_sym_9450.aux_sym_384 dep) * S.P.Δ))).2
  have cut := (AuxNs4360.aux_le_lem_4711 S _ (c := θ + Fintype.card (aux_sym_9450.aux_sym_384 dep) * S.P.Δ) (N₁ := S.P.N)
    (by linarith) (by linarith)).trans (h_step_31355 dep S _ θ' hτ)
  have low := AuxNs4360.aux_le_lem_6972 h hτ θ'
  have high := aux_sym_5614 dep C₀ S t h _ θ θ' hτ (by linarith)
  have split : auxDef_324 (aux_sym_5 dep) C₀ * S.P.ε * S.X.aux_sym_7933 S.P = auxDef_5326 (aux_sym_5 dep) C₀ * S.P.ε * S.X.aux_sym_7933 S.P +
      20 * (Fintype.card (aux_sym_9450.aux_sym_384 dep) : ℝ) * S.P.ε * S.X.aux_sym_7933 S.P + auxDef_611 (aux_sym_5 dep) * S.P.ε * S.X.aux_sym_7933 S.P +
      auxDef_10824 (aux_sym_5 dep) C₀ * S.P.ε * S.X.aux_sym_7933 S.P + 2 * (2 * |C₀| * S.P.ε * S.X.aux_sym_7933 S.P) := by
    simp only [auxDef_324, aux_sym_5]; ring
  show _ ≤ auxDef_324 (aux_sym_5 dep) C₀ * S.P.ε * S.X.aux_sym_7933 S.P
  rw [split]
  linarith

theorem aux_lem_11349 : auxDef_2043 := by
  intro h_step_8558 h_step_18182 aux_sym_5614
  intro ι _ _ dep C₀ S hε t h ω γ hω aux_sym_8482
  have hτ : AuxNs4360.aux_sym_7418 fun β : aux_sym_9450.aux_sym_384 dep => (ω β.1.1 : ℝ) :=
    ⟨fun β => ⟨(ω _).2, hω _⟩, aux_sym_8482.imp fun β hβ => by exact_mod_cast hβ⟩
  have wide : (Fintype.card (aux_sym_9450.aux_sym_384 dep) : ℝ) * 1 ≤ Fintype.card (aux_sym_9450.aux_sym_384 dep) * S.P.Δ :=
    mul_le_mul_of_nonneg_left (by linarith [S.aux_le_lem_3918]) (Nat.cast_nonneg _)
  have one : (1 : ℝ) ≤ Fintype.card (aux_sym_9450.aux_sym_384 dep) := Nat.one_le_cast.2 (Fintype.card_pos_iff.2 ⟨aux_sym_8482.choose⟩)
  show _ ≤ auxDef_2496 (aux_sym_5 dep) C₀ * S.P.ε * S.X.aux_sym_7933 S.P
  rw [AuxStruct315.aux_eq_lem_10867, AuxStruct315.aux_eq_lem_3923 (S.le_of_nnreal_lem_182 h ω γ), aux_eq_lem_4150, aux_eq_lem_4150, AuxNs4360.finrank_eq_lem_38]
  have len := (abs_le.1 (h_step_8558 dep C₀ S hε t h _ (S.le_of_nnreal_lem_146 ω γ).1 (S.le_of_nnreal_lem_146 ω γ).2)).2
  have aux_sym_2394 := S.le_of_nnreal_lem_139 ω γ
  have flat := (abs_le.1 (AuxNs4360.aux_le_lem_1186 S (fun β => ω β.1.1) (γ - 1))).1
  have aux_sym_545 := (abs_le.1 (h_step_18182 dep C₀ S hε t h)).1
  have dim := mul_le_mul_of_nonneg_right (AuxNs4360.finrank_card_le_of_nnreal_lem S ω γ) (aux_sym_7861.aux_sym_10201 (S.aux_decl_164 t))
  have high := aux_sym_5614 dep C₀ S t h _ γ (γ - 1) hτ (by linarith)
  rw [aux_eq_lem_4150] at dim
  have split : auxDef_2496 (aux_sym_5 dep) C₀ * S.P.ε * S.X.aux_sym_7933 S.P = auxDef_5326 (aux_sym_5 dep) C₀ * S.P.ε * S.X.aux_sym_7933 S.P +
      20 * (Fintype.card (aux_sym_9450.aux_sym_384 dep) : ℝ) * S.P.ε * S.X.aux_sym_7933 S.P + auxDef_7220 (aux_sym_5 dep) C₀ * S.P.ε * S.X.aux_sym_7933 S.P +
      auxDef_10824 (aux_sym_5 dep) C₀ * S.P.ε * S.X.aux_sym_7933 S.P := by
    simp only [auxDef_2496, aux_sym_5]; ring
  rw [split]
  linarith

section h_step_9930
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

theorem finrank_card_eq_lem_10 (S : AuxNs2746 dep) :
    Module.finrank (aux_sym_7328 S.p) (aux_sym_9450.aux_sym_5392 S.p dep (aux_sym_7328 S.p) S.P.N) = Fintype.card (aux_sym_6119 S.p dep S.P.N) :=
  Module.finrank_eq_card_basis S.h.bas
theorem card_lt_lem_2 (S : AuxNs2746 dep) : 0 < Fintype.card (aux_sym_6119 S.p dep S.P.N) :=
  Fintype.card_pos_iff.2 ⟨⟨0, by simpa [aux_sym_9450.aux_sym_10383] using S.aux_sym_2120⟩⟩
theorem card_le_of_submodule_lem (S : AuxNs2746 dep) (b b' : Submodule (aux_sym_7328 S.p) (aux_sym_9450.aux_sym_5392 S.p dep (aux_sym_7328 S.p) S.P.N)) :
    0 ≤ finrankSubmoduleDef_10 b b' ∧ finrankSubmoduleDef_10 b b' ≤ Fintype.card (aux_sym_6119 S.p dep S.P.N) := by
  have := S.h.bas.finiteDimensional_of_finite
  have low : (Module.finrank (aux_sym_7328 S.p) b' : ℝ) ≤ Module.finrank (aux_sym_7328 S.p) ↥(b ⊔ b') :=
    Nat.cast_le.2 (Submodule.finrank_mono le_sup_right)
  have high : (Module.finrank (aux_sym_7328 S.p) ↥(b ⊔ b') : ℝ) ≤ Fintype.card (aux_sym_6119 S.p dep S.P.N) :=
    Nat.cast_le.2 ((Submodule.finrank_le _).trans_eq (finrank_card_eq_lem_10 S))
  rw [finrankSubmoduleDef_10]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank (aux_sym_7328 S.p) b')]
theorem finrank_le_of_submodule_card_lem (S : AuxNs2746 dep) (t : aux_sym_9450.aux_sym_384 dep → ℕ)
    (b b' : Submodule (aux_sym_7328 S.p) (aux_sym_9450.aux_sym_5392 S.p dep (aux_sym_7328 S.p) S.P.N)) {e : ℝ}
    (total : |Fintype.card (aux_sym_6119 S.p dep S.P.N) * aux_sym_6360 (S.aux_decl_164 t) - S.X.aux_sym_7933 S.P| ≤ e) :
    |finrankSubmoduleDef_10 b b' * aux_sym_6360 (S.aux_decl_164 t) -
      S.X.aux_sym_7933 S.P * (finrankSubmoduleDef_10 b b' / Module.finrank (aux_sym_7328 S.p) (aux_sym_9450.aux_sym_5392 S.p dep (aux_sym_7328 S.p) S.P.N))| ≤ e := by
  have pos : (0 : ℝ) < Fintype.card (aux_sym_6119 S.p dep S.P.N) := Nat.cast_pos.2 (card_lt_lem_2 S)
  obtain ⟨low, high⟩ := card_le_of_submodule_lem S b b'
  have factor : finrankSubmoduleDef_10 b b' * aux_sym_6360 (S.aux_decl_164 t) - S.X.aux_sym_7933 S.P * (finrankSubmoduleDef_10 b b' / Fintype.card (aux_sym_6119 S.p dep S.P.N)) =
      finrankSubmoduleDef_10 b b' / Fintype.card (aux_sym_6119 S.p dep S.P.N) *
        (Fintype.card (aux_sym_6119 S.p dep S.P.N) * aux_sym_6360 (S.aux_decl_164 t) - S.X.aux_sym_7933 S.P) := by
    field_simp
  rw [finrank_card_eq_lem_10 S, factor, abs_mul, abs_of_nonneg (div_nonneg low pos.le)]
  exact (mul_le_of_le_one_left (abs_nonneg _) ((div_le_one pos).2 high)).trans total
theorem aux_le_lem_4238 (S : AuxNs2746 dep) {C C' : ℝ} (h : C ≤ C') :
    C * S.P.ε * S.X.aux_sym_7933 S.P ≤ C' * S.P.ε * S.X.aux_sym_7933 S.P := by
  gcongr
  exacts [S.aux_lt_lem_442.le, S.ok.ε_pos.le]

theorem le_of_submodule_lem_70 (h_step_44727 : auxDef_4553) (h_step_33157 : nnrealDef_153) (dep : ι → ℕ) (C₀ : ℝ) (S : AuxNs2746 dep) (hS : S.P.ε ≤ 1)
    (t : aux_sym_9450.aux_sym_384 dep → ℕ) (ht : S.AuxStruct27 t C₀) (Z : S.Ω.Sub Unit)
    (b : Submodule (aux_sym_7328 S.p) (aux_sym_9450.aux_sym_5392 S.p dep (aux_sym_7328 S.p) S.P.N)) (pair : S.Pair Z b) :
    (S.X.AuxStruct4 S.P ≤ Z ∧ Z ≤ S.X.M S.P) ∧
      AuxStruct315.aux_decl_247 (S.aux_sym_7112 t Z) (S.aux_decl_364 t b) ≤ max (auxDef_324 (aux_sym_5 dep) C₀) (auxDef_2496 (aux_sym_5 dep) C₀) * S.P.ε * S.X.aux_sym_7933 S.P := by
  rcases pair with ⟨z, T, θ, hT, rfl, rfl⟩ | ⟨ω, γ, h₁, h₂, rfl, rfl⟩
  · exact ⟨S.le_of_finset_lem_7 z T θ, (h_step_44727 dep C₀ S hS t ht z T θ hT).trans (aux_le_lem_4238 S (le_max_left _ _))⟩
  · exact ⟨S.le_of_nnreal_lem_146 ω γ, (h_step_33157 dep C₀ S hS t ht ω γ h₁ h₂).trans (aux_le_lem_4238 S (le_max_right _ _))⟩
end h_step_9930

theorem aux_lem_9196 : auxDef_6027 := by
  intro h_step_26392 h_step_44727 h_step_33157 h_step_8558 h_step_18182
  intro ι _ _ dep S hS α Z b x y hx hy
  have hD : aux_sym_10846 (aux_sym_5 dep) = 6 * max (max (max (auxDef_324 (aux_sym_5 dep) (aux_sym_65 (aux_sym_5 dep))) (auxDef_2496 (aux_sym_5 dep) (aux_sym_65 (aux_sym_5 dep))))
      (auxDef_5326 (aux_sym_5 dep) (aux_sym_65 (aux_sym_5 dep)))) (auxDef_7220 (aux_sym_5 dep) (aux_sym_65 (aux_sym_5 dep))) := rfl
  show _ ≤ aux_sym_10846 (aux_sym_5 dep) * (aux_decl_877 x + aux_decl_877 y) * S.P.ε * S.X.aux_sym_7933 S.P
  rw [hD]
  set C := max (max (max (auxDef_324 (aux_sym_5 dep) (aux_sym_65 (aux_sym_5 dep))) (auxDef_2496 (aux_sym_5 dep) (aux_sym_65 (aux_sym_5 dep))))
      (auxDef_5326 (aux_sym_5 dep) (aux_sym_65 (aux_sym_5 dep)))) (auxDef_7220 (aux_sym_5 dep) (aux_sym_65 (aux_sym_5 dep))) with hC
  obtain ⟨t, ht⟩ := h_step_26392 dep S hS
  have aux_sym_2772 : ∀ a, S.Pair (Z a) (b a) → (S.X.AuxStruct4 S.P ≤ Z a ∧ Z a ≤ S.X.M S.P) ∧
      AuxStruct315.aux_decl_247 (S.aux_sym_7112 t (Z a)) (S.aux_decl_364 t (b a)) ≤ C * S.P.ε * S.X.aux_sym_7933 S.P := fun a pa =>
    have hp := le_of_submodule_lem_70 h_step_44727 h_step_33157 dep _ S hS t ht _ _ pa
    ⟨hp.1, hp.2.trans (aux_le_lem_4238 S (le_max_of_le_left (le_max_of_le_left le_rfl)))⟩
  have aux_sym_8350 : ∀ Z', S.X.AuxStruct4 S.P ≤ Z' → Z' ≤ S.X.M S.P →
      |aux_sym_6360 (S.aux_sym_7112 t Z') - (aux_sym_6360 Z' - aux_sym_6360 (S.X.AuxStruct4 S.P))| ≤ C * S.P.ε * S.X.aux_sym_7933 S.P := fun Z' h₁ h₂ =>
    (h_step_8558 dep _ S hS t ht Z' h₁ h₂).trans (aux_le_lem_4238 S (le_max_of_le_left (le_max_right _ _)))
  have mass := (h_step_18182 dep _ S hS t ht).trans (aux_le_lem_4238 S (le_max_right _ _) : _ ≤ C * S.P.ε * S.X.aux_sym_7933 S.P)
  have aux_sym_4681 := eval_le_lem_6 (f := S.aux_sym_7112 t) (b := fun a => S.aux_decl_364 t (b a)) (fun Z _ => S.aux_eq_lem_15721 t Z) aux_sym_8350
    (hx.mono fun a => aux_sym_2772 a) (hy.mono fun a => aux_sym_2772 a)
  have aux_sym_9768 := finrank_le_of_submodule_card_lem S t (x.eval b) (y.eval b) mass
  have err : 0 ≤ C * S.P.ε * S.X.aux_sym_7933 S.P := (abs_nonneg _).trans aux_sym_9768
  have size : (1 : ℝ) ≤ aux_decl_877 x + aux_decl_877 y := by exact_mod_cast (aux_le_lem_5951 x).trans (Nat.le_add_right ..)
  rw [S.eval_of_submodule_lem] at aux_sym_4681
  calc _ ≤ _ := abs_sub_le _ (finrankSubmoduleDef_10 (x.eval b) (y.eval b) * aux_sym_6360 (S.aux_decl_164 t)) _
    _ ≤ 5 * (aux_decl_877 x + aux_decl_877 y) * (C * S.P.ε * S.X.aux_sym_7933 S.P) + (aux_decl_877 x + aux_decl_877 y) * (C * S.P.ε * S.X.aux_sym_7933 S.P) :=
      add_le_add aux_sym_4681 (aux_sym_9768.trans (le_mul_of_one_le_left err size))
    _ = _ := by ring

end aux_sym_5167.E.aux_sym_5792
