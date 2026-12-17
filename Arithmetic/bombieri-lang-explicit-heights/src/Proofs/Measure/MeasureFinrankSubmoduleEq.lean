module

public import Proofs.Measure.MeasureFilterNnreal5
public import Proofs.Measure.MeasureMvpolySubmoduleLe
public import Proofs.Measure.MeasureMvpolyFilterLe
public import Proofs.Submodule.FinrankSubmoduleZmod2

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs4096.AuxNs5507
open aux_sym_3844 AuxStruct26

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

def AuxNs2746.Pair (S : AuxNs2746 dep) (Z : S.Ω.Sub Unit) (b : Submodule (aux_sym_7328 S.p) (aux_sym_9450.aux_sym_5392 S.p dep (aux_sym_7328 S.p) S.P.N)) : Prop :=
  (∃ z T θ, (aux_sym_325 dep T).Nonempty ∧ Z = S.finsetCardDef_74 z T θ ∧ b = S.submoduleFinsetDef_7 z T θ) ∨
  ∃ (ω : ι → ℝ≥0) (γ : ℝ), (∀ l, ω l ≤ 1) ∧ (∃ β : aux_sym_9450.aux_sym_384 dep, 1 / 2 ≤ ω β.1.1) ∧ Z = S.nnrealDef_58 ω γ ∧ b = S.submoduleNnrealDef_9 ω γ
private theorem eval_eq_lem_27 {L L' α : Type} [Lattice L] [Lattice L'] {g : L → L'} (sup : ∀ a b, g (a ⊔ b) = g a ⊔ g b)
    (inf : ∀ a b, g (a ⊓ b) = g a ⊓ g b) (b : α → L) (x : aux_sym_7815 α) : (x.eval fun a => g (b a)) = g (x.eval b) := by
  induction x with
  | atom a => rfl
  | sup x y ih ih' => simp only [aux_sym_7815.eval, ih, ih', sup]
  | inf x y ih ih' => simp only [aux_sym_7815.eval, ih, ih', inf]

namespace AuxNs2746
variable (S : AuxNs2746 dep) (t : aux_sym_9450.aux_sym_384 dep → ℕ) (b b' : Submodule (aux_sym_7328 S.p) (aux_sym_9450.aux_sym_5392 S.p dep (aux_sym_7328 S.p) S.P.N))
private theorem aux_eq_lem_4470 : S.aux_decl_364 t (b ⊔ b') = S.aux_decl_364 t b ⊔ S.aux_decl_364 t b' := by
  rw [aux_decl_364, Submodule.map_sup, eq_of_submodule_lem_29, aux_decl_364, aux_decl_364]
private theorem aux_eq_lem_7510 : S.aux_decl_364 t (b ⊓ b') = S.aux_decl_364 t b ⊓ S.aux_decl_364 t b' := by
  rw [aux_decl_364, Submodule.map_inf _ S.h.bas.equivFun.injective, eq_of_submodule_lem_7, aux_decl_364, aux_decl_364]
private theorem finrank_eq_lem_38 : aux_sym_6360 (S.aux_decl_364 t b) = Module.finrank (aux_sym_7328 S.p) b * aux_sym_6360 (S.aux_decl_164 t) := by
  rw [aux_decl_364, aux_eq_lem_7249, LinearEquiv.finrank_map_eq]
private theorem finrank_lem_2 :
    Module.finrank (aux_sym_7328 S.p) (aux_sym_9450.aux_sym_5392 S.p dep (aux_sym_7328 S.p) S.P.N) = Fintype.card (aux_sym_6119 S.p dep S.P.N) :=
  Module.finrank_eq_card_basis S.h.bas
private theorem card_lem_2 : 0 < Fintype.card (aux_sym_6119 S.p dep S.P.N) :=
  Fintype.card_pos_iff.2 ⟨⟨0, by simpa [aux_sym_9450.aux_sym_10383] using S.aux_sym_2120⟩⟩
private theorem card_le_lem_30 : 0 ≤ finrankSubmoduleDef_10 b b' ∧ finrankSubmoduleDef_10 b b' ≤ Fintype.card (aux_sym_6119 S.p dep S.P.N) := by
  have := S.h.bas.finiteDimensional_of_finite
  have low : (Module.finrank (aux_sym_7328 S.p) b' : ℝ) ≤ Module.finrank (aux_sym_7328 S.p) ↥(b ⊔ b') :=
    Nat.cast_le.2 (Submodule.finrank_mono le_sup_right)
  have high : (Module.finrank (aux_sym_7328 S.p) ↥(b ⊔ b') : ℝ) ≤ Fintype.card (aux_sym_6119 S.p dep S.P.N) :=
    Nat.cast_le.2 ((Submodule.finrank_le _).trans_eq S.finrank_lem_2)
  rw [finrankSubmoduleDef_10]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank (aux_sym_7328 S.p) b')]
private theorem finrank_le_of_card_lem {e : ℝ} (total : |Fintype.card (aux_sym_6119 S.p dep S.P.N) * aux_sym_6360 (S.aux_decl_164 t) - S.X.aux_sym_7933 S.P| ≤ e) :
    |finrankSubmoduleDef_10 b b' * aux_sym_6360 (S.aux_decl_164 t) -
      S.X.aux_sym_7933 S.P * (finrankSubmoduleDef_10 b b' / Module.finrank (aux_sym_7328 S.p) (aux_sym_9450.aux_sym_5392 S.p dep (aux_sym_7328 S.p) S.P.N))| ≤ e := by
  have pos : (0 : ℝ) < Fintype.card (aux_sym_6119 S.p dep S.P.N) := Nat.cast_pos.2 S.card_lem_2
  obtain ⟨low, high⟩ := S.card_le_lem_30 b b'
  have factor : finrankSubmoduleDef_10 b b' * aux_sym_6360 (S.aux_decl_164 t) - S.X.aux_sym_7933 S.P * (finrankSubmoduleDef_10 b b' / Fintype.card (aux_sym_6119 S.p dep S.P.N)) =
      finrankSubmoduleDef_10 b b' / Fintype.card (aux_sym_6119 S.p dep S.P.N) *
        (Fintype.card (aux_sym_6119 S.p dep S.P.N) * aux_sym_6360 (S.aux_decl_164 t) - S.X.aux_sym_7933 S.P) := by
    field_simp
  rw [S.finrank_lem_2, factor, abs_mul, abs_of_nonneg (div_nonneg low pos.le)]
  exact (mul_le_of_le_one_left (abs_nonneg _) ((div_le_one pos).2 high)).trans total
end AuxNs2746

theorem AuxNs2746.eval_of_submodule_lem (S : AuxNs2746 dep) (t : aux_sym_9450.aux_sym_384 dep → ℕ) {α : Type}
    (b : α → Submodule (aux_sym_7328 S.p) (aux_sym_9450.aux_sym_5392 S.p dep (aux_sym_7328 S.p) S.P.N)) (x y : aux_sym_7815 α) :
    AuxStruct315.rel (x.eval fun a => S.aux_decl_364 t (b a)) (y.eval fun a => S.aux_decl_364 t (b a)) =
      finrankSubmoduleDef_10 (x.eval b) (y.eval b) * aux_sym_6360 (S.aux_decl_164 t) := by
  rw [eval_eq_lem_27 (S.aux_eq_lem_4470 t) (S.aux_eq_lem_7510 t), eval_eq_lem_27 (S.aux_eq_lem_4470 t) (S.aux_eq_lem_7510 t), AuxStruct315.aux_eq_lem_12754, ← S.aux_eq_lem_4470,
    aux_eq_lem_4150, aux_eq_lem_4150, S.finrank_eq_lem_38, S.finrank_eq_lem_38, finrankSubmoduleDef_10, sub_mul]

private theorem AuxNs6098.aux_decl_400 {Q Q' : AuxNs2746 dep → ℝ → Prop} (h : AuxNs6098 dep Q) (h' : AuxNs6098 dep Q')
    (mono : ∀ S C C', C ≤ C' → Q S C → Q S C') (mono' : ∀ S C C', C ≤ C' → Q' S C → Q' S C') :
    AuxNs6098 dep fun S C => Q S C ∧ Q' S C := by
  obtain ⟨C, ε₀, hC, hε, h⟩ := h
  obtain ⟨C', h_step_42220, -, hε', h'⟩ := h'
  exact ⟨max C C', min ε₀ h_step_42220, le_max_of_le_left hC, lt_min hε hε', fun S hS =>
    ⟨mono S _ _ (le_max_left ..) (h S (hS.trans (min_le_left ..))),
      mono' S _ _ (le_max_right ..) (h' S (hS.trans (min_le_right ..)))⟩⟩

private theorem AuxNs2746.aux_le_lem_3757 (S : AuxNs2746 dep) {C C' : ℝ} (h : C ≤ C') :
    C * S.P.ε * S.X.aux_sym_7933 S.P ≤ C' * S.P.ε * S.X.aux_sym_7933 S.P := by
  gcongr
  exacts [S.aux_lt_lem_442.le, S.ok.ε_pos.le]

private theorem aux_le_lem_8418 (dep : ι → ℕ) (C₀ : ℝ) : AuxNs6098 dep fun S C => ∀ t, S.AuxStruct27 t C₀ → ∀ Z b, S.Pair Z b →
    (S.X.AuxStruct4 S.P ≤ Z ∧ Z ≤ S.X.M S.P) ∧ AuxStruct315.aux_decl_247 (S.aux_sym_7112 t Z) (S.aux_decl_364 t b) ≤ C * S.P.ε * S.X.aux_sym_7933 S.P := by
  obtain ⟨C, ε₀, hC, hε, h⟩ := (aux_le_lem_900 dep C₀).aux_decl_400 (nnreal_le_lem_69 dep C₀)
    (fun S _ _ le h t ht z T θ hT => (h t ht z T θ hT).trans (S.aux_le_lem_3757 le))
    (fun S _ _ le h t ht ω γ h₁ h₂ => (h t ht ω γ h₁ h₂).trans (S.aux_le_lem_3757 le))
  refine ⟨C, ε₀, hC, hε, fun S hS t ht Z b pair => ?_⟩
  rcases pair with ⟨z, T, θ, hT, rfl, rfl⟩ | ⟨ω, γ, h₁, h₂, rfl, rfl⟩
  · exact ⟨S.le_of_finset_lem_7 z T θ, (h S hS).1 t ht z T θ hT⟩
  · exact ⟨S.le_of_nnreal_lem_146 ω γ, (h S hS).2 t ht ω γ h₁ h₂⟩

theorem finrank_eval_le_lem (dep : ι → ℕ) : AuxNs6098 dep fun S C => ∀ (α : Type) (Z : α → S.Ω.Sub Unit) b (x y : aux_sym_7815 α),
    (x.AuxNs366 fun a => S.Pair (Z a) (b a)) → (y.AuxNs366 fun a => S.Pair (Z a) (b a)) →
    |AuxStruct315.rel (x.eval Z) (y.eval Z) - S.X.aux_sym_7933 S.P * (finrankSubmoduleDef_10 (x.eval b) (y.eval b) /
      Module.finrank (aux_sym_7328 S.p) (aux_sym_9450.aux_sym_5392 S.p dep (aux_sym_7328 S.p) S.P.N))| ≤ C * (aux_decl_877 x + aux_decl_877 y) * S.P.ε * S.X.aux_sym_7933 S.P := by
  obtain ⟨C₀, ε₀, -, hε₀, gen⟩ := aux_lem_7490 dep
  obtain ⟨C, ε₁, hC, hε₁, h⟩ := (((aux_le_lem_8418 dep C₀).aux_decl_400 (aux_le_lem_9133 dep C₀)
    (fun S _ _ le h t ht Z b pair => ⟨(h t ht Z b pair).1, (h t ht Z b pair).2.trans (S.aux_le_lem_3757 le)⟩)
    fun S _ _ le h t ht Z h₁ h₂ => (h t ht Z h₁ h₂).trans (S.aux_le_lem_3757 le)).aux_decl_400 (aux_sym_134 dep C₀)
    (fun S _ _ le h => ⟨fun t ht Z b pair => ⟨(h.1 t ht Z b pair).1, (h.1 t ht Z b pair).2.trans (S.aux_le_lem_3757 le)⟩,
      fun t ht Z h₁ h₂ => (h.2 t ht Z h₁ h₂).trans (S.aux_le_lem_3757 le)⟩)
    fun S _ _ le h t ht => (h t ht).trans (S.aux_le_lem_3757 le))
  refine ⟨6 * C, min ε₀ ε₁, by positivity, lt_min hε₀ hε₁, fun S hS α Z b x y hx hy => ?_⟩
  obtain ⟨t, ht⟩ := gen S (hS.trans (min_le_left ..))
  obtain ⟨⟨aux_sym_2772, aux_sym_8350⟩, mass⟩ := h S (hS.trans (min_le_right ..))
  have aux_sym_4681 := eval_le_lem_6 (f := S.aux_sym_7112 t) (b := fun a => S.aux_decl_364 t (b a)) (fun Z _ => S.aux_eq_lem_15721 t Z) (aux_sym_8350 t ht)
    (hx.mono fun a => aux_sym_2772 t ht _ _) (hy.mono fun a => aux_sym_2772 t ht _ _)
  have aux_sym_9768 := S.finrank_le_of_card_lem t (x.eval b) (y.eval b) (mass t ht)
  have err : 0 ≤ C * S.P.ε * S.X.aux_sym_7933 S.P := (abs_nonneg _).trans aux_sym_9768
  have size : (1 : ℝ) ≤ aux_decl_877 x + aux_decl_877 y := by exact_mod_cast (aux_le_lem_5951 x).trans (Nat.le_add_right ..)
  rw [S.eval_of_submodule_lem] at aux_sym_4681
  calc _ ≤ _ := abs_sub_le _ (finrankSubmoduleDef_10 (x.eval b) (y.eval b) * aux_sym_6360 (S.aux_decl_164 t)) _
    _ ≤ 5 * (aux_decl_877 x + aux_decl_877 y) * (C * S.P.ε * S.X.aux_sym_7933 S.P) + (aux_decl_877 x + aux_decl_877 y) * (C * S.P.ε * S.X.aux_sym_7933 S.P) :=
      add_le_add aux_sym_4681 (aux_sym_9768.trans (le_mul_of_one_le_left err size))
    _ = _ := by ring

end aux_sym_4249.AuxNs4096.AuxNs5507
