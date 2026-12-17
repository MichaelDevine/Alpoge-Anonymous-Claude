module

public import Proofs.Measure.MeasureFilterNnreal16
public import Proofs.Measure.MeasureMvpolySubmoduleLe7
public import Proofs.Measure.MeasureMvpolyFilterLe2
public import Proofs.Submodule.FinrankSubmoduleZmod2
import Proofs.Measure.MeasureMvpolyFinrank5

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs4096.AuxNs5507
open aux_sym_3844 AuxStruct26

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

def AuxNs2746.Pair (S : AuxNs2746 dep) (Z : S.Ω.Sub Unit)
    (b : Submodule (aux_sym_7328 S.p) (aux_sym_9450.aux_sym_5392 S.p dep (aux_sym_7328 S.p) S.P.N)) : Prop :=
  (∃ z T θ, (aux_sym_325 dep T).Nonempty ∧ Z = S.finsetCardDef_74 z T θ ∧ b = S.submoduleFinsetDef_7 z T θ) ∨
  ∃ (ω : ι → ℝ≥0) (γ : ℝ), (∀ l, ω l ≤ 1) ∧ (∃ β : aux_sym_9450.aux_sym_384 dep, 1 / 2 ≤ ω β.1.1) ∧
    Z = S.nnrealDef_58 ω γ ∧ b = S.submoduleNnrealDef_9 ω γ
private theorem eval_eq_lem_27 {L L' α : Type} [Lattice L] [Lattice L'] {g : L → L'}
    (sup : ∀ a b, g (a ⊔ b) = g a ⊔ g b) (inf : ∀ a b, g (a ⊓ b) = g a ⊓ g b) (b : α → L)
    (x : aux_sym_7815 α) : (x.eval fun a => g (b a)) = g (x.eval b) := by
  induction x <;> simp [aux_sym_7815.eval, *]

namespace AuxNs2746
variable (S : AuxNs2746 dep) (t : aux_sym_9450.aux_sym_384 dep → ℕ)
  (b b' : Submodule (aux_sym_7328 S.p) (aux_sym_9450.aux_sym_5392 S.p dep (aux_sym_7328 S.p) S.P.N))
private theorem aux_eq_lem_4470 : S.aux_decl_364 t (b ⊔ b') = S.aux_decl_364 t b ⊔ S.aux_decl_364 t b' := by
  simp only [aux_decl_364, Submodule.map_sup, eq_of_submodule_lem_29]
private theorem aux_eq_lem_7510 : S.aux_decl_364 t (b ⊓ b') = S.aux_decl_364 t b ⊓ S.aux_decl_364 t b' := by
  simp only [aux_decl_364, Submodule.map_inf _ S.h.bas.equivFun.injective, eq_of_submodule_lem_7]
private theorem card_lem_2 : 0 < Fintype.card (aux_sym_6119 S.p dep S.P.N) := by
  have := S.ok.aux_sym_7269
  rw [S.ok.aux_sym_4008] at this
  refine Fintype.card_pos_iff.2 ⟨⟨0, ?_⟩⟩
  simp only [aux_sym_9450.aux_sym_10383, map_zero]
  nlinarith [mul_pos S.ok.ε_pos S.ok.ε_pos]
private theorem card_le_lem_30 : 0 ≤ finrankSubmoduleDef_10 b b' ∧ finrankSubmoduleDef_10 b b' ≤ Fintype.card (aux_sym_6119 S.p dep S.P.N) := by
  haveI := Module.Finite.of_basis S.h.bas
  have h₁ : (Module.finrank (aux_sym_7328 S.p) b' : ℝ) ≤ Module.finrank (aux_sym_7328 S.p) ↥(b ⊔ b') :=
    Nat.cast_le.2 (Submodule.finrank_mono le_sup_right)
  have h₂ : (Module.finrank (aux_sym_7328 S.p) ↥(b ⊔ b') : ℝ) ≤ Fintype.card (aux_sym_6119 S.p dep S.P.N) := by
    rw [← Module.finrank_eq_card_basis S.h.bas]; exact Nat.cast_le.2 (Submodule.finrank_le _)
  exact ⟨sub_nonneg.2 h₁, by
    unfold finrankSubmoduleDef_10; linarith [(Module.finrank (aux_sym_7328 S.p) b').cast_nonneg (α := ℝ)]⟩
private theorem finrank_le_of_card_lem {e : ℝ}
    (total : |Fintype.card (aux_sym_6119 S.p dep S.P.N) * aux_sym_6360 (S.aux_decl_164 t) - S.X.aux_sym_7933 S.P| ≤ e) :
    |finrankSubmoduleDef_10 b b' * aux_sym_6360 (S.aux_decl_164 t) -
      S.X.aux_sym_7933 S.P * (finrankSubmoduleDef_10 b b' /
        Module.finrank (aux_sym_7328 S.p) (aux_sym_9450.aux_sym_5392 S.p dep (aux_sym_7328 S.p) S.P.N))| ≤ e := by
  obtain ⟨h₀, h₁⟩ := card_le_lem_30 S b b'
  have hn : (0 : ℝ) < Fintype.card (aux_sym_6119 S.p dep S.P.N) := by exact_mod_cast card_lem_2 S
  rw [Module.finrank_eq_card_basis S.h.bas]
  have : finrankSubmoduleDef_10 b b' * aux_sym_6360 (S.aux_decl_164 t) - S.X.aux_sym_7933 S.P * (finrankSubmoduleDef_10 b b' / Fintype.card (aux_sym_6119 S.p dep S.P.N)) =
      finrankSubmoduleDef_10 b b' / Fintype.card (aux_sym_6119 S.p dep S.P.N) *
        (Fintype.card (aux_sym_6119 S.p dep S.P.N) * aux_sym_6360 (S.aux_decl_164 t) - S.X.aux_sym_7933 S.P) := by
    field_simp
  rw [this, abs_mul, abs_of_nonneg (div_nonneg h₀ hn.le)]
  exact (mul_le_mul (div_le_one_of_le₀ h₁ hn.le) total (abs_nonneg _) zero_le_one).trans
    (one_mul e).le
end AuxNs2746

theorem AuxNs2746.eval_of_submodule_lem (S : AuxNs2746 dep) (t : aux_sym_9450.aux_sym_384 dep → ℕ) {α : Type}
    (b : α → Submodule (aux_sym_7328 S.p) (aux_sym_9450.aux_sym_5392 S.p dep (aux_sym_7328 S.p) S.P.N)) (x y : aux_sym_7815 α) :
    AuxStruct315.rel (x.eval fun a => S.aux_decl_364 t (b a)) (y.eval fun a => S.aux_decl_364 t (b a)) =
      finrankSubmoduleDef_10 (x.eval b) (y.eval b) * aux_sym_6360 (S.aux_decl_164 t) := by
  rw [eval_eq_lem_27 (AuxNs2746.aux_eq_lem_4470 S t) (AuxNs2746.aux_eq_lem_7510 S t), eval_eq_lem_27 (AuxNs2746.aux_eq_lem_4470 S t) (AuxNs2746.aux_eq_lem_7510 S t),
    AuxStruct315.aux_eq_lem_12754, ← AuxNs2746.aux_eq_lem_4470]
  show aux_sym_6360 _ - aux_sym_6360 _ = _
  rw [AuxNs4360.finrank_eq_lem_38 S t, AuxNs4360.finrank_eq_lem_38 S t, finrankSubmoduleDef_10, sub_mul]

private theorem AuxNs6098.aux_decl_400 {Q Q' : AuxNs2746 dep → ℝ → Prop} (h : AuxNs6098 dep Q) (h' : AuxNs6098 dep Q')
    (mono : ∀ S C C', C ≤ C' → Q S C → Q S C') (mono' : ∀ S C C', C ≤ C' → Q' S C → Q' S C') :
    AuxNs6098 dep fun S C => Q S C ∧ Q' S C := by
  obtain ⟨C, ε, hC, hε, q⟩ := h
  obtain ⟨C', ε', -, hε', q'⟩ := h'
  exact ⟨max C C', min ε ε', le_max_of_le_left hC, lt_min hε hε', fun S hS =>
    ⟨mono S _ _ (le_max_left _ _) (q S (hS.trans (min_le_left _ _))),
      mono' S _ _ (le_max_right _ _) (q' S (hS.trans (min_le_right _ _)))⟩⟩

private theorem AuxNs2746.aux_le_lem_3757 (S : AuxNs2746 dep) {C C' : ℝ} (h : C ≤ C') :
    C * S.P.ε * S.X.aux_sym_7933 S.P ≤ C' * S.P.ε * S.X.aux_sym_7933 S.P := by
  gcongr
  exacts [S.aux_lt_lem_442.le, S.ok.ε_pos.le]

private theorem aux_le_lem_8418 (dep : ι → ℕ) (C₀ : ℝ) :
    AuxNs6098 dep fun S C => ∀ t, S.AuxStruct27 t C₀ → ∀ Z b, S.Pair Z b →
    (S.X.AuxStruct4 S.P ≤ Z ∧ Z ≤ S.X.M S.P) ∧
      AuxStruct315.aux_decl_247 (S.aux_sym_7112 t Z) (S.aux_decl_364 t b) ≤ C * S.P.ε * S.X.aux_sym_7933 S.P := by
  obtain ⟨C, ε, hC, hε, q⟩ := (aux_le_lem_900 dep C₀).aux_decl_400 (nnreal_le_lem_69 dep C₀)
    (fun S _ _ h q t g z T θ n => (q t g z T θ n).trans (S.aux_le_lem_3757 h))
    (fun S _ _ h q t g ω γ h₁ h₂ => (q t g ω γ h₁ h₂).trans (S.aux_le_lem_3757 h))
  refine ⟨C, ε, hC, hε, fun S hS t g Z b hP => ?_⟩
  rcases hP with ⟨z, T, θ, n, rfl, rfl⟩ | ⟨ω, γ, h₁, h₂, rfl, rfl⟩
  exacts [⟨⟨le_sup_right, sup_le inf_le_left S.aux_le_lem_3287⟩, (q S hS).1 t g z T θ n⟩,
    ⟨⟨le_sup_right, sup_le inf_le_left S.aux_le_lem_3287⟩, (q S hS).2 t g ω γ h₁ h₂⟩]

theorem finrank_eval_le_lem (dep : ι → ℕ) :
    AuxNs6098 dep fun S C => ∀ (α : Type) (Z : α → S.Ω.Sub Unit) b (x y : aux_sym_7815 α),
    (x.AuxNs366 fun a => S.Pair (Z a) (b a)) → (y.AuxNs366 fun a => S.Pair (Z a) (b a)) →
    |AuxStruct315.rel (x.eval Z) (y.eval Z) - S.X.aux_sym_7933 S.P * (finrankSubmoduleDef_10 (x.eval b) (y.eval b) /
      Module.finrank (aux_sym_7328 S.p) (aux_sym_9450.aux_sym_5392 S.p dep (aux_sym_7328 S.p) S.P.N))| ≤
        C * (aux_decl_877 x + aux_decl_877 y) * S.P.ε * S.X.aux_sym_7933 S.P := by
  obtain ⟨C₀, ε₀, -, hε₀, gen⟩ := aux_lem_7490 dep
  obtain ⟨C₁, ε₁, hC₁, hε₁, aux_sym_3679⟩ := aux_le_lem_8418 dep C₀
  obtain ⟨C₂, ε₂, -, hε₂, aux_sym_7112⟩ := aux_le_lem_9133 dep C₀
  obtain ⟨C₃, ε₃, -, h_step_30115, tot⟩ := aux_sym_134 dep C₀
  refine ⟨6 * max C₁ (max C₂ C₃), min ε₀ (min ε₁ (min ε₂ ε₃)), by positivity,
    lt_min hε₀ (lt_min hε₁ (lt_min hε₂ h_step_30115)), fun S hS α Z b x y hx hy => ?_⟩
  simp only [le_min_iff] at hS
  obtain ⟨s₀, s₁, s₂, s₃⟩ := hS
  obtain ⟨t, ht⟩ := gen S s₀
  have k₁ := S.aux_le_lem_3757 (le_max_left C₁ (max C₂ C₃))
  have k₂ := S.aux_le_lem_3757 ((le_max_left C₂ C₃).trans (le_max_right C₁ _))
  have k₃ := S.aux_le_lem_3757 ((le_max_right C₂ C₃).trans (le_max_right C₁ _))
  have pair : ∀ a, S.Pair (Z a) (b a) → _ := fun a h =>
    (aux_sym_3679 S s₁ t ht (Z a) (b a) h).imp_right fun d => d.trans k₁
  have rel := eval_le_lem_6 (O := S.X.AuxStruct4 S.P) (M := S.X.M S.P) (c := aux_sym_6360 (S.X.AuxStruct4 S.P))
    (fun A _ h => S.aux_eq_lem_15721 t A h) (fun A h₁ h₂ => (aux_sym_7112 S s₂ t ht A h₁ h₂).trans k₂)
    (hx.mono pair) (hy.mono pair)
  rw [AuxNs2746.eval_of_submodule_lem] at rel
  have tt := (tot S s₃ t ht).trans k₃
  have aux_sym_3555 := AuxNs2746.finrank_le_of_card_lem S t (x.eval b) (y.eval b) tt
  have hw : (1 : ℝ) ≤ aux_decl_877 x + aux_decl_877 y := by exact_mod_cast (aux_le_lem_5951 x).trans (Nat.le_add_right _ _)
  have := abs_sub_le (AuxStruct315.rel (x.eval Z) (y.eval Z)) (finrankSubmoduleDef_10 (x.eval b) (y.eval b) * aux_sym_6360 (S.aux_decl_164 t))
    (S.X.aux_sym_7933 S.P * (finrankSubmoduleDef_10 (x.eval b) (y.eval b) /
      Module.finrank (aux_sym_7328 S.p) (aux_sym_9450.aux_sym_5392 S.p dep (aux_sym_7328 S.p) S.P.N)))
  nlinarith [mul_nonneg (sub_nonneg.2 hw) ((abs_nonneg _).trans tt)]

end aux_sym_4249.AuxNs4096.AuxNs5507
