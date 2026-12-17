module

public import Proofs.Measure.MeasureMatrixTendstoDefs9
public import Proofs.General.AuxModule21

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355
namespace AuxNs1252
open aux_sym_279 AuxStruct26.Sub Matrix

structure aux_sym_5458 (A : aux_sym_279) (σ : AuxNs4239) where
  ι : ℕ → Type
  [fin : ∀ J, Fintype (ι J)]
  S : ∀ J, A.M.Sub (ι J)
  word : ∀ J, A.AuxNs457 (S J)
  aux_sym_5339 : AuxNs3690 σ fun J => Fintype.card (ι J)
attribute [instance] aux_sym_5458.fin

variable {A : aux_sym_279} {σ : AuxNs4239} {ρ ρ' κ : Type} [Fintype ρ] [Fintype ρ'] [Fintype κ]

namespace aux_sym_5458
abbrev AuxNs196 (X : aux_sym_5458 A σ) (ρ : Type) : Type := ∀ J, Matrix ρ (X.ι J) ℚ

theorem card_lem_92 (X Y : aux_sym_5458 A σ) : AuxNs3690 σ fun J => Fintype.card (X.ι J ⊕ Y.ι J) := by
  simpa only [Fintype.card_sum] using X.aux_sym_5339.add Y.aux_sym_5339
theorem card_lem_104 (X : κ → aux_sym_5458 A σ) : AuxNs3690 σ fun J => Fintype.card (Σ i, (X i).ι J) := by
  simpa only [Fintype.card_sigma] using AuxNs3690.aux_sym_39 Finset.univ fun i => (X i).aux_sym_5339
@[reducible] def top (A : aux_sym_279) (σ : AuxNs4239) (ρ : Type) [Fintype ρ] : aux_sym_5458 A σ :=
  ⟨fun _ => ρ, fun _ => ⊤, fun _ => aux_sym_5968, aux_lem_12576 σ _⟩
@[reducible] def aux_decl_306 (X Y : aux_sym_5458 A σ) : aux_sym_5458 A σ :=
  ⟨fun J => X.ι J ⊕ Y.ι J, fun J => aux_decl_764 (X.S J) (Y.S J),
    fun J => aux_lem_33532 (X.word J) (Y.word J), card_lem_92 X Y⟩
@[reducible] def aux_decl_341 (X : κ → aux_sym_5458 A σ) : aux_sym_5458 A σ :=
  ⟨fun J => Σ i, (X i).ι J, fun J => ⨅ i, ((X i).S J).aux_sym_254 (aux_sym_10991 ℚ (Sigma.mk i)),
    fun J => i_inf_lem_4 fun i => of_matrix_lem_107 _ ((X i).word J), card_lem_104 X⟩

theorem aux_iff_lem_22 {X : κ → aux_sym_5458 A σ} {J : ℕ} {x} :
    x ∈ ((aux_decl_341 X).S J).1 ↔ ∀ i, (fun a => x ⟨i, a⟩) ∈ ((X i).S J).1 := by
  let S i : A.M.Sub (Σ i, (X i).ι J) := ((X i).S J).aux_sym_254 (aux_sym_10991 ℚ (Sigma.mk i))
  suffices x ∈ (⨅ i, S i).1 ↔ ∀ i, x ∈ (S i).1 by simpa [S, AuxStruct26.Sub.iff_of_matrix_lem, aux_eq_lem_8387]
  exact ⟨fun h i => AuxStruct26.Sub.aux_iff_lem_16.1 (iInf_le S i) h, fun h => AuxStruct26.Sub.aux_iff_lem_16.1
    (le_iInf fun i => iInf_le (fun i => (S i).1) i :
      (show A.M.Sub _ from ⟨_, A.M.toAuxStruct26.i_inf_mem_lem fun i => (S i).2⟩) ≤ _)
      ((Submodule.mem_iInf _).2 h)⟩
end aux_sym_5458

def aux_sym_3327 {X : κ → aux_sym_5458 A σ} (t : ∀ i, (X i).AuxNs196 ρ) : (aux_sym_5458.aux_decl_341 X).AuxNs196 ρ :=
  fun J => of fun j p => t p.1 J j p.2

omit [Fintype ρ] in
theorem sum_of_matrix_lem_4 {ι : κ → Type} [∀ i, Fintype (ι i)] (t : ∀ i, Matrix ρ (ι i) ℚ)
    (x : (Σ i, ι i) → A.M.W) :
    aux_sym_47 A.M.W (of fun j (p : Σ i, ι i) => t p.1 j p.2) x =
      ∑ i, aux_sym_47 A.M.W (t i) fun a => x ⟨i, a⟩ := by
  funext k; simp [aux_sym_9294, Fintype.sum_sigma]
omit [Fintype ρ] in
theorem sum_eq_lem_753 {X : κ → aux_sym_5458 A σ} (t : ∀ i, (X i).AuxNs196 ρ) (J : ℕ) (x : (Σ i, (X i).ι J) → A.M.W) :
    aux_sym_47 A.M.W (aux_sym_3327 t J) x = ∑ i, aux_sym_47 A.M.W (t i J) fun a => x ⟨i, a⟩ :=
  sum_of_matrix_lem_4 (fun i => t i J) x
open Classical in
def matrixDef_326 (σ : AuxNs4239) (ρ : Type) (φ : ℝ) (J : ℕ) : Matrix ρ ρ ℚ := expDef_84 (σ.u J) (-φ) • 1

open Classical in
omit [Fintype ρ] in
theorem aux_eq_lem_14769 (φ : ℝ) (J : ℕ) (k j : ρ) :
    matrixDef_326 σ ρ φ J k j = if k = j then expDef_84 (σ.u J) (-φ) else 0 := by
  simp [matrixDef_326, one_apply]
theorem aux_eq_lem_13572 (φ : ℝ) (J : ℕ) (x : ρ → A.M.W) :
    aux_sym_47 A.M.W (matrixDef_326 σ ρ φ J) x = expDef_84 (σ.u J) (-φ) • x := by
  classical
  rw [matrixDef_326, aux_eq_lem_12521, aux_sym_324]
def aux_sym_2512 (a : ℝ) (X' : aux_sym_5458 A σ) (t' : X'.AuxNs196 ρ) (X : aux_sym_5458 A σ) (t : X.AuxNs196 ρ) : Prop :=
  ∃ g : ∀ J, Matrix (X.ι J) (X'.ι J) ℚ, AuxNs5455 σ a g ∧ ∀ᶠ J in (σ.𝒰 : Filter ℕ), ∀ x ∈ (X'.S J).1,
    aux_sym_47 A.M.W (g J) x ∈ (X.S J).1 ∧ aux_sym_47 A.M.W (t' J) x = aux_sym_47 A.M.W (t J) (aux_sym_47 A.M.W (g J) x)

section Calculus
omit [Fintype ρ] [Fintype ρ']
variable {a b : ℝ} {X X' X'' Y : aux_sym_5458 A σ} {t : X.AuxNs196 ρ} {t' : X'.AuxNs196 ρ} {t'' : X''.AuxNs196 ρ}
  {s : Y.AuxNs196 ρ}

theorem aux_sym_2512.aux_lem_1078 (f : ∀ J, X.ι J → X'.ι J) (h : ∀ J, ∀ x ∈ (X'.S J).1,
    x ∘ f J ∈ (X.S J).1 ∧ aux_sym_47 A.M.W (t' J) x = aux_sym_47 A.M.W (t J) (x ∘ f J)) :
    aux_sym_2512 0 X' t' X t :=
  ⟨fun J => aux_sym_10991 ℚ (f J), aux_lem_20821 f, .of_forall fun J x hx => by
    simpa only [aux_eq_lem_8387] using h J x hx⟩
theorem aux_sym_2512.aux_lem_439 {t t' : X.AuxNs196 ρ} (h : ∀ J, t' J = t J) : aux_sym_2512 0 X t' X t :=
  aux_sym_2512.aux_lem_1078 (fun _ => id) fun J x hx => ⟨hx, by rw [h]; rfl⟩
theorem aux_sym_2512.aux_sym_169 (X : aux_sym_5458 A σ) (t : X.AuxNs196 ρ) : aux_sym_2512 0 X t X t := aux_sym_2512.aux_lem_439 fun _ => rfl
theorem aux_sym_2512.mono (h : aux_sym_2512 a X' t' X t) (le : a ≤ b) : aux_sym_2512 b X' t' X t :=
  h.imp fun _ ⟨hg, e⟩ => ⟨hg.mono le, e⟩
theorem aux_sym_2512.trans' (h' : aux_sym_2512 a X'' t'' X' t') (h : aux_sym_2512 b X' t' X t) : aux_sym_2512 (a + b) X'' t'' X t := by
  obtain ⟨g', hg', e'⟩ := h'
  obtain ⟨g, hg, e⟩ := h
  refine ⟨_, (AuxNs5455.mul X'.aux_sym_5339 hg hg').mono (add_comm b a).le, ?_⟩
  filter_upwards [e', e] with J h₁ h₂ x hx
  simp only [aux_sym_10662]
  exact ⟨(h₂ _ (h₁ x hx).1).1, (h₁ x hx).2.trans (h₂ _ (h₁ x hx).1).2⟩
theorem aux_sym_2512.trans (h' : aux_sym_2512 a X'' t'' X' t') (h : aux_sym_2512 0 X' t' X t) : aux_sym_2512 a X'' t'' X t := by
  simpa using h'.trans' h
theorem aux_sym_2512.aux_sym_256 : aux_sym_2512 a X' (fun _ => 0) X t :=
  ⟨fun _ => 0, matrix_lem_132, .of_forall fun J x _ => by
    simp only [aux_sym_2933, map_zero, and_true]; exact zero_mem _⟩
theorem aux_sym_2512.add {t₁ t₂ : X'.AuxNs196 ρ} (h₁ : aux_sym_2512 a X' t₁ X t) (h₂ : aux_sym_2512 a X' t₂ X t) :
    aux_sym_2512 a X' (fun J => t₁ J + t₂ J) X t := by
  obtain ⟨g₁, hg₁, e₁⟩ := h₁
  obtain ⟨g₂, hg₂, e₂⟩ := h₂
  refine ⟨_, hg₁.add hg₂, ?_⟩
  filter_upwards [e₁, e₂] with J h₁ h₂ x hx
  simp only [aux_eq_lem_4112, map_add, (h₁ x hx).2, (h₂ x hx).2, and_true]
  exact add_mem (h₁ x hx).1 (h₂ x hx).1
theorem aux_sym_2512.aux_sym_39 {I : Type} (s : Finset I) {t' : I → X'.AuxNs196 ρ} (h : ∀ i, aux_sym_2512 a X' (t' i) X t) :
    aux_sym_2512 a X' (fun J => ∑ i ∈ s, t' i J) X t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact aux_sym_2512.aux_sym_256
  | insert i s hi ih => simpa only [Finset.sum_insert hi] using (h i).add ih
theorem aux_sym_2512.aux_lem_287 {t t' : X.AuxNs196 ρ} {c : ℕ → ℚ} (hc : AuxNs6104 σ a c) (h : ∀ J, t' J = c J • t J) :
    aux_sym_2512 a X t' X t := by
  refine ⟨_, (AuxNs5455.smul hc (aux_lem_20821 fun J => @id (X.ι J))).mono (add_zero a).le,
    .of_forall fun J x hx => ?_⟩
  simp only [aux_eq_lem_12521, aux_eq_lem_8387, h J, map_smul, Function.comp_id, and_true]
  exact Submodule.smul_mem _ _ hx
theorem aux_sym_2512.mul [Fintype ρ] (h : aux_sym_2512 a X' t' X t) (p : ℕ → Matrix ρ' ρ ℚ) :
    aux_sym_2512 a X' (fun J => p J * t' J) X fun J => p J * t J :=
  h.imp fun _ ⟨hg, e⟩ => ⟨hg, e.mono fun J h x hx =>
    ⟨(h x hx).1, by simp only [aux_sym_10662, (h x hx).2]⟩⟩
theorem aux_sym_2512.smul (h : aux_sym_2512 a X' t' X t) (c : ℕ → ℚ) :
    aux_sym_2512 a X' (fun J => c J • t' J) X fun J => c J • t J :=
  h.imp fun _ ⟨hg, e⟩ => ⟨hg, e.mono fun J h x hx =>
    ⟨(h x hx).1, by simp only [aux_eq_lem_12521, (h x hx).2]⟩⟩
theorem aux_sym_2512.aux_decl_306 (h' : aux_sym_2512 a X' t' X t) (h'' : aux_sym_2512 a X'' t'' X t) :
    aux_sym_2512 a (X'.aux_decl_306 X'') (fun J => fromCols (t' J) (t'' J)) X t := by
  obtain ⟨g', hg', e'⟩ := h'
  obtain ⟨g'', h_step_55590, e''⟩ := h''
  refine ⟨_, hg'.matrix_lem_2 h_step_55590, ?_⟩
  filter_upwards [e', e''] with J h₁ h₂ x hx
  obtain ⟨m₁, q₁⟩ := h₁ _ (AuxStruct26.Sub.aux_iff_lem_1132.1 hx).1
  obtain ⟨m₂, q₂⟩ := h₂ _ (AuxStruct26.Sub.aux_iff_lem_1132.1 hx).2
  simp only [aux_sym_573, q₁, q₂, map_add, and_true]
  exact add_mem m₁ m₂
theorem aux_sym_2512.aux_decl_341 {X' : κ → aux_sym_5458 A σ} {t' : ∀ i, (X' i).AuxNs196 ρ} (h : ∀ i, aux_sym_2512 a (X' i) (t' i) X t) :
    aux_sym_2512 a (aux_sym_5458.aux_decl_341 X') (aux_sym_3327 t') X t := by
  choose g hg e using h
  refine ⟨_, AuxNs5455.aux_decl_341 hg, ?_⟩
  filter_upwards [eventually_all.2 e] with J aux_sym_5952 x hx
  have hx := aux_sym_5458.aux_iff_lem_22.1 hx
  rw [sum_of_matrix_lem_4 (fun i => g i J), sum_eq_lem_753, map_sum]
  exact ⟨Submodule.sum_mem _ fun i _ => (aux_sym_5952 i _ (hx i)).1,
    Finset.sum_congr rfl fun i _ => (aux_sym_5952 i _ (hx i)).2⟩
theorem aux_sym_2512.aux_lem_60 (X Y : aux_sym_5458 A σ) (t : X.AuxNs196 ρ) (s : Y.AuxNs196 ρ) :
    aux_sym_2512 0 X t (X.aux_decl_306 Y) fun J => fromCols (t J) (s J) := by
  classical
  refine ⟨_, (aux_lem_20821 fun J => @Sum.inl (X.ι J) (Y.ι J)).matrix_lem_3, .of_forall fun J x hx =>
    ⟨AuxStruct26.Sub.aux_iff_lem_1132.2 ⟨?_, ?_⟩, ?_⟩⟩ <;> simp [aux_sym_573, aux_sym_9294, aux_sym_10991, hx, ← Pi.zero_def]
theorem aux_sym_2512.aux_lem_608 (X Y : aux_sym_5458 A σ) (t : X.AuxNs196 ρ) (s : Y.AuxNs196 ρ) :
    aux_sym_2512 0 Y s (X.aux_decl_306 Y) fun J => fromCols (t J) (s J) := by
  classical
  refine ⟨_, (aux_lem_20821 fun J => @Sum.inr (X.ι J) (Y.ι J)).matrix_lem_3, .of_forall fun J x hx =>
    ⟨AuxStruct26.Sub.aux_iff_lem_1132.2 ⟨?_, ?_⟩, ?_⟩⟩ <;> simp [aux_sym_573, aux_sym_9294, aux_sym_10991, hx, ← Pi.zero_def]
theorem aux_sym_2512.aux_sym_362 (X : κ → aux_sym_5458 A σ) (t : ∀ i, (X i).AuxNs196 ρ) (i : κ) :
    aux_sym_2512 0 (X i) (t i) (aux_sym_5458.aux_decl_341 X) (aux_sym_3327 t) := by
  classical
  refine ⟨_, (aux_lem_20821 fun J => @Sigma.mk κ (fun j => (X j).ι J) i).matrix_lem_3,
    .of_forall fun J x hx => ⟨aux_sym_5458.aux_iff_lem_22.2 fun j => ?_, ?_⟩⟩
  · by_cases hj : j = i
    · subst hj; simpa [aux_sym_9294, aux_sym_10991] using hx
    · simp [aux_sym_9294, aux_sym_10991, hj, ← Pi.zero_def]
  · rw [sum_eq_lem_753, Finset.sum_eq_single i (fun j _ hj => by simp [aux_sym_9294, aux_sym_10991, hj, ← Pi.zero_def])
      (by simp)]
    simp [aux_sym_9294, aux_sym_10991]
end Calculus

end AuxNs1252
end aux_sym_4249
