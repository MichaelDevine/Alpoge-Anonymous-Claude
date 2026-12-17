module

public import Proofs.Matrix.MatrixSubmoduleEnnrealMem

@[expose] public section

open Finset (univ mem_univ)
open scoped NNReal ENNReal
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs5675
open AuxStruct26.Sub AuxNs2179

variable {C R : Type} {r r' : aux_sym_9784 C R} {ρ : AuxNs2179 r} {ρ' : AuxNs2179 r'} {k₀ : Tag R}
  {A B : ρ.Sub Unit} {A' B' : ρ'.Sub Unit} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

def aux_sym_7859 (k₀ : Tag R) (W : AuxNs218 ρ.M A B) (W' : AuxNs218 ρ'.M A' B') (ι : Type) [Fintype ι]
    (S : W.N.Sub ι) (S' : W'.N.Sub ι) : Prop :=
  ∃ X X', AuxNs504 ρ ρ' (fun _ : Unit => k₀) ι X X' ∧ (pow ι B ≤ X ∧ X ≤ pow ι A ∧ W.read ι X = S) ∧
    (pow ι B' ≤ X' ∧ X' ≤ pow ι A' ∧ W'.read ι X' = S')

theorem aux_eq_lem_12478 (ρ : AuxNs2179 r) (k₀ : Tag R) : ρ.low (fun _ : Unit => k₀) = ρ.K k₀ := by
  simp [AuxNs2179.low]

private theorem aux_eq_lem_71 {M : AuxStruct328.{0} ℚ} {A B : M.toAuxStruct26.Sub Unit} (W : AuxNs218 M A B) (hBA : B ≤ A)
    {Z : M.toAuxStruct26.Sub ι} (hB : pow ι B ≤ Z) (hA : Z ≤ pow ι A) (h : W.read ι Z = ⊤) : Z = pow ι A :=
  le_antisymm hA <| M.strict <| by
    rw [← W.aux_sym_7505 ι _ _ (AuxStruct26.Sub.aux_lem_22845 hBA) le_rfl hB hA, W.fld_1802, h]
    exact W.N.aux_sym_7315 le_rfl

variable {W : AuxNs218 ρ.M A B} {W' : AuxNs218 ρ'.M A' B'}

namespace aux_sym_7859

theorem aux_sym_9251 (hN : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag R) (a : ι → Tag C)
      (m : Matrix κ ι ℚ), r'.N b a m = r.N b a m) {S S' T T'} (h : aux_sym_7859 k₀ W W' ι S S')
    (h₀ : aux_sym_7859 k₀ W W' ι T T') : W'.N.rel S' T' = W.N.rel S T := by
  obtain ⟨X, X', hX, ⟨hB, hA, rfl⟩, hB', hA', rfl⟩ := h
  obtain ⟨Y, Y', hY, ⟨hC, hD, rfl⟩, hC', hD', rfl⟩ := h₀
  rw [W.aux_sym_7505 _ _ _ hB hA hC hD, W'.aux_sym_7505 _ _ _ hB' hA' hC' hD',
    hX.aux_lem_343 (c := 1) (fun b a m => by rw [hN, one_mul]) hY, ENNReal.coe_one, one_mul]

theorem aux_decl_213 {S S' T T'} (h : aux_sym_7859 k₀ W W' ι S S') (h₀ : aux_sym_7859 k₀ W W' ι T T') :
    aux_sym_7859 k₀ W W' ι (S ⊔ T) (S' ⊔ T') := by
  obtain ⟨X, X', hX, ⟨hB, hA, rfl⟩, hB', hA', rfl⟩ := h
  obtain ⟨Y, Y', hY, ⟨hC, hD, rfl⟩, hC', hD', rfl⟩ := h₀
  exact ⟨_, _, hX.sup hY, ⟨le_sup_of_le_left hB, sup_le hA hD, W.fld_2773 _ _ _ hB hA hC hD⟩,
    le_sup_of_le_left hB', sup_le hA' hD', W'.fld_2773 _ _ _ hB' hA' hC' hD'⟩

theorem aux_decl_208 {S S' T T'} (h : aux_sym_7859 k₀ W W' ι S S') (h₀ : aux_sym_7859 k₀ W W' ι T T') :
    aux_sym_7859 k₀ W W' ι (S ⊓ T) (S' ⊓ T') := by
  obtain ⟨X, X', hX, ⟨hB, hA, rfl⟩, hB', hA', rfl⟩ := h
  obtain ⟨Y, Y', hY, ⟨hC, hD, rfl⟩, hC', hD', rfl⟩ := h₀
  exact ⟨_, _, hX.inf hY, ⟨le_inf hB hC, inf_le_of_left_le hA, W.aux_sym_7258 _ _ _ hB hA hC hD⟩,
    le_inf hB' hC', inf_le_of_left_le hA', W'.aux_sym_7258 _ _ _ hB' hA' hC' hD'⟩
end aux_sym_7859

structure aux_sym_5838 (c₀ : Tag C) (k₀ : Tag R) (A B : ρ.Sub Unit) (A' B' : ρ'.Sub Unit) : Prop where
  hA : A = ρ.U c₀ ⊔ ρ.K k₀
  hB : B = ρ.K k₀
  hA' : A' = ρ'.U c₀ ⊔ ρ'.K k₀
  hB' : B' = ρ'.K k₀
  hN : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag R) (a : ι → Tag C) (m : Matrix κ ι ℚ),
    r'.N b a m = r.N b a m

namespace aux_sym_5838
variable {c₀ : Tag C} (L : aux_sym_5838 c₀ k₀ A B A' B')
include L

theorem le : B ≤ A := by rw [L.hA, L.hB]; exact le_sup_right
theorem le' : B' ≤ A' := by rw [L.hA', L.hB']; exact le_sup_right

theorem map (t : Matrix κ ι ℚ) {S S'} (h : aux_sym_7859 k₀ W W' ι S S') :
    aux_sym_7859 k₀ W W' κ (S.map t) (S'.map t) := by
  obtain ⟨X, X', hX, ⟨hB, hA, rfl⟩, hB', hA', rfl⟩ := h
  have e := hX.map t
  rw [aux_eq_lem_12478, aux_eq_lem_12478, ← L.hB, ← L.hB'] at e
  exact ⟨_, _, e, ⟨le_sup_right, sup_le ((aux_lem_91 t hA).trans (le_of_matrix_lem_94 t A))
    (AuxStruct26.Sub.aux_lem_22845 L.le), W.matrix_fld_14 t X hB hA⟩, le_sup_right,
    sup_le ((aux_lem_91 t hA').trans (le_of_matrix_lem_94 t A')) (AuxStruct26.Sub.aux_lem_22845 L.le'),
    W'.matrix_fld_14 t X' hB' hA'⟩

theorem aux_lem_25342 : aux_sym_7859 k₀ W W' Unit ⊤ ⊤ := by
  have e := AuxNs504.basic (ρ := ρ) (ρ' := ρ') (b₀ := fun _ : Unit => k₀) (fun _ : Unit => c₀)
    (Empty.elim : Empty → Tag R) (1 : Matrix Unit Unit ℚ) 0
    (1 : Matrix Unit Unit ℚ)
  simp only [eq_of_matrix_lem_62, inf_top_eq, matrix_eq_lem_307, Function.comp_def, matrix_eq_lem_342, aux_eq_lem_16223,
    AuxStruct26.Sub.aux_lem_78, aux_eq_lem_12478] at e
  rw [← L.hA, ← L.hA'] at e
  have h := W.fld_1802 Unit
  have h' := W'.fld_1802 Unit
  refine ⟨_, _, e, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> simp_all only [aux_eq_lem_16223, L.le, L.le', le_rfl]

theorem aux_decl_417 (ι : Type) [Fintype ι] : aux_sym_7859 k₀ W W' ι ⊥ ⊥ := by
  simpa only [matrix_eq_lem_244] using L.map (0 : Matrix ι Unit ℚ) L.aux_lem_25342

theorem of_finset_lem_5 {J : Type} (s : Finset J) {S : J → W.N.Sub ι} {S' : J → W'.N.Sub ι}
    (h : ∀ j, aux_sym_7859 k₀ W W' ι (S j) (S' j)) : aux_sym_7859 k₀ W W' ι (s.sup S) (s.sup S') := by
  classical
  induction s using Finset.induction_on with
  | empty => exact L.aux_decl_417 ι
  | insert j s _ ih => rw [Finset.sup_insert, Finset.sup_insert]; exact (h j).aux_decl_213 ih

theorem aux_sym_3327 (q : Matrix μ ι ℚ) {U : ι → W.N.Sub Unit} {U' : ι → W'.N.Sub Unit}
    (h : ∀ i, aux_sym_7859 k₀ W W' Unit (U i) (U' i)) : aux_sym_7859 k₀ W W' μ (aux_sym_3327 q U) (aux_sym_3327 q U') :=
  L.of_finset_lem_5 _ fun i => L.map _ (h i)

theorem top (ι : Type) [Fintype ι] : aux_sym_7859 k₀ W W' ι ⊤ ⊤ := by
  classical
  simpa only [matrix_eq_lem_307, matrix_eq_lem_342, aux_eq_lem_10144] using L.aux_sym_3327 (1 : Matrix ι ι ℚ) fun _ => L.aux_lem_25342

theorem aux_sym_254 (t : Matrix κ ι ℚ) {T T'} (h : aux_sym_7859 k₀ W W' κ T T') :
    aux_sym_7859 k₀ W W' ι (T.aux_sym_254 t) (T'.aux_sym_254 t) := by
  obtain ⟨Z, Z', aux_sym_5944, ⟨h_step_50309, h_step_8684, h_step_36164⟩, h_step_47579, h_step_53321, h_step_46830⟩ := L.top ι
  obtain rfl := aux_eq_lem_71 W L.le h_step_50309 h_step_8684 h_step_36164
  obtain rfl := aux_eq_lem_71 W' L.le' h_step_47579 h_step_53321 h_step_46830
  obtain ⟨Y, Y', hY, ⟨hB, hA, rfl⟩, hB', hA', rfl⟩ := h
  exact ⟨_, _, aux_sym_5944.comap t hY, ⟨le_inf h_step_50309 (iff_of_matrix_lem_2.1 ((le_of_matrix_lem_94 t B).trans hB)),
    inf_le_left, W.matrix_fld_16 t Y hB hA⟩, le_inf h_step_47579 (iff_of_matrix_lem_2.1
    ((le_of_matrix_lem_94 t B').trans hB')), inf_le_left, W'.matrix_fld_16 t Y' hB' hA'⟩

theorem of_finset_lem_6 {J : Type} (s : Finset J) {S : J → W.N.Sub ι} {S' : J → W'.N.Sub ι}
    (h : ∀ j, aux_sym_7859 k₀ W W' ι (S j) (S' j)) : aux_sym_7859 k₀ W W' ι (s.inf S) (s.inf S') := by
  classical
  induction s using Finset.induction_on with
  | empty => exact L.top ι
  | insert j s _ ih => rw [Finset.inf_insert, Finset.inf_insert]; exact (h j).aux_decl_208 ih

theorem aux_sym_6674 (p : Matrix κ μ ℚ) {K : κ → W.N.Sub Unit} {K' : κ → W'.N.Sub Unit}
    (h : ∀ k, aux_sym_7859 k₀ W W' Unit (K k) (K' k)) : aux_sym_7859 k₀ W W' μ (aux_sym_6674 p K) (aux_sym_6674 p K') :=
  L.of_finset_lem_6 _ fun k => L.aux_sym_254 _ (h k)

theorem aux_decl_828 {S S' T T'} (hS : aux_sym_7859 k₀ W W' ι S S') (hT : aux_sym_7859 k₀ W W' κ T T') :
    aux_sym_7859 k₀ W W' (ι × κ) (S.aux_decl_828 T) (S'.aux_decl_828 T') := by
  rw [aux_eq_lem_595, aux_eq_lem_595]
  exact (L.of_finset_lem_6 _ fun _ => L.aux_sym_254 _ hS).aux_decl_208 (L.of_finset_lem_6 _ fun _ => L.aux_sym_254 _ hT)

theorem aux_sym_9251 {S S'} (h : aux_sym_7859 k₀ W W' ι S S') : aux_sym_3844.aux_sym_6360 S = aux_sym_3844.aux_sym_6360 S' := by
  rw [aux_sym_3844.aux_sym_6360, aux_sym_3844.aux_sym_6360, aux_sym_7859.aux_sym_9251 L.hN h (L.aux_decl_417 ι)]

theorem aux_decl_217 {𝒰 : Set (W.N.Sub Unit)} {Q : W'.N.Sub Unit → Prop} (ht : Q ⊤) (hb : Q ⊥)
    (h𝒰 : ∀ U ∈ 𝒰, ∃ U', aux_sym_7859 k₀ W W' Unit U U' ∧ Q U') {S : W.N.Sub ι} (hS : AuxNs362 𝒰 ι S) :
    ∃ S', aux_sym_7859 k₀ W W' ι S S' ∧ ∃ (κ : Type) (_ : Fintype κ) (U' : κ → W'.N.Sub Unit),
      (∀ k, Q (U' k)) ∧ ((∃ q, S' = AuxNs65.aux_sym_3327 q U') ∨ ∃ p, S' = AuxNs65.aux_sym_6674 p U') := by
  obtain ⟨κ, _, U, hU, hS⟩ := aux_eq_lem_11406 hS
  have aux_sym_3749 : ∀ k, ∃ U', aux_sym_7859 k₀ W W' Unit (U k) U' ∧ Q U' := fun k => by
    rcases hU k with h | h | h
    exacts [h𝒰 _ h, ⟨⊤, by rw [h]; exact L.aux_lem_25342, ht⟩, ⟨⊥, by rw [h]; exact L.aux_decl_417 Unit, hb⟩]
  choose U' hU' hQ using aux_sym_3749
  rcases hS with ⟨q, rfl⟩ | ⟨p, rfl⟩
  exacts [⟨_, L.aux_sym_3327 q hU', κ, _, U', hQ, .inl ⟨q, rfl⟩⟩,
    ⟨_, L.aux_sym_6674 p hU', κ, _, U', hQ, .inr ⟨p, rfl⟩⟩]
end aux_sym_5838

theorem aux_le_lem_4834 (ρ : AuxNs2179 r) (k₀ : Tag R) (γ : ℝ → C) (c b : ℝ) :
    ρ.K k₀ ≤ ρ.aux_sym_23 k₀ γ c b ∧ ρ.aux_sym_23 k₀ γ c b ≤ ρ.U ⟨γ 0, c⟩ ⊔ ρ.K k₀ := by
  have h := aux_eq_lem_1104 ρ k₀ γ c b
  refine ⟨h.2 ?_, h.1 ⟨0, le_rfl, by simp⟩⟩
  rintro _ ⟨y, -, rfl⟩
  exact le_sup_right

theorem aux_sym_5838.aux_sym_23 {γ : ℝ → C} {c : ℝ} (L : aux_sym_5838 ⟨γ 0, c⟩ k₀ A B A' B') (b : ℝ) :
    aux_sym_7859 k₀ W W' Unit (W.read Unit (ρ.aux_sym_23 k₀ γ c b)) (W'.read Unit (ρ'.aux_sym_23 k₀ γ c b)) := by
  have h := aux_le_lem_4834 ρ k₀ γ c b
  have h' := aux_le_lem_4834 ρ' k₀ γ c b
  refine ⟨_, _, aux_lem_25097 ρ ρ' k₀ γ c b, ⟨?_, ?_, rfl⟩, ?_, ?_, rfl⟩ <;>
    simp only [aux_eq_lem_16223, L.hA, L.hB, L.hA', L.hB', h.1, h.2, h'.1, h'.2]

end aux_sym_4249.AuxNs65.AuxNs5675
