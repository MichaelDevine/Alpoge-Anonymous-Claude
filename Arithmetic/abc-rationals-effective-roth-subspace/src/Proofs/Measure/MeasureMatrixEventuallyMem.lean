module

public import Proofs.Measure.MeasureMatrixFilter4
import Proofs.General.AuxLemmas307
import Proofs.Matrix.MatrixComapSumIff
import Proofs.Measure.MeasureIntegrableIntegralLe8

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355
namespace aux_sym_279
variable {A : aux_sym_279} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem aux_mem_lem_1565 (A : aux_sym_279) : (⊤ : A.M.Sub Unit) ∈ A.aux_decl_72 := A.toAuxStruct53.aux_mem_lem_1565
theorem aux_mem_lem_1256 (A : aux_sym_279) : (⊥ : A.M.Sub Unit) ∈ A.aux_decl_72 := A.toAuxStruct53.aux_mem_lem_1256
theorem aux_lem_27599 {U : A.M.Sub Unit} (h : U ∈ A.aux_decl_72) : A.AuxNs457 U := AuxStruct26.AuxNs457.gen h
theorem aux_sym_9692 : A.AuxNs457 (⊥ : A.M.Sub ι) := AuxStruct26.AuxNs457.bot ι
theorem aux_sym_5968 : A.AuxNs457 (⊤ : A.M.Sub ι) := AuxStruct26.AuxNs457.top ι
theorem aux_lem_2807 {S S' : A.M.Sub ι} (h : A.AuxNs457 S) (h' : A.AuxNs457 S') : A.AuxNs457 (S ⊓ S') := AuxStruct26.AuxNs457.inf h h'
theorem aux_lem_28282 {S S' : A.M.Sub ι} (h : A.AuxNs457 S) (h' : A.AuxNs457 S') : A.AuxNs457 (S ⊔ S') := AuxStruct26.AuxNs457.sup h h'
theorem of_matrix_lem_316 (t : Matrix κ ι ℚ) {S : A.M.Sub ι} (h : A.AuxNs457 S) : A.AuxNs457 (S.map t : A.M.Sub κ) := AuxStruct26.AuxNs457.map t h
theorem of_matrix_lem_107 (t : Matrix κ ι ℚ) {S : A.M.Sub κ} (h : A.AuxNs457 S) : A.AuxNs457 (S.aux_sym_254 t : A.M.Sub ι) :=
  AuxStruct26.AuxNs457.comap t h
theorem of_matrix_lem_368 (t : Matrix κ ι ℤ) {S : A.M.Sub ι} (h : A.AuxNs457 S) : A.AuxNs457 (aux_decl_255 t S) :=
  aux_lem_2807 h (of_matrix_lem_107 _ aux_sym_9692)
theorem aux_lem_33532 {S : A.M.Sub ι} {S' : A.M.Sub κ} (h : A.AuxNs457 S) (h' : A.AuxNs457 S') : A.AuxNs457 (aux_decl_764 S S') :=
  AuxStruct26.AuxNs457.aux_sym_6126 h h'
theorem aux_lem_31152 {J : Type} [Fintype J] {S : J → A.M.Sub ι} (h : ∀ j, A.AuxNs457 (S j)) :
    A.AuxNs457 (AuxStruct26.Sub.aux_decl_151 S : A.M.Sub (ι × J)) := AuxStruct26.AuxNs457.aux_decl_151 h
theorem i_inf_lem_4 {J : Type} [Finite J] {S : J → A.M.Sub ι} (h : ∀ j, A.AuxNs457 (S j)) : A.AuxNs457 (⨅ j, S j) :=
  aux_sym_3844.aux_lem_10398 (Set.finite_range _) (Set.forall_mem_range.2 h)
theorem aux_lem_25029 {U : ι → A.M.Sub Unit} (h : ∀ j, A.AuxNs457 (U j)) : A.AuxNs457 (aux_sym_10033.aux_sym_3244 U) :=
  i_inf_lem_4 fun j => of_matrix_lem_107 _ (h j)
theorem aux_lem_15512 (g : aux_sym_4202 aux_sym_247) {S : A.M.Sub ι} (h : A.AuxNs457 S) : A.AuxNs457 ((A.act.hom g).app ι S) := h.aux_sym_47 g

theorem of_matrix_lem_379 {P : ∀ (ι : Type) [Fintype ι], A.M.Sub ι → Prop}
    (step : ∀ U ∈ A.aux_decl_72, P Unit U)
    (hsum : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (S : A.M.Sub ι) (S' : A.M.Sub κ), A.AuxNs457 S → A.AuxNs457 S' →
      P ι S → P κ S' → P (ι ⊕ κ) (aux_decl_764 S S'))
    (h_step_3546 : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (S : A.M.Sub ι), A.AuxNs457 S → P ι S → P κ (aux_decl_290 e S))
    (h_step_5657 : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (g : Matrix κ ι ℤ) (S : A.M.Sub ι), A.AuxNs457 S →
      Function.Injective g.mulVec → P ι S → P κ (aux_sym_4418 g S))
    (h_step_26491 : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (S : A.M.Sub (ι ⊕ κ)), A.AuxNs457 S → P (ι ⊕ κ) S →
      P κ (flat S) ∧ P ι (aux_sym_8652 S))
    {S : A.M.Sub ι} (h : A.AuxNs457 S) : P ι S := by
  have closed : AuxNs6538 fun ι _ (S : A.M.Sub ι) => A.AuxNs457 S ∧ P ι S :=
    { top := ⟨aux_sym_5968, step ⊤ A.aux_mem_lem_1565⟩
      sum := fun h h' => ⟨aux_lem_33532 h.1 h'.1, hsum _ _ h.1 h'.1 h.2 h'.2⟩
      perm := fun e _ h => ⟨of_matrix_lem_316 _ h.1, h_step_3546 e _ h.1 h.2⟩
      aux_sym_4418 := fun g _ hg h => ⟨of_matrix_lem_316 _ h.1, h_step_5657 g _ h.1 hg h.2⟩
      flat := fun h => ⟨of_matrix_lem_107 _ h.1, (h_step_26491 _ h.1 h.2).1⟩
      aux_sym_8652 := fun h => ⟨of_matrix_lem_316 _ h.1, (h_step_26491 _ h.1 h.2).2⟩ }
  exact (closed.aux_lem_325 (fun U hU => ⟨aux_lem_27599 hU, step U hU⟩) h).2

variable {y z : A.M.F}
theorem AuxNs1526.aux_lem_528 {s : Set (A.M.Sub Unit)} (fin : s.Finite) (hs : ∀ S ∈ s, A.AuxNs457 S)
    (h : ∀ a, y.step a = ⊤ ∨ y.step a = ⊥ ∨ y.step a ∈ s) : A.AuxNs1526 y := by
  refine ⟨((fin.insert ⊥).insert ⊤).subset (Set.range_subset_iff.2 h), fun a => ?_⟩
  rcases h a with e | e | e
  exacts [e ▸ aux_sym_5968, e ▸ aux_sym_9692, hs _ e]
theorem AuxNs1526.aux_lem_14873 (hz : A.AuxNs1526 z) (h : ∀ a, y.step a = ⊤ ∨ y.step a = ⊥ ∨ ∃ b, z.step b = y.step a) :
    A.AuxNs1526 y :=
  AuxNs1526.aux_lem_528 hz.1 (Set.forall_mem_range.2 hz.2) h
theorem AuxNs1526.aux_sym_256 : A.AuxNs1526 0 :=
  AuxNs1526.aux_lem_528 Set.finite_empty (by simp) fun a => by rw [aux_sym_6440.aux_sym_8603]; split_ifs <;> simp
theorem AuxNs1526.aux_sym_294 {S : A.M.Sub Unit} (h : A.AuxNs457 S) : A.AuxNs1526 (aux_sym_6440.aux_sym_294 S) :=
  AuxNs1526.aux_lem_528 (Set.finite_singleton S) (by simpa using h) fun a => by rw [aux_sym_6440.aux_sym_4019]; split_ifs <;> simp
theorem AuxNs1526.smul (h : A.AuxNs1526 y) (ξ : ℝ≥0) : A.AuxNs1526 (ξ • y) := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · rw [aux_sym_10020.zero_smul']; exact AuxNs1526.aux_sym_256
  · exact h.aux_lem_14873 fun a => .inr (.inr ⟨_, (aux_sym_6440.aux_sym_10291 hξ y a).symm⟩)
theorem AuxNs1526.aux_sym_366 (h : A.AuxNs1526 y) (c : ℝ) : A.AuxNs1526 (y.aux_sym_366 c) :=
  h.aux_lem_14873 fun _ => .inr (.inr ⟨_, rfl⟩)
theorem AuxNs1526.aux_decl_133 (h : A.AuxNs1526 y) (a : ℝ≥0) : A.AuxNs1526 (y.aux_decl_133 a) :=
  h.aux_lem_14873 fun b => by rw [aux_sym_6440.aux_sym_7525]; split_ifs <;> simp
theorem AuxNs1526.aux_decl_82 (h : A.AuxNs1526 y) {δ : ℝ} (θ : ℝ) (hδ : 0 < δ) : A.AuxNs1526 (y.aux_decl_82 δ θ hδ) :=
  h.aux_lem_14873 fun _ => .inr (.inr ⟨_, rfl⟩)
theorem AuxNs1526.aux_sym_192 (h : A.AuxNs1526 y) (g : aux_sym_4202 aux_sym_247) : A.AuxNs1526 (A.toAuxStruct53.aux_sym_192 g y) :=
  ⟨(h.1.image ((A.act.hom g).app Unit)).subset (Set.range_subset_iff.2 fun a => ⟨_, ⟨a, rfl⟩, rfl⟩),
    fun a => aux_lem_15512 g (h.2 a)⟩
theorem AuxNs1526.box (h : A.AuxNs1526 y) (h' : A.AuxNs1526 z) : A.AuxNs1526 (y ⊞₂ z) :=
  ⟨aux_sym_6440.aux_lem_12887 h.1 h'.1, aux_sym_6440.aux_mem_lem_1495 (𝒟 := {S | A.AuxNs457 S}) (fun _ => aux_sym_3844.aux_lem_2566)
    (fun _ => aux_sym_3844.aux_lem_10398) h.1 h'.1 h.2 h'.2⟩
theorem aux_sym_1618 {S : A.M.Sub ι} (h : A.AuxNs457 S) :
    ∀ᶠ I : Finset aux_sym_247 in atTop, AuxStruct26.AuxNs457 (finsetDef_67 aux_sym_1917.AuxNs392 A.F I) ι S := by
  induction h with
  | gen h =>
    obtain ⟨x, a, ⟨I, hx⟩, rfl⟩ := h
    filter_upwards [eventually_ge_atTop I] with I' hI' using .gen ⟨x, a, ⟨I, hx⟩, hx.aux_lem_256 hI', rfl⟩
  | bot ι => exact .of_forall fun _ => .bot ι
  | inf _ _ h h' => filter_upwards [h, h'] with I h h' using h.inf h'
  | sup _ _ h h' => filter_upwards [h, h'] with I h h' using h.sup h'
  | map t _ h => filter_upwards [h] with I h using h.map t
  | comap t _ h => filter_upwards [h] with I h using h.comap t
theorem AuxNs1526.aux_lem_3492 (h : A.AuxNs1526 y) :
    ∃ I : Finset aux_sym_247, ∀ I' ⊇ I, ∀ a, AuxStruct26.AuxNs457 (finsetDef_67 aux_sym_1917.AuxNs392 A.F I') Unit (y.step a) := by
  have all : ∀ᶠ I : Finset aux_sym_247 in atTop, ∀ S ∈ Set.range y.step, AuxStruct26.AuxNs457 (finsetDef_67 aux_sym_1917.AuxNs392 A.F I) Unit S :=
    (eventually_all_finite h.1).2 (Set.forall_mem_range.2 fun a => aux_sym_1618 (h.2 a))
  obtain ⟨I, hI⟩ := eventually_atTop.1 all
  exact ⟨I, fun I' hI' a => hI I' hI' _ ⟨a, rfl⟩⟩

variable (P : Nat.Primes)
theorem aux_sym_4084 (y : A.M.F) (a : ℝ) : (A.auxDef_6224 P y).step a = A.red P (y.step a) := rfl
theorem eq_of_nnreal_lem_449 (ξ : ℝ≥0) (y : A.M.F) : A.auxDef_6224 P (ξ • y) = ξ • A.auxDef_6224 P y := aux_sym_6440.eq_of_nnreal_lem_495 _ _ _ ξ y
theorem aux_eq_lem_16622 (y : A.M.F) (c : ℝ) : A.auxDef_6224 P (y.aux_sym_366 c) = (A.auxDef_6224 P y).aux_sym_366 c := rfl
theorem eq_of_nnreal_lem_417 (y : A.M.F) (a : ℝ≥0) : A.auxDef_6224 P (y.aux_decl_133 a) = (A.auxDef_6224 P y).aux_decl_133 a :=
  aux_sym_6440.eq_of_nnreal_lem_240 _ _ _ a y
theorem aux_eq_lem_8951 (y : A.M.F) {δ : ℝ} (θ : ℝ) (hδ : 0 < δ) :
    A.auxDef_6224 P (y.aux_decl_82 δ θ hδ) = (A.auxDef_6224 P y).aux_decl_82 δ θ hδ := rfl
theorem aux_lem_31005 (g : aux_sym_4202 aux_sym_247) (y : A.M.F) : A.auxDef_6224 P (A.toAuxStruct53.aux_sym_192 g y) = (A.res P).aux_sym_192 g (A.auxDef_6224 P y) :=
  aux_sym_6440.ext (funext fun a => A.aux_sym_510 P g Unit (y.step a))
theorem aux_eq_lem_1852 {x : aux_sym_1917 aux_sym_247} (h : x.AuxNs392) : A.auxDef_6224 P (A.F x) = (A.res P).F x :=
  aux_sym_6440.ext (funext fun a => A.aux_sym_4630 P x a h)
theorem aux_eq_lem_400 (S : A.M.Sub Unit) : A.auxDef_6224 P (aux_sym_6440.aux_sym_294 S) = aux_sym_6440.aux_sym_294 (A.red P S) := aux_sym_6440.aux_eq_lem_1166 _ _ _ S
theorem aux_eq_lem_15277 (y : A.M.F) : (A.auxDef_6224 P y).aux_decl_3 = y.aux_decl_3 := aux_sym_6440.aux_eq_lem_5424 _ _ _ y
theorem aux_eq_lem_3563 (y : A.M.F) : (A.auxDef_6224 P y).aux_sym_181 = y.aux_sym_181 := aux_sym_6440.aux_eq_lem_4859 _ _ _ y
theorem aux_eq_lem_7953 (y : A.M.F) : aux_sym_2804 (A.auxDef_6224 P y) = aux_sym_2804 y := (aux_sym_6440.aux_le_lem_396 _ _ _ y y).2
theorem aux_lem_20003 : LipschitzWith 1 (A.auxDef_6224 P) := aux_sym_6440.aux_lem_22837 _ (A.aux_sym_9838 P) (A.aux_eq_lem_1295 P)
theorem aux_le_lem_2150 (y z : A.M.F) : aux_sym_6129 y z ≤ aux_sym_6129 (A.auxDef_6224 P y) (A.auxDef_6224 P z) := (aux_sym_6440.aux_le_lem_396 _ _ _ y z).1
theorem aux_lem_9393 {y : A.M.F} {R : ℕ} (h : aux_sym_10033.AuxNs2652 y R) : aux_sym_10033.AuxNs2652 (A.auxDef_6224 P y) R :=
  ⟨fun a => congrArg (A.red P) (h.1 a), (congrArg (A.red P) h.2.1).trans (A.aux_eq_lem_1295 P),
    (congrArg (A.red P) h.2.2).trans (aux_sym_6440.aux_eq_lem_5399 _ (A.aux_sym_9838 P))⟩

end aux_sym_279
end aux_sym_4249
