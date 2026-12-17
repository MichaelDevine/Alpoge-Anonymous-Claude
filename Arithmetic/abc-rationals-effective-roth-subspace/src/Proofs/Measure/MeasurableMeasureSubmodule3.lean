module

public import Proofs.Measure.MeasurableMeasureTendsto
public import Proofs.WittVector.MeasureWittSubmodule
import Proofs.Submodule.SubmodulePrimeFilter
import Proofs.Measure.MeasurableMeasureIUnion
import Proofs.Measure.MeasurableMeasureFilter3

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
set_option linter.unusedSectionVars false
noncomputable section
namespace aux_sym_4249.AuxNs4096.AuxNs5507
open aux_sym_3844 AuxStruct26
open aux_sym_10020 aux_sym_4249.aux_sym_1256
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} {n : ℕ} {ζ : AuxNs1028.AuxNs5297 W n} {κ : ℝ}
  {σ : Type} [Fintype σ] [DecidableEq σ] {j : σ → ℕ} {E : σ × Bool → aux_sym_1797 → ZMod (p ^ n)}

def zmodDef_134 (z : σ → ℤ) (E : σ × Bool → aux_sym_1797 → ZMod (p ^ n)) : σ × Bool → aux_sym_1797 → ZMod (p ^ n)
  | (β, false) => E (β, false) + (z β : ZMod (p ^ n)) • E (β, true)
  | (β, true) => E (β, true)
def nnrealDef_67 (n : ℕ) (j : σ → ℕ) (s t : σ → ℝ≥0) : (σ × Bool) × Fin n → ℝ≥0 := fun q =>
  if (q.2 : ℕ) = j q.1.1 then (if q.1.2 then t q.1.1 else s q.1.1) else 0
def aux_sym_7006 (ζ : AuxNs1028.AuxNs5297 W n) (j : σ → ℕ) (E : σ × Bool → aux_sym_1797 → ZMod (p ^ n)) (z : σ → ℤ) (s t : σ → ℝ≥0) : W.M.F :=
  ζ (zmodDef_134 z E) (nnrealDef_67 n j s t)
private theorem eq_of_nnreal_lem_448 (z : σ → ℤ) (s t : σ → ℝ≥0) : aux_sym_7006 ζ j E z s t = ζ (zmodDef_134 z E) (nnrealDef_67 n j s t) := rfl

structure AuxStruct249 (ζ : AuxNs1028.AuxNs5297 W n) (κ : ℝ) (j : σ → ℕ) (E : σ × Bool → aux_sym_1797 → ZMod (p ^ n)) where
  ex : AuxNs124 ζ κ
  lt : ∀ β, j β < n
  aux_sym_4795 : AuxNs2909 fun ω α => E α ω
  b : AuxNs338 ζ κ j E

theorem aux_lem_23952 {m : ℕ} {Ω : aux_sym_3844.{0} (aux_sym_7932 p)} (X : AuxNs2134 m Ω κ) : aux_sym_6440.aux_sym_9799 (X.ζ (aux_decl_292 (aux_sym_253 1) (m + 1))) (X.ζ (hyp 1 1)) :=
  aux_eq_lem_2083 (p := p) (aux_sym_253 1) ▸ (X.aux_sym_8186.toAuxStruct90.aux_lem_5288 1).aux_sym_2786 1

section AuxNs1909
variable {m : ℕ}
private theorem aux_lem_10993 (v : aux_sym_7019 p m) : AuxNs3625 (.span _ {v} : aux_sym_10453 p m) := .inl (Submodule.fg_span_singleton v)
private theorem aux_lem_23533 (l : ℕ) : AuxNs3625 (hyp 1 l : aux_sym_10453 p m) := .inr (aux_lem_33376 1 l)
private theorem aux_mem_lem_139 {l l' : ℕ} (ne : l ≠ l') : aux_sym_253 l ∈ (hyp 1 l' : aux_sym_10453 p m) :=
  Submodule.subset_span ⟨l, ne, rfl⟩
private theorem aux_lem_18769 (w : ZMod (p ^ (m + 1))) :
    IsCompl (.span _ {aux_sym_253 0 + w • aux_sym_253 1} : aux_sym_10453 p m) (hyp 1 0) := by
  obtain ⟨g, zero, off, -⟩ := aux_ne_zero_lem_1008 (1 : aux_sym_2902 p m) w
  have aux_sym_1626 : hyp g 0 = hyp 1 0 := congrArg (Submodule.span _) (Set.image_congr off)
  have := aux_lem_18701 g 0
  rwa [zero, aux_sym_1626] at this
end AuxNs1909

namespace AuxStruct249
variable (d : AuxStruct249 ζ κ j E)
def aux_decl_299 (β : σ) (z : ZMod (p ^ (j β + 1))) : AuxNs5727 W.M := ((d.b.X β).aux_sym_3472 z).map (d.b.aux_sym_6360 β)
def aux_decl_272 (β : σ) : AuxNs5727 W.M := AuxNs5727.map (d.b.aux_sym_6360 β) ⟨_, _, aux_lem_23952 (d.b.X β)⟩
structure AuxNs1819 (C : AuxNs3234 (AuxNs34 σ) (W.M.Sub Unit)) : Prop where
  fld_1700 : ∀ β a, C.cell {ω | a ≤ (ω β).1} = (d.aux_decl_299 β 0).up.step a
  fld_417 : ∀ β a, C.cell {ω | a ≤ -(ω β).1} = (d.aux_decl_299 β 0).aux_sym_9054.step a
  fld_1129 : ∀ β a, C.cell {ω | a ≤ (ω β).2} = (d.aux_decl_272 β).up.step a
  fld_2244 : ∀ β a, C.cell {ω | a ≤ -(ω β).2} = (d.aux_decl_272 β).aux_sym_9054.step a
  aux_sym_10934 : ∀ S, (∀ β, (d.aux_decl_299 β 0).AuxNs6352 S ∧ (d.aux_decl_272 β).AuxNs6352 S) → C.AuxNs6352 S

private abbrev Z (β : σ) (N : aux_sym_10453 p (j β)) : W.M.F := aux_sym_2222 (d.b.aux_sym_6360 β) ((d.b.X β).ζ N)

private theorem eq_of_zmod_lem_57 (β : σ) (w : ZMod (p ^ (j β + 1))) :
    (d.aux_decl_299 β w).up = d.Z β (.span _ {aux_sym_253 0 + w • aux_sym_253 1}) := by
  rw [← aux_eq_lem_2083]
  exact congrArg (aux_sym_2222 (d.b.aux_sym_6360 β)) ((d.b.X β).aux_eq_lem_12524 w)
private theorem aux_eq_lem_11757 (β : σ) : (d.aux_decl_299 β 0).up = d.Z β (.span _ {aux_sym_253 0}) := by
  rw [eq_of_zmod_lem_57, zero_smul, add_zero]
private theorem eq_of_zmod_lem_160 (β : σ) (w : ZMod (p ^ (j β + 1))) : (d.aux_decl_299 β w).aux_sym_9054 = d.Z β (hyp 1 0) := rfl
private theorem aux_eq_lem_7938 (β : σ) : (d.aux_decl_272 β).up = d.Z β (.span _ {aux_sym_253 1}) := by
  rw [← aux_eq_lem_2083]
  rfl
private theorem aux_eq_lem_8946 (β : σ) : (d.aux_decl_272 β).aux_sym_9054 = d.Z β (hyp 1 1) := rfl

private theorem aux_lem_5104 {β : σ} {A A' N : aux_sym_10453 p (j β)} (o : aux_sym_6440.aux_sym_9799 ((d.b.X β).ζ A) ((d.b.X β).ζ A'))
    (h : aux_sym_6440.AuxNs5301 ((d.b.X β).ζ A) ((d.b.X β).ζ A') ((d.b.X β).ζ N)) :
    aux_sym_6440.AuxNs5301 (d.Z β A) (d.Z β A') (d.Z β N) := by
  refine ((aux_sym_3844.aux_lem_8935 _ _ o).aux_sym_6701 _).2 ?_
  rw [aux_sym_3844.aux_eq_lem_15852, aux_sym_3844.aux_eq_lem_15852]
  exact (o.aux_sym_6701 _).1 h

private theorem aux_lem_17712 {β β' : σ} (ne : β ≠ β') {A A' : aux_sym_10453 p (j β)} {N : aux_sym_10453 p (j β')} (hA : AuxNs3625 A)
    (hA' : AuxNs3625 A') (hN : AuxNs3625 N) (o : aux_sym_6440.aux_sym_9799 (d.Z β A) (d.Z β A')) :
    aux_sym_6440.AuxNs5301 (d.Z β A) (d.Z β A') (d.Z β' N) := by
  refine (o.aux_sym_6701 _).2 ?_
  rw [d.b.aux_sym_8686 β' β N A ne.symm hN hA, d.b.aux_sym_8686 β' β N A' ne.symm hN hA', add_zero]

private theorem of_zmod_lem_60 {β β' : σ} (ne : β ≠ β') (w : ZMod (p ^ (j β + 1))) {N : aux_sym_10453 p (j β')} (hN : AuxNs3625 N) :
    (d.aux_decl_299 β w).AuxNs5301 (d.Z β' N) := by
  have o := (d.aux_decl_299 β w).aux_sym_2786
  rw [AuxNs5727.AuxNs5301, eq_of_zmod_lem_57, eq_of_zmod_lem_160] at *
  exact d.aux_lem_17712 ne (aux_lem_10993 _) (aux_lem_23533 0) hN o

private theorem of_zmod_lem_61 (β : σ) (w : ZMod (p ^ (j β + 1))) {N : aux_sym_10453 p (j β)} (hN : AuxNs3625 N)
    (e : N ≤ hyp 1 0 ∨ aux_sym_253 0 + w • aux_sym_253 1 ∈ N) : (d.aux_decl_299 β w).AuxNs5301 (d.Z β N) := by
  have aux_sym_8186 := (d.b.X β).aux_sym_8186.toAuxStruct90
  have fg := Submodule.fg_span_singleton (R := ZMod (p ^ (j β + 1))) (aux_sym_253 0 + w • aux_sym_253 1 : aux_sym_7019 p (j β))
  rw [AuxNs5727.AuxNs5301, eq_of_zmod_lem_57, eq_of_zmod_lem_160]
  refine d.aux_lem_5104 (aux_sym_8186.aux_sym_2786 (.inl fg) (aux_lem_23533 0) (aux_lem_18769 w)) ?_
  rcases e with e | e
  · exact aux_sym_8186.aux_lem_31647 fg (aux_lem_33376 1 0) (aux_lem_18769 w) hN (.inr e)
  · exact aux_sym_8186.aux_lem_2964 fg (aux_lem_33376 1 0) (aux_lem_18769 w) hN
      (.inl ((Submodule.span_singleton_le_iff_mem _ _).2 e))

private theorem aux_lem_290 : aux_sym_6440.AuxNs3561 (fun α : σ × Bool => d.Z α.1 (.span _ {aux_sym_253 α.2.toNat}))
    fun α => d.Z α.1 (hyp 1 α.2.toNat) := by
  have frame := fun β => (d.b.X β).aux_sym_8186.toAuxStruct90.aux_lem_5288 1
  have aux_sym_2786 := fun α : σ × Bool => aux_sym_3844.aux_lem_8935 _ (d.b.aux_sym_6360 α.1 Unit) ((frame α.1).aux_sym_2786 α.2.toNat)
  refine ⟨aux_sym_2786, fun ⟨β, b⟩ ⟨β', b'⟩ => ?_⟩
  rcases eq_or_ne β β' with rfl | ne
  · exact ((frame β).aux_sym_10934 b.toNat b'.toNat).imp (d.aux_lem_5104 ((frame β).aux_sym_2786 _)) (d.aux_lem_5104 ((frame β).aux_sym_2786 _))
  · exact ⟨d.aux_lem_17712 ne (aux_lem_10993 _) (aux_lem_23533 _) (aux_lem_10993 _) (aux_sym_2786 (β, b)),
      d.aux_lem_17712 ne (aux_lem_10993 _) (aux_lem_23533 _) (aux_lem_23533 _) (aux_sym_2786 (β, b))⟩

theorem aux_lem_32137 : ∃ C, d.AuxNs1819 C := by
  obtain ⟨C, coord, aux_sym_10934⟩ := d.aux_lem_290.aux_lem_32137
  let π : (σ × Bool → ℝ) → AuxNs34 σ := fun x β => (x (β, false), x (β, true))
  have aux_sym_8596 : Measurable π := by fun_prop
  refine ⟨C.aux_sym_254 π aux_sym_8596, fun β a => ?_, fun β a => (coord (β, false) a).2, fun β a => ?_,
    fun β a => (coord (β, true) a).2, fun S hS E hE => aux_sym_10934 S (fun ⟨β, b⟩ => ?_) _ (aux_sym_8596 hE)⟩
  · exact d.aux_eq_lem_11757 β ▸ (coord (β, false) a).1
  · exact d.aux_eq_lem_7938 β ▸ (coord (β, true) a).1
  · have aux_sym_4773 := hS β
    rw [AuxNs5727.AuxNs6352, AuxNs5727.AuxNs6352, aux_eq_lem_11757, aux_eq_lem_7938] at aux_sym_4773
    cases b
    exacts [aux_sym_4773.1, aux_sym_4773.2]
def C : AuxNs3234 (AuxNs34 σ) (W.M.Sub Unit) := d.aux_lem_32137.choose
theorem aux_lem_23672 : d.AuxNs1819 d.C := d.aux_lem_32137.choose_spec

include d in
theorem aux_lem_10642 (z : σ → ℤ) : AuxNs2909 fun ω α => zmodDef_134 z E α ω := by
  let aux_sym_4519 : (σ → ℤ) → (σ × Bool → ZMod (p ^ n)) → σ × Bool → ZMod (p ^ n) := fun z x α =>
    if α.2 then x α else x α + z α.1 * x (α.1, true)
  have inv : ∀ z z' x, z + z' = 0 → aux_sym_4519 z (aux_sym_4519 z' x) = x := fun z z' x e => funext fun ⟨β, b⟩ => by
    have : (z β : ZMod (p ^ n)) + z' β = 0 := by rw [← Int.cast_add, ← Pi.add_apply, e, Pi.zero_apply, Int.cast_zero]
    cases b
    · simp only [aux_sym_4519, Bool.false_eq_true, ite_false, ite_true]
      linear_combination x (β, true) * this
    · simp [aux_sym_4519]
  let e : (σ × Bool → ZMod (p ^ n)) ≃ (σ × Bool → ZMod (p ^ n)) :=
    ⟨aux_sym_4519 z, aux_sym_4519 (-z), fun x => inv _ _ x (neg_add_cancel z), fun x => inv _ _ x (add_neg_cancel z)⟩
  convert d.aux_sym_4795.comp (aux_lem_18682 e) using 1
  ext ω ⟨β, b⟩
  cases b <;> simp [zmodDef_134, e, aux_sym_4519]

private theorem eq_of_nnreal_lem_335 (z : σ → ℤ) (β : σ) (b : Bool) {s t : σ → ℝ≥0}
    (e : ∀ α : σ × Bool, (if α.2 then t α.1 else s α.1) = if α = (β, b) then 1 else 0) :
    aux_sym_7006 ζ j E z s t = ζ (fun _ : Unit => zmodDef_134 z E (β, b)) (Pi.single ((), ⟨j β, d.lt β⟩) 1) := by
  obtain ⟨_, _, zeta⟩ := d.ex.zeta
  let i : Unit ↪ σ × Bool := ⟨fun _ => (β, b), fun _ _ _ => rfl⟩
  rw [eq_of_nnreal_lem_448, zeta.sub _ i _ (d.aux_lem_10642 z) fun q hq => ?_]
  · refine congrArg _ (funext fun ⟨⟨⟩, k⟩ => ?_)
    change nnrealDef_67 n j s t ((β, b), k) = _
    rw [nnrealDef_67, e, ite_eq_left rfl]
    simp only [Pi.single_apply, Prod.mk.injEq, Fin.ext_iff, true_and]
  · have ne : q.1 ≠ (β, b) := fun h => hq ⟨(), h.symm⟩
    simp only [nnrealDef_67, e, ite_eq_right ne, ite_self]

theorem aux_eq_lem_10583 (z : σ → ℤ) (β : σ) : aux_sym_7006 ζ j E z (Pi.single β 1) 0 = (d.aux_decl_299 β (z β)).up := by
  have line := d.b.zmod_fld_4 β (z β) ⟨j β, d.lt β⟩ le_rfl
  rw [zmod_eq_lem_170 (d.lt β), map_intCast, aux_eq_lem_2083] at line
  rw [d.eq_of_nnreal_lem_335 z β false fun ⟨β', b⟩ => by cases b <;> simp [Pi.single_apply], eq_of_zmod_lem_57]
  exact line.symm
theorem aux_eq_lem_9261 (z : σ → ℤ) (β : σ) : aux_sym_7006 ζ j E z 0 (Pi.single β 1) = (d.aux_decl_272 β).up := by
  rw [d.eq_of_nnreal_lem_335 z β true fun ⟨β', b⟩ => by cases b <;> simp [Pi.single_apply]]
  exact (d.b.aux_sym_10197 β ⟨j β, d.lt β⟩ le_rfl).symm
include d in
theorem eq_of_nnreal_lem_356 (z : σ → ℤ) (s t s' t' : σ → ℝ≥0) :
    aux_sym_7006 ζ j E z (s + s') (t + t') = aux_sym_7006 ζ j E z s t ⊞₂ aux_sym_7006 ζ j E z s' t' := by
  obtain ⟨_, _, zeta⟩ := d.ex.zeta
  rw [eq_of_nnreal_lem_448, eq_of_nnreal_lem_448, eq_of_nnreal_lem_448, ← zeta.add _ _ _ (d.aux_lem_10642 z)]
  refine congrArg _ (funext fun q => ?_)
  simp only [nnrealDef_67, Pi.add_apply]
  split_ifs <;> simp
include d in
private theorem eq_of_nnreal_lem_17 (z : σ → ℤ) (c : ℝ≥0) (s t : σ → ℝ≥0) :
    aux_sym_7006 ζ j E z (c • s) (c • t) = c • aux_sym_7006 ζ j E z s t := by
  obtain ⟨_, _, zeta⟩ := d.ex.zeta
  rw [eq_of_nnreal_lem_448, eq_of_nnreal_lem_448, ← zeta.smul _ _ _ (d.aux_lem_10642 z)]
  refine congrArg _ (funext fun q => ?_)
  simp only [nnrealDef_67, Pi.smul_apply]
  split_ifs <;> simp

private theorem of_nnreal_lem_203 (z : σ → ℤ) {P : (σ → ℝ≥0) → (σ → ℝ≥0) → W.M.F → Prop} (zero : P 0 0 0)
    (add : ∀ s t y s' t' y', P s t y → P s' t' y' → P (s + s') (t + t') (y ⊞₂ y'))
    (left : ∀ β c, P (Pi.single β c) 0 (c • (d.aux_decl_299 β (z β)).up))
    (right : ∀ β c, P 0 (Pi.single β c) (c • (d.aux_decl_272 β).up)) (s t : σ → ℝ≥0) : P s t (aux_sym_7006 ζ j E z s t) := by
  have origin : aux_sym_7006 ζ j E z 0 0 = 0 := by simpa using d.eq_of_nnreal_lem_17 z 0 0 0
  have sum : ∀ s t s' t', P s t (aux_sym_7006 ζ j E z s t) → P s' t' (aux_sym_7006 ζ j E z s' t') →
      P (s + s') (t + t') (aux_sym_7006 ζ j E z (s + s') (t + t')) := fun s t s' t' h h' =>
    d.eq_of_nnreal_lem_356 z s t s' t' ▸ add _ _ _ _ _ _ h h'
  have left' : P s 0 (aux_sym_7006 ζ j E z s 0) := by
    induction s using Pi.single_induction with
    | zero => rwa [origin]
    | add s s' h h' => simpa only [add_zero] using sum _ _ _ _ h h'
    | single β c =>
      have := left β c
      rwa [← d.aux_eq_lem_10583 z β, ← d.eq_of_nnreal_lem_17, _root_.smul_zero, ← Pi.single_smul, smul_eq_mul, mul_one] at this
  have right' : P 0 t (aux_sym_7006 ζ j E z 0 t) := by
    induction t using Pi.single_induction with
    | zero => rwa [origin]
    | add t t' h h' => simpa only [add_zero] using sum _ _ _ _ h h'
    | single β c =>
      have := right β c
      rwa [← d.aux_eq_lem_9261 z β, ← d.eq_of_nnreal_lem_17, _root_.smul_zero, ← Pi.single_smul, smul_eq_mul, mul_one] at this
  simpa only [add_zero, zero_add] using sum _ _ _ _ left' right'

theorem aux_lem_1993 (β : σ) (w : ZMod (p ^ (j β + 1))) (z : σ → ℤ) {s t : σ → ℝ≥0} (hs : s β = 0) :
    (d.aux_decl_299 β w).AuxNs5301 (aux_sym_7006 ζ j E z s t) := by
  have o := (d.aux_decl_299 β w).aux_sym_2786
  refine d.of_nnreal_lem_203 z (P := fun s _ y => s β = 0 → (d.aux_decl_299 β w).AuxNs5301 y) (fun _ => o.aux_lem_30355 0)
    (fun s _ _ s' _ _ h h' e => ?_) (fun β' c e => ?_) (fun β' c _ => o.aux_sym_5039 ?_ c) s t hs
  · obtain ⟨e₁, e₂⟩ := add_eq_zero.1 e
    exact o.aux_lem_29127 (h e₁) (h' e₂)
  · rcases eq_or_ne β β' with rfl | ne
    · obtain rfl : c = 0 := by simpa using e
      rw [aux_sym_10020.nnreal_eq_zero_lem_2]
      exact o.aux_lem_30355 0
    · exact o.aux_sym_5039 (d.eq_of_zmod_lem_57 β' _ ▸ d.of_zmod_lem_60 ne w (aux_lem_10993 _)) c
  · rw [aux_eq_lem_7938]
    rcases eq_or_ne β β' with rfl | ne
    · exact d.of_zmod_lem_61 β w (aux_lem_10993 _)
        (.inl ((Submodule.span_singleton_le_iff_mem _ _).2 (aux_mem_lem_139 one_ne_zero)))
    · exact d.of_zmod_lem_60 ne w (aux_lem_10993 _)
theorem aux_lem_31114 {β β' : σ} (h : β ≠ β') (w w') :
    (d.aux_decl_299 β w).AuxNs5301 (d.aux_decl_299 β' w').up ∧ (d.aux_decl_299 β w).AuxNs5301 (d.aux_decl_299 β' w').aux_sym_9054 :=
  ⟨d.eq_of_zmod_lem_57 β' w' ▸ d.of_zmod_lem_60 h w (aux_lem_10993 _), d.of_zmod_lem_60 h w (aux_lem_23533 0)⟩

private theorem aux_lem_26094 : ∃ f g : σ → Lp ℝ 2 d.C.ν, ∀ β,
    ((f β =ᵐ[d.C.ν] fun ω => (ω β).1) ∧ d.C.aux_sym_5807 (f β) = (d.aux_decl_299 β 0).up ∧ d.C.aux_sym_5807 (-f β) = (d.aux_decl_299 β 0).aux_sym_9054) ∧
      (g β =ᵐ[d.C.ν] fun ω => (ω β).2) ∧ d.C.aux_sym_5807 (g β) = (d.aux_decl_272 β).up ∧ d.C.aux_sym_5807 (-g β) = (d.aux_decl_272 β).aux_sym_9054 := by
  choose f hf using fun β => AuxNs6650.eq_of_measurable_lem_26 d.C (g := fun ω => (ω β).1) (by fun_prop)
    fun a => ⟨d.aux_lem_23672.fld_1700 β a, d.aux_lem_23672.fld_417 β a⟩
  choose g hg using fun β => AuxNs6650.eq_of_measurable_lem_26 d.C (g := fun ω => (ω β).2) (by fun_prop)
    fun a => ⟨d.aux_lem_23672.fld_1129 β a, d.aux_lem_23672.fld_2244 β a⟩
  exact ⟨f, g, fun β => ⟨hf β, hg β⟩⟩

private theorem aux_le_lem_1016 (β : σ) (a : ℝ) :
    d.C.cell {ω | a ≤ aux_sym_4028 ω β} = (d.Z β (.span _ {aux_sym_253 0} ⊔ .span _ {aux_sym_253 1})).step a ∧
      d.C.cell {ω | a ≤ -aux_sym_4028 ω β} = (d.Z β (hyp 1 0 ⊓ hyp 1 1)).step a := by
  obtain ⟨f, g, h⟩ := d.aux_lem_26094
  obtain ⟨⟨aux_sym_2110, aux_sym_4002, fd⟩, eg, aux_sym_9835, aux_sym_1573⟩ := h β
  have aux_sym_8186 := (d.b.X β).aux_sym_8186.toAuxStruct90
  have aux_sym_8596 : Measurable fun ω : AuxNs34 σ => aux_sym_4028 ω β := (measurable_pi_apply β).comp measurable_lem_27
  have e : ⇑(f β + g β) =ᵐ[d.C.ν] fun ω => aux_sym_4028 ω β := (Lp.coeFn_add _ _).trans (aux_sym_2110.add eg)
  have le : (.span _ {aux_sym_253 1} : aux_sym_10453 p (j β)) ≤ hyp 1 0 :=
    (Submodule.span_singleton_le_iff_mem _ _).2 (aux_mem_lem_139 one_ne_zero)
  have le' : (.span _ {aux_sym_253 0} : aux_sym_10453 p (j β)) ≤ hyp 1 1 :=
    (Submodule.span_singleton_le_iff_mem _ _).2 (aux_mem_lem_139 zero_ne_one)
  constructor
  · rw [← d.C.aux_le_lem_9408 _ aux_sym_8596 e, d.C.aux_lem_8687, aux_sym_4002, aux_sym_9835, aux_eq_lem_11757, aux_eq_lem_7938, ← aux_sym_3844.aux_sym_1736,
      aux_sym_8186.aux_eq_lem_3050 (aux_lem_10993 (aux_sym_253 0)) (aux_lem_10993 _) ((aux_lem_18701 1 0).disjoint.mono_right le)]
  · rw [← d.C.aux_le_lem_9408 _ aux_sym_8596.fun_neg ((Lp.coeFn_neg _).trans e.neg), neg_add, d.C.aux_lem_8687, fd, aux_sym_1573, eq_of_zmod_lem_160, aux_eq_lem_8946,
      ← aux_sym_3844.aux_sym_1736, aux_sym_8186.aux_eq_lem_8211 (aux_lem_23533 0) (aux_lem_23533 1)
        ((aux_lem_18701 1 0).codisjoint.symm.mono_right le')]

theorem of_measurable_zmod_lem_9 (β : σ) (w : ZMod (p ^ (j β + 1))) {F : Set (σ → ℝ)} (hF : MeasurableSet F) :
    (d.aux_decl_299 β w).AuxNs6352 (d.C.cell (aux_sym_4028 ⁻¹' F)) := by
  have aux_sym_3472 : ∀ β', AuxNs3625 (.span _ {aux_sym_253 0} ⊔ .span _ {aux_sym_253 1} : aux_sym_10453 p (j β')) := fun _ => (aux_lem_10993 _).aux_decl_213 (aux_lem_10993 _)
  have aux_sym_5108 : ∀ β', AuxNs3625 (hyp 1 0 ⊓ hyp 1 1 : aux_sym_10453 p (j β')) := fun _ => (aux_lem_23533 0).aux_decl_208 (aux_lem_23533 1)
  refine (d.aux_decl_299 β w).aux_sym_2786.aux_lem_24622.mem_of_measurable_lem d.C measurable_lem_27 (fun β' a => ?_) (fun β' a => ?_) hF
  · rw [(d.aux_le_lem_1016 β' a).1]
    rcases eq_or_ne β β' with rfl | ne
    · exact d.of_zmod_lem_61 β w (aux_sym_3472 β) (.inr (Submodule.add_mem_sup (Submodule.mem_span_singleton_self _)
        (Submodule.smul_mem _ w (Submodule.mem_span_singleton_self _)))) a
    · exact d.of_zmod_lem_60 ne w (aux_sym_3472 β') a
  · rw [(d.aux_le_lem_1016 β' a).2]
    rcases eq_or_ne β β' with rfl | ne
    · exact d.of_zmod_lem_61 β w (aux_sym_5108 β) (.inl inf_le_left) a
    · exact d.of_zmod_lem_60 ne w (aux_sym_5108 β') a
theorem le_of_nnreal_lem_172 (s t : σ → ℝ≥0) (c : ℝ) : (aux_sym_7006 ζ j E 0 s t).step c = d.C.cell {ω | c ≤ aux_sym_378 s t ω} := by
  obtain ⟨f, g, h⟩ := d.aux_lem_26094
  have level : ∃ u : Lp ℝ 2 d.C.ν, u =ᵐ[d.C.ν] aux_sym_378 s t ∧ d.C.aux_sym_5807 u = aux_sym_7006 ζ j E 0 s t := by
    refine d.of_nnreal_lem_203 0 (P := fun s t y => ∃ u : Lp ℝ 2 d.C.ν, u =ᵐ[d.C.ν] aux_sym_378 s t ∧ d.C.aux_sym_5807 u = y)
      ⟨0, (Lp.coeFn_zero ..).trans (.of_forall fun ω => by simp [aux_sym_378]), d.C.aux_sym_621⟩ ?_ (fun β c => ?_)
      (fun β c => ?_) s t
    · rintro s t _ s' t' _ ⟨u, aux_sym_538, rfl⟩ ⟨u', h_step_23204, rfl⟩
      refine ⟨u + u', ((Lp.coeFn_add _ _).trans (aux_sym_538.add h_step_23204)).trans (.of_forall fun ω => ?_), d.C.aux_lem_8687 u u'⟩
      simp only [aux_sym_378, Pi.add_apply, NNReal.coe_add, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun β _ => by ring
    · refine ⟨(c : ℝ) • f β, ?_, by rw [d.C.eq_of_nnreal_lem_173, (h β).1.2.1, Pi.zero_apply, Int.cast_zero]⟩
      filter_upwards [Lp.coeFn_smul (c : ℝ) (f β), (h β).1.1] with ω e e'
      simp [e, e', aux_sym_378, Pi.single_apply, apply_ite NNReal.toReal]
    · refine ⟨(c : ℝ) • g β, ?_, by rw [d.C.eq_of_nnreal_lem_173, (h β).2.2.1]⟩
      filter_upwards [Lp.coeFn_smul (c : ℝ) (g β), (h β).2.1] with ω e e'
      simp [e, e', aux_sym_378, Pi.single_apply, apply_ite NNReal.toReal]
  obtain ⟨u, aux_sym_538, hu⟩ := level
  rw [← hu, d.C.aux_le_lem_9408 u (measurable_of_nnreal_lem_3 s t) aux_sym_538]

include d in
private theorem eq_of_nnreal_lem_175 (z : σ → ℤ) (β : σ) (c : ℤ) {s t : σ → ℝ≥0} (h : s β ≤ t β) :
    aux_sym_7006 ζ j E (z + Pi.single β c) s t = aux_sym_7006 ζ j E z s t := by
  obtain ⟨_, _, zeta⟩ := d.ex.zeta
  rw [eq_of_nnreal_lem_448, eq_of_nnreal_lem_448, ← zeta.aux_sym_4519 (zmodDef_134 z E) _ (β, false) (β, true) 1 c (by simp) isUnit_one (d.aux_lem_10642 z) fun m => ?_]
  · refine congrArg (ζ · _) (funext fun ⟨β', b⟩ => funext fun ω => ?_)
    cases b
    · rcases eq_or_ne β' β with rfl | ne
      · simp [zmodDef_134, add_mul, add_assoc]
      · simp [zmodDef_134, ne]
    · simp [zmodDef_134]
  · refine Finset.sum_le_sum fun i _ => ?_
    simp only [nnrealDef_67, Bool.false_eq_true, ite_false, ite_true]
    split_ifs
    exacts [h, le_rfl, le_rfl]
include d in
theorem aux_sym_35 (z : σ → ℤ) {s t : σ → ℝ≥0} (h : s ≤ t) : aux_sym_7006 ζ j E z s t = aux_sym_7006 ζ j E 0 s t := by
  have shift : ∀ z', aux_sym_7006 ζ j E (z' + z) s t = aux_sym_7006 ζ j E z' s t := by
    induction z using Pi.single_induction with
    | zero => simp
    | add z₁ z₂ h₁ h₂ => exact fun z' => by rw [← add_assoc, h₂, h₁]
    | single β c => exact fun z' => d.eq_of_nnreal_lem_175 z' β c (h β)
  simpa using shift 0
include d in
theorem move (z : σ → ℤ) : ∃ g : W.M.Sub Unit ≃o W.M.Sub Unit, (∀ S, aux_sym_6360 (g S) = aux_sym_6360 S) ∧
    ∀ s t c, g ((aux_sym_7006 ζ j E 0 s t).step c) = (aux_sym_7006 ζ j E z s t).step c := by
  obtain ⟨_, _, zeta⟩ := d.ex.zeta
  obtain ⟨g, hg⟩ := conj' (d.aux_lem_10642 0).1 (d.aux_lem_10642 z).1 (aux_sym_1069.aux_lem_22646 (d.aux_lem_10642 0) (d.aux_lem_10642 z))
  have frame : (fun α => aux_decl_574 g (zmodDef_134 0 E α)) = zmodDef_134 z E := funext fun α => funext fun ω => congrFun (congrFun hg ω) α
  refine ⟨(auxDef_12723 ⟨W.act, W.fld_1840⟩ g).1, W.fld_1840 g Unit, fun s t c => ?_⟩
  rw [eq_of_nnreal_lem_448, eq_of_nnreal_lem_448, ← frame, ← zeta.aux_sym_2144 _ _ g (d.aux_lem_10642 0)]
  rfl
end AuxStruct249

end aux_sym_4249.AuxNs4096.AuxNs5507
