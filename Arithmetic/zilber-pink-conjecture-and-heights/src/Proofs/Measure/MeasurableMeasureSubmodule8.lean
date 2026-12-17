module

public import Proofs.Measure.MeasurableMeasureTendsto4
public import Proofs.WittVector.MeasureWittSubmodule3
import Proofs.Submodule.SubmoduleZmodPrime7
import Proofs.Measure.MeasurableMeasureIUnion2
import Proofs.Measure.MeasurableMeasureFilter8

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
def aux_sym_7006 (ζ : AuxNs1028.AuxNs5297 W n) (j : σ → ℕ) (E : σ × Bool → aux_sym_1797 → ZMod (p ^ n)) (z : σ → ℤ)
    (s t : σ → ℝ≥0) : W.M.F :=
  ζ (zmodDef_134 z E) (nnrealDef_67 n j s t)
private theorem eq_of_nnreal_lem_448 (z : σ → ℤ) (s t : σ → ℝ≥0) :
    aux_sym_7006 ζ j E z s t = ζ (zmodDef_134 z E) (nnrealDef_67 n j s t) := rfl
structure AuxStruct249 (ζ : AuxNs1028.AuxNs5297 W n) (κ : ℝ) (j : σ → ℕ) (E : σ × Bool → aux_sym_1797 → ZMod (p ^ n)) where
  ex : AuxNs124 ζ κ
  lt : ∀ β, j β < n
  aux_sym_4795 : AuxNs2909 fun ω α => E α ω
  b : AuxNs338 ζ κ j E

theorem aux_lem_23952 {m : ℕ} {Ω : aux_sym_3844.{0} (aux_sym_7932 p)} (X : AuxNs2134 m Ω κ) :
    aux_sym_6440.aux_sym_9799 (X.ζ (aux_decl_292 (aux_sym_253 1) (m + 1))) (X.ζ (hyp 1 1)) := by
  rw [aux_eq_lem_2083]
  exact (X.aux_sym_8186.toAuxStruct90.aux_lem_5288 1).aux_sym_2786 1
section AuxNs1909
variable {m : ℕ}
private theorem aux_lem_10993 (v : aux_sym_7019 p m) : AuxNs3625 (.span _ {v} : aux_sym_10453 p m) :=
  .inl (Submodule.fg_span_singleton _)
private theorem aux_lem_23533 (l : ℕ) : AuxNs3625 (hyp 1 l : aux_sym_10453 p m) := .inr (aux_lem_33376 1 l)
private theorem aux_mem_lem_139 {l l' : ℕ} (ne : l ≠ l') : aux_sym_253 l ∈ (hyp 1 l' : aux_sym_10453 p m) :=
  Submodule.subset_span ⟨l, ne, rfl⟩
private theorem aux_lem_18769 (w : ZMod (p ^ (m + 1))) :
    IsCompl (.span _ {aux_sym_253 0 + w • aux_sym_253 1} : aux_sym_10453 p m) (hyp 1 0) := by
  have c : IsCompl (.span _ {aux_sym_253 0} : aux_sym_10453 p m) (hyp 1 0) := aux_lem_18701 1 0
  have h1 : w • aux_sym_253 1 ∈ (hyp 1 0 : aux_sym_10453 p m) := Submodule.smul_mem _ w (aux_mem_lem_139 one_ne_zero)
  refine ⟨Submodule.disjoint_def.2 fun _ aux_sym_6589 hv' => ?_, codisjoint_iff.2 (top_unique ?_)⟩
  · obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 aux_sym_6589
    have := c.disjoint.le_bot ⟨Submodule.smul_mem _ a (Submodule.mem_span_singleton_self _),
      by simpa using Submodule.sub_mem _ hv' (Submodule.smul_mem _ a h1)⟩
    simp at this; simp [this]
  · rw [← c.sup_eq_top]
    refine sup_le ((Submodule.span_singleton_le_iff_mem _ _).2 ?_) le_sup_right
    have := Submodule.sub_mem _
      (Submodule.mem_sup_left (Submodule.mem_span_singleton_self (aux_sym_253 0 + w • aux_sym_253 1)))
      (Submodule.mem_sup_right (S := (.span _ {aux_sym_253 0 + w • aux_sym_253 1} : aux_sym_10453 p m)) h1)
    simpa using this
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
  change aux_sym_2222 (d.b.aux_sym_6360 β) ((d.b.X β).aux_sym_3472 w).up = _
  rw [AuxNs2134.aux_eq_lem_12524, aux_eq_lem_2083]
private theorem aux_eq_lem_11757 (β : σ) : (d.aux_decl_299 β 0).up = d.Z β (.span _ {aux_sym_253 0}) := by
  simp [eq_of_zmod_lem_57]
private theorem eq_of_zmod_lem_160 (β : σ) (w : ZMod (p ^ (j β + 1))) : (d.aux_decl_299 β w).aux_sym_9054 = d.Z β (hyp 1 0) := rfl
private theorem aux_eq_lem_7938 (β : σ) : (d.aux_decl_272 β).up = d.Z β (.span _ {aux_sym_253 1}) := by
  change aux_sym_2222 (d.b.aux_sym_6360 β) ((d.b.X β).ζ (aux_decl_292 (aux_sym_253 1) (j β + 1))) = _
  rw [aux_eq_lem_2083]
private theorem aux_eq_lem_8946 (β : σ) : (d.aux_decl_272 β).aux_sym_9054 = d.Z β (hyp 1 1) := rfl
private theorem aux_lem_5104 {β : σ} {A A' N : aux_sym_10453 p (j β)} (o : aux_sym_6440.aux_sym_9799 ((d.b.X β).ζ A) ((d.b.X β).ζ A'))
    (h : aux_sym_6440.AuxNs5301 ((d.b.X β).ζ A) ((d.b.X β).ζ A') ((d.b.X β).ζ N)) :
    aux_sym_6440.AuxNs5301 (d.Z β A) (d.Z β A') (d.Z β N) := by
  refine ((aux_sym_3844.aux_lem_8935 _ _ o).aux_sym_6701 _).2 ?_
  rw [aux_sym_3844.aux_eq_lem_15852, aux_sym_3844.aux_eq_lem_15852]
  exact (o.aux_sym_6701 _).1 h
private theorem aux_lem_17712 {β β' : σ} (ne : β ≠ β') {A A' : aux_sym_10453 p (j β)} {N : aux_sym_10453 p (j β')}
    (hA : AuxNs3625 A) (hA' : AuxNs3625 A') (hN : AuxNs3625 N) (o : aux_sym_6440.aux_sym_9799 (d.Z β A) (d.Z β A')) :
    aux_sym_6440.AuxNs5301 (d.Z β A) (d.Z β A') (d.Z β' N) := by
  refine (o.aux_sym_6701 _).2 ?_
  rw [aux_sym_876, d.b.aux_sym_8686 β β' A N ne hA hN, aux_sym_876, d.b.aux_sym_8686 β β' A' N ne hA' hN, add_zero]
private theorem of_zmod_lem_60 {β β' : σ} (ne : β ≠ β') (w : ZMod (p ^ (j β + 1)))
    {N : aux_sym_10453 p (j β')} (hN : AuxNs3625 N) :
    (d.aux_decl_299 β w).AuxNs5301 (d.Z β' N) := by
  exact d.aux_lem_17712 ne (aux_lem_10993 _) (aux_lem_23533 0) hN (d.aux_decl_299 β w).aux_sym_2786
private theorem of_zmod_lem_61 (β : σ) (w : ZMod (p ^ (j β + 1))) {N : aux_sym_10453 p (j β)} (hN : AuxNs3625 N)
    (e : N ≤ hyp 1 0 ∨ aux_sym_253 0 + w • aux_sym_253 1 ∈ N) : (d.aux_decl_299 β w).AuxNs5301 (d.Z β N) := by
  have c := aux_lem_18769 w
  have aux_sym_5944 := (d.b.X β).aux_sym_8186.toAuxStruct90
  change aux_sym_6440.AuxNs5301 (d.aux_decl_299 β w).up (d.aux_decl_299 β w).aux_sym_9054 _
  rw [eq_of_zmod_lem_57, eq_of_zmod_lem_160]
  refine d.aux_lem_5104 (aux_sym_5944.aux_sym_2786 (aux_lem_10993 _) (aux_lem_23533 0) c) ?_
  exact e.elim (fun e => aux_sym_5944.aux_lem_31647 (Submodule.fg_span_singleton _) (aux_lem_33376 1 0) c hN (.inr e))
    fun e => aux_sym_5944.aux_lem_2964 (Submodule.fg_span_singleton _) (aux_lem_33376 1 0) c hN
      (.inl ((Submodule.span_singleton_le_iff_mem _ _).2 e))
private theorem aux_lem_290 : aux_sym_6440.AuxNs3561 (fun α : σ × Bool => d.Z α.1 (.span _ {aux_sym_253 α.2.toNat}))
    fun α => d.Z α.1 (hyp 1 α.2.toNat) := by
  refine ⟨fun α => aux_sym_3844.aux_lem_8935 _ _ (((d.b.X α.1).aux_sym_8186.toAuxStruct90.aux_lem_5288 1).aux_sym_2786 _),
    fun ⟨β, b⟩ ⟨β', b'⟩ => ?_⟩
  have k := (d.b.X β).aux_sym_8186.toAuxStruct90.aux_lem_5288 1
  rcases eq_or_ne β β' with rfl | ne
  · exact ⟨d.aux_lem_5104 (k.aux_sym_2786 b.toNat) (k.aux_sym_10934 _ b'.toNat).1,
      d.aux_lem_5104 (k.aux_sym_2786 b.toNat) (k.aux_sym_10934 _ b'.toNat).2⟩
  · have o := aux_sym_3844.aux_lem_8935 (d.b.φ β) (d.b.aux_sym_6360 β Unit) (k.aux_sym_2786 b.toNat)
    exact ⟨d.aux_lem_17712 ne (aux_lem_10993 _) (aux_lem_23533 _) (aux_lem_10993 _) o,
      d.aux_lem_17712 ne (aux_lem_10993 _) (aux_lem_23533 _) (aux_lem_23533 _) o⟩
theorem aux_lem_32137 : ∃ C, d.AuxNs1819 C := by
  obtain ⟨C₀, coord, aux_sym_10934⟩ := d.aux_lem_290.aux_lem_32137
  let π : (σ × Bool → ℝ) → AuxNs34 σ := fun q β => (q (β, false), q (β, true))
  have hπ : Measurable π := measurable_pi_iff.2 fun β => by fun_prop
  refine ⟨C₀.aux_sym_254 π hπ, fun β a => ?_, fun β a => (coord (β, false) a).2, fun β a => ?_,
    fun β a => (coord (β, true) a).2, fun S hS E hE => aux_sym_10934 S (fun ⟨β, b⟩ => ?_) _ (hπ hE)⟩
  · rw [aux_eq_lem_11757]; exact (coord (β, false) a).1
  · rw [aux_eq_lem_7938]; exact (coord (β, true) a).1
  · cases b
    exacts [by simpa [AuxNs5727.AuxNs6352, aux_eq_lem_11757, eq_of_zmod_lem_160] using (hS β).1,
      by simpa [AuxNs5727.AuxNs6352, aux_eq_lem_7938, aux_eq_lem_8946] using (hS β).2]
def C : AuxNs3234 (AuxNs34 σ) (W.M.Sub Unit) := d.aux_lem_32137.choose
theorem aux_lem_23672 : d.AuxNs1819 d.C := d.aux_lem_32137.choose_spec
include d in
theorem aux_lem_10642 (z : σ → ℤ) : AuxNs2909 fun ω α => zmodDef_134 z E α ω := by
  let e : (σ × Bool → ZMod (p ^ n)) ≃ _ :=
    { toFun := fun v α => if α.2 then v α else v α + z α.1 * v (α.1, true)
      invFun := fun v α => if α.2 then v α else v α - z α.1 * v (α.1, true)
      left_inv := fun v => funext fun ⟨β, b⟩ => by cases b <;> simp
      right_inv := fun v => funext fun ⟨β, b⟩ => by cases b <;> simp }
  have h : (fun ω α => zmodDef_134 z E α ω) = fun ω => e (fun α => E α ω) := by
    funext ω ⟨β, b⟩; cases b <;> simp [e, zmodDef_134]
  rw [h]
  exact ⟨d.aux_sym_4795.1.imp fun _ hI _ _ h => congrArg e (hI h), fun c => by
    simp only [Equiv.apply_eq_iff_eq_symm_apply]; exact d.aux_sym_4795.2 _⟩
private theorem eq_of_nnreal_lem_335 (z : σ → ℤ) (β : σ) (b : Bool) {s t : σ → ℝ≥0}
    (e : ∀ α : σ × Bool, (if α.2 then t α.1 else s α.1) = if α = (β, b) then 1 else 0) :
    aux_sym_7006 ζ j E z s t = ζ (fun _ : Unit => zmodDef_134 z E (β, b)) (Pi.single ((), ⟨j β, d.lt β⟩) 1) := by
  obtain ⟨_, _, hz⟩ := d.ex.zeta
  have hw : nnrealDef_67 n j s t = Pi.single ((β, b), (⟨j β, d.lt β⟩ : Fin n)) 1 := by
    funext ⟨α, i⟩; simp only [nnrealDef_67, e]
    by_cases h : α = (β, b) <;> simp [Pi.single_apply, h, Fin.ext_iff]
  rw [eq_of_nnreal_lem_448, hw]
  refine (hz.sub (zmodDef_134 z E) ⟨fun _ : Unit => (β, b), fun _ _ _ => rfl⟩ _ (d.aux_lem_10642 z)
    fun q hq => ?_).trans ?_
  · rw [Pi.single_apply, if_neg]; rintro rfl; exact hq ⟨(), rfl⟩
  · congr 1; funext ⟨⟨⟩, i⟩; simp [Pi.single_apply]; exact if_congr (and_iff_right rfl) rfl rfl
theorem aux_eq_lem_10583 (z : σ → ℤ) (β : σ) : aux_sym_7006 ζ j E z (Pi.single β 1) 0 = (d.aux_decl_299 β (z β)).up := by
  have hr : aux_sym_27 p (j β + 1) ((z β : ℤ) : ZMod (p ^ n)) = ((z β : ℤ) : ZMod (p ^ (j β + 1))) := by
    rw [zmod_eq_lem_170 (d.lt β), map_intCast]
  rw [d.eq_of_nnreal_lem_335 z β false (s := Pi.single β 1) (t := 0) fun ⟨β', c⟩ => by
    cases c <;> simp [Pi.single_apply], eq_of_zmod_lem_57, ← aux_eq_lem_2083, ← hr]
  exact (d.b.zmod_fld_4 β _ ⟨j β, d.lt β⟩ le_rfl).symm
theorem aux_eq_lem_9261 (z : σ → ℤ) (β : σ) : aux_sym_7006 ζ j E z 0 (Pi.single β 1) = (d.aux_decl_272 β).up := by
  rw [d.eq_of_nnreal_lem_335 z β true (s := 0) (t := Pi.single β 1) fun ⟨β', c⟩ => by
    cases c <;> simp [Pi.single_apply]]
  exact (d.b.aux_sym_10197 β ⟨j β, d.lt β⟩ le_rfl).symm
include d in
theorem eq_of_nnreal_lem_356 (z : σ → ℤ) (s t s' t' : σ → ℝ≥0) :
    aux_sym_7006 ζ j E z (s + s') (t + t') = aux_sym_7006 ζ j E z s t ⊞₂ aux_sym_7006 ζ j E z s' t' := by
  obtain ⟨_, _, hz⟩ := d.ex.zeta
  simp only [eq_of_nnreal_lem_448]
  rw [← hz.add _ _ _ (d.aux_lem_10642 z)]
  congr 1
  funext q
  simp only [nnrealDef_67, Pi.add_apply]
  split_ifs <;> simp
include d in
private theorem eq_of_nnreal_lem_17 (z : σ → ℤ) (c : ℝ≥0) (s t : σ → ℝ≥0) :
    aux_sym_7006 ζ j E z (c • s) (c • t) = c • aux_sym_7006 ζ j E z s t := by
  obtain ⟨_, _, hz⟩ := d.ex.zeta
  simp only [eq_of_nnreal_lem_448]
  rw [← hz.smul _ _ _ (d.aux_lem_10642 z)]
  congr 1
  funext q
  simp only [nnrealDef_67, Pi.smul_apply]
  split_ifs <;> simp
private theorem of_nnreal_lem_203 (z : σ → ℤ) {P : (σ → ℝ≥0) → (σ → ℝ≥0) → W.M.F → Prop} (zero : P 0 0 0)
    (add : ∀ s t y s' t' y', P s t y → P s' t' y' → P (s + s') (t + t') (y ⊞₂ y'))
    (left : ∀ β c, P (Pi.single β c) 0 (c • (d.aux_decl_299 β (z β)).up))
    (right : ∀ β c, P 0 (Pi.single β c) (c • (d.aux_decl_272 β).up)) (s t : σ → ℝ≥0) :
    P s t (aux_sym_7006 ζ j E z s t) := by
  have h0 : aux_sym_7006 ζ j E z 0 0 = 0 := by simpa using d.eq_of_nnreal_lem_17 z 0 0 0
  have k := Finset.sum_induction (s := Finset.univ)
    (fun β => (Pi.single β (s β), Pi.single β (t β)))
    (fun q => P q.1 q.2 (aux_sym_7006 ζ j E z q.1 q.2))
    (fun a b ha hb => by simpa [d.eq_of_nnreal_lem_356] using add _ _ _ _ _ _ ha hb) (by simpa [h0] using zero)
    fun β _ => by
      simpa [← Pi.single_smul', ← d.eq_of_nnreal_lem_17, ← d.eq_of_nnreal_lem_356, ← d.aux_eq_lem_10583 z β, ← d.aux_eq_lem_9261 z β]
        using add _ _ _ _ _ _ (left β (s β)) (right β (t β))
  simpa [Prod.fst_sum, Prod.snd_sum, Finset.univ_sum_single] using k
theorem aux_lem_1993 (β : σ) (w : ZMod (p ^ (j β + 1))) (z : σ → ℤ) {s t : σ → ℝ≥0} (hs : s β = 0) :
    (d.aux_decl_299 β w).AuxNs5301 (aux_sym_7006 ζ j E z s t) := by
  have o := (d.aux_decl_299 β w).aux_sym_2786
  refine (o.aux_sym_6701 _).2 (d.of_nnreal_lem_203 z
    (P := fun s t y => s β = 0 → aux_sym_10020.aux_sym_5591 (d.aux_decl_299 β w).up (d.aux_decl_299 β w).aux_sym_9054 y)
    (fun _ => aux_lem_28813 _ _) (fun s t y s' t' y' h h' e => ?_) (fun β' c e => ?_)
    (fun β' c _ => .smul ?_ c) s t hs)
  · have e' : s β + s' β = 0 := e
    exact aux_sym_10020.aux_sym_5591.box o (h (add_eq_zero.1 e').1) (h' (add_eq_zero.1 e').2)
  · rcases eq_or_ne β β' with rfl | ne
    · simp only [Pi.single_eq_same] at e; subst e; simpa using aux_lem_28813 _ _
    · exact .smul ((o.aux_sym_6701 _).1 (d.of_zmod_lem_60 ne w (aux_lem_10993 _))) c
  · refine (o.aux_sym_6701 _).1 ?_
    rw [aux_eq_lem_7938]
    rcases eq_or_ne β β' with rfl | ne
    · exact d.of_zmod_lem_61 β w (aux_lem_10993 _)
        (.inl ((Submodule.span_singleton_le_iff_mem _ _).2 (aux_mem_lem_139 one_ne_zero)))
    · exact d.of_zmod_lem_60 ne w (aux_lem_10993 _)
theorem aux_lem_31114 {β β' : σ} (h : β ≠ β') (w w') :
    (d.aux_decl_299 β w).AuxNs5301 (d.aux_decl_299 β' w').up ∧ (d.aux_decl_299 β w).AuxNs5301 (d.aux_decl_299 β' w').aux_sym_9054 := by
  rw [eq_of_zmod_lem_57, eq_of_zmod_lem_160]
  exact ⟨d.of_zmod_lem_60 h w (aux_lem_10993 _), d.of_zmod_lem_60 h w (aux_lem_23533 0)⟩
private theorem aux_lem_26094 : ∃ f g : σ → Lp ℝ 2 d.C.ν, ∀ β,
    ((f β =ᵐ[d.C.ν] fun ω => (ω β).1) ∧ d.C.aux_sym_5807 (f β) = (d.aux_decl_299 β 0).up ∧
      d.C.aux_sym_5807 (-f β) = (d.aux_decl_299 β 0).aux_sym_9054) ∧
      (g β =ᵐ[d.C.ν] fun ω => (ω β).2) ∧ d.C.aux_sym_5807 (g β) = (d.aux_decl_272 β).up ∧
      d.C.aux_sym_5807 (-g β) = (d.aux_decl_272 β).aux_sym_9054 := by
  have c := d.aux_lem_23672
  choose f hf using fun β => AuxNs6650.eq_of_measurable_lem_26 d.C
    ((measurable_pi_apply β).fst) fun a => ⟨c.fld_1700 β a, c.fld_417 β a⟩
  choose g hg using fun β => AuxNs6650.eq_of_measurable_lem_26 d.C
    ((measurable_pi_apply β).snd) fun a => ⟨c.fld_1129 β a, c.fld_2244 β a⟩
  exact ⟨f, g, fun β => ⟨hf β, hg β⟩⟩
private theorem aux_le_lem_1016 (β : σ) (a : ℝ) :
    d.C.cell {ω | a ≤ aux_sym_4028 ω β} = (d.Z β (.span _ {aux_sym_253 0} ⊔ .span _ {aux_sym_253 1})).step a ∧
      d.C.cell {ω | a ≤ -aux_sym_4028 ω β} = (d.Z β (hyp 1 0 ⊓ hyp 1 1)).step a := by
  obtain ⟨f, g, h⟩ := d.aux_lem_26094
  obtain ⟨⟨hf, f1, f2⟩, hg, g1, g2⟩ := h β
  have aux_sym_8253 : Disjoint (.span _ {aux_sym_253 0} : aux_sym_10453 p (j β)) (.span _ {aux_sym_253 1}) :=
    (aux_lem_18701 1 1).disjoint.symm.mono_left
      ((Submodule.span_singleton_le_iff_mem _ _).2 (aux_mem_lem_139 zero_ne_one))
  have e := (Lp.coeFn_add (f β) (g β)).trans (hf.add hg)
  have m : Measurable fun ω : AuxNs34 σ => aux_sym_4028 ω β := (measurable_pi_apply β).comp measurable_lem_27
  refine ⟨(d.C.aux_le_lem_9408 _ m e a).symm.trans ?_,
    (d.C.aux_le_lem_9408 _ m.neg ((Lp.coeFn_neg _).trans e.neg) a).symm.trans ?_⟩
  · rw [d.C.aux_lem_8687, f1, g1, aux_eq_lem_11757, aux_eq_lem_7938, ← aux_sym_3844.aux_sym_1736,
      (d.b.X β).aux_sym_8186.aux_eq_lem_3050 (aux_lem_10993 _) (aux_lem_10993 _) aux_sym_8253]
  · rw [neg_add, d.C.aux_lem_8687, f2, g2, eq_of_zmod_lem_160, aux_eq_lem_8946, ← aux_sym_3844.aux_sym_1736,
      (d.b.X β).aux_sym_8186.aux_eq_lem_8211 (aux_lem_23533 0) (aux_lem_23533 1)
        ((aux_lem_18701 1 1).codisjoint.mono_left
          ((Submodule.span_singleton_le_iff_mem _ _).2 (aux_mem_lem_139 one_ne_zero)))]
theorem of_measurable_zmod_lem_9 (β : σ) (w : ZMod (p ^ (j β + 1))) {F : Set (σ → ℝ)} (hF : MeasurableSet F) :
    (d.aux_decl_299 β w).AuxNs6352 (d.C.cell (aux_sym_4028 ⁻¹' F)) := by
  refine (d.aux_decl_299 β w).aux_sym_2786.aux_lem_24622.mem_of_measurable_lem d.C measurable_lem_27 (fun β' a => ?_)
    (fun β' a => ?_) hF <;> simp only [d.aux_le_lem_1016] <;> rcases eq_or_ne β β' with rfl | ne
  exacts [d.of_zmod_lem_61 β w ((aux_lem_10993 _).aux_decl_213 (aux_lem_10993 _)) (.inr
      (add_mem (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
      (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))))) a,
    d.of_zmod_lem_60 ne w ((aux_lem_10993 _).aux_decl_213 (aux_lem_10993 _)) a,
    d.of_zmod_lem_61 β w ((aux_lem_23533 0).aux_decl_208 (aux_lem_23533 1)) (.inl inf_le_left) a,
    d.of_zmod_lem_60 ne w ((aux_lem_23533 0).aux_decl_208 (aux_lem_23533 1)) a]
theorem le_of_nnreal_lem_172 (s t : σ → ℝ≥0) (c : ℝ) :
    (aux_sym_7006 ζ j E 0 s t).step c = d.C.cell {ω | c ≤ aux_sym_378 s t ω} := by
  obtain ⟨f, g, h⟩ := d.aux_lem_26094
  obtain ⟨F, hF, e⟩ :=
    d.of_nnreal_lem_203 0 (P := fun s t y => ∃ F : Lp ℝ 2 d.C.ν, F =ᵐ[d.C.ν] aux_sym_378 s t ∧ d.C.aux_sym_5807 F = y)
      ⟨0, (Lp.coeFn_zero ..).trans (.of_forall fun ω => by simp [aux_sym_378]), d.C.aux_sym_621⟩
      (fun s t y s' t' y' ⟨F, hF, e⟩ ⟨F', hF', e'⟩ => ⟨F + F', (Lp.coeFn_add F F').trans
        ((hF.add hF').trans (.of_forall fun ω => by
          simp only [aux_sym_378, Pi.add_apply, NNReal.coe_add, add_mul, Finset.sum_add_distrib]; ring)),
        by rw [d.C.aux_lem_8687, e, e']⟩)
      (fun β c => ⟨(c : ℝ) • f β, (Lp.coeFn_smul _ _).trans (((h β).1.1.const_smul _).trans
        (.of_forall fun ω => by
          rw [aux_sym_378, Finset.sum_eq_single β (fun x _ ne => by simp [Pi.single_eq_of_ne ne]) (by simp)]
          simp)), by rw [d.C.eq_of_nnreal_lem_173, (h β).1.2.1]; simp⟩)
      (fun β c => ⟨(c : ℝ) • g β, (Lp.coeFn_smul _ _).trans (((h β).2.1.const_smul _).trans
        (.of_forall fun ω => by
          rw [aux_sym_378, Finset.sum_eq_single β (fun x _ ne => by simp [Pi.single_eq_of_ne ne]) (by simp)]
          simp)), by rw [d.C.eq_of_nnreal_lem_173, (h β).2.2.1]⟩) s t
  rw [← e, d.C.aux_le_lem_9408 F (measurable_of_nnreal_lem_3 s t) hF c]
include d in
private theorem eq_of_nnreal_lem_175 (z : σ → ℤ) (β : σ) (c : ℤ) {s t : σ → ℝ≥0} (h : s β ≤ t β) :
    aux_sym_7006 ζ j E (z + Pi.single β c) s t = aux_sym_7006 ζ j E z s t := by
  obtain ⟨_, _, hz⟩ := d.ex.zeta
  simp only [eq_of_nnreal_lem_448]
  convert hz.aux_sym_4519 (zmodDef_134 z E) (nnrealDef_67 n j s t) (β, false) (β, true) 1 c (by simp) isUnit_one
    (d.aux_lem_10642 z)
    (fun m => by
      unfold AuxNs1028.aux_sym_5807
      exact Finset.sum_le_sum fun i _ => by simp only [nnrealDef_67]; split_ifs <;> simp_all) using 2
  funext ⟨β', b⟩ ω
  rcases eq_or_ne β' β with rfl | ne
  · cases b <;> simp [zmodDef_134] <;> ring
  · cases b <;> simp [zmodDef_134, ne]
include d in
theorem aux_sym_35 (z : σ → ℤ) {s t : σ → ℝ≥0} (h : s ≤ t) : aux_sym_7006 ζ j E z s t = aux_sym_7006 ζ j E 0 s t := by
  have key : ∀ T : Finset σ, aux_sym_7006 ζ j E (∑ β ∈ T, Pi.single β (z β)) s t = aux_sym_7006 ζ j E 0 s t := by
    intro T
    induction T using Finset.induction_on with
    | empty => rw [Finset.sum_empty]
    | insert β T hβ ih => rw [Finset.sum_insert hβ, add_comm, d.eq_of_nnreal_lem_175 _ β _ (h β), ih]
  simpa [Finset.univ_sum_single] using key Finset.univ
include d in
theorem move (z : σ → ℤ) : ∃ g : W.M.Sub Unit ≃o W.M.Sub Unit, (∀ S, aux_sym_6360 (g S) = aux_sym_6360 S) ∧
    ∀ s t c, g ((aux_sym_7006 ζ j E 0 s t).step c) = (aux_sym_7006 ζ j E z s t).step c := by
  obtain ⟨_, _, hz⟩ := d.ex.zeta
  have u0 := d.aux_lem_10642 0
  have aux_sym_10895 := d.aux_lem_10642 z
  obtain ⟨g, hg⟩ := conj' u0.1 aux_sym_10895.1 fun c => (u0.2 c).trans (aux_sym_10895.2 c).symm
  let b : aux_sym_3844.AuxStruct247 (aux_sym_4202 aux_sym_247) W.M := ⟨W.act, W.fld_1840⟩
  refine ⟨(auxDef_12723 b g).1, (auxDef_12723 b g).2, fun s t c => ?_⟩
  change (g • aux_sym_7006 ζ j E 0 s t).step c = _
  have e : (fun α => aux_decl_574 g (zmodDef_134 0 E α)) = zmodDef_134 z E :=
    funext fun α => funext fun ω => congrFun (congrFun hg ω) α
  rw [eq_of_nnreal_lem_448, eq_of_nnreal_lem_448, hz.aux_sym_2144 _ _ g u0, e]
end AuxStruct249

end aux_sym_4249.AuxNs4096.AuxNs5507
