module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace82
public import Proofs.NumberField.NumberFieldPolySubmoduleDefs
public import Proofs.IntermediateField.IntermediateFieldPolyRingHom6
public import Proofs.NumberField.NumberFieldMvpolyFinrank62
import Proofs.NumberField.NumberFieldFinrankIdealLe7

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module aux_sym_4157 Polynomial IntermediateField aux_sym_6463.V AuxNs4718
open scoped Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

variable {s : AuxNs1294} {d : ℕ}

structure AuxStruct320 (s : AuxNs1294) (d : ℕ) (Ω : Type) : Type 1 where
  aux_sym_7090 : s.σ.Γ → aux_sym_6503 s.σ.g d
  X : Ω → aux_sym_2482 s.σ.g d
  J : Ω → ℝ
  e : ∀ o, Fin (aux_sym_8316 s.σ.g d) → (X o).K
  C : ∀ o, AuxNs3311 aux_sym_7090 (X o) (e o)
  size_le : ∀ o, (X o).size ≤ J o
  admissible : ∀ o, (X o).AuxNs63 (J o) (e o)
  aux_sym_10512 : ∀ i, (fun o => (C o).π.coeff i) ∈ AuxNs2579 (fun o => (X o).F) J
  aux_sym_1144 : ∀ i, (fun o => (C o).a i) ∈ AuxNs2579 (fun o => (X o).F) J

abbrev AuxStruct320.AuxNs109 {Ω : Type} (V : AuxStruct320 s d Ω) : Type := AuxNs2579 (fun o => (V.X o).F) V.J

abbrev AuxStruct320.aux_sym_42 {Ω : Type} (V : AuxStruct320 s d Ω) (o : Ω) : V.AuxNs109 →+* (V.X o).F :=
  AuxNs2579.aux_sym_42 o

structure AuxNs1083 (hT : AuxStruct81) (s : AuxNs1294) (d : ℕ) (Ω : Type) : Type 1 extends AuxStruct320 s d Ω where
  f : ∀ o, auxDef_13761 s.σ.g → (X o).K
  lam : Ω → auxDef_13761 s.σ.g → ℝ
  aux_sym_7170 : ℕ
  aux_sym_10485 : ℝ
  reduced : ∀ o (k : AuxNs175 s.σ.g), AuxStruct253 ((X o).aux_sym_4787 k.1) (((C o).aux_sym_2690 hT).aux_decl_422 ((X o).aux_sym_4787 k.1) k.1)
    (((C o).aux_sym_2690 hT).norm s.aux_sym_4591 k.1) (aux_sym_7170 * ((discr (X o).F).natAbs : ℝ) ^ aux_sym_7170) (fun a => f o ⟨k, a⟩)
    fun a => lam o ⟨k, a⟩
  bounded : ∀ i, AuxNs694 X J e (aux_sym_7090 s.σ.aux_decl_918) i.1.1 fun o => f o i
  aux_sym_9855 : ∀ o i, 0 < lam o i
  aux_sym_2587 : ∀ o i, |Real.log (lam o i)| ≤ aux_sym_10485 * J o

theorem aux_sym_2482.aux_le_lem_10575 {g : ℕ} (X : aux_sym_2482 g d) : 1 ≤ X.size :=
  le_of_finset_lem_147 _

theorem aux_sym_2482.aux_le_lem_6340 {g : ℕ} (X : aux_sym_2482 g d) : aux_sym_5167.aux_sym_349.aux_sym_7133 X.F ≤ X.size :=
  log_le_of_finset_lem_5 _

theorem AuxStruct320.aux_sym_95 {Ω : Type} (V : AuxStruct320 s d Ω) (o : Ω) : 1 ≤ V.J o :=
  (V.X o).aux_le_lem_10575.trans (V.size_le o)

theorem aux_le_lem_5518 (a : ℝ) : a ≤ 1 * max 1 a := by
  rw [one_mul]
  exact le_max_right _ _

private def AuxNs2579.numberFieldRingHomDef {Ω Ω' : Type*} {F : Ω → Type} [∀ o, Field (F o)] [∀ o, NumberField (F o)]
    {H : Ω → ℝ} (φ : Ω' → Ω) {H' : Ω' → ℝ} (C : ℝ) (hH : ∀ o, H (φ o) ≤ C * max 1 (H' o)) :
    AuxNs2579 F H →+* AuxNs2579 (fun o => F (φ o)) H' where
  toFun x := ⟨fun o => x.1 (φ o), AuxNs2579.aux_mem_lem_18 φ C hH x.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem AuxNs1696.aux_mem_lem_18 {Ω Ω' : Type*} {F : Ω → Type} [∀ o, Field (F o)] [∀ o, NumberField (F o)]
    {H : Ω → ℝ} {K : Ω → Type} [∀ o, Field (K o)] [∀ o, Algebra (F o) (K o)] {x y : ∀ o, K o}
    (φ : Ω' → Ω) {H' : Ω' → ℝ} (C : ℝ) (hH : ∀ o, H (φ o) ≤ C * max 1 (H' o)) {w : ∀ o, K o}
    (hw : w ∈ AuxNs1696 F H x y) :
    (fun o => w (φ o)) ∈ AuxNs1696 (fun o => F (φ o)) H' (fun o => x (φ o)) (fun o => y (φ o)) := by
  obtain ⟨P, Q, h⟩ := hw
  set ψ := AuxNs2579.numberFieldRingHomDef (F := F) φ C hH
  have aux_sym_398 : ∀ (R : (AuxNs2579 F H)[X][Y]) o, ringHomAlgHomDef_58 (fun o => x (φ o)) (fun o => y (φ o)) o
      (R.map (mapRingHom ψ)) = ringHomAlgHomDef_58 x y (φ o) R := fun R o => by
    simp only [aux_eq_lem_9822, Polynomial.map_map, Polynomial.mapRingHom_comp]
    rfl
  exact ⟨P.map (mapRingHom ψ), Q.map (mapRingHom ψ), fun o => by rw [aux_sym_398, aux_sym_398]; exact h (φ o)⟩
theorem AuxNs694.aux_sym_254 {g : ℕ} {Ω Ω' : Type} {X : Ω → aux_sym_2482 g d} {J : Ω → ℝ}
    {e : ∀ o, Fin (aux_sym_8316 g d) → (X o).K} {c : ℕ} {la : Fin 3 → Fin (aux_sym_8316 g d) → Fin (c + 1)} {k : ℕ}
    {t : ∀ o, (X o).K} (h : AuxNs694 X J e la k t) (φ : Ω' → Ω) :
    AuxNs694 (fun o => X (φ o)) (fun o => J (φ o)) (fun o => e (φ o)) la k fun o => t (φ o) :=
  ⟨fun o => h.mem (φ o), AuxNs1696.aux_mem_lem_18 φ 1 (fun _ => aux_le_lem_5518 _) h.bounded⟩

def AuxStruct320.aux_sym_254 {Ω Ω' : Type} (V : AuxStruct320 s d Ω) (φ : Ω' → Ω) : AuxStruct320 s d Ω' where
  aux_sym_7090 := V.aux_sym_7090
  X o := V.X (φ o)
  J o := V.J (φ o)
  e o := V.e (φ o)
  C o := V.C (φ o)
  size_le o := V.size_le (φ o)
  admissible o := V.admissible (φ o)
  aux_sym_10512 i := AuxNs2579.aux_mem_lem_18 (F := fun o => (V.X o).F) (H' := fun o => V.J (φ o))
    (x := fun o => (V.C o).π.coeff i) φ 1 (fun _ => aux_le_lem_5518 _) (V.aux_sym_10512 i)
  aux_sym_1144 i := AuxNs2579.aux_mem_lem_18 (F := fun o => (V.X o).F) (H' := fun o => V.J (φ o))
    (x := fun o => (V.C o).a i) φ 1 (fun _ => aux_le_lem_5518 _) (V.aux_sym_1144 i)

def AuxNs1083.aux_sym_254 {hT : AuxStruct81} {Ω Ω' : Type} (V : AuxNs1083 hT s d Ω) (φ : Ω' → Ω) :
    AuxNs1083 hT s d Ω' where
  toAuxStruct320 := V.toAuxStruct320.aux_sym_254 φ
  f o := V.f (φ o)
  lam o := V.lam (φ o)
  aux_sym_7170 := V.aux_sym_7170
  aux_sym_10485 := V.aux_sym_10485
  reduced o := V.reduced (φ o)
  bounded i := (V.bounded i).aux_sym_254 φ
  aux_sym_9855 o := V.aux_sym_9855 (φ o)
  aux_sym_2587 o := V.aux_sym_2587 (φ o)

structure AuxNs1294.AuxNs670 (s : AuxNs1294) : Prop where
  aux_sym_9646 : s.β.AuxNs6177
  aux_sym_2695 : s.β.AuxNs1531
  injective : Function.Injective (Sum.elim (fun aux_sym_4629 : s.σ.Γ × Fin 3 => s.σ.s aux_sym_4629.1 aux_sym_4629.2) s.basis)
  ne : ∀ l i, s.β.auxDef_11165 l ≠ s.basis i

end aux_sym_5167.aux_sym_3096
