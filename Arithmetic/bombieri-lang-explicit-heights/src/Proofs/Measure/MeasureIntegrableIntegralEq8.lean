module

public import Proofs.Measure.MeasurableMeasureIntegrable43
public import Proofs.Matrix.MatrixEnnrealCardLe
public import Proofs.Measure.MeasureMatrixFilter3

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 aux_sym_3844 AuxStruct26 AuxStruct26.Sub
variable {R : Type} [CommRing R] {M : aux_sym_3844.{0} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem aux_lem_27474 (X : M.Sub Unit) : aux_sym_6360 (M := M) (X.pow ι) = Fintype.card ι * aux_sym_6360 X := by
  rw [aux_sym_6360, ← aux_eq_lem_4696 (ι := ι), M.card_eq_lem_202, ENNReal.toReal_mul, ENNReal.toReal_natCast, aux_sym_6360]

theorem le_of_matrix_lem_181 (X : M.Sub Unit) (t : Matrix κ ι R) (A : M.Sub ι) :
    aux_sym_6360 (M := M) (A ⊓ X.pow ι) ≤ aux_sym_6360 (M := M) (A ⊓ aux_sym_254 t ⊥ ⊓ X.pow ι) + aux_sym_6360 (M := M) (A.map t ⊓ X.pow κ) := by
  have h : aux_sym_6360 (M := M) ((A ⊓ X.pow ι).map t) ≤ aux_sym_6360 (M := M) (A.map t ⊓ X.pow κ) :=
    aux_le_lem_1915 ((le_of_matrix_lem_2 t _ _).trans (inf_le_inf_left _ (le_of_matrix_lem_94 t X)))
  rw [eq_of_matrix_lem_354 t, inf_right_comm]
  linarith

theorem aux_lem_4361 (t : Matrix κ ι R) (B : M.Sub κ) :
    aux_sym_6360 (M := M) (⊤ : M.Sub ι) + aux_sym_6360 (M := M) (B ⊓ map t ⊤) = aux_sym_6360 (M := M) (B.aux_sym_254 t) + aux_sym_6360 (M := M) (map t ⊤) := by
  rw [eq_of_matrix_lem_354 t (B.aux_sym_254 t), eq_of_matrix_lem_354 t ⊤, aux_eq_lem_36, ← eq_of_matrix_lem_9, inf_bot_eq, top_inf_eq, inf_comm B]
  ring

theorem le_of_matrix_lem_161 (X : M.Sub Unit) (t : Matrix κ ι R) (B : M.Sub κ) :
    aux_sym_6360 (M := M) (⊤ ⊓ X.pow ι) + aux_sym_6360 (M := M) (B ⊓ map t ⊤ ⊓ X.pow κ) ≤
      aux_sym_6360 (M := M) (B.aux_sym_254 t ⊓ X.pow ι) + aux_sym_6360 (M := M) (map t ⊤ ⊓ X.pow κ) := by
  have le : (X.pow ι).map t ≤ map t ⊤ ⊓ X.pow κ := le_inf (aux_lem_91 t le_top) (le_of_matrix_lem_94 t X)
  have h₁ := AuxStruct315.aux_le_lem_2061 (L := M.Sub κ) B le
  have h₂ := eq_of_matrix_lem_354 (M := M) t (X.pow ι)
  have h₃ := eq_of_matrix_lem_354 (M := M) t (X.pow ι ⊓ B.aux_sym_254 t)
  rw [eq_of_matrix_lem_378, inf_assoc, ← eq_of_matrix_lem_9, inf_bot_eq, inf_comm _ B] at h₃
  simp only [aux_eq_lem_4150] at h₁
  rw [top_inf_eq, inf_assoc, inf_comm (B.aux_sym_254 t)]
  linarith

def auxDef_6692 (x : M.F) (S : M.Sub ι) (a : ℝ) : ℝ :=
  aux_sym_6360 (M := M) (S ⊓ (x.step a).pow ι) - if a ≤ 0 then aux_sym_6360 S else 0
def aux_sym_6865 (x : M.F) (S : M.Sub ι) : ℝ := ∫ a, auxDef_6692 x S a

theorem aux_eq_lem_8702 (x : M.F) (S : M.Sub Unit) : aux_sym_6865 x S = aux_sym_6129 (aux_sym_6440.aux_sym_294 S) x := by
  simp only [aux_sym_6865, auxDef_6692, aux_eq_lem_16223, aux_sym_6440.integral_le_lem_47, aux_eq_lem_4150]

theorem aux_eq_zero_lem_2044 [IsEmpty ι] (x : M.F) (S : M.Sub ι) : auxDef_6692 x S = 0 := by
  funext a
  simp [auxDef_6692, aux_eq_lem_13290 S ⊥, aux_eq_zero_lem_1398]

section Power
variable (M ι) [Nonempty ι]
theorem nnreal_card_ne_zero_lem : (Fintype.card ι : ℝ≥0)⁻¹ ≠ 0 := by simp
abbrev auxDef_3516 : Type := (M.aux_decl_337 _ (nnreal_card_ne_zero_lem ι)).Sub ι
variable {M ι}
def auxDef_4882 (S : M.Sub ι) : auxDef_3516 M ι := S
theorem card_eq_lem_17 (S : M.Sub ι) : val (auxDef_4882 S) = aux_sym_6360 S / Fintype.card ι := by
  change ((((Fintype.card ι : ℝ≥0)⁻¹ : ℝ≥0) : ENNReal) * M.rel S ⊥).toReal = _
  rw [ENNReal.toReal_mul, aux_sym_6360, div_eq_inv_mul]
  simp
variable (ι)
def auxDef_5160 : M.Sub Unit →o auxDef_3516 M ι := ⟨fun U => U.pow ι, fun _ _ h => aux_lem_22845 h⟩
theorem aux_eq_lem_2725 (U : M.Sub Unit) : val (auxDef_5160 ι U) = val U := by
  have : (Fintype.card ι : ℝ) ≠ 0 := by simp
  rw [aux_eq_lem_4150 U, ← mul_div_cancel_left₀ (aux_sym_6360 U) this, ← aux_lem_27474, ← card_eq_lem_17]
  rfl
theorem aux_eq_lem_1432 : auxDef_5160 ι (⊤ : M.Sub Unit) = ⊤ := aux_eq_lem_10144
def auxDef_12351 (x : M.F) : aux_sym_6440 (auxDef_3516 M ι) := aux_sym_6440.aux_decl_211 (auxDef_5160 ι) (aux_eq_lem_2725 ι) (aux_eq_lem_1432 ι) x
theorem dist_eq_lem_98 (x y : M.F) : dist (auxDef_12351 ι x) (auxDef_12351 ι y) = dist x y :=
  aux_sym_6440.dist_eq_lem_38 _ _ _ (fun U V => aux_eq_lem_10547 U V) x y
theorem aux_eq_lem_15044 (x : M.F) : aux_sym_2804 (auxDef_12351 ι x) = aux_sym_2804 x := (aux_sym_6440.aux_le_lem_396 _ _ _ x x).2
theorem aux_eq_lem_13548 (x y : M.F) : auxDef_12351 ι (x ⊞₂ y) = auxDef_12351 ι x ⊞₂ auxDef_12351 ι y :=
  aux_sym_6440.aux_eq_lem_12610 _ _ _ x y (by
    rw [aux_sym_6129, aux_sym_6129, ← aux_eq_lem_15044 ι x, ← aux_eq_lem_15044 ι y, ← dist_eq_lem_98 ι x y]; rfl)
variable {ι}
theorem card_le_lem_156 (x : M.F) (S : M.Sub ι) (a : ℝ) : auxDef_6692 x S a = Fintype.card ι *
    (val (auxDef_4882 S ⊓ (auxDef_12351 ι x).step a) - if a ≤ 0 then val (auxDef_4882 S) else 0) := by
  have : (Fintype.card ι : ℝ) ≠ 0 := by simp
  have e : val (auxDef_4882 S ⊓ (auxDef_12351 ι x).step a) = aux_sym_6360 (M := M) (S ⊓ (x.step a).pow ι) / Fintype.card ι :=
    card_eq_lem_17 (M := M) (S ⊓ (x.step a).pow ι)
  rw [e, card_eq_lem_17, auxDef_6692, mul_sub, mul_ite, mul_div_cancel₀ _ this, mul_div_cancel₀ _ this, mul_zero]
theorem card_eq_lem_163 (x : M.F) (S : M.Sub ι) : aux_sym_6865 x S = Fintype.card ι * aux_sym_6129 (aux_sym_6440.aux_sym_294 (auxDef_4882 S)) (auxDef_12351 ι x) := by
  simp only [aux_sym_6865, card_le_lem_156, integral_const_mul, aux_sym_6440.integral_le_lem_47]
end Power

theorem integrable_lem_99 (x : M.F) (S : M.Sub ι) : Integrable (auxDef_6692 x S) := by
  cases isEmpty_or_nonempty ι
  · rw [aux_eq_zero_lem_2044]; exact integrable_zero _ _ _
  · exact funext (card_le_lem_156 x S) ▸ (aux_sym_6440.integrable_le_lem_2 _ _).const_mul _

theorem aux_le_lem_7204 (x y : M.F) (S : M.Sub ι) : aux_sym_6865 x S + aux_sym_6865 y S ≤ aux_sym_6865 (x ⊞₂ y) S := by
  cases isEmpty_or_nonempty ι
  · simp [aux_sym_6865, aux_eq_zero_lem_2044]
  · rw [card_eq_lem_163, card_eq_lem_163, card_eq_lem_163, aux_eq_lem_13548, ← mul_add]
    exact mul_le_mul_of_nonneg_left (aux_lem_27896 _ _ _) (Nat.cast_nonneg _)

theorem aux_le_lem_7973 (S : M.Sub ι) : ∃ C, 0 ≤ C ∧ ∀ x : M.F, aux_sym_6865 x S ≤ C * aux_sym_2804 x := by
  cases isEmpty_or_nonempty ι
  · exact ⟨0, le_rfl, fun x => by simp [aux_sym_6865, aux_eq_zero_lem_2044]⟩
  · refine ⟨Fintype.card ι * aux_sym_2804 (aux_sym_6440.aux_sym_294 (auxDef_4882 S)), mul_nonneg (Nat.cast_nonneg _) (aux_sym_6881 _),
      fun x => ?_⟩
    rw [card_eq_lem_163, mul_assoc, ← aux_eq_lem_15044 ι x]
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (aux_le_lem_2748 _ _)) (Nat.cast_nonneg _)

theorem aux_eq_lem_16054 (U : M.Sub Unit) (c : ℝ) (S : M.Sub ι) :
    aux_sym_6865 ((aux_sym_6440.aux_sym_294 U).aux_sym_366 c) S = aux_sym_6360 (M := M) (S ⊓ U.pow ι) + c * aux_sym_6360 S := by
  cases isEmpty_or_nonempty ι
  · simp [aux_sym_6865, aux_eq_zero_lem_2044, aux_eq_lem_13290 S ⊥, aux_eq_zero_lem_1398]
  · have : (Fintype.card ι : ℝ) ≠ 0 := by simp
    have e : auxDef_12351 ι ((aux_sym_6440.aux_sym_294 U).aux_sym_366 c) = (aux_sym_6440.aux_sym_294 (auxDef_5160 ι U)).aux_sym_366 c := by
      rw [← aux_sym_6440.aux_eq_lem_1166 _ (aux_eq_lem_2725 ι)  (aux_eq_lem_1432 ι)]; rfl
    have e' : val (auxDef_4882 S ⊓ auxDef_5160 ι U) = aux_sym_6360 (M := M) (S ⊓ U.pow ι) / Fintype.card ι :=
      card_eq_lem_17 (M := M) (S ⊓ U.pow ι)
    rw [card_eq_lem_163, e, aux_sym_6440.aux_eq_lem_12527, aux_sym_6440.aux_eq_lem_4130, aux_sym_6440.aux_eq_lem_8348, e', card_eq_lem_17]
    field_simp

theorem card_eq_lem_94 (x : M.F) : aux_sym_6865 x (⊤ : M.Sub ι) = Fintype.card ι * x.aux_sym_181 := by
  have e : ∀ a, auxDef_6692 x (⊤ : M.Sub ι) a = Fintype.card ι * auxDef_6692 x (⊤ : M.Sub Unit) a := fun a => by
    simp only [auxDef_6692, top_inf_eq, aux_lem_27474, aux_eq_lem_930, Fintype.card_unit]
    split_ifs <;> ring
  rw [aux_sym_6865, funext e, integral_const_mul, ← aux_sym_6865, aux_eq_lem_8702, aux_sym_6440.aux_eq_lem_4087, aux_sym_6440.aux_eq_lem_2372, one_mul]

theorem aux_eq_zero_lem_1562 (x : M.F) : aux_sym_6865 x (⊥ : M.Sub ι) = 0 := by simp [aux_sym_6865, auxDef_6692, aux_eq_zero_lem_1398]

theorem aux_le_lem_2117 {ι₁ ι₂ ι₃ ι₄ : Type} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃] [Fintype ι₄] {x : M.F}
    {A : M.Sub ι₁} {B : M.Sub ι₂} {C : M.Sub ι₃} {D : M.Sub ι₄}
    (h : ∀ X : M.Sub Unit, aux_sym_6360 (M := M) (A ⊓ X.pow _) + aux_sym_6360 (M := M) (B ⊓ X.pow _) ≤
      aux_sym_6360 (M := M) (C ⊓ X.pow _) + aux_sym_6360 (M := M) (D ⊓ X.pow _)) (e : aux_sym_6360 A + aux_sym_6360 B = aux_sym_6360 C + aux_sym_6360 D) :
    aux_sym_6865 x A + aux_sym_6865 x B ≤ aux_sym_6865 x C + aux_sym_6865 x D := by
  rw [aux_sym_6865, aux_sym_6865, aux_sym_6865, aux_sym_6865, ← integral_add (integrable_lem_99 _ _) (integrable_lem_99 _ _),
    ← integral_add (integrable_lem_99 _ _) (integrable_lem_99 _ _)]
  refine integral_mono ((integrable_lem_99 _ _).add (integrable_lem_99 _ _))
    ((integrable_lem_99 _ _).add (integrable_lem_99 _ _)) fun a => ?_
  have := h (x.step a)
  simp only [auxDef_6692]
  split_ifs <;> linarith

theorem aux_le_lem_1706 (x : M.F) (A B : M.Sub ι) : aux_sym_6865 x A + aux_sym_6865 x B ≤ aux_sym_6865 x (A ⊔ B) + aux_sym_6865 x (A ⊓ B) :=
  aux_le_lem_2117 (fun X => by
    simpa only [inf_comm (X.pow ι), aux_eq_lem_4150] using AuxStruct315.aux_le_lem_10552 (L := M.Sub ι) (X.pow ι) A B)
    (aux_eq_lem_14465 A B).symm

theorem le_of_matrix_lem_102 (x : M.F) (t : Matrix κ ι R) (A : M.Sub ι) :
    aux_sym_6865 x A ≤ aux_sym_6865 x (A ⊓ aux_sym_254 t ⊥ : M.Sub ι) + aux_sym_6865 x (A.map t : M.Sub κ) := by
  have := aux_le_lem_2117 (x := x) (A := A) (B := (⊥ : M.Sub ι)) (C := A ⊓ aux_sym_254 t ⊥) (D := A.map t)
    (fun X => by simpa [aux_eq_zero_lem_1398] using le_of_matrix_lem_181 X t A) (by rw [aux_eq_zero_lem_1398, eq_of_matrix_lem_354 t A]; ring)
  rwa [aux_eq_zero_lem_1562, add_zero] at this

theorem le_of_matrix_lem_39 (x : M.F) (t : Matrix κ ι R) (B : M.Sub κ) : aux_sym_6865 x (⊤ : M.Sub ι) + aux_sym_6865 x (B ⊓ map t ⊤ : M.Sub κ) ≤
    aux_sym_6865 x (B.aux_sym_254 t : M.Sub ι) + aux_sym_6865 x (map t ⊤ : M.Sub κ) :=
  aux_le_lem_2117 (fun X => le_of_matrix_lem_161 X t B) (aux_lem_4361 t B)

theorem aux_eq_zero_lem_1644 {𝒰 : Set (M.Sub Unit)} {x : M.F} (hm : x.aux_sym_181 = 0)
    (le : ∀ (ι : Type) [Fintype ι] (S : M.Sub ι), AuxNs457 𝒰 ι S → aux_sym_6865 x S ≤ 0) (gen : ∀ U ∈ 𝒰, aux_sym_6865 x U = 0)
    {S : M.Sub ι} (hS : AuxNs457 𝒰 ι S) : aux_sym_6865 x S = 0 := by
  have top : ∀ (ι : Type) [Fintype ι], aux_sym_6865 x (⊤ : M.Sub ι) = 0 := fun ι _ => by rw [card_eq_lem_94, hm, mul_zero]
  have aux_sym_5846 : ∀ (ι : Type) [Fintype ι] (A B : M.Sub ι), AuxNs457 𝒰 ι A → AuxNs457 𝒰 ι B → aux_sym_6865 x A = 0 → aux_sym_6865 x B = 0 →
      aux_sym_6865 x (A ⊔ B) = 0 ∧ aux_sym_6865 x (A ⊓ B) = 0 := fun ι _ A B a b ha hb => by
    have h₁ := aux_le_lem_1706 x A B
    have h₂ := le _ _ (a.sup b)
    have h₃ := le _ _ (a.inf b)
    constructor <;> linarith
  have aux_sym_4418 : ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (A : M.Sub ι), AuxNs457 𝒰 ι A → aux_sym_6865 x A = 0 →
      aux_sym_6865 x (A.map t : M.Sub κ) = 0 := fun ι κ _ _ t A a ha => by
    have h₁ := le_of_matrix_lem_102 x t A
    have h₂ := le _ _ (a.inf ((AuxNs457.bot κ).comap t))
    have h₃ := le _ _ (a.map t)
    linarith
  induction hS with
  | gen h => exact gen _ h
  | bot => exact aux_eq_zero_lem_1562 x
  | inf a b ha hb => exact (aux_sym_5846 _ _ _ a b ha hb).2
  | sup a b ha hb => exact (aux_sym_5846 _ _ _ a b ha hb).1
  | map t a ha => exact aux_sym_4418 _ _ t _ a ha
  | @comap ι κ _ _ t B b hb =>
    have h₀ := aux_sym_4418 _ _ t ⊤ (.top ι) (top ι)
    have h₁ := le_of_matrix_lem_39 x t B
    have h₂ := (aux_sym_5846 _ _ _ b ((AuxNs457.top ι).map t) hb h₀).2
    have h₃ := le _ _ (b.comap t)
    have h₄ := top ι
    linarith

theorem aux_eq_zero_lem_1334 {𝒰 : Set (M.Sub Unit)} {x : M.F} (hm : x.aux_sym_181 = 0)
    (h : ∀ S, AuxNs457 𝒰 Unit S → aux_sym_6865 x S = 0) {y : M.F} (hy : ∀ a, y.step a ∈ M.aux_sym_995 𝒰 Unit) : aux_sym_6129 x y = 0 := by
  have step : ∀ a, aux_sym_6129 (aux_sym_6440.aux_sym_294 (y.step a)) x = 0 := fun a => by
    refine abs_nonpos_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_)
    have hn : 0 < aux_sym_2804 x + 1 := by linarith [aux_sym_6881 x]
    obtain ⟨S, hS, aux_sym_3679⟩ := hy a ((ε / (aux_sym_2804 x + 1)) ^ 2) (by positivity)
    have h₁ := aux_le_lem_3977 x (aux_sym_6440.aux_sym_294 (y.step a)) (aux_sym_6440.aux_sym_294 S)
    rw [aux_sym_876 x (aux_sym_6440.aux_sym_294 S), ← aux_eq_lem_8702, h S hS, sub_zero, aux_sym_876] at h₁
    rw [← aux_sym_6440.dist_eq_lem_60] at aux_sym_3679
    have h₂ := (lt_div_iff₀ hn).1 (lt_of_pow_lt_pow_left₀ 2 (by positivity) aux_sym_3679)
    nlinarith [dist_nonneg (x := aux_sym_6440.aux_sym_294 (y.step a)) (y := aux_sym_6440.aux_sym_294 S)]
  simp [aux_sym_876 x, aux_sym_6440.integral_lem_11 y, step, hm]

end aux_sym_4249.aux_sym_1256
