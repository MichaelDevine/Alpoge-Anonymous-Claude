module

public import Proofs.Measure.MeasurableMeasureIntegrable148
public import Proofs.Matrix.MatrixEnnrealCardLe2
public import Proofs.Measure.MeasureMatrixFilter15

@[expose] public section

open MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_4249.aux_sym_1256

open aux_sym_10020 aux_sym_3844 AuxStruct26 AuxStruct26.Sub

variable {R : Type} [CommRing R] {M : aux_sym_3844.{0} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem aux_lem_27474 (X : M.Sub Unit) : aux_sym_6360 (M := M) (X.pow ι) = Fintype.card ι * aux_sym_6360 X := by
  simpa [aux_sym_6360, aux_eq_lem_4696, ENNReal.toReal_mul] using
    congrArg ENNReal.toReal (M.toAuxStruct318.card_eq_lem_202 ι X ⊥)

theorem le_of_matrix_lem_181 (X : M.Sub Unit) (t : Matrix κ ι R) (A : M.Sub ι) :
    aux_sym_6360 (M := M) (A ⊓ X.pow ι) ≤
      aux_sym_6360 (M := M) (A ⊓ aux_sym_254 t ⊥ ⊓ X.pow ι) + aux_sym_6360 (M := M) (A.map t ⊓ X.pow κ) := by
  rw [inf_right_comm]
  have h := AuxStruct315.aux_sym_5520 (le_inf (aux_lem_91 t (@inf_le_left _ _ A _))
    ((aux_lem_91 t inf_le_right).trans (le_of_matrix_lem_94 t X)))
  rw [aux_eq_lem_4150, aux_eq_lem_4150] at h
  linarith [eq_of_matrix_lem_354 t (A ⊓ X.pow ι)]

theorem aux_lem_4361 (t : Matrix κ ι R) (B : M.Sub κ) :
    aux_sym_6360 (M := M) (⊤ : M.Sub ι) + aux_sym_6360 (M := M) (B ⊓ map t ⊤) =
      aux_sym_6360 (M := M) (B.aux_sym_254 t) + aux_sym_6360 (M := M) (map t ⊤) := by
  have h₁ := eq_of_matrix_lem_354 t (⊤ : M.Sub ι)
  have h₂ := eq_of_matrix_lem_354 t (aux_sym_254 t B)
  rw [← top_inf_eq (aux_sym_254 t B), eq_of_matrix_lem_378, inf_assoc, ← eq_of_matrix_lem_9, inf_bot_eq] at h₂
  simp only [top_inf_eq, inf_comm _ B] at h₁ h₂
  linarith

theorem le_of_matrix_lem_161 (X : M.Sub Unit) (t : Matrix κ ι R) (B : M.Sub κ) :
    aux_sym_6360 (M := M) (⊤ ⊓ X.pow ι) + aux_sym_6360 (M := M) (B ⊓ map t ⊤ ⊓ X.pow κ) ≤
      aux_sym_6360 (M := M) (B.aux_sym_254 t ⊓ X.pow ι) + aux_sym_6360 (M := M) (map t ⊤ ⊓ X.pow κ) := by
  have h₂ := eq_of_matrix_lem_354 t (X.pow ι ⊓ aux_sym_254 t B)
  rw [eq_of_matrix_lem_378, inf_assoc, ← eq_of_matrix_lem_9, inf_bot_eq, inf_comm _ B] at h₂
  have h₃ := AuxStruct315.aux_le_lem_2061 B (le_inf (aux_lem_91 t le_top) (le_of_matrix_lem_94 t X))
  simp only [aux_eq_lem_4150] at h₃
  rw [top_inf_eq, inf_comm (aux_sym_254 t B), inf_assoc B]
  linarith [eq_of_matrix_lem_354 t (X.pow ι)]

def auxDef_6692 (x : M.F) (S : M.Sub ι) (a : ℝ) : ℝ :=
  aux_sym_6360 (M := M) (S ⊓ (x.step a).pow ι) - if a ≤ 0 then aux_sym_6360 S else 0

def aux_sym_6865 (x : M.F) (S : M.Sub ι) : ℝ := ∫ a, auxDef_6692 x S a

theorem aux_eq_lem_8702 (x : M.F) (S : M.Sub Unit) : aux_sym_6865 x S = aux_sym_6129 (aux_sym_6440.aux_sym_294 S) x := by
  rw [aux_sym_6440.integral_le_lem_47, aux_sym_6865]
  congr 1 with a
  rw [auxDef_6692, aux_eq_lem_16223, aux_eq_lem_4150, aux_eq_lem_4150]

theorem aux_eq_zero_lem_2044 [IsEmpty ι] (x : M.F) (S : M.Sub ι) : auxDef_6692 x S = 0 := by
  funext a
  simp [auxDef_6692, aux_eq_lem_13290 S ⊥, aux_eq_zero_lem_1398]

section Power

variable (M ι) [Nonempty ι]

theorem nnreal_card_ne_zero_lem : (Fintype.card ι : ℝ≥0)⁻¹ ≠ 0 := by simp

abbrev auxDef_3516 : Type := (M.aux_decl_337 _ (nnreal_card_ne_zero_lem ι)).Sub ι

variable {M ι}

def auxDef_4882 (S : M.Sub ι) : auxDef_3516 M ι := S

theorem card_eq_lem_17 (S : M.Sub ι) : val (auxDef_4882 S) = aux_sym_6360 S / Fintype.card ι :=
  (eq_of_nnreal_lem_407 M _ (nnreal_card_ne_zero_lem ι) S).trans (by rw [div_eq_inv_mul]; simp)

variable (ι)

def auxDef_5160 : M.Sub Unit →o auxDef_3516 M ι := ⟨fun U => U.pow ι, fun _ _ h => aux_lem_22845 h⟩

theorem aux_eq_lem_2725 (U : M.Sub Unit) : val (auxDef_5160 ι U) = val U := by
  change AuxStruct315.val (auxDef_4882 (AuxStruct26.Sub.pow ι U)) = _
  rw [card_eq_lem_17, aux_lem_27474, aux_sym_3844.aux_eq_lem_4150, mul_div_cancel_left₀ _ (by positivity)]

theorem aux_eq_lem_1432 : auxDef_5160 ι (⊤ : M.Sub Unit) = ⊤ := AuxStruct26.Sub.aux_eq_lem_10144

def auxDef_12351 (x : M.F) : aux_sym_6440 (auxDef_3516 M ι) := aux_sym_6440.aux_decl_211 (auxDef_5160 ι) (aux_eq_lem_2725 ι) (aux_eq_lem_1432 ι) x

theorem dist_eq_lem_98 (x y : M.F) : dist (auxDef_12351 ι x) (auxDef_12351 ι y) = dist x y :=
  aux_sym_6440.dist_eq_lem_38 _ (aux_eq_lem_2725 ι) (aux_eq_lem_1432 ι) (fun U V => AuxStruct26.Sub.aux_eq_lem_10547 U V) x y

theorem aux_eq_lem_15044 (x : M.F) : aux_sym_2804 (auxDef_12351 ι x) = aux_sym_2804 x := by
  have h0 : auxDef_12351 ι (0 : M.F) = 0 := aux_sym_6440.aux_eq_zero_lem_473 _ (aux_eq_lem_2725 ι) (aux_eq_lem_1432 ι)
  rw [aux_sym_10020.aux_sym_2804, aux_sym_10020.aux_sym_2804, ← h0, dist_eq_lem_98]

theorem aux_eq_lem_13548 (x y : M.F) : auxDef_12351 ι (x ⊞₂ y) = auxDef_12351 ι x ⊞₂ auxDef_12351 ι y :=
  aux_sym_6440.aux_eq_lem_7921 _ (aux_eq_lem_2725 ι) (aux_eq_lem_1432 ι) (fun U V => AuxStruct26.Sub.aux_eq_lem_10547 U V) x y

variable {ι}

theorem card_le_lem_156 (x : M.F) (S : M.Sub ι) (a : ℝ) : auxDef_6692 x S a = Fintype.card ι *
    (val (auxDef_4882 S ⊓ (auxDef_12351 ι x).step a) - if a ≤ 0 then val (auxDef_4882 S) else 0) := by
  have hc : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [show (auxDef_12351 ι x).step a = AuxStruct26.Sub.pow ι (x.step a) from
    aux_sym_6440.aux_sym_824 _ (aux_eq_lem_2725 ι) (aux_eq_lem_1432 ι) x a, auxDef_6692]
  change _ = _ * (AuxStruct315.val (auxDef_4882 (S ⊓ AuxStruct26.Sub.pow ι (x.step a))) - _)
  rw [card_eq_lem_17, card_eq_lem_17, mul_sub, mul_div_cancel₀ _ hc]
  split_ifs <;> simp [mul_div_cancel₀ _ hc]

theorem card_eq_lem_163 (x : M.F) (S : M.Sub ι) :
    aux_sym_6865 x S = Fintype.card ι * aux_sym_6129 (aux_sym_6440.aux_sym_294 (auxDef_4882 S)) (auxDef_12351 ι x) := by
  rw [aux_sym_6865, aux_sym_6440.integral_le_lem_47, ← integral_const_mul]
  exact integral_congr_ae (.of_forall (card_le_lem_156 x S))

end Power

theorem integrable_lem_99 (x : M.F) (S : M.Sub ι) : Integrable (auxDef_6692 x S) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact aux_eq_zero_lem_2044 x S ▸ integrable_zero _ _ _
  · exact funext (card_le_lem_156 x S) ▸ (aux_sym_6440.integrable_le_lem_2 (auxDef_4882 S) (auxDef_12351 ι x)).const_mul _

private theorem aux_eq_zero_lem_1286 [IsEmpty ι] (x : M.F) (S : M.Sub ι) : aux_sym_6865 x S = 0 := by
  simp [aux_sym_6865, aux_eq_zero_lem_2044 x S]

theorem aux_le_lem_7204 (x y : M.F) (S : M.Sub ι) : aux_sym_6865 x S + aux_sym_6865 y S ≤ aux_sym_6865 (x ⊞₂ y) S := by
  rcases isEmpty_or_nonempty ι with _ | _
  · simp [aux_eq_zero_lem_1286]
  · rw [card_eq_lem_163, card_eq_lem_163, card_eq_lem_163, aux_eq_lem_13548, ← mul_add]
    exact mul_le_mul_of_nonneg_left (aux_sym_10020.aux_lem_27896 _ _ _) (Nat.cast_nonneg _)

theorem aux_le_lem_7973 (S : M.Sub ι) : ∃ C, 0 ≤ C ∧ ∀ x : M.F, aux_sym_6865 x S ≤ C * aux_sym_2804 x := by
  rcases isEmpty_or_nonempty ι with _ | _
  · exact ⟨0, le_rfl, fun x => by simp [aux_eq_zero_lem_1286]⟩
  refine ⟨Fintype.card ι * aux_sym_10020.aux_sym_2804 (aux_sym_6440.aux_sym_294 (auxDef_4882 S)),
    mul_nonneg (Nat.cast_nonneg _) dist_nonneg, fun x => ?_⟩
  rw [card_eq_lem_163, mul_assoc, ← aux_eq_lem_15044 ι x]
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (aux_sym_10020.aux_le_lem_2748 _ _)) (by positivity)

theorem aux_eq_lem_16054 (U : M.Sub Unit) (c : ℝ) (S : M.Sub ι) :
    aux_sym_6865 ((aux_sym_6440.aux_sym_294 U).aux_sym_366 c) S = aux_sym_6360 (M := M) (S ⊓ U.pow ι) + c * aux_sym_6360 S := by
  rcases isEmpty_or_nonempty ι with _ | _
  · simp [aux_eq_zero_lem_1286, aux_eq_lem_13290 S ⊥, aux_eq_lem_13290 (S ⊓ U.pow ι) ⊥, aux_sym_3844.aux_eq_zero_lem_1398]
  have hP : auxDef_12351 ι ((aux_sym_6440.aux_sym_294 U).aux_sym_366 c) = (auxDef_12351 ι (aux_sym_6440.aux_sym_294 U)).aux_sym_366 c := rfl
  have hV : val (auxDef_4882 S ⊓ auxDef_5160 ι U) = aux_sym_3844.aux_sym_6360 (S ⊓ AuxStruct26.Sub.pow ι U) / Fintype.card ι :=
    card_eq_lem_17 (S ⊓ AuxStruct26.Sub.pow ι U)
  rw [card_eq_lem_163, hP, aux_sym_6440.aux_eq_lem_12527, show auxDef_12351 ι (aux_sym_6440.aux_sym_294 U) = aux_sym_6440.aux_sym_294 (auxDef_5160 ι U)
    from aux_sym_6440.aux_eq_lem_1166 _ _ _ _, aux_sym_6440.aux_eq_lem_4130, aux_sym_6440.aux_eq_lem_8348, hV, card_eq_lem_17]
  field_simp

theorem card_eq_lem_94 (x : M.F) : aux_sym_6865 x (⊤ : M.Sub ι) = Fintype.card ι * x.aux_sym_181 := by
  rw [← aux_sym_6440.aux_eq_lem_4633, ← aux_eq_lem_8702, aux_sym_6865, aux_sym_6865, ← integral_const_mul]
  congr 1 with a
  simp only [auxDef_6692, top_inf_eq, aux_lem_27474, aux_sym_3844.aux_eq_lem_930]; split_ifs <;> simp [mul_sub]

theorem aux_eq_zero_lem_1562 (x : M.F) : aux_sym_6865 x (⊥ : M.Sub ι) = 0 := by
  simp [aux_sym_6865, auxDef_6692, aux_sym_3844.aux_eq_zero_lem_1398]

theorem aux_le_lem_2117 {ι₁ ι₂ ι₃ ι₄ : Type} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃] [Fintype ι₄]
    {x : M.F} {A : M.Sub ι₁} {B : M.Sub ι₂} {C : M.Sub ι₃} {D : M.Sub ι₄}
    (h : ∀ X : M.Sub Unit, aux_sym_6360 (M := M) (A ⊓ X.pow _) + aux_sym_6360 (M := M) (B ⊓ X.pow _) ≤
      aux_sym_6360 (M := M) (C ⊓ X.pow _) + aux_sym_6360 (M := M) (D ⊓ X.pow _)) (e : aux_sym_6360 A + aux_sym_6360 B = aux_sym_6360 C + aux_sym_6360 D) :
    aux_sym_6865 x A + aux_sym_6865 x B ≤ aux_sym_6865 x C + aux_sym_6865 x D := by
  have hI {ι : Type} [Fintype ι] (T : M.Sub ι) := integrable_lem_99 x T
  rw [aux_sym_6865, aux_sym_6865, aux_sym_6865, aux_sym_6865, ← integral_add (hI A) (hI B), ← integral_add (hI C) (hI D)]
  refine integral_mono ((hI A).add (hI B)) ((hI C).add (hI D)) fun a => ?_
  simp only [auxDef_6692]; split_ifs <;> linarith [h (x.step a)]

theorem aux_le_lem_1706 (x : M.F) (A B : M.Sub ι) :
    aux_sym_6865 x A + aux_sym_6865 x B ≤ aux_sym_6865 x (A ⊔ B) + aux_sym_6865 x (A ⊓ B) := by
  refine aux_le_lem_2117 (fun X => ?_) (by rw [aux_sym_3844.aux_eq_lem_14465])
  have h1 := aux_sym_3844.aux_eq_lem_14465 (A ⊓ AuxStruct26.Sub.pow ι X) (B ⊓ AuxStruct26.Sub.pow ι X)
  rw [inf_inf_inf_comm, inf_idem] at h1
  linarith [aux_sym_3844.aux_le_lem_1915 (sup_le (inf_le_inf_right (AuxStruct26.Sub.pow ι X) (le_sup_left (b := B)))
    (inf_le_inf_right (AuxStruct26.Sub.pow ι X) (le_sup_right (a := A))))]

theorem le_of_matrix_lem_102 (x : M.F) (t : Matrix κ ι R) (A : M.Sub ι) :
    aux_sym_6865 x A ≤ aux_sym_6865 x (A ⊓ aux_sym_254 t ⊥ : M.Sub ι) + aux_sym_6865 x (A.map t : M.Sub κ) := by
  simpa [aux_eq_zero_lem_1562] using aux_le_lem_2117 (x := x) (B := (⊥ : M.Sub ι))
    (fun X => by simpa [aux_sym_3844.aux_eq_zero_lem_1398] using le_of_matrix_lem_181 X t A)
    (by rw [aux_sym_3844.aux_eq_zero_lem_1398, aux_sym_3844.eq_of_matrix_lem_354 t A]; ring)

theorem le_of_matrix_lem_39 (x : M.F) (t : Matrix κ ι R) (B : M.Sub κ) :
    aux_sym_6865 x (⊤ : M.Sub ι) + aux_sym_6865 x (B ⊓ map t ⊤ : M.Sub κ) ≤
      aux_sym_6865 x (B.aux_sym_254 t : M.Sub ι) + aux_sym_6865 x (map t ⊤ : M.Sub κ) :=
  aux_le_lem_2117 (fun X => le_of_matrix_lem_161 X t B) (aux_lem_4361 t B)

theorem aux_eq_zero_lem_1644 {𝒰 : Set (M.Sub Unit)} {x : M.F} (hm : x.aux_sym_181 = 0)
    (le : ∀ (ι : Type) [Fintype ι] (S : M.Sub ι), AuxNs457 𝒰 ι S → aux_sym_6865 x S ≤ 0)
    (gen : ∀ U ∈ 𝒰, aux_sym_6865 x U = 0) {S : M.Sub ι} (hS : AuxNs457 𝒰 ι S) : aux_sym_6865 x S = 0 := by
  induction hS with
  | gen hU => exact gen _ hU
  | bot ι => exact aux_eq_zero_lem_1562 x
  | @inf ι _ A B hA hB h_step_34693 h_step_53008 | @sup ι _ A B hA hB h_step_34693 h_step_53008 =>
    linarith [aux_le_lem_1706 x A B, le _ _ (hA.sup hB), le _ _ (hA.inf hB)]
  | @map ι κ _ _ t A hA h_step_34693 =>
    linarith [le_of_matrix_lem_102 x t A, le _ _ (AuxStruct26.AuxNs457.map t hA),
      le _ _ (hA.inf (AuxStruct26.AuxNs457.comap t (AuxStruct26.AuxNs457.bot _)))]
  | @comap ι κ _ _ t B hB h_step_53008 =>
    have htop := card_eq_lem_94 (ι := ι) x
    have hT : AuxStruct26.AuxNs457 𝒰 κ (AuxStruct26.Sub.map t ⊤) := AuxStruct26.AuxNs457.map t (AuxStruct26.AuxNs457.top ι)
    rw [hm, mul_zero] at htop
    linarith [le_of_matrix_lem_39 x t B, aux_le_lem_1706 x B (AuxStruct26.Sub.map t ⊤),
      le _ _ hT, le _ _ (hB.sup hT), le _ _ (AuxStruct26.AuxNs457.comap t hB)]

private theorem aux_eq_zero_lem_1327 {𝒰 : Set (M.Sub Unit)} {x : M.F}
    (h : ∀ S, AuxNs457 𝒰 Unit S → aux_sym_6865 x S = 0) {T : M.Sub Unit} (hT : T ∈ M.aux_sym_995 𝒰 Unit) :
    aux_sym_6129 (aux_sym_6440.aux_sym_294 T) x = 0 := by
  by_contra aux_sym_8036
  have hp : 0 < |aux_sym_6129 (aux_sym_6440.aux_sym_294 T) x| := abs_pos.2 aux_sym_8036
  have hn : 0 ≤ aux_sym_2804 x := dist_nonneg
  obtain ⟨B, hB, hd⟩ := hT ((|aux_sym_6129 (aux_sym_6440.aux_sym_294 T) x| / (aux_sym_2804 x + 1)) ^ 2) (by positivity)
  have h1 := aux_sym_6440.aux_le_lem_3639 T B x
  rw [← aux_eq_lem_8702 x B, h B hB, sub_zero] at h1
  have hs : √(AuxStruct315.aux_decl_247 T B) < |aux_sym_6129 (aux_sym_6440.aux_sym_294 T) x| / (aux_sym_2804 x + 1) :=
    (Real.sqrt_lt' (by positivity)).2 hd
  have h2 : aux_sym_2804 x * (|aux_sym_6129 (aux_sym_6440.aux_sym_294 T) x| / (aux_sym_2804 x + 1)) < |aux_sym_6129 (aux_sym_6440.aux_sym_294 T) x| := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hs.le hn]

theorem aux_eq_zero_lem_1334 {𝒰 : Set (M.Sub Unit)} {x : M.F} (hm : x.aux_sym_181 = 0)
    (h : ∀ S, AuxNs457 𝒰 Unit S → aux_sym_6865 x S = 0) {y : M.F} (hy : ∀ a, y.step a ∈ M.aux_sym_995 𝒰 Unit) :
    aux_sym_6129 x y = 0 := by
  rw [aux_sym_10020.aux_sym_876, aux_sym_6440.integral_lem_11 y x]
  simp [aux_eq_zero_lem_1327 h (hy _), hm]

end aux_sym_4249.aux_sym_1256
