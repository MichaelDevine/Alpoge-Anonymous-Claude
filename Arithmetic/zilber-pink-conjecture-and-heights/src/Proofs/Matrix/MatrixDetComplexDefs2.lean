import Proofs.Matrix.MatrixDetTraceDefs5

set_option autoImplicit false
set_option synthInstance.maxSize 9999
noncomputable section
namespace aux_sym_4729.K
open Matrix P
variable {s : Sc} {i j k n : ℕ} {K α β γ δ σ τ E : Type} [Field K] [AuxNs165 K α] [AuxNs165 K β] [AuxNs165 K γ] [AuxNs165 K δ] [AuxNs165 K E] {T : aux_sym_4578 K}

class aux_sym_6047 {K : Type} [Field K] (T : aux_sym_4578 K) (s : Sc) {α β : Type} [AuxNs165 K α] [AuxNs165 K β] (f : α → β) (j : outParam ℕ) : Prop where
  g : aux_sym_7622 T s (fun _ (p : α × β) => p.2 = f p.1) j
class aux_sym_3981 {K : Type} [Field K] (T : aux_sym_4578 K) (s : Sc) {α β : Type} [AuxNs165 K α] [AuxNs165 K β] (f : α → β) (j : outParam ℕ) : Prop where
  p : aux_sym_6047 T s f j
class aux_sym_4950 {K : Type} [Field K] (T : aux_sym_4578 K) (s : Sc) {α β : Type} [AuxNs165 K α] [AuxNs165 K β] (f : α → β) (j : outParam ℕ) : Prop where
  p : aux_sym_6047 T s f j
theorem aux_sym_2733.aux_sym_73 (c : aux_decl_368 K (α × β) ≤ s.aux_sym_326 i) : aux_sym_2733 s (aux_decl_368 K α) i := ⟨le_of_add_le_left (Fintype.card_sum.ge.trans c)⟩
theorem aux_sym_2733.r (c : aux_decl_368 K (α × β) ≤ s.aux_sym_326 i) : aux_sym_2733 s (aux_decl_368 K β) i := ⟨le_of_add_le_right (Fintype.card_sum.ge.trans c)⟩
instance aux_sym_3981.aux_decl_157 {f : α → β} [h : aux_sym_6047 T s f i] : aux_sym_3981 T s f i := ⟨h⟩
instance (priority := 20) aux_sym_3981.aux_decl_151 [Fintype σ] {f : α → σ → β} [aux_sym_2733 s (aux_decl_368 K (α × (σ → β))) i] [h : ∀ x, aux_sym_3981 T s (fun a => f a x) j] :
    aux_sym_3981 T s f (max i j + 1) :=
  ⟨⟨(aux_sym_7622.h_step_20909 (h := fun x => (h x).p.g.comp₂ (S := fun _ a b => b = f a x) _ Prod.fst (fun p : α × (σ → β) => p.2 x) _ _)).up.aux_decl_314 fun _ _ => funext_iff⟩⟩
namespace aux_sym_6047
variable {f : α → β}
theorem up (h : aux_sym_6047 T s f i) (l : i ≤ j := by omega) : aux_sym_6047 T s f j := ⟨h.g.up l⟩
theorem aux_decl_314 {g : α → β} (h : aux_sym_6047 T s f i) (e : ∀ a, g a = f a) : aux_sym_6047 T s g i := funext e ▸ h
instance (priority := 2000) aux_sym_9366 [aux_sym_5919 T] [h : aux_sym_3623 K s f i] [aux_sym_2733 s (aux_decl_368 K β) j] : aux_sym_6047 T s f (max i j + 4) :=
  have : aux_sym_2733 s (aux_decl_368 K α) i := ⟨h.p.c⟩
  have := h.p.comp
  ⟨aux_sym_7622.eq.up⟩
variable [aux_sym_5171 T s]
theorem aux_sym_3724 (h : aux_sym_6047 T s f i) {S : T.W → α → β → Prop} (h' : aux_sym_7622 T s (fun w (p : α × β) => S w p.1 p.2) j) :
    aux_sym_7622 T s (fun w a => S w a (f a)) (max i j + 1) :=
  (aux_sym_7622.ex (S := fun w a b => b = f a ∧ S w a b) (h := .aux_decl_400 (h := h.g) (h' := h'))).aux_decl_314 fun _ _ => exists_eq_left.symm
theorem comp {g : β → γ} (h : aux_sym_6047 T s g i) (α : Type) [AuxNs165 K α] (f : α → β) (j : ℕ) [h' : aux_sym_3981 T s f j] :
    aux_sym_6047 T s (fun a => g (f a)) (max i j + 4) :=
  have := aux_sym_2733.aux_sym_73 h'.p.g.c; have := aux_sym_2733.aux_sym_73 h.g.c; have := aux_sym_2733.r h.g.c
  ⟨(aux_sym_3724 (f := fun p : α × γ => f p.1) ⟨h'.p.g.comp₂ (S := fun _ a b => b = f a) _ (fun p : (α × γ) × β => p.1.1) Prod.snd _ _⟩
    (S := fun _ p b => p.2 = g b) (h.g.comp₂ (S := fun _ b c => c = g b) _ Prod.snd (fun p : (α × γ) × β => p.1.2) _ _)).up⟩
omit [aux_sym_5171 T s] in
theorem mk' {g : α → γ} (h : aux_sym_6047 T s f i) (h' : aux_sym_6047 T s g j) : aux_sym_6047 T s (fun a => (f a, g a)) (max i j + 3) :=
  have := aux_sym_2733.aux_sym_73 h.g.c; have := aux_sym_2733.r h.g.c; have := aux_sym_2733.r h'.g.c
  ⟨(aux_sym_7622.aux_decl_400 (h := h.g.comp₂ (S := fun _ a b => b = f a) _ Prod.fst (fun p : α × β × γ => p.2.1) _ _)
    (h' := h'.g.comp₂ (S := fun _ a b => b = g a) _ Prod.fst (fun p : α × β × γ => p.2.2) _ _)).up.aux_decl_314 fun _ _ => Prod.ext_iff⟩
theorem comp₂ {g : β → γ → δ} (h : aux_sym_6047 T s (fun p : β × γ => g p.1 p.2) i) (α : Type) [AuxNs165 K α] (f : α → β) (f' : α → γ) (j k : ℕ)
    [u : aux_sym_3981 T s f j] [v : aux_sym_3981 T s f' k] : aux_sym_6047 T s (fun a => g (f a) (f' a)) (max i (max j k + 3) + 4) :=
  h.comp α (fun a => (f a, f' a)) _ (h' := ⟨u.p.mk' v.p⟩)
instance (priority := 90) aux_sym_8121 {g : β → γ → δ} {f' : α → γ} [h : aux_sym_4950 T s (fun p : β × γ => g p.1 p.2) i] [aux_sym_3981 T s f j] [aux_sym_3981 T s f' k] :
    aux_sym_6047 T s (fun a => g (f a) (f' a)) (max i (max j k + 3) + 4) := h.p.comp₂ α f f' j k
instance (priority := 100) aux_decl_215 {g : β → γ} [h : aux_sym_4950 T s g i] [aux_sym_3981 T s f j] : aux_sym_6047 T s (fun a => g (f a)) (max i j + 4) := h.p.comp α f j
instance (priority := 80) aux_sym_7063 {ι : Type} {g : β → ι → γ} {c : ι} [h : aux_sym_4950 T s (fun b => g b c) i] [aux_sym_3981 T s f j] :
    aux_sym_6047 T s (fun a => g (f a) c) (max i j + 4) := h.p.comp α f j
instance (priority := 70) aux_sym_387 [Fintype σ] {f : α → σ → β} {x : σ} [h : aux_sym_4950 T s (fun b : σ → β => b x) i] [aux_sym_6047 T s f j] :
    aux_sym_6047 T s (fun a => f a x) (max i j + 4) := h.p.comp α f j
instance (priority := 70) row [Fintype σ] [Fintype τ] {f : α → Matrix σ τ β} {x : σ} [h : aux_sym_4950 T s (fun b : Matrix σ τ β => (b x : τ → β)) i]
    [aux_sym_6047 T s f j] : aux_sym_6047 T s (fun a => (f a x : τ → β)) (max i j + 4) := h.p.comp α f j
end aux_sym_6047
namespace aux_sym_7622
variable [aux_sym_5171 T s]
theorem aux_decl_138 {S : T.W → β → Prop} (h : aux_sym_7622 T s S i) (α : Type) [AuxNs165 K α] (f : α → β) (j : ℕ) [h' : aux_sym_3981 T s f j] :
    aux_sym_7622 T s (fun w a => S w (f a)) (max i j + 2) :=
  have : aux_sym_2733 s (aux_decl_368 K (α × β)) j := ⟨h'.p.g.c⟩
  (h'.p.aux_sym_3724 (S := fun w _ b => S w b) (h.comp _ Prod.snd _)).up
theorem aux_lem_21103 {S : T.W → β → γ → Prop} (h : aux_sym_7622 T s (fun w (p : β × γ) => S w p.1 p.2) i) (α : Type) [AuxNs165 K α] (f : α → β) (g : α → γ)
    (j k : ℕ) [u : aux_sym_3981 T s f j] [v : aux_sym_3981 T s g k] : aux_sym_7622 T s (fun w a => S w (f a) (g a)) (max i (max j k + 3) + 2) :=
  h.aux_decl_138 α (fun a => (f a, g a)) _ (h' := ⟨u.p.mk' v.p⟩)
instance (priority := 40) aux_eq_lem_7934 {f g : α → β} [h : aux_sym_3981 T s f i] [h' : aux_sym_3981 T s g j] : aux_sym_7622 T s (fun _ a => f a = g a) (max i j + 1) :=
  h.p.aux_sym_3724 (S := fun _ a b => b = g a) h'.p.g
end aux_sym_7622
namespace aux_sym_4950
variable [aux_sym_5919 T]
instance (priority := 100) aux_sym_68 {g : β → γ} [h : aux_sym_3623 K s (fun p : β × Unit => g p.1) i] [aux_sym_2733 s (aux_decl_368 K γ) j] : aux_sym_4950 T s g (max i j + 5) :=
  ⟨(aux_sym_6047.aux_sym_9366 (h := ⟨h.p.comp β _ _ (h' := aux_decl_215 h.p.c)⟩)).up⟩
variable [Field E] [aux_sym_7723 K E] [aux_sym_2733 s (aux_decl_368 K E) i]
instance aux_decl_448 : aux_sym_4950 T s (fun p : E × E => p.1 / p.2) (i + 5) :=
  ⟨⟨(inferInstance : aux_sym_7622 T s (fun _ (p : (E × E) × E) => p.1.2 = 0 ∧ p.2 = 0 ∨ p.1.2 ≠ 0 ∧ p.2 * p.1.2 = p.1.1) _).up.aux_decl_314 fun _ p => by
    by_cases h : p.1.2 = 0 <;> simp [h, eq_div_iff]⟩⟩
instance aux_decl_130 : aux_sym_4950 T s (Inv.inv : E → E) (i + 4) :=
  ⟨⟨(inferInstance : aux_sym_7622 T s (fun _ (p : E × E) => p.1 = 0 ∧ p.2 = 0 ∨ p.2 * p.1 = 1) _).up.aux_decl_314 fun _ p => by
    by_cases h : p.1 = 0 <;> simp [h, mul_eq_one_iff_eq_inv₀]⟩⟩
instance aux_lem_18589 [Fintype σ] [DecidableEq σ] [aux_sym_2733 s (Fintype.card σ) k] : aux_sym_4950 T s (Inv.inv : Matrix σ σ E → Matrix σ σ E) (max i k + 8) :=
  ⟨⟨(inferInstance : aux_sym_7622 T s (fun _ (p : Matrix σ σ E × Matrix σ σ E) => p.1.det = 0 ∧ p.2 = 0 ∨ p.2 * p.1 = 1) _).up.aux_decl_314 fun _ p =>
    ⟨fun e => (em (p.1.det = 0)).imp (fun h => ⟨h, e.trans (nonsing_inv_apply_not_isUnit _ (h ▸ not_isUnit_zero))⟩)
      fun h => e ▸ nonsing_inv_mul _ (Ne.isUnit h), fun h => h.elim (fun h => h.2.trans (nonsing_inv_apply_not_isUnit _
        (h.1 ▸ not_isUnit_zero)).symm) fun h => (inv_eq_left_inv h).symm⟩⟩⟩
end aux_sym_4950
instance aux_sym_7622.aux_sym_303 [Field E] [aux_sym_7723 K E] {f : α → E} [h : aux_sym_7622 T s (fun _ a => f a = 0) i] : aux_sym_7622 T s (fun _ a => IsUnit (f a)) i :=
  (aux_sym_7622.aux_decl_246 (h := h)).aux_decl_314 fun _ _ => isUnit_iff_ne_zero
instance aux_sym_8737.aeval_eq_of_mvpoly_ring_hom_lem_10 [CommRing E] [aux_sym_7723 K E] [Fintype σ] [Fintype τ] {A : Matrix σ τ ℤ} [∀ x y, aux_sym_2733 s (A x y).natAbs i] :
    aux_sym_8737 K s (A.map (Int.cast : ℤ → E)) (i + 1) := ⟨fun y => (aux_sym_8737.int (c := A y.1 y.2.1)).al y.2.2⟩
instance aux_sym_8737.aux_sym_138 [Field E] [CharZero E] [aux_sym_7723 K E] {q : ℚ} [h : aux_sym_8737 ℚ s q i] : aux_sym_8737 K s (q : E) (i + 1) := .aux_decl_157 (aux_sym_2284 (Rat.castHom E) (h.al ()))
instance aux_sym_8737.h_step_52066 [Field E] [CharZero E] [aux_sym_7723 K E] [Fintype σ] [Fintype τ] {A : Matrix σ τ ℚ} [aux_sym_8737 ℚ s A i] :
    aux_sym_8737 K s (A.map (Rat.cast : ℚ → E)) (i + 1) := ⟨fun y => (aux_sym_8737.aux_sym_138 (q := A y.1 y.2.1)).al y.2.2⟩

instance aux_sym_4950.aux_lem_90 : aux_sym_4950 auxDef_4665 s (abs : ℝ → ℝ) 4 :=
  ⟨⟨(inferInstance : aux_sym_7622 auxDef_4665 s (fun _ (p : ℝ × ℝ) => 0 ≤ p.2 ∧ (p.1 = p.2 ∨ p.1 = -p.2)) _).up.aux_decl_314 fun _ _ =>
    ⟨fun e => have h := (abs_nonneg _).trans e.ge; ⟨h, (abs_eq h).1 e.symm⟩, fun h => ((abs_eq h.1).2 h.2).symm⟩⟩⟩
instance aux_sym_4950.aux_sym_10648 : aux_sym_4950 auxDef_4665 s (norm : ℝ → ℝ) 4 := aux_sym_4950.aux_lem_90
instance aux_sym_4950.aux_sym_6833 : aux_sym_4950 auxDef_4665 s (norm : ℂ → ℝ) 5 :=
  ⟨⟨(inferInstance : aux_sym_7622 auxDef_4665 s (fun _ (p : ℂ × ℝ) => 0 ≤ p.2 ∧ p.2 ^ 2 = ‖p.1‖ ^ 2) _).up.aux_decl_314 fun _ _ =>
    ⟨fun e => ⟨(norm_nonneg _).trans e.ge, congrArg (· ^ 2) e⟩, fun h => (sq_eq_sq₀ h.1 (norm_nonneg _)).1 h.2⟩⟩⟩
instance aux_sym_4950.aux_lem_156 : aux_sym_4950 auxDef_4665 s Real.sqrt 4 :=
  ⟨⟨(inferInstance : aux_sym_7622 auxDef_4665 s (fun _ (p : ℝ × ℝ) => p.2 * p.2 = p.1 ∧ 0 ≤ p.2 ∨ p.1 < 0 ∧ p.2 = 0) _).up.aux_decl_314 fun _ _ =>
    eq_comm.trans Real.sqrt_eq_cases⟩⟩
instance aux_sym_4950.aux_sym_4537 : aux_sym_4950 auxDef_4665 s (fun p : ℝ × ℝ => max p.1 p.2) 4 :=
  ⟨⟨(inferInstance : aux_sym_7622 auxDef_4665 s (fun _ (p : (ℝ × ℝ) × ℝ) => p.1.1 = p.2 ∧ p.1.2 ≤ p.1.1 ∨ p.1.2 = p.2 ∧ p.1.1 ≤ p.1.2) _).up.aux_decl_314 fun _ _ =>
    eq_comm.trans max_eq_iff⟩⟩
instance aux_sym_4950.aux_sym_6281 : aux_sym_4950 auxDef_4665 s (fun p : ℝ × ℝ => min p.1 p.2) 4 :=
  ⟨⟨(inferInstance : aux_sym_7622 auxDef_4665 s (fun _ (p : (ℝ × ℝ) × ℝ) => p.1.1 = p.2 ∧ p.1.1 ≤ p.1.2 ∨ p.1.2 = p.2 ∧ p.1.2 ≤ p.1.1) _).up.aux_decl_314 fun _ _ =>
    eq_comm.trans min_eq_iff⟩⟩
section
variable {α β : Type} [AuxNs165 ℝ α] [AuxNs165 ℝ β] [aux_sym_5171 auxDef_4665 s] {f g : α → ℝ}
instance (priority := 40) aux_sym_7622.aux_sym_3896 [aux_sym_3981 auxDef_4665 s f i] [aux_sym_3981 auxDef_4665 s g j] : aux_sym_7622 auxDef_4665 s (fun _ a => f a ≤ g a) (max i j + 5) :=
  (aux_sym_7622.aux_lem_21103 (S := fun _ x y => x ≤ y) aux_sym_7622.le α f g i j).up
instance (priority := 40) aux_sym_7622.tendstoFilterDef_3 [aux_sym_3981 auxDef_4665 s f i] [aux_sym_3981 auxDef_4665 s g j] : aux_sym_7622 auxDef_4665 s (fun _ a => f a < g a) (max i j + 5) :=
  (aux_sym_7622.aux_lem_21103 (S := fun _ x y => x < y) aux_sym_7622.aux_sym_117 α f g i j).up
instance (priority := 40) aux_sym_7622.h_step_19406 [Fintype σ] [aux_sym_2733 s (Fintype.card σ) k] {f : α → Matrix σ σ ℝ} [aux_sym_3981 auxDef_4665 s f i] :
    aux_sym_7622 auxDef_4665 s (fun _ a => (f a).PosDef) (max i k + 13) := ((aux_sym_7622.aux_decl_266 (f := fun a => a)).aux_decl_138 α f i).up
instance aux_sym_4950.aux_sym_10535 [Fintype σ] [SeminormedAddCommGroup β] [h : aux_sym_4950 auxDef_4665 s (norm : β → ℝ) i] [aux_sym_2733 s (Fintype.card σ) k] :
    aux_sym_4950 auxDef_4665 s (norm : (σ → β) → ℝ) (max i k + 17) :=
  have := aux_sym_2733.aux_sym_73 h.p.g.c
  ⟨⟨(inferInstance : aux_sym_7622 auxDef_4665 s (fun _ (p : (σ → β) × ℝ) => ∀ r : ℝ, p.2 ≤ r ↔ 0 ≤ r ∧ ∀ x, ‖p.1 x‖ ≤ r) _).up.aux_decl_314 fun _ p => by
    have : ∀ r : ℝ, (0 ≤ r ∧ ∀ x, ‖p.1 x‖ ≤ r) ↔ ‖p.1‖ ≤ r := fun r => ⟨fun h => (pi_norm_le_iff_of_nonneg h.1).2 h.2,
      fun h => ⟨(norm_nonneg _).trans h, fun x => (norm_le_pi_norm _ x).trans h⟩⟩
    simp only [this]
    exact ⟨fun e => by simp [e], eq_of_forall_ge_iff⟩⟩⟩
instance aux_sym_4950.aux_sym_331 [SeminormedAddCommGroup β] [aux_sym_9993 ℝ β] [h : aux_sym_4950 auxDef_4665 s (norm : β → ℝ) i] : aux_sym_4950 auxDef_4665 s (fun p : β × β => dist p.1 p.2) (i + 11) :=
  have := aux_sym_2733.aux_sym_73 h.p.g.c
  ⟨(inferInstance : aux_sym_6047 auxDef_4665 s (fun p : β × β => ‖p.1 - p.2‖) _).up.aux_decl_314 fun _ => dist_eq_norm _ _⟩
end
section
variable {α : Type} [AuxNs165 ℂ α] [aux_sym_5171 complexDef_579 s] {f g : α → ℂ} [aux_sym_3981 complexDef_579 s f i]
instance (priority := 40) aux_sym_7622.aux_sym_9985 : aux_sym_7622 complexDef_579 s (fun O a => f a ∈ O.1) (i + 3) := ((aux_sym_7622.aux_sym_208 (f := fun a => a)).aux_decl_138 α f i).up
instance (priority := 40) aux_sym_7622.h_step_9673 : aux_sym_7622 complexDef_579 s (fun O a => O.1.valuation (f a) < 1) (i + 3) := ((aux_sym_7622.h_step_30599 (f := fun a => a)).aux_decl_138 α f i).up
instance (priority := 40) aux_sym_7622.h_step_3864 : aux_sym_7622 complexDef_579 s (fun O a => O.1.valuation (f a) = 1) (i + 3) := ((aux_sym_7622.h_step_36333 (f := fun a => a)).aux_decl_138 α f i).up
variable [aux_sym_3981 complexDef_579 s g j]
instance (priority := 40) aux_sym_7622.h_step_20097 : aux_sym_7622 complexDef_579 s (fun O a => O.1.valuation (f a) ≤ O.1.valuation (g a)) (max i j + 5) :=
  (aux_sym_7622.aux_lem_21103 (T := complexDef_579) (S := fun O x y => O.1.valuation x ≤ O.1.valuation y) aux_sym_7622.aux_lem_474 α f g i j).up
instance (priority := 40) aux_sym_7622.h_step_52162 : aux_sym_7622 complexDef_579 s (fun O a => O.1.valuation (f a) < O.1.valuation (g a)) (max i j + 5) :=
  (aux_sym_7622.aux_lem_21103 (T := complexDef_579) (S := fun O x y => O.1.valuation x < O.1.valuation y) aux_sym_7622.aux_lem_2012 α f g i j).up
end

theorem aux_iff_lem_1563 {a b c d : ℕ} : max a b + c ≤ d ↔ a + c ≤ d ∧ b + c ≤ d := by omega
theorem aux_sym_360.up' {f : α → β} (h : aux_sym_360 K s f i) (l : i ≤ j := by
    simp only [Nat.add_assoc, aux_iff_lem_1563, Nat.max_le, Nat.reduceAdd, and_self]; (repeat' apply And.intro) <;> omega) : aux_sym_360 K s f j := h.up l
theorem aux_sym_6047.up' {f : α → β} (h : aux_sym_6047 T s f i) (l : i ≤ j := by
    simp only [Nat.add_assoc, aux_iff_lem_1563, Nat.max_le, Nat.reduceAdd, and_self]; (repeat' apply And.intro) <;> omega) : aux_sym_6047 T s f j := h.up l
theorem aux_sym_7622.up' {S : T.W → α → Prop} (h : aux_sym_7622 T s S i) (l : i ≤ j := by
    simp only [Nat.add_assoc, aux_iff_lem_1563, Nat.max_le, Nat.reduceAdd, and_self]; (repeat' apply And.intro) <;> omega) : aux_sym_7622 T s S j := h.up l

set_option synthInstance.maxHeartbeats 200000
example [aux_sym_2733 s n j] [aux_sym_5171 auxDef_4665 s] : aux_sym_6047 auxDef_4665 s (fun p : Matrix (Fin n) (Fin n) ℂ × (Fin n → ℂ) =>
    Complex.I • ((p.1 * p.1 + (1 - p.1) * (1 - p.1))⁻¹ *ᵥ (p.1 *ᵥ p.2))) (max i j + 40) := aux_sym_6047.up' inferInstance
example [aux_sym_2733 s n 0] [aux_sym_5171 auxDef_4665 s] : aux_sym_6662 (s.aux_sym_326 99) fun b : ℝ => ∀ (g : Matrix (Fin n) (Fin n) ℝ) (y : Fin n → ℝ), IsUnit g.det →
    ∀ i j, |g⁻¹ i j| ≤ b * (1 + ‖g *ᵥ y‖) ^ 3 ∧ √(∑ l, 1 / y l) < max b (dist y (g⁻¹ *ᵥ y)) := aux_lem_13881 s 99
example [aux_sym_2733 s n 0] [aux_sym_5171 complexDef_579 s] : aux_sym_5796 (s.aux_sym_326 99) fun O (g : Matrix (Fin n) (Fin n) ℂ) => ∀ i j, g⁻¹ i j / g.det ∈ O := aux_sym_1620 s 99

end aux_sym_4729.K
