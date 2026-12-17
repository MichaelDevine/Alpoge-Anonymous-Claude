import Proofs.Matrix.MatrixComplexNorm30

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.K
open Finset AuxNs924 Matrix P
variable {s : Sc} {i j k n : ℕ} {K α β γ : Type} [Field K] [AuxNs165 K α] [AuxNs165 K β] [AuxNs165 K γ] {T : aux_sym_4578 K}

class aux_sym_7622 {K : Type} [Field K] (T : aux_sym_4578 K) (s : Sc) {α : Type} [AuxNs165 K α] (S : T.W → α → Prop) (j : outParam ℕ) : Prop where
  c : aux_decl_368 K α ≤ s.aux_sym_326 j
  h : auxDef_1846 T (s.aux_sym_326 j) S
class aux_sym_5171 {K : Type} [Field K] (T : aux_sym_4578 K) (s : Sc) : Prop where
  h : aux_sym_7508 K fun α β _ _ R => ∀ w (a : α) w' a', Eqv T (s.F R) w a w' a' → ∀ b : β, ∃ b', Eqv T R w (a, b) w' (a', b')
theorem aux_sym_1728.aux_sym_10768 (h : aux_sym_1728 T) {R : ℕ} (b : aux_sym_6058 R) : aux_sym_5171 T (aux_sym_10768 b) := ⟨h⟩
theorem aux_sym_1728.aux_sym_6872 (h : aux_sym_1728 T) {F : ℕ → ℕ} (g : AuxStruct114 F) {R : ℕ} (b : aux_sym_6058 R) : aux_sym_5171 T (aux_sym_6872 g b) :=
  ⟨fun α β _ _ R b n n' w a w' a' e => h α β R b n n' w a w' a' (aux_sym_3812 e ((aux_le_lem_2368 8 _).trans (g.le R)))⟩
variable (T) in
class aux_sym_5919 : Prop where h : ∀ w x, x = 0 ↔ T.r w x 0 ∧ T.r w 0 x
instance : aux_sym_5919 auxDef_12410 := ⟨fun _ _ => ⟨fun h => ⟨h, h.symm⟩, And.left⟩⟩
instance : aux_sym_5919 auxDef_4665 := ⟨fun _ _ => le_antisymm_iff⟩
instance : aux_sym_5919 complexDef_579 := ⟨fun _ _ => by simp [complexDef_579]⟩
theorem aux_sym_10488 (s : Sc) (n : ℕ) {S : T.W → α → Prop} {j : ℕ} [h : aux_sym_7622 T s S j] (l : j ≤ n := by first | decide | omega) : auxDef_1846 T (s.aux_sym_326 n) S :=
  aux_lem_13039 h.h (s.up l)
theorem aux_sym_3308 (s : Sc) (n : ℕ) {α : Type} [AuxNs165 ℂ α] {S : ValuationSubring ℂ → α → Prop} {j : ℕ} [aux_sym_7622 complexDef_579 s (fun O a => S O.1 a) j]
    (l : j ≤ n := by first | decide | omega) : aux_sym_5796 (s.aux_sym_326 n) S := aux_sym_10488 s n l
namespace aux_sym_7622
variable {S S' : T.W → α → Prop}
theorem up (h : aux_sym_7622 T s S i) (l : i ≤ j := by omega) : aux_sym_7622 T s S j := ⟨h.c.trans (s.up l), aux_lem_13039 h.h (s.up l)⟩
theorem aux_decl_157 [aux_sym_2733 s (aux_decl_368 K α) i] {R : ℕ} (h : auxDef_1846 T R S) [aux_sym_2733 s R j] : aux_sym_7622 T s S (max i j) := ⟨aux_sym_5 s _ _, aux_lem_13039 h (aux_sym_5 s _ _)⟩
theorem aux_decl_314 (h : aux_sym_7622 T s S i) (e : ∀ w a, S' w a ↔ S w a) : aux_sym_7622 T s S' i := ⟨h.c, fun _ _ _ _ q k => (e _ _).2 (h.h _ _ _ _ q ((e _ _).1 k))⟩
theorem comp {S : T.W → β → Prop} (h : aux_sym_7622 T s S i) (α : Type) [AuxNs165 K α] (f : α → β) (j : ℕ) [h' : aux_sym_3623 K s f j] :
    aux_sym_7622 T s (fun w a => S w (f a)) (max i j + 1) :=
  ⟨h'.p.up.c, aux_lem_13039 (aux_lem_12417 h'.p.up.c h.up.c (aux_sym_105 (s.aux_sym_8675 _)) h'.p.up.h h.up.h) (s.aux_sym_212 _ 28)⟩
theorem comp₂ {S : T.W → β → γ → Prop} (h : aux_sym_7622 T s (fun w (p : β × γ) => S w p.1 p.2) i) (α : Type) [AuxNs165 K α] (f : α → β) (g : α → γ)
    (j k : ℕ) [aux_sym_3623 K s f j] [aux_sym_3623 K s g k] : aux_sym_7622 T s (fun w a => S w (f a) (g a)) (max i (max j k) + 1) :=
  h.comp α (fun a => (f a, g a)) _ (h' := .mk')
instance (priority := 50) h_step_20909 {ι : Sort*} {S : T.W → α → ι → Prop} [aux_sym_2733 s (aux_decl_368 K α) i] [h : ∀ x, aux_sym_7622 T s (fun w a => S w a x) j] :
    aux_sym_7622 T s (fun w a => ∀ x, S w a x) (max i j) := ⟨aux_sym_5 s _ _, fun _ _ _ _ e k x => (h x).up.h _ _ _ _ e (k x)⟩
instance (priority := 50) h_step_23973 {ι : Sort*} {S : T.W → α → ι → Prop} [aux_sym_2733 s (aux_decl_368 K α) i] [h : ∀ x, aux_sym_7622 T s (fun w a => S w a x) j] :
    aux_sym_7622 T s (fun w a => Exists (S w a)) (max i j) := ⟨aux_sym_5 s _ _, fun _ _ _ _ e => .imp fun x => (h x).up.h _ _ _ _ e⟩
instance (priority := 2000) const {p : Prop} [h : aux_sym_2733 s (aux_decl_368 K α) i] : aux_sym_7622 T s (fun _ (_ : α) => p) i := ⟨h.le, fun _ _ _ _ _ => id⟩
section
variable [h : aux_sym_7622 T s S i] [h' : aux_sym_7622 T s S' j]
instance aux_decl_400 : aux_sym_7622 T s (fun w a => S w a ∧ S' w a) (max i j) := ⟨h.up.c, fun _ _ _ _ e => .imp (h.up.h _ _ _ _ e) (h'.up.h _ _ _ _ e)⟩
instance aux_lem_284 : aux_sym_7622 T s (fun w a => S w a ∨ S' w a) (max i j) := ⟨h.up.c, fun _ _ _ _ e => .imp (h.up.h _ _ _ _ e) (h'.up.h _ _ _ _ e)⟩
instance aux_lem_508 : aux_sym_7622 T s (fun w a => S w a → S' w a) (max i j) :=
  ⟨h.up.c, fun _ _ _ _ e k u => h'.up.h _ _ _ _ e (k (h.up.h _ _ _ _ (aux_lem_7241 e) u))⟩
instance iff : aux_sym_7622 T s (fun w a => S w a ↔ S' w a) (max i j) := (aux_decl_400 (h := aux_lem_508) (h' := aux_lem_508)).up.aux_decl_314 fun _ _ => iff_def
omit h' in
instance (priority := 1100) aux_decl_246 : aux_sym_7622 T s (fun w a => ¬S w a) i := ⟨h.c, fun _ _ _ _ e k u => k (h.h _ _ _ _ (aux_lem_7241 e) u)⟩
end
instance aux_decl_321 {f : α → γ} {p : T.W → α → γ → Prop} [h : aux_sym_7622 T s (fun w a => p w a (f a)) i] : aux_sym_7622 T s (fun w a => f a ∈ {x | p w a x}) i := h
section
variable [b : aux_sym_5171 T s] {S : T.W → α → β → Prop} [h : aux_sym_7622 T s (fun w (p : α × β) => S w p.1 p.2) i]
instance (priority := 100) ex : aux_sym_7622 T s (fun w a => Exists (S w a)) (i + 1) :=
  have c : aux_decl_368 K α + aux_decl_368 K β ≤ s.aux_sym_326 i := Fintype.card_sum.ge.trans h.c
  ⟨(le_of_add_le_left c).trans s.up, fun w a w' a' e ⟨x, k⟩ => (b.h α β _ (s.aux_sym_8675 i) (le_of_add_le_left c) (le_of_add_le_right c) w a w' a'
    (s.aux_decl_289 i ▸ e) x).imp fun _ q => h.h _ _ _ _ q k⟩
instance (priority := 100) all : aux_sym_7622 T s (fun w a => ∀ x, S w a x) (i + 1) :=
  (aux_decl_246 (h := ex (S := fun w a x => ¬S w a x) (h := aux_decl_246))).aux_decl_314 fun _ _ => not_exists_not.symm
end
theorem rel {f g : α → K} [h : aux_sym_360 K s f i] [h' : aux_sym_360 K s g j] : aux_sym_7622 T s (fun w a => T.r w (f a) (g a)) (max i j) :=
  ⟨h.up.c, P.rel h.up.h h'.up.h⟩
instance eq [t : aux_sym_5919 T] {f g : α → β} [h : aux_sym_3623 K s f i] [h' : aux_sym_3623 K s g j] : aux_sym_7622 T s (fun _ a => f a = g a) (max i j + 2) :=
  have h := h.p; have h' := h'.p
  have : aux_sym_2733 s (aux_decl_368 K α) i := ⟨h.c⟩
  (h_step_20909 (h := fun x =>
    have : aux_sym_360 K s (fun a => AuxNs165.e (K := K) (f a) x - AuxNs165.e (K := K) (g a) x) _ := .aux_sym_60 (h := ⟨h.c, co h.h x⟩) (h' := ⟨h'.c, co h'.h x⟩)
    aux_decl_400 (h := rel (h := this) (g := fun _ => 0)) (h' := rel (h' := this) (f := fun _ => 0)))).up.aux_decl_314 fun w _ =>
      (AuxNs165.e (K := K)).injective.eq_iff.symm.trans (funext_iff.trans (forall_congr' fun _ => sub_eq_zero.symm.trans (t.h w _)))
section
variable {α : Type} [AuxNs165 ℝ α] {f g : α → ℝ} [h : aux_sym_360 ℝ s f i] [aux_sym_360 ℝ s g j]
instance le : aux_sym_7622 auxDef_4665 s (fun _ a => f a ≤ g a) (max i j) := rel (T := auxDef_4665)
instance aux_sym_117 : aux_sym_7622 auxDef_4665 s (fun _ a => f a < g a) (max j i) := (aux_decl_246 (h := le)).aux_decl_314 fun _ _ => lt_iff_not_ge
instance (priority := 1100) aux_lem_90 : aux_sym_7622 auxDef_4665 s (fun _ a => |f a| ≤ g a) (max i j + 1) := aux_decl_400.up.aux_decl_314 fun _ _ => abs_le
instance (priority := 1100) aux_sym_2804 {f : α → ℂ} [h : aux_sym_360 ℝ s f i] : aux_sym_7622 auxDef_4665 s (fun _ a => ‖f a‖ ≤ g a) (max i j + 2) :=
  have : aux_sym_2733 s (aux_decl_368 ℝ α) i := ⟨h.c⟩
  (inferInstance : aux_sym_7622 auxDef_4665 s (fun _ a => 0 ≤ g a ∧ ‖f a‖ ^ 2 ≤ g a * g a) _).up.aux_decl_314 fun _ a =>
    ⟨fun k => ⟨(norm_nonneg _).trans k, by nlinarith [norm_nonneg (f a)]⟩, fun k => by nlinarith [norm_nonneg (f a), k.1, k.2]⟩
instance aux_decl_266 [aux_sym_5171 auxDef_4665 s] {σ : Type} [Fintype σ] [aux_sym_2733 s (Fintype.card σ) k] {f : α → Matrix σ σ ℝ} [h : aux_sym_360 ℝ s f i] :
    aux_sym_7622 auxDef_4665 s (fun _ a => (f a).PosDef) (max i k + 9) :=
  have : aux_sym_2733 s (aux_decl_368 ℝ α) i := ⟨h.c⟩
  have := h.comp
  (inferInstance : aux_sym_7622 auxDef_4665 s (fun _ a => (f a)ᵀ = f a ∧ ∀ x, x ≠ 0 → 0 < x ⬝ᵥ f a *ᵥ x) _).up.aux_decl_314 fun _ _ => posDef_iff_dotProduct_mulVec
omit h [aux_sym_360 ℝ s g j]
theorem aux_decl_24 [AuxNs165 ℂ α] [aux_sym_10572 α] {S : α → Prop} (h : aux_sym_7622 auxDef_12410 s (fun _ => S) i) [aux_sym_2733 s (aux_decl_368 ℝ α) j] : aux_sym_7622 auxDef_4665 s (fun _ => S) (max i j + 1) :=
  ⟨aux_sym_5 s _ _, aux_lem_13039 (aux_lem_14182 (s.aux_sym_8675 _) h.up.c (aux_sym_5 s _ _) h.up.h) (s.aux_sym_212 _ 48)⟩
end
variable {α : Type} [AuxNs165 ℂ α] {f g : α → ℂ}
theorem aux_sym_3836 {S : α → Prop} (h : aux_sym_7622 auxDef_12410 s (fun _ => S) i) : aux_sym_7622 complexDef_579 s (fun _ => S) (i + 1) :=
  ⟨h.up.c, aux_lem_13039 (of_complex_lem_552 (s.aux_sym_8675 _) h.c h.h) (s.aux_sym_212 _ 12)⟩
variable [h : aux_sym_360 ℂ s f i]
section
variable [aux_sym_360 ℂ s g j]
instance aux_lem_474 : aux_sym_7622 complexDef_579 s (fun O a => O.1.valuation (f a) ≤ O.1.valuation (g a)) (max i j) := rel (T := complexDef_579)
instance aux_lem_2012 : aux_sym_7622 complexDef_579 s (fun O a => O.1.valuation (f a) < O.1.valuation (g a)) (max j i) := (aux_decl_246 (h := aux_lem_474)).aux_decl_314 fun _ _ => lt_iff_not_ge
instance aux_lem_8938 : aux_sym_7622 complexDef_579 s (fun O a => O.1.valuation (f a) = O.1.valuation (g a)) (max i j) :=
  (aux_decl_400 (h := aux_lem_474) (h' := aux_lem_474)).up.aux_decl_314 fun _ _ => le_antisymm_iff
end
include h in
theorem aux_sym_62 : aux_sym_360 ℂ s (fun _ : α => (1 : ℂ)) (max i 1) := have : aux_sym_2733 s (aux_decl_368 ℂ α) i := ⟨h.c⟩; .const
instance h_step_30329 : aux_sym_7622 complexDef_579 s (fun O a => O.1.valuation (f a) ≤ 1) (i + 1) :=
  have := aux_sym_62 (h := h); (aux_lem_474 (f := f) (g := fun _ => 1)).up.aux_decl_314 fun _ _ => by rw [map_one]
instance h_step_30599 : aux_sym_7622 complexDef_579 s (fun O a => O.1.valuation (f a) < 1) (i + 1) :=
  have := aux_sym_62 (h := h); (aux_lem_2012 (f := f) (g := fun _ => 1)).up.aux_decl_314 fun _ _ => by rw [map_one]
instance h_step_36333 : aux_sym_7622 complexDef_579 s (fun O a => O.1.valuation (f a) = 1) (i + 1) :=
  have := aux_sym_62 (h := h); (aux_lem_8938 (f := f) (g := fun _ => 1)).up.aux_decl_314 fun _ _ => by rw [map_one]
instance aux_sym_208 : aux_sym_7622 complexDef_579 s (fun O a => f a ∈ O.1) (i + 1) := h_step_30329.aux_decl_314 fun O _ => (O.1.valuation_le_one_iff _).symm
end aux_sym_7622
theorem aux_decl_215 (c : aux_decl_368 K (α × Unit) ≤ s.aux_sym_326 j) : aux_sym_3623 K s (fun a : α => (a, ())) j :=
  ⟨le_of_add_le_left (Fintype.card_sum.ge.trans c), Sum.rec (aux_lem_13574 (aux_sym_105 (s.aux_sym_8675 j))) (·.elim)⟩
theorem aux_sym_671 (s : Sc) (n : ℕ) {f : α → β} {j : ℕ} [h : aux_sym_3623 K s (fun p : α × Unit => f p.1) j] (l : j < n := by first | decide | omega) :
    aux_sym_7951 K (s.aux_sym_326 n) f := (h.p.comp α _ _ (h' := aux_decl_215 h.p.c)).up.h
theorem aux_lem_13881 (s : Sc) (n : ℕ) {S : T.W → α → Prop} {j : ℕ} [h : aux_sym_7622 T s (fun w (p : α × Unit) => S w p.1) j]
    (l : j < n := by first | decide | omega) : auxDef_1846 T (s.aux_sym_326 n) S := (h.comp α _ _ (h' := aux_decl_215 h.c)).up.h
theorem aux_sym_1620 (s : Sc) (n : ℕ) {α : Type} [AuxNs165 ℂ α] {S : ValuationSubring ℂ → α → Prop} {j : ℕ}
    [aux_sym_7622 complexDef_579 s (fun O (p : α × Unit) => S O.1 p.1) j] (l : j < n := by first | decide | omega) : aux_sym_5796 (s.aux_sym_326 n) S := aux_lem_13881 s n l

section
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
variable {R n : ℕ} (b : aux_sym_6058 R) (l : n ≤ R)
example (aux_sym_3597 : auxDef_8317) (c : Fin n → Matrix (Fin n) (Fin n) ℤ) (h : ∀ i j k, (c i j k).natAbs ≤ R) :
    aux_sym_5796 (A 30 R) fun O (x : Fin n → ℂ) => ∀ g : Matrix (Fin n) (Fin n) ℂ, (∀ i j, g i j ∈ O) → g.det ≠ 0 → ∃ t : ℂ, O.valuation t < 1 ∧
      g *ᵥ x = t • x + ∑ i, x i • (fun j => (c i j j : ℂ)) ∧ ¬(g * g - 1).trace = 2 := by
  have := aux_sym_3597.aux_sym_10768 b
  have : aux_sym_2733 (aux_sym_10768 b) n 0 := ⟨l⟩
  have : ∀ i j k, aux_sym_2733 (aux_sym_10768 b) (c i j k).natAbs 0 := fun i j k => ⟨h i j k⟩
  exact aux_sym_3308 (aux_sym_10768 b) 30
example (aux_sym_3597 : auxDef_5810) (S : (Fin n → ℂ) → Prop) (h : aux_sym_7604 R S) : aux_sym_6662 (A 30 R) fun p : ℝ × (Fin n → ℂ) =>
    ∀ ε : ℝ, 0 < ε → ∃ y, S (fun j => y j + 1) ∧ (p.1, y) ≠ p ∧ ∀ i, ‖y i - p.2 i‖ ≤ ε ∧ (y i * star (y i)).re < p.1 ^ 3 := by
  have := aux_sym_3597.aux_sym_10768 b
  have : aux_sym_2733 (aux_sym_10768 b) n 0 := ⟨l⟩
  have := (aux_sym_7622.aux_decl_157 (s := aux_sym_10768 b) h).aux_decl_24.comp
  exact aux_sym_10488 (aux_sym_10768 b) 30
example [aux_sym_2733 s n 0] [aux_sym_5171 auxDef_4665 s] (M : Matrix (Fin n) (Fin n) ℝ) [aux_sym_8737 ℝ s M 1] :
    aux_sym_6662 (s.aux_sym_326 30) fun x : Matrix (Fin n) (Fin n) ℝ => (-(M * (1 + (2 : ℝ) • x ^ 2))).PosDef ∧ x ^ 3 = -x := aux_lem_13881 s 30
end

end aux_sym_4729.K
