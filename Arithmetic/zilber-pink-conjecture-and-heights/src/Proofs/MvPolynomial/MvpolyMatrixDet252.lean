import Proofs.Matrix.MatrixComplexFinset9

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.K
open Finset AuxNs924 Matrix P
variable {s : Sc} {i j k l n : ℕ} {K α β γ δ σ τ υ ι E : Type} [Field K] [AuxNs165 K α] [AuxNs165 K β] [AuxNs165 K γ] [AuxNs165 K δ] [AuxNs165 K E]

theorem aux_sym_68 (s : Sc) (n : ℕ) {f : α → β} {j : ℕ} [h : aux_sym_3623 K s f j] (l : j ≤ n := by first | decide | omega) : aux_sym_7951 K (s.aux_sym_326 n) f :=
  mono h.p.h (s.up l)
theorem aux_sym_13 (s : Sc) (n : ℕ) {b : β} {j : ℕ} [h : aux_sym_3623 K s (fun _ : Unit => b) j] (l : j ≤ n := by first | decide | omega) :
    auxDef_6426 K (s.aux_sym_326 n) b := fun x =>
  let ⟨P, p, e⟩ := aux_sym_68 s n (h := h) l x
  (congrArg _ ((e ()).trans ((congrArg _ (MvPolynomial.eq_C_of_isEmpty (σ := Empty) P)).trans (MvPolynomial.eval_C _)))).mpr (p.2 0)
instance aux_sym_3623.aux_decl_157 {f : α → β} [h : aux_sym_360 K s f i] : aux_sym_3623 K s f i := ⟨h⟩
namespace aux_sym_360
theorem up {f : α → β} (h : aux_sym_360 K s f i) (l : i ≤ j := by omega) : aux_sym_360 K s f j := ⟨h.c.trans (s.up l), mono h.h (s.up l)⟩
theorem aux_decl_157 {f : α → β} [aux_sym_2733 s (aux_decl_368 K α) i] {R : ℕ} (h : aux_sym_7951 K R f) [aux_sym_2733 s R j] : aux_sym_360 K s f (max i j) := ⟨aux_sym_5 s _ _, mono h (aux_sym_5 s _ _)⟩
theorem aux_sym_8270 {f : α → β} (c : aux_decl_368 K α ≤ s.aux_sym_326 i) (h : aux_sym_7951 K (aux_sym_9569^[k] (s.aux_sym_326 i)) f) (l : k ≤ 99 := by omega) : aux_sym_360 K s f (i + 1) :=
  ⟨c.trans s.up, mono h (s.aux_sym_212 i k l)⟩
theorem aux_decl_314 {f g : α → β} (h : aux_sym_360 K s f i) (e : ∀ a, g a = f a) : aux_sym_360 K s g i := funext e ▸ h
theorem comp {g : β → γ} (h : aux_sym_360 K s g i) (α : Type) [AuxNs165 K α] (f : α → β) (j : ℕ) [h' : aux_sym_3623 K s f j] :
    aux_sym_360 K s (fun a => g (f a)) (max i j + 1) := aux_sym_8270 h'.p.up.c (P.comp h'.p.up.c h.up.c (aux_sym_105 (s.aux_sym_8675 _)) h'.p.up.h h.up.h)
section
variable [Fintype σ] [Fintype τ]
local instance (priority := 20) aux_decl_151 {f : α → σ → β} [aux_sym_2733 s (aux_decl_368 K α) i] [h : ∀ x, aux_sym_360 K s (fun a => f a x) j] : aux_sym_360 K s f (max i j) :=
  ⟨aux_sym_5 s _ _, fun y => (h y.1).up.h y.2⟩
instance (priority := 30) aux_sym_387 {f : α → σ → β} {x : σ} [h : aux_sym_360 K s f i] : aux_sym_360 K s (fun a => f a x) i := ⟨h.c, fun y => h.h (x, y)⟩
instance (priority := 30) row {f : α → Matrix σ τ β} {x : σ} [h : aux_sym_360 K s f i] : aux_sym_360 K s (fun a => (f a x : τ → β)) i :=
  ⟨h.c, fun y => h.h (x, y)⟩
theorem aux_sym_6188 {f : α → Matrix σ τ β} (h : aux_sym_360 K s f i) (x y) : aux_sym_360 K s (fun a => f a x y) i := ⟨h.c, fun z => h.h (x, y, z)⟩
theorem aux_decl_68 {f : α → Matrix σ τ β} (c : aux_decl_368 K α ≤ s.aux_sym_326 i) (h : ∀ x y, aux_sym_360 K s (fun a => f a x y) i) : aux_sym_360 K s f i :=
  ⟨c, fun y => (h y.1 y.2.1).h y.2.2⟩
local instance of' {f : α → σ → τ → β} [h : aux_sym_360 K s f i] : aux_sym_360 K s (fun a => Matrix.of (f a)) i := ⟨h.c, h.h⟩
instance aux_sym_79 {f : α → Matrix σ τ β} [h : aux_sym_360 K s f i] : aux_sym_360 K s (fun a => (f a)ᵀ) i := aux_decl_68 h.c fun x y => h.aux_sym_6188 y x
instance h_step_42679 {σ' τ' : Type} [Fintype σ'] [Fintype τ'] {f : α → Matrix σ τ β} {p : σ' → σ} {q : τ' → τ} [h : aux_sym_360 K s f i] :
    aux_sym_360 K s (fun a => (f a).submatrix p q) i := aux_decl_68 h.c fun x y => h.aux_sym_6188 (p x) (q y)
local instance aux_sym_158 {f : α → σ → β} {p : τ → σ} [h : aux_sym_360 K s f i] : aux_sym_360 K s (fun a => f a ∘ p) i := ⟨h.c, fun y => h.h (p y.1, y.2)⟩
local instance elim {_ : Fintype (σ ⊕ τ)} {f : α → σ → β} {g : α → τ → β} [h : aux_sym_360 K s f i] [h' : aux_sym_360 K s g j] :
    aux_sym_360 K s (fun a => Sum.elim (f a) (g a)) (max i j) :=
  ⟨h.up.c, fun | (.inl x, y) => h.up.h (x, y) | (.inr x, y) => h'.up.h (x, y)⟩
instance aux_decl_78 {f : α → Matrix σ τ β} {g : β → γ} [h' : aux_sym_360 K s g j] [h : aux_sym_360 K s f i] : aux_sym_360 K s (fun a => (f a).map g) (max j i + 1) :=
  aux_decl_68 h.up.c fun x y => h'.comp α (fun a => f a x y) i
end
instance aux_decl_90 {f : α → β × γ} [h : aux_sym_360 K s f i] : aux_sym_360 K s (fun a => (f a).1) i := ⟨h.c, fun y => h.h (.inl y)⟩
instance snd {f : α → β × γ} [h : aux_sym_360 K s f i] : aux_sym_360 K s (fun a => (f a).2) i := ⟨h.c, fun y => h.h (.inr y)⟩
local instance mk' {f : α → β} {g : α → γ} [h : aux_sym_360 K s f i] [h' : aux_sym_360 K s g j] : aux_sym_360 K s (fun a => (f a, g a)) (max i j) :=
  ⟨h.up.c, Sum.rec h.up.h h'.up.h⟩
local instance aux_lem_591 {p : Prop} {_ : Decidable p} {f g : α → β} [h : aux_sym_360 K s f i] [h' : aux_sym_360 K s g j] :
    aux_sym_360 K s (fun a => if p then f a else g a) (max i j) := by split_ifs; exacts [h.up, h'.up]
instance (priority := 2000) id' [h : aux_sym_2733 s (aux_decl_368 K α) i] : aux_sym_360 K s (fun a : α => a) i := ⟨h.le, aux_lem_13574 (aux_sym_105 (s.aux_sym_8675 i))⟩
instance h_step_21993 [h : aux_sym_2733 s (aux_decl_368 K α) i] : aux_sym_360 K s (id : α → α) i := id'
instance h_step_45401 [h : aux_sym_2733 s (aux_decl_368 K (α × β)) i] : aux_sym_360 K s (Prod.fst : α × β → α) i := aux_decl_90 (h := id')
instance h_step_34040 [h : aux_sym_2733 s (aux_decl_368 K (α × β)) i] : aux_sym_360 K s (Prod.snd : α × β → β) i := snd (h := id')
instance (priority := 2000) const {b : β} [h : aux_sym_8737 K s b j] [aux_sym_2733 s (aux_decl_368 K α) i] : aux_sym_360 K s (fun _ : α => b) (max i j) := ⟨aux_sym_5 s _ _, aux_sym_2745 h.up⟩
theorem comp₂ {g : β → γ → δ} (h : aux_sym_360 K s (fun p : β × γ => g p.1 p.2) i) (α : Type) [AuxNs165 K α] (f : α → β) (f' : α → γ) (j k : ℕ)
    [u : aux_sym_3623 K s f j] [v : aux_sym_3623 K s f' k] : aux_sym_360 K s (fun a => g (f a) (f' a)) (max i (max j k) + 1) :=
  h.comp α (fun a => (f a, f' a)) _ (h' := ⟨mk' (h := u.p) (h' := v.p)⟩)
section
variable [AddCommGroup β] [v : aux_sym_9993 K β] {f g : α → β}
theorem sum' {t : Finset ι} {f : ι → α → β} (c : aux_decl_368 K α ≤ s.aux_sym_326 i) (u : t.card ≤ s.aux_sym_326 i) (h : ∀ x ∈ t, aux_sym_360 K s (f x) i) :
    aux_sym_360 K s (fun a => ∑ x ∈ t, f x a) (i + 1) := aux_sym_8270 c (aux_lem_26712 fun y => by
  simpa only [← Finset.sum_apply, ← fun a => show AuxNs165.e _ = ∑ x ∈ t, AuxNs165.e (f x a) from map_sum (AddMonoidHom.mk' _ v.add) _ t] using
    P.aux_sym_39 u fun x m => co (h x m).h y)
local instance aux_sym_39 {t : Finset ι} {f : α → ι → β} [aux_sym_2733 s (aux_decl_368 K α) i] [aux_sym_2733 s t.card k] [h : ∀ x, aux_sym_360 K s (fun a => f a x) j] :
    aux_sym_360 K s (fun a => t.sum (f a)) (max i (max k j) + 1) := sum' (aux_sym_5 s _ _) (aux_sym_5 s _ _) fun x _ => (h x).up
variable [h : aux_sym_360 K s f i] [h' : aux_sym_360 K s g j]
local instance add : aux_sym_360 K s (fun a => f a + g a) (max i j + 1) := (sum' (t := univ) (f := fun b a => cond b (f a) (g a)) h.up.c (aux_sym_105 (s.aux_sym_8675 _) (k := 2))
  fun | true, _ => h.up | false, _ => h'.up).aux_decl_314 fun _ => by simp
omit h' in
local instance aux_sym_191 : aux_sym_360 K s (fun a => -f a) (i + 1) := aux_sym_8270 (k := 8) h.c (aux_lem_26712 fun y => (congrArg _ (funext fun a => (congrFun (map_neg (AddMonoidHom.mk' _ v.add) _) y).trans
  (by simp))).mpr (P.aux_decl_100 (t := univ) (f := fun b a => cond b (AuxNs165.e (K := K) (f a) y) ((-1 : ℤ) : K)) h.c (aux_sym_105 (s.aux_sym_8675 i) (k := 2))
    fun | true, _ => co h.h y | false, _ => aux_sym_2745 fun _ => aux_lem_17504 (by simpa using aux_sym_105 (s.aux_sym_8675 i) (k := 1)) (aux_sym_105 (s.aux_sym_8675 i))))
local instance aux_sym_60 : aux_sym_360 K s (fun a => f a - g a) (max i (j + 1) + 1) := (add (g := fun a => -g a)).aux_decl_314 fun _ => sub_eq_add_neg _ _
end
variable [CommRing E] [r : aux_sym_7723 K E]
theorem aux_sym_5300 {t : Finset ι} {f : ι → α → E} (c : aux_decl_368 K α ≤ s.aux_sym_326 i) (u : t.card ≤ s.aux_sym_326 i) (h : ∀ x ∈ t, aux_sym_360 K s (f x) i) :
    aux_sym_360 K s (fun a => ∏ x ∈ t, f x a) (i + 1) := aux_sym_8270 c (r.prod (s.aux_sym_8675 i) c u fun x m => (h x m).h)
instance aux_decl_100 {t : Finset ι} {f : α → ι → E} [aux_sym_2733 s (aux_decl_368 K α) i] [aux_sym_2733 s t.card k] [h : ∀ x, aux_sym_360 K s (fun a => f a x) j] :
    aux_sym_360 K s (fun a => t.prod (f a)) (max i (max k j) + 1) := aux_sym_5300 (aux_sym_5 s _ _) (aux_sym_5 s _ _) fun x _ => (h x).up
instance mul {f g : α → E} [h : aux_sym_360 K s f i] [h' : aux_sym_360 K s g j] : aux_sym_360 K s (fun a => f a * g a) (max i j + 1) :=
  (aux_sym_5300 (t := univ) (f := fun b a => cond b (f a) (g a)) h.up.c (aux_sym_105 (s.aux_sym_8675 _) (k := 2)) fun | true, _ => h.up | false, _ => h'.up).aux_decl_314
    fun _ => by simp
instance pow {f : α → E} [h : aux_sym_360 K s f i] [aux_sym_2733 s n j] : aux_sym_360 K s (fun a => f a ^ n) (max i j + 1) :=
  (aux_sym_5300 (t := range n) (f := fun _ => f) h.up.c (aux_sym_5 s _ _) fun _ _ => h.up).aux_decl_314 fun _ => by simp
instance aux_decl_448 {E : Type} [AuxNs165 K E] [Field E] [aux_sym_7723 K E] {f : α → E} {c : E} [aux_sym_8737 K s c j] [h : aux_sym_360 K s f i] :
    aux_sym_360 K s (fun a => f a / c) (max i (max i (j + 1)) + 1) :=
  have : aux_sym_2733 s (aux_decl_368 K α) i := ⟨h.c⟩
  mul.aux_decl_314 fun _ => div_eq_mul_inv _ _
section
variable [Fintype σ] [Fintype τ] [Fintype υ] [aux_sym_2733 s (Fintype.card τ) k]
local instance aux_decl_262 {f g : α → τ → E} [h : aux_sym_360 K s f i] [aux_sym_360 K s g j] : aux_sym_360 K s (fun a => f a ⬝ᵥ g a) (max k (max i j + 1) + 1) :=
  sum' h.up.c (aux_sym_5 s (Fintype.card τ) _) fun _ _ => mul.up
local instance aux_sym_192 {f : α → Matrix σ τ E} {g : α → τ → E} [h : aux_sym_360 K s f i] [aux_sym_360 K s g j] :
    aux_sym_360 K s (fun a => f a *ᵥ g a) (max k (max i j + 1) + 1) := ⟨h.up.c, fun y => (aux_decl_262 (h := row (h := h))).h y.2⟩
local instance aux_sym_10539 {f : α → τ → E} {g : α → Matrix τ σ E} [h : aux_sym_360 K s f i] [aux_sym_360 K s g j] :
    aux_sym_360 K s (fun a => f a ᵥ* g a) (max k (max j i + 1) + 1) := aux_sym_192.aux_decl_314 fun _ => (mulVec_transpose _ _).symm
instance aux_decl_370 {f : α → Matrix σ τ E} {g : α → Matrix τ υ E} [h : aux_sym_360 K s f i] [h' : aux_sym_360 K s g j] :
    aux_sym_360 K s (fun a => f a * g a) (max k (max i j + 1) + 1) := aux_decl_68 h.up.c fun x y => aux_decl_262 (f := fun a => f a x) (g := fun a => (g a)ᵀ y)
instance aux_sym_752 {f : α → Matrix τ τ E} [h : aux_sym_360 K s f i] : aux_sym_360 K s (fun a => (f a).trace) (max k i + 1) :=
  sum' h.up.c (aux_sym_5 s (Fintype.card τ) _) fun _ _ => (aux_sym_387 (h := row (h := h))).up
variable [DecidableEq τ]
instance h_step_14589 {f g : α → Matrix τ τ E} [aux_sym_360 K s f i] [aux_sym_360 K s g j] :
    aux_sym_360 K s (fun a => @HMul.hMul _ _ _ instHMul (f a) (g a)) (max k (max i j + 1) + 1) := aux_decl_370
instance aux_sym_273 {f : α → Matrix τ τ E} [aux_sym_360 K s f i] : aux_sym_360 K s (fun a => f a ^ 2) (max k (max i i + 1) + 1) := aux_decl_370.aux_decl_314 fun _ => pow_two _
instance aux_sym_8728 {f : α → Matrix τ τ E} [aux_sym_360 K s f i] : aux_sym_360 K s (fun a => f a ^ 3) (max k (max i (max k (max i i + 1) + 1) + 1) + 1) :=
  aux_decl_370.aux_decl_314 fun _ => pow_three _
instance det {f : α → Matrix τ τ E} [h : aux_sym_360 K s f i] : aux_sym_360 K s (fun a => (f a).det) (max k i + 3) :=
  have : aux_sym_2733 s (aux_decl_368 K α) i := ⟨h.c⟩
  (sum' h.up.c (Fintype.card_perm.trans_le (aux_sym_5 s _ _)) fun p _ =>
    have : aux_sym_2733 s (Equiv.Perm.sign p : ℤ).natAbs 0 := ⟨(Int.units_natAbs _).trans_le (aux_sym_105 s.aux_sym_7269)⟩
    mul.up).aux_decl_314 fun _ => det_apply' _
omit [aux_sym_2733 s (Fintype.card τ) k]
local instance aux_sym_92 {f : α → τ → E} [h : aux_sym_360 K s f i] : aux_sym_360 K s (fun a => diagonal (f a)) i :=
  have : aux_sym_2733 s (aux_decl_368 K α) i := ⟨h.c⟩
  aux_decl_68 h.c fun _ _ => aux_lem_591.up
instance _root_.aux_sym_4729.K.aux_sym_8737.matrix_eq_lem_144 : aux_sym_8737 K s (1 : Matrix τ τ E) 1 := ⟨fun y => by
  change aux_sym_1701 _ (AuxNs165.e (if y.1 = y.2.1 then (1 : E) else 0) y.2.2)
  split_ifs; exacts [aux_sym_8737.aux_sym_62.al _, aux_sym_8737.aux_sym_256.up (by omega) _]⟩
instance _root_.aux_sym_4729.K.aux_sym_8737.aux_sym_10830 {x : τ} : aux_sym_8737 K s (Pi.single x 1 : τ → E) 1 :=
  (funext fun _ => one_eq_pi_single : (1 : Matrix τ τ E) x = Pi.single x 1) ▸ aux_sym_8737.row (h := aux_sym_8737.matrix_eq_lem_144)
end
end aux_sym_360
variable (K E β) in
class AuxNs1704 [SMul E β] : Prop where
  h : ∀ {α : Type} [AuxNs165 K α] {s i} {f : α → E} {g : α → β}, aux_sym_360 K s f i → aux_sym_360 K s g i → aux_sym_360 K s (fun a => f a • g a) (i + 1)
section
variable [SMul E β] [SMul E γ] [u : AuxNs1704 K β E] [v : AuxNs1704 K γ E] [Fintype σ] [Fintype τ]
instance : AuxNs1704 K (σ → β) E := ⟨fun h h' => ⟨h.up.c, fun y => (u.h h (.aux_sym_387 (h := h'))).h y.2⟩⟩
instance : AuxNs1704 K (Matrix σ τ β) E := inferInstanceAs (AuxNs1704 K (σ → τ → β) E)
instance : AuxNs1704 K (β × γ) E := ⟨fun h h' => ⟨h.up.c, Sum.rec (u.h h (.aux_decl_90 (h := h'))).h (v.h h (.snd (h := h'))).h⟩⟩
local instance aux_sym_360.smul {f : α → E} {g : α → β} [h : aux_sym_360 K s f i] [h' : aux_sym_360 K s g j] : aux_sym_360 K s (fun a => f a • g a) (max i j + 1) := u.h h.up h'.up
end
instance [CommRing E] [aux_sym_7723 K E] : AuxNs1704 K E E := ⟨fun h h' => (aux_sym_360.mul (h := h) (h' := h')).up⟩

namespace aux_sym_3623
variable [Fintype σ] [Fintype τ]
instance (priority := 20) aux_decl_151 {f : α → σ → β} [aux_sym_2733 s (aux_decl_368 K α) i] [h : ∀ x, aux_sym_3623 K s (fun a => f a x) j] : aux_sym_3623 K s f (max i j) :=
  ⟨.aux_decl_151 (h := fun x => (h x).p)⟩
instance (priority := 20) mk' {f : α → β} {g : α → γ} [h : aux_sym_3623 K s f i] [h' : aux_sym_3623 K s g j] : aux_sym_3623 K s (fun a => (f a, g a)) (max i j) :=
  ⟨.mk' (h := h.p) (h' := h'.p)⟩
instance of' {f : α → σ → τ → β} [h : aux_sym_3623 K s f i] : aux_sym_360 K s (fun a => Matrix.of (f a)) i := .of' (h := h.p)
instance aux_sym_158 {f : α → σ → β} {p : τ → σ} [h : aux_sym_3623 K s f i] : aux_sym_360 K s (fun a => f a ∘ p) i := .aux_sym_158 (h := h.p)
instance elim {_ : Fintype (σ ⊕ τ)} {f : α → σ → β} {g : α → τ → β} [h : aux_sym_3623 K s f i] [h' : aux_sym_3623 K s g j] :
    aux_sym_360 K s (fun a => Sum.elim (f a) (g a)) (max i j) := .elim (h := h.p) (h' := h'.p)
section
variable {f g : α → β} [h : aux_sym_3623 K s f i] [h' : aux_sym_3623 K s g j]
instance aux_lem_591 {p : Prop} {_ : Decidable p} : aux_sym_360 K s (fun a => if p then f a else g a) (max i j) := .aux_lem_591 (h := h.p) (h' := h'.p)
instance smul [SMul E β] [AuxNs1704 K β E] {c : α → E} [aux_sym_360 K s c k] : aux_sym_360 K s (fun a => c a • g a) (max k j + 1) := .smul (h' := h'.p)
variable [AddCommGroup β] [aux_sym_9993 K β]
instance add : aux_sym_360 K s (fun a => f a + g a) (max i j + 1) := .add (h := h.p) (h' := h'.p)
instance aux_sym_60 : aux_sym_360 K s (fun a => f a - g a) (max i (j + 1) + 1) := .aux_sym_60 (h := h.p) (h' := h'.p)
instance aux_sym_191 : aux_sym_360 K s (fun a => -f a) (i + 1) := .aux_sym_191 (h := h.p)
instance aux_sym_39 {t : Finset ι} {f : α → ι → β} [aux_sym_2733 s (aux_decl_368 K α) i] [aux_sym_2733 s t.card k] [h : ∀ x, aux_sym_3623 K s (fun a => f a x) j] :
    aux_sym_360 K s (fun a => t.sum (f a)) (max i (max k j) + 1) := .aux_sym_39 (h := fun x => (h x).p)
end
variable [CommRing E] [aux_sym_7723 K E] {f g : α → τ → E} [h : aux_sym_3623 K s f i] [h' : aux_sym_3623 K s g j]
instance aux_sym_92 [DecidableEq τ] : aux_sym_360 K s (fun a => diagonal (f a)) i := .aux_sym_92 (h := h.p)
variable [aux_sym_2733 s (Fintype.card τ) k]
instance aux_decl_262 : aux_sym_360 K s (fun a => f a ⬝ᵥ g a) (max k (max i j + 1) + 1) := have := h'.p; .aux_decl_262 (h := h.p)
instance aux_sym_192 {M : α → Matrix σ τ E} [aux_sym_360 K s M l] : aux_sym_360 K s (fun a => M a *ᵥ g a) (max k (max l j + 1) + 1) := have := h'.p; .aux_sym_192
instance aux_sym_10539 {M : α → Matrix τ σ E} [aux_sym_360 K s M l] : aux_sym_360 K s (fun a => f a ᵥ* M a) (max k (max l i + 1) + 1) := .aux_sym_10539 (h := h.p)
end aux_sym_3623
end aux_sym_4729.K
