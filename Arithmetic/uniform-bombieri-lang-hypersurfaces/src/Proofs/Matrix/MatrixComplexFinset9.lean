import Proofs.MvPolynomial.MvpolyPolyMatrix82

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.K
open Finset AuxNs924 Matrix P
attribute [local irreducible] aux_sym_9569

structure Sc where
  F : ℕ → ℕ
  R : ℕ
  mono : Monotone F
  le : ∀ x, aux_sym_6058 x → aux_sym_9569^[99] x ≤ F x
  aux_sym_7269 : aux_sym_6058 R
def aux_decl_436 (m : ℕ) {R : ℕ} (b : aux_sym_6058 R) : Sc := ⟨ack (m + 4), R, ack_mono_right _, fun _ b => (aux_lem_28344 (aux_sym_105 b)).trans (ack_le_ack (by omega) le_rfl), b⟩
def aux_sym_10768 {R : ℕ} (b : aux_sym_6058 R) : Sc := aux_decl_436 2 b
def aux_sym_6872 {F : ℕ → ℕ} (g : AuxStruct114 F) {R : ℕ} (b : aux_sym_6058 R) : Sc := ⟨F, R, g.mono, fun x b => ((aux_le_lem_5047 b).trans (aux_le_lem_2368 8 _)).trans (g.le x), b⟩
namespace Sc
variable (s : Sc) {i j : ℕ}
def aux_sym_326 (j : ℕ) : ℕ := s.F^[j] s.R
theorem aux_decl_289 (j : ℕ) : s.aux_sym_326 (j + 1) = s.F (s.aux_sym_326 j) := Function.iterate_succ_apply' _ _ _
theorem aux_sym_8675 (j : ℕ) : aux_sym_6058 (s.aux_sym_326 j) := j.rec s.aux_sym_7269 fun j b => b.trans (((aux_sym_2349 _ _).trans (s.le _ b)).trans (s.aux_decl_289 j).ge)
theorem aux_sym_212 (j : ℕ) (k : ℕ) (h : k ≤ 99 := by omega) : aux_sym_9569^[k] (s.aux_sym_326 j) ≤ s.aux_sym_326 (j + 1) :=
  (aux_lem_25700 h _).trans ((s.le _ (s.aux_sym_8675 j)).trans (s.aux_decl_289 j).ge)
theorem up (h : i ≤ j := by omega) : s.aux_sym_326 i ≤ s.aux_sym_326 j := monotone_nat_of_le_succ (s.aux_sym_212 · 0) h
end Sc
theorem aux_sym_4136 {F : ℕ → ℕ} (g : AuxStruct114 F) {j n : ℕ} (h : j ≤ 9 * n) (R : ℕ) : A j R ≤ F^[n] R :=
  (Function.monotone_iterate_of_id_le (fun x => (lt_ack_right 6 x).le) h R).trans ((congrFun (Function.iterate_mul _ 9 n) R).trans_le
    (g.mono.le_iterate_of_le g.le n R))

class aux_sym_2733 (s : Sc) (n : ℕ) (j : outParam ℕ) : Prop where le : n ≤ s.aux_sym_326 j
variable {s : Sc} {i j k l m n : ℕ} {K α β γ σ τ υ ι E : Type}
theorem aux_sym_5 (s : Sc) (n k : ℕ) {j : ℕ} [h : aux_sym_2733 s n j] (l : j ≤ k := by first | decide | omega) : n ≤ s.aux_sym_326 k := h.le.trans (s.up l)
namespace aux_sym_2733
class AuxClass2 (b : Bool) : Prop where h : b = true
instance : AuxClass2 (no_index true) := ⟨rfl⟩
instance (priority := 10) aux_lem_283 [h : AuxClass2 (Nat.ble n 65536)] : aux_sym_2733 s (no_index (OfNat.ofNat n)) 0 := ⟨aux_sym_105 s.aux_sym_7269 (Nat.le_of_ble_eq_true h.h)⟩
instance aux_sym_326 : aux_sym_2733 s (s.aux_sym_326 j) j := ⟨le_rfl⟩
instance h_step_4239 {R : ℕ} {b : aux_sym_6058 R} : aux_sym_2733 (aux_sym_10768 b) R 0 := ⟨le_rfl⟩
instance h_step_52830 {F R} {g : AuxStruct114 F} {b : aux_sym_6058 R} : aux_sym_2733 (aux_sym_6872 g b) R 0 := ⟨le_rfl⟩
instance h_step_53923 {R : ℕ} {b : aux_sym_6058 R} : aux_sym_2733 (aux_decl_436 k b) R 0 := ⟨le_rfl⟩
section
variable [a : aux_sym_2733 s m i] [b : aux_sym_2733 s n j]
instance mul : aux_sym_2733 s (m * n) (max i j + 1) := ⟨(aux_sym_351 (aux_sym_5 s m _) (aux_sym_5 s n _)).trans (s.aux_sym_212 _ 1)⟩
instance add : aux_sym_2733 s (m + n) (max i j + 1) := ⟨le_trans (by nlinarith [aux_sym_5 s m (max i j), aux_sym_5 s n (max i j)]) ((aux_le_lem_4 _).trans (s.aux_sym_212 _ 1))⟩
instance pow : aux_sym_2733 s (m ^ n) (max i j + 1) := ⟨(aux_sym_32 ((aux_sym_5 s m _).trans (Nat.le_add_right _ _)) ((aux_sym_5 s n _).trans (Nat.le_add_right _ _))).trans
  (s.aux_sym_212 _ 1)⟩
instance aux_sym_4537 : aux_sym_2733 s (max m n) (max i j) := ⟨max_le (aux_sym_5 s m _) (aux_sym_5 s n _)⟩
omit b
instance aux_sym_111 : aux_sym_2733 s m.factorial (i + 1) := ⟨((Nat.factorial_le a.le).trans (aux_lem_14268 _)).trans (s.aux_sym_212 _ 1)⟩
instance aux_sym_60 : aux_sym_2733 s (m - n) i := ⟨(Nat.sub_le _ _).trans a.le⟩
instance aux_decl_448 : aux_sym_2733 s (m / n) i := ⟨(Nat.div_le_self _ _).trans a.le⟩
instance aux_sym_4391 : aux_sym_2733 s (range m).card i := ⟨(card_range m).trans_le a.le⟩
instance val (x : Fin m) : aux_sym_2733 s x.1 i := ⟨x.2.le.trans a.le⟩
theorem aux_decl_314 {σ : Type} {u v : Fintype σ} (e : @Fintype.card σ v = m) : aux_sym_2733 s (@Fintype.card σ u) i :=
  ⟨(Subsingleton.elim u v ▸ e :).trans_le a.le⟩
instance fin {_ : Fintype (Fin m)} : aux_sym_2733 s (Fintype.card (Fin m)) i := aux_decl_314 (Fintype.card_fin m)
end
instance aux_sym_303 {_ : Fintype Unit} : aux_sym_2733 s (Fintype.card Unit) 0 := aux_decl_314 (a := ⟨aux_sym_105 s.aux_sym_7269⟩) Fintype.card_unit
instance empty {_ : Fintype Empty} : aux_sym_2733 s (Fintype.card Empty) 0 := aux_decl_314 (a := ⟨aux_sym_105 s.aux_sym_7269⟩) Fintype.card_empty
instance h_step_14 {_ : Fintype Bool} : aux_sym_2733 s (Fintype.card Bool) 0 := aux_decl_314 (a := ⟨aux_sym_105 s.aux_sym_7269⟩) Fintype.card_bool
section
variable [Fintype σ] [Fintype τ] [a : aux_sym_2733 s (Fintype.card σ) i] [aux_sym_2733 s (Fintype.card τ) j]
instance aux_sym_10405 {_ : Fintype (σ × τ)} : aux_sym_2733 s (Fintype.card (σ × τ)) (max i j + 1) := aux_decl_314 (Fintype.card_prod σ τ)
instance aux_sym_10448 {_ : Fintype (σ ⊕ τ)} : aux_sym_2733 s (Fintype.card (σ ⊕ τ)) (max i j + 1) := aux_decl_314 (Fintype.card_sum (α := σ) (β := τ))
instance aux_sym_262 {_ : Fintype (τ → σ)} : aux_sym_2733 s (Fintype.card (τ → σ)) (max i j + 1) := by classical exact aux_decl_314 Fintype.card_fun
instance opt {_ : Fintype (Option σ)} : aux_sym_2733 s (Fintype.card (Option σ)) (max i 0 + 1) := aux_decl_314 (a := add (b := ⟨aux_sym_105 s.aux_sym_7269⟩)) Fintype.card_option
instance h_step_14240 {p : σ → Prop} {_ : Fintype {x // p x}} : aux_sym_2733 s (Fintype.card {x // p x}) i := ⟨(Fintype.card_subtype_le p).trans a.le⟩
instance (priority := 100) aux_sym_98 (t : Finset σ) : aux_sym_2733 s t.card i := ⟨t.card_le_univ.trans a.le⟩
end
instance aux_sym_1897 : aux_sym_2733 s (aux_decl_368 K K) 0 := ⟨aux_sym_105 s.aux_sym_7269 (k := 1)⟩
instance aux_sym_8313 : aux_sym_2733 s (aux_decl_368 ℝ ℂ) 0 := ⟨aux_sym_105 s.aux_sym_7269 (k := 2)⟩
instance h_step_2258 : aux_sym_2733 s (aux_decl_368 K Unit) 0 := ⟨Fintype.card_empty.trans_le (Nat.zero_le _)⟩
variable [AuxNs165 K α] [AuxNs165 K β] [aux_sym_2733 s (aux_decl_368 K α) i] [aux_sym_2733 s (aux_decl_368 K β) j] {_ : Fintype σ} {_ : Fintype τ} [aux_sym_2733 s (Fintype.card σ) k]
  [aux_sym_2733 s (Fintype.card τ) l]
instance continuous_of_complex_analytic_lem_3 : aux_sym_2733 s (aux_decl_368 K (α × β)) (max i j + 1) := aux_decl_314 (m := aux_decl_368 K α + aux_decl_368 K β) Fintype.card_sum
instance complex_le_of_card_lem : aux_sym_2733 s (aux_decl_368 K (σ → α)) (max k i + 1) := aux_decl_314 (m := Fintype.card σ * aux_decl_368 K α) (Fintype.card_prod _ _)
instance aux_lem_17597 : aux_sym_2733 s (aux_decl_368 K (Matrix σ τ α)) (max k (max l i + 1) + 1) := complex_le_of_card_lem (α := τ → α)
end aux_sym_2733

variable [Field K] [AuxNs165 K α] [AuxNs165 K β] [AuxNs165 K γ] [AuxNs165 K E]
class aux_sym_8737 (K : Type) [Field K] (s : Sc) {β : Type} [AuxNs165 K β] (b : β) (j : outParam ℕ) : Prop where al : auxDef_6426 K (s.aux_sym_326 j) b
class aux_sym_360 (K : Type) [Field K] (s : Sc) {α β : Type} [AuxNs165 K α] [AuxNs165 K β] (f : α → β) (j : outParam ℕ) : Prop where
  c : aux_decl_368 K α ≤ s.aux_sym_326 j
  h : aux_sym_7951 K (s.aux_sym_326 j) f
class aux_sym_3623 (K : Type) [Field K] (s : Sc) {α β : Type} [AuxNs165 K α] [AuxNs165 K β] (f : α → β) (j : outParam ℕ) : Prop where p : aux_sym_360 K s f j
variable (K β) in
class aux_sym_9993 [AddCommGroup β] : Prop where add : ∀ x y : β, AuxNs165.e (K := K) (x + y) = AuxNs165.e x + AuxNs165.e y
variable (K E) in
class aux_sym_7723 [CommRing E] : Prop extends aux_sym_9993 K E where
  prod : ∀ {α ι : Type} [AuxNs165 K α] {R : ℕ}, aux_sym_6058 R → aux_decl_368 K α ≤ R → ∀ {t : Finset ι} {f : ι → α → E}, t.card ≤ R → (∀ i ∈ t, aux_sym_7951 K R (f i)) →
    aux_sym_7951 K (aux_sym_9569^[28] R) fun a => ∏ i ∈ t, f i a
  al : ∀ {R : ℕ} {z : E}, aux_sym_6058 R → aux_sym_1701 R z → auxDef_6426 K (aux_sym_9569^[8] R) z
  la : ∀ {R : ℕ} {z : E}, aux_sym_6058 R → auxDef_6426 K R z → aux_sym_1701 (aux_sym_9569^[8] R) z
instance : aux_sym_7723 K K where
  add _ _ := rfl
  prod _ n _ _ c h := mono (aux_decl_100 n c h) (aux_lem_25700 (by omega) _)
  al _ h _ := aux_sym_8505 h (aux_sym_2349 _ _)
  la _ h := aux_sym_8505 (h ()) (aux_sym_2349 _ _)
instance : aux_sym_7723 ℝ ℂ where
  add _ _ := funext fun j => by fin_cases j <;> rfl
  prod b n _ _ := prod_mem_of_complex_finset_lem_12 b n
  al b := of_complex_lem_839 b
  la {R z} b h := (congrArg _ (Complex.re_add_im z)).mp (aux_lem_16060 (R := aux_sym_9569^[4] R) (aux_sym_8505 (aux_sym_2284 Complex.ofRealHom (h (0 : Fin 2))) (aux_sym_2349 4 R))
    (aux_lem_24486 (aux_sym_2284 Complex.ofRealHom (h (1 : Fin 2))) (aux_lem_32291 b 1 (by omega) (by simp)) (aux_sym_105 b)) ((aux_sym_105 b).trans (aux_sym_2349 4 R)))
section
variable [AddCommGroup α] [AddCommGroup β] [u : aux_sym_9993 K α] [v : aux_sym_9993 K β] [Fintype σ] [Fintype τ]
instance : aux_sym_9993 K (α × β) := ⟨fun x y => funext (Sum.rec (congrFun (u.add x.1 y.1)) (congrFun (v.add x.2 y.2)))⟩
instance : aux_sym_9993 K (σ → α) := ⟨fun x y => funext fun j => congrFun (u.add (x j.1) (y j.1)) j.2⟩
instance : aux_sym_9993 K (Matrix σ τ α) := inferInstanceAs (aux_sym_9993 K (σ → τ → α))
instance aux_sym_8737.aux_sym_256 : aux_sym_8737 K s (0 : β) 0 := ⟨fun j => (congrFun (AddMonoidHom.mk' _ v.add).map_zero j).symm ▸ aux_sym_738 (aux_sym_105 s.aux_sym_7269)⟩
end
namespace aux_sym_8737
theorem up {b : β} (h : aux_sym_8737 K s b i) (l : i ≤ j := by omega) : auxDef_6426 K (s.aux_sym_326 j) b := fun x => aux_sym_8505 (h.al x) (s.up l)
instance mk' {a : α} {b : β} [h : aux_sym_8737 K s a i] [h' : aux_sym_8737 K s b j] : aux_sym_8737 K s (a, b) (max i j) := ⟨Sum.rec h.up h'.up⟩
instance (priority := 100) aux_sym_387 [Fintype σ] {b : σ → β} {x : σ} [h : aux_sym_8737 K s b i] : aux_sym_8737 K s (b x) i := ⟨fun y => h.al (x, y)⟩
instance (priority := 100) row [Fintype σ] [Fintype τ] {b : Matrix σ τ β} {x : σ} [h : aux_sym_8737 K s b i] : aux_sym_8737 K s (b x : τ → β) i :=
  ⟨fun y => h.al (x, y)⟩
instance aux_decl_130 [Field E] [r : aux_sym_7723 K E] {z : E} [h : aux_sym_8737 K s z i] : aux_sym_8737 K s z⁻¹ (i + 1) :=
  ⟨fun y => aux_sym_8505 (r.al ((s.aux_sym_8675 i).trans (aux_sym_2349 8 _)) (aux_lem_4805 (r.la (s.aux_sym_8675 i) h.al)) y) (s.aux_sym_212 i 16)⟩
variable [CommRing E] [r : aux_sym_7723 K E]
theorem aux_decl_157 {z : E} (h : aux_sym_1701 (s.aux_sym_326 i) z) : aux_sym_8737 K s z (i + 1) := ⟨fun y => aux_sym_8505 (r.al (s.aux_sym_8675 i) h y) (s.aux_sym_212 i 8)⟩
instance int {c : ℤ} [h : aux_sym_2733 s c.natAbs i] : aux_sym_8737 K s (c : E) (i + 1) := aux_decl_157 (aux_lem_17504 ((Int.natCast_natAbs c).ge.trans (Int.ofNat_le.2 h.le)) (aux_sym_105 (s.aux_sym_8675 i)))
instance aux_sym_121 [h : aux_sym_2733 s n i] : aux_sym_8737 K s (n : E) (i + 1) := Int.cast_natCast (R := E) n ▸ int (c := n) (h := h)
instance aux_sym_62 : aux_sym_8737 K s (1 : E) 1 := Nat.cast_one (R := E) ▸ aux_sym_121 (h := ⟨aux_sym_105 s.aux_sym_7269⟩)
instance aux_lem_283 [n.AtLeastTwo] [aux_sym_2733.AuxClass2 (Nat.ble n 65536)] : aux_sym_8737 K s (no_index (OfNat.ofNat n) : E) 1 := aux_sym_121 (h := .aux_lem_283)
instance aux_decl_375 [AuxNs165 K ℂ] [aux_sym_7723 K ℂ] : aux_sym_8737 K s Complex.I 1 := aux_decl_157 (aux_lem_32291 (s.aux_sym_8675 0) 1 (by omega) (by simp))
end aux_sym_8737

end aux_sym_4729.K
