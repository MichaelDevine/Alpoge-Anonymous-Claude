import Proofs.MvPolynomial.MvpolyMatrixDet215
import Proofs.Norm.NormLe3
import Proofs.Matrix.MatrixDetTraceDefs5
import Proofs.General.AuxLemmas1470

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.aux_sym_3388
open aux_sym_6671 aux_sym_6671.AuxStruct54 Filter K
variable {D : AuxStruct54} {R a a' b i j k n : ℕ} {F : ℕ → ℕ}

theorem aux_lem_25768 {K β : Type} [Field K] [AuxNs165 K β] {x : β} (h : auxDef_6426 K a x) (l : a ≤ b) : auxDef_6426 K b x := fun j => AuxNs924.aux_sym_8505 (h j) l
theorem aux_lem_30134 (h : aux_sym_2788 D a) (l : a ≤ b) : aux_sym_2788 D b :=
  ⟨h.1.trans l, ⟨h.2.1.1.trans l, fun i j k => (h.2.1.2 i j k).trans (Nat.cast_le.2 l)⟩, aux_lem_25768 h.2.2 l⟩
theorem aux_lem_33514 {σ τ : Type} {α : Matrix σ τ ℚ} (h : AuxNs4330 a α) (l : a ≤ b) : AuxNs4330 b α := fun i j => AuxNs924.aux_sym_8505 (h i j) l
theorem aux_lem_14130 {γ : aux_sym_5527 n} (h : aux_sym_4990 a γ) (l : a ≤ b) : aux_sym_4990 b γ := fun i j => (h i j).imp (·.trans (Nat.cast_le.2 l)) (·.trans (Nat.cast_le.2 l))
theorem aux_lem_12357 {α : aux_sym_5046 D.n ℚ} (h : aux_sym_7169 D a α) (l : a ≤ b) : aux_sym_7169 D b α := ⟨h.1, aux_lem_33514 h.2 l⟩
theorem aux_lem_19794 (l : a ≤ b) : aux_sym_9652 D a ⊆ aux_sym_9652 D b := fun _ h => ⟨h.1, h.2.trans (Nat.cast_le.2 l)⟩
theorem aux_lem_1425 {c : D.AuxNs3719} (h : aux_sym_8737 a c) (l : a ≤ b) : aux_sym_8737 b c := ⟨fun j i => (h.N j i).trans (Nat.cast_le.2 l),
  h.K.imp fun _ k => ⟨k.1.trans l, k.2⟩, h.aux_sym_8744.imp fun _ k => ⟨fun i => aux_lem_33514 (k.1 i) l, k.2⟩⟩

theorem aux_lem_3922 (g : AuxStruct114 F) (h : aux_sym_2788 D R) (j : ℕ) : aux_sym_2788 D (F^[j] R) := aux_lem_30134 h (J.aux_lem_28344 g j.zero_le R)
theorem aux_le_lem_3118 (g : AuxStruct114 F) (R : ℕ) (h : j + 9 * i ≤ 9 * k := by omega) : A j (F^[i] R) ≤ F^[k] R := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : i ≤ k)
  rw [Function.iterate_add_apply]
  exact aux_sym_4136 g (by omega) _
theorem aux_le_lem_3286 (g : AuxStruct114 F) (l : aux_sym_8270 F R ≤ b) (h : j ≤ 99 := by omega) : F^[j] R ≤ b := (J.aux_lem_28344 g h R).trans l
theorem AuxNs1431.at {P} (h : AuxNs1431 F P) (g : AuxStruct114 F) (s : aux_sym_2788 D R) (i j : ℕ) (l : i < j := by omega) : P D (F^[i] R) (F^[j] R) :=
  h D _ _ (aux_lem_3922 g s i) ((Function.iterate_succ_apply' F i R).ge.trans (J.aux_lem_28344 g l R))

section
variable {E E' : Type} [SeminormedAddGroup E] [SeminormedAddGroup E'] {y : E} {y' : E'}
theorem norm_le_lem_324 (h : 1 ≤ b) : 1 ≤ b * (1 + ‖y‖) := one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 h) (le_add_of_nonneg_right (norm_nonneg _))
theorem aux_le_lem_1824 : 1 ≤ aux_sym_68 b y := b.eq_zero_or_pos.elim (· ▸ (pow_zero _).ge) fun h => one_le_pow₀ (norm_le_lem_324 h)
theorem aux_lt_lem_489 : 0 < aux_sym_68 b y := one_pos.trans_le aux_le_lem_1824
theorem norm_le_lem_214 (l : k ≤ b) : (b * (1 + ‖y‖)) ^ k ≤ aux_sym_68 b y :=
  b.eq_zero_or_pos.elim (fun h => by subst h; rw [Nat.le_zero.1 l]; rfl) fun h => pow_le_pow_right₀ (norm_le_lem_324 h) l
theorem norm_le_lem_146 (l : a ≤ b) : aux_sym_68 a y ≤ (b * (1 + ‖y‖)) ^ a := by unfold aux_sym_68; gcongr
theorem aux_le_lem_5750 (l : a ≤ b) : aux_sym_68 a y ≤ aux_sym_68 b y := (norm_le_lem_146 l).trans (norm_le_lem_214 l)
theorem norm_le_lem_228 (h : 1 ≤ b) : b * (1 + ‖y‖) ≤ aux_sym_68 b y := (pow_one _).ge.trans (norm_le_lem_214 h)
theorem aux_le_lem_5865 (h : 1 ≤ b) : b ≤ aux_sym_68 b y := (le_mul_of_one_le_right b.cast_nonneg (le_add_of_nonneg_right (norm_nonneg _))).trans (norm_le_lem_228 h)
theorem aux_lem_1213 (l : a + a' ≤ b) : aux_sym_68 a y * aux_sym_68 a' y ≤ aux_sym_68 b y :=
  (mul_le_mul (norm_le_lem_146 (by omega)) (norm_le_lem_146 (by omega)) aux_lt_lem_489.le (by positivity)).trans ((pow_add _ _ _).ge.trans (norm_le_lem_214 l))
theorem aux_le_lem_637 (l : a * (k + 1) ≤ b) : aux_sym_68 a y ^ k ≤ aux_sym_68 b y :=
  (pow_le_pow_left₀ aux_lt_lem_489.le (norm_le_lem_146 (by nlinarith)) k).trans ((pow_mul _ _ _).ge.trans (norm_le_lem_214 (by nlinarith)))
theorem le_of_norm_lem_23 (h : ‖y'‖ ≤ ‖y‖) : aux_sym_68 b y' ≤ aux_sym_68 b y := by unfold aux_sym_68; gcongr
theorem le_of_norm_lem_14 (h : ‖y'‖ ≤ aux_sym_68 a y) (l : (a + 2 * a' + 1) * (a' + 1) ≤ b) : aux_sym_68 a' y' ≤ aux_sym_68 b y := by
  refine le_trans (pow_le_pow_left₀ (by positivity) (le_trans ?_ (aux_lem_1213 (a := 2 * a' + 1) (a' := a) (by omega))) a') (aux_le_lem_637 l)
  have := aux_le_lem_5865 (y := y) (b := 2 * a' + 1) (by omega)
  have u := aux_le_lem_1824 (y := y) (b := a)
  push_cast at this
  nlinarith [mul_le_mul_of_nonneg_left h a'.cast_nonneg, mul_le_mul_of_nonneg_left u a'.cast_nonneg]
theorem aux_lem_31275 (h : ‖y‖ ≤ a) (l : (a' * (1 + a)) ^ a' ≤ b) : aux_sym_68 a' y ≤ b :=
  le_trans (by unfold aux_sym_68; push_cast; gcongr) (Nat.cast_le.2 l)
end

variable (B : aux_sym_6058 R)
include B
theorem aux_lem_25851 {S : ℝ → Prop} (h : aux_sym_6662 R S) (e : ∀ᶠ u in atTop, S u) (l : A 1 R ≤ b) {u : ℝ} (k : b ≤ u := by rfl) : S u :=
  (AuxNs366.aux_sym_7026 R B).1 S h e.frequently u ((Nat.cast_le.2 l).trans k)
theorem of_eventually_filter_lem_11 {S : ℝ × ℝ → Prop} (h : aux_sym_6662 R S) (e : ∀ t, ∀ᶠ u in atTop, S (t, u)) (m : ∀ t t' u, 0 ≤ t → t ≤ t' → S (t', u) → S (t, u))
    (l : A 1 R ≤ b) {t u : ℝ} (t0 : 0 ≤ t) (k : (b * (1 + t)) ^ b ≤ u) : S (t, u) := by
  have aux_sym_8407 : (1 : ℝ) ≤ b := Nat.one_le_cast.2 ((AuxNs4961.aux_sym_2745 B (by omega)).trans l)
  refine m t (b * (1 + t)) u t0 (by nlinarith) ((AuxNs366.aux_sym_7026 R B).2 S h _ ((Nat.cast_le.2 l).trans (by nlinarith)) (e _).frequently u ?_)
  exact (pow_le_pow_right₀ (by nlinarith) l).trans k
theorem aux_lem_5139 {K β : Type} [Field K] [AuxNs165 K β] {T : aux_sym_4578 K} (w : auxDef_6781 T) (v : T.W) (c : aux_decl_368 K β ≤ R) {S : β → Prop} (h : auxDef_1846 T R fun _ => S)
    (r : ∀ x : β, aux_sym_9152 K (A 4 R) () x → auxDef_6426 K (A 5 R) x) {x : β} (m : S x) :
    (∃ x', S x' ∧ auxDef_6426 K (A 5 R) x') ∧ ({x | S x}.Countable → auxDef_6426 K (A 5 R) x ∧ {x | S x}.ncard ≤ A 5 R) := by
  have : aux_sym_2733 (aux_sym_10768 B) (aux_decl_368 K β) 0 := ⟨c⟩
  obtain ⟨⟨x', p, q⟩, u⟩ := w Unit β _ (AuxNs4961.aux_sym_7269 B) (aux_sym_5 (aux_sym_10768 B) _ 2) (aux_sym_5 (aux_sym_10768 B) _ 2) (fun _ p => S p.2)
    ((aux_sym_7622.aux_decl_157 (s := aux_sym_10768 B) h).comp (Unit × β) Prod.snd _).up.h v () x m
  exact ⟨⟨x', p, r _ q⟩, fun k => ⟨r _ (u k).1, AuxNs4961.up (j := 4) (u k).2⟩⟩
theorem aux_le_lem_6270 {β : Type} [AuxNs165 ℝ β] (c : aux_decl_368 ℝ β ≤ R) {S : β → Prop} (h : aux_sym_6662 R S) {x : β} (m : S x) :
    (∃ x', S x' ∧ auxDef_6426 ℝ (A 5 R) x') ∧ ({x | S x}.Countable → auxDef_6426 ℝ (A 5 R) x ∧ {x | S x}.ncard ≤ A 5 R) :=
  aux_lem_5139 B AuxNs366.aux_lem_12226 () c h (fun x => AuxNs366.aux_sym_8548.2.1 Unit β _ (AuxNs4961.aux_sym_7269 B) (aux_sym_5 (aux_sym_10768 B) _ 4) (AuxNs4961.aux_sym_151 c) () x (·.elim)) m
theorem complex_le_lem_20 {β : Type} [AuxNs165 ℂ β] (c : aux_decl_368 ℂ β ≤ R) {S : β → Prop} (h : aux_sym_7604 R S) {x : β} (m : S x) :
    (∃ x', S x' ∧ auxDef_6426 ℂ (A 5 R) x') ∧ ({x | S x}.Countable → auxDef_6426 ℂ (A 5 R) x ∧ {x | S x}.ncard ≤ A 5 R) :=
  aux_lem_5139 B AuxNs366.aux_lem_6471 () c h (fun x => AuxNs366.aux_sym_8548.1 Unit β _ (AuxNs4961.aux_sym_7269 B) (aux_sym_5 (aux_sym_10768 B) _ 4) (AuxNs4961.aux_sym_151 c) () x (·.elim)) m

end aux_sym_4729.aux_sym_3388
