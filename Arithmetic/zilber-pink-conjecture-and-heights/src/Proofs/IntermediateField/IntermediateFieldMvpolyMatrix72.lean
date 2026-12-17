import Proofs.IntermediateField.IntermediateFieldMvpolyPoly31
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix26
import Proofs.Polynomial.PolyEventuallyFilter
import Proofs.Matrix.MatrixDetSubmodule37
import Proofs.IntermediateField.IntermediateFieldMatrixTraceDefs2

set_option autoImplicit false
set_option synthInstance.checkSynthOrder false
noncomputable section
namespace aux_sym_4729.aux_sym_10314
open aux_sym_6671 Matrix
open aux_sym_6671.W (aux_sym_816 aux_sym_1372)
open aux_sym_6671.aux_sym_10278 (aux_sym_9701 aux_sym_4416 AuxNs4985 MatrixStruct4 AuxStruct249 AuxNs882 aux_sym_2857 AuxNs363)
def aux_sym_2926 {X : Prop} {α : Type} {P : α → Prop} (_ : X → ∃ a, P a) := P
def aux_sym_386 {X : Prop} {P : ℕ → Prop} (_ : X → aux_sym_9078.AuxNs1460 P) := P
def aux_sym_3259 {X : Prop} {P : ℕ → ℕ → Prop} (_ : X → aux_sym_9078.AuxNs1460 fun M => ∃ c, P M c) := P
instance h_step_42307 (n : ℕ) : AuxNs302 (MatrixSumStruct n) := ⟨fun L => (aux_sym_10453 n).aux_decl_400 (aux_sym_10453 L.c)⟩
instance h_step_12834 : AuxNs302 AuxStruct54 := ⟨fun D => .aux_decl_157 fun R => aux_sym_6058 R ∧ aux_sym_270 D.L R ∧ auxDef_6426 ℝ R D.y₀⟩
def aux_sym_10208 {σ K : Type} [CommRing K] (x : σ → K) : AuxStruct232 := ⟨fun R => ∀ i, aux_sym_1701 R (x i), fun h l i =>
  let ⟨P, a, b, c, d⟩ := h i; ⟨P, a, b.trans l, fun j => (c j).trans (by exact_mod_cast l), d⟩⟩
def intermediateFieldMatrixDef (D : AuxStruct54) : AuxStruct232 := .aux_decl_157 fun R => ∃ J ∈ D.X, ∃ (E : _) (r : ℕ) (A : Matrix (Fin r) (Fin r) ℤ) (P : Lie.AuxNs2409 D.L J E A ⊤),
  Lie.aux_sym_3590 E ∧ P.aux_sym_142 ∧ Aᵀ = A ∧ 2 ≤ r ∧ E ≤ IntermediateField.adjoin ℚ {z ∈ E | aux_sym_1701 R z} ∧ ∀ i, (aux_sym_10208 (P.e i)).p R ∧ (aux_sym_10208 (P.f i)).p R
abbrev aux_sym_4942 (D : AuxStruct54) : AuxStruct232 := (aux_sym_10453 D).aux_decl_400 (intermediateFieldMatrixDef D)
abbrev aux_sym_1100 (D : AuxStruct54) (y : aux_sym_3583 D.n ℝ) (t : Fin 2 → aux_sym_5046 D.n ℚ) : AuxStruct232 := (aux_sym_4942 D).aux_decl_400 ((aux_sym_10208 y).aux_decl_400 (aux_sym_10453 t))
abbrev aux_sym_4529 {n : ℕ} (H : AuxStruct54) (φ : Matrix (Fin n) (Fin H.n) ℚ) (c : aux_sym_3583 n ℝ) : AuxStruct232 := (aux_sym_10453 H).aux_decl_400 ((aux_sym_10453 φ).aux_decl_400 (aux_sym_10208 c))
section
variable {D : AuxStruct54} {m k : ℕ} (ρ : Fin D.n → aux_sym_5046 m ℚ) (ψ a : aux_sym_5046 m ℚ)
def mvpolyMatrixDef_13 (φ : Matrix (Fin D.n) (Fin k) ℚ) (e : aux_sym_5046 m ℚ) : AuxStruct232 := .aux_decl_157 fun R => ∃ Ψ : aux_sym_5046 m (MvPolynomial (Fin m × Fin m) ℚ),
  (∀ i j, AuxNs30 R (Ψ i j)) ∧ aux_sym_2926 (fun h : AuxNs882 ρ ψ a 0 φ e => h.ext) Ψ
abbrev aux_sym_7681 (φ : Matrix (Fin D.n) (Fin k) ℚ) (e : aux_sym_5046 m ℚ) : AuxStruct232 := (aux_sym_10453 e).aux_decl_400 (mvpolyMatrixDef_13 ρ ψ a φ e)
variable (y : aux_sym_3583 D.n ℝ) (z : aux_sym_5046 m ℝ) (t : Fin 2 → aux_sym_5046 D.n ℚ) (e : Fin 2 → aux_sym_5046 m ℚ)
abbrev aux_sym_9732 : AuxStruct232 := (aux_sym_1100 D y t).aux_decl_400 ((aux_sym_10453 m).aux_decl_400 ((aux_sym_10453 ρ).aux_decl_400 ((aux_sym_10453 ψ).aux_decl_400 ((aux_sym_10453 a).aux_decl_400 ((aux_sym_10208 fun p : _ × _ => z p.1 p.2).aux_decl_400 (aux_sym_10453 e))))))
def auxDef_12196 (Q : AuxStruct232 → Prop) : Prop := AuxStruct249 ρ ψ a y z t e ∧ Q (aux_sym_9732 ρ ψ a y z t e) ∧ ∀ i, ∃ H φ c y' t', MatrixStruct4 D (t i) H φ c ∧ aux_sym_10278.AuxNs200 H y' t' ∧
  Q ((aux_sym_1100 H y' t').aux_decl_400 (aux_sym_4529 H φ c)) ∧ ∀ j, ∃ H' φ' c' e', MatrixStruct4 H (t' j) H' φ' c' ∧ e' * e i = e' ∧ (∀ b ∈ AuxNs4985 ρ a φ, b * aux_sym_9701 e' = aux_sym_9701 e' * b) ∧
    AuxNs882 ρ ψ a (aux_sym_816 φ y' + c) (φ * φ') e' ∧ Q ((aux_sym_4529 H' φ' c').aux_decl_400 (aux_sym_7681 ρ ψ a (φ * φ') e'))
end
def auxDef_12776 (D : AuxStruct54) (y : aux_sym_3583 D.n ℝ) (t : Fin 2 → aux_sym_5046 D.n ℚ) : AuxStruct232 := .aux_decl_157 fun R => ∃ m ρ ψ a z e, auxDef_12196 (m := m) ρ ψ a y z t e (·.p R)
abbrev aux_sym_5085 (D : AuxStruct54) (y : aux_sym_3583 D.n ℝ) (t : Fin 2 → aux_sym_5046 D.n ℚ) : AuxStruct232 := (aux_sym_1100 D y t).aux_decl_400 (auxDef_12776 D y t)
def aux_sym_4833 (D : AuxStruct54) : AuxStruct232 := .aux_decl_157 fun R => ∃ y t, aux_sym_2857 D y t ∧ (aux_sym_5085 D y t).p R
def auxDef_2931 {H : AuxStruct54} (s : aux_sym_5046 H.n ℚ) : AuxStruct232 := .aux_decl_157 fun R => ∃ H' φ' c', MatrixStruct4 H s H' φ' c' ∧ (aux_sym_4529 H' φ' c').p R
instance h_step_51043 {D : AuxStruct54} {t} : AuxNs302 (aux_sym_6529.aux_sym_6157 D t) := ⟨fun W => .all fun i => ((aux_sym_1100 (W.H i) (W.y i) (W.s i)).aux_decl_400 (aux_sym_4529 (W.H i) (W.φ i) (W.c i))).aux_decl_400
  (.all fun j => auxDef_2931 (W.s i j))⟩
variable [Sc] {S T U : AuxStruct232} {i j k : ℕ} {β : Type} {F : β → AuxStruct232} {P Q : β → Prop}
theorem aux_sym_357 {X : (AuxStruct232 → Prop) → Prop} (m : ∀ Q Q' : AuxStruct232 → Prop, (∀ T, Q T → Q' T) → X Q → X Q') (o : X fun _ => True) :
    X (aux_sym_6738 (.aux_decl_157 fun R => X (·.p R)) · 0) := by
  classical
  by_cases h : ∃ R, X (·.p R)
  · exact m _ _ (fun T t => ⟨fun R ⟨r, l, x⟩ => T.mono t ((Nat.find_min' h x).trans l)⟩) (Nat.find_spec h)
  · exact m _ _ (fun T _ => ⟨fun R ⟨r, _, x⟩ => (h ⟨r, x⟩).elim⟩) o
theorem aux_exists_lem_378 {D y t} (h : aux_sym_2857 D y t) : ∃ m ρ ψ a z e, auxDef_12196 (m := m) ρ ψ a y z t e (aux_sym_6738 (auxDef_12776 D y t) · 0) :=
  aux_sym_357 (X := fun Q => ∃ m ρ ψ a z e, auxDef_12196 (m := m) ρ ψ a y z t e Q) (fun _ _ q ⟨m, ρ, ψ, a, z, e, d, s, u⟩ => ⟨m, ρ, ψ, a, z, e, d, q _ s, fun i =>
    let ⟨H, φ, c, y', t', h1, h2, h3, v⟩ := u i; ⟨H, φ, c, y', t', h1, h2, q _ h3, fun j =>
      let ⟨H', φ', c', e', g1, g2, aux_sym_8244, aux_sym_10718, aux_sym_1654⟩ := v j; ⟨H', φ', c', e', g1, g2, aux_sym_8244, aux_sym_10718, q _ aux_sym_1654⟩⟩⟩)
  (let ⟨m, ρ, ψ, a, z, e, d⟩ := h; ⟨m, ρ, ψ, a, z, e, d, trivial, fun i => let ⟨H, φ, c, y', t', h1, h2, v⟩ := d.sub i
    ⟨H, φ, c, y', t', h1, h2, trivial, fun j => let ⟨H', φ', c', e', g1, g2, aux_sym_8244, aux_sym_10718⟩ := v j; ⟨H', φ', c', e', g1, g2, aux_sym_8244, aux_sym_10718, trivial⟩⟩⟩)
theorem aux_exists_lem_29 {D} (h : AuxNs363 D) : ∃ y t, aux_sym_2857 D y t ∧ aux_sym_6738 (aux_sym_4833 D) (aux_sym_5085 D y t) 0 :=
  aux_sym_357 (X := fun Q => ∃ y t, aux_sym_2857 D y t ∧ Q (aux_sym_5085 D y t)) (fun _ _ q ⟨y, t, a, b⟩ => ⟨y, t, a, q _ b⟩) (let ⟨y, t, a⟩ := h; ⟨y, t, a, trivial⟩)
theorem aux_exists_lem_397 {H : AuxStruct54} {s} (h : ∃ H' φ' c', MatrixStruct4 H s H' φ' c') : ∃ H' φ' c', MatrixStruct4 H s H' φ' c' ∧ aux_sym_6738 (auxDef_2931 s) (aux_sym_4529 H' φ' c') 0 :=
  aux_sym_357 (X := fun Q => ∃ H' φ' c', MatrixStruct4 H s H' φ' c' ∧ Q (aux_sym_4529 H' φ' c')) (fun _ _ q ⟨x, y, t, a, b⟩ => ⟨x, y, t, a, q _ b⟩)
    (let ⟨x, y, t, a⟩ := h; ⟨x, y, t, a, trivial⟩)
theorem aux_sym_6738.aux_sym_73 (b : aux_sym_6738 S (T.aux_decl_400 U) i) : aux_sym_6738 S T i := ⟨fun R s => (b.le R s).1⟩
theorem aux_sym_6738.r (b : aux_sym_6738 S (T.aux_decl_400 U) i) : aux_sym_6738 S U i := ⟨fun R s => (b.le R s).2⟩
instance (priority := 90) aux_sym_5701.aux_decl_365 {V : AuxStruct232} [x : aux_sym_6738 V (T.aux_decl_400 U) i] {W : AuxStruct232} [z : AuxStruct101 (T.aux_decl_400 U) W] [y : aux_sym_5701 S V j] : aux_sym_5701 S W (Nat.add i j) :=
  ⟨fun R s => W.mono (z.le _ (x.le _ (y.le R s))) (aux_eq_lem_5506 i j R).ge⟩
instance aux_sym_5701.aux_sym_5214 {D : AuxStruct54} [aux_sym_5701 S (aux_sym_10453 D) i] : aux_sym_5701 S (aux_sym_10453 D.L) i := .aux_sym_9211 (T := aux_sym_10453 D) fun _ ⟨_, l, h⟩ =>
  ⟨h.2.1.1.trans l, fun a b c => le_trans (Int.ofNat_le.1 (Int.natCast_natAbs _ ▸ h.2.1.2 a b c)) l⟩
instance aux_sym_5701.aux_sym_9054 {D : AuxStruct54} [aux_sym_5701 S (aux_sym_10453 D) i] : aux_sym_5701 S (aux_sym_10453 D.n) i := .aux_sym_9211 (T := aux_sym_10453 D.L) fun _ h => h.1
instance aux_sym_5701.aux_decl_322 {n : ℕ} {L : MatrixSumStruct n} [aux_sym_5701 S (aux_sym_10453 L) i] : aux_sym_5701 S (aux_sym_10453 L.c) i := .aux_sym_9211 (T := aux_sym_10453 L) fun _ h => h.2
theorem aux_sym_6738.eq {α : Type} [AuxNs302 α] {a b : α} (h : a = b) : aux_sym_6738 (aux_sym_10453 b) (aux_sym_10453 a) 0 := ⟨fun _ e => h ▸ e⟩
instance (priority := 70) aux_sym_5701.lam {α γ : Type} [AuxNs302 γ] {f : α → γ} [x : ∀ z, aux_sym_5701 S (aux_sym_10453 (f z)) i] : aux_sym_5701 S (aux_sym_10453 (no_index f)) i := ⟨fun R s z => (x z).le R s⟩
instance aux_sym_5701.all {α : Type} {f : α → AuxStruct232} [x : ∀ z, aux_sym_5701 S (f z) i] : aux_sym_5701 S (.all f) i := ⟨fun R s z => (x z).le R s⟩
instance aux_sym_5701.h_step_50208 {n : ℕ} {s : Fin n} [aux_sym_5701 S (aux_sym_10453 n) i] : aux_sym_5701 S (aux_sym_10453 s.1) i := .aux_sym_9211 (T := aux_sym_10453 n) fun _ h => s.2.le.trans h
instance aux_sym_5701.card_option_le_lem_3 {ι : Type} [Fintype ι] [x : aux_sym_5701 S (aux_sym_10453 (Fintype.card ι + 1)) i] : aux_sym_5701 S (aux_sym_10453 (Fintype.card (Option ι))) i :=
  .aux_sym_9211 (x := x) fun _ h => (Fintype.card_option (α := ι)).trans_le h
instance aux_sym_5701.aux_sym_4613 {n a : ℕ} [aux_sym_5701 S (aux_sym_10453 n) i] : aux_sym_5701 S (auxDef_4254 fun c => n ≤ c + a) i := .aux_sym_9211 (T := aux_sym_10453 n) fun _ h _ m => le_add_right (le_trans h m)
instance aux_sym_5701.aux_lem_1546 {a b : ℤ} [x : aux_sym_5701 S (aux_sym_10453 (a.natAbs * b.natAbs)) i] : aux_sym_5701 S (aux_sym_10453 (a * b)) i := .aux_sym_9211 (x := x) fun _ h => (Int.natAbs_mul a b).trans_le h
instance aux_sym_5701.h_step_7671 {a : ℕ} [x : aux_sym_5701 S (aux_sym_10453 a) i] : aux_sym_5701 S (aux_sym_10453 (no_index (OfNat.ofNat a : ℤ))) i := x
theorem aux_sym_2672 (q : ℚ) : |q| ≤ q.num.natAbs := by
  rw [Rat.abs_def, Rat.divInt_eq_div]
  exact div_le_self (by positivity) (by exact_mod_cast q.den_pos)
instance aux_sym_5701.h_step_24787 {q : ℚ} [aux_sym_5701 S (aux_sym_10453 q) i] : aux_sym_5701 S (aux_sym_10453 ⌈q⌉₊) i := .aux_sym_9211 (T := aux_sym_10453 q) fun _ h =>
  Nat.ceil_le.2 ((le_abs_self q).trans ((aux_sym_2672 q).trans (Nat.cast_le.2 h.1)))
instance aux_sym_5701.aux_sym_4062 {q : ℚ} [aux_sym_5701 S (aux_sym_10453 q) i] : aux_sym_5701 S (aux_sym_10453 (q : ℝ)) i := .aux_sym_9211 (T := aux_sym_10453 q) fun R h =>
  show |(q : ℝ)| ≤ R by exact_mod_cast (aux_sym_2672 q).trans (Nat.cast_le.2 h.1)
instance aux_sym_5701.aux_sym_3692 {p q : ℚ} [aux_sym_5701 S (aux_sym_10453 p) i] [aux_sym_5701 S (aux_sym_10453 q) j] : aux_sym_5701 S (aux_sym_10453 (p * q)) (Nat.add 1 (Nat.add i j)) := .aux_sym_3485 (T := aux_sym_10453 p) (U := aux_sym_10453 q) fun R h h' =>
  ⟨le_trans (by rw [Rat.mul_num]; exact (Int.natAbs_ediv_le_natAbs _ _).trans (Int.natAbs_mul _ _).le) ((Nat.mul_le_mul h.1 h'.1).trans (aux_sym_9569 R).2.1),
    (Nat.le_of_dvd (Nat.mul_pos p.den_pos q.den_pos) (Rat.mul_den_dvd p q)).trans ((Nat.mul_le_mul h.2 h'.2).trans (aux_sym_9569 R).2.1)⟩
theorem aux_decl_379 (c : ℕ → ℕ) (n : ℕ) : aux_sym_2678 (aux_sym_10453 ((Finset.range (n + 1)).sup c)) 0 aux_sym_10453 (· ∈ upperBounds (c '' Set.Iic n)) :=
  ⟨(Finset.range (n + 1)).sup c, by rintro _ ⟨m, l, rfl⟩; exact Finset.le_sup (Finset.mem_range.2 (Nat.lt_succ_of_le l))⟩
theorem aux_lem_30446 {P : ℕ → ℕ → Prop} (h : ∀ m, aux_sym_2678 (aux_sym_10453 m) k aux_sym_10453 (P m)) (n : ℕ) : aux_sym_2678 (aux_sym_10453 n) k aux_sym_10453 fun c₀ => ∀ m ≤ n, ∃ c ≤ c₀, P m c := by
  choose c b hc using fun m => (h m).ex
  exact .intro ((Finset.range (n + 1)).sup c) (b := ⟨fun R s => Finset.sup_le fun m l => (b m).le R
    ((Nat.le_of_lt_succ (Finset.mem_range.1 l)).trans s)⟩) fun m l => ⟨c m, Finset.le_sup (Finset.mem_range.2 (by omega)), hc m⟩
theorem aux_sym_2678.aux_sym_4208 (f : ∀ c, P c → Q c) (h : aux_sym_2678 S k F P) : ∃ c, Q c := h.aux_sym_6542.imp f
theorem aux_sym_2678.le {b : ℕ} {P : ℕ → Prop} (h : ∃ c ≤ b, P c) : aux_sym_2678 (aux_sym_10453 b) 0 aux_sym_10453 P := let ⟨c, l, h⟩ := h; .intro c (b := .aux_sym_3724 l) h
theorem aux_lem_19718 (R : ℕ) : aux_sym_6058 (aux_sym_8743 2 R) := (aux_sym_5701.aux_lem_283 (S := .top) (a := 65536)).le R trivial
theorem aux_sym_4136 (j R : ℕ) : A j R ≤ aux_sym_8743 j R := Monotone.iterate_le_of_le (ack_mono_right 6) Sc.le j R
theorem aux_sym_2678.aux_sym_7269 (o : ∃ c, P c) (h : ∀ R, aux_sym_6058 R → S.p R → ∃ c, (F c).p (aux_sym_8743 j R) ∧ P c) : aux_sym_2678 S (Nat.add j 2) F P :=
  .aux_decl_157 o fun R s => aux_eq_lem_5506 j 2 R ▸ h _ (aux_lem_19718 R) (S.mono s (aux_le_lem_2368 2 R))
theorem aux_sym_2678.aux_sym_1392 (o : ∃ c, P c) (h : ∀ R, aux_sym_6058 R → S.p R → ∃ c, (F c).p (A j R) ∧ P c) : aux_sym_2678 S (Nat.add j 2) F P :=
  .aux_sym_7269 o fun R b s => (h R b s).imp fun c x => ⟨(F c).mono x.1 (aux_sym_4136 j R), x.2⟩
theorem aux_sym_5800.aux_decl_157 {f : ℕ → ℕ} (h : ∃ c, ∀ X, 2 ≤ X → f X ≤ X ^ c) : aux_sym_5800 f := aux_lem_7949 h
theorem aux_le_lem_4274 (x : ℝ) : aux_sym_2678 (aux_sym_10453 x) 0 aux_sym_10453 fun n : ℕ => x ≤ n := ⟨⌈x⌉₊, Nat.le_ceil x⟩
theorem aux_lt_lem_62 (x : ℝ) : aux_sym_2678 (aux_sym_10453 x) 9 aux_sym_10453 fun n : ℕ => x < n := ⟨⌈x⌉₊ + 1, (Nat.le_ceil x).trans_lt (by simp)⟩
theorem aux_lt_lem_556 (x : ℝ) : aux_sym_2678 (aux_sym_10453 x) 0 aux_sym_10453 fun n : ℕ => x < 2 ^ n := ⟨⌈x⌉₊, (Nat.le_ceil x).trans_lt (by exact_mod_cast Nat.lt_two_pow_self)⟩
def AuxNs1460 (k : ℕ) (S : AuxStruct232) (P : ℕ → Prop) : Prop := aux_sym_2678 S k aux_sym_10453 fun M₀ : ℕ => 0 < M₀ ∧ ∀ M, 0 < M → M₀ ∣ M → P M
theorem AuxNs1460.aux_decl_400 {P Q : ℕ → Prop} (a : AuxNs1460 i S P) (b : AuxNs1460 j T Q) : AuxNs1460 (Nat.add 1 (Nat.add i j)) (S.aux_decl_400 T) fun M => P M ∧ Q M := by
  obtain ⟨x, u, x0, a⟩ := a.ex
  obtain ⟨y, v, aux_sym_3129, b⟩ := b.ex
  have : aux_sym_5701 (S.aux_decl_400 T) (aux_sym_10453 x) i := ⟨fun R s => u.le R s.1⟩
  have : aux_sym_5701 (S.aux_decl_400 T) (aux_sym_10453 y) j := ⟨fun R s => v.le R s.2⟩
  exact .intro (x * y) (b := ⟨(aux_sym_5701.mul (i := i) (j := j)).le⟩) ⟨Nat.mul_pos x0 aux_sym_3129, fun M m d =>
    ⟨a M m ((Nat.dvd_mul_right x y).trans d), b M m ((Nat.dvd_mul_left y x).trans d)⟩⟩
def auxDef_12687 : Prop := ∀ g, aux_sym_2678 (aux_sym_10453 g) (aux_sym_326 1) aux_sym_9554 (aux_sym_2926 fun h : aux_sym_9078.auxDef_12687 => h g)
def auxDef_369 : Prop := ∀ g (c : ℝ), 0 < c → AuxNs1460 (aux_sym_326 1) ((aux_sym_10453 g).aux_decl_400 (aux_sym_9554 c)) fun M => 4 ∣ M ∧ ∃ 𝒯, aux_sym_9078.Base g M c 𝒯
def auxDef_7294 : Prop := ∀ g, AuxNs1460 (aux_sym_326 1) (aux_sym_10453 g) (aux_sym_386 fun h : aux_sym_9078.auxDef_7294 => h g)
def auxDef_1590 : Prop := ∀ g, AuxNs1460 (aux_sym_326 1) (aux_sym_10453 g) (aux_sym_386 fun h : aux_sym_9078.auxDef_1590 => h g)
def aux_sym_6091 : Prop := ∀ g, AuxNs1460 (aux_sym_326 1) (aux_sym_10453 g) fun M => aux_sym_2678 ((aux_sym_10453 g).aux_decl_400 (aux_sym_10453 M)) (aux_sym_326 1) aux_sym_10453 (aux_sym_3259 (fun h : aux_sym_9078.aux_sym_7320.aux_sym_6091 => h g) M)
instance auxDef_12687.coe : Coe auxDef_12687 aux_sym_9078.auxDef_12687 := ⟨fun h g => (h g).aux_sym_6542⟩
instance auxDef_369.coe : Coe auxDef_369 aux_sym_9078.auxDef_369 := ⟨fun h g c p => (h g c p).aux_sym_6542⟩
instance auxDef_1590.coe : Coe auxDef_1590 aux_sym_9078.auxDef_1590 := ⟨fun h g => (h g).aux_sym_6542⟩
end aux_sym_4729.aux_sym_10314
