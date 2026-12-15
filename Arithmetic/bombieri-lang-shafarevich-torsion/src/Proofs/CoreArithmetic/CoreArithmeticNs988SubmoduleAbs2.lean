import Proofs.PolynomialRings.PolynomialRingsNs1080Abs184
set_option autoImplicit false

noncomputable section
namespace PolynomialRingsNs1080.CoreArithmeticNs988
open CoreArithmeticNs1040
theorem submoduleAbsDef_2 : Primrec₂ fun a _ : ℕ => 2 * a := (Primrec.nat_double.comp Primrec.fst).to₂
theorem core_arithmetic_eq_lem_192 : Primrec₂ fun a _ : ℕ => 2 * a + 1 := (Primrec.nat_double_succ.comp Primrec.fst).to₂
theorem core_arithmetic_ne_zero_lem_70 : Primrec₂ fun a _ : ℕ => a.unpair.2 := (Primrec.snd.comp (Primrec.unpair.comp Primrec.fst)).to₂
theorem matrix_linear_le_lem_512 : Primrec₂ fun a i : ℕ => Nat.pair a.unpair.1 i := (Primrec₂.natPair.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.fst)) Primrec.snd).to₂
theorem core_arithmetic_iff_lem_736 {f : ℕ → ℕ} (h : Primrec f) : Primrec₂ fun a _ : ℕ => f a := (h.comp Primrec.fst).to₂

section
variable {σ : Type} {L : σ → Type} {Γ : List σ} {φ ψ : ∀ M : CoreArithmeticNs1754 L, ConvexMeasureNs1330 M Γ → Prop} {s s' s'' : σ}
theorem polynomial_rings_eq_lem_78 (h : PolynomialRingsNs1076 Γ φ) (e : ∀ M x, φ M x ↔ ψ M x) : PolynomialRingsNs1076 Γ ψ := (funext fun M => funext fun x => propext (e M x) : φ = ψ) ▸ h
theorem core_arithmetic_iff_lem_296 (h : PolynomialRingsNs1076 Γ φ) (h' : PolynomialRingsNs1076 Γ ψ) : PolynomialRingsNs1076 Γ fun M x => φ M x → ψ M x :=
  polynomial_rings_eq_lem_78 (h.and h'.not).not fun _ _ => ⟨fun u a => by_contra fun b => u ⟨a, b⟩, fun u a => a.2 (u a.1)⟩
theorem core_arithmetic_iff_lem_786 (h : PolynomialRingsNs1076 Γ φ) (h' : PolynomialRingsNs1076 Γ ψ) : PolynomialRingsNs1076 Γ fun M x => φ M x ↔ ψ M x := polynomial_rings_eq_lem_78 ((core_arithmetic_iff_lem_296 h h').and (core_arithmetic_iff_lem_296 h' h)) fun _ _ => iff_def.symm
theorem submodule_le_lem_96 {χ : ∀ M : CoreArithmeticNs1754 L, ConvexMeasureNs1330 M (s :: Γ) → Prop} (h : PolynomialRingsNs1076 (s :: Γ) χ) : PolynomialRingsNs1076 Γ fun M e => ∃ x : M.T s, χ M (x, e) := polynomial_rings_eq_lem_78 h.not.all.not fun _ _ => not_forall_not
theorem ev {χ : ∀ M : CoreArithmeticNs1754 L, ConvexMeasureNs1330 M [] → Prop} (h : PolynomialRingsNs1076 [] χ) (t : χ (CoreArithmeticNs2152 L) ()) : PolynomialRingsNs1928 fun M => χ M () := ⟨χ, h, t, fun _ u => u⟩
theorem artin_galois_eq_zero_lem : WittSubspaceNs282 (s :: Γ) s fun (_ : CoreArithmeticNs1754 L) e => e.1 := .hd Γ s
theorem matrix_linear_ne_zero_lem_16 : WittSubspaceNs282 (s' :: s :: Γ) s fun (_ : CoreArithmeticNs1754 L) e => e.2.1 := WittSubspaceNs282.IsMatrixLinearExistsPred212 s' (artin_galois_eq_zero_lem (L := L) (Γ := Γ) (s := s))
theorem matrix_linear_lt_lem_10 : WittSubspaceNs282 (s'' :: s' :: s :: Γ) s fun (_ : CoreArithmeticNs1754 L) e => e.2.2.1 := WittSubspaceNs282.IsMatrixLinearExistsPred212 s'' (matrix_linear_ne_zero_lem_16 (L := L) (Γ := Γ) (s := s) (s' := s'))
end

abbrev R (M : MatrixLinearNs1644) (φ : ArtinGaloisNs1316) : M.T .n → M.T .e → Prop := M.matrix_linear_iff_lem_120 (a := .n) (b := .e) (φ.IsSaturated ℂ)
abbrev A (M : MatrixLinearNs1644) : M.T .e → M.T .n → M.T .k := M.ap (a := .e) (b := .n) (c := .k) fun e i => e i
abbrev N (M : MatrixLinearNs1644) (f : ℕ → ℕ → ℕ) : M.T .n → M.T .n → M.T .n := M.ap (a := .n) (b := .n) (c := .n) f
abbrev I (M : MatrixLinearNs1644) : M.T .e → M.T .e → M.T .e := M.ap (a := .e) (b := .e) (c := .e) (absDef_184 (α := ℂ))
abbrev S (M : MatrixLinearNs1644) (r : ℕ → ℕ → ℕ) : M.T .n → M.T .e → M.T .e := M.ap (a := .n) (b := .e) (c := .e) fun (n : ℕ) (e : E) (i : ℕ) => e (r n i)
section
variable {Γ : List AbsAbsVariant} {t t' : ∀ M : MatrixLinearNs1644, ConvexMeasureNs1330 M Γ → M.T .n} {u u' : ∀ M : MatrixLinearNs1644, ConvexMeasureNs1330 M Γ → M.T .e}
theorem artinGaloisDef_1580 (φ : ArtinGaloisNs1316) (h : WittSubspaceNs282 Γ .n t) (h' : WittSubspaceNs282 Γ .e u) : PolynomialRingsNs1076 Γ fun M x => R M φ (t M x) (u M x) := PolynomialRingsNs1076.matrix_linear_iff_lem_120 _ h h'
theorem artinGaloisDef_970 (h : WittSubspaceNs282 Γ .e u) (h' : WittSubspaceNs282 Γ .n t) : WittSubspaceNs282 Γ .k fun M x => A M (u M x) (t M x) := WittSubspaceNs282.ap _ h h'
theorem core_arithmetic_eq_lem_25240 (f : ℕ → ℕ → ℕ) (h : WittSubspaceNs282 Γ .n t) (h' : WittSubspaceNs282 Γ .n t') : WittSubspaceNs282 Γ .n fun M x => N M f (t M x) (t' M x) := WittSubspaceNs282.ap _ h h'
theorem core_arithmetic_eq_lem_5630 (h : WittSubspaceNs282 Γ .e u) (h' : WittSubspaceNs282 Γ .e u') : WittSubspaceNs282 Γ .e fun M x => I M (u M x) (u' M x) := WittSubspaceNs282.ap _ h h'
theorem coeffSumDef_6 (r : ℕ → ℕ → ℕ) (h : WittSubspaceNs282 Γ .n t) (h' : WittSubspaceNs282 Γ .e u) : WittSubspaceNs282 Γ .e fun M x => S M r (t M x) (u M x) := WittSubspaceNs282.ap _ h h'
theorem absDef_12 : WittSubspaceNs282 Γ .n fun (M : MatrixLinearNs1644) _ => val_iff_lem_8 M 0 := WittSubspaceNs282.matrix_linear_le_lem_368 (MatrixLinearNs2678 := MatrixLinearNs2678) Γ .n (0 : ℕ)
theorem lin_indep_iff_of_mvpoly_poly_lem : WittSubspaceNs282 Γ .n fun (M : MatrixLinearNs1644) _ => val_iff_lem_8 M 1 := (core_arithmetic_eq_lem_25240 (fun a _ => a + 1) (absDef_12 (Γ := Γ)) absDef_12 :)
theorem matrix_linear_iff_of_mvpoly_poly_lem_2 : WittSubspaceNs282 Γ .n fun (M : MatrixLinearNs1644) _ => val_iff_lem_8 M 2 := (core_arithmetic_eq_lem_25240 (fun a _ => a + 1) (lin_indep_iff_of_mvpoly_poly_lem (Γ := Γ)) lin_indep_iff_of_mvpoly_poly_lem :)
end
theorem polynomial_rings_prop_lem_664 (φ : ArtinGaloisNs1316) {χ : ∀ M : MatrixLinearNs1644, ConvexMeasureNs1330 M [AbsAbsVariant.e, AbsAbsVariant.n] → Prop} (h : PolynomialRingsNs1076 [AbsAbsVariant.e, AbsAbsVariant.n] χ) (t : ∀ (a : ℕ) (e : E), φ.IsSaturated ℂ a e ↔ χ (CoreArithmeticNs2152 MatrixLinearNs2678) (e, a, ())) :
    PolynomialRingsNs1928 fun M : MatrixLinearNs1644 => ∀ x e, R M φ x e ↔ χ M (e, x, ()) := (ev (core_arithmetic_iff_lem_786 (artinGaloisDef_1580 φ matrix_linear_ne_zero_lem_16 artin_galois_eq_zero_lem) h).all.all t).mono fun _ u => u

theorem core_arithmetic_eq_lem_14136 {α : Type} (e e' : ℕ → α) (i : ℕ) : absDef_184 e e' (2 * i) = e i := by
  rw [absDef_184, if_pos (Nat.mul_mod_right 2 i), Nat.mul_div_cancel_left i two_pos]
theorem core_arithmetic_lt_lem_670 {α : Type} (e e' : ℕ → α) (i : ℕ) : absDef_184 e e' (2 * i + 1) = e' i := by
  rw [absDef_184, if_neg (by omega), show (2 * i + 1) / 2 = i by omega]
theorem core_arithmetic_iff_lem_946 {α : Type} {e e' v v' : ℕ → α} {m : ℕ} (h : ∀ i < m, e i = v i) (h' : ∀ i < m, e' i = v' i) : ∀ i < m, absDef_184 e e' i = absDef_184 v v' i := fun i l => by
  rw [absDef_184, absDef_184, h _ ((Nat.div_le_self i 2).trans_lt l), h' _ ((Nat.div_le_self i 2).trans_lt l)]

theorem fin (K : Type) [Field K] (φ : ArtinGaloisNs1316) : ∀ n, ∃ m, ∀ e v : ℕ → K, (∀ i < m, e i = v i) → (φ.IsSaturated K n e ↔ φ.IsSaturated K n v) := by
  induction φ with
  | add => exact fun n => ⟨3, fun e v h => show e 0 + e 1 = e 2 ↔ v 0 + v 1 = v 2 by rw [h 0 (by omega), h 1 (by omega), h 2 (by omega)]⟩
  | mul => exact fun n => ⟨3, fun e v h => show e 0 * e 1 = e 2 ↔ v 0 * v 1 = v 2 by rw [h 0 (by omega), h 1 (by omega), h 2 (by omega)]⟩
  | one => exact fun n => ⟨1, fun e v h => show e 0 = 1 ↔ v 0 = 1 by rw [h 0 (by omega)]⟩
  | not φ ih => exact fun n => (ih n).imp fun m a e v h => not_congr (a e v h)
  | and φ ψ ih ih' =>
    intro n
    obtain ⟨m, a⟩ := ih n
    obtain ⟨m', b⟩ := ih' n
    exact ⟨m + m', fun e v h => and_congr (a e v fun i l => h i (by omega)) (b e v fun i l => h i (by omega))⟩
  | ex φ ih => exact fun n => (ih n).imp fun m a e v h => exists_congr fun e' => a _ _ (core_arithmetic_iff_lem_946 h fun _ _ => rfl)
  | all φ ih =>
    intro n
    choose m a using ih
    exact ⟨(Finset.range n.unpair.2).sup fun j => m (Nat.pair n.unpair.1 j), fun e v h => forall₂_congr fun j l => a _ e v fun i u =>
      h i (u.trans_le (Finset.le_sup (f := fun j => m (Nat.pair n.unpair.1 j)) (Finset.mem_range.2 l)))⟩
  | core_arithmetic_eq_lem_22754 f r hf hr φ ih =>
    intro n
    obtain ⟨m, a⟩ := ih (f n)
    exact ⟨(Finset.range m).sup (r n) + 1, fun e v h => a _ _ fun i l => h _ (Nat.lt_succ_of_le (Finset.le_sup (f := r n) (Finset.mem_range.2 l)))⟩

theorem core_arithmetic_eq_lem_3862 (rep : IsPolynomialRingsEqPred18) : PolynomialRingsNs1928 fun M : MatrixLinearNs1644 => ∀ e e', polynomial_rings_eq_lem_1228 M (I M e e') = absDef_184 (polynomial_rings_eq_lem_1228 M e) (polynomial_rings_eq_lem_1228 M e') := by
  have s : PolynomialRingsNs1928 fun M : MatrixLinearNs1644 => ∀ e e' x, A M (I M e e') (N M (fun a _ => 2 * a) x x) = A M e x ∧ A M (I M e e') (N M (fun a _ => 2 * a + 1) x x) = A M e' x :=
    (ev (L := MatrixLinearNs2678) ((PolynomialRingsNs1076.eq (Γ := [AbsAbsVariant.n, AbsAbsVariant.e, AbsAbsVariant.e]) (artinGaloisDef_970 (core_arithmetic_eq_lem_5630 matrix_linear_lt_lem_10 matrix_linear_ne_zero_lem_16) (core_arithmetic_eq_lem_25240 (fun a _ => 2 * a) artin_galois_eq_zero_lem artin_galois_eq_zero_lem)) (artinGaloisDef_970 matrix_linear_lt_lem_10 artin_galois_eq_zero_lem)).and
      (PolynomialRingsNs1076.eq (artinGaloisDef_970 (core_arithmetic_eq_lem_5630 matrix_linear_lt_lem_10 matrix_linear_ne_zero_lem_16) (core_arithmetic_eq_lem_25240 (fun a _ => 2 * a + 1) artin_galois_eq_zero_lem artin_galois_eq_zero_lem)) (artinGaloisDef_970 matrix_linear_ne_zero_lem_16 artin_galois_eq_zero_lem))).all.all.all fun (e e' : E) (x : ℕ) => ⟨core_arithmetic_eq_lem_14136 e e' x, core_arithmetic_lt_lem_670 e e' x⟩).mono fun _ u => u
  refine (s.core_arithmetic_eq_lem_264 ((rep.1 _ submoduleAbsDef_2).core_arithmetic_eq_lem_264 (rep.1 _ core_arithmetic_eq_lem_192))).mono fun M h e e' => funext fun i => ?_
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' i
  · rw [core_arithmetic_eq_lem_14136]
    exact (congrArg (A M (I M e e')) (h.2.1 j j)).symm.trans (h.1 e e' _).1
  · rw [core_arithmetic_lt_lem_670]
    exact (congrArg (A M (I M e e')) (h.2.2 j j)).symm.trans (h.1 e e' _).2

theorem artinGaloisDef_478 (rep : IsPolynomialRingsEqPred18) {r : ℕ → ℕ → ℕ} (hr : Primrec₂ r) : PolynomialRingsNs1928 fun M : MatrixLinearNs1644 => ∀ a e, polynomial_rings_eq_lem_1228 M (S M r (val_iff_lem_8 M a) e) = fun i => polynomial_rings_eq_lem_1228 M e (r a i) := by
  have s : PolynomialRingsNs1928 fun M : MatrixLinearNs1644 => ∀ x e y, A M (S M r x e) y = A M e (N M r x y) :=
    (ev (L := MatrixLinearNs2678) (PolynomialRingsNs1076.eq (Γ := [AbsAbsVariant.n, AbsAbsVariant.e, AbsAbsVariant.n]) (artinGaloisDef_970 (coeffSumDef_6 r matrix_linear_lt_lem_10 matrix_linear_ne_zero_lem_16) artin_galois_eq_zero_lem) (artinGaloisDef_970 matrix_linear_ne_zero_lem_16 (core_arithmetic_eq_lem_25240 r matrix_linear_lt_lem_10 artin_galois_eq_zero_lem))).all.all.all fun _ _ _ => rfl).mono fun _ u => u
  exact (s.core_arithmetic_eq_lem_264 (rep.1 r hr)).mono fun M h a e => funext fun i => (h.1 _ e _).trans (congrArg (A M e) (h.2 a i))

theorem abs_eq_lem_382 : IsPolynomialRingsEqPred808 := by
  intro rep polynomialRingsDef_528 φ
  induction φ with
  | add =>
    exact (polynomial_rings_prop_lem_664 .add (PolynomialRingsNs1076.eq (WittSubspaceNs282.ap (c := AbsAbsVariant.k) (fun x y : ℂ => x + y) (artinGaloisDef_970 artin_galois_eq_zero_lem absDef_12) (artinGaloisDef_970 artin_galois_eq_zero_lem lin_indep_iff_of_mvpoly_poly_lem)) (artinGaloisDef_970 artin_galois_eq_zero_lem matrix_linear_iff_of_mvpoly_poly_lem_2)) fun _ _ => Iff.rfl).mono fun M h F f a e =>
      (h _ e).trans (Eq.congr_left (f.1 (polynomial_rings_eq_lem_1228 M e 0) (polynomial_rings_eq_lem_1228 M e 1)).symm)
  | mul =>
    exact (polynomial_rings_prop_lem_664 .mul (PolynomialRingsNs1076.eq (WittSubspaceNs282.ap (c := AbsAbsVariant.k) (fun x y : ℂ => x * y) (artinGaloisDef_970 artin_galois_eq_zero_lem absDef_12) (artinGaloisDef_970 artin_galois_eq_zero_lem lin_indep_iff_of_mvpoly_poly_lem)) (artinGaloisDef_970 artin_galois_eq_zero_lem matrix_linear_iff_of_mvpoly_poly_lem_2)) fun _ _ => Iff.rfl).mono fun M h F f a e =>
      (h _ e).trans (Eq.congr_left (f.2.1 (polynomial_rings_eq_lem_1228 M e 0) (polynomial_rings_eq_lem_1228 M e 1)).symm)
  | one => exact (polynomial_rings_prop_lem_664 .one (PolynomialRingsNs1076.eq (artinGaloisDef_970 artin_galois_eq_zero_lem absDef_12) (WittSubspaceNs282.matrix_linear_le_lem_368 _ AbsAbsVariant.k (1 : ℂ))) fun _ _ => Iff.rfl).mono fun M h F f a e => (h _ e).trans (Eq.congr_right f.2.2.symm)
  | not φ ih => exact ((polynomial_rings_prop_lem_664 φ.not (PolynomialRingsNs1076.not (artinGaloisDef_1580 φ matrix_linear_ne_zero_lem_16 artin_galois_eq_zero_lem)) fun _ _ => Iff.rfl).core_arithmetic_eq_lem_264 ih).mono fun M h F f a e => (h.1 _ e).trans (not_congr (h.2 F f a e))
  | and φ ψ ih ih' =>
    exact ((polynomial_rings_prop_lem_664 (φ.and ψ) (PolynomialRingsNs1076.and (artinGaloisDef_1580 φ matrix_linear_ne_zero_lem_16 artin_galois_eq_zero_lem) (artinGaloisDef_1580 ψ matrix_linear_ne_zero_lem_16 artin_galois_eq_zero_lem)) fun _ _ => Iff.rfl).core_arithmetic_eq_lem_264 (ih.core_arithmetic_eq_lem_264 ih')).mono fun M h F f a e =>
      (h.1 _ e).trans (and_congr (h.2.1 F f a e) (h.2.2 F f a e))
  | ex φ ih =>
    refine ((polynomial_rings_prop_lem_664 φ.ex (submodule_le_lem_96 (s := AbsAbsVariant.e) (artinGaloisDef_1580 φ matrix_linear_lt_lem_10 (core_arithmetic_eq_lem_5630 matrix_linear_ne_zero_lem_16 artin_galois_eq_zero_lem))) fun _ _ => Iff.rfl).core_arithmetic_eq_lem_264 (ih.core_arithmetic_eq_lem_264 ((core_arithmetic_eq_lem_3862 rep).core_arithmetic_eq_lem_264 polynomialRingsDef_528))).mono fun M h F f a e => (h.1 _ e).trans ?_
    obtain ⟨m, hm⟩ := @fin _ F φ a
    have k : ∀ e', R M φ (val_iff_lem_8 M a) (I M e e') ↔ @ArtinGaloisNs1316.IsSaturated _ F φ a (absDef_184 (polynomial_rings_eq_lem_1228 M e) (polynomial_rings_eq_lem_1228 M e')) := fun e' => by
      rw [← h.2.2.1 e e']
      exact h.2.1 F f a _
    refine ⟨fun ⟨e', u⟩ => ⟨_, (k e').1 u⟩, fun ⟨v, u⟩ => ?_⟩
    obtain ⟨e', he⟩ := h.2.2.2.2 v m
    exact ⟨e', (k e').2 ((hm _ _ (core_arithmetic_iff_lem_946 (fun _ _ => rfl) he)).2 u)⟩
  | all φ ih =>
    refine ((polynomial_rings_prop_lem_664 φ.all (PolynomialRingsNs1076.all (s := AbsAbsVariant.n) (core_arithmetic_iff_lem_296 (PolynomialRingsNs1076.matrix_linear_iff_lem_120 (a := AbsAbsVariant.n) (b := AbsAbsVariant.n) (fun x y : ℕ => x < y) artin_galois_eq_zero_lem (core_arithmetic_eq_lem_25240 (fun a _ => a.unpair.2) matrix_linear_lt_lem_10 matrix_linear_lt_lem_10))
      (artinGaloisDef_1580 φ (core_arithmetic_eq_lem_25240 (fun a i => Nat.pair a.unpair.1 i) matrix_linear_lt_lem_10 artin_galois_eq_zero_lem) matrix_linear_ne_zero_lem_16))) fun _ _ => Iff.rfl).core_arithmetic_eq_lem_264 (ih.core_arithmetic_eq_lem_264 (rep.2.core_arithmetic_eq_lem_264 ((rep.1 _ core_arithmetic_ne_zero_lem_70).core_arithmetic_eq_lem_264 (rep.1 _ matrix_linear_le_lem_512))))).mono
        fun M h F f a e => (h.1 _ e).trans ?_
    have l : ∀ y, M.matrix_linear_iff_lem_120 (a := .n) (b := .n) (fun x y : ℕ => x < y) y (N M (fun a _ => a.unpair.2) (val_iff_lem_8 M a) (val_iff_lem_8 M a)) ↔ ∃ i < a.unpair.2, y = val_iff_lem_8 M i := fun y =>
      (iff_of_eq (congrArg (M.matrix_linear_iff_lem_120 (a := .n) (b := .n) (fun x y : ℕ => x < y) y) (h.2.2.2.1 a a))).trans (h.2.2.1 y _)
    have k : ∀ i, R M φ (N M (fun a i => Nat.pair a.unpair.1 i) (val_iff_lem_8 M a) (val_iff_lem_8 M i)) e ↔ @ArtinGaloisNs1316.IsSaturated _ F φ (Nat.pair a.unpair.1 i) (polynomial_rings_eq_lem_1228 M e) := fun i =>
      (iff_of_eq (congrArg (fun x => R M φ x e) (h.2.2.2.2 a i))).trans (h.2.1 F f _ e)
    refine ⟨fun u i b => (k i).1 (u _ ((l _).2 ⟨i, b, rfl⟩)), fun u y b => ?_⟩
    obtain ⟨i, c, rfl⟩ := (l y).1 b
    exact (k i).2 (u i c)
  | core_arithmetic_eq_lem_22754 g r hg hr φ ih =>
    refine ((polynomial_rings_prop_lem_664 (.core_arithmetic_eq_lem_22754 g r hg hr φ) (artinGaloisDef_1580 φ (core_arithmetic_eq_lem_25240 (fun a _ => g a) matrix_linear_ne_zero_lem_16 matrix_linear_ne_zero_lem_16) (coeffSumDef_6 r matrix_linear_ne_zero_lem_16 artin_galois_eq_zero_lem)) fun _ _ => Iff.rfl).core_arithmetic_eq_lem_264 (ih.core_arithmetic_eq_lem_264 ((artinGaloisDef_478 rep hr).core_arithmetic_eq_lem_264 (rep.1 _ (core_arithmetic_iff_lem_736 hg))))).mono
      fun M h F f a e => (h.1 _ e).trans ?_
    exact (iff_of_eq (congrArg (fun x => R M φ x (S M r (val_iff_lem_8 M a) e)) (h.2.2.2 a a))).trans ((h.2.1 F f _ _).trans
      (iff_of_eq (congrArg (@ArtinGaloisNs1316.IsSaturated _ F φ (g a)) (h.2.2.1 a e))))
end PolynomialRingsNs1080.CoreArithmeticNs988
