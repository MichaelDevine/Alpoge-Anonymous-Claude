import Proofs.PolynomialRings.PolynomialRingsNs490PolynomialRingsEqPart2
noncomputable section
namespace Arithmetic2.EffectiveForm.PolynomialRingsNs490
open Arithmetic2.EffectiveForm MvPolynomial SearchHeights Encodable
open scoped Classical

variable {G : ℕ → ℕ}

theorem polynomial_rings_eq_lem_618 (L : CardMvpolyPolyStruct G) {Γ : ComplexAnalyticNs64} (p : Γ.P → Prop) : PolynomialRingsNs30 Γ fun π _ => p π :=
  ⟨fun _ => G 0, .const _, fun π => ⟨fun _ => p π, L.pure _ _ 0, fun _ _ _ => Iff.rfl⟩⟩

theorem polynomial_rings_eq_lem_7018 (hG : ArtinGaloisNs2378 G) (L : CardMvpolyPolyStruct G) {Γ : ComplexAnalyticNs64} {R : ∀ π, Γ.X π → Prop} (h : PolynomialRingsNs30 Γ R) :
    PolynomialRingsNs30 Γ fun π x => ¬R π x := by
  obtain ⟨c, hc, h⟩ := h
  refine ⟨fun π => G (c π), hG.comp hc, fun π => ?_⟩
  obtain ⟨R', d, e⟩ := h π
  exact ⟨fun y => ¬R' y, L.not _ _ _ d, fun x y r => not_congr (e x y r)⟩

theorem polynomial_rings_eq_lem_224 (hG : ArtinGaloisNs2378 G) (L : CardMvpolyPolyStruct G) {Γ : ComplexAnalyticNs64} {R S : ∀ π, Γ.X π → Prop} (h : PolynomialRingsNs30 Γ R) (h' : PolynomialRingsNs30 Γ S) :
    PolynomialRingsNs30 Γ fun π x => R π x ∧ S π x := by
  obtain ⟨c, hc, h⟩ := h
  obtain ⟨c', hc', h'⟩ := h'
  refine ⟨fun π => G (max (c π) (c' π) + 2), hG.comp ((hc.max hc').add (.const 2)), fun π => ?_⟩
  obtain ⟨R', d, e⟩ := h π
  obtain ⟨S', d', e'⟩ := h' π
  exact ⟨fun y => R' y ∧ S' y, polynomial_rings_eq_lem_1636 L (polynomial_rings_eq_lem_4156 d (le_max_left _ _)) (polynomial_rings_eq_lem_4156 d' (le_max_right _ _)),
    fun x y r => and_congr (e x y r) (e' x y r)⟩

theorem polynomial_rings_eq_lem_6158 (hG : ArtinGaloisNs2378 G) (L : CardMvpolyPolyStruct G) {Γ : ComplexAnalyticNs64} {R S : ∀ π, Γ.X π → Prop} (h : PolynomialRingsNs30 Γ R) (h' : PolynomialRingsNs30 Γ S) :
    PolynomialRingsNs30 Γ fun π x => R π x ∨ S π x :=
  (polynomial_rings_eq_lem_7018 hG L (polynomial_rings_eq_lem_224 hG L (polynomial_rings_eq_lem_7018 hG L h) (polynomial_rings_eq_lem_7018 hG L h'))).congr fun _ _ => by tauto

theorem polynomial_rings_eq_lem_3960 (hG : ArtinGaloisNs2378 G) (L : CardMvpolyPolyStruct G) {Γ : ComplexAnalyticNs64} {R S : ∀ π, Γ.X π → Prop} (h : PolynomialRingsNs30 Γ R) (h' : PolynomialRingsNs30 Γ S) :
    PolynomialRingsNs30 Γ fun π x => R π x → S π x :=
  (polynomial_rings_eq_lem_6158 hG L (polynomial_rings_eq_lem_7018 hG L h) h').congr fun _ _ => by tauto

theorem polynomial_rings_iff_lem_496 (hG : ArtinGaloisNs2378 G) (L : CardMvpolyPolyStruct G) {Γ : ComplexAnalyticNs64} {R S : ∀ π, Γ.X π → Prop} (h : PolynomialRingsNs30 Γ R) (h' : PolynomialRingsNs30 Γ S) :
    PolynomialRingsNs30 Γ fun π x => R π x ↔ S π x :=
  (polynomial_rings_eq_lem_224 hG L (polynomial_rings_eq_lem_3960 hG L h h') (polynomial_rings_eq_lem_3960 hG L h' h)).congr fun _ _ => by tauto

theorem polynomial_rings_eq_lem_5166 (hG : ArtinGaloisNs2378 G) (L : CardMvpolyPolyStruct G) {Γ : ComplexAnalyticNs64} {J : Γ.P → Type} {R : ∀ π, Γ.X π → J π → Prop}
    (matrix_eq_zero_lem_168 : FewOptimal J) (h : PolynomialRingsNs30 (Γ.IsArtinGaloisLtPred2 J) fun p x => R p.1 x p.2) : PolynomialRingsNs30 Γ fun π x => ∀ j, R π x j := by
  obtain ⟨c, hc, h⟩ := h
  obtain ⟨c', hc', le⟩ := hc.ncard_eq_lem
  refine ⟨fun π => G (max (c' π) (Nat.card (J π))), hG.comp (hc'.max matrix_eq_zero_lem_168.2), fun π => ?_⟩
  have := matrix_eq_zero_lem_168.1 π
  choose R' d e using fun j : J π => h ⟨π, j⟩
  exact ⟨fun y => ∀ j, R' j y, L.all _ _ _ _ (le_max_right _ _) fun j =>
    polynomial_rings_eq_lem_4156 (d j) ((le π j).trans (le_max_left _ _)), fun x y r => forall_congr' fun j => e j x y r⟩

theorem polynomial_rings_exists_lem_392 (hG : ArtinGaloisNs2378 G) (L : CardMvpolyPolyStruct G) {Γ : ComplexAnalyticNs64} {J : Γ.P → Type} {R : ∀ π, Γ.X π → J π → Prop}
    (matrix_eq_zero_lem_168 : FewOptimal J) (h : PolynomialRingsNs30 (Γ.IsArtinGaloisLtPred2 J) fun p x => R p.1 x p.2) : PolynomialRingsNs30 Γ fun π x => ∃ j, R π x j :=
  (polynomial_rings_eq_lem_7018 hG L (polynomial_rings_eq_lem_5166 hG L matrix_eq_zero_lem_168 (polynomial_rings_eq_lem_7018 hG L h))).congr fun _ _ => not_forall_not.symm

theorem polynomial_rings_eq_lem_5614 {P : Type} [PolynomialRingsNs10 P] {n : P → ℕ} (hn : ArtinGaloisNs2378 n) :
    ArtinGaloisNs2378 fun p : (Σ π, Fin (n π + 1)) => p.2.val :=
  (hn.comp (ArtinGaloisNs2378.matrixDetDef ArtinGaloisNs2378.id')).core_arithmetic_le_lem_78 fun p => Nat.lt_succ_iff.mp p.2.isLt

theorem polynomial_rings_le_lem_1204 (hG : ArtinGaloisNs2378 G) (L : CardMvpolyPolyStruct G) {Γ : ComplexAnalyticNs64} {n : Γ.P → ℕ} {R : ∀ π, Γ.X π → ℕ → Prop} (hn : ArtinGaloisNs2378 n)
    (h : PolynomialRingsNs30 (Γ.IsArtinGaloisLtPred2 fun π => Fin (n π + 1)) fun p x => R p.1 x p.2.val) : PolynomialRingsNs30 Γ fun π x => ∀ j ≤ n π, R π x j :=
  (polynomial_rings_eq_lem_5166 hG L (FewOptimal.fin (hn.add (.const 1))) h).congr fun _ _ =>
    ⟨fun h j => h j.val (Nat.lt_succ_iff.mp j.isLt), fun h j hj => h ⟨j, Nat.lt_succ_of_le hj⟩⟩

theorem polynomial_rings_exists_lem_310 (hG : ArtinGaloisNs2378 G) (L : CardMvpolyPolyStruct G) {Γ : ComplexAnalyticNs64} {n : Γ.P → ℕ} {R : ∀ π, Γ.X π → ℕ → Prop} (hn : ArtinGaloisNs2378 n)
    (h : PolynomialRingsNs30 (Γ.IsArtinGaloisLtPred2 fun π => Fin (n π + 1)) fun p x => R p.1 x p.2.val) : PolynomialRingsNs30 Γ fun π x => ∃ j ≤ n π, R π x j :=
  (polynomial_rings_exists_lem_392 hG L (R := fun π x (j : Fin (n π + 1)) => R π x j.val) (FewOptimal.fin (hn.add (.const 1))) h).congr fun _ _ =>
    ⟨fun ⟨j, hj, h⟩ => ⟨⟨j, Nat.lt_succ_of_le hj⟩, h⟩, fun ⟨j, hj⟩ => ⟨j.val, Nat.lt_succ_iff.mp j.isLt, hj⟩⟩

theorem polynomial_rings_exists_lem_472 (hG : ArtinGaloisNs2378 G) (L : CardMvpolyPolyStruct G) {Γ : ComplexAnalyticNs64} {Y : ∀ π, Γ.X π → Type 1} {W : Γ.P → Type}
    {r : ∀ π x, Y π x → (W π → ℂ) → Prop} {hh : ∀ π x a, ∃ y, r π x a y} {R : ∀ π x, Y π x → Prop}
    (h1 : PolynomialRingsNs30 (Γ.abelian_heights_le_lem_14 W) fun π x => ∃ a, r π x.1 a x.2) (h2 : PolynomialRingsNs30 (Γ.ext Y W r hh) fun π x => R π x.1 x.2) :
    PolynomialRingsNs30 Γ fun π x => ∃ a, R π x a := by
  obtain ⟨c, hc, h1⟩ := h1
  obtain ⟨d, hd, h2⟩ := h2
  refine ⟨fun π => G (G (max (c π) (d π) + 2)), hG.comp (hG.comp ((hc.max hd).add (.const 2))), fun π => ?_⟩
  obtain ⟨ArtinGaloisNs1956, d1, e1⟩ := h1 π
  obtain ⟨ArtinGaloisNs2232, d2, e2⟩ := h2 π
  refine ⟨fun y => ∃ w, ArtinGaloisNs1956 (Sum.elim y w) ∧ ArtinGaloisNs2232 (Sum.elim y w),
    L.ex _ _ _ _ (polynomial_rings_eq_lem_1636 L (polynomial_rings_eq_lem_4156 d1 (le_max_left _ _)) (polynomial_rings_eq_lem_4156 d2 (le_max_right _ _))), fun x y hr => ?_⟩
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨w, hw⟩ := hh π x a
    exact ⟨w, (e1 (x, w) (Sum.elim y w) ⟨hr, rfl⟩).1 ⟨a, hw⟩, (e2 ⟨x, a⟩ (Sum.elim y w) ⟨hr, hw⟩).1 ha⟩
  · rintro ⟨w, hw1, core_arithmetic_exists_lem_718⟩
    obtain ⟨a, ha⟩ := (e1 (x, w) (Sum.elim y w) ⟨hr, rfl⟩).2 hw1
    exact ⟨a, (e2 ⟨x, a⟩ (Sum.elim y w) ⟨hr, ha⟩).2 core_arithmetic_exists_lem_718⟩

theorem polynomial_rings_eq_lem_1068 {Γ : ComplexAnalyticNs64} {Y : ∀ π, Γ.X π → Type 1} {W : Γ.P → Type}
    {r : ∀ π x, Y π x → (W π → ℂ) → Prop} {hh : ∀ π x a, ∃ y, r π x a y} {R : ∀ π x, Y π x → Prop}
    {R' : ∀ π, Γ.X π → (W π → ℂ) → Prop} (h : PolynomialRingsNs30 (Γ.abelian_heights_le_lem_14 W) fun π x => R' π x.1 x.2)
    (e : ∀ π x a y, r π x a y → (R π x a ↔ R' π x y)) : PolynomialRingsNs30 (Γ.ext Y W r hh) fun π x => R π x.1 x.2 := by
  obtain ⟨c, hc, h⟩ := h
  refine ⟨c, hc, fun π => ?_⟩
  obtain ⟨ArtinGaloisNs1956, d1, e1⟩ := h π
  exact ⟨ArtinGaloisNs1956, d1, fun x y hr => (e π x.1 x.2 _ hr.2).trans (e1 (x.1, y ∘ Sum.inr) y ⟨hr.1, rfl⟩)⟩

theorem polynomial_rings_exists_lem_124 (hG : ArtinGaloisNs2378 G) (L : CardMvpolyPolyStruct G) {Γ : ComplexAnalyticNs64} {W : Γ.P → Type} {R : ∀ π, Γ.X π → (W π → ℂ) → Prop}
    (h : PolynomialRingsNs30 (Γ.abelian_heights_le_lem_14 W) fun π x => R π x.1 x.2) : PolynomialRingsNs30 Γ fun π x => ∃ a, R π x a := by
  obtain ⟨c, hc, h⟩ := h
  refine ⟨fun π => G (c π), hG.comp hc, fun π => ?_⟩
  obtain ⟨R', d, e⟩ := h π
  exact ⟨fun y => ∃ w, R' (Sum.elim y w), L.ex _ _ _ _ d, fun x y r =>
    ⟨fun ⟨a, ha⟩ => ⟨a, (e (x, a) (Sum.elim y a) ⟨r, rfl⟩).1 ha⟩,
      fun ⟨w, hw⟩ => ⟨w, (e (x, w) (Sum.elim y w) ⟨r, rfl⟩).2 hw⟩⟩⟩

theorem polynomial_rings_eq_lem_4110 (hG : ArtinGaloisNs2378 G) (L : CardMvpolyPolyStruct G) {Γ : ComplexAnalyticNs64} {W : Γ.P → Type} {R : ∀ π, Γ.X π → (W π → ℂ) → Prop}
    (h : PolynomialRingsNs30 (Γ.abelian_heights_le_lem_14 W) fun π x => R π x.1 x.2) : PolynomialRingsNs30 Γ fun π x => ∀ a, R π x a :=
  (polynomial_rings_eq_lem_7018 hG L (polynomial_rings_exists_lem_124 hG L (polynomial_rings_eq_lem_7018 hG L h))).congr fun _ _ => not_exists_not.symm

theorem mvpoly_poly_eq_lem_2096 (L : CardMvpolyPolyStruct G) {Γ : ComplexAnalyticNs64} (W : Γ.P → Type) : PolynomialRingsNs1110 (Γ.abelian_heights_le_lem_14 W) W fun _ x => x.2 :=
  ⟨fun _ => G (linear_recurrence_exists_of_abs_lem (X true - X false : MvPolynomial Bool ℤ)), .const _, fun p =>
    ⟨fun y => y (.inr ()) = y (.inl (.inr p.2)), polynomial_rings_eq_of_mvpoly_poly_lem_86 L _ _, fun _ _ r =>
      Eq.congr (congrFun r.2 ()) (congrFun r.1.2 p.2)⟩⟩

theorem polynomial_rings_eq_lem_2070 (L : CardMvpolyPolyStruct G) {Γ : ComplexAnalyticNs64} : PolynomialRingsNs1346 (Γ.abelian_heights_le_lem_14 fun _ => Unit) fun _ x => x.2 () :=
  (mvpoly_poly_eq_lem_2096 L (Γ := Γ) fun _ => Unit).core_arithmetic_exists_lem_24 (.core_arithmetic_eq_lem_114 _) fun _ => ()

theorem polynomial_rings_exists_lem_262 (hG : ArtinGaloisNs2378 G) (L : CardMvpolyPolyStruct G) {Γ : ComplexAnalyticNs64} {R : ∀ π, Γ.X π → ℂ → Prop}
    (h : PolynomialRingsNs30 (Γ.abelian_heights_le_lem_14 fun _ => Unit) fun π x => R π x.1 (x.2 ())) : PolynomialRingsNs30 Γ fun π x => ∃ a, R π x a :=
  (polynomial_rings_exists_lem_124 hG L h).congr fun _ _ => ⟨fun ⟨a, ha⟩ => ⟨fun _ => a, ha⟩, fun ⟨a, ha⟩ => ⟨a (), ha⟩⟩

theorem polynomial_rings_eq_lem_3974 (hG : ArtinGaloisNs2378 G) (L : CardMvpolyPolyStruct G) {Γ : ComplexAnalyticNs64} {R : ∀ π, Γ.X π → ℂ → Prop}
    (h : PolynomialRingsNs30 (Γ.abelian_heights_le_lem_14 fun _ => Unit) fun π x => R π x.1 (x.2 ())) : PolynomialRingsNs30 Γ fun π x => ∀ a, R π x a :=
  (polynomial_rings_eq_lem_7018 hG L (polynomial_rings_exists_lem_262 hG L (polynomial_rings_eq_lem_7018 hG L h))).congr fun _ _ => not_exists_not.symm

theorem derivDef_68 (hG : ArtinGaloisNs2378 G) (L : CardMvpolyPolyStruct G) {Γ : ComplexAnalyticNs64} {W : Γ.P → Type} (p : ∀ π, MvPolynomial (W π) ℤ)
    (hp : ArtinGaloisNs2378 fun π => linear_recurrence_exists_of_abs_lem (p π)) : PolynomialRingsNs30 (Γ.abelian_heights_le_lem_14 W) fun π x => aeval x.2 (p π) = 0 :=
  ⟨fun π => G (linear_recurrence_exists_of_abs_lem (p π)), hG.comp hp, fun π =>
    ⟨_, (L.zero (W π) (p π) _ le_rfl).core_arithmetic_eq_lem_22754 Sum.inr, fun _ _ r =>
      Iff.of_eq (congrArg (fun z => aeval z (p π) = 0) r.2)⟩⟩

end Arithmetic2.EffectiveForm.PolynomialRingsNs490
