import Proofs.MatrixLinear.TorsionPointsPolynomialRingsExists

set_option autoImplicit false
noncomputable section
namespace TorsionPoints
open Matrix Module
open MatrixLinearNs2372.MatrixLinearNs1854 (AlgClosureLoc10)
open Fintype (card)

structure MatrixLinearNs2264 : Prop where
  matrix_linear_eq_lem_9348 : AbelianHeightsNs446
  matrix_linear_eq_lem_622 : MatrixLinearPowNs
  avg : SurjCardStruct
  key : PolynomialRingsNs954
  core_arithmetic_eq_lem_12094 : IsMatrixLinearEqPred4
  mvpoly_poly_ideal_eq_zero_lem_18 : IsMvpolyPolyTotDegExistsPred32
  tor : IsFinrankNcardAbsLePred8
  sub : IsMatrixLinearEqPred912
  IsAbsExistsPred156 : CoreArithmeticNs3016
  iso : CardStruct2
  ord : IsContNormAbsExistsPred
  num : CoreArithmeticNs938
  artin_galois_eq_lem_6830 : IsArtinGaloisExistsPred522
  card_le_lem_176 : IsCoreArithmeticLePred84
  matrix_linear_iff_of_submodule_lem_24 : MatrixStruct20
  matrix_linear_eq_lem_5466 : MatrixStruct14
  matrixLinearDef_806 : IsMatrixLinearEqPred62
  core_arithmetic_eq_lem_20388 : IsMatrixLinearEqPred32
  core_arithmetic_eq_lem_17670 : IsMatrixLinearEqPred972
  matrix_linear_eq_zero_of_mvpoly_poly_lem_66 : IsAbelianHeightsEqPred454

variable {Γ ι κ : Type} [Group Γ] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {L : WittSubspaceNs1120 Γ ι} {L' : WittSubspaceNs1120 Γ κ}
  {X Y R h : ℕ} {k : AlgClosureLoc10} {r : SchemesCurvesNs450 k →* Γ} {χ : Γ → CoreArithmeticNs2548} {Δ : Subgroup Γ}

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem ConvexMeasurePermNs.mono {S : Set (Matrix κ ι ℤ)} (l : X ≤ Y) (s : ConvexMeasurePermNs X S) : ConvexMeasurePermNs Y S := fun _ m =>
  AddSubgroup.closure_mono (fun _ b => by exact ⟨b.1, fun i j => (b.2 i j).trans (Nat.cast_le.2 l)⟩) (s m)
theorem Order.mono {O : Subring (Matrix ι ι ℤ)} (l : X ≤ Y) (s : Order X O) : Order Y O :=
  ⟨s.1.mono l, s.2.imp fun _ => Exists.imp fun _ b => ⟨b.1, b.2.trans (Nat.cast_le.2 l)⟩⟩
theorem SchemesCurvesNs262.mono {x} (l : X ≤ Y) (s : SchemesCurvesNs262 (ι := ι) X x) : SchemesCurvesNs262 Y x :=
  ⟨s.1.mono l, fun i j => (s.2.1 i j).trans (Nat.cast_le.2 l), s.2.2.trans (Nat.cast_le.2 l)⟩
theorem Full.mono (l : X ≤ Y) (s : Full L Δ X) : Full L Δ Y := fun L₁ i =>
  (s L₁ i).imp fun _ b => ⟨b.1.trans l, b.2⟩
theorem CoreArithmeticNs28.mono (l : X ≤ Y) : CoreArithmeticNs28 L Δ X → CoreArithmeticNs28 L Δ Y := fun ⟨γ, O, a, b⟩ => ⟨γ, O, a.mono l, b⟩
theorem CoreArithmeticNs2628.mono {j : Matrix ι ι ℝ} (l : X ≤ Y) : CoreArithmeticNs2628 j X → CoreArithmeticNs2628 j Y := fun ⟨γ, j₁, E, a, b, c⟩ => ⟨γ, j₁, E, a, b, c.mono l⟩
theorem MatrixLinearNs62.mono (l : X ≤ Y) (s : MatrixLinearNs62 L L' Δ X) : MatrixLinearNs62 L L' Δ Y := fun a =>
  let ⟨b, m, δ, c, d⟩ := s a; ⟨b, m, δ, c.trans l, d⟩
theorem CoreArithmeticNs66.mono {c} (l : X ≤ Y) (p : CoreArithmeticNs66 L L' r c X) : CoreArithmeticNs66 L L' r c Y :=
  ⟨fun Δ => (p.ord Δ).mono l, p.matrix_linear_eq_lem_5466.mono l, fun Δ => (p.iso Δ).mono l, p.core_arithmetic_le_lem_5018.imp fun _ b => ⟨b.1, b.2.1.trans l, b.2.2⟩,
    fun n H s => let ⟨N, u, m, a, b, d⟩ := p.sub n H s; ⟨N, u, m, a, b.trans l, d⟩,
    fun n H s a b => p.mvpoly_poly_ideal_eq_zero_lem_18 n H s a (l.trans_lt b), fun n => (p.IsAbsExistsPred156 n).imp fun _ b => ⟨b.1, b.2.1.trans l, b.2.2⟩,
    fun n => (p.tor n).imp fun _ b => ⟨b.1, b.2.1.trans l, b.2.2⟩⟩
theorem core_arithmetic_lt_lem_286 : Hom L L' ⊥ = Hom (.matrixMatrixDef_216 L.j) (.matrixMatrixDef_216 L'.j) ⊥ := by
  ext a
  refine and_congr Iff.rfl (iff_of_true ?_ ?_) <;> intro s m <;> rw [Subgroup.mem_bot.1 m, map_one, map_one] <;> simp
theorem CoreArithmeticNs2436.tensorLiouvilleDef_10 (i : CoreArithmeticNs2436 L L') : CoreArithmeticNs2436 (L.tensorLiouvilleDef_10 r) (L'.tensorLiouvilleDef_10 r) :=
  let ⟨a, T, m, b⟩ := i; ⟨a, T, ⟨m.1, fun s _ => m.2 (r s) trivial⟩, b⟩
theorem Sc.mono {h'} (s : Sc h R) (l : h' ≤ h) : Sc h' R := ⟨s.1, fun _ a => s.2 _ (a.trans l)⟩

namespace MatrixLinearNs2264
variable (o : MatrixLinearNs2264) (s : Sc h R) (f : FiniteDimensional ℚ k)
include o s f

theorem matrix_linear_prop_of_matrix_lem {L : WittSubspaceNs1120 (SchemesCurvesNs450 k) ι} (l : 4 * card ι ≤ h) (m : MatrixLinearNs2044 k L) :
    (∃ N ≤ tensorPower 18 R (finrank ℚ k), Proj (Hom (.matrixMatrixDef_216 L.j) (.matrixMatrixDef_216 L.j) ⊥) N) ∧ CoreArithmeticNs2628 L.j (tensorPower 25 R (finrank ℚ k)) := by
  obtain ⟨τ, a, b⟩ := o.matrix_linear_eq_zero_of_mvpoly_poly_lem_66 k ι L m
  obtain ⟨γ, 𝔥, c, d, e⟩ := o.artin_galois_eq_lem_6830 _ R k τ (s.mono l) f a
  have q := (s.2 _ l).2.2
  have b' := (o.matrix_linear_iff_of_submodule_lem_24 ι _ R 0 τ _ s.1 q b a.1).1 γ
  have x : Core _ _ := ⟨c, o.card_le_lem_176 _ R _ _ 𝔥 s.1 q d e⟩
  have y := o.num.1 9 16 17 R _ (finrank ℚ k) s.1 (by omega) (by omega) le_rfl
  obtain ⟨N, n₁, n₂, -⟩ := (o.matrix_linear_iff_of_submodule_lem_24 ι _ R _ _ _ s.1 q b' c.1).2 x
  exact ⟨⟨N, n₁.trans (o.num.1 4 17 18 R _ _ s.1 (by omega) (by omega) y), n₂⟩,
    (o.matrix_linear_eq_lem_5466 ι _ R _ _ _ (s.mono l) b' x).mono (o.num.1 24 17 25 R _ _ s.1 (by omega) (by omega) y)⟩

theorem coreArithmeticDef_8 (l : 4 * card ι ≤ h) (g : CoreArithmeticNs3170 k r χ L) (Δ) : Full L Δ (tensorPower 19 R (finrank ℚ k)) := fun L₁ i => by
  obtain ⟨N, a, b⟩ := (o.matrix_linear_prop_of_matrix_lem s f l ((o.core_arithmetic_eq_lem_17670 k ι ι _).1 _ i.tensorLiouvilleDef_10 g.core_arithmetic_eq_lem_2488)).1
  obtain ⟨m, c, d⟩ := o.avg _ _ L₁ χ N Δ (((o.matrix_linear_eq_lem_9348 _ _ _ L₁ L).2.2.1 i).2.2 χ g.matrix_linear_eq_of_mvpoly_poly_lem_274) ((o.matrix_linear_eq_lem_622 _ _ _ L₁ L).1 i g.matrix_linear_prop_lem_2132)
    (core_arithmetic_lt_lem_286 (L := L₁) (L' := L₁) ▸ b)
  have q := (s.2 _ l).2.2
  exact ⟨_, ((Nat.mul_le_mul_right N c).trans ((o.num.2.1 0 R N s.1).2.2 _ (by omega)).1).trans
    (o.num.1 1 18 19 R _ _ s.1 (by omega) (by omega) a), d⟩

omit s f in
theorem core_arithmetic_prop_lem_8 (g : CoreArithmeticNs3170 k r χ L) (g' : CoreArithmeticNs3170 k r χ L') (n : ArtinGaloisNs1668 L L') (n' : ArtinGaloisNs1668 L' L) : CoreArithmeticNs3170 k r χ (L.core_arithmetic_prop_lem_8 L') :=
  let ⟨E, e⟩ := g.matrix_linear_eq_of_mvpoly_poly_lem_274; let ⟨E', e'⟩ := g'.matrix_linear_eq_of_mvpoly_poly_lem_274
  ⟨⟨_, (o.matrix_linear_eq_lem_9348 _ _ _ L L').2.2.2.2 χ E E' e e'⟩, (o.matrix_linear_eq_lem_622 _ _ _ L L').2.1 g.matrix_linear_prop_lem_2132 n n' g'.matrix_linear_prop_lem_2132, o.matrixLinearDef_806 k ι κ _ _ g.core_arithmetic_eq_lem_2488 g'.core_arithmetic_eq_lem_2488⟩

theorem finrank_eq_lem_22 (l : 8 * card ι ≤ h) (g : CoreArithmeticNs3170 k r χ L) : Sub L (tensorPower 20 R (finrank ℚ k)) := o.sub _ _ L _ fun L₁ i => by
  have q := (s.2 _ l).2.2
  have a := o.coreArithmeticDef_8 s f (by rw [Fintype.card_sum]; omega) (o.core_arithmetic_prop_lem_8 g g g.matrix_linear_prop_lem_2132 g.matrix_linear_prop_lem_2132) ⊤
  have b := (o.matrix_linear_eq_lem_9348 _ _ _ L L).2.2.2.1 L L₁ (o.matrix_linear_eq_lem_9348 _ _ _ L L).2.1 i
  exact (o.iso _ _ _ L L₁ R _ χ ⊤ s.1 (by omega) g.matrix_linear_eq_of_mvpoly_poly_lem_274 (((o.matrix_linear_eq_lem_9348 _ _ _ L₁ L).2.2.1 i).2.2 χ g.matrix_linear_eq_of_mvpoly_poly_lem_274)
    fun L₂ c => a L₂ (((o.matrix_linear_eq_lem_9348 _ _ _ _ _).2.2.1 b).2.1 L₂ c)).mono (o.num.1 16 19 20 R _ _ s.1 (by omega) (by omega) le_rfl)

end MatrixLinearNs2264

theorem core_arithmetic_eq_lem_13426 (o : MatrixLinearNs2264) : IsArtinGaloisExistsPred476 := by
  intro Γ ι κ _ _ _ _ _ L L' g R k r c χ l l' s f hc G G' n n'
  have q := (s.2 _ le_rfl).2.2
  have up : ∀ a < 59, tensorPower a R (finrank ℚ k) ≤ tensorPower 60 R (finrank ℚ k) := fun a b =>
    o.num.1 a 0 60 R _ _ s.1 (by omega) (by omega) (o.num.2.1 0 R _ s.1).1
  have u := o.num.1 16 19 60 R _ (finrank ℚ k) s.1 (by omega) (by omega) le_rfl
  have e : 16 * g ≤ 32 * (g + 1) ^ 2 ∧ 8 * (card ι * card ι) ≤ 32 * (g + 1) ^ 2 := by
    have := Nat.mul_le_mul l l
    constructor <;> nlinarith
  have two := o.coreArithmeticDef_8 s f (by rw [Fintype.card_sum]; omega) (o.core_arithmetic_prop_lem_8 G G' n n')
  have artin_galois_le_lem_2234 : ∀ {μ : Type} [Fintype μ] [DecidableEq μ] {M : WittSubspaceNs1120 Γ μ}, Sub M (tensorPower 20 R (finrank ℚ k)) →
      Sub M (tensorPower 60 R (finrank ℚ k)) := fun p n H s =>
    let ⟨N, u, m, a, b, d⟩ := p n H s; ⟨N, u, m, a, b.trans (up _ (by omega)), d⟩
  have core_arithmetic_eq_zero_lem_70 := (o.matrix_linear_eq_lem_622 _ _ _ L L).2.2 ι
  refine ⟨fun Δ => (o.ord _ _ L R _ χ Δ s.1 (by omega) G.matrix_linear_eq_of_mvpoly_poly_lem_274 (o.coreArithmeticDef_8 s f (by omega) G Δ)).mono u,
    (o.matrix_linear_prop_of_matrix_lem s f (by omega) G.core_arithmetic_eq_lem_2488).2.mono (up _ (by omega)),
    fun Δ => (o.iso _ _ _ L L' R _ χ Δ s.1 (by omega) G.matrix_linear_eq_of_mvpoly_poly_lem_274 G'.matrix_linear_eq_of_mvpoly_poly_lem_274 (two Δ)).mono u,
    o.core_arithmetic_eq_lem_12094 _ _ _ L L' χ _ G.matrix_linear_eq_of_mvpoly_poly_lem_274 G'.matrix_linear_eq_of_mvpoly_poly_lem_274 (o.key _ _ _ _ _ ((two ⊤).mono (up _ (by omega)))),
    artin_galois_le_lem_2234 (o.finrank_eq_lem_22 s f (by omega) G), o.mvpoly_poly_ideal_eq_zero_lem_18 _ _ L χ _ G.matrix_linear_eq_of_mvpoly_poly_lem_274 (o.key _ _ _ _ _ ((o.coreArithmeticDef_8 s f
      (by rw [Fintype.card_sum]; omega) (o.core_arithmetic_prop_lem_8 G G G.matrix_linear_prop_lem_2132 G.matrix_linear_prop_lem_2132) ⊤).mono (up _ (by omega)))),
    o.IsAbsExistsPred156 _ _ L _ (artin_galois_le_lem_2234 (o.finrank_eq_lem_22 s f (by rw [Fintype.card_prod]; exact e.2)
      ⟨core_arithmetic_eq_zero_lem_70.2 χ G.matrix_linear_eq_of_mvpoly_poly_lem_274, core_arithmetic_eq_zero_lem_70.1 G.matrix_linear_prop_lem_2132, (o.core_arithmetic_eq_lem_17670 k ι ι _).2 G.core_arithmetic_eq_lem_2488⟩)),
    o.tor _ _ _ c _ G.matrix_linear_eq_of_mvpoly_poly_lem_274.choose_spec.1 (o.key _ _ _ _ _ fun L₁ i => ?_)⟩
  obtain ⟨N, a, b⟩ := (o.matrix_linear_prop_of_matrix_lem s f (by rw [Fintype.card_sum]; omega)
    ((o.core_arithmetic_eq_lem_17670 k _ _ _).1 L₁ i (o.matrixLinearDef_806 k ι ι _ _ G.core_arithmetic_eq_lem_2488 (o.core_arithmetic_eq_lem_20388 k ι _ c hc G.core_arithmetic_eq_lem_2488)))).1
  exact ⟨N, a.trans (up _ (by omega)), core_arithmetic_lt_lem_286 (L := L₁) (L' := L₁) ▸ b⟩

end TorsionPoints
