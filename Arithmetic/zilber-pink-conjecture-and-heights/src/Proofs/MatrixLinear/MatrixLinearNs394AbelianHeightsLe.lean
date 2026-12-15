import Proofs.CoreArithmetic.MixedShimuraBoundsAbsExistsPred10
import Proofs.CoreArithmetic.MixedShimuraBoundsAbsLe1170
import Proofs.CoreArithmetic.NAbsLe420

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds.MatrixLinearNs394
attribute [local irreducible] CoreArithmeticNs1418.E CoreArithmeticNs1418.absDef_436
open PureShimuraBounds (PolynomialRingsNs712 PolynomialRingsNs410 ArtinGaloisNs818 ContainsSpecialLinear A)
open CoreArithmeticNs1418 (E)
section
variable {F : ℕ → ℕ} {x i j a b : ℕ}
def L (F : ℕ → ℕ) (x i a : ℕ) : Prop := a ≤ F^[i] x
theorem abelian_heights_le_lem_112 (m n k : ℕ) : ack m (n + k) ≤ ack (m + k) n := by
  induction k generalizing m with
  | zero => exact le_rfl
  | succ k ih => exact (ack_succ_right_le_ack_succ_left m (n + k)).trans ((ih (m + 1)).trans_eq (by rw [Nat.add_right_comm]; rfl))
variable (g : PolynomialRingsNs712 F)
include g
theorem L.mvpolyPolyDef_182 (h : L F x i a) (l : i ≤ j := by norm_num) : L F x j a := le_trans h (core_arithmetic_le_lem_5572 g l x)
theorem L.up (h : L F x i a) : L F x (i + 1) (F a) := core_arithmetic_le_lem_6324 g h
theorem L.polynomial_rings_le_lem_12 (h : L F x i a) : L F x (i + 1) (A 1 a) := ((core_arithmetic_le_lem_4240 (by norm_num) a).trans (g.le a)).trans (h.up g)
theorem L.matrix_linear_le_lem_32 (h : L F x i a) (h' : L F x j b) {c : ℕ} (l : ∀ y, a ≤ y → b ≤ y → c ≤ (y + 3) ^ (y + 3)) : L F x (max i j + 1) c :=
  (l _ (h.mvpolyPolyDef_182 g (le_max_left i j)) (h'.mvpolyPolyDef_182 g (le_max_right i j))).trans
    (((PureShimuraBounds.N.matrix_linear_eq_lem_192 _).trans (PureShimuraBounds.N.matrix_linear_mem_of_mvpoly_poly_lem_134 _)).trans (L.polynomial_rings_le_lem_12 g (le_refl (F^[max i j] x))))
theorem L.core_arithmetic_eq_lem_16174 (h : L F x i a) (h' : L F x j b) : L F x (max i j + 1) (a ^ b) := h.matrix_linear_le_lem_32 g h' fun y u v =>
  (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
theorem L.core_arithmetic_le_lem_90 (h : L F x i a) (h' : L F x j b) : L F x (max i j + 1) (a * b) := h.matrix_linear_le_lem_32 g h' fun y u v =>
  le_trans (by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)) (Nat.pow_le_pow_right (n := y + 3) (i := 2) (by omega) (by omega))
theorem L.ad (h : L F x i a) (h' : L F x j b) : L F x (max i j + 1) (a + b) := h.matrix_linear_le_lem_32 g h' fun y u v =>
  le_trans (by nlinarith) (Nat.pow_le_pow_right (n := y + 3) (i := 2) (by omega) (by omega))
theorem L.linear_recurrence_eq_zero_of_submodule_matrix_lem_2 (h : L F x i a) : L F x (max i i + 1) a.factorial := le_trans (Nat.factorial_le_pow a) (h.core_arithmetic_eq_lem_16174 g h)
theorem fin (hF : ∀ R, ContainsSpecialLinear R → F R ≤ ack 23 R) (artin_galois_eq_lem_2998 : ContainsSpecialLinear x) (i : ℕ) : F^[i] x ≤ ack 24 (x + i) := by
  induction i with
  | zero => exact (lt_ack_right 24 x).le
  | succ i ih =>
    have e : ack 24 (x + (i + 1)) = ack 23 (ack 24 (x + i)) := ack_succ_succ 23 _
    rw [Function.iterate_succ_apply', e]
    exact (g.mono ih).trans (hF _ (le_trans artin_galois_eq_lem_2998 ((Nat.le_add_right x i).trans (lt_ack_right 24 _).le)))
theorem abelian_heights_le_lem_14 (hF : ∀ R, ContainsSpecialLinear R → F R ≤ ack 23 R) {s g₀ r R M R₂ δ : ℕ} (hR : R = F (s + 65536)) (l : g₀ + r ≤ R)
    (hM : M = (E 9 (g₀ + 65536) + F R).factorial) (bM : ContainsSpecialLinear M) (h₂ : R₂ = E 95 M + R) (hb : b ≤ (r * r + 1) * M ^ (g₀ + g₀) * F R₂) :
    A 1 (F (A 1 (F (F (A 1 (δ + F (R + M)) + R₂) + R₂) + (b + 65536)) + R₂) + F (R + M)) ≤ ack 26 (δ + s + 1) := by
  have t : δ + s + 65536 + 19 ≤ ack 26 (δ + s) := by
    refine le_trans ?_ (abelian_heights_le_lem_112 3 (δ + s) 23)
    have := Nat.lt_two_pow_self (n := δ + s)
    rw [ack_three, add_assoc (δ + s) 23 3, pow_add]
    omega
  have e : ack 26 (δ + s + 1) = ack 25 (ack 26 (δ + s)) := ack_succ_succ 25 _
  rw [e]
  refine le_trans ?_ ((fin g hF (Nat.le_add_left _ (δ + s)) 19).trans (ack_le_ack (by norm_num) t))
  obtain ⟨x, hx⟩ : ∃ x, δ + s + 65536 = x := ⟨_, rfl⟩
  rw [hx]
  have d : L F x 0 δ := show δ ≤ x by omega
  have n : L F x 0 65536 := show 65536 ≤ x by omega
  have n1 : L F x 0 1 := show 1 ≤ x by omega
  have matrixLinearDef_978 : L F x 1 R := hR ▸ L.up g (i := 0) (show s + 65536 ≤ x by omega)
  have complex_analytic_eq_lem_432 : L F x 1 g₀ := (Nat.le_of_add_right_le l).trans matrixLinearDef_978
  have ar : L F x 1 r := (Nat.le_of_add_left_le l).trans matrixLinearDef_978
  have a3 : L F x 3 (E 9 (g₀ + 65536)) := core_arithmetic_le_lem_354 g (Nat.le_add_left _ _) ((complex_analytic_eq_lem_432.ad g n).mvpolyPolyDef_182 g (j := 2))
  have AlgClosureLoc2 : L F x 5 M := hM ▸ ((a3.ad g (matrixLinearDef_978.up g)).linear_recurrence_eq_zero_of_submodule_matrix_lem_2 g).mvpolyPolyDef_182 g
  have polynomial_rings_exists_lem_148 : L F x 6 (E 95 M) := core_arithmetic_le_lem_354 g bM AlgClosureLoc2
  have a2 : L F x 7 R₂ := h₂ ▸ (polynomial_rings_exists_lem_148.ad g matrixLinearDef_978).mvpolyPolyDef_182 g
  have matrixLinearDef_184 : L F x 9 b := le_trans hb ((((((ar.core_arithmetic_le_lem_90 g ar).ad g n1).core_arithmetic_le_lem_90 g (AlgClosureLoc2.core_arithmetic_eq_lem_16174 g (complex_analytic_eq_lem_432.ad g complex_analytic_eq_lem_432))).core_arithmetic_le_lem_90 g (a2.up g))).mvpolyPolyDef_182 g (j := 9))
  have a7 : L F x 7 (F (R + M)) := ((matrixLinearDef_978.ad g AlgClosureLoc2).up g).mvpolyPolyDef_182 g
  have mvpoly_poly_eq_lem_1986 : L F x 13 _ := (((((((d.ad g a7).polynomial_rings_le_lem_12 g).ad g a2).up g).ad g a2).up g)).mvpolyPolyDef_182 g
  exact (((((((mvpoly_poly_eq_lem_1986.ad g (matrixLinearDef_184.ad g n)).polynomial_rings_le_lem_12 g).ad g a2).up g).ad g a7).polynomial_rings_le_lem_12 g)).mvpolyPolyDef_182 g (j := 19)
end
open Matrix PureShimura MixedShimura
variable {n R R' : ℕ} {D : SchemesCurvesNs262 n} {μ₀ : IsPolynomialRingsEqPred490 n ℂ} {Γ : Subgroup (matrixLinearDef_768 n)}
theorem ht {x : Fin n → ℚ} (h : AbelianHeightsNs252 R x) (l : R ≤ R') : AbelianHeightsNs252 R' x := fun i => ⟨(h i).1.trans l, (h i).2.trans l⟩
theorem core_arithmetic_prop_lem_2 {V} (h : CutOutInWeight D μ₀ Γ R V) (l : R ≤ R') : CutOutInWeight D μ₀ Γ R' V := h.imp fun _ t => ⟨fun _ m =>
  let ⟨k, a, s, f, b, c⟩ := t.1 m; ⟨k, a.trans l, s, f, fun χ o => ⟨ht (b χ o).1 l, (b χ o).2⟩, c⟩, t.2⟩
theorem core_arithmetic_lt_lem_330 {C C' : ℕ → ℕ} (h : OptimalBound D μ₀ Γ C) (l : ∀ δ, C δ ≤ C' δ) : OptimalBound D μ₀ Γ C' := fun V v => ⟨(h V v).1, fun δ c =>
  let ⟨a, b, d⟩ := (h V v).2 δ c; ⟨a, b.trans (l δ), fun W w => (d W w).imp fun _ z => ⟨core_arithmetic_prop_lem_2 z.1 (l δ), z.2⟩⟩⟩
theorem ExpStruct28 (h : ConvexMeasurePermNs D R) (l : R ≤ R') : ConvexMeasurePermNs D R' := ⟨h.1.trans l, fun i j k => (h.2.1 i j k).trans (Nat.cast_le.2 l), ht h.2.2.1 l,
  h.2.2.2.trans (Submodule.span_mono fun _ m => ⟨m.1, ht m.2 l⟩)⟩
theorem IsArtinGaloisLtPred2 (h : WittSubspaceNs16 D μ₀ Γ R) (l : R ≤ R') : WittSubspaceNs16 D μ₀ Γ R' := ⟨h.1, h.2.imp fun _ a => ⟨a.1.trans l, a.2⟩⟩
theorem polynomial_rings_exists_lem_10 {K : Type} [CommRing K] {z : K} (h : PolynomialRingsNs410 R z) (l : R ≤ R') : PolynomialRingsNs410 R' z :=
  let ⟨P, a, b, c, d⟩ := h; ⟨P, a, b.trans l, fun i => (c i).trans (Int.ofNat_le.2 l), d⟩
theorem sd {D : PolynomialRingsNs280} (h : ArtinGaloisNs818 D R) (l : R ≤ R') : ArtinGaloisNs818 D R' :=
  ⟨h.1.trans l, ⟨h.2.1.1.trans l, fun i j k => (h.2.1.2 i j k).trans (Nat.cast_le.2 l)⟩, fun j => polynomial_rings_exists_lem_10 (h.2.2 j) l⟩
theorem polynomialRingsDef_692 {g : ℕ} {B : CoreArithmeticNs3622 g} (h : MatrixLinearNs2200 B R) (l : R ≤ R') : MatrixLinearNs2200 B R' := ⟨sd h.1 l, sd h.2.1 l, sd h.2.2.1 l, fun x y z => polynomial_rings_exists_lem_10 (h.2.2.2 x y z) l⟩
theorem polynomial_rings_eq_lem_2330 {g r : ℕ} {B : CoreArithmeticNs3622 g} {𝔲 : OptimalSubvarieties.Sub r} {e : CoreArithmeticNs40 D μ₀ r B 𝔲} (h : IsMatrixExistsPred86 e R) (l : R ≤ R') : IsMatrixExistsPred86 e R' :=
  let ⟨a, b, c, d, f, i⟩ := h
  ⟨ExpStruct28 a l, b.trans l, polynomialRingsDef_692 c l, fun x y => polynomial_rings_exists_lem_10 (d x y) l, fun x y z => polynomial_rings_exists_lem_10 (f x y z) l,
    i.trans (Submodule.span_mono fun _ m => ⟨m.1, m.2.imp fun _ k => ⟨fun x y => (k.1 x y).trans (Nat.cast_le.2 l), k.2⟩⟩)⟩
theorem mvpoly_poly_card_exists_lem_20 (g r M : ℕ) : Fintype.card (OptimalSubvarieties.tensorLiouvilleDef_74 g r M) ≤ (r * r + 1) * M ^ (g + g) := by
  rw [Fintype.card_prod, Fintype.card_option]
  exact Nat.mul_le_mul (Nat.succ_le_succ ((Fintype.card_subtype_le _).trans (by simp))) (by simp)

theorem polynomial_rings_mem_lem_534 : IsArtinGaloisEqPred972 := fun lm core_arithmetic_eq_lem_21204 matrix_deriv_eq_lem_10 sat primeDef_258 F S g1 hF nm emb grp convex_measure_eq_lem_2560 all n D μ₀ Γ s h₀ h₁ h₂ => by
  have matrixLinearDef_1292 : PolynomialRingsNs712 F := g1.toPolynomialRingsNs712
  have lt := core_arithmetic_le_lem_4074 matrixLinearDef_1292
  obtain ⟨g, r, B, 𝔲, e, s1⟩ := emb n D μ₀ h₀ (s + 65536) (Nat.le_add_left _ _) (ExpStruct28 h₁ (Nat.le_add_right _ _))
  have abelianHeightsDef_526 := (lt (s + 65536)).le
  generalize hR : F (s + 65536) = R at s1 abelianHeightsDef_526
  obtain ⟨M, hM⟩ : ∃ M, M = (E 9 (g + 65536) + F R).factorial := ⟨_, rfl⟩
  have lv : ∀ k ≤ 9, ArtinGaloisNs298.ConvexMeasureSitesNs k g M := fun k l => ⟨(Nat.factorial_pos _).trans_eq hM.symm,
    (Nat.factorial_dvd_factorial ((CoreArithmeticNs1418.core_arithmetic_le_lem_5820 l _).trans (Nat.le_add_right _ _))).trans hM.symm.dvd⟩
  have lR := (lt R).le
  have m0 := (lv 9 le_rfl).1
  have abelian_heights_eq_lem_2914 : 3 ∣ M := (Nat.dvd_factorial (by norm_num) (by omega)).trans hM.symm.dvd
  have bM : ContainsSpecialLinear M := le_trans (show 65536 ≤ E 9 (g + 65536) + F R by omega) ((Nat.self_le_factorial _).trans_eq hM.symm)
  obtain ⟨Λ, gp, core_arithmetic_le_lem_4728⟩ := grp n D μ₀ h₀ g r B 𝔲 e R s1 M m0
    ((Nat.factorial_dvd_factorial (Nat.le_add_left _ _)).trans hM.symm.dvd)
  obtain ⟨R₂, h2⟩ : ∃ R₂, R₂ = E 95 M + R := ⟨_, rfl⟩
  have sqrtNormIntegralDef : R ≤ R₂ := by omega
  have log_sum_prod_exists_lem : M ≤ R₂ := (CoreArithmeticNs1418.core_arithmetic_le_lem_4468 95 M).trans (by omega)
  have s2 := polynomial_rings_eq_lem_2330 s1 sqrtNormIntegralDef
  have L := lm g M (lv 7 (by norm_num)) r B _ _ _ ((S.C B.D).base M m0 abelian_heights_eq_lem_2914).1
  obtain ⟨matrix_linear_le_lem_1054, mp, du⟩ := matrix_deriv_eq_lem_10 n D μ₀ h₀ g r B 𝔲 e M _ _ Λ L gp
  obtain ⟨deriv_norm_integral_le_lem_2, up⟩ := du _ (convex_measure_eq_lem_2560 n D μ₀ h₀ g r B 𝔲 e R₂ M Λ s2 (lv 9 le_rfl) log_sum_prod_exists_lem gp)
  obtain ⟨𝒯, finrankDef_12⟩ := L.mod
  have mvpolyPolyDef_182 : Monotone fun δ => F (δ + R₂) := fun _ _ l => matrixLinearDef_1292.mono (by omega)
  have r1 : R ≤ F (R + M) := (Nat.le_add_right _ _).trans (lt _).le
  have k := core_arithmetic_eq_lem_21204 n D μ₀ h₀ Λ _ _ _ _ 𝒯 _ _ (_ + 65536) _ _ gp.1 finrankDef_12 matrix_linear_le_lem_1054 mp (Nat.le_add_left _ _)
    (Nat.le_add_right _ _) mvpolyPolyDef_182 (fun x => (Nat.le_add_right _ _).trans (lt _).le) deriv_norm_integral_le_lem_2 up
    (all g r M R₂ B (lv 9 le_rfl) ⟨by omega, s2.2.1⟩ s2.2.2.1)
  refine core_arithmetic_lt_lem_330 (primeDef_258 n D μ₀ h₀ Λ Γ _ _ ((Nat.le_add_left _ _).trans (abelianHeightsDef_526.trans r1)) (ExpStruct28 s1.1 r1) core_arithmetic_le_lem_4728 (IsArtinGaloisLtPred2 h₂ (by omega))
    (fun _ _ l => mvpolyPolyDef_182 (ack_mono_right 6 (Nat.add_le_add_right (mvpolyPolyDef_182 (mvpolyPolyDef_182 l)) _)))
    (sat n D μ₀ h₀ Λ _ gp.1 k)) fun δ => abelian_heights_le_lem_14 matrixLinearDef_1292 hF hR.symm s1.2.1 hM bM h2 ?_
  rw [Fintype.card_prod, Fintype.card_fin]
  exact Nat.mul_le_mul (mvpoly_poly_card_exists_lem_20 _ _ _) (nm.nm _ M R₂ s2.2.2.1.1 ⟨m0, abelian_heights_eq_lem_2914, log_sum_prod_exists_lem⟩).r
end MixedShimuraBounds.MatrixLinearNs394
