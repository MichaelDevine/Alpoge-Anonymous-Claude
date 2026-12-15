import Proofs.CoreArithmetic.JMatrixLinearNs718
import Proofs.ArtinGalois.PureShimuraBoundsArtinGalois144

set_option autoImplicit false
namespace PureShimuraBounds.J
open PureShimura
variable {m m' i i' : ℕ} {F G : Sc} {X : Sc → Prop} {S : WittSubspaceNs1120}
theorem polynomial_rings_eq_lem_96 (G : Sc) : IsCombinatoricsGraphLePred60^[0] G = G := rfl
theorem core_arithmetic_le_lem_4728 (G : Sc) : IsCombinatoricsGraphLePred60^[1] G = IsCombinatoricsGraphLePred60 G := by rw [Function.iterate_one]
theorem core_arithmetic_le_lem_2850 (G : Sc) : IsCombinatoricsGraphLePred60^[2] G = IsCombinatoricsGraphLePred60 (IsCombinatoricsGraphLePred60 G) := by rw [Function.iterate_succ_apply', core_arithmetic_le_lem_4728]
theorem core_arithmetic_le_lem_3670 (G : Sc) : IsCombinatoricsGraphLePred60^[3] G = IsCombinatoricsGraphLePred60 (IsCombinatoricsGraphLePred60 (IsCombinatoricsGraphLePred60 G)) := by rw [Function.iterate_succ_apply', core_arithmetic_le_lem_2850]
theorem core_arithmetic_le_lem_3792 (G : Sc) : IsCombinatoricsGraphLePred60^[4] G = IsCombinatoricsGraphLePred60 (IsCombinatoricsGraphLePred60 (IsCombinatoricsGraphLePred60 (IsCombinatoricsGraphLePred60 G))) := by rw [Function.iterate_succ_apply', core_arithmetic_le_lem_3670]
theorem MatrixLinearNs718.matrix_linear_le_lem_32 (k : ℕ) (T : Sc → Sc) (e : ∀ G, T G = IsCombinatoricsGraphLePred60^[k] G) (h : ∀ F, PolynomialRingsNs712 F → B m ≤ F → X (T (IsCombinatoricsGraphLePred60^[i] F))) : MatrixLinearNs718 m (k + i) X :=
  .sum_eq_lem_62 k fun F g l => e _ ▸ h F g l
theorem MatrixLinearNs718.mvpolyPolyDef_12 (h : MatrixLinearNs718 m i X) (g : PolynomialRingsNs712 F) (l : B m' ≤ F) (i' k : ℕ) (T : Sc → Sc) (e : ∀ G, T G = IsCombinatoricsGraphLePred60^[k] G) (a : m ≤ m' := by decide)
    (b : i ≤ k + i' := by decide) : X (T (IsCombinatoricsGraphLePred60^[i'] F)) := by
  rw [e, ← Function.iterate_add_apply]; exact h.at g l _ a b
theorem MatrixLinearNs718.polynomial_rings_eq_lem_38 (M : CoreArithmeticNs206 X) (k j : ℕ) (T : Sc → Sc) (e : ∀ G, T G = IsCombinatoricsGraphLePred60^[k] (PureShimuraBounds.artinGaloisDef (IsCombinatoricsGraphLePred60^[j] G)))
    (h : ∀ F, PolynomialRingsNs712 F → B m ≤ F → X (T (IsCombinatoricsGraphLePred60^[i] F))) (a : 6 ≤ m := by decide) (b : j + i ≤ 999 := by decide) : MatrixLinearNs718 (m + 1) k X :=
  .artinGaloisDef M k (fun g => by rw [Function.iterate_add_apply, ← e]; exact h _ g le_rfl) a b
theorem MatrixLinearNs718.convexMeasureDef_662 (h : ∀ F G, PolynomialRingsNs712 F → B m ≤ F → (∀ R, PureShimuraBounds.artinGaloisDef (IsCombinatoricsGraphLePred60 (IsCombinatoricsGraphLePred60^[i] F)) R ≤ G R) → X G) (a : 6 ≤ m := by decide)
    (b : i + 1 ≤ 999 := by decide) : MatrixLinearNs718 (m + 1) 0 X := fun G _ l =>
  h _ G (core_arithmetic_le_lem_5724 a) le_rfl (by have := (core_arithmetic_eq_lem_23410 a b).B.trans l; rwa [Function.iterate_succ_apply'] at this)
theorem use {P : Prop} (m : ℕ) (h : ∀ F, F = B m → PolynomialRingsNs712 F → B m ≤ F → P) (a : 6 ≤ m := by decide) : P := h _ rfl (core_arithmetic_le_lem_5724 a) le_rfl

theorem core_arithmetic_eq_lem_17296 {K : Type} [CommRing K] {a b : ℕ} {z : K} (h : PolynomialRingsNs410 a z) (l : a ≤ b) : PolynomialRingsNs410 b z :=
  let ⟨P, p, d, c, e⟩ := h; ⟨P, p, d.trans l, fun i => (c i).trans (by exact_mod_cast l), e⟩
theorem core_arithmetic_le_lem_4238 {K α : Type} [Field K] {T : CoreArithmeticNs1748 K} [MatrixLinearNs44 K α] {a b : ℕ} {P : T.W → α → Prop} (h : IsArtinGaloisEqPred256 T a P) (l : a ≤ b) : IsArtinGaloisEqPred256 T b P :=
  fun w x w' x' e => h w x w' x' fun P Q p q => e P Q ⟨p.1.trans l, fun μ => core_arithmetic_eq_lem_17296 (p.2 μ) l⟩ ⟨q.1.trans l, fun μ => core_arithmetic_eq_lem_17296 (q.2 μ) l⟩
theorem matrix_linear_le_lem_1994 {D : PolynomialRingsNs280} {a b : ℕ} (h : ArtinGaloisNs818 D a) (l : a ≤ b) : ArtinGaloisNs818 D b :=
  ⟨h.1.trans l, ⟨h.2.1.1.trans l, fun i j k => (h.2.1.2 i j k).trans (by exact_mod_cast l)⟩, fun j => core_arithmetic_eq_lem_17296 (h.2.2 j) l⟩
theorem core_arithmetic_eq_lem_15700 (h : ExplicitInequalities F S) (l : ∀ R, ContainsSpecialLinear R → F R ≤ G R) : ExplicitInequalities G S :=
  ⟨fun D M R s v => let n := h.nm D M R s v; let e := l R s.1
    ⟨n.r.trans e, n.bs.imp fun _ k => ⟨k.1.trans e, k.2⟩, n.one, core_arithmetic_eq_lem_17296 n.ζ e, n.sc⟩,
   fun D D' α z M M' R s s' v v' a b c => core_arithmetic_le_lem_4238 (h.matrixLinearDef_1292 D D' α z M M' R s s' v v' a b c) (l R s.1)⟩

def CombinatoricsGraphNs734 (S : WittSubspaceNs1120) : Prop := ExplicitInequalities artinGaloisDef_144 S ∧ ∀ D, ArtinGaloisNs452 (S.C D)
theorem convexMeasureDef_26 (h : MatrixLinearNs718 m i IsMatrixLinearExistsPred516) (a : 6 ≤ m ∧ m ≤ 11 := by decide) (b : i ≤ 999 := by decide) : IsMatrixLinearExistsPred516 artinGaloisDef_144 :=
  (h _ (core_arithmetic_le_lem_5724 a.1) le_rfl).imp fun _ n => core_arithmetic_eq_lem_15700 n fun R r => (fin a.1 b R r).trans (ack_mono_left R (by omega))
theorem schemes_curves_prop_lem_20 (n : CombinatoricsGraphNs734 S) : MatrixLinearNs718 13 0 fun F => ExplicitInequalities F S := fun _ _ l => core_arithmetic_eq_lem_15700 n.1 fun R _ => (core_arithmetic_le_lem_6344 13 R).trans (l R)
theorem matrix_linear_eq_lem_1810 : MatrixLinearNs718 13 0 ArtinGaloisStruct594 := fun _ g l => ⟨g, fun R => (core_arithmetic_le_lem_6344 13 R).trans (l R)⟩
theorem convexMeasureDef_660 (e : F = B m) (i : ℕ) (a : 6 ≤ m ∧ m ≤ 16 := by decide) (b : i ≤ 999 := by decide) (R : ℕ) (r : ContainsSpecialLinear R) :
    IsCombinatoricsGraphLePred60^[i] F R ≤ ack 18 R := e ▸ (fin a.1 b R r).trans (ack_mono_left R (by omega))
end PureShimuraBounds.J
