import Proofs.MatrixLinear.YMatrixLinearNs2282
import Proofs.PolynomialRings.PureShimuraBoundsArtinGaloisNs818
import Proofs.CoreArithmetic.MatrixLinearNs1452CoreArithmeticExists
import Proofs.ArtinGalois.CoreArithmeticNs1734ArtinGaloisNe
import Proofs.ArtinGalois.ComplexAnalyticNs108PrimeLt

set_option autoImplicit false
set_option synthInstance.checkSynthOrder false
noncomputable section
namespace PureShimuraBounds.CoreArithmeticNs3352
open PureShimura PureShimura.CoreArithmeticNs1734 PureShimuraBounds.Y
theorem poly_iff_of_inj_lem {R R' : ℕ} {z : ℂ} (h : PolynomialRingsNs410 R z) (l : R ≤ R') : PolynomialRingsNs410 R' z :=
  h.imp fun _ h => ⟨h.1, h.2.1.trans l, fun i => (h.2.2.1 i).trans (Int.ofNat_le.2 l), h.2.2.2⟩
theorem norm_eq_lem_224 {n R R' : ℕ} {L : MatrixMatrixSumStruct n} (h : ConvexMeasurePermNs L R) (l : R ≤ R') : ConvexMeasurePermNs L R' :=
  ⟨h.1.trans l, fun i j k => (h.2 i j k).trans (Int.ofNat_le.2 l)⟩
def IsMvpolyPolyCardExistsPred10 {X : Prop} {α : Type} {P : α → Prop} (_ : X → ∃ a, P a) := P
class MvpolyPolyStruct20 extends Sc where
  artin_galois_eq_lem_2136 : ∀ {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {s K N}, CoreArithmeticNs3762.MatrixDetStruct4 C s K N → CoreArithmeticNs2664
  derivDef_58 : PolynomialRingsNs280 → CoreArithmeticNs2664
  lc : WittSubspaceNs1120 → PolynomialRingsNs280 → CoreArithmeticNs2664
  primeDef_224 : ∀ S D R, (lc S D).p R → (S.C D).r 3 ≤ R ∧ PolynomialRingsNs410 R ((S.C D).ζ 3)
instance : Sized2 ℂ := ⟨fun z => ⟨(PolynomialRingsNs410 · z), poly_iff_of_inj_lem⟩⟩
instance (n : ℕ) : Sized2 (MatrixMatrixSumStruct n) := ⟨fun L => ⟨ConvexMeasurePermNs L, norm_eq_lem_224⟩⟩
instance (D : PolynomialRingsNs280) : Sized2 D.LinearRecurrenceNs6 := ⟨fun C => CoreArithmeticNs3798 (C.r 3)⟩
instance : Sized2 (IntermediateField ℚ ℂ) := ⟨fun E => .convexMeasureDef_16 fun R => ∃ ζ, PolynomialRingsNs410 R ζ ∧ E = .adjoin ℚ {ζ}⟩
instance (n l : ℕ) : Sized2 (PolynomialRingsNs1684.ArtinGaloisNs1828 n l) := ⟨fun H => CoreArithmeticNs3798 H.L⟩
instance : Sized2 CoreArithmeticNs3762.WittSubspaceNs8 := ⟨fun s => CoreArithmeticNs3798 s.L⟩
instance : Sized2 PolynomialRingsNs1658 := ⟨fun s => CoreArithmeticNs3798 s.s⟩
variable [MvpolyPolyStruct20] {S : CoreArithmeticNs2664} {i j k R : ℕ}
instance : Sized2 PolynomialRingsNs280 := ⟨fun D => (CoreArithmeticNs2664.convexMeasureDef_16 (ArtinGaloisNs818 D)).core_arithmetic_eq_lem_264 (MvpolyPolyStruct20.derivDef_58 D)⟩
instance {D : PolynomialRingsNs280} (C : D.LinearRecurrenceNs6) (s K N) : Sized2 (CoreArithmeticNs3762.MatrixDetStruct4 C s K N) := ⟨MvpolyPolyStruct20.artin_galois_eq_lem_2136⟩
instance {D : PolynomialRingsNs280} (C : D.LinearRecurrenceNs6) : Sized2 (CoreArithmeticNs3436 D C) := ⟨fun g => (CoreArithmeticNs3798 g.toPolynomialRingsNs1658).core_arithmetic_eq_lem_264 ((CoreArithmeticNs3798 g.H₀).core_arithmetic_eq_lem_264 ((CoreArithmeticNs3798 g.P₀).core_arithmetic_eq_lem_264 ((CoreArithmeticNs3798 g.N₀).core_arithmetic_eq_lem_264
  (.all fun a : g.𝒢 => CoreArithmeticNs3798 a.1))))⟩
def PolynomialRingsNs2010 (S : WittSubspaceNs1120) (D : PolynomialRingsNs280) : CoreArithmeticNs2664 := MvpolyPolyStruct20.lc S D

theorem mono_le_lem_58 (k R : ℕ) : A k R ≤ MatrixLinearNs2282 k R := (ack_mono_right 6 : Monotone (ack 6)).iterate_le_of_le Sc.le k R
theorem core_arithmetic_exists_lem_710 (R : ℕ) : ContainsSpecialLinear (MatrixLinearNs2282 2 R) := (AbelianHeightsNs314.core_arithmetic_eq_lem_126 (S := .top) (a := 65536)).le R trivial
theorem core_arithmetic_le_lem_2526 (j R : ℕ) : A j (MatrixLinearNs2282 2 R) ≤ MatrixLinearNs2282 (j + 2) R := (mono_le_lem_58 j _).trans (inj_eq_lem_186 j 2 R).ge
theorem artin_galois_exists_lem_294 {T U : CoreArithmeticNs2664} (j : ℕ) (h : ∀ R, ContainsSpecialLinear R → T.p R → U.p (A j R)) [x : AbelianHeightsNs314 S T i] : AbelianHeightsNs314 S U (Nat.add (Nat.add j 2) i) :=
  ⟨fun R s => U.mono (h _ (core_arithmetic_exists_lem_710 _) (T.mono (x.le R s) (matrix_linear_le_lem_576 2 _))) ((core_arithmetic_le_lem_2526 j _).trans (inj_eq_lem_186 (j + 2) i R).ge)⟩
theorem mvpoly_poly_coeff_ne_zero_lem {β : Type} {F : β → CoreArithmeticNs2664} {P : β → Prop} (j : ℕ) (o : ∃ c, P c) (h : ∀ R, ContainsSpecialLinear R → S.p R → ∃ c, (F c).p (A j R) ∧ P c)
    [Le (Nat.add j 2) k] : WittSubspaceNs304 S k F P :=
  .convexMeasureDef_16 o fun R s => (h _ (core_arithmetic_exists_lem_710 R) (S.mono s (matrix_linear_le_lem_576 2 R))).imp fun c h => ⟨(F c).mono h.1 ((core_arithmetic_le_lem_2526 j R).trans (mono_eq_lem_126 Le.le le_rfl)), h.2⟩
theorem artin_galois_eq_lem_736 {β γ : Type} {F : β → CoreArithmeticNs2664} {G : γ → CoreArithmeticNs2664} {P : β → γ → Prop} (j : ℕ) (o : ∃ c d, P c d)
    (h : ∀ R, ContainsSpecialLinear R → S.p R → ∃ c, (F c).p (A j R) ∧ ∃ d, (G d).p (A j R) ∧ P c d) [Le (Nat.add j 2) k] :
    WittSubspaceNs304 S k F fun c => WittSubspaceNs304 S k G (P c) := by
  obtain ⟨c, a, b⟩ := (mvpoly_poly_coeff_ne_zero_lem (S := S) (k := k) (F := fun x : β × γ => (F x.1).core_arithmetic_eq_lem_264 (G x.2)) (P := fun x => P x.1 x.2) j
    (let ⟨c, d, h⟩ := o; ⟨(c, d), h⟩) fun R b s => let ⟨c, u, d, v, w⟩ := h R b s; ⟨(c, d), ⟨u, v⟩, w⟩).ex
  exact .intro c.1 (b := ⟨fun R s => (a.le R s).1⟩) (.intro c.2 (b := ⟨fun R s => (a.le R s).2⟩) b)
theorem artin_galois_prop_lem_2462 {n l : ℕ} {H : PolynomialRingsNs1684.ArtinGaloisNs1828 n l} {P : ℕ → Prop} (o : ∃ c, P c) (h : MatrixLinearNs1452.Sc R H.L → 99 ≤ R → ∃ c ≤ MatrixLinearNs1452.CombinatoricsGraphNs618 R j, P c) (b : ContainsSpecialLinear R)
    (s : ((CoreArithmeticNs3798 n).core_arithmetic_eq_lem_264 ((CoreArithmeticNs3798 l).core_arithmetic_eq_lem_264 (CoreArithmeticNs3798 H))).p R) (e : j < 99 := by decide) : ∃ c : ℕ, (CoreArithmeticNs3798 c).p (A 1 R) ∧ P c :=
  (h s.2.2 (MatrixLinearNs1452.core_arithmetic_le_lem_5504 b)).imp fun _ h => ⟨h.1.trans (MatrixLinearNs1452.core_arithmetic_le_lem_4780 b (e.trans_le (MatrixLinearNs1452.core_arithmetic_le_lem_5504 b))), h.2⟩
theorem artin_galois_eq_lem_7656 : PolynomialRingsNs712 (A 9) := ⟨(ack_mono_right 6 : Monotone (ack 6)).iterate 9, fun _ => le_rfl⟩
theorem core_arithmetic_eq_lem_8278 {X : Prop} {P} {e : X = MatrixLinearNs1452.CoreArithmeticNs186 P} (o : X) (h : MatrixLinearNs1452.CombinatoricsGraphNs1088 (A 9) X e) [Le 11 k] (n l : ℕ) (H : PolynomialRingsNs1684.ArtinGaloisNs1828 n l) (σ : MatrixLinearNs1452.Std H) :
    WittSubspaceNs304 ((CoreArithmeticNs3798 n).core_arithmetic_eq_lem_264 ((CoreArithmeticNs3798 l).core_arithmetic_eq_lem_264 ((CoreArithmeticNs3798 H).core_arithmetic_eq_lem_264 S))) k CoreArithmeticNs3798 fun c => 0 < c ∧ ∀ Λ, P H c Λ :=
  mvpoly_poly_coeff_ne_zero_lem 9 ((e ▸ o) n l H σ) fun R b s => h n l H σ R b s.2.2.1
theorem artin_galois_exists_lem_822 {α : Type} {T : α → CoreArithmeticNs2664} {P : α → ℕ → Prop} {s : Set α} (f : s.Finite) (h : ∀ a, WittSubspaceNs304 (T a) j CoreArithmeticNs3798 (P a))
    (b : ∀ a ∈ s, AbelianHeightsNs314 S (T a) i) : WittSubspaceNs304 S (Nat.add j i) CoreArithmeticNs3798 fun c => ∀ a ∈ s, ∃ c' ≤ c, P a c' :=
  .intro (f.toFinset.sup fun a => (h a).choose) (b := ⟨fun R t => Finset.sup_le fun a m =>
    have := b a (f.mem_toFinset.1 m); (AbelianHeightsNs314.coreArithmeticDef_56 (U := T a) (i := j) (T := CoreArithmeticNs3798 (h a).choose)).le R t⟩) fun a m =>
    ⟨_, Finset.le_sup (f := fun a => (h a).choose) (f.mem_toFinset.2 m), (h a).matrix_linear_eq_lem_66⟩
theorem IsConvexMeasureLePred12 {α : Type} [Sized2 α] {s : Set α} (f : s.Finite) (c : α → ℕ) (b : ∀ a ∈ s, AbelianHeightsNs314 S (CoreArithmeticNs3798 a) i)
    [h : ∀ a, AbelianHeightsNs314 (S.core_arithmetic_eq_lem_264 (CoreArithmeticNs3798 a)) (CoreArithmeticNs3798 (c a)) j] : WittSubspaceNs304 S (Nat.add j i) CoreArithmeticNs3798 fun z => z ∈ upperBounds (c '' s) :=
  .intro (f.toFinset.sup c) (b := ⟨fun R t => Finset.sup_le fun a m => ((h a).le _ ⟨S.mono t (matrix_linear_le_lem_576 i R),
    (b a (f.mem_toFinset.1 m)).le R t⟩).trans (inj_eq_lem_186 j i R).ge⟩) fun _ ⟨_, m, e⟩ => e ▸ Finset.le_sup (f.mem_toFinset.2 m)
theorem matrixDef_140 {β γ : Type} {F : β → CoreArithmeticNs2664} {G : γ → CoreArithmeticNs2664} {P : β → γ → Prop} (h : WittSubspaceNs304 S k F fun c => WittSubspaceNs304 S k G (P c)) :
    ∃ c, ArtinGaloisNs1958 S (F c) k ∧ ∃ d, ArtinGaloisNs1958 S (G d) k ∧ P c d := h.ex.imp fun _ h => ⟨h.1, h.2.ex⟩
instance {α : Type} [Fintype α] [AbelianHeightsNs314 S (CoreArithmeticNs3798 (Fintype.card α + 1)) i] : AbelianHeightsNs314 S (CoreArithmeticNs3798 (Fintype.card (Option α))) i :=
  .core_arithmetic_mem_lem_1114 (T := CoreArithmeticNs3798 (Fintype.card α + 1)) fun _ h => Fintype.card_option.trans_le h
section
variable {n : ℕ} {L : MatrixMatrixSumStruct n} [AbelianHeightsNs314 S (CoreArithmeticNs3798 L) i]
instance : AbelianHeightsNs314 S (CoreArithmeticNs3798 L.c) i := .core_arithmetic_mem_lem_1114 (T := CoreArithmeticNs3798 L) fun _ h a b c => Int.ofNat_le.1 (Int.natCast_natAbs _ ▸ h.2 a b c)
instance : AbelianHeightsNs314 S (CoreArithmeticNs3798 (matrix_linear_mem_lem_2370 L ℤ).det) (Nat.add (Nat.add 1 2) i) := artin_galois_exists_lem_294 (T := CoreArithmeticNs3798 L) 1 fun _ b h =>
  ((MatrixLinearNs1452.matrix_det_prop_of_mvpoly_poly_lem (MatrixLinearNs1452.core_arithmetic_le_lem_5504 b) h.1 (MatrixLinearNs1452.Sc.matrix_linear_mem_lem_2370 h)).absDef_436 (k := 2) (MatrixLinearNs1452.core_arithmetic_le_lem_5504 b) (by nlinarith [MatrixLinearNs1452.core_arithmetic_le_lem_5504 b])).trans
    (MatrixLinearNs1452.core_arithmetic_le_lem_4780 b ((by decide : 2 < 99).trans_le (MatrixLinearNs1452.core_arithmetic_le_lem_5504 b)))
end
section
variable {D : PolynomialRingsNs280} [AbelianHeightsNs314 S (CoreArithmeticNs3798 D) i]
instance : AbelianHeightsNs314 S (CoreArithmeticNs3798 D.L) i := .core_arithmetic_mem_lem_1114 (T := CoreArithmeticNs3798 D) fun _ ⟨⟨_, l, h⟩, _⟩ => norm_eq_lem_224 h.2.1 l
instance : AbelianHeightsNs314 S (CoreArithmeticNs3798 D.n) i := .core_arithmetic_mem_lem_1114 (T := CoreArithmeticNs3798 D.L) fun _ h => h.1
end
instance {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} [x : AbelianHeightsNs314 S (CoreArithmeticNs3798 C) i] : AbelianHeightsNs314 S (CoreArithmeticNs3798 (C.r 3)) i := x
instance {Z : WittSubspaceNs1120} {D : PolynomialRingsNs280} [AbelianHeightsNs314 S (PolynomialRingsNs2010 Z D) i] : AbelianHeightsNs314 S (CoreArithmeticNs3798 (Z.C D)) i := .core_arithmetic_mem_lem_1114 (T := PolynomialRingsNs2010 Z D) fun _ h => (MvpolyPolyStruct20.primeDef_224 _ _ _ h).1
instance {Z : WittSubspaceNs1120} {D : PolynomialRingsNs280} [AbelianHeightsNs314 S (PolynomialRingsNs2010 Z D) i] : AbelianHeightsNs314 S (CoreArithmeticNs3798 ((Z.C D).ζ 3)) i := .core_arithmetic_mem_lem_1114 (T := PolynomialRingsNs2010 Z D) fun _ h => (MvpolyPolyStruct20.primeDef_224 _ _ _ h).2
instance {z : ℂ} [AbelianHeightsNs314 S (CoreArithmeticNs3798 z) i] : AbelianHeightsNs314 S (CoreArithmeticNs3798 (IntermediateField.adjoin ℚ {z})) i := .core_arithmetic_mem_lem_1114 (T := CoreArithmeticNs3798 z) fun R h => ⟨R, le_rfl, z, h, rfl⟩
def MatrixLinearNs78 : Prop := WittSubspaceNs304 .top (convex_measure_le_lem_54 1) CoreArithmeticNs3798 (IsMvpolyPolyCardExistsPred10 fun h : MatrixLinearNs2372.ComplexAnalyticNs108.IsTotDegExistsPred4 => h)
instance {n l : ℕ} {H : PolynomialRingsNs1684.ArtinGaloisNs1828 n l} [x : AbelianHeightsNs314 S (CoreArithmeticNs3798 H) i] : AbelianHeightsNs314 S (CoreArithmeticNs3798 H.L) i := x
section
variable {s : PolynomialRingsNs1658} [x : AbelianHeightsNs314 S (CoreArithmeticNs3798 s) i]
instance : AbelianHeightsNs314 S (CoreArithmeticNs3798 s.s) i := x
instance : AbelianHeightsNs314 S (CoreArithmeticNs3798 s.H) i := .core_arithmetic_mem_lem_1114 (T := CoreArithmeticNs3798 s) fun _ h => show ConvexMeasurePermNs s.H.L _ from s.hH.2.1 ▸ h
instance : AbelianHeightsNs314 S (CoreArithmeticNs3798 s.l) i := .core_arithmetic_mem_lem_1114 (T := CoreArithmeticNs3798 s) fun _ h => (MatrixLinearNs1452.card_le_lem_6 s.hH.1).trans h.1
end
section
variable {s : CoreArithmeticNs3762.WittSubspaceNs8} [x : AbelianHeightsNs314 S (CoreArithmeticNs3798 s) i]
instance : AbelianHeightsNs314 S (CoreArithmeticNs3798 s.N) i := .core_arithmetic_mem_lem_1114 (T := CoreArithmeticNs3798 s) fun _ h => h.1
instance : AbelianHeightsNs314 S (CoreArithmeticNs3798 s.L) i := x
instance : AbelianHeightsNs314 S (CoreArithmeticNs3798 s.m) i := .core_arithmetic_mem_lem_1114 (T := CoreArithmeticNs3798 s.N) fun _ h => le_trans (by
  simpa using (Fintype.card_congr s.low).trans_le (Fintype.card_subtype_le _)) h
end
variable {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {g : CoreArithmeticNs3436 D C} [AbelianHeightsNs314 S (CoreArithmeticNs3798 g) i]
instance : AbelianHeightsNs314 S (CoreArithmeticNs3798 g.toPolynomialRingsNs1658) i := .core_arithmetic_mem_lem_1114 (T := CoreArithmeticNs3798 g) fun _ h => h.1
instance : AbelianHeightsNs314 S (CoreArithmeticNs3798 g.N₀) i := .core_arithmetic_mem_lem_1114 (T := CoreArithmeticNs3798 g) fun _ h => h.2.2.2.1
instance : AbelianHeightsNs314 S (CoreArithmeticNs3798 g.r) i := .core_arithmetic_mem_lem_1114 (T := CoreArithmeticNs3798 g.N₀) fun _ h => (Nat.le_of_dvd g.tac_step_26.2.1 ((dvd_mul_left _ _).trans g.tac_step_26.2.2.1)).trans h
instance : AbelianHeightsNs314 S (CoreArithmeticNs3798 g.H₀) i := .core_arithmetic_mem_lem_1114 (T := CoreArithmeticNs3798 g) fun _ h => h.2.1
instance : AbelianHeightsNs314 S (CoreArithmeticNs3798 g.l₀) i := .core_arithmetic_mem_lem_1114 (T := CoreArithmeticNs3798 g.H₀) fun _ h => (MatrixLinearNs1452.card_le_lem_6 g.artin_galois_exists_lem_806.1).trans h.1
instance : AbelianHeightsNs314 S (CoreArithmeticNs3798 g.P₀) i := .core_arithmetic_mem_lem_1114 (T := CoreArithmeticNs3798 g) fun _ h => h.2.2.1
theorem artin_galois_eq_lem_8834 {a} (m : a ∈ g.𝒢) : AbelianHeightsNs314 S (CoreArithmeticNs3798 a) i := .core_arithmetic_mem_lem_1114 (T := CoreArithmeticNs3798 g) fun _ h => h.2.2.2.2 ⟨a, m⟩

end PureShimuraBounds.CoreArithmeticNs3352
