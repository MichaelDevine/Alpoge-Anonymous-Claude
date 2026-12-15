import Proofs.ArtinGalois.PureShimuraBoundsContainsSpecialLinear
import Proofs.ArtinGalois.PureShimuraBoundsAbs436
import Proofs.CoreArithmetic.CoreArithmeticNs3752CoreArithmeticEq
import Proofs.MatrixLinear.MatrixLinearNs1676MatrixLinearProducts
import Proofs.ArtinGalois.TMatrixLinearNs1132

set_option autoImplicit false
set_option synthInstance.checkSynthOrder false
noncomputable section
namespace PureShimuraBounds.CoreArithmeticNs3752
open PureShimura Matrix
open PureShimura.W (coreArithmeticDef_224 artin_galois_iff_lem_86)
open PureShimura.CoreArithmeticNs3740 (polynomial_rings_eq_of_matrix_lem_166 matrix_linear_eq_lem_5424 ConvexMeasureCellNs6 MatrixStruct80 ArtinGaloisNs2300 CoreArithmeticNs466 ArtinGaloisNs842 ArtinGaloisNs72)
def IsMvpolyPolyCardExistsPred10 {X : Prop} {α : Type} {P : α → Prop} (_ : X → ∃ a, P a) := P
def coreArithmeticDef_106 {X : Prop} {P : ℕ → Prop} (_ : X → MatrixLinearNs2372.ConvexMeasureNs412 P) := P
def artinGaloisDef_500 {X : Prop} {P : ℕ → ℕ → Prop} (_ : X → MatrixLinearNs2372.ConvexMeasureNs412 fun M => ∃ c, P M c) := P
instance h_step_hyp_47820 (n : ℕ) : Sized2 (MatrixMatrixSumStruct n) := ⟨fun L => (CoreArithmeticNs3798 n).core_arithmetic_eq_lem_264 (CoreArithmeticNs3798 L.c)⟩
instance h_step_hyp_14560 : Sized2 PolynomialRingsNs280 := ⟨fun D => .convexMeasureDef_16 fun R => ContainsSpecialLinear R ∧ ConvexMeasurePermNs D.L R ∧ IsArtinGaloisEqPred1018 ℝ R D.y₀⟩
def IsArtinGaloisEqPred2082 {σ K : Type} [CommRing K] (x : σ → K) : CoreArithmeticNs2664 := ⟨fun R => ∀ i, PolynomialRingsNs410 R (x i), fun h l i =>
  let ⟨P, a, b, c, d⟩ := h i; ⟨P, a, b.trans l, fun j => (c j).trans (by exact_mod_cast l), d⟩⟩
def IsMatrixAbsExistsPred10 (D : PolynomialRingsNs280) : CoreArithmeticNs2664 := .convexMeasureDef_16 fun R => ∃ J ∈ D.X, ∃ (E : _) (r : ℕ) (A : Matrix (Fin r) (Fin r) ℤ) (P : Lie.MatrixLinearNs946 D.L J E A ⊤),
  Lie.CombinatoricsGraphNs366 E ∧ P.Full ∧ Aᵀ = A ∧ 2 ≤ r ∧ E ≤ IntermediateField.adjoin ℚ {z ∈ E | PolynomialRingsNs410 R z} ∧ ∀ i, (IsArtinGaloisEqPred2082 (P.e i)).p R ∧ (IsArtinGaloisEqPred2082 (P.f i)).p R
abbrev PolynomialRingsNs1074 (D : PolynomialRingsNs280) : CoreArithmeticNs2664 := (CoreArithmeticNs3798 D).core_arithmetic_eq_lem_264 (IsMatrixAbsExistsPred10 D)
abbrev MatrixLinearNs332 (D : PolynomialRingsNs280) (y : IsPolynomialRingsEqPred490 D.n ℝ) (t : Fin 2 → CoreArithmeticNs1920 D.n ℚ) : CoreArithmeticNs2664 := (PolynomialRingsNs1074 D).core_arithmetic_eq_lem_264 ((IsArtinGaloisEqPred2082 y).core_arithmetic_eq_lem_264 (CoreArithmeticNs3798 t))
abbrev PolynomialRingsNs988 {n : ℕ} (H : PolynomialRingsNs280) (φ : Matrix (Fin n) (Fin H.n) ℚ) (c : IsPolynomialRingsEqPred490 n ℝ) : CoreArithmeticNs2664 := (CoreArithmeticNs3798 H).core_arithmetic_eq_lem_264 ((CoreArithmeticNs3798 φ).core_arithmetic_eq_lem_264 (IsArtinGaloisEqPred2082 c))
section
variable {D : PolynomialRingsNs280} {m k : ℕ} (ρ : Fin D.n → CoreArithmeticNs1920 m ℚ) (ψ a : CoreArithmeticNs1920 m ℚ)
def IsMvpolyPolyMatrixExistsPred66 (φ : Matrix (Fin D.n) (Fin k) ℚ) (e : CoreArithmeticNs1920 m ℚ) : CoreArithmeticNs2664 := .convexMeasureDef_16 fun R => ∃ Ψ : CoreArithmeticNs1920 m (MvPolynomial (Fin m × Fin m) ℚ),
  (∀ i j, PolynomialRingsNs8 R (Ψ i j)) ∧ IsMvpolyPolyCardExistsPred10 (fun h : CoreArithmeticNs466 ρ ψ a 0 φ e => h.ext) Ψ
abbrev matrixDef_674 (φ : Matrix (Fin D.n) (Fin k) ℚ) (e : CoreArithmeticNs1920 m ℚ) : CoreArithmeticNs2664 := (CoreArithmeticNs3798 e).core_arithmetic_eq_lem_264 (IsMvpolyPolyMatrixExistsPred66 ρ ψ a φ e)
variable (y : IsPolynomialRingsEqPred490 D.n ℝ) (z : CoreArithmeticNs1920 m ℝ) (t : Fin 2 → CoreArithmeticNs1920 D.n ℚ) (e : Fin 2 → CoreArithmeticNs1920 m ℚ)
abbrev MatrixLinearNs2588 : CoreArithmeticNs2664 := (MatrixLinearNs332 D y t).core_arithmetic_eq_lem_264 ((CoreArithmeticNs3798 m).core_arithmetic_eq_lem_264 ((CoreArithmeticNs3798 ρ).core_arithmetic_eq_lem_264 ((CoreArithmeticNs3798 ψ).core_arithmetic_eq_lem_264 ((CoreArithmeticNs3798 a).core_arithmetic_eq_lem_264 ((IsArtinGaloisEqPred2082 fun p : _ × _ => z p.1 p.2).core_arithmetic_eq_lem_264 (CoreArithmeticNs3798 e))))))
def IsArtinGaloisExistsPred484 (Q : CoreArithmeticNs2664 → Prop) : Prop := ArtinGaloisNs2300 ρ ψ a y z t e ∧ Q (MatrixLinearNs2588 ρ ψ a y z t e) ∧ ∀ i, ∃ H φ c y' t', MatrixStruct80 D (t i) H φ c ∧ CoreArithmeticNs3740.CutOutInWeight H y' t' ∧
  Q ((MatrixLinearNs332 H y' t').core_arithmetic_eq_lem_264 (PolynomialRingsNs988 H φ c)) ∧ ∀ j, ∃ H' φ' c' e', MatrixStruct80 H (t' j) H' φ' c' ∧ e' * e i = e' ∧ (∀ b ∈ ConvexMeasureCellNs6 ρ a φ, b * polynomial_rings_eq_of_matrix_lem_166 e' = polynomial_rings_eq_of_matrix_lem_166 e' * b) ∧
    CoreArithmeticNs466 ρ ψ a (coreArithmeticDef_224 φ y' + c) (φ * φ') e' ∧ Q ((PolynomialRingsNs988 H' φ' c').core_arithmetic_eq_lem_264 (matrixDef_674 ρ ψ a (φ * φ') e'))
end
def IsArtinGaloisExistsPred508 (D : PolynomialRingsNs280) (y : IsPolynomialRingsEqPred490 D.n ℝ) (t : Fin 2 → CoreArithmeticNs1920 D.n ℚ) : CoreArithmeticNs2664 := .convexMeasureDef_16 fun R => ∃ m ρ ψ a z e, IsArtinGaloisExistsPred484 (m := m) ρ ψ a y z t e (·.p R)
abbrev CoreArithmeticNs1934 (D : PolynomialRingsNs280) (y : IsPolynomialRingsEqPred490 D.n ℝ) (t : Fin 2 → CoreArithmeticNs1920 D.n ℚ) : CoreArithmeticNs2664 := (MatrixLinearNs332 D y t).core_arithmetic_eq_lem_264 (IsArtinGaloisExistsPred508 D y t)
def IsArtinGaloisExistsPred224 (D : PolynomialRingsNs280) : CoreArithmeticNs2664 := .convexMeasureDef_16 fun R => ∃ y t, ArtinGaloisNs842 D y t ∧ (CoreArithmeticNs1934 D y t).p R
def IsArtinGaloisExistsPred98 {H : PolynomialRingsNs280} (s : CoreArithmeticNs1920 H.n ℚ) : CoreArithmeticNs2664 := .convexMeasureDef_16 fun R => ∃ H' φ' c', MatrixStruct80 H s H' φ' c' ∧ (PolynomialRingsNs988 H' φ' c').p R
instance h_step_hyp_57668 {D : PolynomialRingsNs280} {t} : Sized2 (MatrixLinearNs1676.CombinatoricsGraphNs618 D t) := ⟨fun W => .all fun i => ((MatrixLinearNs332 (W.H i) (W.y i) (W.s i)).core_arithmetic_eq_lem_264 (PolynomialRingsNs988 (W.H i) (W.φ i) (W.c i))).core_arithmetic_eq_lem_264
  (.all fun j => IsArtinGaloisExistsPred98 (W.s i j))⟩
variable [Sc] {S T U : CoreArithmeticNs2664} {i j k : ℕ} {β : Type} {F : β → CoreArithmeticNs2664} {P Q : β → Prop}
theorem IsCoreArithmeticExistsPred22 {X : (CoreArithmeticNs2664 → Prop) → Prop} (m : ∀ Q Q' : CoreArithmeticNs2664 → Prop, (∀ T, Q T → Q' T) → X Q → X Q') (o : X fun _ => True) :
    X (ArtinGaloisNs1958 (.convexMeasureDef_16 fun R => X (·.p R)) · 0) := by
  classical
  by_cases h : ∃ R, X (·.p R)
  · exact m _ _ (fun T t => ⟨fun R ⟨r, l, x⟩ => T.mono t ((Nat.find_min' h x).trans l)⟩) (Nat.find_spec h)
  · exact m _ _ (fun T _ => ⟨fun R ⟨r, _, x⟩ => (h ⟨r, x⟩).elim⟩) o
theorem artin_galois_exists_lem_682 {D y t} (h : ArtinGaloisNs842 D y t) : ∃ m ρ ψ a z e, IsArtinGaloisExistsPred484 (m := m) ρ ψ a y z t e (ArtinGaloisNs1958 (IsArtinGaloisExistsPred508 D y t) · 0) :=
  IsCoreArithmeticExistsPred22 (X := fun Q => ∃ m ρ ψ a z e, IsArtinGaloisExistsPred484 (m := m) ρ ψ a y z t e Q) (fun _ _ q ⟨m, ρ, ψ, a, z, e, d, s, u⟩ => ⟨m, ρ, ψ, a, z, e, d, q _ s, fun i =>
    let ⟨H, φ, c, y', t', h1, h2, h3, v⟩ := u i; ⟨H, φ, c, y', t', h1, h2, q _ h3, fun j =>
      let ⟨H', φ', c', e', g1, g2, coreArithmeticDef_2204, artin_galois_eq_lem_10278, artin_galois_eq_lem_1364⟩ := v j; ⟨H', φ', c', e', g1, g2, coreArithmeticDef_2204, artin_galois_eq_lem_10278, q _ artin_galois_eq_lem_1364⟩⟩⟩)
  (let ⟨m, ρ, ψ, a, z, e, d⟩ := h; ⟨m, ρ, ψ, a, z, e, d, trivial, fun i => let ⟨H, φ, c, y', t', h1, h2, v⟩ := d.sub i
    ⟨H, φ, c, y', t', h1, h2, trivial, fun j => let ⟨H', φ', c', e', g1, g2, coreArithmeticDef_2204, artin_galois_eq_lem_10278⟩ := v j; ⟨H', φ', c', e', g1, g2, coreArithmeticDef_2204, artin_galois_eq_lem_10278, trivial⟩⟩⟩)
theorem artin_galois_exists_lem_50 {D} (h : ArtinGaloisNs72 D) : ∃ y t, ArtinGaloisNs842 D y t ∧ ArtinGaloisNs1958 (IsArtinGaloisExistsPred224 D) (CoreArithmeticNs1934 D y t) 0 :=
  IsCoreArithmeticExistsPred22 (X := fun Q => ∃ y t, ArtinGaloisNs842 D y t ∧ Q (CoreArithmeticNs1934 D y t)) (fun _ _ q ⟨y, t, a, b⟩ => ⟨y, t, a, q _ b⟩) (let ⟨y, t, a⟩ := h; ⟨y, t, a, trivial⟩)
theorem artin_galois_exists_lem_702 {H : PolynomialRingsNs280} {s} (h : ∃ H' φ' c', MatrixStruct80 H s H' φ' c') : ∃ H' φ' c', MatrixStruct80 H s H' φ' c' ∧ ArtinGaloisNs1958 (IsArtinGaloisExistsPred98 s) (PolynomialRingsNs988 H' φ' c') 0 :=
  IsCoreArithmeticExistsPred22 (X := fun Q => ∃ H' φ' c', MatrixStruct80 H s H' φ' c' ∧ Q (PolynomialRingsNs988 H' φ' c')) (fun _ _ q ⟨x, y, t, a, b⟩ => ⟨x, y, t, a, q _ b⟩)
    (let ⟨x, y, t, a⟩ := h; ⟨x, y, t, a, trivial⟩)
theorem ArtinGaloisNs1958.core_arithmetic_mem_lem_6 (b : ArtinGaloisNs1958 S (T.core_arithmetic_eq_lem_264 U) i) : ArtinGaloisNs1958 S T i := ⟨fun R s => (b.le R s).1⟩
theorem ArtinGaloisNs1958.r (b : ArtinGaloisNs1958 S (T.core_arithmetic_eq_lem_264 U) i) : ArtinGaloisNs1958 S U i := ⟨fun R s => (b.le R s).2⟩
instance (priority := 90) AbelianHeightsNs314.poly_tot_deg_mem_of_mvpoly_lem {V : CoreArithmeticNs2664} [x : ArtinGaloisNs1958 V (T.core_arithmetic_eq_lem_264 U) i] {W : CoreArithmeticNs2664} [z : ArtinGaloisNs846 (T.core_arithmetic_eq_lem_264 U) W] [y : AbelianHeightsNs314 S V j] : AbelianHeightsNs314 S W (Nat.add i j) :=
  ⟨fun R s => W.mono (z.le _ (x.le _ (y.le R s))) (inj_eq_lem_186 i j R).ge⟩
instance AbelianHeightsNs314.matrixLinearDef_724 {D : PolynomialRingsNs280} [AbelianHeightsNs314 S (CoreArithmeticNs3798 D) i] : AbelianHeightsNs314 S (CoreArithmeticNs3798 D.L) i := .core_arithmetic_mem_lem_1114 (T := CoreArithmeticNs3798 D) fun _ ⟨_, l, h⟩ =>
  ⟨h.2.1.1.trans l, fun a b c => le_trans (Int.ofNat_le.1 (Int.natCast_natAbs _ ▸ h.2.1.2 a b c)) l⟩
instance AbelianHeightsNs314.deriv_norm_integral_le_lem_2 {D : PolynomialRingsNs280} [AbelianHeightsNs314 S (CoreArithmeticNs3798 D) i] : AbelianHeightsNs314 S (CoreArithmeticNs3798 D.n) i := .core_arithmetic_mem_lem_1114 (T := CoreArithmeticNs3798 D.L) fun _ h => h.1
instance AbelianHeightsNs314.artin_galois_eq_lem_88 {n : ℕ} {L : MatrixMatrixSumStruct n} [AbelianHeightsNs314 S (CoreArithmeticNs3798 L) i] : AbelianHeightsNs314 S (CoreArithmeticNs3798 L.c) i := .core_arithmetic_mem_lem_1114 (T := CoreArithmeticNs3798 L) fun _ h => h.2
theorem ArtinGaloisNs1958.eq {α : Type} [Sized2 α] {a b : α} (h : a = b) : ArtinGaloisNs1958 (CoreArithmeticNs3798 b) (CoreArithmeticNs3798 a) 0 := ⟨fun _ e => h ▸ e⟩
instance (priority := 70) AbelianHeightsNs314.lam {α γ : Type} [Sized2 γ] {f : α → γ} [x : ∀ z, AbelianHeightsNs314 S (CoreArithmeticNs3798 (f z)) i] : AbelianHeightsNs314 S (CoreArithmeticNs3798 (no_index f)) i := ⟨fun R s z => (x z).le R s⟩
instance AbelianHeightsNs314.all {α : Type} {f : α → CoreArithmeticNs2664} [x : ∀ z, AbelianHeightsNs314 S (f z) i] : AbelianHeightsNs314 S (.all f) i := ⟨fun R s z => (x z).le R s⟩
instance AbelianHeightsNs314.val_fld_6062 {n : ℕ} {s : Fin n} [AbelianHeightsNs314 S (CoreArithmeticNs3798 n) i] : AbelianHeightsNs314 S (CoreArithmeticNs3798 s.1) i := .core_arithmetic_mem_lem_1114 (T := CoreArithmeticNs3798 n) fun _ h => s.2.le.trans h
instance AbelianHeightsNs314.card_le_lem_306 {ι : Type} [Fintype ι] [x : AbelianHeightsNs314 S (CoreArithmeticNs3798 (Fintype.card ι + 1)) i] : AbelianHeightsNs314 S (CoreArithmeticNs3798 (Fintype.card (Option ι))) i :=
  .core_arithmetic_mem_lem_1114 (x := x) fun _ h => (Fintype.card_option (α := ι)).trans_le h
instance AbelianHeightsNs314.witt_subspace_le_of_fin_place_ideal_lem_2 {n a : ℕ} [AbelianHeightsNs314 S (CoreArithmeticNs3798 n) i] : AbelianHeightsNs314 S (IsCoreArithmeticEqPred908 fun c => n ≤ c + a) i := .core_arithmetic_mem_lem_1114 (T := CoreArithmeticNs3798 n) fun _ h _ m => le_add_right (le_trans h m)
instance AbelianHeightsNs314.abs_eq_lem_82 {a b : ℤ} [x : AbelianHeightsNs314 S (CoreArithmeticNs3798 (a.natAbs * b.natAbs)) i] : AbelianHeightsNs314 S (CoreArithmeticNs3798 (a * b)) i := .core_arithmetic_mem_lem_1114 (x := x) fun _ h => (Int.natAbs_mul a b).trans_le h
instance AbelianHeightsNs314.val_fld_950 {a : ℕ} [x : AbelianHeightsNs314 S (CoreArithmeticNs3798 a) i] : AbelianHeightsNs314 S (CoreArithmeticNs3798 (no_index (OfNat.ofNat a : ℤ))) i := x
theorem core_arithmetic_eq_lem_5852 (q : ℚ) : |q| ≤ q.num.natAbs := by
  rw [Rat.abs_def, Rat.divInt_eq_div]
  exact div_le_self (by positivity) (by exact_mod_cast q.den_pos)
instance AbelianHeightsNs314.val_fld_3048 {q : ℚ} [AbelianHeightsNs314 S (CoreArithmeticNs3798 q) i] : AbelianHeightsNs314 S (CoreArithmeticNs3798 ⌈q⌉₊) i := .core_arithmetic_mem_lem_1114 (T := CoreArithmeticNs3798 q) fun _ h =>
  Nat.ceil_le.2 ((le_abs_self q).trans ((core_arithmetic_eq_lem_5852 q).trans (Nat.cast_le.2 h.1)))
instance AbelianHeightsNs314.submoduleMatrixMatrixDef_2 {q : ℚ} [AbelianHeightsNs314 S (CoreArithmeticNs3798 q) i] : AbelianHeightsNs314 S (CoreArithmeticNs3798 (q : ℝ)) i := .core_arithmetic_mem_lem_1114 (T := CoreArithmeticNs3798 q) fun R h =>
  show |(q : ℝ)| ≤ R by exact_mod_cast (core_arithmetic_eq_lem_5852 q).trans (Nat.cast_le.2 h.1)
instance AbelianHeightsNs314.witt_subspace_eq_lem_1118 {p q : ℚ} [AbelianHeightsNs314 S (CoreArithmeticNs3798 p) i] [AbelianHeightsNs314 S (CoreArithmeticNs3798 q) j] : AbelianHeightsNs314 S (CoreArithmeticNs3798 (p * q)) (Nat.add 1 (Nat.add i j)) := .val_sum_le_lem_4 (T := CoreArithmeticNs3798 p) (U := CoreArithmeticNs3798 q) fun R h h' =>
  ⟨le_trans (by rw [Rat.mul_num]; exact (Int.natAbs_ediv_le_natAbs _ _).trans (Int.natAbs_mul _ _).le) ((Nat.mul_le_mul h.1 h'.1).trans (tensorPower R).2.1),
    (Nat.le_of_dvd (Nat.mul_pos p.den_pos q.den_pos) (Rat.mul_den_dvd p q)).trans ((Nat.mul_le_mul h.2 h'.2).trans (tensorPower R).2.1)⟩
theorem core_arithmetic_eq_lem_244 (c : ℕ → ℕ) (n : ℕ) : WittSubspaceNs304 (CoreArithmeticNs3798 ((Finset.range (n + 1)).sup c)) 0 CoreArithmeticNs3798 (· ∈ upperBounds (c '' Set.Iic n)) :=
  ⟨(Finset.range (n + 1)).sup c, by rintro _ ⟨m, l, rfl⟩; exact Finset.le_sup (Finset.mem_range.2 (Nat.lt_succ_of_le l))⟩
theorem val_le_lem_282 {P : ℕ → ℕ → Prop} (h : ∀ m, WittSubspaceNs304 (CoreArithmeticNs3798 m) k CoreArithmeticNs3798 (P m)) (n : ℕ) : WittSubspaceNs304 (CoreArithmeticNs3798 n) k CoreArithmeticNs3798 fun c₀ => ∀ m ≤ n, ∃ c ≤ c₀, P m c := by
  choose c b hc using fun m => (h m).ex
  exact .intro ((Finset.range (n + 1)).sup c) (b := ⟨fun R s => Finset.sup_le fun m l => (b m).le R
    ((Nat.le_of_lt_succ (Finset.mem_range.1 l)).trans s)⟩) fun m l => ⟨c m, Finset.le_sup (Finset.mem_range.2 (by omega)), hc m⟩
theorem WittSubspaceNs304.sum_mem_lem_736 (f : ∀ c, P c → Q c) (h : WittSubspaceNs304 S k F P) : ∃ c, Q c := h.core_arithmetic_eq_lem_15082.imp f
theorem WittSubspaceNs304.le {b : ℕ} {P : ℕ → Prop} (h : ∃ c ≤ b, P c) : WittSubspaceNs304 (CoreArithmeticNs3798 b) 0 CoreArithmeticNs3798 P := let ⟨c, l, h⟩ := h; .intro c (b := .polynomial_rings_prop_lem_664 l) h
theorem artin_galois_le_lem_2216 (R : ℕ) : ContainsSpecialLinear (MatrixLinearNs2282 2 R) := (AbelianHeightsNs314.core_arithmetic_eq_lem_126 (S := .top) (a := 65536)).le R trivial
theorem core_arithmetic_le_lem_2526 (j R : ℕ) : A j R ≤ MatrixLinearNs2282 j R := Monotone.iterate_le_of_le (ack_mono_right 6) Sc.le j R
theorem WittSubspaceNs304.matrix_linear_mem_of_mvpoly_poly_lem_134 (o : ∃ c, P c) (h : ∀ R, ContainsSpecialLinear R → S.p R → ∃ c, (F c).p (MatrixLinearNs2282 j R) ∧ P c) : WittSubspaceNs304 S (Nat.add j 2) F P :=
  .convexMeasureDef_16 o fun R s => inj_eq_lem_186 j 2 R ▸ h _ (artin_galois_le_lem_2216 R) (S.mono s (matrix_linear_le_lem_576 2 R))
theorem WittSubspaceNs304.abelianHeightsDef_120 (o : ∃ c, P c) (h : ∀ R, ContainsSpecialLinear R → S.p R → ∃ c, (F c).p (A j R) ∧ P c) : WittSubspaceNs304 S (Nat.add j 2) F P :=
  .matrix_linear_mem_of_mvpoly_poly_lem_134 o fun R b s => (h R b s).imp fun c x => ⟨(F c).mono x.1 (core_arithmetic_le_lem_2526 j R), x.2⟩
theorem PolynomialRingsNs1260.convexMeasureDef_16 {f : ℕ → ℕ} (h : ∃ c, ∀ X, 2 ≤ X → f X ≤ X ^ c) : PolynomialRingsNs1260 f := core_arithmetic_eq_lem_6160 h
theorem artin_galois_le_lem_1452 (x : ℝ) : WittSubspaceNs304 (CoreArithmeticNs3798 x) 0 CoreArithmeticNs3798 fun n : ℕ => x ≤ n := ⟨⌈x⌉₊, Nat.le_ceil x⟩
theorem artin_galois_lt_lem_24 (x : ℝ) : WittSubspaceNs304 (CoreArithmeticNs3798 x) 9 CoreArithmeticNs3798 fun n : ℕ => x < n := ⟨⌈x⌉₊ + 1, (Nat.le_ceil x).trans_lt (by simp)⟩
theorem artin_galois_lt_lem_358 (x : ℝ) : WittSubspaceNs304 (CoreArithmeticNs3798 x) 0 CoreArithmeticNs3798 fun n : ℕ => x < 2 ^ n := ⟨⌈x⌉₊, (Nat.le_ceil x).trans_lt (by exact_mod_cast Nat.lt_two_pow_self)⟩
def ConvexMeasureNs412 (k : ℕ) (S : CoreArithmeticNs2664) (P : ℕ → Prop) : Prop := WittSubspaceNs304 S k CoreArithmeticNs3798 fun M₀ : ℕ => 0 < M₀ ∧ ∀ M, 0 < M → M₀ ∣ M → P M
theorem ConvexMeasureNs412.core_arithmetic_eq_lem_264 {P Q : ℕ → Prop} (a : ConvexMeasureNs412 i S P) (b : ConvexMeasureNs412 j T Q) : ConvexMeasureNs412 (Nat.add 1 (Nat.add i j)) (S.core_arithmetic_eq_lem_264 T) fun M => P M ∧ Q M := by
  obtain ⟨x, u, x0, a⟩ := a.ex
  obtain ⟨y, v, sumDef_200, b⟩ := b.ex
  have : AbelianHeightsNs314 (S.core_arithmetic_eq_lem_264 T) (CoreArithmeticNs3798 x) i := ⟨fun R s => u.le R s.1⟩
  have : AbelianHeightsNs314 (S.core_arithmetic_eq_lem_264 T) (CoreArithmeticNs3798 y) j := ⟨fun R s => v.le R s.2⟩
  exact .intro (x * y) (b := ⟨(AbelianHeightsNs314.mul (i := i) (j := j)).le⟩) ⟨Nat.mul_pos x0 sumDef_200, fun M m d =>
    ⟨a M m ((Nat.dvd_mul_right x y).trans d), b M m ((Nat.dvd_mul_left y x).trans d)⟩⟩
def IsArtinGaloisExistsPred504 : Prop := ∀ g, WittSubspaceNs304 (CoreArithmeticNs3798 g) (convex_measure_le_lem_54 1) CoreArithmeticNs3500 (IsMvpolyPolyCardExistsPred10 fun h : MatrixLinearNs2372.IsArtinGaloisExistsPred504 => h g)
def IsConvexMeasureEqPred2 : Prop := ∀ g (c : ℝ), 0 < c → ConvexMeasureNs412 (convex_measure_le_lem_54 1) ((CoreArithmeticNs3798 g).core_arithmetic_eq_lem_264 (CoreArithmeticNs3500 c)) fun M => 4 ∣ M ∧ ∃ 𝒯, MatrixLinearNs2372.Base g M c 𝒯
def IsArtinGaloisExistsPred268 : Prop := ∀ g, ConvexMeasureNs412 (convex_measure_le_lem_54 1) (CoreArithmeticNs3798 g) (coreArithmeticDef_106 fun h : MatrixLinearNs2372.IsArtinGaloisExistsPred268 => h g)
def IsMatrixLinearExistsPred50 : Prop := ∀ g, ConvexMeasureNs412 (convex_measure_le_lem_54 1) (CoreArithmeticNs3798 g) (coreArithmeticDef_106 fun h : MatrixLinearNs2372.IsMatrixLinearExistsPred50 => h g)
def ComplexAnalyticNs108 : Prop := ∀ g, ConvexMeasureNs412 (convex_measure_le_lem_54 1) (CoreArithmeticNs3798 g) fun M => WittSubspaceNs304 ((CoreArithmeticNs3798 g).core_arithmetic_eq_lem_264 (CoreArithmeticNs3798 M)) (convex_measure_le_lem_54 1) CoreArithmeticNs3798 (artinGaloisDef_500 (fun h : MatrixLinearNs2372.MatrixLinearNs1854.ComplexAnalyticNs108 => h g) M)
instance IsArtinGaloisExistsPred504.coe : Coe IsArtinGaloisExistsPred504 MatrixLinearNs2372.IsArtinGaloisExistsPred504 := ⟨fun h g => (h g).core_arithmetic_eq_lem_15082⟩
instance IsConvexMeasureEqPred2.coe : Coe IsConvexMeasureEqPred2 MatrixLinearNs2372.IsConvexMeasureEqPred2 := ⟨fun h g c p => (h g c p).core_arithmetic_eq_lem_15082⟩
instance IsMatrixLinearExistsPred50.coe : Coe IsMatrixLinearExistsPred50 MatrixLinearNs2372.IsMatrixLinearExistsPred50 := ⟨fun h g => (h g).core_arithmetic_eq_lem_15082⟩
end PureShimuraBounds.CoreArithmeticNs3752
