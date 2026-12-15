import Mathlib
import Proofs.MatrixLinear.MatrixLinearNs2726Abs436

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace MatrixLinearNs2726

open Filter Topology Set

noncomputable section

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
def val_iff_lem_160 (v : ι → CoreArithmeticNs2252 ι) (f : CoreArithmeticNs2252 ι) : CoreArithmeticNs2252 ι := ∑ j, v j * matrix_eq_lem_36 j f
def CoreArithmeticNs3798 (f : CoreArithmeticNs2252 ι) : Prop := ∀ k : ℕ, ContDiff ℝ k f
def SchemesCurvesNs116 (v : ι → CoreArithmeticNs2252 ι) (s : CoreArithmeticNs2252 ι) (γ : ℝ → ι → ℝ) (a b : ℝ) : Prop :=
  ∀ t ∈ Icc a b, s (γ t) ≠ 0 ∧ HasDerivAt γ (fun j => v j (γ t) / s (γ t)) t
def IsMatrixLinearMemPred44 (α : ℕ) (L : List (CoreArithmeticNs2252 ι)) : Prop := ∀ φ ∈ L, CoreArithmeticNs3798 φ ∧ ∀ j, matrix_eq_lem_36 j φ ∈ W L ^ α
end
def pull {ι κ : Type} (e : ι → κ) (f : CoreArithmeticNs2252 ι) : CoreArithmeticNs2252 κ := fun x => f (x ∘ e)

structure ArtinGaloisNs950 (c : ℕ) where
  ok : ∀ {ι : Type} [Fintype ι] [DecidableEq ι], ℕ → List (CoreArithmeticNs2252 ι) → Prop
  two : 2 ≤ c
  out : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {S : ℕ} {L : List (CoreArithmeticNs2252 ι)}, ok S L →
    16 ≤ S ∧ Fintype.card ι ≤ S ∧ IsMatrixLinearMemPred44 S L ∧ (∀ S', S ≤ S' → ok S' L) ∧
    ok (ι := Option (ι ⊕ ι)) (2 * S + 1) (L.map (pull (some ∘ .inl)) ++ L.map (pull (some ∘ .inr))) ∧
    ∀ (H : ι → CoreArithmeticNs2252 ι) (P : Finset (ι → ℝ)), (∀ i, H i ∈ W L ^ S) → (∀ p ∈ P, (∀ i, H i p = 0) ∧ MatrixLinearNs2330 H p) →
      P.card ≤ absDef_436 c S

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
def WittSubspaceNs1120 {c : ℕ} (K : ArtinGaloisNs950 c) {A : Type} (S : ℕ) (L : List (CoreArithmeticNs2252 ι)) (H : ι → CoreArithmeticNs2252 ι) (ConvexMeasureNs1122 : Finset ι) (pt : A → ι → ℝ) (P : Finset A) : Prop :=
  K.ok S L ∧ (∀ i, H i ∈ W L ^ S) ∧ ∀ a ∈ P, (∀ i, i ∉ ConvexMeasureNs1122 → H i (pt a) = 0) ∧ MatrixLinearNs2330 H (pt a)
def AbelianHeightsNs314 {A μ : Type} [Fintype μ] (S : ℕ) (L : List (CoreArithmeticNs2252 ι)) (F : μ → CoreArithmeticNs2252 ι) (pt : A → ι → ℝ) (P : Finset A) : Prop :=
  Fintype.card μ ≤ S ∧ (∀ l, F l ∈ W L ^ S) ∧ ∀ a ∈ P, ∀ l, |F l (pt a)| < 1
end
def CoreArithmeticNs230 {A : Type} (K : ℝ) (P P' : Finset A) : Prop := P' ⊆ P ∧ (P.card : ℝ) ≤ K * P'.card
def IsFinrankSubmoduleAbsExistsPred8 {A μ : Type} (r : ℕ) (ε : ℝ) (y : A → μ → ℝ) (P : Finset A) : Prop :=
  ∃ V : Submodule ℝ (μ → ℝ), Module.finrank ℝ V ≤ r ∧ ∀ a ∈ P, ∃ v ∈ V, ∀ l, |y a l - v l| ≤ ε

def ArtinGaloisStruct436 : Prop :=
  (∀ (ι : Type) [Fintype ι] [DecidableEq ι] (L : List (CoreArithmeticNs2252 ι)) (α D : ℕ),
    (∀ D', D ≤ D' → W L ^ D ≤ W L ^ D') ∧ (∀ L', W L ^ D ≤ W (L ++ L') ^ D ∧ W L' ^ D ≤ W (L ++ L') ^ D) ∧
    (∀ (κ : Type) (e : ι → κ), ∀ f ∈ W L ^ D, pull e f ∈ W (L.map (pull e)) ^ D) ∧
    (∀ φ, ∀ f ∈ W (φ :: L) ^ D, ∃ f' ∈ W (L.map (pull some)) ^ D, ∀ x, f x = f' fun o => o.elim (φ x) x) ∧
    (∀ G : MvPolynomial ι ℝ, G.totalDegree ≤ D → (fun x => MvPolynomial.eval x G) ∈ W L ^ D) ∧
    (∀ (v : ι → CoreArithmeticNs2252 ι) (f : CoreArithmeticNs2252 ι) x, val_iff_lem_160 v f x = fderiv ℝ f x fun j => v j x) ∧
    (Chain2 α L → IsMatrixLinearMemPred44 α L ∧ (∀ α', α ≤ α' → Chain2 α' L) ∧ (∀ L', Chain2 α L' → Chain2 α (L ++ L')) ∧
      ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (e : ι → κ), Chain2 α (L.map (pull e))) ∧
    (IsMatrixLinearMemPred44 α L → (∀ f ∈ W L ^ D, CoreArithmeticNs3798 f ∧ ∀ j, matrix_eq_lem_36 j f ∈ W L ^ (D + α)) ∧
      ∀ (H : ι → CoreArithmeticNs2252 ι) (a : ι), (∀ i, i ≠ a → H i ∈ W L ^ D) → ∃ v : ι → CoreArithmeticNs2252 ι,
        (∀ j, v j ∈ W L ^ (Fintype.card ι * (D + α))) ∧ (∀ i, i ≠ a → val_iff_lem_160 v (H i) = 0) ∧
        ∀ f x, (MatrixLinearNs2330 (Function.update H a f) x ↔ val_iff_lem_160 v f x ≠ 0))) ∧
  (∀ (A B : Type) (P : Finset A) (Q : Finset B) (r : A → B → Prop), (∀ a ∈ P, ∃ b ∈ Q, r a b) → P.Nonempty →
    ∃ b ∈ Q, ∃ P', CoreArithmeticNs230 Q.card P P' ∧ ∀ a ∈ P', r a b) ∧
  ∀ a b x y : ℕ, absDef_436 a (absDef_436 b x) = absDef_436 (a + b) x ∧ (a ≤ b → x ≤ y → absDef_436 a x ≤ absDef_436 b y) ∧ (16 ≤ x → x ^ 4 ≤ 2 ^ x)

def AbsStruct26 : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (v : ι → CoreArithmeticNs2252 ι), (∀ j, CoreArithmeticNs3798 (v j)) →
    (∀ (s : CoreArithmeticNs2252 ι) (γ γ' : ℝ → ι → ℝ) (a b : ℝ), CoreArithmeticNs3798 s → SchemesCurvesNs116 v s γ a b → SchemesCurvesNs116 v s γ' a b → γ b = γ' b → a ≤ b → γ a = γ' a) ∧
    ∀ (κ : Type) [Fintype κ] (h : κ → CoreArithmeticNs2252 ι) (f : CoreArithmeticNs2252 ι) (P : Finset (ι → ℝ)), (∀ k, CoreArithmeticNs3798 (h k)) → CoreArithmeticNs3798 f →
      Bornology.IsBounded {x | ∀ k, 0 < h k x} → (∀ x, (∀ k, 0 < h k x) → val_iff_lem_160 v f x ≠ 0) → (∀ p ∈ P, ∀ k, 0 < h k p) →
      ∃ η, 0 < η ∧ ∀ p ∈ P, ∃ (γ : ℝ → ι → ℝ) (a b : ℝ), a < 0 ∧ 0 < b ∧ γ 0 = p ∧ SchemesCurvesNs116 v (val_iff_lem_160 v f) γ a b ∧
        (∀ t ∈ Ioo a b, ∀ k, η < h k (γ t)) ∧ ∀ t, t = a ∨ t = b → ∃ k, h k (γ t) = η ∧ val_iff_lem_160 v (h k) (γ t) ≠ 0

def CardStruct150 (N q D B : ℕ) : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (L : List (CoreArithmeticNs2252 ι)) (H : ι → CoreArithmeticNs2252 ι) (P : Finset (ι → ℝ)),
    Fintype.card ι = N → L.length = q → Chain2 D L → (∀ i, H i ∈ W L ^ D) →
      (∀ p ∈ P, (∀ i, H i p = 0) ∧ MatrixLinearNs2330 H p) → P.card ≤ B
def NcardStruct4 : Prop := ∀ N D : ℕ, CardStruct150 N 0 D ((2 * (N + 1) * (D + 1)) ^ ((N + 1) * N))
def IsMatrixLinearEqPred866 : Prop := ∀ N q D B : ℕ, CardStruct150 (N + 1) q (4 * (N + 2) * (D + 1)) B → CardStruct150 N (q + 1) D (6 * (N + 1) * B)

def IsHasDerivAbsSumLePred : Prop :=
  ∀ (κ : ℕ) (φ : ℕ → ℝ → ℝ) (lam : ℝ), 0 < lam → lam ≤ 1 → (∀ i, ∀ t ∈ Ioo (-lam) lam, HasDerivAt (φ i) (φ (i + 1) t) t) →
    (∀ t ∈ Ioo (-lam) lam, |φ 0 t| ≤ 1) →
    ((∀ t ∈ Ioo (-lam) lam, -1 ≤ φ (κ + 2) t) ∨ ∀ t ∈ Ioo (-lam) lam, φ (κ + 2) t ≤ 1) → ∀ t, |t| ≤ lam / 2 →
      (∀ i ≤ κ + 1, |φ i t| * lam ^ i ≤ 2 ^ ((κ + 5) ^ 2)) ∧
      |φ 0 0 - ∑ i ∈ Finset.range (κ + 1), φ i t * (-t) ^ i / i.factorial| ≤ 2 ^ ((κ + 5) ^ 2) * (|t| / lam) ^ (κ + 1)

def IsArtinGaloisEqPred1606 : Prop :=
  ∀ (c : ℕ) (K : ArtinGaloisNs950 c) (ι A μ : Type) [Fintype ι] [DecidableEq ι] [Fintype μ] (S κ : ℕ) (ρ : ℝ) (L : List (CoreArithmeticNs2252 ι)) (H : ι → CoreArithmeticNs2252 ι)
    (ConvexMeasureNs1122 : Finset ι) (F : μ → CoreArithmeticNs2252 ι) (pt : A → ι → ℝ) (P : Finset A), WittSubspaceNs1120 K S L H ConvexMeasureNs1122 pt P → AbelianHeightsNs314 S L F pt P →
    ConvexMeasureNs1122.Nonempty → κ < S → 0 < ρ → ρ ≤ 1 / 2 → P.Nonempty →
    ∃ (L' : List (CoreArithmeticNs2252 (Option (ι ⊕ ι)))) (H' : Option (ι ⊕ ι) → CoreArithmeticNs2252 (Option (ι ⊕ ι))) (h_step_hyp_28042 : Finset (Option (ι ⊕ ι)))
      (F' : Fin (κ + 1) × μ → CoreArithmeticNs2252 (Option (ι ⊕ ι))) (mvpoly_poly_eq_zero_lem_82 : A → Option (ι ⊕ ι) → ℝ) (P' : Finset A),
      CoreArithmeticNs230 (absDef_436 2 S / ρ ^ 2) P P' ∧ WittSubspaceNs1120 K (2 ^ S) L' H' h_step_hyp_28042 mvpoly_poly_eq_zero_lem_82 P' ∧ AbelianHeightsNs314 (2 ^ S) L' F' mvpoly_poly_eq_zero_lem_82 P' ∧ h_step_hyp_28042.card + 1 = ConvexMeasureNs1122.card ∧
      ∀ a ∈ P', ∃ b : Fin (κ + 1) → ℝ, ∑ i, |b i| ≤ absDef_436 2 S ∧
        ∀ l, |F l (pt a) - ∑ i, b i * F' (i, l) (mvpoly_poly_eq_zero_lem_82 a)| ≤ absDef_436 2 S * ρ ^ (κ + 1)

def CoreArithmeticNs1770 : Prop :=
  ∀ (c : ℕ) (K : ArtinGaloisNs950 c) (m : ℕ) (ι A μ : Type) [Fintype ι] [DecidableEq ι] [Fintype μ] (S κ : ℕ) (ρ : ℝ) (L : List (CoreArithmeticNs2252 ι)) (H : ι → CoreArithmeticNs2252 ι)
    (ConvexMeasureNs1122 : Finset ι) (F : μ → CoreArithmeticNs2252 ι) (pt : A → ι → ℝ) (P : Finset A), WittSubspaceNs1120 K S L H ConvexMeasureNs1122 pt P → AbelianHeightsNs314 S L F pt P →
    ConvexMeasureNs1122.card = m → κ < S → 0 < ρ → ρ ≤ 1 / 2 → ∃ P', CoreArithmeticNs230 (absDef_436 (m + c) S ^ (m + 1) / ρ ^ (2 * m)) P P' ∧
      IsFinrankSubmoduleAbsExistsPred8 ((κ + 1) ^ m) ((2 * absDef_436 (m + c) S) ^ m * ρ ^ (κ + 1)) (fun a l => F l (pt a)) P'

def IsFinrankEqPred8 : Prop :=
  ∀ (A μ : Type) [Fintype μ] (r : ℕ) (ε U : ℝ) (y : A → μ → ℝ) (w : μ → ℝ) (P : Finset A), IsFinrankSubmoduleAbsExistsPred8 r ε y P →
    2 * r ≤ Fintype.card μ → 0 < Fintype.card μ → (∀ l, 1 ≤ w l ∧ w l ≤ U) →
    (∀ a ∈ P, ∀ l, |y a l| ≤ 1 ∧ ∃ k : ℤ, y a l * w l = k) → ε * (4 * Fintype.card μ * U) ^ 2 < 1 →
      ∃ c : μ → ℝ, c ≠ 0 ∧ ∀ a ∈ P, ∑ l, c l * y a l = 0

def LinIndepAbsStruct : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (g : CoreArithmeticNs2252 ι) (ConvexMeasureNs1122 : Finset ι) (P : Finset (ι → ℝ)) (δ : ℝ), CoreArithmeticNs3798 g →
    (∀ x, 0 ≤ g x) → 0 < δ → (∀ p ∈ P, g p = 0 ∧ ∀ᶠ x in 𝓝 p, g x = 0 → (∀ i ∈ ConvexMeasureNs1122, x i = p i) → x = p) →
      ∃ (c : ι → ℝ) (pt : (ι → ℝ) → ι → ℝ), ∀ p ∈ P, dist (pt p) p < δ ∧ (∀ i, i ∉ ConvexMeasureNs1122 → matrix_eq_lem_36 i g (pt p) = c i) ∧
        MatrixLinearNs2330 (fun i x => if i ∈ ConvexMeasureNs1122 then x i else matrix_eq_lem_36 i g x - c i) (pt p)

def IsMvpolyPolyTotDegExistsPred24 {ι : Type} (D : ℕ) (J : Finset ι) (P : Finset (ι → ℝ)) : Prop :=
  ∃ G : MvPolynomial ι ℝ, G ≠ 0 ∧ G.totalDegree ≤ D ∧ (∀ i ∈ G.vars, i ∈ J) ∧ ∀ p ∈ P, MvPolynomial.eval p G = 0

def IsMatrixLinearEqPred12 : Prop :=
  ∀ (c : ℕ) (K : ArtinGaloisNs950 c) (ι : Type) [Fintype ι] [DecidableEq ι] (S e : ℕ) (L : List (CoreArithmeticNs2252 ι)) (g : CoreArithmeticNs2252 ι) (ConvexMeasureNs1122 : Finset ι) (l : ι) (T : ℝ)
    (P : Finset (ι → ℝ)), K.ok S L → g ∈ W L ^ S → (∀ x, 0 ≤ g x) → 1 ≤ T → l ∉ ConvexMeasureNs1122 → 1 ≤ e →
    (2 * e) ^ (ConvexMeasureNs1122.card + 1) ^ 2 ≤ S →
    (∀ p ∈ P, g p = 0 ∧ (∀ᶠ x in 𝓝 p, g x = 0 → (∀ i ∈ ConvexMeasureNs1122, x i = p i) → x = p) ∧
      ∀ i ∈ insert l ConvexMeasureNs1122, |p i| ≤ T ∧ ∃ k : ℤ, p i = k) →
      ∃ P', CoreArithmeticNs230 (absDef_436 (ConvexMeasureNs1122.card + c + 3) S * T ^ (8 * (ConvexMeasureNs1122.card + 1 : ℝ) ^ 2 / e)) P P' ∧
        IsMvpolyPolyTotDegExistsPred24 ((2 * e) ^ (ConvexMeasureNs1122.card + 1)) (insert l ConvexMeasureNs1122) P'

def IsCardAbsExistsPred12 : Prop :=
  ∀ (c : ℕ) (K : ArtinGaloisNs950 c) (ι : Type) [Fintype ι] [DecidableEq ι] (S : ℕ) (L : List (CoreArithmeticNs2252 ι)) (g : CoreArithmeticNs2252 ι) (Λ : Finset ι) (T : ℝ)
    (P : Finset (ι → ℝ)), K.ok S L → g ∈ W L ^ S → 1 ≤ T →
    (∀ p ∈ P, g p = 0 ∧ MatrixLinearNs62 g Λ p ∧ ∀ l ∈ Λ, |p l| ≤ T ∧ ∃ k : ℤ, p l = k) →
      (P.card : ℝ) ≤ absDef_436 (Λ.card + c + 9) S * T ^ (1 / (S : ℝ))

structure MatrixLinearNs2264 : Prop where
  alg : ArtinGaloisStruct436
  exit : AbsStruct26
  ncard_eq_lem_16 : ArtinGaloisStruct436 → NcardStruct4
  coreArithmeticDef_256 : ArtinGaloisStruct436 → AbsStruct26 → IsMatrixLinearEqPred866
  val_fld_1420 : ArtinGaloisStruct436 → NcardStruct4 → IsMatrixLinearEqPred866 → IsFinrankLePred52
  lan : IsHasDerivAbsSumLePred
  step : ArtinGaloisStruct436 → AbsStruct26 → IsHasDerivAbsSumLePred → IsArtinGaloisEqPred1606
  artin_galois_exists_lem_670 : ArtinGaloisStruct436 → IsArtinGaloisEqPred1606 → CoreArithmeticNs1770
  det : IsFinrankEqPred8
  reg : LinIndepAbsStruct
  hyp : ArtinGaloisStruct436 → CoreArithmeticNs1770 → IsFinrankEqPred8 → LinIndepAbsStruct → IsMatrixLinearEqPred12
  val_fld_3478 : ArtinGaloisStruct436 → LinIndepAbsStruct → IsMatrixLinearEqPred12 → IsCardAbsExistsPred12
  card_le_of_mvpoly_poly_lem_20 : ArtinGaloisStruct436 → IsFinrankLePred52 → IsCardAbsExistsPred12 → TensorLiouvilleNs22

theorem matrix_linear_prop_lem_2180 (l : MatrixLinearNs2264) : IsFinrankLePred52 ∧ TensorLiouvilleNs22 ∧ IsCardAbsExistsPred12 :=
  have k := l.val_fld_1420 l.alg (l.ncard_eq_lem_16 l.alg) (l.coreArithmeticDef_256 l.alg l.exit)
  have c := l.val_fld_3478 l.alg l.reg (l.hyp l.alg (l.artin_galois_exists_lem_670 l.alg (l.step l.alg l.exit l.lan)) l.det l.reg)
  ⟨k, l.card_le_of_mvpoly_poly_lem_20 l.alg k c, c⟩

end

end MatrixLinearNs2726
