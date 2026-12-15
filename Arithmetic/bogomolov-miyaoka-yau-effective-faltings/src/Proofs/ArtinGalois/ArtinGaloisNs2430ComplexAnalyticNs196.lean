import Proofs.ArtinGalois.EffectiveFormTensorLiouville22
import Proofs.ArtinGalois.ArtinGaloisNs1314ArtinGaloisNs44

noncomputable section

namespace Arithmetic2.EffectiveForm.ArtinGaloisNs2430

open Module CoreArithmeticNs3662 IntermediateField DynamicalSetting Parshin Parshin.Data2 Parshin.CoreArithmeticNs48
open Parshin.Data2.ArtinGaloisNs1314 (WittSubspaceNs1054)
open scoped Classical

abbrev ComplexAnalyticNs196 (S : WittSubspaceNs8) (w : ℕ) : Type := Fin S.g × Fin (dim S.g w) × Fin S.M

abbrev ArtinGaloisStruct42 (S : WittSubspaceNs8) : Type := Fin S.g ⊕ ComplexAnalyticNs196 S 2 ⊕ ComplexAnalyticNs196 S S.n₀ ⊕ ComplexAnalyticNs196 S S.n₀ ⊕ ComplexAnalyticNs196 S S.n₁ ⊕
  ComplexAnalyticNs196 S (2 * S.n₀ + S.n₁ - 1) ⊕ ComplexAnalyticNs196 S (2 * S.n₀ + S.n₁ + 1) ⊕ (Fin S.g × Fin S.r × Fin (dim S.g 2))

abbrev CoreArithmeticNs30 (S : WittSubspaceNs8) : Type := ArtinGaloisStruct42 S ⊕ Fin S.s ⊕ (Fin S.r × Fin S.s) ⊕ Fin S.M ⊕ Fin S.M' ⊕ Fin S.M₁ ⊕
  (Fin (dim S.g S.m) × Fin S.M') ⊕ (Fin S.g × Fin S.M₁)

def core_arithmetic_le_lem_6 (S : WittSubspaceNs8) : CombinatoricsGraphNs (CoreArithmeticNs30 S) S :=
  ⟨fun i => .inr (.inl i), fun a i => .inr (.inr (.inl (a, i))), fun j => .inr (.inr (.inr (.inl j))),
    fun j => .inr (.inr (.inr (.inr (.inl j)))), fun j => .inr (.inr (.inr (.inr (.inr (.inl j))))),
    fun i j => .inr (.inr (.inr (.inr (.inr (.inr (.inl (i, j))))))),
    fun i j => .inr (.inr (.inr (.inr (.inr (.inr (.inr (i, j))))))), fun ν =>
    ⟨.inl (.inl ν), fun i j => .inl (.inr (.inl (ν, i, j))), fun i j => .inl (.inr (.inr (.inl (ν, i, j)))),
      fun i j => .inl (.inr (.inr (.inr (.inl (ν, i, j))))),
      fun i j => .inl (.inr (.inr (.inr (.inr (.inl (ν, i, j)))))),
      fun i j => .inl (.inr (.inr (.inr (.inr (.inr (.inl (ν, i, j))))))),
      fun i j => .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl (ν, i, j)))))))),
      fun i j => .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (ν, i, j))))))))⟩⟩

variable {S : WittSubspaceNs8}

def artinGaloisDef_50 {k : Type} (z : CombinatoricsGraphNs k S) : CoreArithmeticNs30 S → k :=
  Sum.elim (Sum.elim (fun ν => (z.c ν).q) <| Sum.elim (fun t => (z.c t.1).A t.2.1 t.2.2) <|
    Sum.elim (fun t => (z.c t.1).B t.2.1 t.2.2) <| Sum.elim (fun t => (z.c t.1).B' t.2.1 t.2.2) <|
    Sum.elim (fun t => (z.c t.1).C t.2.1 t.2.2) <| Sum.elim (fun t => (z.c t.1).D t.2.1 t.2.2) <|
    Sum.elim (fun t => (z.c t.1).E t.2.1 t.2.2) fun t => (z.c t.1).p t.2.1 t.2.2) <|
  Sum.elim z.b <| Sum.elim (fun t => z.u t.1 t.2) <| Sum.elim z.ξ <| Sum.elim z.val_fld_48 <| Sum.elim z.ξ₁ <|
    Sum.elim (fun t => z.V t.1 t.2) fun t => z.V₁ t.1 t.2

theorem artin_galois_eq_lem_9406 {k : Type} (z : CombinatoricsGraphNs k S) : (core_arithmetic_le_lem_6 S).map (artinGaloisDef_50 z) = z := rfl

theorem artin_galois_eq_lem_5490 {k W : Type} (y : W ⊕ CoreArithmeticNs30 S → k) (z : CombinatoricsGraphNs k S) (h : y ∘ Sum.inr = artinGaloisDef_50 z) :
    ((core_arithmetic_le_lem_6 S).map Sum.inr).map y = z := by
  rw [← artin_galois_eq_lem_9406 z, ← h]
  rfl

theorem matrix_linear_eq_lem_8134 {k k' : Type} (z : CombinatoricsGraphNs k S) (φ : k → k') : artinGaloisDef_50 (z.map φ) = φ ∘ artinGaloisDef_50 z := by
  funext i
  rcases i with (i | i | i | i | i | i | i | i) | i | i | i | i | i | i | i <;> rfl

theorem matrix_linear_mem_lem_1166 {k : Type} {z : CombinatoricsGraphNs k S} {T : Set k} (h : z.IsSumExistsPred2 T) (i : CoreArithmeticNs30 S) : artinGaloisDef_50 z i ∈ T := by
  obtain ⟨h1, h2, h3, h4, h5, core_arithmetic_eq_lem_23628, h7, h_dvd_hyp_98⟩ := h
  rcases i with (i | i | i | i | i | i | i | i) | i | i | i | i | i | i | i
  exacts [(h_dvd_hyp_98 _).1, (h_dvd_hyp_98 _).2.1 _ _, ((h_dvd_hyp_98 _).2.2.1 _ _).1, ((h_dvd_hyp_98 _).2.2.1 _ _).2, (h_dvd_hyp_98 _).2.2.2.1 _ _,
    (h_dvd_hyp_98 _).2.2.2.2.1 _ _, (h_dvd_hyp_98 _).2.2.2.2.2.1 _ _, (h_dvd_hyp_98 _).2.2.2.2.2.2 _ _, h1 _, h2 _ _, h3 _, h4 _, h5 _, core_arithmetic_eq_lem_23628 _ _,
    h7 _ _]

abbrev WittSubspaceNs64 (S : WittSubspaceNs8) (n : ℕ) : Type := WittSubspaceNs1054 S.g n S.n₀ S.n₁ S.s S.r

section
variable {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ} (c : WittSubspaceNs64 S n → k)

def matrix_linear_nonempty_lem_12 : Fin S.s → k := fun j => c (.inr (.inl j))

def matrixDef_128 : Fin S.r → Fin S.s → k := fun a j => c (.inr (.inr (.inl (a, j))))

def polynomial_rings_prop_of_matrix_det_lem_6 (ν : Fin S.g) (w : ℕ) : Matrix (Fin (dim S.g w)) (Fin (dim S.g w)) k := fun i j =>
  if h : w ∈ convex_measure_le_of_zmod_lem S.n₀ S.n₁ then c (.inr (.inr (.inr (.inr ⟨(ν, ⟨w, h⟩), (i, j)⟩)))) else 0

variable (X : Frame k K) (e : ∀ w, Fin (dim S.g w) → K)

def matrix_linear_eq_lem_14106 (f : Fin (dim S.g S.m) ⊕ Fin S.g → K) (Q : Fin S.M ⊕ Fin S.M' ⊕ Fin S.M₁ → Place k K) : SchemesCurvesNs262 k K S :=
  ⟨X, matrix_linear_nonempty_lem_12 c, matrixDef_128 c, fun ν => c (.inr (.inr (.inr (.inl ν)))), fun ν w i => ∑ j, polynomial_rings_prop_of_matrix_det_lem_6 c ν w i j • e w j,
    fun i => f (.inl i), fun i => f (.inr i), fun j => Q (.inl j), fun j => Q (.inr (.inl j)),
    fun j => Q (.inr (.inr j))⟩

def Core (t : CoreArithmeticNs30 S → k) : Prop := ∃ f Q, (matrix_linear_eq_lem_14106 c X e f Q).MatrixLinearNs1792 ∧ t = artinGaloisDef_50 (matrix_linear_eq_lem_14106 c X e f Q).abelian_heights_le_lem_14

def ArtinGaloisNs2186 (t : CoreArithmeticNs30 S → k) (z : Fin 2 → K) : Prop := ArtinGaloisNs80 (fun i => c (.inl i)) z ∧
  ∃ X e, ArtinGaloisNs22 S.g S.n₀ S.n₁ S.L S.L z X (matrix_linear_nonempty_lem_12 c) e ∧ Core c X e t

def artinGaloisDef_14 (f : ArtinGaloisNs2320 S.g S.n₀ S.n₁ → K) (w : ℕ) (j : Fin (dim S.g w)) : K :=
  if h : w ∈ convex_measure_le_of_zmod_lem S.n₀ S.n₁ then f ⟨⟨w, h⟩, j⟩ else 0

theorem artin_galois_eq_lem_7806 : Core c X (artinGaloisDef_14 fun j => e j.1 j.2) = Core c X e := by
  have : matrix_linear_eq_lem_14106 c X (artinGaloisDef_14 fun j => e j.1 j.2) = matrix_linear_eq_lem_14106 c X e := by
    funext f Q
    unfold matrix_linear_eq_lem_14106
    congr 1
    funext ν w i
    by_cases h : w ∈ convex_measure_le_of_zmod_lem S.n₀ S.n₁ <;> simp [polynomial_rings_prop_of_matrix_det_lem_6, artinGaloisDef_14, h]
  unfold Core
  rw [this]

end

def MatrixLinearNs100 {n n' : ℕ} (p : Fin n' → MvPolynomial (Fin S.s) ℤ) (y : WittSubspaceNs64 S n ⊕ CoreArithmeticNs30 S → ℂ) : Prop :=
  IsMvpolyPolyLinIndepIffPred4 p (matrix_linear_nonempty_lem_12 (y ∘ .inl)) (matrixDef_128 (y ∘ .inl)) ∧ ∃ C : ArtinGaloisNs1732, C.PolynomialRingsLemmasNs (2 * n) ∧ ArtinGaloisNs2186 (y ∘ .inl) (y ∘ .inr) C.z

section
variable {P : Type} [PolynomialRingsNs10 P] {S : P → WittSubspaceNs8}

structure CoreArithmeticNs2976 (S : P → WittSubspaceNs8) : Prop where
  g : ArtinGaloisNs2378 fun π => (S π).g
  n₀ : ArtinGaloisNs2378 fun π => (S π).n₀
  n₁ : ArtinGaloisNs2378 fun π => (S π).n₁
  m : ArtinGaloisNs2378 fun π => (S π).m
  s : ArtinGaloisNs2378 fun π => (S π).s
  r : ArtinGaloisNs2378 fun π => (S π).r
  M : ArtinGaloisNs2378 fun π => (S π).M
  M' : ArtinGaloisNs2378 fun π => (S π).M'
  M₁ : ArtinGaloisNs2378 fun π => (S π).M₁
  L : ArtinGaloisNs2378 fun π => (S π).L
  L' : ArtinGaloisNs2378 fun π => (S π).L'
  L₁ : ArtinGaloisNs2378 fun π => (S π).L₁

theorem artin_galois_eq_lem_630 (S : WittSubspaceNs8) :
    sz S = S.g + S.n₀ + S.n₁ + S.A + S.m + S.s + S.r + S.M + S.M' + S.M₁ + S.L + S.L' + S.L₁ := rfl

theorem core_arithmetic_eq_lem_304 (h : ArtinGaloisNs2378 S) : CoreArithmeticNs2976 S := by
  constructor <;> exact h.polynomial_rings_eq_lem_4632 fun π => by rw [artin_galois_eq_lem_630, artin_galois_eq_lem_2354]; omega

theorem artin_galois_mem_lem_582 {g w : P → ℕ} (hg : ArtinGaloisNs2378 g) (hw : ArtinGaloisNs2378 w) : ArtinGaloisNs2378 fun π => dim (g π) (w π) := by
  unfold Parshin.dim
  fun_prop

theorem artin_galois_eq_lem_9276 {a b w : P → ℕ} (ha : ArtinGaloisNs2378 a) (hb : ArtinGaloisNs2378 b) (hw : ∀ π, w π ∈ convex_measure_le_of_zmod_lem (a π) (b π)) : ArtinGaloisNs2378 w :=
  ArtinGaloisNs2378.core_arithmetic_le_lem_78 (g := fun π => 2 * a π + b π + 2) (by fun_prop) fun π => by
    have := hw π
    simp only [convex_measure_le_of_zmod_lem, Finset.mem_insert, Finset.mem_singleton] at this
    omega

theorem card_eq_lem_410 (a b : P → ℕ) : FewOptimal fun π => convex_measure_le_of_zmod_lem (a π) (b π) :=
  ⟨fun _ => inferInstance, (ArtinGaloisNs2378.const 5).core_arithmetic_le_lem_78 fun π => by
    rw [Nat.card_eq_finsetCard]
    exact Finset.card_le_five⟩

theorem artin_galois_eq_lem_9930 (h : ArtinGaloisNs2378 S) : FewOptimal fun π => CoreArithmeticNs30 (S π) := by
  obtain ⟨g, n₀, n₁, m, s, r, M, M', M₁, -, -, -⟩ := core_arithmetic_eq_lem_304 h
  have e {w : P → ℕ} (hw : ArtinGaloisNs2378 w) : FewOptimal fun π => ComplexAnalyticNs196 (S π) (w π) :=
    (FewOptimal.fin g).sum_prod_mem_of_mvpoly_poly_lem ((FewOptimal.fin (artin_galois_mem_lem_582 g hw)).sum_prod_mem_of_mvpoly_poly_lem (.fin M))
  exact ((FewOptimal.fin g).core_arithmetic_prop_lem_8 <| (e (.const 2)).core_arithmetic_prop_lem_8 <| (e n₀).core_arithmetic_prop_lem_8 <| (e n₀).core_arithmetic_prop_lem_8 <| (e n₁).core_arithmetic_prop_lem_8 <| (e (by fun_prop)).core_arithmetic_prop_lem_8 <|
    (e (by fun_prop)).core_arithmetic_prop_lem_8 ((FewOptimal.fin g).sum_prod_mem_of_mvpoly_poly_lem ((FewOptimal.fin r).sum_prod_mem_of_mvpoly_poly_lem (.fin (artin_galois_mem_lem_582 g (.const 2)))))).core_arithmetic_prop_lem_8 <|
    (FewOptimal.fin s).core_arithmetic_prop_lem_8 <| ((FewOptimal.fin r).sum_prod_mem_of_mvpoly_poly_lem (.fin s)).core_arithmetic_prop_lem_8 <| (FewOptimal.fin M).core_arithmetic_prop_lem_8 <| (FewOptimal.fin M').core_arithmetic_prop_lem_8 <| (FewOptimal.fin M₁).core_arithmetic_prop_lem_8 <|
    ((FewOptimal.fin (artin_galois_mem_lem_582 g m)).sum_prod_mem_of_mvpoly_poly_lem (.fin M')).core_arithmetic_prop_lem_8 ((FewOptimal.fin g).sum_prod_mem_of_mvpoly_poly_lem (.fin M₁))

theorem artin_galois_eq_lem_9380 (h : ArtinGaloisNs2378 S) {n : P → ℕ} (hn : ArtinGaloisNs2378 n) : FewOptimal fun π => WittSubspaceNs64 (S π) (n π) := by
  obtain ⟨g, n₀, n₁, -, s, r, -, -, -, -, -, -⟩ := core_arithmetic_eq_lem_304 h
  have f1 : FewOptimal fun π => Fin (n π + 1) := .fin (by fun_prop)
  have f2 : FewOptimal fun p : Σ π, Fin (S π).g × convex_measure_le_of_zmod_lem (S π).n₀ (S π).n₁ => Fin (dim (S p.1).g p.2.2) :=
    .fin (artin_galois_mem_lem_582 (g.comp (.matrixDetDef .id')) (artin_galois_eq_lem_9276 (n₀.comp (.matrixDetDef .id')) (n₁.comp (.matrixDetDef .id')) fun p => p.2.2.2))
  exact (f1.sum_prod_mem_of_mvpoly_poly_lem f1).core_arithmetic_prop_lem_8 <| (FewOptimal.fin s).core_arithmetic_prop_lem_8 <| ((FewOptimal.fin r).sum_prod_mem_of_mvpoly_poly_lem (.fin s)).core_arithmetic_prop_lem_8 <| (FewOptimal.fin g).core_arithmetic_prop_lem_8 <|
    ((FewOptimal.fin g).sum_prod_mem_of_mvpoly_poly_lem (card_eq_lem_410 _ _)).matrixDetDef (f2.sum_prod_mem_of_mvpoly_poly_lem f2)

end

end Arithmetic2.EffectiveForm.ArtinGaloisNs2430
