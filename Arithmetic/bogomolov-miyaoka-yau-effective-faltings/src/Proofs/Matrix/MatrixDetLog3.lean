import Proofs.NumberField.NumberFieldPlaceMatrix18
import Proofs.IntermediateField.IntermediateFieldNumberFieldValuation29

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs1402.AuxNs77

open Module AuxNs6291 aux_sym_170 AuxNs96 AuxStruct29

variable {k k' K K' : Type} [Field k] [Field K] [Algebra k K] [Field k'] [Field K'] [Algebra k' K'] {g s M r : ℕ}

abbrev AuxNs3202 (r M : ℕ) : Type := (Fin r → Fin M) × Fin r

def aux_decl_24 (A A' : Matrix (Fin r) (Fin M) k) (x : AuxNs3202 r M) (j : Fin M) : k :=
  ((A.submatrix id x.1).updateCol x.2 fun l => A' l j).det

def aux_decl_76 (A : Matrix (Fin r) (Fin M) k) (x : AuxNs3202 r M) : Fin r → k := (A.submatrix id x.1).adjugate x.2

def aux_decl_215 (v : k → ℝ) (A : Matrix (Fin r) (Fin M) k) (ω : Fin M → ℝ) (x : AuxNs3202 r M) : ℝ := (⨆ j, v (aux_decl_24 A A x j) * ω j)⁻¹

abbrev AuxNs2322 (g M : ℕ) : Type := AuxNs3202 (dim g 7) M × AuxNs3202 (dim g 7) M × AuxNs3202 (dim g 17) M

variable (k g s M) in
structure aux_sym_2427 where
  b : Fin s → k
  ξ : Fin M → k
  V₁ : Matrix (Fin g) (Fin M) k
  V₂ : Matrix (Fin (dim g 2)) (Fin M) k
  (B B' : Matrix (Fin (dim g 7)) (Fin M) k)
  C : Matrix (Fin (dim g 17)) (Fin M) k

namespace aux_sym_2427

variable (z : aux_sym_2427 k g s M) (v : k → ℝ)

def map (φ : k → k') : aux_sym_2427 k' g s M :=
  ⟨fun i => φ (z.b i), fun j => φ (z.ξ j), z.V₁.map φ, z.V₂.map φ, z.B.map φ, z.B'.map φ, z.C.map φ⟩

def row : Matrix (AuxNs2322 g M) (Fin M) k := .of fun t j =>
  (aux_decl_24 z.B z.B t.1 j * aux_decl_24 z.B z.B' t.2.1 j - aux_decl_24 z.B z.B t.2.1 j * aux_decl_24 z.B z.B' t.1 j) * aux_decl_24 z.C z.C t.2.2 j

def aux_sym_631 (t : AuxNs2322 g M) : ℝ :=
  aux_decl_215 v z.B (wt v z.b z.ξ 7) t.1 * aux_decl_215 v z.B (wt v z.b z.ξ 7) t.2.1 * aux_decl_215 v z.C (wt v z.b z.ξ 17) t.2.2

def aux_sym_7269 : ℝ := ⨆ a : Fin (dim g 32) → AuxNs2322 g M, detISupProdDef v (z.row.submatrix a id) (wt v z.b z.ξ 32) * ∏ i, z.aux_sym_631 v (a i)

def aux_sym_204 : ℝ := max 0 (-Real.log (z.aux_sym_7269 v))

def aux_sym_3360 : ℝ := -Real.log (detISupProdDef v z.V₁ (wt v z.b z.ξ 1))

def aux_sym_5474 : ℝ := -Real.log (detISupProdDef v z.V₂ (wt v z.b z.ξ 2))

end aux_sym_2427

variable (k K g s M) in
structure AuxNs6173 where
  X : Frame k K
  b : Fin s → k
  Q : Fin M → aux_sym_9762 k K
  f₁ : Fin g → K
  f₂ : Fin (dim g 2) → K
  p : Fin (dim g 7) → K
  q : Fin (dim g 17) → K

namespace AuxNs6173

variable (D : AuxNs6173 k K g s M)

def aux_sym_10417 : aux_sym_2427 k g s M := ⟨D.b, fun j => (D.Q j).val D.X.x, aux_sym_5600 D.Q D.f₁, aux_sym_5600 D.Q D.f₂, aux_sym_5600 D.Q D.p,
  aux_sym_5600 D.Q fun i => D.X.D (D.p i), aux_sym_5600 D.Q D.q⟩

def push (X : Frame k' K') (φ : k → k') (Φ : K → K') (sp : aux_sym_9762 k K → aux_sym_9762 k' K') : AuxNs6173 k' K' g s M :=
  ⟨X, fun i => φ (D.b i), fun j => sp (D.Q j), fun i => Φ (D.f₁ i), fun i => Φ (D.f₂ i), fun i => Φ (D.p i),
    fun i => Φ (D.q i)⟩

structure aux_sym_7050 (N : ℕ) : Prop where
  two : 2 ≤ g
  aux_sym_2928 : aux_sym_2928 k K = g
  branch : AuxNs364 D.X D.b
  aux_sym_7090 : Set.range D.Q = aux_sym_7090 D.X D.b N
  aux_sym_3124 : AuxNs3805 D.X s 32 N
  one : AuxNs146 D.X 1 D.f₁
  aux_sym_1413 : AuxNs146 D.X 2 D.f₂
  p : AuxNs146 D.X 7 D.p
  q : AuxNs146 D.X 17 D.q

def aux_decl_357 (a a' : Fin (dim g 7) → k) (c : Fin (dim g 17) → k) : K :=
  ((∑ i, a i • D.p i) * D.X.D (∑ i, a' i • D.p i) - (∑ i, a' i • D.p i) * D.X.D (∑ i, a i • D.p i)) * ∑ i, c i • D.q i

def gen (t : AuxNs2322 g M) : K := D.aux_decl_357 (aux_decl_76 D.aux_sym_10417.B t.1) (aux_decl_76 D.aux_sym_10417.B t.2.1) (aux_decl_76 D.aux_sym_10417.C t.2.2)

end AuxNs6173

end aux_sym_5167.AuxNs6225.AuxNs1402.AuxNs77
