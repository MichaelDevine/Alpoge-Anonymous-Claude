module
public import Proofs.Polynomial.PolyRingHomFinset4
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceDefs7

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module aux_sym_4157 Polynomial IntermediateField aux_sym_6463.V AuxNs4718
open scoped Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

@[ext] structure aux_sym_6423 (s : AuxNs1294) where
  infinite : Bool
  good : Bool
  lines : Set s.auxDef_1933
  line : Fin (auxDef_6044 s.σ.g 4) → s.auxDef_1933
  aux_sym_10904 : Fin (auxDef_6044 s.σ.g 4) → auxDef_12251 s.σ.g → Fin s.auxDef_3911
  aux_sym_9169 : Fin (auxDef_6044 s.σ.g 4) → Fin (auxDef_6044 s.σ.g 4) → auxDef_12251 s.σ.g → Fin s.auxDef_3911
  index : Fin (auxDef_6044 s.σ.g 4) → Fin (s.aux_sym_4591 + 1)
  aux_sym_1865 : ∀ l, line l ∈ lines
  fld_1461 : ∀ l c i, (aux_sym_9169 l c i : ℕ) = aux_sym_10904 l i + if i = s.auxDef_2542 c then 1 else 0

namespace aux_sym_6423

variable {s : AuxNs1294}

instance : Finite (aux_sym_6423 s) :=
  Finite.of_injective (fun t : aux_sym_6423 s => (t.infinite, t.good, t.lines, t.line, t.aux_sym_10904, t.aux_sym_9169, t.index))
    fun t t' h => by
      simp only [Prod.mk.injEq] at h
      obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := h
      exact aux_sym_6423.ext h₁ h₂ h₃ h₄ h₅ h₆ h₇

def aux_sym_203 (t : aux_sym_6423 s) : ℕ := if t.infinite then 1 else 0

def aux_sym_226 {R : Type} [CommRing R] (t : aux_sym_6423 s) (A : ℕ) (aux_sym_8689 : auxDef_13761 s.σ.g → R) (aux_sym_4614 : R) :
    auxDef_12251 s.σ.g → R
  | .inl i => if t.infinite then (if i.1.1 = 4 then aux_sym_8689 i else aux_sym_4614 ^ A) else 1
  | .inr true => 1
  | .inr false => if t.good then 1 else 0

def aux_sym_16 (Λ : Set (aux_sym_6423 s)) (A : ℕ) (pivot : Fin (auxDef_6044 s.σ.g 4)) : AuxNs6733 s Λ where
  lines f := f.1.lines
  ε f := f.1.aux_sym_203
  aux_sym_4997 f := by unfold aux_sym_203; split_ifs <;> simp
  A := A
  pivot := pivot
  line f := f.1.line
  aux_sym_1865 f := f.1.aux_sym_1865
  aux_sym_10904 f := f.1.aux_sym_10904
  aux_sym_9169 f := f.1.aux_sym_9169
  fld_1461 f := f.1.fld_1461
  index f l := f.1.index l

end aux_sym_6423

namespace AuxNs3311

variable {s : AuxNs1294} {d : ℕ} {la : s.σ.Γ → aux_sym_6503 s.σ.g d} {X : aux_sym_2482 s.σ.g d}
  {e : Fin (aux_sym_8316 s.σ.g d) → X.K} (C : AuxNs3311 la X e) (f : auxDef_13761 s.σ.g → X.K) (t : aux_sym_6423 s)
  (sc : auxDef_12251 s.σ.g → X.F)

def matrixCoeffProdDef : Matrix (Fin (auxDef_6044 s.σ.g 4)) (Fin (auxDef_6044 s.σ.g 4)) X.F := Matrix.of fun l a =>
  ((C.aux_sym_288 (t.line l)).polyTraceDef (∏ c, (sc c • C.aux_decl_524 f (t.line l) c) ^ (t.aux_sym_9169 l a c : ℕ))).coeff (t.index l)

variable (z : X.F) (pivot : Fin (auxDef_6044 s.σ.g 4))

structure AuxNs868 (l : HeightOneSpectrum (𝓞 X.F)) : Prop where
  finite : t.infinite = false
  mem : ∀ η ∈ t.lines, ∀ c, sc c • C.aux_decl_524 f η c ∈ (C.aux_sym_288 η).aux_decl_438 l
  inverse : ∃ N, N * C.matrixCoeffProdDef f t sc = 1 ∧ ∀ j, l.valuation X.F (z * sc (s.auxDef_2542 pivot) * N pivot j) ≤ 1

structure PlaceStruct (v : InfinitePlace X.F) (B : ℝ) : Prop where
  infinite : t.infinite = true
  norm_le : ∀ η ∈ t.lines, ∀ c, (C.aux_sym_288 η).aux_sym_109 v s.aux_sym_4591 (sc c • C.aux_decl_524 f η c) ≤ (s.β.r + 2) ^ s.β.r
  inverse : ∃ N, N * C.matrixCoeffProdDef f t sc = 1 ∧ ∀ j, v (z * sc (s.auxDef_2542 pivot) * N pivot j) ≤ B

end AuxNs3311

variable {hT : AuxStruct81} {s : AuxNs1294} {d : ℕ} {Ω : Type}

structure AuxNs5542 (V : AuxNs1083 hT s d Ω) (pivot : Fin (auxDef_6044 s.σ.g 4)) (A : ℕ) (c δ : ℝ) (o : Ω) where
  q : ℕ
  U : ℕ
  t : auxDef_13761 s.σ.g → (V.X o).F
  fld_2796 : HeightOneSpectrum (𝓞 (V.X o).F) → aux_sym_6423 s
  place_fld_2 : InfinitePlace (V.X o).F → aux_sym_6423 s
  q_pos : 0 < q
  fld_698 : 0 < U
  aux_sym_8935 : ∀ i, t i ≠ 0
  aux_sym_1894 : Real.log q ≤ c * V.J o
  aux_sym_4943 : Real.log U ≤ c * V.J o
  fld_2064 : ∀ i, ht (t i) ≤ c * V.J o
  log_fld_58 : δ * V.J o / 8 ≤ Real.log q
  aux_sym_5092 : ∀ (v : InfinitePlace (V.X o).F) a,
    v (t ⟨AuxNs175.aux_decl_324 s.σ.g s.σ.two_le, a⟩ * (q : (V.X o).F)⁻¹ ^ 8) ≤ 2
  fld_1287 : ∀ l, (V.C o).AuxNs868 (V.f o) (fld_2796 l)
    ((fld_2796 l).aux_sym_226 A (fun i => (t i)⁻¹) (q : (V.X o).F)⁻¹) U pivot l
  fld_1580 : ∀ v, (V.C o).PlaceStruct (V.f o) (place_fld_2 v)
    ((place_fld_2 v).aux_sym_226 A (fun i => (t i)⁻¹) (q : (V.X o).F)⁻¹) (U * (q : (V.X o).F) ^ 8) pivot v
    (Real.exp (c * (V.X o).size))

namespace AuxNs5542

variable {V : AuxNs1083 hT s d Ω} {pivot : Fin (auxDef_6044 s.σ.g 4)} {A : ℕ} {c δ : ℝ} {o : Ω}
  (h : AuxNs5542 V pivot A c δ o)

def aux_sym_4169 : Set (aux_sym_6423 s) := Set.range h.fld_2796 ∪ Set.range h.place_fld_2

abbrev aux_sym_226 (t : aux_sym_6423 s) : auxDef_12251 s.σ.g → (V.X o).F :=
  t.aux_sym_226 A (fun i => (h.t i)⁻¹) (h.q : (V.X o).F)⁻¹

structure AuxNs566 {Λ : Set (aux_sym_6423 s)} (D : AuxNs1784 s Λ (V.X o).F) : Prop where
  aux_sym_7085 : D.base.aux_sym_7085 = (h.U : (V.X o).F)⁻¹
  aux_sym_4614 : D.base.aux_sym_4614 = (h.q : (V.X o).F)⁻¹
  table : ∀ f η, (D.classes.table f η).AuxNs3658 ((V.C o).aux_sym_288 η)
    fun i => h.aux_sym_226 f.1 i • (V.C o).aux_decl_524 (V.f o) η i
  θ : ∀ f a, D.θ f a =
    if f.1.infinite then h.t ⟨AuxNs175.aux_decl_324 s.σ.g s.σ.two_le, a⟩ * (h.q : (V.X o).F)⁻¹ ^ 8 else 1
  M : ∀ f N, N * (V.C o).matrixCoeffProdDef (V.f o) f.1 (h.aux_sym_226 f.1) = 1 → ∀ j, D.M f j =
    h.U * (h.q : (V.X o).F) ^ (8 * f.1.aux_sym_203) * h.aux_sym_226 f.1 (s.auxDef_2542 pivot) * N pivot j

end AuxNs5542

end aux_sym_5167.aux_sym_3096
