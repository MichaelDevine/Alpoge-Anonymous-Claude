import Proofs.MvPolynomial.MvpolyMatrixDet136
import Proofs.MvPolynomial.MvpolyExpLogDefs

noncomputable section

namespace aux_sym_5167.aux_sym_7037

open MvPolynomial V.aux_sym_956 AuxNs5782 Encodable

structure AuxNs210 : Prop where
  code : mvpolyCoeffMultisetDef
  fld_1955 : MvpolyMatrixDetStruct3
  enum : AuxNs1838
  aux_sym_5172 : AuxNs5158
  fld_2339 : RingHomComplexComputableStruct
  term : MatrixDetComputableStruct
  empty : complexComputableListDef
  bounded : V.aux_sym_7037.AuxNs3435

def aux_sym_7859 {ι k k' : Type} [CommRing k] [CommRing k'] (x : ι → k) (x' : ι → k') : Prop :=
  ∀ p : MvPolynomial ι ℤ, aeval x p = 0 ↔ aeval x' p = 0

def AuxNs680 {V : Type} (b : ℕ) (R : (V → ℂ) → Prop) : Prop := ∃ (E : List AuxNs44) (v : ℕ → Option V), encode E ≤ b ∧
  ∀ y, R y ↔ auxDef_258 E fun i => (v i).elim 0 y

structure AuxStruct121 : Type 2 where
  P : Type
  [size : AuxNs32 P]
  X : P → Type 1
  V : P → Type
  rep : ∀ π, X π → (V π → ℂ) → Prop
  ex : ∀ π x, ∃ y, rep π x y

attribute [instance] AuxStruct121.size

structure Hom (Γ' Γ : AuxStruct121) : Type 1 where
  par : Γ'.P → Γ.P
  aux_sym_939 : AuxNs5212 par
  pt : ∀ {π}, Γ'.X π → Γ.X (par π)
  var : ∀ π, Γ.V (par π) → Γ'.V π
  rep : ∀ π x y, Γ'.rep π x y → Γ.rep (par π) (pt x) (y ∘ var π)

namespace AuxStruct121

abbrev aux_sym_363 (P : Type) [AuxNs32 P] : AuxStruct121 := ⟨P, fun _ => PUnit, fun _ => Empty, fun _ _ _ => True, fun _ _ => ⟨0, trivial⟩⟩

variable (Γ : AuxStruct121)

abbrev aux_sym_204 (J : Γ.P → Type) : AuxStruct121 :=
  ⟨Σ π, J π, fun p => Γ.X p.1, fun p => Γ.V p.1, fun p => Γ.rep p.1, fun p => Γ.ex p.1⟩

abbrev aux_sym_121 : AuxStruct121 := ⟨Γ.P × ℕ, fun p => Γ.X p.1, fun p => Γ.V p.1, fun p => Γ.rep p.1, fun p => Γ.ex p.1⟩

abbrev aux_sym_373 (W : Γ.P → Type) : AuxStruct121 := ⟨Γ.P, fun π => Γ.X π × (W π → ℂ), fun π => Γ.V π ⊕ W π,
  fun π x y => Γ.rep π x.1 (y ∘ .inl) ∧ x.2 = y ∘ .inr, fun π x =>
    let ⟨y, h⟩ := Γ.ex π x.1; ⟨Sum.elim y x.2, h, rfl⟩⟩

abbrev ext (Y : ∀ π, Γ.X π → Type 1) (W : Γ.P → Type) (r : ∀ π x, Y π x → (W π → ℂ) → Prop)
    (h : ∀ π x a, ∃ y, r π x a y) : AuxStruct121 := ⟨Γ.P, fun π => Σ x, Y π x, fun π => Γ.V π ⊕ W π,
  fun π x y => Γ.rep π x.1 (y ∘ .inl) ∧ r π x.1 x.2 (y ∘ .inr), fun π x =>
    let ⟨y, hy⟩ := Γ.ex π x.1; let ⟨y', hy'⟩ := h π x.1 x.2; ⟨Sum.elim y y', hy, hy'⟩⟩

end AuxStruct121

namespace Hom
variable {Γ Γ' Γ'' : AuxStruct121}

def aux_sym_169 (Γ : AuxStruct121) : Hom Γ Γ := ⟨fun π => π, .id', fun x => x, fun _ v => v, fun _ _ _ h => h⟩

def trans (ρ' : Hom Γ'' Γ') (ρ : Hom Γ' Γ) : Hom Γ'' Γ := ⟨fun π => ρ.par (ρ'.par π), ρ.aux_sym_939.comp ρ'.aux_sym_939,
  fun x => ρ.pt (ρ'.pt x), fun π v => ρ'.var π (ρ.var _ v), fun π x y h => ρ.rep _ _ _ (ρ'.rep π x y h)⟩

def auxDef_240 (Γ : AuxStruct121) (J : Γ.P → Type) : Hom (Γ.aux_sym_204 J) Γ :=
  ⟨fun p => p.1, .aux_decl_341 .id', fun x => x, fun _ v => v, fun _ _ _ h => h⟩

def aux_decl_223 (Γ : AuxStruct121) : Hom Γ.aux_sym_121 Γ := ⟨fun p => p.1, .aux_decl_90 .id', fun x => x, fun _ v => v, fun _ _ _ h => h⟩

def auxDef_9289 (Γ : AuxStruct121) (W : Γ.P → Type) : Hom (Γ.aux_sym_373 W) Γ :=
  ⟨fun π => π, .id', fun x => x.1, fun _ v => .inl v, fun _ _ _ h => h.1⟩

def auxDef_13928 (Γ : AuxStruct121) (Y W r h) : Hom (Γ.ext Y W r h) Γ :=
  ⟨fun π => π, .id', fun x => x.1, fun _ v => .inl v, fun _ _ _ h => h.1⟩

def toAuxStruct7 (ρ : Hom Γ' Γ) {J : Γ.P → Type} (j : ∀ π, J (ρ.par π)) : Hom Γ' (Γ.aux_sym_204 J) :=
  ⟨fun π => ⟨ρ.par π, j π⟩, ρ.aux_sym_939.aux_lem_24839 j, ρ.pt, ρ.var, ρ.rep⟩

def aux_decl_85 (ρ : Hom Γ' Γ) {n : Γ'.P → ℕ} (h : AuxNs5212 n) : Hom Γ' Γ.aux_sym_121 :=
  ⟨fun π => (ρ.par π, n π), ρ.aux_sym_939.aux_sym_352 h, ρ.pt, ρ.var, ρ.rep⟩

def aux_sym_204 (ρ : Hom Γ' Γ) (J : Γ.P → Type) : Hom (Γ'.aux_sym_204 fun π => J (ρ.par π)) (Γ.aux_sym_204 J) :=
  ((auxDef_240 Γ' _).trans ρ).toAuxStruct7 fun p => p.2

def aux_sym_121 (ρ : Hom Γ' Γ) : Hom Γ'.aux_sym_121 Γ.aux_sym_121 := ((aux_decl_223 Γ').trans ρ).aux_decl_85 (n := fun p => p.2) (.snd .id')

def aux_sym_373 (ρ : Hom Γ' Γ) (W : Γ.P → Type) : Hom (Γ'.aux_sym_373 fun π => W (ρ.par π)) (Γ.aux_sym_373 W) :=
  ⟨ρ.par, ρ.aux_sym_939, fun x => (ρ.pt x.1, x.2), fun π => Sum.map (ρ.var π) id, fun π x _ h => ⟨ρ.rep π x.1 _ h.1, h.2⟩⟩

end Hom

variable (Γ : AuxStruct121)

def AuxNs111 (R : ∀ π, Γ.X π → Prop) : Prop := ∃ c : Γ.P → ℕ, AuxNs5212 c ∧ ∀ π, ∃ R' : (Γ.V π → ℂ) → Prop, AuxNs680 (c π) R' ∧
  ∀ x y, Γ.rep π x y → (R π x ↔ R' y)

def AuxNs3931 (φ : ∀ π, Γ.X π → ℂ) : Prop := AuxNs111 (Γ.aux_sym_373 fun _ => Unit) fun π x => x.2 () = φ π x.1

def AuxNs3301 (W : Γ.P → Type) (φ : ∀ π, Γ.X π → W π → ℂ) : Prop := AuxNs3931 (Γ.aux_sym_204 W) fun p x => φ p.1 x p.2

variable {Γ} {Γ' : AuxStruct121}

theorem AuxNs680.aux_sym_9758 {V V' : Type} {b : ℕ} {R : (V → ℂ) → Prop} (h : AuxNs680 b R) (e : V → V') :
    AuxNs680 b fun y : V' → ℂ => R (y ∘ e) := by
  obtain ⟨E, v, le, h⟩ := h
  refine ⟨E, fun i => (v i).map e, le, fun y => (h _).trans ?_⟩
  congr! 2 with i
  beta_reduce
  cases v i <;> rfl

theorem AuxNs111.pull {R} (h : AuxNs111 Γ R) (ρ : Hom Γ' Γ) : AuxNs111 Γ' fun π x => R (ρ.par π) (ρ.pt x) := by
  obtain ⟨c, t, h⟩ := h
  refine ⟨fun π => c (ρ.par π), t.comp ρ.aux_sym_939, fun π => ?_⟩
  obtain ⟨R', d, h⟩ := h (ρ.par π)
  exact ⟨_, d.aux_sym_9758 (ρ.var π), fun x y r => h _ _ (ρ.rep π x y r)⟩

theorem AuxNs111.congr {R S} (h : AuxNs111 Γ R) (e : ∀ π x, S π x ↔ R π x) : AuxNs111 Γ S := by
  rwa [show S = R from funext fun π => funext fun x => propext (e π x)]

theorem AuxNs3931.pull {φ} (h : AuxNs3931 Γ φ) (ρ : Hom Γ' Γ) : AuxNs3931 Γ' fun π x => φ (ρ.par π) (ρ.pt x) :=
  AuxNs111.pull h (ρ.aux_sym_373 _)

theorem AuxNs3931.congr {φ ψ} (h : AuxNs3931 Γ φ) (e : ∀ π x, ψ π x = φ π x) : AuxNs3931 Γ ψ := by
  rwa [show ψ = φ from funext fun π => funext fun x => e π x]

theorem AuxNs3301.pull {W φ} (h : AuxNs3301 Γ W φ) (ρ : Hom Γ' Γ) :
    AuxNs3301 Γ' (fun π => W (ρ.par π)) fun π x => φ (ρ.par π) (ρ.pt x) := AuxNs3931.pull h (ρ.aux_sym_204 W)

theorem AuxNs3301.aux_lem_373 {W φ} (h : AuxNs3301 Γ W φ) (ρ : Hom Γ' Γ) (j : ∀ π, W (ρ.par π)) :
    AuxNs3931 Γ' fun π x => φ (ρ.par π) (ρ.pt x) (j π) := AuxNs3931.pull h (ρ.toAuxStruct7 j)

theorem AuxNs3301.intro {W : Γ.P → Type} {φ : ∀ π, Γ.X π → W π → ℂ} (h : ∀ (Γ' : AuxStruct121) (ρ : Hom Γ' Γ)
    (j : ∀ π, W (ρ.par π)), AuxNs3931 Γ' fun π x => φ (ρ.par π) (ρ.pt x) (j π)) : AuxNs3301 Γ W φ :=
  h _ (.auxDef_240 Γ W) fun p => p.2

def complexDef_57 {P : Type} [AuxNs32 P] (V : P → Type) (R : ∀ π, (V π → ℂ) → Prop) : Prop :=
  AuxNs111 ((AuxStruct121.aux_sym_363 P).aux_sym_373 V) fun π x => R π x.2

end aux_sym_5167.aux_sym_7037
