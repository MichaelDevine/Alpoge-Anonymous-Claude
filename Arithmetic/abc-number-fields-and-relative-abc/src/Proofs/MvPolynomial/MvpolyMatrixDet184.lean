import Proofs.WittVector.WittNumberFieldPlace27

noncomputable section
namespace aux_sym_5167.AuxNs1036.AuxNs3991
open MvPolynomial aux_sym_5167.V aux_sym_5167.V.AuxNs391
open aux_sym_5167.V.AuxNs1934.AuxNs47 (subst)

abbrev aux_sym_758 (s r : ℕ) (φ : Type) : Type :=
  (Fin s ⊕ Fin r) ⊕ ((Fin s ⊕ Fin r) × Fin s) ⊕ Bool ⊕ Unit ⊕
    (Fin (s + 1) × φ × (Fin (s + r) × Fin (s + r))) ⊕ (Fin (s + 1) × φ × Fin (s + r))

abbrev Poly (γ : Type) (s r : ℕ) (φ : Type) : Type := MvPolynomial (γ ⊕ aux_sym_758 s r φ) ℤ

abbrev auxDef_14162 (s r : ℕ) (φ : Type) : Type :=
  (Fin s ⊕ Fin r) ⊕ Bool ⊕ Unit ⊕ Fin (s + 1) ⊕ (Fin (s + 1) × φ × Fin (s + r)) ⊕ Unit

variable {s r : ℕ} {φ γ : Type}

def aux_sym_271 (l : Fin s ⊕ Fin r) : Poly γ s r φ := X (.inr (.inl l))
def aux_sym_7892 (l : Fin s ⊕ Fin r) (k : Fin s) : Poly γ s r φ := X (.inr (.inr (.inl (l, k))))
def aux_sym_4795 (a : Bool) : Poly γ s r φ := X (.inr (.inr (.inr (.inl a))))
def size (a : Bool) : Poly γ s r φ := if a then X (.inr (.inr (.inr (.inr (.inl ()))))) else 1
def aux_sym_10066 (j : Fin (s + 1)) (f : φ) (q : Fin (s + r) × Fin (s + r)) : Poly γ s r φ :=
  if q.1 ≤ q.2 then X (.inr (.inr (.inr (.inr (.inr (.inl (j, f, q))))))) else 0
def aux_sym_931 (P : aux_sym_3711 s r φ) (j : Fin (s + 1)) (f : φ) (i : Fin (s + r)) : Poly γ s r φ :=
  if (P.shape f).kind = 1 then X (.inr (.inr (.inr (.inr (.inr (.inr (j, f, i))))))) else 0

def auxDef_10086 : AuxNs117 s r φ (Poly γ s r φ) :=
  ⟨aux_sym_271, aux_sym_7892, aux_sym_4795, size, 0, 0, 0, aux_sym_10066, 0⟩

def detDef_24 (P : aux_sym_3711 s r φ) (j : ℕ) : Poly γ s r φ :=
  ((P.aux_sym_288 (auxDef_10086 (γ := γ)) j).submatrix finSumFinEquiv.symm id).det

def auxDef_3176 (𝓛 : AuxNs455 (Fin s) r) : Poly 𝓛.γ s r φ :=
  rename (Sum.elim (Sum.elim Sum.inl fun a => .inr (.inl (.inl a))) fun b => .inr (.inl (.inr b)))
    (aux_sym_343 fun i => rename (Equiv.sumAssoc _ _ _).symm (𝓛.ρ i))

def auxDef_3914 (P : aux_sym_3711 s r φ) (𝓛 : AuxNs455 (Fin s) r) : auxDef_14162 s r φ → Poly 𝓛.γ s r φ :=
  Sum.elim aux_sym_271 <| Sum.elim aux_sym_4795 <| Sum.elim (fun _ => size true) <|
    Sum.elim (fun j => detDef_24 P j) <| Sum.elim (fun q => aux_sym_10066 q.1 q.2.1 (q.2.2, q.2.2))
      fun _ => auxDef_3176 𝓛

def aux_sym_203 (g : ℕ) : ℕ := 3 * (g + 2) ^ 2

def aux_decl_360 [Fintype φ] (P : aux_sym_3711 s r φ) (𝓛 : AuxNs455 (Fin s) r) (g : ℕ) : Poly 𝓛.γ s r φ :=
  ∏ i, auxDef_3914 P 𝓛 i ^ aux_sym_203 g

def aux_decl_9 [Fintype φ] (P : aux_sym_3711 s r φ) (𝓛 : AuxNs455 (Fin s) r) (g : ℕ) (k : auxDef_14162 s r φ → ℕ)
    (a : Poly 𝓛.γ s r φ) : Poly 𝓛.γ s r φ :=
  a * ∏ i, auxDef_3914 P 𝓛 i ^ (aux_sym_203 g - k i)

instance h_step_52290 [DecidableEq φ] : DecidableEq (auxDef_14162 s r φ) :=
  @instDecidableEqSum _ _ inferInstance (@instDecidableEqSum _ _ inferInstance
    (@instDecidableEqSum _ _ inferInstance inferInstance))

instance h_step_2502 [DecidableEq φ] : DecidableEq (aux_sym_758 s r φ) :=
  @instDecidableEqSum _ _ inferInstance (@instDecidableEqSum _ _ inferInstance
    (@instDecidableEqSum _ _ inferInstance (@instDecidableEqSum _ _ inferInstance
      (@instDecidableEqSum _ _ inferInstance inferInstance))))

section AuxNs3235
variable [DecidableEq φ]
def aux_sym_227 (i : auxDef_14162 s r φ) (n : ℕ) : auxDef_14162 s r φ → ℕ := fun i' => if i' = i then n else 0
def auxDef_10874 (a : Bool) : auxDef_14162 s r φ := .inr (.inl a)
def auxDef_12527 : auxDef_14162 s r φ := .inr (.inr (.inl ()))
def auxDef_620 (l : Fin s ⊕ Fin r) : auxDef_14162 s r φ := .inl l
def auxDef_11704 (j : Fin (s + 1)) (f : φ) (i : Fin (s + r)) : auxDef_14162 s r φ :=
  .inr (.inr (.inr (.inr (.inl (j, f, i)))))
end AuxNs3235

section Values
variable [Fintype φ] [DecidableEq φ] (P : aux_sym_3711 s r φ) (𝓛 : AuxNs455 (Fin s) r) (D W T e t g : ℕ)

def auxDef_7043 (f : φ) (l : Fin s ⊕ Fin r) : Poly 𝓛.γ s r φ :=
  aux_sym_271 l * aux_sym_4795 (P.shape f).real ^ (-(P.shape f).e l).toNat
def auxDef_10921 (f : φ) (l : Fin s ⊕ Fin r) : Poly 𝓛.γ s r φ :=
  aux_sym_4795 (P.shape f).real ^ ((if (P.shape f).kind = 2 then 1 else 0) + ((P.shape f).e l).toNat)
def matrixDef_128 (j : Fin (s + 1)) (f : φ) : Matrix (Fin s ⊕ Fin r) (Fin (s + r)) (Poly 𝓛.γ s r φ) :=
  fun l k => aux_sym_4795 (P.shape f).real * size (P.shape f).real ^ P.σ j k *
    P.aux_sym_288 (auxDef_10086 (γ := 𝓛.γ)) j l k
def matrixDef_215 (j : Fin (s + 1)) (f : φ) : Matrix (Fin (s + r)) (Fin (s + r)) (Poly 𝓛.γ s r φ) :=
  Matrix.of fun i k => aux_sym_10066 j f (i, k)
def matrixProdDef_4 (j : Fin (s + 1)) (f : φ) (l : Fin s ⊕ Fin r) (i : Fin (s + r)) : Poly 𝓛.γ s r φ :=
  (matrixDef_128 P 𝓛 j f * (matrixDef_215 𝓛 j f).adjugate) l i -
    ((P.shape f).e l : Poly 𝓛.γ s r φ) * aux_sym_931 P j f i * ∏ i', aux_sym_10066 j f (i', i')
def prodDef_51 (j : Fin (s + 1)) (f : φ) : Poly 𝓛.γ s r φ :=
  (∏ l, aux_sym_271 l) ^ D * (∏ i : Fin (s + r) with j.val ≤ i.val,
      aux_sym_10066 j f (i, i)) ^ (T - 2 * P.y j - 1)
def auxDef_3256 (f : φ) : Poly 𝓛.γ s r φ :=
  aux_sym_271 P.l₁ ^ (if 0 ≤ (P.shape f).e P.l₁ then e + t else e)
def sumDef_190 (j : Fin (s + 1)) (f : φ) : auxDef_14162 s r φ → ℕ :=
  aux_sym_227 (auxDef_10874 (P.shape f).real) 1 + ∑ i, aux_sym_227 (auxDef_11704 j f i) 1
def auxDef_1022 (j : Fin (s + 1)) (f : φ) : auxDef_14162 s r φ → ℕ :=
  aux_sym_227 (auxDef_10874 (P.shape f).real) ((P.shape f).aux_sym_308 D W) +
    if (P.shape f).real then aux_sym_227 auxDef_12527 (P.G j) else 0

def auxDef_11667 (j : Fin (s + 1)) (f : φ) : aux_sym_264 s r → Poly 𝓛.γ s r φ :=
  let fr := aux_decl_9 P 𝓛 g
  let κ := P.shape f
  Sum.elim (Sum.elim (Sum.elim
    (fun o => o.elim (fr 0 (aux_sym_4795 κ.real)) fun l => fr (aux_sym_227 (auxDef_10874 κ.real) (κ.e l).toNat)
      (auxDef_7043 P 𝓛 f l))
    (fun l => fr (aux_sym_227 (auxDef_620 l) 1 + aux_sym_227 (auxDef_10874 κ.real) (-κ.e l).toNat)
        (auxDef_10921 P 𝓛 f l)))
    (fun q => q.1.elim (fr 0 (aux_sym_931 P j f q.2)) fun l =>
        fr (sumDef_190 P j f) (matrixProdDef_4 P 𝓛 j f l q.2)))
    fun o => o.elim (fr 0 (size κ.real)) fun q => fr 0 (aux_sym_10066 j f q)

def optionDef_74 (o : Option (Fin (s + 1))) (f : φ) : Poly 𝓛.γ s r φ :=
  o.elim (aux_decl_9 P 𝓛 g 0 (auxDef_3256 P 𝓛 e t f)) fun j =>
    aux_decl_9 P 𝓛 g (auxDef_1022 P D W j f) (prodDef_51 P 𝓛 D T j f)

open Classical in
def mvpolyDef_61 (i : Fin r × Option (Fin s)) : Poly 𝓛.γ s r φ :=
  i.2.elim (rename (Sum.map id Sum.inl) (𝓛.ρ i.1)) fun a =>
    ∑ l, rename (Sum.map id Sum.inl) (pderiv (.inr l) (𝓛.ρ i.1)) * (aux_sym_271 l * aux_sym_7892 l a)

def aux_decl_189 : AuxNs5089 𝓛.γ (aux_sym_758 s r φ) (aux_sym_264 s r) φ (Option (Fin (s + 1)))
    (Fin r × Option (Fin s)) :=
  ⟨aux_decl_360 P 𝓛 g, fun o f => auxDef_11667 P 𝓛 g (o.getD 0) f, fun o f =>
      optionDef_74 P 𝓛 D W T e t g o f,
    mvpolyDef_61 𝓛⟩

def auxDef_7563 {R : Type} [CommRing R] (c : 𝓛.γ → R) (x : aux_sym_758 s r φ → R) (E : R) :
    AuxNs117 s r φ R :=
  let ev := aux_sym_636 c x
  ⟨fun l => ev (aux_sym_271 l), fun l k => ev (aux_sym_7892 l k), fun a => ev (aux_sym_4795 a), fun a => ev (size a),
    fun f l => E * ev (auxDef_11667 P 𝓛 g 0 f (.inl (.inl (.inl (some l))))),
    fun f l => E * ev (auxDef_11667 P 𝓛 g 0 f (.inl (.inl (.inr l)))),
    fun j f q => E * ev (auxDef_11667 P 𝓛 g j f (.inl (.inr q))),
    fun j f q => ev (aux_sym_10066 j f q), fun o f => E * ev (optionDef_74 P 𝓛 D W T e t g o f)⟩
end Values

def auxDef_6660 {F : Type} (z : AuxNs117 s r φ F) : aux_sym_758 s r φ → F :=
  Sum.elim z.x <| Sum.elim (fun q => z.ν q.1 q.2) <| Sum.elim z.u <| Sum.elim (fun _ => z.v true) <|
    Sum.elim (fun q => z.b q.1 q.2.1 q.2.2) fun q => z.y q.1 q.2.1 (none, q.2.2)

end aux_sym_5167.AuxNs1036.AuxNs3991

end

noncomputable section
namespace aux_sym_5167.AuxNs1036
open MvPolynomial aux_sym_5167.V aux_sym_5167.V.AuxNs391 aux_sym_5167.V.aux_sym_7037 AuxNs3991
open aux_sym_5167.V.AuxNs1934.AuxNs47 (subst)
open Fintype (card)

def cardDef_60 {s r : ℕ} {φ : Type} [Fintype φ] (D W T θ e t g : ℕ) (P : aux_sym_3711 s r φ)
    (𝓛 : AuxNs455 (Fin s) r) : Prop :=
  P.AuxNs4519 W T θ g ∧ 𝓛.AuxNs32 g ∧ s + r + D + W + T + e + t + card φ ≤ g

def AuxNs1584 : Prop := ∀ (s r : ℕ) (φ : Type) [Fintype φ],
  card (aux_sym_758 s r φ) ≤ (card φ + 1) * (s + r + 2) ^ 3

def mvpolyCardProdDef : Prop := AuxNs3435 → ∀ (σ ι : Type) [Fintype ι] (F : ι → MvPolynomial σ ℤ)
  (a : MvPolynomial σ ℤ) (N B b : ℕ) (k : ι → ℕ), aux_sym_388 b a → (∀ i, aux_sym_388 B (F i)) →
    aux_sym_388 (b + card ι * (N * B)) (a * ∏ i, F i ^ (N - k i))

def AuxNs2903 : Prop := AuxNs3435 → ∀ (s r D W T θ e t g : ℕ) (φ : Type) [Fintype φ]
  (P : aux_sym_3711 s r φ) (𝓛 : AuxNs455 (Fin s) r), cardDef_60 D W T θ e t g P 𝓛 →
    ∀ i, aux_sym_388 (3 * (g + 2) ^ 2) (auxDef_3914 P 𝓛 i)

def AuxNs6830 : Prop := AuxNs3435 → mvpolyCardProdDef → AuxNs2903 →
  ∀ (s r D W T θ e t g : ℕ) (φ : Type) [Fintype φ] (P : aux_sym_3711 s r φ) (𝓛 : AuxNs455 (Fin s) r),
    cardDef_60 D W T θ e t g P 𝓛 → aux_sym_388 ((g + 2) ^ 20) (aux_decl_360 P 𝓛 g) ∧
      ∀ k a, aux_sym_388 ((g + 2) ^ 4) a → aux_sym_388 ((g + 2) ^ 20) (aux_decl_9 P 𝓛 g k a)

def AuxNs3127 : Prop := AuxNs3435 → ∀ (s r D W T θ e t g : ℕ) (φ : Type) [Fintype φ]
  [DecidableEq φ] (P : aux_sym_3711 s r φ) (𝓛 : AuxNs455 (Fin s) r), cardDef_60 D W T θ e t g P 𝓛 →
    (∀ l : Fin s ⊕ Fin r, aux_sym_388 ((g + 2) ^ 4) (aux_sym_271 (γ := 𝓛.γ) (φ := φ) l)) ∧
    (∀ (l : Fin s ⊕ Fin r) (k : Fin s), aux_sym_388 ((g + 2) ^ 4) (aux_sym_7892 (γ := 𝓛.γ) (φ := φ) l k)) ∧
    (∀ a, aux_sym_388 ((g + 2) ^ 4) (aux_sym_4795 (γ := 𝓛.γ) (s := s) (r := r) (φ := φ) a)) ∧
    (∀ a, aux_sym_388 ((g + 2) ^ 4) (size (γ := 𝓛.γ) (s := s) (r := r) (φ := φ) a)) ∧
    (∀ (j : Fin (s + 1)) (f : φ) (q : Fin (s + r) × Fin (s + r)),
        aux_sym_388 ((g + 2) ^ 4) (aux_sym_10066 (γ := 𝓛.γ) j f q)) ∧
    (∀ j f i, aux_sym_388 ((g + 2) ^ 4) (aux_sym_931 (γ := 𝓛.γ) P j f i)) ∧
    (∀ f l, aux_sym_388 ((g + 2) ^ 4) (auxDef_7043 P 𝓛 f l)) ∧
    (∀ f l, aux_sym_388 ((g + 2) ^ 4) (auxDef_10921 P 𝓛 f l)) ∧ ∀ f,
        aux_sym_388 ((g + 2) ^ 4) (auxDef_3256 P 𝓛 e t f)

def auxDef_2732 : Prop := AuxNs3435 → ∀ (s r D W T θ e t g : ℕ) (φ : Type) [Fintype φ]
  [DecidableEq φ] (P : aux_sym_3711 s r φ) (𝓛 : AuxNs455 (Fin s) r), cardDef_60 D W T θ e t g P 𝓛 →
    ∀ j f l i, aux_sym_388 ((g + 2) ^ 4) (matrixProdDef_4 P 𝓛 j f l i)

def AuxNs3520 : Prop := AuxNs3435 → ∀ (s r D W T θ e t g : ℕ) (φ : Type) [Fintype φ]
  [DecidableEq φ] (P : aux_sym_3711 s r φ) (𝓛 : AuxNs455 (Fin s) r), cardDef_60 D W T θ e t g P 𝓛 →
    ∀ j f, aux_sym_388 ((g + 2) ^ 4) (prodDef_51 P 𝓛 D T j f)

def AuxNs5220 : Prop := AuxNs3435 → ∀ (s r D W T θ e t g : ℕ) (φ : Type) [Fintype φ]
  [DecidableEq φ] (P : aux_sym_3711 s r φ) (𝓛 : AuxNs455 (Fin s) r), cardDef_60 D W T θ e t g P 𝓛 →
    ∀ i, aux_sym_388 ((g + 2) ^ 20) (mvpolyDef_61 (φ := φ) 𝓛 i)

def auxDef_13778 : Prop := ∀ (s r D W T θ e t g : ℕ) (φ : Type) [Fintype φ] [DecidableEq φ]
  (P : aux_sym_3711 s r φ) (𝓛 : AuxNs455 (Fin s) r),
    (∀ k a, aux_sym_388 ((g + 2) ^ 4) a → aux_sym_388 ((g + 2) ^ 20) (aux_decl_9 P 𝓛 g k a)) →
    (∀ a, aux_sym_388 ((g + 2) ^ 4) (aux_sym_4795 (γ := 𝓛.γ) (s := s) (r := r) (φ := φ) a)) →
    (∀ a, aux_sym_388 ((g + 2) ^ 4) (size (γ := 𝓛.γ) (s := s) (r := r) (φ := φ) a)) →
    (∀ (j : Fin (s + 1)) (f : φ) (q : Fin (s + r) × Fin (s + r)),
        aux_sym_388 ((g + 2) ^ 4) (aux_sym_10066 (γ := 𝓛.γ) j f q)) →
    (∀ j f i, aux_sym_388 ((g + 2) ^ 4) (aux_sym_931 (γ := 𝓛.γ) P j f i)) →
    (∀ f l, aux_sym_388 ((g + 2) ^ 4) (auxDef_7043 P 𝓛 f l)) →
    (∀ f l, aux_sym_388 ((g + 2) ^ 4) (auxDef_10921 P 𝓛 f l)) →
        (∀ f, aux_sym_388 ((g + 2) ^ 4) (auxDef_3256 P 𝓛 e t f)) →
    (∀ j f l i, aux_sym_388 ((g + 2) ^ 4) (matrixProdDef_4 P 𝓛 j f l i)) →
    (∀ j f, aux_sym_388 ((g + 2) ^ 4) (prodDef_51 P 𝓛 D T j f)) →
    (∀ j f i, aux_sym_388 ((g + 2) ^ 20) (auxDef_11667 P 𝓛 g j f i)) ∧
      ∀ o f, aux_sym_388 ((g + 2) ^ 20) (optionDef_74 P 𝓛 D W T e t g o f)

def prodDef_80 : Prop := ∀ (R : Type) [CommRing R] (ι : Type) [Fintype ι] (F : ι → R) (N : ℕ)
  (k : ι → ℕ) (E a : R), (∀ i, k i ≤ N) → E * ∏ i, F i ^ N = 1 →
    E * (a * ∏ i, F i ^ (N - k i)) * ∏ i, F i ^ k i = a

def AuxNs2951 : Prop := ∀ (s r : ℕ) (φ γ R : Type) [CommRing R] (P : aux_sym_3711 s r φ) (c : γ → R)
  (x : aux_sym_758 s r φ → R) (z : AuxNs117 s r φ R), (∀ l k, z.ν l k = aux_sym_636 c x (aux_sym_7892 l k)) →
    (∀ j l k, aux_sym_636 c x (P.aux_sym_288 (auxDef_10086 (γ := γ)) j l k) = P.aux_sym_288 z j l k) ∧
      ∀ j, aux_sym_636 c x (detDef_24 (γ := γ) P j) = ((P.aux_sym_288 z j).submatrix finSumFinEquiv.symm id).det

def AuxNs4781 : Prop := ∀ (s r : ℕ) (φ R : Type) [CommRing R] (𝓛 : AuxNs455 (Fin s) r)
  (c : 𝓛.γ → R) (x : aux_sym_758 s r φ → R),
    eval (fun l => aux_sym_636 c x (aux_sym_271 l)) (aux_sym_343 fun i => subst c (𝓛.ρ i)) =
      aux_sym_636 c x (auxDef_3176 (φ := φ) 𝓛)

def AuxNs649 : Prop := ∀ (s r : ℕ) (φ R : Type) [CommRing R] (𝓛 : AuxNs455 (Fin s) r)
  (c : 𝓛.γ → R) (x : aux_sym_758 s r φ → R) (z : AuxNs117 s r φ R), (∀ l, z.x l = aux_sym_636 c x (aux_sym_271 l)) →
    (∀ l k, z.ν l k = aux_sym_636 c x (aux_sym_7892 l k)) →
      ∀ i, aux_decl_31 (fun i => subst c (𝓛.ρ i)) z i = aux_sym_636 c x (mvpolyDef_61 (φ := φ) 𝓛 i)

def AuxNs2900 : Prop := prodDef_80 → ∀ (s r D W T θ e t g : ℕ) (φ : Type) [Fintype φ]
  [DecidableEq φ] (P : aux_sym_3711 s r φ) (𝓛 : AuxNs455 (Fin s) r), cardDef_60 D W T θ e t g P 𝓛 →
  ∀ (R : Type) [CommRing R] (c : 𝓛.γ → R) (x : aux_sym_758 s r φ → R) (E : R),
    aux_sym_636 c x (aux_decl_360 P 𝓛 g) * E = 1 → let z := auxDef_7563 P 𝓛 D W T e t g c x E
    z.v false = 1 ∧ ∀ f, let κ := P.shape f; let u := z.u κ.real
      (∀ l, z.x l * u ^ (-κ.e l).toNat = u ^ (κ.e l).toNat * z.u' f l ∧
        z.t f l * z.u' f l = u ^ if κ.kind = 2 then 1 else 0) ∧
      z.β none f = z.x P.l₁ ^ (if 0 ≤ κ.e P.l₁ then e + t else e)

def AuxNs3736 : Prop := prodDef_80 → AuxNs2951 → ∀ (s r D W T θ e t g : ℕ) (φ : Type)
  [Fintype φ] [DecidableEq φ] (P : aux_sym_3711 s r φ) (𝓛 : AuxNs455 (Fin s) r),
      cardDef_60 D W T θ e t g P 𝓛 →
  ∀ (R : Type) [CommRing R] (c : 𝓛.γ → R) (x : aux_sym_758 s r φ → R) (E : R),
    aux_sym_636 c x (aux_decl_360 P 𝓛 g) * E = 1 → let z := auxDef_7563 P 𝓛 D W T e t g c x E
    ∀ f (j : Fin (s + 1)), let κ := P.shape f; let u := z.u κ.real; let v := z.v κ.real
      (κ.kind ≠ 1 → ∀ i, z.y j f (none, i) = 0) ∧ (∀ q, q.2 < q.1 → z.b j f q = 0) ∧
      ∀ l k, u * v ^ P.σ j k * P.aux_sym_288 z j l k =
        ∑ i, (u * z.y j f (some l, i) + κ.e l * z.y j f (none, i)) * z.b j f (i, k)

def AuxNs4830 : Prop := prodDef_80 → ∀ (s r D W T θ e t g : ℕ) (φ : Type) [Fintype φ]
  [DecidableEq φ] (P : aux_sym_3711 s r φ) (𝓛 : AuxNs455 (Fin s) r), cardDef_60 D W T θ e t g P 𝓛 →
  ∀ (R : Type) [CommRing R] (c : 𝓛.γ → R) (x : aux_sym_758 s r φ → R) (E : R),
    aux_sym_636 c x (aux_decl_360 P 𝓛 g) * E = 1 → let z := auxDef_7563 P 𝓛 D W T e t g c x E
    ∀ f (j : Fin (s + 1)), let κ := P.shape f; let u := z.u κ.real; let v := z.v κ.real
      z.β (some j) f * u ^ κ.aux_sym_308 D W * v ^ P.G j =
        (∏ l, z.x l) ^ D * (∏ i : Fin (s + r) with j.val ≤ i.val,
            z.b j f (i, i)) ^ (T - 2 * P.y j - 1)

def AuxNs2267 : Prop := prodDef_80 → AuxNs2951 → AuxNs4781 → ∀ (s r D W T θ e t g : ℕ)
  (φ : Type) [Fintype φ] [DecidableEq φ] (P : aux_sym_3711 s r φ) (𝓛 : AuxNs455 (Fin s) r),
  cardDef_60 D W T θ e t g P 𝓛 →
  (∀ k a, aux_sym_388 ((g + 2) ^ 4) a → aux_sym_388 ((g + 2) ^ 20) (aux_decl_9 P 𝓛 g k a)) →
  ∀ (R : Type) [CommRing R] (c : 𝓛.γ → R) (x : aux_sym_758 s r φ → R) (E : R),
    aux_sym_636 c x (aux_decl_360 P 𝓛 g) * E = 1 →
    let q := fun a : R => ∃ A : MvPolynomial (𝓛.γ ⊕ aux_sym_758 s r φ) ℤ,
      A.totalDegree ≤ (g + 2) ^ 20 ∧ a = E * aux_sym_636 c x A
    let q' := fun a : R => q a ∧ ∃ a', a * a' = 1 ∧ q a'
    let z := auxDef_7563 P 𝓛 D W T e t g c x E
    P.AuxNs220 z q' ∧ q' (eval z.x (aux_sym_343 fun i => subst c (𝓛.ρ i)))

def mvpolyDef_224 : Prop := prodDef_80 → ∀ (s r D W T θ e t g : ℕ) (φ : Type) [Fintype φ]
  [DecidableEq φ] (P : aux_sym_3711 s r φ) (𝓛 : AuxNs455 (Fin s) r), cardDef_60 D W T θ e t g P 𝓛 →
  (∀ k a, aux_sym_388 ((g + 2) ^ 4) a → aux_sym_388 ((g + 2) ^ 20) (aux_decl_9 P 𝓛 g k a)) →
  (∀ j f i, aux_sym_388 ((g + 2) ^ 20) (auxDef_11667 P 𝓛 g j f i)) →
  ∀ (R : Type) [CommRing R] (c : 𝓛.γ → R) (x : aux_sym_758 s r φ → R) (E : R),
    aux_sym_636 c x (aux_decl_360 P 𝓛 g) * E = 1 →
    let q := fun a : R => ∃ A : MvPolynomial (𝓛.γ ⊕ aux_sym_758 s r φ) ℤ,
      A.totalDegree ≤ (g + 2) ^ 20 ∧ a = E * aux_sym_636 c x A
    P.auxDef_273 (auxDef_7563 P 𝓛 D W T e t g c x E) q

def AuxNs5757 : Prop := prodDef_80 → ∀ (s r D W T θ e t g : ℕ) (φ : Type) [Fintype φ]
  [DecidableEq φ] (P : aux_sym_3711 s r φ) (𝓛 : AuxNs455 (Fin s) r), cardDef_60 D W T θ e t g P 𝓛 →
  ∀ (R : Type) [CommRing R] (c : 𝓛.γ → R) (x : aux_sym_758 s r φ → R) (E : R),
    aux_sym_636 c x (aux_decl_360 P 𝓛 g) * E = 1 → let z := auxDef_7563 P 𝓛 D W T e t g c x E
    ∀ (j : Option (Fin (s + 1))) f, z.β j f = E * aux_sym_636 c x (optionDef_74 P 𝓛 D W T e t g j f) ∧
      ∀ i, P.aux_sym_201 z j f i = E * aux_sym_636 c x (auxDef_11667 P 𝓛 g (j.getD 0) f i)

def auxDef_9449 : Prop := ∀ (s r : ℕ) (φ F : Type) [Field F] (P : aux_sym_3711 s r φ) (z : AuxNs117 s r φ F)
  (q : F → Prop), P.auxDef_273 z q → ∀ l, q (auxDef_6660 z l)

def AuxNs2105 : Prop := AuxNs2951 → AuxNs4781 → ∀ (s r D W T θ e t g : ℕ) (φ : Type)
  [Fintype φ] [DecidableEq φ] (P : aux_sym_3711 s r φ) (𝓛 : AuxNs455 (Fin s) r),
      cardDef_60 D W T θ e t g P 𝓛 →
  ∀ (F : Type) [Field F] (c : 𝓛.γ → F) (z : AuxNs117 s r φ F), P.AuxNs220 z (· ≠ 0) →
    eval z.x (aux_sym_343 fun i => subst c (𝓛.ρ i)) ≠ 0 → aux_sym_636 c (auxDef_6660 z) (aux_decl_360 P 𝓛 g) ≠ 0

def AuxNs1259 : Prop := prodDef_80 → AuxNs2951 → AuxNs4781 → AuxNs2105 →
    ∀ (s r D W T θ e t g : ℕ)
  (φ : Type) [Fintype φ] [DecidableEq φ] (P : aux_sym_3711 s r φ) (𝓛 : AuxNs455 (Fin s) r),
  cardDef_60 D W T θ e t g P 𝓛 →
  ∀ (F : Type) [Field F] (c : 𝓛.γ → F) (z : AuxNs117 s r φ F), P.AuxNs1035 z D W T e t →
      P.AuxNs220 z (· ≠ 0) →
    eval z.x (aux_sym_343 fun i => subst c (𝓛.ρ i)) ≠ 0 →
    let ev := aux_sym_636 c (auxDef_6660 z); let δ := ev (aux_decl_360 P 𝓛 g)
    ∀ (j : Fin (s + 1)) f,
      (∀ o, ev (auxDef_11667 P 𝓛 g j f (.inl (.inl (.inl o)))) / δ =
          P.aux_sym_201 z j f (.inl (.inl (.inl o)))) ∧
      (∀ l, ev (auxDef_11667 P 𝓛 g j f (.inl (.inl (.inr l)))) / δ =
          P.aux_sym_201 z j f (.inl (.inl (.inr l)))) ∧
      (∀ i, ev (auxDef_11667 P 𝓛 g j f (.inl (.inr (none, i)))) / δ =
          P.aux_sym_201 z j f (.inl (.inr (none, i)))) ∧
      (∀ o, ev (auxDef_11667 P 𝓛 g j f (.inr o)) / δ = P.aux_sym_201 z j f (.inr o)) ∧
      ∀ o, ev (optionDef_74 P 𝓛 D W T e t g o f) / δ = z.β o f

def AuxNs3847 : Prop := prodDef_80 → AuxNs2951 → AuxNs4781 → AuxNs2105 →
    ∀ (s r D W T θ e t g : ℕ)
  (φ : Type) [Fintype φ] [DecidableEq φ] (P : aux_sym_3711 s r φ) (𝓛 : AuxNs455 (Fin s) r),
  cardDef_60 D W T θ e t g P 𝓛 →
  ∀ (F : Type) [Field F] (c : 𝓛.γ → F) (z : AuxNs117 s r φ F), P.AuxNs1035 z D W T e t →
      P.AuxNs220 z (· ≠ 0) →
    eval z.x (aux_sym_343 fun i => subst c (𝓛.ρ i)) ≠ 0 →
    let ev := aux_sym_636 c (auxDef_6660 z); let δ := ev (aux_decl_360 P 𝓛 g)
    ∀ (j : Fin (s + 1)) f l i, ev (auxDef_11667 P 𝓛 g j f (.inl (.inr (some l, i)))) / δ =
      z.y j f (some l, i)

end aux_sym_5167.AuxNs1036

end

noncomputable section
namespace aux_sym_5167.AuxNs1036
open MvPolynomial aux_sym_5167.V aux_sym_5167.V.AuxNs391 aux_sym_5167.V.aux_sym_7037 AuxNs3991

theorem aux_lem_5984 (hcard : AuxNs1584) (hfb : mvpolyCardProdDef)
    (aux_sym_1520 : AuxNs2903) (hdb : AuxNs6830) (hln : AuxNs3127)
    (aux_sym_7077 : auxDef_2732) (hgn : AuxNs3520) (aux_sym_9763 : AuxNs5220) (h_step_42796 : auxDef_13778)
    (hfe : prodDef_80) (hfr : AuxNs2951) (h_step_48618 : AuxNs4781) (aux_sym_8919 : AuxNs649)
    (hul : AuxNs2900) (huf : AuxNs3736) (h_step_2567 : AuxNs4830)
    (h_step_22072 : AuxNs2267) (h_step_12282 : mvpolyDef_224) (h_step_51652 : AuxNs5757) (hfp : auxDef_9449)
    (hfd : AuxNs2105) (hfl : AuxNs1259) (hfc : AuxNs3847) : auxDef_4100 := by
  intro hL s r D W T θ e t g φ _ P 𝓛 hN hS hg
  classical
  have h_step_10179 : cardDef_60 D W T θ e t g P 𝓛 := ⟨hN, hS, hg⟩
  obtain ⟨hD, h_step_43002⟩ := hdb hL hfb aux_sym_1520 s r D W T θ e t g φ P 𝓛 h_step_10179
  obtain ⟨-, -, hu, aux_sym_6589, h_step_35581, h_step_3470, hloc, hinv, aux_sym_9899⟩ := hln hL s r D W T θ e t g φ P 𝓛 h_step_10179
  obtain ⟨h_step_1308, h_step_9445⟩ := h_step_42796 s r D W T θ e t g φ P 𝓛 h_step_43002 hu aux_sym_6589 h_step_35581 h_step_3470 hloc hinv aux_sym_9899
    (aux_sym_7077 hL s r D W T θ e t g φ P 𝓛 h_step_10179) (hgn hL s r D W T θ e t g φ P 𝓛 h_step_10179)
  refine ⟨aux_sym_758 s r φ, inferInstance, aux_decl_189 P 𝓛 D W T e t g, hcard s r φ,
    ⟨hD, fun j f i => h_step_1308 _ _ _, fun j f => h_step_9445 _ _, aux_sym_9763 hL s r D W T θ e t g φ P 𝓛 h_step_10179⟩,
    ?_, ?_⟩
  · intro R _ c x E hE q q'
    have hl := hul hfe s r D W T θ e t g φ P 𝓛 h_step_10179 R c x E hE
    have hf := huf hfe hfr s r D W T θ e t g φ P 𝓛 h_step_10179 R c x E hE
    have h_step_22169 := h_step_2567 hfe s r D W T θ e t g φ P 𝓛 h_step_10179 R c x E hE
    have hu' := h_step_22072 hfe hfr h_step_48618 s r D W T θ e t g φ P 𝓛 h_step_10179 h_step_43002 R c x E hE
    refine ⟨auxDef_7563 P 𝓛 D W T e t g c x E,
      ⟨hl.1, fun f => ⟨(hl.2 f).1, (hl.2 f).2, fun j => ⟨(hf f j).1, (hf f j).2.1, (hf f j).2.2,
        h_step_22169 f j⟩⟩⟩, hu'.1, hu'.2,
      h_step_12282 hfe s r D W T θ e t g φ P 𝓛 h_step_10179 h_step_43002 h_step_1308 R c x E hE,
      h_step_51652 hfe s r D W T θ e t g φ P 𝓛 h_step_10179 R c x E hE,
      aux_sym_8919 s r φ R 𝓛 c x _ (fun _ => rfl) (fun _ _ => rfl)⟩
  · intro F _ c z q hF hU aux_sym_5952 hE
    have hδ := hfd hfr h_step_48618 s r D W T θ e t g φ P 𝓛 h_step_10179 F c z hU aux_sym_5952
    have h_step_28353 := hfl hfe hfr h_step_48618 hfd s r D W T θ e t g φ P 𝓛 h_step_10179 F c z hF hU aux_sym_5952
    have hcol := hfc hfe hfr h_step_48618 hfd s r D W T θ e t g φ P 𝓛 h_step_10179 F c z hF hU aux_sym_5952
    refine ⟨auxDef_6660 z, hfp s r φ F P z q hE, hδ, fun j f => ⟨(h_step_28353 (j.getD 0) f).2.2.2.2 j, ?_⟩,
      fun i => (aux_sym_8919 s r φ F 𝓛 c (auxDef_6660 z) z (fun l => ?_) (fun l k => ?_) i).symm⟩
    · rintro (((o | l) | ⟨_ | l, i⟩) | o)
      · exact (h_step_28353 (j.getD 0) f).1 o
      · exact (h_step_28353 (j.getD 0) f).2.1 l
      · exact (h_step_28353 (j.getD 0) f).2.2.1 i
      · exact hcol (j.getD 0) f l i
      · exact (h_step_28353 (j.getD 0) f).2.2.2.1 o
    · simp [aux_sym_271, auxDef_6660, aux_sym_636]
    · simp [aux_sym_7892, auxDef_6660, aux_sym_636]

end aux_sym_5167.AuxNs1036

end
