import Proofs.WittVector.WittNumberFieldPlaceDefs3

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
  (∏ l, aux_sym_271 l) ^ D * (∏ i : Fin (s + r) with j.val ≤ i.val, aux_sym_10066 j f (i, i)) ^ (T - 2 * P.y j - 1)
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
    (fun l => fr (aux_sym_227 (auxDef_620 l) 1 + aux_sym_227 (auxDef_10874 κ.real) (-κ.e l).toNat) (auxDef_10921 P 𝓛 f l)))
    (fun q => q.1.elim (fr 0 (aux_sym_931 P j f q.2)) fun l => fr (sumDef_190 P j f) (matrixProdDef_4 P 𝓛 j f l q.2)))
    fun o => o.elim (fr 0 (size κ.real)) fun q => fr 0 (aux_sym_10066 j f q)

def optionDef_74 (o : Option (Fin (s + 1))) (f : φ) : Poly 𝓛.γ s r φ :=
  o.elim (aux_decl_9 P 𝓛 g 0 (auxDef_3256 P 𝓛 e t f)) fun j =>
    aux_decl_9 P 𝓛 g (auxDef_1022 P D W j f) (prodDef_51 P 𝓛 D T j f)

open Classical in
def mvpolyDef_61 (i : Fin r × Option (Fin s)) : Poly 𝓛.γ s r φ :=
  i.2.elim (rename (Sum.map id Sum.inl) (𝓛.ρ i.1)) fun a =>
    ∑ l, rename (Sum.map id Sum.inl) (pderiv (.inr l) (𝓛.ρ i.1)) * (aux_sym_271 l * aux_sym_7892 l a)

def aux_decl_189 : AuxNs5089 𝓛.γ (aux_sym_758 s r φ) (aux_sym_264 s r) φ (Option (Fin (s + 1))) (Fin r × Option (Fin s)) :=
  ⟨aux_decl_360 P 𝓛 g, fun o f => auxDef_11667 P 𝓛 g (o.getD 0) f, fun o f => optionDef_74 P 𝓛 D W T e t g o f,
    mvpolyDef_61 𝓛⟩

def auxDef_7563 {R : Type} [CommRing R] (c : 𝓛.γ → R) (x : aux_sym_758 s r φ → R) (E : R) : AuxNs117 s r φ R :=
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
