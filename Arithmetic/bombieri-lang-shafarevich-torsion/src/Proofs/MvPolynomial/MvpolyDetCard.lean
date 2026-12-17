import Proofs.MvPolynomial.MvpolyMatrixDet51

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
    (∀ (j : Fin (s + 1)) (f : φ) (q : Fin (s + r) × Fin (s + r)), aux_sym_388 ((g + 2) ^ 4) (aux_sym_10066 (γ := 𝓛.γ) j f q)) ∧
    (∀ j f i, aux_sym_388 ((g + 2) ^ 4) (aux_sym_931 (γ := 𝓛.γ) P j f i)) ∧
    (∀ f l, aux_sym_388 ((g + 2) ^ 4) (auxDef_7043 P 𝓛 f l)) ∧
    (∀ f l, aux_sym_388 ((g + 2) ^ 4) (auxDef_10921 P 𝓛 f l)) ∧ ∀ f, aux_sym_388 ((g + 2) ^ 4) (auxDef_3256 P 𝓛 e t f)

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
    (∀ (j : Fin (s + 1)) (f : φ) (q : Fin (s + r) × Fin (s + r)), aux_sym_388 ((g + 2) ^ 4) (aux_sym_10066 (γ := 𝓛.γ) j f q)) →
    (∀ j f i, aux_sym_388 ((g + 2) ^ 4) (aux_sym_931 (γ := 𝓛.γ) P j f i)) →
    (∀ f l, aux_sym_388 ((g + 2) ^ 4) (auxDef_7043 P 𝓛 f l)) →
    (∀ f l, aux_sym_388 ((g + 2) ^ 4) (auxDef_10921 P 𝓛 f l)) → (∀ f, aux_sym_388 ((g + 2) ^ 4) (auxDef_3256 P 𝓛 e t f)) →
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
  [Fintype φ] [DecidableEq φ] (P : aux_sym_3711 s r φ) (𝓛 : AuxNs455 (Fin s) r), cardDef_60 D W T θ e t g P 𝓛 →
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
        (∏ l, z.x l) ^ D * (∏ i : Fin (s + r) with j.val ≤ i.val, z.b j f (i, i)) ^ (T - 2 * P.y j - 1)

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
  [Fintype φ] [DecidableEq φ] (P : aux_sym_3711 s r φ) (𝓛 : AuxNs455 (Fin s) r), cardDef_60 D W T θ e t g P 𝓛 →
  ∀ (F : Type) [Field F] (c : 𝓛.γ → F) (z : AuxNs117 s r φ F), P.AuxNs220 z (· ≠ 0) →
    eval z.x (aux_sym_343 fun i => subst c (𝓛.ρ i)) ≠ 0 → aux_sym_636 c (auxDef_6660 z) (aux_decl_360 P 𝓛 g) ≠ 0

def AuxNs1259 : Prop := prodDef_80 → AuxNs2951 → AuxNs4781 → AuxNs2105 → ∀ (s r D W T θ e t g : ℕ)
  (φ : Type) [Fintype φ] [DecidableEq φ] (P : aux_sym_3711 s r φ) (𝓛 : AuxNs455 (Fin s) r),
  cardDef_60 D W T θ e t g P 𝓛 →
  ∀ (F : Type) [Field F] (c : 𝓛.γ → F) (z : AuxNs117 s r φ F), P.AuxNs1035 z D W T e t → P.AuxNs220 z (· ≠ 0) →
    eval z.x (aux_sym_343 fun i => subst c (𝓛.ρ i)) ≠ 0 →
    let ev := aux_sym_636 c (auxDef_6660 z); let δ := ev (aux_decl_360 P 𝓛 g)
    ∀ (j : Fin (s + 1)) f,
      (∀ o, ev (auxDef_11667 P 𝓛 g j f (.inl (.inl (.inl o)))) / δ = P.aux_sym_201 z j f (.inl (.inl (.inl o)))) ∧
      (∀ l, ev (auxDef_11667 P 𝓛 g j f (.inl (.inl (.inr l)))) / δ = P.aux_sym_201 z j f (.inl (.inl (.inr l)))) ∧
      (∀ i, ev (auxDef_11667 P 𝓛 g j f (.inl (.inr (none, i)))) / δ = P.aux_sym_201 z j f (.inl (.inr (none, i)))) ∧
      (∀ o, ev (auxDef_11667 P 𝓛 g j f (.inr o)) / δ = P.aux_sym_201 z j f (.inr o)) ∧
      ∀ o, ev (optionDef_74 P 𝓛 D W T e t g o f) / δ = z.β o f

def AuxNs3847 : Prop := prodDef_80 → AuxNs2951 → AuxNs4781 → AuxNs2105 → ∀ (s r D W T θ e t g : ℕ)
  (φ : Type) [Fintype φ] [DecidableEq φ] (P : aux_sym_3711 s r φ) (𝓛 : AuxNs455 (Fin s) r),
  cardDef_60 D W T θ e t g P 𝓛 →
  ∀ (F : Type) [Field F] (c : 𝓛.γ → F) (z : AuxNs117 s r φ F), P.AuxNs1035 z D W T e t → P.AuxNs220 z (· ≠ 0) →
    eval z.x (aux_sym_343 fun i => subst c (𝓛.ρ i)) ≠ 0 →
    let ev := aux_sym_636 c (auxDef_6660 z); let δ := ev (aux_decl_360 P 𝓛 g)
    ∀ (j : Fin (s + 1)) f l i, ev (auxDef_11667 P 𝓛 g j f (.inl (.inr (some l, i)))) / δ =
      z.y j f (some l, i)

end aux_sym_5167.AuxNs1036
