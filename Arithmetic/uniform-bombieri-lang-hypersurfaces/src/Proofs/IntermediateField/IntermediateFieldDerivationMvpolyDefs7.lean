import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly45
set_option autoImplicit false

namespace AuxNs5267.aux_sym_2504
open IntermediateField Filter aux_sym_10583 Submodule
noncomputable section
section
variable {k K L σ : Type} [Field k] [Field K] [Field L] [Algebra k L] [Fintype σ] [DecidableEq σ]
structure aux_sym_2504 (z : σ → L) (D : σ → Derivation k L L) : Prop where
  dual : ∀ a b, D a (z b) = if a = b then 1 else 0
  ind : AlgebraicIndependent k z
  fin : FiniteDimensional (adjoin k (Set.range z)) L
  sep : Algebra.IsSeparable (adjoin k (Set.range z)) L
def aux_sym_211 (D : σ → Derivation k L L) (h : σ → L) : L := (Matrix.of fun a b => D a (h b)).det
def traceRingHomDef (α : K →+* L) (g : L) : K := letI := α.toAlgebra; Algebra.trace K L g
structure AuxNs720 (p : ℕ) (z : σ → L) (C : L →+ L) : Prop where
  gen : ∀ g, ∃ h : (σ → Fin p) → L, g = ∑ α, h α ^ p * ∏ i, z i ^ (α i).1
  lin : ∀ a b, C (a ^ p * b) = a * C b
  mon : ∀ α : σ → Fin p, C (∏ i, z i ^ (α i).1) = if ∀ i, (α i).1 + 1 = p then 1 else 0
end
def auxDef_5044 (P : ∀ (_ : ℕ) (k L σ : Type) [Field k] [Field L] [Algebra k L] [Fintype σ] [DecidableEq σ], (σ → L) → (σ → Derivation k L L) → Prop) :
    Prop := ∀ (p : ℕ) (k L σ : Type) [Field k] [Field L] [Algebra k L] [Fintype σ] [DecidableEq σ] [CharP k p] [PerfectField k] z D,
  p.Prime → aux_sym_2504 z D → P p k L σ z D
def auxDef_9778 : Prop := auxDef_5044 fun p _ _ _ _ _ _ _ _ z _ => ∃ C, AuxNs720 p z C
def auxDef_7244 : Prop := auxDef_5044 fun p _ _ _ _ _ _ _ _ z D => ∀ C h, AuxNs720 p z C → aux_sym_211 D h ≠ 0 → ∃ C', AuxNs720 p h C' ∧ ∀ g, C (g * aux_sym_211 D h) = C' g * aux_sym_211 D h
def auxDef_9143 : Prop := ∀ (p : ℕ) (K L σ : Type) [Field K] [Field L] [Fintype σ] [DecidableEq σ] [CharP K p] (α : K →+* L) (z : σ → K) C C',
  p.Prime → AuxNs720 p z C → AuxNs720 p (α ∘ z) C' → (∀ a, C' (α a) = α (C a)) ∧ ∀ g, traceRingHomDef α (C' g) = C (traceRingHomDef α g)

structure AuxStruct196 where (q κ M δ c d D : ℕ)
structure aux_sym_2788 (ν : AuxStruct196) (Ω Y R : Type) [Field Ω] [Field R] [Algebra Ω R] where
  t : Fin ν.q → Ω
  y : Fin ν.κ → Y
  x : Fin (ν.M + 1) → R
  m : Fin ν.D → R
  φ : R →ₐ[Ω] R
  lam : R
  τ : R →ₗ[Ω] R
namespace aux_sym_2788
variable {ν : AuxStruct196} {Ω Y R : Type} [Field Ω] [Field Y] [Field R] [Algebra Ω R] [Algebra Ω Y] [Algebra Y R] (S : aux_sym_2788 ν Ω Y R)
def V : Submodule Ω R := span Ω (Set.range S.x)
def P : Submodule Ω R := span Ω (insert 1 (Set.range (algebraMap Y R ∘ S.y)))
def aux_sym_8538 : Submodule Ω R := span Ω (Set.range fun i => S.lam * S.φ (S.x i))
def z : Fin ν.q ⊕ Fin ν.κ → R := algebraMap Y R ∘ Sum.elim (algebraMap Ω Y ∘ S.t) S.y
def T (a : ℕ) : R →ₗ[Ω] R := S.τ ∘ₗ LinearMap.mulLeft Ω (S.lam⁻¹ ^ a)
def E : ℕ → ℕ → Submodule Ω R
  | 0, a => S.V ^ (a - (ν.κ + 1))
  | n + 1, a => S.V ^ (a - (ν.κ + 1)) ⊔ (E n (a * ν.δ)).map (S.T a)
structure AuxNs149 (k : Type) [Field k] [Algebra k Ω] [Algebra k Y] [Algebra k R] : Prop where
  tow : IsScalarTower Ω Y R ∧ IsScalarTower k Ω Y ∧ IsScalarTower k Y R
  two : 2 ≤ ν.δ
  fr : (∃ D, aux_sym_2504 (k := k) S.t D) ∧ (∃ D, aux_sym_2504 (k := k) (Sum.elim (algebraMap Ω Y ∘ S.t) S.y) D) ∧
    ∃ D, aux_sym_2504 (k := k) S.z D ∧ aux_sym_211 D (S.φ ∘ S.z) ≠ 0 ∧ ∀ g, S.τ g = traceRingHomDef (S.φ : R →+* R) (g / aux_sym_211 D (S.φ ∘ S.z))
  lin : insert 1 (Set.range (algebraMap Y R ∘ S.y)) ⊆ span k (Set.range S.x)
  top : adjoin Ω (Set.range S.y) = ⊤
  bas : LinearIndependent Y S.m ∧ span Y (Set.range S.m) = ⊤ ∧ ∀ l, S.m l ∈ S.V ^ ν.d
  int : S.V ^ (ν.c + 1) ≤ S.P * S.V ^ ν.c ∧ ∀ j ≤ ν.c, ∀ g ∈ S.V ^ j, algebraMap Y R (Algebra.trace Y R g) ∈ S.P ^ j
  aux_sym_5331 : S.lam ≠ 0 ∧ S.τ ≠ 0 ∧ S.aux_sym_8538 ≤ S.V ^ ν.δ ∧ S.V ^ (ν.c + ν.δ) ≤ S.aux_sym_8538 * S.V ^ ν.c
structure aux_sym_142 (a n e : ℕ) : Prop where
  le : ν.κ + 1 ≤ a
  aux_sym_472 : ∀ j ≤ ν.c, (S.V ^ ((a + j) * ν.δ - a) * S.E n a).map (S.T (a + j)) ≤ S.V ^ j * S.E n a
  del : ∃ Δ ∈ S.V ^ e, Δ ≠ 0 ∧ ∀ g ∈ S.E n a, Δ * g ∈ S.V ^ (e + a - (ν.κ + 1))
variable {L : Type} [Field L] [Algebra Ω L] {m : ℕ} (ι : Fin m → R →ₐ[Ω] L)
def Z : Fin ν.q ⊕ Fin m × Fin ν.κ → L := Sum.elim (algebraMap Ω L ∘ S.t) fun i => ι i.1 (algebraMap Y R (S.y i.2))
variable (k : Type) [Field k] [Algebra k L]
def G {l : ℕ} (X : Fin l → R) (j j' : ℕ) : Submodule k L :=
  span k (insert 1 (Set.range (algebraMap Ω L ∘ S.t))) ^ j * ∏ i, span k (Set.range (ι i ∘ X)) ^ j'
end aux_sym_2788
def auxDef_2564 (ν : AuxStruct196) (k : Type) [Field k] (P : ∀ {Ω Y R : Type} [Field Ω] [Field Y] [Field R] [Algebra Ω R] [Algebra Ω Y] [Algebra Y R]
    [Algebra k Ω], aux_sym_2788 ν Ω Y R → Prop) : Prop := ∀ (Ω Y R : Type) [Field Ω] [Field Y] [Field R] [Algebra Ω R] [Algebra Ω Y] [Algebra Y R]
  [Algebra k Ω] [Algebra k Y] [Algebra k R] (S : aux_sym_2788 ν Ω Y R), S.AuxNs149 k → P S
def auxDef_5734 : Prop := ∀ ν, auxDef_2564 ν ℚ fun S => ∃ a n e, S.aux_sym_142 a n e ∧ S.aux_sym_142 (a + 1) n e ∧ S.E n (a + 1) = S.V * S.E n a
def AuxNs243 {ν : AuxStruct196} {Ω Y R : Type} [Field Ω] [Field Y] [Field R] [Algebra Ω R] [Algebra Ω Y] [Algebra Y R] (S : aux_sym_2788 ν Ω Y R) (p a n : ℕ) :
    Prop := ∀ C, AuxNs720 p S.z C → (∀ g ∈ S.V ^ (a * p - (ν.κ + 1)), C g ∈ S.E n a) ∧ ∀ h ∈ S.E n a,
  ∃ g ∈ S.V ^ (a * p - (ν.κ + 1)), ∀ c : Ω, C (c • g) = C (c • ∏ i, algebraMap Y R (S.y i) ^ (p - 1)) * h
def auxDef_4220 : Prop := ∀ ν a n e, ∀ᶠ p in atTop, p.Prime → ∀ (k : Type) [Field k] [CharP k p] [PerfectField k],
  auxDef_2564 ν k fun S => S.aux_sym_142 a n e → AuxNs243 S p a n
def auxDef_4329 : Prop := ∀ ν (p a n : ℕ), p.Prime → ∀ (k : Type) [Field k] [CharP k p] [PerfectField k], auxDef_2564 ν k fun {Ω _ R _ _ _ _ _ _ _} S =>
  AuxNs243 S p a n → ∀ (L : Type) [Field L] [Algebra Ω L] [Algebra k L] [IsScalarTower k Ω L] m (ι : Fin m → R →ₐ[Ω] L) l (X : Fin l → R)
    (s c j r : ℕ) C, AuxNs720 p (S.Z ι) C → span Ω (Set.range X) * S.V ^ c = S.V ^ (s + c) → p = s * j + r → c + ν.κ + 1 ≤ a * r →
      span Ω (C '' (S.G ι k X (ν.q * s) a ^ j * S.G ι k S.x (ν.q * r) (a * r - (ν.κ + 1)) :)) = ∏ i, (S.E n a).map (ι i).toLinearMap

section
variable {K K' : Type} [Field K] [Field K'] (W : ValuationSubring K) (W' : ValuationSubring K')
def aux_sym_5292 : Type := IsLocalRing.ResidueField W
instance : Field (aux_sym_5292 W) := inferInstanceAs (Field (IsLocalRing.ResidueField W))
open Classical in
def aux_sym_4713 (a : K) : aux_sym_5292 W := if h : a ∈ W then IsLocalRing.residue W ⟨a, h⟩ else 0
def aux_sym_1872 (α : K →+* K') (β : aux_sym_5292 W →+* aux_sym_5292 W') : Prop := W'.comap α = W ∧ ∀ a, β (aux_sym_4713 W a) = aux_sym_4713 W' (α a)
class aux_sym_9773 [Algebra K K'] where
  β : aux_sym_5292 W →+* aux_sym_5292 W'
  aux_sym_2756 : aux_sym_1872 W W' (algebraMap K K') β
instance [Algebra K K'] [o : aux_sym_9773 W W'] : Algebra (aux_sym_5292 W) (aux_sym_5292 W') := o.β.toAlgebra
def aux_sym_2528 [Algebra K K'] [aux_sym_9773 W W'] (U : Submodule K K') : Submodule (aux_sym_5292 W) (aux_sym_5292 W') := span _ (aux_sym_4713 W' '' U)
variable (K) in
class aux_sym_7723 : Prop extends CharZero K where
  fg : (⊤ : IntermediateField ℚ K).FG
  reg : ∀ a : K, IsAlgebraic ℚ a → a ∈ (⊥ : IntermediateField ℚ K)
end
def aux_sym_8188 : Filter ℕ := atTop ⊓ principal {p | p.Prime}
abbrev aux_sym_7879 := ∀ (K : Type) [Field K], ℕ → ValuationSubring K
structure aux_sym_22 (W : aux_sym_7879) : Prop where
  aux_sym_6144 : ∀ᶠ p in aux_sym_8188, (W ℚ p).valuation p < 1
  mem : ∀ (K : Type) [Field K] [aux_sym_7723 K] (a : K), ∀ᶠ p in aux_sym_8188, a ∈ W K p
  map : ∀ (K K' : Type) [Field K] [Field K'] [aux_sym_7723 K] [aux_sym_7723 K'] (α : K →+* K'), ∀ᶠ p in aux_sym_8188, (W K' p).comap α = W K p
  ind : ∀ (K K' ι : Type) [Field K] [Field K'] [aux_sym_7723 K] [aux_sym_7723 K'] [Algebra K K'] [Finite ι] (g : ι → K'), LinearIndependent K g →
    ∀ᶠ p in aux_sym_8188, ∀ [aux_sym_9773 (W K p) (W K' p)], LinearIndependent (aux_sym_5292 (W K p)) (aux_sym_4713 (W K' p) ∘ g)
  aux_sym_5818 : ∀ (K ι : Type) [Field K] [aux_sym_7723 K] [Finite ι] (z : ι → K), AlgebraicIndependent ℚ z →
    ∀ᶠ p in aux_sym_8188, ∀ [aux_sym_9773 (W ℚ p) (W K p)], AlgebraicIndependent (aux_sym_5292 (W ℚ p)) (aux_sym_4713 (W K p) ∘ z)
def auxDef_229 : Prop := ∃ W, aux_sym_22 W
def auxDef_13107 (P : ∀ (_ : aux_sym_7879) (K K' : Type) [Field K] [Field K'] [aux_sym_7723 K] [aux_sym_7723 K'] [Algebra K K'], Prop) : Prop :=
  ∀ W, aux_sym_22 W → ∀ (K K' : Type) [Field K] [Field K'] [aux_sym_7723 K] [aux_sym_7723 K'] [Algebra K K'], P W K K'
def auxDef_10206 : Prop := auxDef_13107 fun W K K' _ _ _ _ _ => (∀ᶠ p in aux_sym_8188, Nonempty (aux_sym_9773 (W K p) (W K' p)) ∧ CharP (aux_sym_5292 (W K p)) p ∧ PerfectField (aux_sym_5292 (W ℚ p))) ∧
  (∀ p [aux_sym_9773 (W K p) (W K' p)] U a, a ∈ aux_sym_2528 (W K p) (W K' p) U ↔ ∃ g ∈ U, g ∈ W K' p ∧ aux_sym_4713 _ g = a) ∧
  (∀ s : Set K', s.Finite → ∀ᶠ p in aux_sym_8188, ∀ [aux_sym_9773 (W K p) (W K' p)], aux_sym_2528 (W K p) (W K' p) (span K s) = span _ (aux_sym_4713 _ '' s) ∧
    (adjoin K s = ⊤ → adjoin (aux_sym_5292 (W K p)) (aux_sym_4713 (W K' p) '' s) = ⊤)) ∧
  ∀ U U' : Submodule K K', U.FG → U'.FG → (∀ᶠ p in aux_sym_8188, ∀ [aux_sym_9773 (W K p) (W K' p)], aux_sym_2528 (W K p) (W K' p) (U * U') = aux_sym_2528 _ _ U * aux_sym_2528 _ _ U' ∧
    aux_sym_2528 (W K p) (W K' p) (U ⊔ U') = aux_sym_2528 _ _ U ⊔ aux_sym_2528 _ _ U' ∧ (aux_sym_2528 (W K p) (W K' p) U ≤ aux_sym_2528 _ _ U' → U ≤ U')) ∧
    ∀ T : K' →ₗ[K] K', ∀ᶠ p in aux_sym_8188, ∀ g ∈ U, g ∈ W K' p → T g ∈ W K' p ∧
      (aux_sym_4713 (W K' p) (T g) = 0 → ∃ g' ∈ U, T g' = 0 ∧ aux_sym_4713 (W K' p) g' = aux_sym_4713 _ g)
def traceFinrankEventuallyDef : Prop := auxDef_13107 fun W K K' _ _ _ _ _ => (FiniteDimensional K K' → ∀ᶠ p in aux_sym_8188, ∀ [aux_sym_9773 (W K p) (W K' p)],
    Module.finrank (aux_sym_5292 (W K p)) (aux_sym_5292 (W K' p)) = Module.finrank K K' ∧ ∀ a ∈ W K' p, Algebra.trace K K' a ∈ W K p ∧
      Algebra.trace (aux_sym_5292 (W K p)) _ (aux_sym_4713 (W K' p) a) = aux_sym_4713 _ (Algebra.trace K K' a)) ∧
  ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (z : σ → K) D, aux_sym_2504 (k := ℚ) z D → ∀ᶠ p in aux_sym_8188, ∀ [aux_sym_9773 (W ℚ p) (W K p)],
    ∃ D', aux_sym_2504 (k := aux_sym_5292 (W ℚ p)) (aux_sym_4713 (W K p) ∘ z) D' ∧ ∀ i, ∀ a ∈ W K p, D i a ∈ W K p ∧ D' i (aux_sym_4713 _ a) = aux_sym_4713 _ (D i a)
def auxDef_11956 : Prop := ∀ W, aux_sym_22 W → ∀ ν a n e (Ω Y R : Type) [Field Ω] [Field Y] [Field R] [aux_sym_7723 Ω] [aux_sym_7723 Y] [aux_sym_7723 R] [Algebra Ω R] [Algebra Ω Y]
  [Algebra Y R] (S : aux_sym_2788 ν Ω Y R), S.AuxNs149 ℚ → S.aux_sym_142 a n e → ∀ᶠ p in aux_sym_8188, ∀ [aux_sym_9773 (W Ω p) (W R p)] [aux_sym_9773 (W Ω p) (W Y p)] [aux_sym_9773 (W Y p) (W R p)]
    [aux_sym_9773 (W ℚ p) (W Ω p)] [aux_sym_9773 (W ℚ p) (W Y p)] [aux_sym_9773 (W ℚ p) (W R p)], ∃ S' : aux_sym_2788 ν (aux_sym_5292 (W Ω p)) (aux_sym_5292 (W Y p)) (aux_sym_5292 (W R p)),
      S'.AuxNs149 (aux_sym_5292 (W ℚ p)) ∧ S'.aux_sym_142 a n e ∧ S'.t = aux_sym_4713 _ ∘ S.t ∧ S'.y = aux_sym_4713 _ ∘ S.y ∧ S'.x = aux_sym_4713 _ ∘ S.x ∧ S'.E n a = aux_sym_2528 _ _ (S.E n a)

section
variable {L σ : Type} [Field L] [aux_sym_7723 L] [Fintype σ] [DecidableEq σ]
def aux_sym_8606 (W : aux_sym_7879) (z : σ → L) (s : ℕ) (G : Submodule ℚ L) (I : Finset ℕ) (H : ℕ → Submodule ℚ L) (U : Set L) : Prop :=
  ∀ᶠ p in aux_sym_8188, ∀ [aux_sym_9773 (W ℚ p) (W L p)] C, AuxNs720 p (aux_sym_4713 (W L p) ∘ z) C → ∀ j, ∀ r ∈ I, p = s * j + r →
    ∀ g ∈ aux_sym_2528 (W ℚ p) (W L p) G ^ j * aux_sym_2528 _ _ (H r), C g ∈ aux_sym_4713 (W L p) '' U
def aux_sym_4569 {L σ : Type} [Field L] [CharZero L] (O : ValuationSubring L) (u : σ → L) (i : σ) : Prop := Over ℚ O ∧ O.valuation (u i) < 1 ∧
  ∀ P : MvPolynomial {j // j ≠ i} ℚ, P ≠ 0 → O.valuation (MvPolynomial.aeval (fun j => u j.1) P) = 1
end
def auxDef_10322 (P : ∀ {L σ : Type} [Field L] [aux_sym_7723 L] [Fintype σ] [DecidableEq σ], (σ → L) → ℕ → Submodule ℚ L → Finset ℕ → (ℕ → Submodule ℚ L) →
    (Set L → Prop) → Prop) : Prop := ∀ W, aux_sym_22 W → ∀ (L σ : Type) [Field L] [aux_sym_7723 L] [Fintype σ] [DecidableEq σ] (z : σ → L) D s G I H,
  aux_sym_2504 (k := ℚ) z D → 0 < s → G.FG → (∀ r, (H r).FG) → P z s G I H (aux_sym_8606 W z s G I H)
def auxDef_7877 : Prop := auxDef_10322 fun {L _ _ _ _ _} _ _ _ _ _ AuxStruct77 => ∃ M : Submodule ℚ L, M.FG ∧ AuxStruct77 M
def auxDef_663 : Prop := auxDef_10322 fun {L _ _ _ _ _} z s G I H AuxStruct77 => ∀ (M : Submodule ℚ L) O u i D (w : L), M.FG → AuxStruct77 M → aux_sym_2504 (k := ℚ) u D → aux_sym_4569 O u i →
  w ≠ 0 → (∀ g ∈ G, O.valuation g < O.valuation w) ∨ ((∀ g ∈ G, O.valuation g ≤ O.valuation w) ∧ ∀ r ∈ I, ∀ η ∈ H r,
    O.valuation (η * aux_sym_211 D z * u i) ^ s < O.valuation w ^ r) → ∀ g ∈ M, O.valuation (g * aux_sym_211 D z * u i) ^ s < O.valuation w ∨
      ∃ M' < M, AuxStruct77 M'
def AuxNs4361 : Prop := auxDef_10322 fun {L _ _ _ _ _} _ _ _ _ _ AuxStruct77 => ∀ (M : Submodule ℚ L) (Ω : Type) [Field Ω] [aux_sym_7723 Ω] [Algebra Ω L] (U : Submodule Ω L),
  M.FG → U.FG → AuxStruct77 M → AuxStruct77 U → AuxStruct77 (M ∩ U)
def AuxNs251 : Prop := ∀ (L σ : Type) [Field L] [CharZero L] [Fintype σ] [DecidableEq σ] O (u z : σ → L) i D, aux_sym_2504 (k := ℚ) u D → aux_sym_4569 O u i →
  O.valuation (aux_sym_211 D z * u i) ≤ ∏ j, O.valuation (z j) ∧ ((∀ j, z j ∈ O) → O.valuation (aux_sym_211 D z * u i) < 1)
def algHomProdDef_2 : Prop := ∀ ν a n e (Ω Y R : Type) [Field Ω] [Field Y] [Field R] [aux_sym_7723 Ω] [aux_sym_7723 Y] [aux_sym_7723 R] [Algebra Ω R] [Algebra Ω Y] [Algebra Y R]
  (S : aux_sym_2788 ν Ω Y R), S.AuxNs149 ℚ → S.aux_sym_142 a n e → ∀ (L : Type) [Field L] [aux_sym_7723 L] [Algebra Ω L] m (ι : Fin m → R →ₐ[Ω] L) l (X : Fin l → R) (s c l' : ℕ)
  (b : Fin l' → Ω), (∃ D, aux_sym_2504 (k := ℚ) (S.Z ι) D) → 0 < s → span Ω (Set.range X) * S.V ^ c = S.V ^ (s + c) → Set.range S.t ⊆ Set.range b →
  (∀ O : ValuationSubring R, Over ℚ O → (∀ j, algebraMap Ω R (b j) ∈ O) → aux_sym_9734 O S.x ^ s ≤ aux_sym_9734 O X) →
  ∃ M : Set L, span Ω M = ∏ i, (S.E n a).map (ι i).toLinearMap ∧ ∀ g ∈ M, ∀ O u i D, aux_sym_2504 (k := ℚ) u D → aux_sym_4569 O u i →
    O.valuation (g * aux_sym_211 D (S.Z ι) * u i) ^ s < max 1 (aux_sym_9734 O (algebraMap Ω L ∘ b)) ^ ((ν.q + 1) * s) * ∏ j, aux_sym_9734 O (ι j ∘ X) ^ a
def auxDef_5524 : Prop := auxDef_9778 → auxDef_4220 → auxDef_4329 → auxDef_229 → auxDef_10206 → traceFinrankEventuallyDef → auxDef_11956 → auxDef_7877 → auxDef_663 → AuxNs4361 → AuxNs251 → algHomProdDef_2
def auxDef_8442 : Prop := auxDef_5734 → algHomProdDef_2 → matrixDetAlgHomDef_5

end
end AuxNs5267.aux_sym_2504
