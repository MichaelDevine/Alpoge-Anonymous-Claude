module

public import Proofs.NumberField.NumberFieldMvpolyPoly39

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs6656.AuxNs5803

open MvPolynomial aux_sym_5167.V.aux_sym_7037 Fintype

variable {ι α β γ : Type} [Fintype α] [Fintype β]

def aux_sym_2772 {K L : Type} [Field K] [Field L] [Algebra K L] (T : L) (w : ι → K) : Option ι → L :=
  fun o => o.elim T fun i => algebraMap K L (w i)

def aux_sym_4531 {m : ℕ} (ℓ : Fin m → β × α × α → ℤ) (ρ : ℕ) (θ : α → ι) (u : β → ι) {S : Type} [CommRing S]
    (x : Option ι → S) : Fin m → S :=
  fun j => ∑ q, (ℓ j q : S) * aux_sym_3969 ρ θ u x q

structure Cone {K L : Type} [Field K] [Field L] [CharZero L] [Algebra K L] (s ρ : ℕ) (w : ι → K) (θ : α → ι)
    (u : β → ι) (T : L) (n : ℕ) where
  wt : ℕ
  F : Polynomial (MvPolynomial (Fin (n + 2)) ℤ)
  ℓ : Fin (n + 2) → β × α × α → ℤ
  lead : ℕ
  y : L
  Y : MvPolynomial (Option ι) ℤ
  den : MvPolynomial ι ℤ
  size : n + wt + lead ≤ s ∧ AuxNs4315 s F ∧ (∀ j q, (ℓ j q).natAbs ≤ s) ∧ aux_sym_388 s Y ∧ aux_sym_388 s den
  ne_zero : 0 < wt ∧ 0 < lead ∧ aeval w den ≠ 0
  monic : F.Monic
  homogeneous : ∀ i ≤ F.natDegree, (F.coeff i).IsHomogeneous ((F.natDegree - i) * wt)
  indep : AlgebraicIndependent ℚ (aux_sym_4531 ℓ ρ θ u (aux_sym_2772 T w))
  minimal : ∀ P : Polynomial (MvPolynomial (Fin (n + 2)) ℤ),
    P.eval₂ (aeval (aux_sym_4531 ℓ ρ θ u (aux_sym_2772 T w))).toRingHom y = 0 ↔ F ∣ P
  integral : ∀ q, ∃ W : Polynomial (MvPolynomial (Fin (n + 2)) ℤ), W.Monic ∧ AuxNs4315 s W ∧
    W.eval₂ (aeval (aux_sym_4531 ℓ ρ θ u (aux_sym_2772 T w))).toRingHom ((lead : L) * aux_sym_3969 ρ θ u (aux_sym_2772 T w) q) = 0
  aux_sym_2013 : (algebraMap K L (aeval w den)) * y = aeval (aux_sym_2772 T w) Y ∧
    ∀ o, aux_sym_2772 T w o ∈ IntermediateField.adjoin (gen (aux_sym_4531 ℓ ρ θ u (aux_sym_2772 T w))) {y}

structure AuxNs400 {K L : Type} [Field K] [Field L] [CharZero L] [Algebra K L] (s ρ : ℕ) (w : ι → K) (θ : α → ι)
    (u : β → ι) (v : γ → ι) (T : L) (n : ℕ) where
  wt : ℕ
  F : Polynomial (MvPolynomial (Fin (n + 2)) ℤ)
  Δ : MvPolynomial (Fin (n + 2)) ℤ
  num : Option ι → Polynomial (MvPolynomial (Fin (n + 2)) ℤ)
  ℓ : Fin (n + 2) → β × α × α → ℤ
  lead : ℕ
  N : ℕ
  aux_sym_1281 : Fin N → Polynomial (MvPolynomial (Fin (n + 2)) ℤ)
  eqn : Fin N → Polynomial (MvPolynomial (Fin (n + 2)) ℤ)
  base : Fin (n + 2) → Fin N
  product : β × α × α → Fin N
  rel : ℕ → MvPolynomial (Fin N) ℤ
  off : MvPolynomial ι ℤ
  y : L
  size : n + wt + lead ≤ s ∧ AuxNs4315 s F ∧ aux_sym_388 s Δ ∧ (∀ o, AuxNs4315 s (num o)) ∧
    (∀ j q, (ℓ j q).natAbs ≤ s) ∧ aux_sym_388 s off ∧ N ≤ s ∧ (∀ k, AuxNs4315 s (aux_sym_1281 k) ∧ AuxNs4315 s (eqn k)) ∧
    (∀ i, aux_sym_388 s (rel i)) ∧ ∀ i, s ≤ i → rel i = 0
  ne_zero : 0 < wt ∧ 0 < lead ∧ Δ ≠ 0 ∧ aeval w off ≠ 0
  monic : F.Monic ∧ ∀ k, (eqn k).Monic
  homogeneous : Δ.IsHomogeneous Δ.totalDegree ∧
    (∀ i ≤ F.natDegree, (F.coeff i).IsHomogeneous ((F.natDegree - i) * wt)) ∧
    ∀ o i, (num o).coeff i = 0 ∨ ∃ d, d + i * wt = Δ.totalDegree + o.elim 1 (fun _ => 0) ∧
      ((num o).coeff i).IsHomogeneous d
  separable : Polynomial.C Δ ∈ Ideal.span {F, F.derivative}
  indep : AlgebraicIndependent ℚ (aux_sym_4531 ℓ ρ θ u (aux_sym_2772 T w))
  minimal : ∀ P : Polynomial (MvPolynomial (Fin (n + 2)) ℤ),
    P.eval₂ (aeval (aux_sym_4531 ℓ ρ θ u (aux_sym_2772 T w))).toRingHom y = 0 ↔ F ∣ P
  aux_sym_5693 : ∀ o, (num o).eval₂ (aeval (aux_sym_4531 ℓ ρ θ u (aux_sym_2772 T w))).toRingHom y =
    aeval (aux_sym_4531 ℓ ρ θ u (aux_sym_2772 T w)) Δ * aux_sym_2772 T w o
  unit : ∃ (i : β) (j : γ) (a : Polynomial (MvPolynomial (Fin (n + 2)) ℤ)) (k : ℕ),
    a.eval₂ (aeval (aux_sym_4531 ℓ ρ θ u (aux_sym_2772 T w))).toRingHom y *
      (aux_sym_2772 T w none * aux_sym_2772 T w (some (u i)) * aux_sym_2772 T w (some (v j))) =
        aeval (aux_sym_4531 ℓ ρ θ u (aux_sym_2772 T w)) Δ ^ k
  aeval_eval_fld_4 : (∀ j, (aux_sym_1281 (base j)).eval₂ (aeval (aux_sym_4531 ℓ ρ θ u (aux_sym_2772 T w))).toRingHom y =
      aeval (aux_sym_4531 ℓ ρ θ u (aux_sym_2772 T w)) Δ * aux_sym_4531 ℓ ρ θ u (aux_sym_2772 T w) j) ∧
    ∀ q, (aux_sym_1281 (product q)).eval₂ (aeval (aux_sym_4531 ℓ ρ θ u (aux_sym_2772 T w))).toRingHom y =
      aeval (aux_sym_4531 ℓ ρ θ u (aux_sym_2772 T w)) Δ * ((lead : L) * aux_sym_3969 ρ θ u (aux_sym_2772 T w) q)
  aeval_eval_fld_3 : ∀ k, (eqn k).eval₂ (aeval (aux_sym_4531 ℓ ρ θ u (aux_sym_2772 T w))).toRingHom
    ((aux_sym_1281 k).eval₂ (aeval (aux_sym_4531 ℓ ρ θ u (aux_sym_2772 T w))).toRingHom y / aeval (aux_sym_4531 ℓ ρ θ u (aux_sym_2772 T w)) Δ) = 0
  relations : RingHom.ker (aeval (R := ℚ) fun k => (aux_sym_1281 k).eval₂ (aeval (aux_sym_4531 ℓ ρ θ u (aux_sym_2772 T w))).toRingHom y /
      aeval (aux_sym_4531 ℓ ρ θ u (aux_sym_2772 T w)) Δ) =
    Ideal.span (Set.range fun i => map (Int.castRingHom ℚ) (rel i))
  closed : IsIntegrallyClosed (AuxNs2876.subalgebraDef_35 fun k => (aux_sym_1281 k).eval₂ (aeval (aux_sym_4531 ℓ ρ θ u (aux_sym_2772 T w))).toRingHom y /
      aeval (aux_sym_4531 ℓ ρ θ u (aux_sym_2772 T w)) Δ)
  aux_sym_1139 : ∀ (L' : Type) [Field L'] (x : ι → L'), AuxNs3351 w x → aeval x off ≠ 0 →
    ∃ (t : Fin (n + 2) → L') (y : L'), aeval t Δ ≠ 0 ∧ F.eval₂ (aeval t).toRingHom y = 0 ∧
      ∀ o, (num o).eval₂ (aeval t).toRingHom y = aeval t Δ * o.elim 1 x

section
variable {K L : Type} [Field K] [Field L] [CharZero L] [Algebra K L] {s ρ n : ℕ} {w : ι → K} {θ : α → ι}
  {u : β → ι} {v : γ → ι} {T : L}

def AuxNs400.aux_sym_42 (M : AuxNs400 s ρ w θ u v T n) : Fin M.N → L :=
  fun k => (M.aux_sym_1281 k).eval₂ (aeval (aux_sym_4531 M.ℓ ρ θ u (aux_sym_2772 T w))).toRingHom M.y /
    aeval (aux_sym_4531 M.ℓ ρ θ u (aux_sym_2772 T w)) M.Δ

structure AuxNs5881 (s' : ℕ) (M : AuxNs400 s ρ w θ u v T n) where
  res : MvPolynomial (Fin (n + 1)) ℤ
  rel : ℕ → MvPolynomial (Fin M.N) ℤ
  size : aux_sym_388 s' res
  ne_zero : res ≠ 0
  aux_sym_597 : ∀ i, aeval M.aux_sym_42 (rel i) = 0
  smooth : ∀ (k : Type) [Field k] (z : Fin M.N → k), (∀ i, aeval z (rel i) = 0) → aeval (z ∘ M.base) M.Δ = 0 →
    aeval (z ∘ M.base ∘ Fin.succ) res ≠ 0 → mvpolyMatrixDetDef_4 (n + 2) rel z (· ≠ 0)
end

def AuxNs1734 : Prop := ∀ G, aux_sym_8606 G → aux_sym_5167.aux_sym_6953.AuxNs6656.AuxNs210 G → ∀ (E : AuxNs1828) (s ρ : ℕ) (ι α β : Type) [Fintype ι]
  [Fintype α] [Fintype β] [Nonempty E.τ] (w : ι → E.K) (θ : α → ι) (u : β → ι) (T : E.τ → α), E.AuxStruct302 s w →
  card α + card β + ρ ≤ s → w ∘ θ ∘ T = E.y → (∃ a, w (θ a) = 1) → w ∘ u ≠ 0 →
    ∃ (L : Type) (_ : Field L) (_ : CharZero L) (_ : Algebra E.K L) (X : L) (n : ℕ), Transcendental E.K X ∧
      Nonempty (Cone (G^[99 ^ 2] s) ρ w θ u X n)

def AuxNs5618 : Prop := ∀ G, aux_sym_8606 G → aux_sym_5167.aux_sym_6953.AuxNs6656.AuxNs210 G → ∀ (E : AuxNs1828) (s ρ n : ℕ) (ι α β γ L : Type)
  [Fintype ι] [Fintype α] [Fintype β] [Field L] [CharZero L] [Algebra E.K L] (w : ι → E.K) (θ : α → ι)
  (u : β → ι) (v : γ → ι) (X : L), E.AuxStruct302 s w → card α + card β + ρ ≤ s → w ∘ u ≠ 0 → w ∘ v ≠ 0 →
    Transcendental E.K X →
    Cone s ρ w θ u X n → Nonempty (AuxNs400 (G^[99 ^ 2] s) ρ w θ u v X n)

def AuxNs6193 : Prop := ∀ G, aux_sym_8606 G → ∀ (s ρ n : ℕ) (ι α β γ K L : Type) [Fintype α] [Fintype β] [Field K]
  [Field L] [CharZero L] [Algebra K L] (w : ι → K) (θ : α → ι) (u : β → ι) (v : γ → ι) (X : L),
    AuxNs400 s ρ w θ u v X n → ∃ M : AuxNs400 (G^[99 ^ 2] s) ρ w θ u v X n,
      M.Δ.coeff (Finsupp.single 0 M.Δ.totalDegree) ≠ 0

def AuxNs2236 : Prop := AuxNs5786 → ∀ G, aux_sym_8606 G → aux_sym_5167.aux_sym_6953.AuxNs6656.AuxNs210 G → ∀ (s ρ n : ℕ) (ι α β γ K L : Type)
  [Fintype α] [Fintype β] [Field K] [Field L] [CharZero L] [Algebra K L] (w : ι → K) (θ : α → ι) (u : β → ι)
  (v : γ → ι) (X : L) (M : AuxNs400 s ρ w θ u v X n), M.Δ.coeff (Finsupp.single 0 M.Δ.totalDegree) ≠ 0 →
    Nonempty (AuxNs5881 (G^[99 ^ 2] s) M)

end aux_sym_5167.aux_sym_6953.AuxNs6656.AuxNs5803
