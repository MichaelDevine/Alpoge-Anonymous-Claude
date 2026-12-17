module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace35
public import Proofs.Derivation.DerivationMvpolyMatrix71

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs3816
open Module MvPolynomial AuxNs5603

variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : AuxNs3590 ρ}
  {K : Type} [Field K] [CharZero K] [Algebra k K] {o : Fin (r + 1)} {ξ : Fin (r + 1) → K}

def aux_sym_357 {n g : ℕ} (s : Fin n → Fin g) (j : Fin n) (a : Fin g) : k := if a = s j then 1 else 0

theorem sum_eq_lem_35 {n g : ℕ} (s : Fin n → Fin g) (e : Fin n → Fin g → k)
    (he : ∀ i j, e i (s j) = if i = j then 1 else 0) (j m : Fin n) :
    ∑ a, aux_sym_357 s j a * e m a = if j = m then 1 else 0 := by
  simp only [aux_sym_357, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, he m j]
  exact if_congr eq_comm rfl rfl

def matrixDetDef_17 (Φ : ω.AuxNs1344 o ξ) (y : Fin Φ.n → K) : K :=
  (Matrix.of fun m t => Φ.D t (y m) / y m).det

def AuxNs1237 (Φ : ω.AuxNs1344 o ξ) (lam : Fin Φ.n → Fin ω.g → k) (q : K)
    (u₀ : Fin (r + 1) → (Fin (r + 1) → Bool) → K) (J : Fin Φ.n → Fin (Φ.n + 1)) : Prop :=
  ∀ b β, ξ b ≠ 0 → (∀ l ∈ ω.Λ b, β l = false) →
    q = ∑ τ : Fin Φ.n → Fin (r + 2), (∏ m, auxDef_1722 ω lam ξ b β (J m) (τ m)) *
      matrixDetDef_17 Φ (fun m => aux_sym_2772 ξ b β (u₀ b β) (τ m))

theorem of_sum_lem_28 [CharZero k] (hρ : AuxNs70 ρ) (Φ : ω.AuxNs1344 o ξ) (lam : Fin Φ.n → Fin ω.g → k)
    (aux_sym_6910 : ∀ j m, ∑ a, lam j a * Φ.e m a = if j = m then 1 else 0)
    (u₀ : Fin (r + 1) → (Fin (r + 1) → Bool) → K) : AuxNs1237 Φ lam 1 u₀ Fin.succ :=
  fun b β hb hβ => matrix_det_eq_lem_66 hρ Φ lam aux_sym_6910 hb β hβ (u₀ b β)

theorem eq_of_sum_lem_23 [CharZero k] (hρ : AuxNs70 ρ) (Φ : ω.AuxNs1344 o ξ) (lam : Fin Φ.n → Fin ω.g → k)
    (aux_sym_6910 : ∀ j m, ∑ a, lam j a * Φ.e m a = if j = m then 1 else 0) (u : K) (i : Fin Φ.n) :
    AuxNs1237 Φ lam (Φ.D i u / u) (fun _ _ => u) fun m => if m = i then 0 else m.succ :=
  fun b β hb hβ => sum_eq_lem_391 hρ Φ lam aux_sym_6910 hb β hβ u i

end AuxNs3019.AuxNs3294.AuxNs3816
