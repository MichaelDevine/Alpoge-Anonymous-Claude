module
public import Proofs.ArtinGalois.LogCotangentMvpolyPolyMvpoly
public import Proofs.MatrixLinear.WittSubspaceNs988LinIndepSum

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.WittSubspaceNs644
open Module MvPolynomial WittSubspaceNs988

variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : PolynomialRingsNs1216 ρ}
  {K : Type} [Field K] [CharZero K] [Algebra k K] {o : Fin (r + 1)} {ξ : Fin (r + 1) → K}

def IsCoreArithmeticExistsPred22 {n g : ℕ} (s : Fin n → Fin g) (j : Fin n) (a : Fin g) : k := if a = s j then 1 else 0

theorem sum_eq_lem_120 {n g : ℕ} (s : Fin n → Fin g) (e : Fin n → Fin g → k)
    (he : ∀ i j, e i (s j) = if i = j then 1 else 0) (j m : Fin n) :
    ∑ a, IsCoreArithmeticExistsPred22 s j a * e m a = if j = m then 1 else 0 := by
  simp only [IsCoreArithmeticExistsPred22, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, he m j]
  exact if_congr eq_comm rfl rfl

def matrixDetDef_46 (Φ : ω.SchemesCurvesNs168 o ξ) (y : Fin Φ.n → K) : K :=
  (Matrix.of fun m t => Φ.D t (y m) / y m).det

def MatrixLinearNs450 (Φ : ω.SchemesCurvesNs168 o ξ) (lam : Fin Φ.n → Fin ω.g → k) (q : K)
    (u₀ : Fin (r + 1) → (Fin (r + 1) → Bool) → K) (J : Fin Φ.n → Fin (Φ.n + 1)) : Prop :=
  ∀ b β, ξ b ≠ 0 → (∀ l ∈ ω.Λ b, β l = false) →
    q = ∑ τ : Fin Φ.n → Fin (r + 2), (∏ m, IsSumMemPred2 ω lam ξ b β (J m) (τ m)) *
      matrixDetDef_46 Φ (fun m => IsCardAbsSumLePred2 ξ b β (u₀ b β) (τ m))

theorem polynomial_rings_prop_of_sum_lem_32 [CharZero k] (hρ : Homogeneous2 ρ) (Φ : ω.SchemesCurvesNs168 o ξ) (lam : Fin Φ.n → Fin ω.g → k)
    (val_fld_4140 : ∀ j m, ∑ a, lam j a * Φ.e m a = if j = m then 1 else 0)
    (u₀ : Fin (r + 1) → (Fin (r + 1) → Bool) → K) : MatrixLinearNs450 Φ lam 1 u₀ Fin.succ :=
  fun b β hb hβ => matrix_det_eq_of_sum_lem_12 hρ Φ lam val_fld_4140 hb β hβ (u₀ b β)

theorem polynomial_rings_eq_of_sum_lem_10 [CharZero k] (hρ : Homogeneous2 ρ) (Φ : ω.SchemesCurvesNs168 o ξ) (lam : Fin Φ.n → Fin ω.g → k)
    (val_fld_4140 : ∀ j m, ∑ a, lam j a * Φ.e m a = if j = m then 1 else 0) (u : K) (i : Fin Φ.n) :
    MatrixLinearNs450 Φ lam (Φ.D i u / u) (fun _ _ => u) fun m => if m = i then 0 else m.succ :=
  fun b β hb hβ => sum_eq_of_matrix_det_lem_12 hρ Φ lam val_fld_4140 hb β hβ u i

end Corollaries.LogCotangent.WittSubspaceNs644
