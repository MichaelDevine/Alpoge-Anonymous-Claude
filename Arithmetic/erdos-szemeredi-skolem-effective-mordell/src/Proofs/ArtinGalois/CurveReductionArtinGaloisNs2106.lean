module
public import Proofs.ArtinGalois.CurveReductionArtinGaloisMemPart8
public import Proofs.ArtinGalois.CurveReductionArtinGaloisMemPart3

@[expose] public section

noncomputable section

open ArtinGaloisNs1868.V ArtinGaloisNs2170 Polynomial IntermediateField
open scoped WithZero Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [CoreArithmeticNs2252 k F]

variable (k) in
def ArtinGaloisNs2106 (x : F) {ι : Type} (f : ι → F) (δ : ι → k) (α : CoreArithmeticNs226 k F → F) : Prop :=
  α ∈ submoduleDef_132 k F ∧ ∀ c, sumDef_82 k x (f c • α) = δ c

theorem artin_galois_le_lem_446 {n p : ℕ} (hn : 2 ≤ n) (hp : 3 ≤ p) :
    ∃ m j : ℕ, n * m + j + p = p * n + 1 ∧ n + 2 ≤ j ∧ j ≤ 2 * n + 1 ∧ m + 2 ≤ p := by
  have h1 : p + n + 1 ≤ p * n := by nlinarith
  have absDef_164 := Nat.mod_lt (p * n - p - n - 1) (by omega : 0 < n)
  have log_height_le_lem_26 := Nat.div_add_mod (p * n - p - n - 1) n
  refine ⟨(p * n - p - n - 1) / n, (p * n - p - n - 1) % n + n + 2, by omega, by omega,
    by omega, ?_⟩
  by_contra hc
  have h2 : n * p ≤ n * ((p * n - p - n - 1) / n + 1) := Nat.mul_le_mul_left n (by omega)
  rw [mul_add, mul_one, mul_comm n p] at h2
  omega

variable {p : ℕ} [Fact p.Prime] [CharP F p] {x : F} (hx : IsDerivCoeffExistsPred2 k x) {ι : Type} {f : ι → F}
  {δ : ι → k} {α β : CoreArithmeticNs226 k F → F}
include hx

theorem ArtinGaloisNs2106.artin_galois_eq_of_submodule_lem_10 {n M : ℕ} (hM : M + p = p * n + 1)
    (hf : submoduleDef_316 k x n ≤ Submodule.span k (Set.range f)) (hα : ArtinGaloisNs2106 k x f δ α)
    (hβ : ArtinGaloisNs2106 k x f δ β) {h : F} (hh : h ∈ submoduleDef_316 k x M) :
    sumDef_82 k x (h • α ^ p) = sumDef_82 k x (h • β ^ p) := by
  obtain ⟨φ, hφ⟩ := artin_galois_eq_lem_756 hx hα.1
  obtain ⟨ψ, hψ⟩ := artin_galois_eq_lem_756 hx hβ.1
  refine artin_galois_mem_lem_1226 hx hM hα.1 hβ.1 (fun g hg => ?_) h hh
  have heq : Set.EqOn φ ψ (Set.range f) := by
    rintro _ ⟨c, rfl⟩
    rw [hφ, hψ, hα.2, hβ.2]
  have := LinearMap.eqOn_span heq (hf hg)
  rwa [hφ, hψ] at this

theorem ArtinGaloisNs2106.prod_exists_of_submodule_lem (hg : 2 ≤ genus k F) {n m j : ℕ} (hn : 2 ≤ n)
    (hj : n + 2 ≤ j) (hM : n * m + j + p = p * n + 1)
    (hf : submoduleDef_316 k x n ≤ Submodule.span k (Set.range f)) {κ : Type} {η : κ → F}
    (hη : submoduleDef_316 k x j ≤ Submodule.span k (Set.range η)) (hα : ArtinGaloisNs2106 k x f δ α) {b : ι}
    (hb : f b ∈ submoduleDef_316 k x n) (hδ : δ b ≠ 0) :
    ∃ (σ : Fin m → ι) (i : κ), sumDef_82 k x (((∏ s, f (σ s)) * η i) • α ^ p) ≠ 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨φ, hφ⟩ := artin_galois_eq_lem_756 hx (abs_mem_lem_414 hα.1 p)
  have witt_subspace_eq_zero_lem_174 : ∀ g ∈ submoduleDef_316 k x (n * m + j), sumDef_82 k x (g • α ^ p) = 0 := by
    intro g hg'
    have heq : Set.EqOn φ (0 : F →ₗ[k] k)
        (Set.range fun q : (Fin m → ι) × κ => (∏ s, f (q.1 s)) * η q.2) := by
      rintro _ ⟨q, rfl⟩
      rw [hφ, LinearMap.zero_apply]
      exact hcon q.1 q.2
    rw [← hφ]
    exact LinearMap.eqOn_span heq (submodule_prod_le_lem hx hg hn hj hf hη m hg')
  apply hδ
  rw [← hα.2 b]
  exact artin_galois_eq_zero_lem_358 hx hM hg hn hα.1 witt_subspace_eq_zero_lem_174 (f b) hb

end Arithmetic2.CurveReduction
