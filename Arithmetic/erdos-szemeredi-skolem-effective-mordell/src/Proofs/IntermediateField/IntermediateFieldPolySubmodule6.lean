module
public import Proofs.IntermediateField.IntermediateFieldValuationPolyEq19
public import Proofs.IntermediateField.IntermediateFieldPolySubmoduleMem2

@[expose] public section

noncomputable section

open aux_sym_6463.V AuxNs4718 Polynomial IntermediateField
open scoped WithZero Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [aux_sym_6047 k F]

variable (k) in
def AuxNs4556 (x : F) {ι : Type} (f : ι → F) (δ : ι → k) (α : aux_sym_360 k F → F) : Prop :=
  α ∈ aux_sym_4330 k F ∧ ∀ c, sumDef_32 k x (f c • α) = δ c

theorem aux_le_lem_1351 {n p : ℕ} (hn : 2 ≤ n) (hp : 3 ≤ p) :
    ∃ m j : ℕ, n * m + j + p = p * n + 1 ∧ n + 2 ≤ j ∧ j ≤ 2 * n + 1 ∧ m + 2 ≤ p := by
  have h1 : p + n + 1 ≤ p * n := by nlinarith
  have aux_sym_3024 := Nat.mod_lt (p * n - p - n - 1) (by omega : 0 < n)
  have aux_sym_2075 := Nat.div_add_mod (p * n - p - n - 1) n
  refine ⟨(p * n - p - n - 1) / n, (p * n - p - n - 1) % n + n + 2, by omega, by omega,
    by omega, ?_⟩
  by_contra hc
  have h2 : n * p ≤ n * ((p * n - p - n - 1) / n + 1) := Nat.mul_le_mul_left n (by omega)
  rw [mul_add, mul_one, mul_comm n p] at h2
  omega

variable {p : ℕ} [Fact p.Prime] [CharP F p] {x : F} (hx : auxDef_12956 k x) {ι : Type} {f : ι → F}
  {δ : ι → k} {α β : aux_sym_360 k F → F}
include hx

theorem AuxNs4556.eq_of_submodule_lem_33 {n M : ℕ} (hM : M + p = p * n + 1)
    (hf : submoduleDef_147 k x n ≤ Submodule.span k (Set.range f)) (hα : AuxNs4556 k x f δ α)
    (hβ : AuxNs4556 k x f δ β) {h : F} (hh : h ∈ submoduleDef_147 k x M) :
    sumDef_32 k x (h • α ^ p) = sumDef_32 k x (h • β ^ p) := by
  obtain ⟨φ, hφ⟩ := linear_map_eq_lem_6 hx hα.1
  obtain ⟨ψ, hψ⟩ := linear_map_eq_lem_6 hx hβ.1
  refine aux_eq_lem_14444 hx hM hα.1 hβ.1 (fun g hg => ?_) h hh
  have heq : Set.EqOn φ ψ (Set.range f) := by
    rintro _ ⟨c, rfl⟩
    rw [hφ, hψ, hα.2, hβ.2]
  have := LinearMap.eqOn_span heq (hf hg)
  rwa [hφ, hψ] at this

theorem AuxNs4556.prod_ne_zero_of_submodule_lem (hg : 2 ≤ aux_sym_2928 k F) {n m j : ℕ} (hn : 2 ≤ n)
    (hj : n + 2 ≤ j) (hM : n * m + j + p = p * n + 1)
    (hf : submoduleDef_147 k x n ≤ Submodule.span k (Set.range f)) {κ : Type} {η : κ → F}
    (hη : submoduleDef_147 k x j ≤ Submodule.span k (Set.range η)) (hα : AuxNs4556 k x f δ α) {b : ι}
    (hb : f b ∈ submoduleDef_147 k x n) (hδ : δ b ≠ 0) :
    ∃ (σ : Fin m → ι) (i : κ), sumDef_32 k x (((∏ s, f (σ s)) * η i) • α ^ p) ≠ 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨φ, hφ⟩ := linear_map_eq_lem_6 hx (aux_mem_lem_2732 hα.1 p)
  have aux_sym_6647 : ∀ g ∈ submoduleDef_147 k x (n * m + j), sumDef_32 k x (g • α ^ p) = 0 := by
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
  exact aux_eq_zero_lem_836 hx hM hg hn hα.1 aux_sym_6647 (f b) hb

end aux_sym_5167.aux_sym_3096
