module
public import Proofs.ArtinGalois.ArtinGaloisNs258ArtinGalois1332
public import Mathlib.Data.Nat.Choose.Sum

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.Neron.ArtinGaloisNs258

variable {L K : Type} [CommRing L] [CommRing K] [Algebra L K]

theorem sum_mem_lem_1774 (f : K →ₗ[L] K) (n c : ℕ) (z : K) : (f ^ n) ((c : K) * z) = (c : K) * (f ^ n) z := by
  rw [← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]

theorem sum_mem_lem_984 (D : Derivation L K K) (n : ℕ) (x y : K) :
    ((D : K →ₗ[L] K) ^ n) (x * y) = ∑ mvpolyPolyAbsDef_78 ∈ Finset.antidiagonal n,
      (n.choose mvpolyPolyAbsDef_78.1 : K) * (((D : K →ₗ[L] K) ^ mvpolyPolyAbsDef_78.1) x * ((D : K →ₗ[L] K) ^ mvpolyPolyAbsDef_78.2) y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_antidiagonal_choose_succ_mul
      (fun i j => ((D : K →ₗ[L] K) ^ i) x * ((D : K →ₗ[L] K) ^ j) y) n]
    rw [pow_succ', Module.End.mul_apply, ih, map_sum, add_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun mvpolyPolyAbsDef_78 hij => ?_
    have h2 : n.choose mvpolyPolyAbsDef_78.2 = n.choose mvpolyPolyAbsDef_78.1 := by
      rw [Finset.mem_antidiagonal] at hij
      rw [← hij, Nat.choose_symm_add]
    rw [h2, pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ← nsmul_eq_mul, map_nsmul,
      nsmul_eq_mul, Derivation.coeFn_coe, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    ring

omit [CommRing L] [CommRing K] [Algebra L K] in
theorem combinatorics_graph_mem_lem_248 {g : ℕ} {α : Fin (g + 1) →₀ ℕ} {k : ℕ × ℕ} {p : (Fin g →₀ ℕ) × (Fin g →₀ ℕ)}
    (hk : k ∈ Finset.antidiagonal (α 0)) (hp : p ∈ Finset.antidiagonal α.tail) :
    (Finsupp.cons k.1 p.1, Finsupp.cons k.2 p.2) ∈ Finset.antidiagonal α := by
  rw [Finset.mem_antidiagonal] at hk hp ⊢
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa using hk
  · simpa [Finsupp.tail_apply] using congrArg (· j) hp

theorem combinatorics_graph_eq_lem_5156 {g : ℕ} (D : Fin (g + 1) → Derivation L K K) (β : Fin (g + 1) →₀ ℕ) :
    artinGaloisDef_1332 D β = (D 0 : K →ₗ[L] K) ^ β 0 * artinGaloisDef_1332 (fun i => D i.succ) β.tail := by
  simp [artinGaloisDef_1332, List.ofFn_succ, Finsupp.tail_apply]

theorem abs_eq_zero_lem_216 : SumProdStruct4 := by
  intro L K _ _ _ g
  induction g with
  | zero =>
    intro D α x y
    have : α = 0 := Subsingleton.elim _ _
    subst this
    simp [artinGaloisDef_1332]
  | succ g ih =>
    intro D α x y
    classical
    rw [combinatorics_graph_eq_lem_5156, Module.End.mul_apply, ih, map_sum]
    simp only [sum_mem_lem_1774, sum_mem_lem_984, Finset.mul_sum]
    rw [Finset.sum_comm]
    have core_arithmetic_eq_of_has_deriv_lem_2 : ∑ p ∈ Finset.antidiagonal α, ((∏ j, (α j).choose (p.1 j) : ℕ) : K) *
        (artinGaloisDef_1332 D p.1 x * artinGaloisDef_1332 D p.2 y) =
        ∑ q ∈ Finset.antidiagonal (α 0) ×ˢ Finset.antidiagonal α.tail,
          ((∏ j, (α j).choose ((Finsupp.cons q.1.1 q.2.1 : Fin (g + 1) →₀ ℕ) j) : ℕ) : K) *
          (artinGaloisDef_1332 D (Finsupp.cons q.1.1 q.2.1) x * artinGaloisDef_1332 D (Finsupp.cons q.1.2 q.2.2) y) := by
      refine Finset.sum_nbij' (fun p => ((p.1 0, p.2 0), (p.1.tail, p.2.tail)))
        (fun q => (Finsupp.cons q.1.1 q.2.1, Finsupp.cons q.1.2 q.2.2)) ?_ ?_ ?_ ?_ ?_
      · intro p hp
        rw [Finset.mem_antidiagonal] at hp
        simp only [Finset.mem_product, Finset.mem_antidiagonal]
        refine ⟨by simpa using congrArg (· 0) hp, ?_⟩
        ext j
        simpa [Finsupp.tail_apply] using congrArg (· j.succ) hp
      · intro q hq
        rw [Finset.mem_product] at hq
        exact combinatorics_graph_mem_lem_248 hq.1 hq.2
      · intro p _
        simp [Finsupp.cons_tail]
      · intro q _
        simp [Finsupp.tail_cons]
      · intro p _
        simp [Finsupp.cons_tail]
    rw [core_arithmetic_eq_of_has_deriv_lem_2, Finset.sum_product]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun p _ => ?_
    simp only [combinatorics_graph_eq_lem_5156, Finsupp.cons_zero, Finsupp.tail_cons, Fin.prod_univ_succ,
      Finsupp.cons_succ, Finsupp.tail_apply, Module.End.mul_apply, Nat.cast_mul]
    ring

end Arithmetic2.AbelianHeights.Neron.ArtinGaloisNs258
