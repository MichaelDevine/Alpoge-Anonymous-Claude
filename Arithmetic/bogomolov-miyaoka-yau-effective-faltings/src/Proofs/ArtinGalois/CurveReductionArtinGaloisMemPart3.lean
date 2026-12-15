module
public import Proofs.ArtinGalois.ArtinGaloisNs2170ArtinGaloisEqPart2

@[expose] public section

noncomputable section

open ArtinGaloisNs1868.V ArtinGaloisNs2170 Polynomial IntermediateField
open scoped WithZero Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [CoreArithmeticNs2252 k F]

omit [IsAlgClosed k] [CoreArithmeticNs2252 k F] in
theorem artin_galois_mem_lem_404 {x : F} {n j : ℕ} {f g : F} (hf : f ∈ submoduleDef_316 k x n) (hg : g ∈ submoduleDef_316 k x j) :
    f * g ∈ submoduleDef_316 k x (n + j) := by
  unfold submoduleDef_316 at *
  rw [Nat.cast_add, add_smul]
  exact artin_galois_mem_lem_690 hf hg

omit [IsAlgClosed k] [CoreArithmeticNs2252 k F] in
theorem prod_mem_lem_370 {x : F} {n j m : ℕ} {f : Fin m → F} {η : F}
    (hf : ∀ s, f s ∈ submoduleDef_316 k x n) (hη : η ∈ submoduleDef_316 k x j) :
    (∏ s, f s) * η ∈ submoduleDef_316 k x (n * m + j) := by
  induction m with
  | zero => simpa using hη
  | succ m ih =>
    rw [Fin.prod_univ_succ, mul_assoc, show n * (m + 1) + j = n + (n * m + j) by ring]
    exact artin_galois_mem_lem_404 (hf 0) (ih fun s => hf s.succ)

theorem submodule_prod_le_lem {x : F} (hx : IsDerivCoeffExistsPred2 k x) (hg : 2 ≤ genus k F) {n j : ℕ}
    (hn : 2 ≤ n) (hj : n + 2 ≤ j) {ι κ : Type} {f : ι → F} {η : κ → F}
    (hf : submoduleDef_316 k x n ≤ Submodule.span k (Set.range f))
    (hη : submoduleDef_316 k x j ≤ Submodule.span k (Set.range η)) (m : ℕ) :
    submoduleDef_316 k x (n * m + j) ≤
      Submodule.span k (Set.range fun q : (Fin m → ι) × κ => (∏ s, f (q.1 s)) * η q.2) := by
  induction m with
  | zero =>
    rw [mul_zero, zero_add]
    refine hη.trans (Submodule.span_mono ?_)
    rintro _ ⟨c, rfl⟩
    exact ⟨(Fin.elim0, c), by simp⟩
  | succ m ih =>
    have hle : n + 2 ≤ n * m + j := hj.trans (Nat.le_add_left _ _)
    rw [show n * (m + 1) + j = n + (n * m + j) by ring, ← submodule_eq_lem_218 hx hn hle hg,
      Submodule.span_le]
    rintro _ ⟨a, ha, b, hb, rfl⟩
    have hab := Submodule.mul_mem_mul (hf ha) (ih hb)
    rw [Submodule.span_mul_span] at hab
    refine Submodule.span_mono ?_ hab
    rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨q, rfl⟩, rfl⟩
    refine ⟨(Fin.cons i q.1, q.2), ?_⟩
    simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, mul_assoc]

end Arithmetic2.CurveReduction
