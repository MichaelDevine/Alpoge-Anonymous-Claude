import Proofs.WittVector.WittMvpolySubmodule8
import Proofs.WittVector.WittMvpolySubmoduleMem11
import Proofs.WittVector.WittMvpolySubmodule43

noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs5223
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial
open aux_sym_5167.E.AuxNs5223 (auxDef_1121 auxDef_12142 aux_sym_1981 aux_sym_6521 aux_sym_1369 mvpolyAevalDef_29 mvpolyDef_326 auxDef_12315 aux_lem_26186 finsupp_eq_of_prime_lem_2)

private theorem coeff_mem_lem_10 {σ ι : Type} (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m k' : ℕ)
    (hk : 1 ≤ k') (r : aux_sym_3628 p σ (AuxStruct4 K fun _ : ι => m + 1)) (i : σ) :
    ((r i).coeff 0) ^ p ^ m ∈ aux_sym_8787 p K (m + 1) k' r := by
  let v : aux_sym_384 (fun _ : σ => m + 1) := ⟨(i, 0), Nat.succ_pos m⟩
  have hsupp : (X v ^ p ^ m : AuxStruct4 K (fun _ : σ => m + 1)).support = {Finsupp.single v (p ^ m)} := by
    classical
    rw [X_pow_eq_monomial]
    simp [support_monomial]
  have aux_sym_8921 := finsupp_eq_of_prime_lem_2 (σ := σ) p m v rfl
  refine Submodule.mem_map.2 ⟨X v ^ p ^ m, Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
  · refine (aux_iff_lem_1923 (p := p)).2 fun a ha => ?_
    rw [hsupp, Finset.mem_singleton] at ha
    subst ha
    exact aux_sym_8921.ge
  · refine (aux_sym_6919 (p := p)).2 fun a ha => ?_
    rw [hsupp, Finset.mem_singleton] at ha
    subst ha
    rw [aux_sym_8921]
    exact_mod_cast hk
  · simp only [AlgHom.toLinearMap_apply, map_pow, aux_lem_23598]
    rfl

private theorem of_mvpoly_prime_lem_16 {ι κ : Type} (n s k : ℕ) (τ : ι → ℝ) (u : ℕ → ι) (p : ℕ) [Fact p.Prime]
    (ρ : κ → MvPolynomial ι (AuxNs265 p)) (E : κ → ℕ) (j : Fin s) :
    wittMvpolyEvalDef_5 p n (auxDef_2074 n k τ E ρ u) (Sum.inr ((j, ()), 1)) =
      mvpolyAevalDef_29 (κ := Empty) (φ := Unit) (s := s) p n k τ Empty.elim (mvpolyDef_244 u) (Sum.inr ((j, ()), 1)) := by
  simp [wittMvpolyEvalDef_5, auxDef_2074, mvpolyAevalDef_29, mvpolyDef_326]

theorem aux_lem_6528 : mvpolyPrimeCoeffDef_17 := by
  intro ι κ _ _ n s k hn hk τ u p _ ρ E j
  refine ⟨?_, fun a G => ?_⟩
  · have h_step_6777 : 1 ≤ aux_sym_1369 k := by
      have h_step_21241 := Nat.one_le_pow 8 k hk
      unfold aux_sym_1369
      omega
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simpa only [Nat.add_sub_cancel] using
      coeff_mem_lem_10 p (aux_sym_1256.aux_sym_7932 p) m (aux_sym_1369 k) h_step_6777 (wittMvpolyEvalDef_5 p (m + 1) (auxDef_2074 (m + 1) k τ E ρ u))
        (Sum.inr ((j, ()), 1))
  · rw [of_mvpoly_prime_lem_16]
    exact aux_lem_26186 ι Empty Unit n s k hn τ Empty.elim (mvpolyDef_244 u) p j () a G

end aux_sym_5167.aux_sym_10058.AuxNs5223
