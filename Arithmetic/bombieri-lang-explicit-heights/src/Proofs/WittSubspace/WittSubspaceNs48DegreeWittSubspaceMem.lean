module
public import Proofs.WittSubspace.WittSubspaceNs48WittSubspacePred52

@[expose] public section

noncomputable section
namespace Arithmetic2.V.WittSubspaceNs48
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.V.CoreArithmeticNs174
open Arithmetic2.WittSubspaceWeightNs10.Core (ArtinGaloisNs80)

section degree
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K]

theorem witt_subspace_mem_lem_182 {x y : ℝ} {Q : CoreArithmeticNs16 K dep} (hQ : Q ∈ IsSubmoduleAbsLePred p dep K 1 x) (h : x ≤ y) : Q ∈ IsSubmoduleAbsLePred p dep K 1 y :=
  supp_iff_lem_50.2 fun b hb => (supp_iff_lem_50.1 hQ b hb).trans h

theorem witt_subspace_mem_lem_152 {Q : CoreArithmeticNs16 K dep} {k : ℕ} (hQ : Q ∈ IsSubmoduleAbsLePred p dep K 1 k) (a : ℕ) :
    Q ^ a ∈ IsSubmoduleAbsLePred p dep K 1 ((a * k : ℕ) : ℝ) := by
  have h := abs_mem_lem_232 hQ a
  push_cast
  exact h

end degree

theorem witt_subspace_prop_of_witt_prime_lem_14 {γ Φ B : Type} {s : ℕ} (𝓜 : ArtinGaloisNs80 γ s Φ B) (κ : WittSubspaceNs76 Φ B s) {l E p n : ℕ} [Fact p.Prime]
    {c : γ → WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)} {Q : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : Fin s => n}
    {R : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : TowerConstants Φ s => n} (h : κ.PolynomialRingsNs232 𝓜 l E p n c Q R) (a : ℕ) :
    WittSubspaceNs76.PolynomialRingsNs232 𝓜 { κ with N := a * κ.N } (a * l) (a * E) p n c (Q ^ a) (R ^ a) := by
  intro S _ _ T Θ v u c' hdl hW core_arithmetic_eq_lem_15176
  have key := h S T Θ v u hdl hW core_arithmetic_eq_lem_15176
  have hg : WittSubspaceNs76.wittSubspaceDef_534 𝓜 { κ with N := a * κ.N } (a * l) (a * E) v u = WittSubspaceNs76.wittSubspaceDef_534 𝓜 κ l E v u ^ a := by
    show v (𝓜.absDef_232 κ.frame) ^ (a * l) * v κ.top ^ (a * E) * (((u κ.side)⁻¹ ^ (a * κ.N) : (WittVector p S)ˣ) :
        WittVector p S) = (v (𝓜.absDef_232 κ.frame) ^ l * v κ.top ^ E * (((u κ.side)⁻¹ ^ κ.N : (WittVector p S)ˣ) :
        WittVector p S)) ^ a
    rw [mul_pow, mul_pow, ← Units.val_pow_eq_pow_val, ← pow_mul', ← pow_mul', ← pow_mul']
  have hc : ∀ x : WittVector p S, (x ^ a).coeff 0 = x.coeff 0 ^ a := fun x => map_pow WittVector.constantCoeff x a
  have ht : WittSubspaceNs76.tower 𝓜 { κ with N := a * κ.N } v u = WittSubspaceNs76.tower 𝓜 κ v u := rfl
  rw [map_pow, map_pow, key, hg, ht, hc]
  ring

theorem witt_subspace_eq_lem_2416 : IsWittSubspaceEqPred1334 := by
  intro taylor elim γ Φ B _ s 𝓜 I hM hC n hn
  obtain ⟨D', hD'⟩ := taylor γ Φ B s 𝓜 I hM hC n (2 * (s + 1) * n) hn
  refine ⟨D', fun k a => ?_⟩
  obtain ⟨e₀, he₀⟩ := elim s n (a * k) hn
  refine ⟨max e₀ (a * k + D'), fun p _ hp c hc Q₀ h_step_hyp_43780 hk => ?_⟩
  obtain ⟨m, J, A, h, hh, IsPolyCoeffNatDegLePred6, h_step_hyp_40868, h_mem_hyp_3576⟩ := he₀ p (lt_of_le_of_lt (le_max_left _ _) hp) (MatrixLinearNs370.AlgClosureLoc6 p)
    (Q₀ ^ a) (pow_ne_zero a h_step_hyp_43780) (witt_subspace_mem_lem_152 hk a)
  refine ⟨m, fun i => D p _ (J i) (Q₀ ^ a), A, h, hh, IsPolyCoeffNatDegLePred6.trans (le_max_left _ _), h_step_hyp_40868, fun i =>
    ⟨witt_subspace_mem_lem_182 (h_mem_hyp_3576 i).2 (by exact_mod_cast le_max_left _ _), ?_⟩⟩
  intro κ l E R₀ hR₀ hF
  obtain ⟨R', hR', hF'⟩ := hD' p c hc { κ with N := a * κ.N } (a * l) (a * E) (a * k) (Q₀ ^ a) (R₀ ^ a)
    (witt_subspace_mem_lem_152 hR₀ a) (witt_subspace_prop_of_witt_prime_lem_14 𝓜 κ hF a) (J i) (h_mem_hyp_3576 i).1
  exact ⟨R', witt_subspace_mem_lem_182 hR' (by exact_mod_cast le_max_right _ _), hF'⟩

end Arithmetic2.V.WittSubspaceNs48
