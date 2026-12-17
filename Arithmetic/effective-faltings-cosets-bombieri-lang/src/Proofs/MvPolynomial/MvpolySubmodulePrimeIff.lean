import Proofs.MvPolynomial.MvpolyPrimeLog3
import Proofs.MvPolynomial.MvpolySubmodulePrimeMem6

noncomputable section
namespace aux_sym_5167.aux_sym_10514.AuxNs3032
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial
open aux_sym_4249.AuxNs4096 (aux_sym_7815)

theorem iff_of_prime_list_lem {ι V : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ} {N : ℝ}
    {y : V → ι → ℤ} {q : aux_sym_8139 p dep (aux_sym_1256.aux_sym_7932 p) N} (x₀ : aux_sym_7815 (AuxNs4792 ι V)) (l : List (aux_sym_7815 (AuxNs4792 ι V))) :
    q ∈ aux_sym_5434 p dep N y (aux_sym_7815.listDef_3 x₀ l) ↔ q ∈ aux_sym_5434 p dep N y x₀ ∧ ∀ w ∈ l, q ∈ aux_sym_5434 p dep N y w := by
  induction l with
  | nil => exact ⟨fun h => ⟨h, fun _ hw => absurd hw List.not_mem_nil⟩, fun h => h.1⟩
  | cons a l ih =>
    show q ∈ aux_sym_5434 p dep N y a ⊓ aux_sym_5434 p dep N y (aux_sym_7815.listDef_3 x₀ l) ↔ _
    rw [Submodule.mem_inf, ih, List.forall_mem_cons]
    tauto

variable [AuxNs32]

theorem le_of_prime_lem_63 {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k p : ℕ} [Fact p.Prime] {N : ℝ}
    {y : aux_sym_10993 ι s (aux_sym_1120 ι n s k) → aux_sym_6157 ι κ φ s → ℤ} (i : Fin s) :
    aux_sym_5434 p (aux_sym_2524 ι κ φ n s) N y (aux_sym_10514.aux_decl_973 κ n i) ≤ aux_sym_5434 p (aux_sym_2524 ι κ φ n s) N y (aux_decl_973 κ n i) := by
  intro q hq
  unfold aux_sym_10514.aux_decl_973 at hq
  unfold aux_decl_973
  rw [iff_of_prime_list_lem] at hq ⊢
  refine ⟨hq.1, fun w hw => ?_⟩
  obtain ⟨g, -, rfl⟩ := List.mem_map.1 hw
  exact hq.2 _ (List.mem_map.2 ⟨auxDef_12959 g, by simp, rfl⟩)

theorem aux_lem_16457 : mvpolyPrimeCardDef_3 := by
  intro h ι κ φ _ _ _ n s k c1 c2 aux_sym_10146 aux_sym_10046 aux_sym_4544 aux_sym_6327 z ρ u p _ N y' hρ hy i B A aux_sym_2868 h₁ h₂ h₃
  obtain ⟨hm, hA⟩ := AuxNs302.aux_lem_16457 h ι κ φ n s k c1 c2 aux_sym_10146 aux_sym_10046 aux_sym_4544 aux_sym_6327 z ρ u p N y' hρ hy i B A aux_sym_2868 h₁ h₂ h₃
  exact ⟨hm, sup_le_sup_right (le_of_prime_lem_63 i) _ hA⟩

theorem aux_lem_26961 : mvpolyPrimeCardDef_7 := by
  intro h ι κ φ _ _ _ n s k c1 c2 aux_sym_10146 aux_sym_10046 aux_sym_4544 aux_sym_6327 z ρ u p _ N y' hu hy i f gg E A aux_sym_2868 h₀ h₁ h₂ h₃
  obtain ⟨hm, hA⟩ := AuxNs302.aux_lem_26961 h ι κ φ n s k c1 c2 aux_sym_10146 aux_sym_10046 aux_sym_4544 aux_sym_6327 z ρ u p N y' hu hy i f gg E A aux_sym_2868 h₀ h₁ h₂ h₃
  exact ⟨hm, sup_le_sup_right (le_of_prime_lem_63 i) _ hA⟩

theorem aux_lem_18418 : mvpolyPrimeFinsetDef_5 := by
  intro h ι κ φ _ _ _ n s k c1 c2 aux_sym_10146 aux_sym_10046 aux_sym_4544 aux_sym_6327 z ρ u p _ N y' hy i C A aux_sym_7604 aux_sym_2868 h₀ h₁ h₂ h₃
  obtain ⟨S, hS, hm, hA⟩ := AuxNs302.aux_lem_18418 h ι κ φ n s k c1 c2 aux_sym_10146 aux_sym_10046 aux_sym_4544 aux_sym_6327 z ρ u p N y' hy i C A aux_sym_7604 aux_sym_2868 h₀ h₁ h₂ h₃
  exact ⟨S, hS, hm, le_of_prime_lem_63 i hA⟩

end aux_sym_5167.aux_sym_10514.AuxNs3032
