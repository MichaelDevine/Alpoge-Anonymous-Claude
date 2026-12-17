import Proofs.MvPolynomial.MvpolyPrimeLog10
import Proofs.WittVector.WittMvpolySubmodule88
import Proofs.WittVector.WittMvpolySubmodule81
import Proofs.WittVector.WittMvpolySubmoduleEq51

noncomputable section
namespace aux_sym_4781.AuxNs6241
open aux_sym_5167 aux_sym_5167.aux_sym_10514
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial
open aux_sym_4249.AuxNs4096 (aux_sym_7815)

private theorem iff_of_prime_list_lem_2 {ι V : Type} [Fintype ι] [DecidableEq ι] {p : ℕ}
    [Fact p.Prime] {dep : ι → ℕ} {N : ℝ}
    {y : V → ι → ℤ} {q : aux_sym_8139 p dep (aux_sym_1256.aux_sym_7932 p) N} (x₀ : aux_sym_7815 (AuxNs4792 ι V)) (l : List (aux_sym_7815
        (AuxNs4792 ι V))) :
    q ∈ aux_sym_5434 p dep N y (aux_sym_7815.listDef_3 x₀ l) ↔ q ∈ aux_sym_5434 p dep N y x₀ ∧ ∀ w ∈ l, q ∈ aux_sym_5434 p dep N y w := by
  induction l with
  | nil => exact ⟨fun h => ⟨h, fun _ hw => absurd hw List.not_mem_nil⟩, fun h => h.1⟩
  | cons a l ih =>
    show q ∈ aux_sym_5434 p dep N y a ⊓ aux_sym_5434 p dep N y (aux_sym_7815.listDef_3 x₀ l) ↔ _
    rw [Submodule.mem_inf, ih, List.forall_mem_cons]
    tauto

variable [AuxNs32]

private theorem le_of_prime_lem_49 {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ]
    {n s k p : ℕ} [Fact p.Prime] {N : ℝ}
    {y : aux_sym_319.AuxNs395 ι s (aux_sym_319.auxDef_4559 ι n s k) → aux_sym_319.AuxNs6835 ι κ φ s → ℤ}
    (i : Fin s) :
    aux_sym_5434 p (aux_sym_319.aux_sym_7386 ι κ φ n s) N y (aux_sym_319.finsetDef_76 κ n i) ≤
        aux_sym_5434 p (aux_sym_319.aux_sym_7386 ι κ φ n s) N y (finsetDef_76 κ n i) := by
  intro q hq
  unfold aux_sym_319.finsetDef_76 at hq
  unfold finsetDef_76
  rw [iff_of_prime_list_lem_2] at hq ⊢
  refine ⟨hq.1, fun w hw => ?_⟩
  obtain ⟨g, -, rfl⟩ := List.mem_map.1 hw
  exact hq.2 _ (List.mem_map.2 ⟨auxDef_13973 g, by simp, rfl⟩)

theorem aux_lem_32959 : mvpolyPrimeCardDef_14 := by
  intro h ι κ φ _ _ _ n s k c1 c2 aux_sym_10146 aux_sym_10046 aux_sym_4544 aux_sym_6327 z ρ u p _ N
      y' hρ hy i B A aux_sym_2868 h₁ h₂ h₃
  obtain ⟨hm, hA⟩ := aux_sym_319.aux_lem_32959 h ι κ φ n s k c1 c2 aux_sym_10146 aux_sym_10046 aux_sym_4544 aux_sym_6327
      z ρ u p N
      y' hρ hy i B A aux_sym_2868 h₁ h₂ h₃
  exact ⟨hm, sup_le_sup_right (le_of_prime_lem_49 i) _ hA⟩

theorem aux_lem_25339 : mvpolyPrimeCardDef_11 := by
  intro h ι κ φ _ _ _ n s k c1 c2 aux_sym_10146 aux_sym_10046 aux_sym_4544 aux_sym_6327 z ρ u p _ N
      y' hu hy i f gg E A aux_sym_2868 h₀ h₁ h₂ h₃
  obtain ⟨hm, hA⟩ := aux_sym_319.aux_lem_25339 h ι κ φ n s k c1 c2 aux_sym_10146 aux_sym_10046 aux_sym_4544 aux_sym_6327 z ρ u
      p N y'
      hu hy i f gg E A aux_sym_2868 h₀ h₁ h₂ h₃
  exact ⟨hm, sup_le_sup_right (le_of_prime_lem_49 i) _ hA⟩

theorem aux_lem_12684 : mvpolyPrimeFinsetDef_3 := by
  intro h ι κ φ _ _ _ n s k c1 c2 aux_sym_10146 aux_sym_10046 aux_sym_4544 aux_sym_6327 z ρ u p _ N
      y' hy i C A aux_sym_7604 aux_sym_2868 h₀ h₁ h₂ h₃
  obtain ⟨S, hS, hm, hA⟩ :=
      aux_sym_319.aux_lem_12684 h ι κ φ n s k c1 c2 aux_sym_10146 aux_sym_10046 aux_sym_4544 aux_sym_6327 z ρ u p N
          y' hy i C A aux_sym_7604 aux_sym_2868
      h₀ h₁ h₂ h₃
  exact ⟨S, hS, hm, le_of_prime_lem_49 i hA⟩

end aux_sym_4781.AuxNs6241
