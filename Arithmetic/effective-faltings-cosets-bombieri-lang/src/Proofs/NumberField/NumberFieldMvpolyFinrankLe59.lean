import Proofs.NumberField.NumberFieldMvpolyFinrank113
import Proofs.NumberField.NumberFieldMvpolyFinrank115
import Proofs.MvPolynomial.MvpolyRingHomAlgHom42

noncomputable section
namespace aux_sym_5167.AuxNs890.AuxNs2633
open NumberField Height MvPolynomial Module AuxNs3151

private lemma aux_le_lem_833 {m n : ℕ} {h R : ℝ} (hm : 0 < m) (hmn : 2 * m ≤ n) (h0 : 0 ≤ h)
    (hb : ((1 : ℕ) / m - 1 / (n + 1) : ℝ) * h ≤ R) : h ≤ n * R := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hn' : (2 * m : ℝ) ≤ n := by exact_mod_cast hmn
  have hn : (0 : ℝ) < n := by linarith
  have hs : 1 / (n : ℝ) ≤ 1 / m - 1 / (n + 1) := by
    rw [div_sub_div _ _ hm'.ne' (by positivity), div_le_div_iff₀ hn (by positivity)]
    nlinarith
  have hR : h / n ≤ R := by
    refine le_trans ?_ hb
    rw [Nat.cast_one, div_eq_mul_one_div h, mul_comm h]
    exact mul_le_mul_of_nonneg_right hs h0
  rw [div_le_iff₀ hn] at hR
  linarith

private lemma aux_le_lem_2798 {k F : Type} [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F] {ι σ : Type} [Finite ι] (ρ : ι → MvPolynomial σ k) {ι' σ' : Type} [Finite ι']
    (τ : ι' → MvPolynomial σ' k)
    (c a b e : ℕ) :
    0 ≤ (a : ℝ) * (finrank k F * (AuxNs409.aux_decl_970 ρ + c * AuxNs409.aux_decl_970 τ) + finrank ℚ F) +
      b * Real.log |(discr F : ℝ)| + e := by
  have h1 : 0 ≤ AuxNs409.aux_decl_970 ρ := logHeight_nonneg _
  have h2 : 0 ≤ AuxNs409.aux_decl_970 τ := logHeight_nonneg _
  have hd : 0 ≤ Real.log |(discr F : ℝ)| :=
    Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))
  have h3 : 0 ≤ AuxNs409.aux_decl_970 ρ + c * AuxNs409.aux_decl_970 τ := by positivity
  positivity

theorem aux_lem_29084 {aux_sym_889 : Prop} {𝒟 : Set ℕ} {A : ℕ → ℕ} {B C : ℕ → ℕ → ℕ}
    (h : AuxNs409.numberFieldMvpolyFinrankDef_98 aux_sym_889 𝒟 A B C) :
    numberFieldMvpolyFinrankDef_99 1 (fun n => n * A n) (fun n d => n * B n d) (fun n d => n * C n d) 𝒟 := by
  intro n r k ι _ _ _ ρ g s hs hι hr hρ hmn F _ _ _ z hD hz hg
  rcases eq_or_ne z 0 with rfl | z0
  · rw [logHeight_zero]
    exact aux_le_lem_2798 ρ (fun p : Fin s.N × Fin (r + 1) => s.σ p.1 p.2) 1 _ _ _
  have hb := h n ι (Fin (r + 1)) F ∅ (fun i => map (algebraMap k F) (ρ i)) (algHomDef_265 s F) z hD
    (Or.inr rfl) hι (by simpa using hr)
    (fun i => (hρ i).imp fun δ hδ => ⟨hδ.1, hδ.2.map _⟩) (show s.m ≤ n by omega)
    (show s.M + s.m ≤ n by omega) (show 1 ≤ n by omega) (by simp)
    (fun i => by rw [eval_map, ← aeval_def]; exact hz i) (alg_hom_of_mvpoly_aeval_lem_2 s hs z z0 hz hg)
  have hσ : AuxNs409.aux_decl_970 (algHomDef_265 s F).σ =
      finrank k F * AuxNs409.aux_decl_970 (fun p : Fin s.N × Fin (r + 1) => s.σ p.1 p.2) :=
    finrank_alg_hom_of_mvpoly_lem (fun p : Fin s.N × Fin (r + 1) => s.σ p.1 p.2)
  have hp : AuxNs409.numberFieldIdealLogDef_6 (fun _ => ()) (∅ : Set (Fin (r + 1))) z = 0 := by
    simp [AuxNs409.numberFieldIdealLogDef_6]
  rw [hp, hσ, finrank_alg_hom_of_mvpoly_lem] at hb
  have := aux_le_lem_833 s.pos (by omega) (logHeight_nonneg z) hb
  convert this using 1
  push_cast
  ring

theorem aux_lem_6914 {aux_sym_889 : Prop} {𝒟 : Set ℕ} {A : ℕ → ℕ} {B C : ℕ → ℕ → ℕ}
    (h : IntermediateFieldNumberFieldNs46.AuxNs203 aux_sym_889 𝒟 A B C) :
    numberFieldMvpolyFinrankDef_99 0 (fun n => n * A n) (fun n d => n * B n d) (fun n d => n * C n d) 𝒟 := by
  intro n r k ι _ _ _ ρ g s hs hι hr hρ hmn F _ _ _ z hD hz hg
  rcases eq_or_ne z 0 with rfl | z0
  · rw [logHeight_zero]
    exact aux_le_lem_2798 ρ (fun p : Fin s.N × Fin (r + 1) => s.σ p.1 p.2) 0 _ _ _
  have hb := h n ι (Fin (r + 1)) F ∅ (fun i => map (algebraMap k F) (ρ i)) (algHomDef_265 s F) z hD
    (Or.inr rfl) hι (by simpa using hr)
    (fun i => (hρ i).imp fun δ hδ => ⟨hδ.1, hδ.2.map _⟩) (show s.m ≤ n by omega)
    (show s.M + s.m ≤ n by omega) (show 1 ≤ n by omega) (alg_hom_lem_151 s F) (by simp)
    (fun i => by rw [eval_map, ← aeval_def]; exact hz i) (alg_hom_of_mvpoly_aeval_lem_2 s hs z z0 hz hg)
  have hp : AuxNs409.numberFieldIdealLogDef_6 (fun _ => ()) (∅ : Set (Fin (r + 1))) z = 0 := by
    simp [AuxNs409.numberFieldIdealLogDef_6]
  rw [hp, finrank_alg_hom_of_mvpoly_lem] at hb
  have := aux_le_lem_833 s.pos (by omega) (logHeight_nonneg z) hb
  convert this using 1
  push_cast
  ring

end aux_sym_5167.AuxNs890.AuxNs2633
