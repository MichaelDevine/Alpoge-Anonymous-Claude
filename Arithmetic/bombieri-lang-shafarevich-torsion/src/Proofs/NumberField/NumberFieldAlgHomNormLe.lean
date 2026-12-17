module
public import Proofs.NumberField.NumberFieldAlgHomNormEq

@[expose] public section
namespace aux_sym_5167.AuxNs416.AuxNs2018
open AuxNs4790 aux_sym_5167.V.aux_sym_956

theorem number_field_norm_le_of_sum_lem (hL : AuxNs1230) (hB : numberFieldNormDef_3) {k : Type} [Field k] [NumberField k]
    {V : AuxNs4790 k} {U : V.X.affineOpens} {s : ℕ} {t : Fin s → V.K} (ht : aux_decl_704 U t) {n : ℕ}
    (g c : Fin n → V.K) (hg : ∀ a, ∀ y ∈ U.1, AuxNs1037 y (g a)) (hc : ∀ a, ∀ y ∈ U.1, AuxNs1037 y (c a))
    (aux_sym_8786 : ∑ a, c a * g a = 1) (N : ℕ+) :
    ∃ M : ℕ+, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.AuxStruct13 F) (w : aux_sym_9762 F), P.pt ∈ U.1 →
      (∀ j, w.norm (P.aux_sym_42 (t j)) ≤ w.bound N) → ∃ a, 1 ≤ w.bound M * w.norm (P.aux_sym_42 (g a)) := by
  classical
  have hreg : ∀ y ∈ U.1, ∀ j, AuxNs1037 y (t j) := fun y hy j =>
    (ht (t j)).2 (Algebra.subset_adjoin ⟨j, rfl⟩) y hy
  choose N' hN' using fun a => hB k V (Fin s) t (c a) ((ht (c a)).1 (hc a)) N
  refine ⟨2 ^ n * ∏ a, N' a, ?_⟩
  intro F _ _ _ P w hP aux_sym_7917
  have hcg : ∀ a, AuxNs1037 P.pt (c a * g a) := fun a => (aux_sym_5398 P.pt).mul_mem (hc a _ hP) (hg a _ hP)
  have hsum : ∑ a, P.aux_sym_42 (c a) * P.aux_sym_42 (g a) = 1 := by
    have h1 : P.aux_sym_42 (∑ a, c a * g a) = 1 := by
      rw [aux_sym_8786, ← map_one (algebraMap k V.K), P.aux_lem_450, map_one]
    rw [sum_lem_261 P _ hcg] at h1
    simpa only [P.aux_lem_10141 (hc _ _ hP) (hg _ _ hP)] using h1
  obtain ⟨a, ha⟩ := norm_le_of_sum_lem_3 hL w _ hsum
  refine ⟨a, ?_⟩
  obtain ⟨hmul, -, -, -, -⟩ := (hL F).1 w (P.aux_sym_42 (c a)) (P.aux_sym_42 (g a))
  have hg0 : 0 ≤ w.norm (P.aux_sym_42 (g a)) := ((hL F).1 w (P.aux_sym_42 (g a)) 0).2.2.1
  have h2 : 1 ≤ w.bound (2 ^ n) := ((hL F).2.1 w (2 ^ n) 1).1
  have hc' : w.norm (P.aux_sym_42 (c a)) ≤ w.bound (∏ b, N' b) :=
    ((hN' a F P w (hreg _ hP) aux_sym_7917).2).trans (prod_le_lem_17 hL w N' a)
  rw [((hL F).2.1 w (2 ^ n) (∏ b, N' b)).2.1, mul_assoc]
  rw [hmul] at ha
  calc 1 ≤ w.bound (2 ^ n) * (w.norm (P.aux_sym_42 (c a)) * w.norm (P.aux_sym_42 (g a))) := ha
    _ ≤ w.bound (2 ^ n) * (w.bound (∏ b, N' b) * w.norm (P.aux_sym_42 (g a))) := by
      gcongr

end aux_sym_5167.AuxNs416.AuxNs2018
