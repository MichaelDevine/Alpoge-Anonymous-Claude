module
public import Proofs.NumberField.NumberFieldAlgHomNormEq

@[expose] public section
namespace aux_sym_5167.AuxNs416.AuxNs2018
open AuxNs4790 aux_sym_5167.V.aux_sym_956

private theorem norm_eq_lem_5 (hL : AuxNs1230) {F : Type} [Field F] [NumberField F] (w : aux_sym_9762 F) (x : F) (e : ℕ) :
    w.norm (x ^ e) = w.norm x ^ e := by
  induction e with
  | zero => rw [pow_zero, pow_zero, norm_eq_lem_7 hL]
  | succ n ih => rw [pow_succ, pow_succ, ((hL F).1 w _ _).1, ih]

theorem number_field_norm_le_lem (hL : AuxNs1230) (hB : numberFieldNormDef_3) {k : Type} [Field k] [NumberField k]
    {V : AuxNs4790 k} {U : V.X.affineOpens} {s : ℕ} {t : Fin s → V.K} (ht : aux_decl_704 U t) {g h : V.K} {e : ℕ}
    (hg : ∀ y ∈ U.1, AuxNs1037 y g) (hgh : ∀ y ∈ U.1, AuxNs1037 y (g ^ e * h)) (N M : ℕ+) :
    ∃ N' : ℕ+, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.AuxStruct13 F) (w : aux_sym_9762 F), P.pt ∈ U.1 →
      AuxNs1037 P.pt h → (∀ j, w.norm (P.aux_sym_42 (t j)) ≤ w.bound N) → 1 ≤ w.bound M * w.norm (P.aux_sym_42 g) →
        w.norm (P.aux_sym_42 h) ≤ w.bound N' := by
  have h_step_12783 : g ^ e * h ∈ Algebra.adjoin k (Set.range t) := (ht _).1 hgh
  obtain ⟨N₁, hN₁⟩ := hB k V (Fin s) t (g ^ e * h) h_step_12783 N
  refine ⟨N₁ * M ^ e, fun F _ _ _ P w hP hh h_step_10498 h_step_56129 => ?_⟩
  have hreg : ∀ j, AuxNs1037 P.pt (t j) := fun j =>
    (ht (t j)).2 (Algebra.subset_adjoin ⟨j, rfl⟩) P.pt hP
  have hle := (hN₁ F P w hreg h_step_10498).2
  have h_step_12339 : AuxNs1037 P.pt g := hg _ hP
  rw [P.aux_lem_10141 ((aux_sym_5398 P.pt).pow_mem h_step_12339 e) hh, aux_lem_26912 P h_step_12339] at hle
  have hnorm := (hL F).1 w
  have hbound := (hL F).2.1 w
  rw [(hnorm _ _).1, norm_eq_lem_5 hL] at hle
  rw [(hbound N₁ (M ^ e)).2.1, aux_lem_10955 hL]
  have hM : 0 ≤ w.bound M := zero_le_one.trans (hbound M 1).1
  have aux_sym_3753 : 1 ≤ w.bound M ^ e * w.norm (P.aux_sym_42 g) ^ e := by
    rw [← mul_pow]
    exact one_le_pow₀ h_step_56129
  calc w.norm (P.aux_sym_42 h) ≤ w.bound M ^ e * w.norm (P.aux_sym_42 g) ^ e * w.norm (P.aux_sym_42 h) :=
        le_mul_of_one_le_left (hnorm _ 0).2.2.1 aux_sym_3753
    _ = w.bound M ^ e * (w.norm (P.aux_sym_42 g) ^ e * w.norm (P.aux_sym_42 h)) := mul_assoc _ _ _
    _ ≤ w.bound M ^ e * w.bound N₁ := mul_le_mul_of_nonneg_left hle (pow_nonneg hM e)
    _ = w.bound N₁ * w.bound M ^ e := mul_comm _ _

end aux_sym_5167.AuxNs416.AuxNs2018
