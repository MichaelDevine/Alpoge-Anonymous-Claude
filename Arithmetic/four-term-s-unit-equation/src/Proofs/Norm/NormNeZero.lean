import Proofs.Norm.NormListExists

noncomputable section
namespace aux_sym_5167.AuxNs1900.aux_sym_190
variable {K : Type} {F : Type} [NormedField K] [IsAlgClosed K] [Field F] [Algebra K F] {t : F} [aux_sym_10736 K t]
  (C : aux_sym_190 K t) {k : ℕ} {f f' f'' g : aux_sym_3833 K t}
include C
theorem aux_ne_zero_lem_141 (hf : aux_sym_4202 k f) (h : ∀ (R : aux_sym_22 K t) v, R.ρ v f ≠ 0) (hg : aux_sym_4202 k g) : ∃ c, aux_sym_10149 c ∧ aux_sym_6 c ≤ aux_sym_6 g ∧
    ∀ π s d, aux_sym_10149 π → π ≠ 0 → g - c * f = π * s → aux_sym_10149 d → aux_sym_6 (s - d * f) < 1 → aux_sym_6 s < 1 := by
  obtain ⟨R, -⟩ := C.red [] trivial
  obtain ⟨c, hc, ho⟩ := opt C.h2 C.spec R (fun _ : Fin 1 => f) (fun _ => hf) R.root (fun a _ e i => by
    rw [Fin.sum_univ_one] at e
    rw [Subsingleton.elim i 0]; exact (mul_eq_zero.1 e).resolve_right (h R _)) hg
  exact ⟨c 0, (hc 0).1, (hc 0).2, fun π s d a1 a2 a3 aux_sym_6438 aux_sym_6135 => ho π s (fun _ => d) a1 a2
    (by rwa [Fin.sum_univ_one]) (fun _ => aux_sym_6438) (by rwa [Fin.sum_univ_one])⟩
theorem aux_ne_zero_lem_885 (hf : aux_sym_4202 k f) (hf' : aux_sym_4202 k f') (h : ∀ (R : aux_sym_22 K t) v, ∀ a ∈ (R.G v).C, ∀ b ∈ (R.G v).C,
    a * R.ρ v f + b * R.ρ v f' = 0 → a = 0 ∧ b = 0) (hg : aux_sym_4202 k g) : ∃ c c', aux_sym_10149 c ∧ aux_sym_10149 c' ∧ aux_sym_6 c ≤ aux_sym_6 g ∧ aux_sym_6 c' ≤ aux_sym_6 g ∧
    ∀ π s d d', aux_sym_10149 π → π ≠ 0 → g - (c * f + c' * f') = π * s → aux_sym_10149 d → aux_sym_10149 d' → aux_sym_6 (s - (d * f + d' * f')) < 1 →
      aux_sym_6 s < 1 := by
  obtain ⟨R, -⟩ := C.red [] trivial
  obtain ⟨c, hc, ho⟩ := opt C.h2 C.spec R ![f, f'] (Fin.forall_fin_two.2 ⟨hf, hf'⟩) R.root (fun a m e => by
    rw [Fin.sum_univ_two] at e
    exact Fin.forall_fin_two.2 (h R _ _ (m 0) _ (m 1) e)) hg
  exact ⟨c 0, c 1, (hc 0).1, (hc 1).1, (hc 0).2, (hc 1).2, fun π s d d' a1 a2 a3 aux_sym_6438 aux_sym_6135 aux_sym_1912 => ho π s ![d, d'] a1 a2
    (by rw [Fin.sum_univ_two]; exact a3) (Fin.forall_fin_two.2 ⟨aux_sym_6438, aux_sym_6135⟩) (by rw [Fin.sum_univ_two]; exact aux_sym_1912)⟩
theorem aux_ne_zero_lem_959 (hf : aux_sym_4202 k f) (hf' : aux_sym_4202 k f') (hf'' : aux_sym_4202 k f'') (h : ∀ (R : aux_sym_22 K t) v, ∀ a ∈ (R.G v).C,
    ∀ b ∈ (R.G v).C, ∀ c ∈ (R.G v).C, a * R.ρ v f + b * R.ρ v f' + c * R.ρ v f'' = 0 → a = 0 ∧ b = 0 ∧ c = 0)
    (hg : aux_sym_4202 k g) : ∃ c c' c'', aux_sym_10149 c ∧ aux_sym_10149 c' ∧ aux_sym_10149 c'' ∧ aux_sym_6 c ≤ aux_sym_6 g ∧ aux_sym_6 c' ≤ aux_sym_6 g ∧ aux_sym_6 c'' ≤ aux_sym_6 g ∧
    ∀ π s d d' d'', aux_sym_10149 π → π ≠ 0 → g - (c * f + c' * f' + c'' * f'') = π * s → aux_sym_10149 d → aux_sym_10149 d' → aux_sym_10149 d'' →
      aux_sym_6 (s - (d * f + d' * f' + d'' * f'')) < 1 → aux_sym_6 s < 1 := by
  obtain ⟨R, -⟩ := C.red [] trivial
  have three : ∀ {P : Fin 3 → Prop}, P 0 ∧ P 1 ∧ P 2 → ∀ i, P i := fun ⟨a, b, c⟩ i => by
    fin_cases i
    exacts [a, b, c]
  obtain ⟨c, hc, ho⟩ := opt C.h2 C.spec R ![f, f', f''] (three ⟨hf, hf', hf''⟩) R.root (fun a m e => by
    rw [Fin.sum_univ_three] at e
    exact three (h R _ _ (m 0) _ (m 1) _ (m 2) e)) hg
  exact ⟨c 0, c 1, c 2, (hc 0).1, (hc 1).1, (hc 2).1, (hc 0).2, (hc 1).2, (hc 2).2,
    fun π s d d' d'' a1 a2 a3 aux_sym_6438 aux_sym_6135 aux_sym_1912 a7 => ho π s ![d, d', d''] a1 a2 (by rw [Fin.sum_univ_three]; exact a3)
      (three ⟨aux_sym_6438, aux_sym_6135, aux_sym_1912⟩) (by rw [Fin.sum_univ_three]; exact a7)⟩
end aux_sym_5167.AuxNs1900.aux_sym_190
