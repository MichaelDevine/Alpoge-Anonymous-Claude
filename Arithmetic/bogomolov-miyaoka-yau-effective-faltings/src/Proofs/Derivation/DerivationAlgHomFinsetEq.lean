import Proofs.Derivation.DerivationMatrixDet33

noncomputable section

namespace aux_sym_5167.AuxNs6291.AuxNs253

open scoped Classical

namespace DerivationAlgHomNs2

variable {k F : Type} [Field k] [Field F] [Algebra k F] (X : Frame k F)

theorem eq_of_derivation_lem_6 (n : ℤ) (a : Derivation ℤ F F) (f g : F) : aux_decl_27 X n a (f + g) = aux_decl_27 X n a f + aux_decl_27 X n a g := by
  unfold aux_decl_27
  rw [map_add]
  ring

theorem aux_sym_6608 {n : ℤ} {z : F} {P : aux_sym_9762 k F}
    (aux_sym_1264 : ∀ i f g, P.aux_decl_4 z i (f + g) = P.aux_decl_4 z i f + P.aux_decl_4 z i g) (i : ℤ) (f g : F) :
    aux_decl_138 X n z P i (f + g) = aux_decl_138 X n z P i f + aux_decl_138 X n z P i g := by
  unfold aux_decl_138
  rw [add_div, aux_sym_1264]

theorem aux_eq_lem_1153 {z : F} {P : aux_sym_9762 k F}
    (aux_sym_1264 : ∀ i f g, P.aux_decl_4 z i (f + g) = P.aux_decl_4 z i f + P.aux_decl_4 z i g) (i : ℤ) (f g : F) :
    P.aux_decl_4 z i (f - g) = P.aux_decl_4 z i f - P.aux_decl_4 z i g := by
  have h := aux_sym_1264 i (f - g) g
  rw [sub_add_cancel] at h
  rw [h]
  ring

theorem aux_eq_zero_lem_625 {n : ℤ} {z : F} {P : aux_sym_9762 k F} (aux_sym_1561 : ∀ i f, P.aux_decl_218 i f ↔ ∀ l < i, P.aux_decl_4 z l f = 0)
    (aux_sym_2075 : ∀ (n i : ℤ) q, P.aux_decl_218 (i - n * X.K P) q ↔ P.aux_decl_218 i (q / X.D z ^ n)) {M : ℤ} {f : F}
    (hf : P.aux_decl_218 (-(n * X.K P) - M) f) {l : ℤ} (hl : l < -M) : aux_decl_138 X n z P l f = 0 := by
  have h := (aux_sym_2075 n (-M) f).1 (by rwa [show -M - n * X.K P = -(n * X.K P) - M by ring])
  exact (aux_sym_1561 _ _).1 h l hl

theorem of_alg_hom_lem_86 {n : ℤ} {z : F} {P : aux_sym_9762 k F}
    (aux_sym_1264 : ∀ i f g, P.aux_decl_4 z i (f + g) = P.aux_decl_4 z i f + P.aux_decl_4 z i g)
    (hshift : ∀ (i j : ℤ) f, P.aux_decl_4 z i (z ^ j * f) = P.aux_decl_4 z (i - j) f)
    (hconst : ∀ i c, P.aux_decl_4 z i (algebraMap k F c) = if i = 0 then c else 0)
    (aux_sym_1561 : ∀ i f, P.aux_decl_218 i f ↔ ∀ l < i, P.aux_decl_4 z l f = 0)
    (aux_sym_2075 : ∀ (n i : ℤ) q, P.aux_decl_218 (i - n * X.K P) q ↔ P.aux_decl_218 i (q / X.D z ^ n)) (hDz : X.D z ≠ 0)
    {e : ℕ → F} (he : ∀ i j, aux_decl_138 X n z P (aux_sym_6568 i) (e j) = if i = j then 1 else 0) (j : ℕ) :
    P.aux_decl_218 (-(n * X.K P)) (e j - z ^ aux_sym_6568 j * X.D z ^ n) := by
  rw [show -(n * X.K P) = 0 - n * X.K P by ring, aux_sym_2075, aux_sym_1561]
  intro l hl
  have hl' : l = aux_sym_6568 (-l - 1).toNat := by unfold aux_sym_6568; omega
  have h1 : P.aux_decl_4 z (l - aux_sym_6568 j) 1 = if l - aux_sym_6568 j = 0 then 1 else 0 := by simpa using hconst (l - aux_sym_6568 j) 1
  have h2 : P.aux_decl_4 z l (e j / X.D z ^ n) = if (-l - 1).toNat = j then 1 else 0 := by
    have h := he (-l - 1).toNat j
    unfold aux_decl_138 at h
    rwa [← hl'] at h
  rw [sub_div, mul_div_assoc, div_self (zpow_ne_zero n hDz), aux_eq_lem_1153 aux_sym_1264, hshift, h1, h2]
  split_ifs with ha hb hb <;> first | (exfalso; unfold aux_sym_6568 at *; omega) | simp

end DerivationAlgHomNs2

open DerivationAlgHomNs2 in
theorem aux_lem_20577 : auxDef_7326 := by
  intro hL hC hO k F _ _ _ _ X d a D D' z z' N N' hlift aux_sym_10215 hsub hN hz hz'
  have hnew : ∀ P ∈ D', P ∉ D → P.aux_decl_218 0 (a (z' P)) := by
    intro P hP h_step_49761
    have hp := P.aux_eq_lem_12895 hL.fld_1474
    refine (((hO k F X d a hlift).2 P P.aux_sym_350 hp).2.1 (aux_sym_10215.2 P h_step_49761) (z' P)).1 (Or.inr ?_)
    rw [hz' P hP]
    norm_num
  refine ⟨⟨fun P hP => ⟨hz' P hP, ?_⟩, fun P hP => aux_sym_10215.2 P fun h => hP (hsub h)⟩, ?_⟩
  · by_cases h_step_49761 : P ∈ D
    · rw [hz P h_step_49761]
      exact P.aux_lem_27824 (by omega) (aux_sym_10215.1 P h_step_49761).2
    · exact P.aux_lem_27824 (by omega) (hnew P hP h_step_49761)
  intro n e e' r q τ he hpe hq hτ
  have hV : ∀ P ∈ D', ∀ f, P.aux_decl_218 (-(n * X.K P)) f → ∀ l < -((if P ∈ D then N else 0 : ℕ) : ℤ),
      aux_decl_138 X n (z' P) P l (aux_decl_27 X n a f) = 0 := by
    intro P hP f hf l hl
    obtain ⟨-, -, -, -, aux_sym_1561, -, -, -, aux_sym_2075, -⟩ := hC k F X P (z' P) (hz' P hP)
    obtain ⟨h1, h2, -, -⟩ := (hO k F X d a hlift).2 P (z' P) (hz' P hP)
    by_cases h_step_49761 : P ∈ D
    · simp only [h_step_49761, ↓reduceIte] at hl
      exact aux_eq_zero_lem_625 X aux_sym_1561 aux_sym_2075 ((h1 N (by rw [hz P h_step_49761]; exact (aux_sym_10215.1 P h_step_49761).2) _ f hf).2 n) hl
    · simp only [h_step_49761, ↓reduceIte, Nat.cast_zero] at hl
      exact aux_eq_zero_lem_625 X aux_sym_1561 aux_sym_2075 (M := 0) (by rw [sub_zero]; exact (h2 (hnew P hP h_step_49761) f).2 n hf) hl
  have hW : ∀ P ∈ D', ∀ j : ℕ, (if P ∈ D then N else 0) ≤ j →
      aux_decl_138 X n (z' P) P (aux_sym_6568 j) (aux_decl_27 X n a (e' P j)) - P.aux_decl_4 (z' P) 1 (a (z' P)) * ((aux_sym_6568 j + n : ℤ) : k) = 0 := by
    intro P hP j hj
    obtain ⟨aux_sym_1264, -, hshift, hconst, aux_sym_1561, -, -, -, aux_sym_2075, -⟩ := hC k F X P (z' P) (hz' P hP)
    have hDz := X.aux_ne_zero_lem_598 hL.fld_124 hL.aux_sym_4124 hL.fld_949 P (hz' P hP)
    have hreg := of_alg_hom_lem_86 X aux_sym_1264 hshift hconst aux_sym_1561 aux_sym_2075 hDz (fun i j => ((hpe P hP) j).2 i) j
    have hsplit : e' P j = (e' P j - z' P ^ aux_sym_6568 j * X.D (z' P) ^ n) + z' P ^ aux_sym_6568 j * X.D (z' P) ^ n := by ring
    rw [hsplit, DerivationAlgHomNs2.eq_of_derivation_lem_6, aux_sym_6608 X aux_sym_1264, hV P hP _ hreg _ ?_,
      ((hO k F X d a hlift).2 P (z' P) (hz' P hP)).2.2.2 n (aux_sym_6568 j) (aux_sym_6568 j)]
    · simp
    · unfold aux_sym_6568
      split_ifs at hj ⊢ <;> omega
  have hqr : ∀ (i : Fin r) (P : aux_sym_9762 k F), P.aux_decl_218 (-(n * X.K P)) (q i) := fun i P => by
    have h := (hL.aux_sym_3971 k F (n • X.K + 0) (q i)).1 (hq i) P
    simpa [Finsupp.smul_apply] using h
  have hrange : Finset.range N ⊆ Finset.range N' := fun j hj =>
    Finset.mem_range.2 ((Finset.mem_range.1 hj).trans_le hN.le)
  obtain ⟨m, hm1, aux_sym_3668⟩ := hτ
  unfold derivationFinsetDef_7 matrixTraceFinsetDef
  beta_reduce at hm1 aux_sym_3668 ⊢
  refine ⟨m, fun i => (hm1 i).trans ?_, aux_sym_3668.trans ?_⟩
  · congr 1
    calc ∑ x ∈ D, ∑ j ∈ Finset.range N, aux_decl_138 X n (z x) x (aux_sym_6568 j) (aux_decl_27 X n a (q i)) • e x j
        = ∑ x ∈ D, ∑ j ∈ Finset.range N, aux_decl_138 X n (z' x) x (aux_sym_6568 j) (aux_decl_27 X n a (q i)) • e' x j :=
          Finset.sum_congr rfl fun x hx => by rw [hz x hx, he x hx]
      _ = ∑ x ∈ D, ∑ j ∈ Finset.range N', aux_decl_138 X n (z' x) x (aux_sym_6568 j) (aux_decl_27 X n a (q i)) • e' x j :=
          Finset.sum_congr rfl fun x hx => Finset.sum_subset hrange  fun j _ h_step_29609 => by
            rw [hV x (hsub hx) _ (hqr i x) _ (by simp only [hx, ↓reduceIte]; simp at h_step_29609; unfold aux_sym_6568; omega),
              zero_smul]
      _ = _ := Finset.sum_subset hsub fun x hx hxD => Finset.sum_eq_zero fun j _ => by
            rw [hV x hx _ (hqr i x) _ (by simp only [hxD, ↓reduceIte, Nat.cast_zero]; unfold aux_sym_6568; omega), zero_smul]
  · congr 1
    calc ∑ x ∈ D, ∑ j ∈ Finset.range N, (aux_decl_138 X n (z x) x (aux_sym_6568 j) (aux_decl_27 X n a (e x j)) -
          x.aux_decl_4 (z x) 1 (a (z x)) * ((aux_sym_6568 j + n : ℤ) : k))
        = ∑ x ∈ D, ∑ j ∈ Finset.range N, (aux_decl_138 X n (z' x) x (aux_sym_6568 j) (aux_decl_27 X n a (e' x j)) -
          x.aux_decl_4 (z' x) 1 (a (z' x)) * ((aux_sym_6568 j + n : ℤ) : k)) :=
          Finset.sum_congr rfl fun x hx => by rw [hz x hx, he x hx]
      _ = ∑ x ∈ D, ∑ j ∈ Finset.range N', (aux_decl_138 X n (z' x) x (aux_sym_6568 j) (aux_decl_27 X n a (e' x j)) -
          x.aux_decl_4 (z' x) 1 (a (z' x)) * ((aux_sym_6568 j + n : ℤ) : k)) :=
          Finset.sum_congr rfl fun x hx => Finset.sum_subset hrange  fun j _ h_step_29609 =>
            hW x (hsub hx) j (by simp only [hx, ↓reduceIte]; simpa using h_step_29609)
      _ = _ := Finset.sum_subset hsub fun x hx hxD => Finset.sum_eq_zero fun j _ =>
            hW x hx j (by simp only [hxD, ↓reduceIte]; omega)

end aux_sym_5167.AuxNs6291.AuxNs253
