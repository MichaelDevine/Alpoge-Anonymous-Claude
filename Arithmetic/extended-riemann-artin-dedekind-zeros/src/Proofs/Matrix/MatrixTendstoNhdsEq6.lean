module
public import Proofs.Matrix.MatrixSubmoduleLinearMap51
public import Proofs.Topology.TendstoEventuallyNhdsLe11

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace aux_sym_4249.AuxNs1472
open AuxStruct26 AuxStruct26.Sub
universe u
variable {R : Type} [CommRing R] {M : AuxStruct318.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem i_inf_eq_of_ennreal_nnreal_lem {f g : ℕ → ℝ≥0∞} (hf : Antitone f) (hg : Antitone g) (q : ℕ)
    (h : ∀ n, q ≤ n → f n = g n) : ⨅ n, f n = ⨅ n, g n := by
  rw [← hf.iInf_nat_add q, ← hg.iInf_nat_add q]
  exact iInf_congr fun n => h _ (Nat.le_add_left q n)

variable (M) in
def aux_sym_272 (A B : ℕ → M.toAuxStruct26.Sub ι) : ℝ≥0∞ := ⨆ q, ⨅ q', M.rel (A q') (B q)

variable {A B C : ℕ → M.toAuxStruct26.Sub ι}

theorem aux_eq_zero_lem_588 (h : ∀ q, ∃ q', A q' ≤ B q) : aux_sym_272 M A B = 0 :=
  nonpos_iff_eq_zero.1 (iSup_le fun q => let ⟨q', hq⟩ := h q; (iInf_le _ q').trans (M.aux_sym_7315 hq).le)

theorem aux_eq_lem_11824 {A' B' : ℕ → M.toAuxStruct26.Sub κ} (hA : Antitone A) (hA' : Antitone A')
    (h : ∀ q q', q ≤ q' → M.rel (A q') (B q) = M.rel (A' q') (B' q)) : aux_sym_272 M A B = aux_sym_272 M A' B' :=
  iSup_congr fun q => i_inf_eq_of_ennreal_nnreal_lem (fun _ _ h => M.aux_le_lem_5168 (hA h) _)
    (fun _ _ h => M.aux_le_lem_5168 (hA' h) _) q (h q)

theorem aux_le_lem_4980 (A B C : ℕ → M.toAuxStruct26.Sub ι) : aux_sym_272 M A C ≤ aux_sym_272 M A B + aux_sym_272 M B C := by
  refine iSup_le fun q => ?_
  calc ⨅ n, M.rel (A n) (C q) ≤ ⨅ q', (aux_sym_272 M A B + M.rel (B q') (C q)) := le_iInf fun q' =>
        (iInf_mono fun n => M.aux_le_lem_7259 _ (B q') _).trans <| ENNReal.iInf_add.ge.trans <|
          add_le_add (le_iSup (fun q => ⨅ n, M.rel (A n) (B q)) q') le_rfl
    _ = aux_sym_272 M A B + ⨅ q', M.rel (B q') (C q) := ENNReal.add_iInf.symm
    _ ≤ _ := by gcongr; exact le_iSup (fun q => ⨅ q', M.rel (B q') (C q)) q

theorem aux_lem_32506 (hA : Antitone A) (hB : Antitone B) (hC : Antitone C) (hCB : ∀ q, C q ≤ B q)
    (hBA : ∀ q, B q ≤ A q) : aux_sym_272 M A C = aux_sym_272 M A B + aux_sym_272 M B C := by
  refine le_antisymm (aux_le_lem_4980 A B C) ?_
  unfold aux_sym_272
  refine (ENNReal.iSup_add_iSup_of_monotone
    (fun _ _ h => iInf_mono fun n => M.aux_le_lem_9646 (A n) (hB h))
    (fun _ _ h => iInf_mono fun n => M.aux_le_lem_9646 (B n) (hC h))).trans_le
    (iSup_mono fun q => le_iInf fun q' => ?_)
  have split : M.rel (A (max q q')) (C q) =
      M.rel (A (max q q')) (B q) + M.rel (A (max q q') ⊓ B q) (C q) := by
    rw [← M.fld_2898 _ (C q), M.rel_add (inf_le_inf_left _ (hCB q)) inf_le_left, M.fld_2898]
    congr 1
    exact M.aux_eq_lem_146 (by
      rw [inf_eq_right.2 (inf_le_inf_left _ (hCB q)), inf_assoc, inf_eq_right.2 (hCB q)])
  refine le_trans ?_ (M.aux_le_lem_5168 (hA (le_max_right q q')) _)
  rw [split]
  exact add_le_add (iInf_le _ _)
    ((iInf_le _ _).trans (M.aux_le_lem_5168 (le_inf (hBA _) (hB (le_max_left q q'))) _))

variable {P : ℕ → M.toAuxStruct26.Sub Unit} (hP : Antitone P)

theorem aux_lem_2791 : MatrixEnnrealNnrealStruct (aux_sym_376 hP) fun S T => aux_sym_272 M (tow hP S) (tow hP T) where
  aux_sym_7315 h := aux_eq_zero_lem_588 fun q => ⟨q, aux_le_lem_4771 hP h q⟩
  fld_2898 S T := by
    have hS := (aux_lem_25238 hP S).anti
    rw [funext (aux_eq_lem_6467 hP S T)]
    exact aux_eq_lem_11824 hS hS fun q q' h => M.aux_eq_lem_146 (by rw [← inf_assoc, inf_eq_left.2 (hS h)])
  rel_add hCB hBA := aux_lem_32506 (aux_lem_25238 hP _).anti (aux_lem_25238 hP _).anti (aux_lem_25238 hP _).anti
    (aux_le_lem_4771 hP hCB) (aux_le_lem_4771 hP hBA)
  rel_map t S T := by
    have hS := (aux_lem_25238 hP S).anti
    have hT := (aux_lem_25238 hP T).anti
    rw [funext (eq_of_matrix_lem_778 hP t S T), funext (eq_of_matrix_lem_253 hP t T)]
    refine (aux_eq_lem_11824 hS (fun _ _ h => sup_le_sup (AuxStruct26.Sub.aux_lem_91 t (hS h)) (hT h))
      fun q q' h => ?_).symm
    rw [← M.rel_map, M.aux_eq_lem_15046, ← M.aux_eq_lem_8750 (hT h), sup_comm]

variable (M P) in
structure aux_sym_96 where
  N : AuxStruct328.{u} R
  lim : ∀ {ι : Type} [Fintype ι], (ℕ → M.toAuxStruct26.Sub ι) → N.toAuxStruct26.Sub ι
  rel : ∀ {ι} [Fintype ι] {A B : ℕ → M.toAuxStruct26.Sub ι}, Antitone A → Antitone B →
    N.rel (lim A) (lim B) = aux_sym_272 M A fun q => B q ⊔ (P q).pow ι
  bot : ∀ ι [Fintype ι], lim (fun _ => (⊥ : M.toAuxStruct26.Sub ι)) = ⊥
  sup : ∀ {ι} [Fintype ι] {A B : ℕ → M.toAuxStruct26.Sub ι}, Antitone A → Antitone B →
    lim (fun q => A q ⊔ B q) = lim A ⊔ lim B
  map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {A : ℕ → M.toAuxStruct26.Sub ι}, Antitone A →
    lim (fun q => (A q).map t) = (lim A).map t
  inf : ∀ {ι} [Fintype ι] {A B : ℕ → M.toAuxStruct26.Sub ι}, AuxNs3756 P A → AuxNs3756 P B →
    lim (fun q => A q ⊓ B q) = lim A ⊓ lim B
  comap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {B : ℕ → M.toAuxStruct26.Sub κ}, AuxNs3756 P B →
    lim (fun q => (B q).aux_sym_254 t) = (lim B).aux_sym_254 t

open Classical in
def mk' (A : ℕ → M.toAuxStruct26.Sub ι) : (aux_sym_376 hP).Sub ι := if h : Antitone A then mk hP A h else ⊥

theorem aux_lem_11400 (hA : Antitone A) : (mk' hP A).1 = auxDef_2034 P A := by
  simp only [mk', hA, dite_true]
  rfl

omit [Fintype κ] in
private theorem aux_eq_lem_13854 {S : (aux_sym_376 hP).Sub ι} (hA : Antitone A) (h : auxDef_2034 P A = S.1) : mk' hP A = S :=
  Subtype.ext ((aux_lem_11400 hP hA).trans h)

include hP in
theorem aux_lem_93 : Nonempty (aux_sym_96 M P) := by
  obtain ⟨N, φ, hφ⟩ := (AuxStruct318.aux_decl_157 (aux_sym_376 hP) _ (aux_lem_2791 hP)).aux_lem_5432
  refine ⟨⟨N, fun A => φ.app _ (mk' hP A), ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro ι _ A B hA hB
    rw [hφ]
    show aux_sym_272 M (tow hP (mk' hP A)) (tow hP (mk' hP B)) = _
    rw [funext (aux_eq_lem_4306 hP (aux_lem_11400 hP hA).symm), funext (aux_eq_lem_4306 hP (aux_lem_11400 hP hB).symm)]
    refine aux_eq_lem_11824 (aux_lem_17731 hP hA).anti hA fun q q' h => ?_
    rw [sup_comm (A q'), M.aux_eq_lem_8750 ((AuxStruct26.Sub.aux_lem_22845 (hP h)).trans le_sup_right)]
  · intro ι _
    rw [aux_eq_lem_13854 (S := ⊥) hP antitone_const (aux_eq_lem_2440 P), BotHomClass.map_bot]
  · intro ι _ A B hA hB
    rw [aux_eq_lem_13854 (S := mk' hP A ⊔ mk' hP B) hP (show Antitone fun q => A q ⊔ B q from hA.sup hB)
      (by rw [aux_eq_lem_8505, ← aux_lem_11400 hP hA, ← aux_lem_11400 hP hB]; rfl), SupHomClass.map_sup]
  · intro ι κ _ _ t A hA
    rw [aux_eq_lem_13854 (S := (mk' hP A).map t) hP (fun _ _ h => AuxStruct26.Sub.aux_lem_91 t (hA h))
      (by rw [eq_of_matrix_lem_192, ← aux_lem_11400 hP hA]; rfl), φ.aux_sym_2216]
  · intro ι _ A B hA hB
    rw [aux_eq_lem_13854 (S := mk' hP A ⊓ mk' hP B) hP (hA.aux_decl_208 hB).anti
      (by rw [aux_eq_lem_3263 hA hB, ← aux_lem_11400 hP hA.anti, ← aux_lem_11400 hP hB.anti]; rfl), InfHomClass.map_inf]
  · intro ι κ _ _ t B hB
    rw [aux_eq_lem_13854 (S := (mk' hP B).aux_sym_254 t) hP (hB.aux_sym_254 t).anti
      (by rw [comap_eq_of_matrix_lem t hB, ← aux_lem_11400 hP hB.anti]; rfl), φ.matrix_fld_24]

namespace aux_sym_96
variable (r : aux_sym_96 M P)

theorem of_tendsto_nhds_lem (hA : Antitone A) (hB : Antitone B)
    (h : ∀ q, Tendsto (fun q' => M.rel (A q') (B q ⊔ (P q).pow ι)) atTop (𝓝 0)) : r.lim A ≤ r.lim B :=
  r.N.strict <| (r.rel hA hB).trans <|
    nonpos_iff_eq_zero.1 (iSup_le fun q => ge_of_tendsto' (h q) fun q' => iInf_le _ q')

theorem tendsto_nhds_lem_81 (hA : Antitone A) (hB : Antitone B) (h : r.lim A ≤ r.lim B) (q : ℕ) :
    Tendsto (fun q' => M.rel (A q') (B q ⊔ (P q).pow ι)) atTop (𝓝 0) := by
  rw [← ENNReal.iSup_eq_zero.1 ((r.rel hA hB).symm.trans (r.N.aux_sym_7315 h)) q]
  exact tendsto_atTop_iInf fun _ _ h => M.aux_le_lem_5168 (hA h) _

theorem aux_le_lem_29 (hA : Antitone A) (hB : Antitone B) (h : ∀ q, ∃ q', A q' ≤ B q ⊔ (P q).pow ι) :
    r.lim A ≤ r.lim B := r.N.strict ((r.rel hA hB).trans (aux_eq_zero_lem_588 h))

theorem mono (hA : Antitone A) (hB : Antitone B) (h : ∀ q, A q ≤ B q) : r.lim A ≤ r.lim B :=
  r.aux_le_lem_29 hA hB fun q => ⟨q, (h q).trans le_sup_left⟩

theorem aux_eq_lem_5364 (hA : Antitone A) (hB : Antitone B) (n : ℕ) (h : ∀ q, n ≤ q → A q = B q) :
    r.lim A = r.lim B :=
  le_antisymm (r.aux_le_lem_29 hA hB fun q => ⟨max n q, ((h _ (le_max_left n q)).le.trans
      (hB (le_max_right n q))).trans le_sup_left⟩)
    (r.aux_le_lem_29 hB hA fun q => ⟨max n q, ((h _ (le_max_left n q)).ge.trans
      (hA (le_max_right n q))).trans le_sup_left⟩)

include hP in
theorem aux_eq_lem_15290 (hA : Antitone A) : r.lim (fun q => A q ⊔ (P q).pow ι) = r.lim A :=
  le_antisymm (r.aux_le_lem_29 (aux_lem_17731 hP hA).anti hA fun q => ⟨q, le_rfl⟩)
    (r.mono hA (aux_lem_17731 hP hA).anti fun _ => le_sup_left)
end aux_sym_96

end aux_sym_4249.AuxNs1472
