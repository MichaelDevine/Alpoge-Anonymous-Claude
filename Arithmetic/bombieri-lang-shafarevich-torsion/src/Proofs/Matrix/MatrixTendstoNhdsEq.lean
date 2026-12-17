module

public import Proofs.Matrix.MatrixSubmoduleLinearMap21
public import Proofs.Topology.TendstoEventuallyNhdsLe4

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace aux_sym_4249.AuxNs1472
open AuxStruct26 AuxStruct26.Sub
universe u
variable {R : Type} [CommRing R] {M : AuxStruct318.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem i_inf_eq_of_ennreal_nnreal_lem {f g : ℕ → ℝ≥0∞} (hf : Antitone f) (hg : Antitone g) (q : ℕ)
    (h : ∀ n, q ≤ n → f n = g n) : ⨅ n, f n = ⨅ n, g n :=
  le_antisymm (le_iInf fun n => iInf_le_of_le (max q n) ((h _ (le_max_left q n)).le.trans (hg (le_max_right q n))))
    (le_iInf fun n => iInf_le_of_le (max q n) ((h _ (le_max_left q n)).ge.trans (hf (le_max_right q n))))

variable (M) in
def aux_sym_272 (A B : ℕ → M.toAuxStruct26.Sub ι) : ℝ≥0∞ := ⨆ q, ⨅ q', M.rel (A q') (B q)

variable {A B C : ℕ → M.toAuxStruct26.Sub ι}

theorem aux_eq_zero_lem_588 (h : ∀ q, ∃ q', A q' ≤ B q) : aux_sym_272 M A B = 0 :=
  le_zero_iff.1 (iSup_le fun q => (h q).elim fun q' hq => iInf_le_of_le q' (M.aux_sym_7315 hq).le)

theorem aux_eq_lem_11824 {A' B' : ℕ → M.toAuxStruct26.Sub κ} (hA : Antitone A) (hA' : Antitone A')
    (h : ∀ q q', q ≤ q' → M.rel (A q') (B q) = M.rel (A' q') (B' q)) : aux_sym_272 M A B = aux_sym_272 M A' B' :=
  iSup_congr fun q => i_inf_eq_of_ennreal_nnreal_lem (fun _ _ h => M.aux_le_lem_5168 (hA h) _)
    (fun _ _ h => M.aux_le_lem_5168 (hA' h) _) q (h q)

theorem aux_le_lem_4980 (A B C : ℕ → M.toAuxStruct26.Sub ι) : aux_sym_272 M A C ≤ aux_sym_272 M A B + aux_sym_272 M B C := by
  refine iSup_le fun q => ?_
  refine le_trans ?_ (add_le_add le_rfl (le_iSup (fun q => ⨅ q', M.rel (B q') (C q)) q))
  rw [ENNReal.add_iInf]
  refine le_iInf fun q' => ?_
  refine le_trans ?_ (add_le_add (le_iSup (fun q => ⨅ q', M.rel (A q') (B q)) q') le_rfl)
  rw [ENNReal.iInf_add]
  exact le_iInf fun q'' => iInf_le_of_le q'' (M.aux_le_lem_7259 _ _ _)

theorem aux_lem_32506 (hA : Antitone A) (hB : Antitone B) (hC : Antitone C) (hCB : ∀ q, C q ≤ B q)
    (hBA : ∀ q, B q ≤ A q) : aux_sym_272 M A C = aux_sym_272 M A B + aux_sym_272 M B C := by
  refine le_antisymm (aux_le_lem_4980 A B C) ?_
  refine (ENNReal.iSup_add_iSup_of_monotone (f := fun q => ⨅ q', M.rel (A q') (B q))
    (g := fun q => ⨅ q', M.rel (B q') (C q)) (fun _ _ h => iInf_mono fun _ => M.aux_le_lem_9646 _ (hB h))
    fun _ _ h => iInf_mono fun _ => M.aux_le_lem_9646 _ (hC h)).trans_le ?_
  refine iSup_mono fun q => le_iInf fun n => ?_
  have hq : q ≤ max q n := le_max_left q n
  refine (add_le_add (iInf_le _ (max q n)) (iInf_le _ (max q n))).trans
    (le_trans ?_ (M.aux_le_lem_5168 (hA (le_max_right q n)) _))
  rw [← M.aux_eq_lem_15046 (A _) (C q),
    M.rel_add (le_inf le_sup_right (hCB q) : C q ≤ (A (max q n) ⊔ C q) ⊓ B q) inf_le_left, M.fld_2898]
  exact add_le_add (M.aux_le_lem_5168 le_sup_left _)
    (M.aux_le_lem_5168 (le_inf ((hBA _).trans le_sup_left) (hB hq)) _)

variable {P : ℕ → M.toAuxStruct26.Sub Unit} (hP : Antitone P)

theorem aux_lem_2791 : MatrixEnnrealNnrealStruct (aux_sym_376 hP) fun S T => aux_sym_272 M (tow hP S) (tow hP T) where
  aux_sym_7315 h := aux_eq_zero_lem_588 fun q => ⟨q, aux_le_lem_4771 hP h q⟩
  fld_2898 S T := aux_eq_lem_11824 (aux_lem_25238 hP S).anti (aux_lem_25238 hP S).anti fun q q' h => by
    rw [aux_eq_lem_6467]
    exact M.aux_eq_lem_146 (by rw [← inf_assoc, inf_eq_left.2 ((aux_lem_25238 hP S).anti h)])
  rel_add {_ _ S T U} h h' := aux_lem_32506 (aux_lem_25238 hP S).anti (aux_lem_25238 hP T).anti (aux_lem_25238 hP U).anti
    (aux_le_lem_4771 hP h) (aux_le_lem_4771 hP h')
  rel_map t S T := aux_eq_lem_11824 (aux_lem_25238 hP _).anti (aux_lem_25238 hP S).anti fun q q' h => by
    rw [eq_of_matrix_lem_778, eq_of_matrix_lem_253, sup_comm, M.aux_eq_lem_8750 ((aux_lem_25238 hP T).anti h), M.eq_of_matrix_lem_12]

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

theorem aux_lem_11400 (hA : Antitone A) : (mk' hP A).1 = auxDef_2034 P A := by rw [mk', dite_eq_left hA]; rfl

include hP in
theorem aux_lem_93 : Nonempty (aux_sym_96 M P) := by
  obtain ⟨N, φ, hφ⟩ := (AuxStruct318.aux_decl_157 _ _ (aux_lem_2791 hP)).aux_lem_5432
  refine ⟨{ N := N, lim := fun A => φ.app _ (mk' hP A), rel := ?_, bot := ?_, sup := ?_, map := ?_, inf := ?_,
            comap := ?_ }⟩
  · intro ι _ A B hA hB
    refine (hφ ι _ _).trans (aux_eq_lem_11824 (aux_lem_25238 hP _).anti hA fun q q' h => ?_)
    rw [aux_eq_lem_4306 hP (aux_lem_11400 hP hA).symm, aux_eq_lem_4306 hP (aux_lem_11400 hP hB).symm, sup_comm,
      M.aux_eq_lem_8750 ((aux_lem_22845 (hP h)).trans le_sup_right)]
  · intro ι _
    rw [← φ.aux_sym_7875]
    exact congrArg _ (Subtype.ext ((aux_lem_11400 hP antitone_const).trans (aux_eq_lem_2440 P)))
  · intro ι _ A B hA hB
    rw [← φ.aux_sym_1511]
    refine congrArg _ (Subtype.ext ?_)
    rw [aux_eq_lem_241, aux_lem_11400 hP hA, aux_lem_11400 hP hB, ← aux_eq_lem_8505]
    exact aux_lem_11400 hP (hA.sup hB)
  · intro ι κ _ _ t A hA
    rw [← φ.aux_sym_2216]
    refine congrArg _ (Subtype.ext ?_)
    rw [eq_of_matrix_lem_4, aux_lem_11400 hP hA, aux_lem_11400 hP fun _ _ h => aux_lem_91 t (hA h), eq_of_matrix_lem_192]
  · intro ι _ A B hA hB
    rw [← φ.aux_eq_lem_2067]
    refine congrArg _ (Subtype.ext ?_)
    rw [aux_eq_lem_33, aux_lem_11400 hP hA.anti, aux_lem_11400 hP hB.anti, aux_lem_11400 hP (hA.aux_decl_208 hB).anti, aux_eq_lem_3263 hA hB]
  · intro ι κ _ _ t B hB
    rw [← φ.matrix_fld_24]
    refine congrArg _ (Subtype.ext ?_)
    rw [comap_eq_of_matrix_lem_3, aux_lem_11400 hP hB.anti, aux_lem_11400 hP (hB.aux_sym_254 t).anti, comap_eq_of_matrix_lem t hB]

namespace aux_sym_96
variable (r : aux_sym_96 M P)

theorem of_tendsto_nhds_lem (hA : Antitone A) (hB : Antitone B)
    (h : ∀ q, Tendsto (fun q' => M.rel (A q') (B q ⊔ (P q).pow ι)) atTop (𝓝 0)) : r.lim A ≤ r.lim B := by
  refine r.N.strict ?_
  rw [r.rel hA hB]
  exact le_zero_iff.1 (iSup_le fun q => ge_of_tendsto' (h q) fun q' => iInf_le _ q')

theorem tendsto_nhds_lem_81 (hA : Antitone A) (hB : Antitone B) (h : r.lim A ≤ r.lim B) (q : ℕ) :
    Tendsto (fun q' => M.rel (A q') (B q ⊔ (P q).pow ι)) atTop (𝓝 0) := by
  have h₀ : ⨅ q', M.rel (A q') (B q ⊔ (P q).pow ι) = 0 := le_zero_iff.1
    ((le_iSup (fun q => ⨅ q', M.rel (A q') (B q ⊔ (P q).pow ι)) q).trans
      ((r.rel hA hB).symm.trans (r.N.aux_sym_7315 h)).le)
  exact h₀ ▸ tendsto_atTop_iInf fun _ _ h => M.aux_le_lem_5168 (hA h) _

theorem aux_le_lem_29 (hA : Antitone A) (hB : Antitone B) (h : ∀ q, ∃ q', A q' ≤ B q ⊔ (P q).pow ι) :
    r.lim A ≤ r.lim B := r.N.strict ((r.rel hA hB).trans (aux_eq_zero_lem_588 h))

theorem mono (hA : Antitone A) (hB : Antitone B) (h : ∀ q, A q ≤ B q) : r.lim A ≤ r.lim B :=
  r.aux_le_lem_29 hA hB fun q => ⟨q, (h q).trans le_sup_left⟩

theorem aux_eq_lem_5364 (hA : Antitone A) (hB : Antitone B) (n : ℕ) (h : ∀ q, n ≤ q → A q = B q) :
    r.lim A = r.lim B :=
  le_antisymm
    (r.aux_le_lem_29 hA hB fun q => ⟨max n q, (h _ (le_max_left n q)).le.trans
      ((hB (le_max_right n q)).trans le_sup_left)⟩)
    (r.aux_le_lem_29 hB hA fun q => ⟨max n q, (h _ (le_max_left n q)).ge.trans
      ((hA (le_max_right n q)).trans le_sup_left)⟩)

include hP in
theorem aux_eq_lem_15290 (hA : Antitone A) : r.lim (fun q => A q ⊔ (P q).pow ι) = r.lim A :=
  le_antisymm (r.aux_le_lem_29 (aux_lem_17731 hP hA).anti hA fun q => ⟨q, le_rfl⟩)
    (r.mono hA (aux_lem_17731 hP hA).anti fun _ => le_sup_left)
end aux_sym_96

end aux_sym_4249.AuxNs1472
