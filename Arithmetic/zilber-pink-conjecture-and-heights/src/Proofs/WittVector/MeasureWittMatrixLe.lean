import Proofs.Matrix.MatrixZmodPrime12
import Proofs.WittVector.WittMatrixSubmoduleEq
import Proofs.Matrix.MatrixSubmoduleZmod
import Proofs.WittVector.WittMatrixSubmodule

open Filter
open scoped NNReal BigOperators OnePoint
noncomputable section
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_4249.AuxNs4096 aux_sym_4249.aux_sym_1256

namespace aux_sym_5167.aux_sym_10058.AuxNs4129.AuxStruct209.AuxNs5913

variable {p : ℕ} [Fact p.Prime]

theorem aux_le_lem_1842 {M M' : aux_sym_3844.{0} (aux_sym_7932 p)} {Λ : aux_sym_10033.AuxNs1460 (aux_sym_7932 p)} (φ : M.toAuxStruct26.Hom M'.toAuxStruct26) (hφ : aux_sym_3844.AuxNs2400 φ)
    (c : aux_sym_10033.AuxNs4528 Λ M) : (c.hom φ (hφ Unit)).aux_sym_235 ≤ c.aux_sym_235 :=
  MeasureTheory.lintegral_mono fun a => by
    simp only [aux_sym_10033.AuxNs4528.hom, aux_sym_6440.aux_sym_824]
    exact aux_sym_10033.aux_sym_8690.aux_le_lem_6986 _ _ _

theorem witt_lem_17 (k : ℕ) (u : aux_sym_7932 p) :
    (WittVector.frobenius)^[k] (WittVector.teichmuller p u) = WittVector.teichmuller p (u ^ p ^ k) := by
  induction k generalizing u with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    ext i
    rw [WittVector.coeff_frobenius_charP]
    rcases i with _ | i
    · rw [WittVector.teichmuller_coeff_zero, WittVector.teichmuller_coeff_zero, ← pow_mul, ← pow_succ]
    · rw [WittVector.teichmuller_coeff_pos _ _ _ i.succ_pos, WittVector.teichmuller_coeff_pos _ _ _ i.succ_pos,
        zero_pow (Fact.out : p.Prime).ne_zero]

theorem witt_lem_12 (k : ℕ) (t : aux_sym_7932 p) :
    (WittVector.frobenius)^[k] (WittVector.teichmuller p (auxDef_13542 k t)) = WittVector.teichmuller p t := by
  rw [witt_lem_17, auxDef_13542, ← iterateFrobenius_def, ← iterateFrobeniusEquiv_apply,
    RingEquiv.apply_symm_apply]

theorem aux_eq_lem_11285 (lim : AuxNs3848) {M : aux_sym_3844.{0} (aux_sym_7932 p)} {x y : M.F} (h : eventuallyFilterDef_6 p (fun _ => x) y) :
    x = y :=
  (lim p M fun _ => x).2.1 x y ⟨0, Eventually.of_forall fun _ => by simpa using aux_sym_7087.aux_sym_169 x le_rfl⟩ h

end aux_sym_5167.aux_sym_10058.AuxNs4129.AuxStruct209.AuxNs5913

namespace aux_sym_5167.aux_sym_10058.AuxNs4129.AuxStruct209
open AuxNs5913 AuxNs2414 AuxNs2044 AuxNs4606

open Classical in
theorem aux_lem_8287 : AuxNs5913 := by
  intro lim aux_sym_1032 p _ _ W n ζ ξ κ hn hp ex rule tr fr act A _ _ Z α γ j F hαγ aux_sym_5944
  obtain ⟨b, hb⟩ := act (fun _ : Unit => (j : ℕ)) (fun _ => j.2) (zmodDef_217 Z α γ) (aux_lem_20138 aux_sym_5944 hαγ)
  set X := b.X ()
  have hX : eventuallyFilterListDef X := aux_sym_1032 p _ _ _ X hp
  have aux_sym_8093 : ((X.aux_sym_3472 0).map (b.aux_sym_6360 ())).up = aux_sym_2222 (b.aux_sym_6360 ()) (X.ζ (aux_sym_251 (aux_sym_253 0))) := by
    simp [AuxNs5727.map, AuxNs2134.aux_eq_lem_12524, AuxNs4096.aux_decl_292]
  have fibre : ∀ t : aux_sym_7932 p, aux_sym_2222 (b.aux_sym_6360 ()) (AuxNs6353.aux_sym_8 X 0 1 (t : OnePoint (aux_sym_7932 p))) =
      ξ Z (matrixDef_187 α γ (WittVector.teichmuller p t) 1) (nnrealDef_150 α γ j) := by
    intro t
    rw [aux_lem_11682 fr aux_sym_5944 hαγ, ← zmod_lem_106 b fr aux_sym_5944]
    obtain ⟨c₂, hc₂⟩ := hb () (WittVector.teichmuller p t)
    by_cases ht : t = 0
    · subst ht
      have h0 : aux_sym_2222 (b.aux_sym_6360 ()) (X.ζ (aux_sym_251 (aux_sym_253 0))) =
          ξ (zmodDef_217 Z α γ) (matrixDef_179 () (WittVector.teichmuller p 0)) (Pi.single ((), j) 1) := by
        refine aux_eq_lem_11285 lim ⟨c₂, hc₂.mono fun D hD => ?_⟩
        have := hD 0 (by rw [WittVector.teichmuller_zero]; exact Function.iterate_fixed (map_zero _) _)
        rwa [aux_eq_lem_14090, map_one, one_smul, aux_sym_8093] at this
      rw [aux_lem_22470, aux_sym_2222, aux_sym_3844.aux_sym_1736, ← aux_sym_2222, ← aux_sym_2222, h0]
    · obtain ⟨c₁, hc₁⟩ := witt_zmod_lem X hp hX (Units.mk0 t ht)
      refine (aux_eq_lem_11285 lim ⟨c₂ + c₁, (hc₂.and hc₁).mono fun D ⟨h₂, h₁⟩ => ?_⟩).symm
      have e₂ := (h₂ _ (witt_lem_12 (D + j) t)).symm.box (aux_sym_7087.aux_sym_169 (aux_sym_2222 (b.aux_sym_6360 ())
        ((b.X ()).ζ (aux_sym_251 ((p : ZMod (p ^ ((j : ℕ) + 1))) • aux_sym_253 1)))) le_rfl)
      have e₁ := (aux_iff_lem_240 (b.aux_sym_6360 ())).2 h₁
      rw [aux_sym_2222, aux_sym_3844.aux_sym_1736, ← aux_sym_2222, ← aux_sym_2222, aux_lem_11793, ← aux_sym_8093] at e₁
      refine (e₂.trans e₁).mono (le_of_eq ?_)
      ring
  have aux_sym_9309 : matrixDef_187 α γ (WittVector.teichmuller p (0 : aux_sym_7932 p)) (1 : Matrix A A (AuxNs265 p)) = 1 := by
    ext x l
    simp [matrixDef_187, matrixDef_287, WittVector.teichmuller_zero]
  have aux_sym_4106 : aux_sym_2222 (b.aux_sym_6360 ()) (AuxNs6353.aux_sym_8 X 0 1 ((0 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p))) = ξ Z 1 (nnrealDef_150 α γ j) := by
    rw [fibre, aux_sym_9309]
  have aux_sym_2888 : aux_sym_2804 (AuxNs2044.aux_sym_5632 X) = aux_sym_2804 (ξ Z 1 (nnrealDef_150 α γ j)) := by
    rw [← aux_sym_4106, aux_sym_2222, aux_eq_lem_2615, ← AuxNs2044.aux_eq_lem_6962, aux_sym_10033.AuxNs4528.aux_eq_lem_8989]
  have h_step_45341 : ∀ x y : (b.Ω ()).F, aux_sym_6129 x y = aux_sym_6129 (aux_sym_2222 (b.aux_sym_6360 ()) x) (aux_sym_2222 (b.aux_sym_6360 ()) y) := fun x y =>
    (aux_sym_3844.aux_eq_lem_15852 _ _ x y).symm
  obtain ⟨g₁, g₂, g₃⟩ := aux_eq_lem_476 (j := j) fr aux_sym_5944 hαγ
  have hsum : aux_sym_6129 (X.aux_sym_1545 0).up (AuxNs6353.aux_sym_8 X 0 1 ((0 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p))) +
      aux_sym_6129 (X.aux_sym_1545 0).aux_sym_9054 (AuxNs6353.aux_sym_8 X 0 1 ∞) ≤ κ := by
    have aux_sym_2786 : aux_sym_6129 (AuxNs6353.aux_sym_8 X 0 1 ∞) (X.aux_sym_1545 0).up + aux_sym_6129 (AuxNs6353.aux_sym_8 X 0 1 ∞) (X.aux_sym_1545 0).aux_sym_9054 ≤ 0 := by
      have := aux_lem_27896 (AuxNs6353.aux_sym_8 X 0 1 ∞) (X.aux_sym_1545 0).up (X.aux_sym_1545 0).aux_sym_9054
      rwa [(X.aux_sym_1545 0).aux_sym_2786, aux_eq_zero_lem_235] at this
    rw [aux_sym_876 (X.aux_sym_1545 0).aux_sym_9054, h_step_45341, AuxNs2134.aux_eq_lem_13061, aux_eq_lem_2483 b fr aux_sym_5944, aux_sym_4106, g₁]
    rw [aux_sym_876, h_step_45341 (X.aux_sym_1545 0).up, AuxNs2134.aux_eq_lem_13061, aux_eq_lem_2483 b fr aux_sym_5944, zmod_lem_32, zmod_lem_122 b fr aux_sym_5944, g₂] at aux_sym_2786
    rw [zmod_lem_32]
    linarith
  have hgen : ∃ a c : aux_sym_7932 p, a ≠ c ∧ a ≠ 0 ∧ a ≠ 1 ∧ c ≠ 0 ∧ c ≠ 1 ∧
      κ ≤ aux_sym_2804 (AuxNs2044.aux_sym_5632 X) ^ 2 - aux_sym_6129 (AuxNs6353.aux_sym_8 X 0 1 (a : aux_sym_7932 p)) (AuxNs6353.aux_sym_8 X 0 1 (c : aux_sym_7932 p)) := by
    obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset (aux_sym_7932 p))
    obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset ({0, 1, a} : Finset (aux_sym_7932 p))
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha hc
    refine ⟨a, c, Ne.symm hc.2.2, ha.1, ha.2, hc.1, hc.2.1, ?_⟩
    rw [h_step_45341, fibre, fibre, witt_lem_26 fr aux_sym_5944 hαγ (Ne.symm hc.2.2), aux_sym_2888, g₃]
    linarith
  obtain ⟨fin, dg, con⟩ := AuxNs2044.le_of_zmod_lem_39 X (zmod_lem_32 X) hsum hgen
  have h_step_5815 := aux_le_lem_1842 (b.φ ()) (b.aux_sym_6360 ()) (AuxNs2044.aux_sym_5632 X)
  refine ⟨(AuxNs2044.aux_sym_5632 X).hom (b.φ ()) (b.aux_sym_6360 () Unit), ne_top_of_le_ne_top fin h_step_5815, ?_, ∅, Finset.disjoint_empty_left F,
    fun t _ t' ht' => ?_⟩
  · rw [aux_eq_lem_4829 hαγ]
    exact (ENNReal.toReal_mono fin h_step_5815).trans dg
  · have hf : ((AuxNs2044.aux_sym_5632 X).hom (b.φ ()) (b.aux_sym_6360 () Unit)).aux_sym_347 (t : OnePoint (aux_sym_7932 p)) =
        ξ Z (matrixDef_187 α γ t' 1) (nnrealDef_150 α γ j) := by
      rw [aux_sym_10033.AuxNs4528.aux_eq_lem_14799, AuxNs2044.aux_eq_lem_6962, ← aux_sym_2222, fibre, witt_coeff_lem_13 fr aux_sym_5944 hαγ t', ht']
    refine ⟨hf, ?_⟩
    have key : aux_sym_2804 (AuxNs2044.aux_sym_5632 X) ^ 2 ≤
        ((AuxNs2044.aux_sym_5632 X).hom (b.φ ()) (b.aux_sym_6360 () Unit)).aux_sym_281 t (((AuxNs2044.aux_sym_5632 X).hom (b.φ ()) (b.aux_sym_6360 () Unit)).aux_sym_347 t) := by
      rw [aux_sym_10033.AuxNs4528.aux_eq_lem_14799, aux_sym_10033.AuxNs4528.aux_eq_lem_3652]
      exact con t
    rw [hf, aux_sym_2888] at key
    exact key

end aux_sym_5167.aux_sym_10058.AuxNs4129.AuxStruct209
