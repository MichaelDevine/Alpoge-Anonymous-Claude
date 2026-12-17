import Proofs.Matrix.MatrixZmodPrime35
import Proofs.WittVector.WittMatrixSubmoduleEq2
import Proofs.WittVector.WittMatrixSubmodule3
import Proofs.Matrix.MatrixZmodPrime31
import Proofs.WittVector.WittMatrixRingHom2

section

open Filter
open scoped NNReal BigOperators OnePoint
noncomputable section
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_4249.AuxNs4096 aux_sym_4249.aux_sym_1256

namespace aux_sym_5167.aux_sym_10058.AuxNs4129.AuxStruct209.AuxNs5913

variable {p : ℕ} [Fact p.Prime]

theorem aux_le_lem_1842 {M M' : aux_sym_3844.{0} (aux_sym_7932 p)} {Λ : aux_sym_10033.AuxNs1460 (aux_sym_7932 p)} (φ : M.toAuxStruct26.Hom M'.toAuxStruct26)
    (hφ : aux_sym_3844.AuxNs2400 φ)
    (c : aux_sym_10033.AuxNs4528 Λ M) : (c.hom φ (hφ Unit)).aux_sym_235 ≤ c.aux_sym_235 :=
  MeasureTheory.lintegral_mono fun a => by
    simp only [aux_sym_10033.AuxNs4528.hom, aux_sym_6440.aux_sym_824]
    exact aux_sym_10033.aux_sym_8690.aux_le_lem_6986 _ _ _

theorem witt_lem_17 (k : ℕ) (u : aux_sym_7932 p) :
    (WittVector.frobenius)^[k] (WittVector.teichmuller p u) =
        WittVector.teichmuller p (u ^ p ^ k) := by
  induction k generalizing u with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    ext i
    rw [WittVector.coeff_frobenius_charP]
    rcases i with _ | i
    · rw [WittVector.teichmuller_coeff_zero, WittVector.teichmuller_coeff_zero, ← pow_mul,
          ← pow_succ]
    · rw [WittVector.teichmuller_coeff_pos _ _ _ i.succ_pos,
          WittVector.teichmuller_coeff_pos _ _ _ i.succ_pos,
        zero_pow (Fact.out : p.Prime).ne_zero]

theorem witt_lem_12 (k : ℕ) (t : aux_sym_7932 p) :
    (WittVector.frobenius)^[k] (WittVector.teichmuller p (auxDef_13542 k t)) =
        WittVector.teichmuller p t := by
  rw [witt_lem_17, auxDef_13542, ← iterateFrobenius_def, ← iterateFrobeniusEquiv_apply,
    RingEquiv.apply_symm_apply]

theorem aux_eq_lem_11285 (lim : AuxNs3848) {M : aux_sym_3844.{0} (aux_sym_7932 p)} {x y : M.F}
    (h : eventuallyFilterDef_6 p (fun _ => x) y) :
    x = y :=
  (lim p M fun _ => x).2.1 x y ⟨0, Eventually.of_forall
      fun _ => by simpa using aux_sym_7087.aux_sym_169 x le_rfl⟩ h

end aux_sym_5167.aux_sym_10058.AuxNs4129.AuxStruct209.AuxNs5913

namespace aux_sym_5167.aux_sym_10058.AuxNs4129.AuxStruct209
open AuxNs5913 AuxNs2414 AuxNs2044 AuxNs4606

open Classical in
theorem aux_lem_8287 : AuxNs5913 := by
  intro lim aux_sym_1032 p _ _ W n ζ ξ κ hn hp ex rule tr fr act A _ _ Z α γ j F hαγ aux_sym_5944
  obtain ⟨b, hb⟩ := act (fun _ : Unit => (j : ℕ)) (fun _ => j.2) (zmodDef_217 Z α γ)
      (aux_lem_20138 aux_sym_5944 hαγ)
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
        have := hD 0 (by rw [WittVector.teichmuller_zero]; exact Function.iterate_fixed
                           (map_zero _) _)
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
  have aux_sym_4106 : aux_sym_2222 (b.aux_sym_6360 ()) (AuxNs6353.aux_sym_8 X 0 1 ((0 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p))) =
      ξ Z 1 (nnrealDef_150 α γ j) := by
    rw [fibre, aux_sym_9309]
  have aux_sym_2888 : aux_sym_2804 (AuxNs2044.aux_sym_5632 X) = aux_sym_2804 (ξ Z 1 (nnrealDef_150 α γ j)) := by
    rw [← aux_sym_4106, aux_sym_2222, aux_eq_lem_2615, ← AuxNs2044.aux_eq_lem_6962, aux_sym_10033.AuxNs4528.aux_eq_lem_8989]
  have h_step_45341 : ∀ x y : (b.Ω ()).F, aux_sym_6129 x y = aux_sym_6129 (aux_sym_2222 (b.aux_sym_6360 ()) x) (aux_sym_2222 (b.aux_sym_6360 ()) y) := fun x y =>
    (aux_sym_3844.aux_eq_lem_15852 _ _ x y).symm
  obtain ⟨g₁, g₂, g₃⟩ := aux_eq_lem_476 (j := j) fr aux_sym_5944 hαγ
  have hsum : aux_sym_6129 (X.aux_sym_1545 0).up (AuxNs6353.aux_sym_8 X 0 1 ((0 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p))) +
      aux_sym_6129 (X.aux_sym_1545 0).aux_sym_9054 (AuxNs6353.aux_sym_8 X 0 1 ∞) ≤ κ := by
    have aux_sym_2786 : aux_sym_6129 (AuxNs6353.aux_sym_8 X 0 1 ∞) (X.aux_sym_1545 0).up + aux_sym_6129 (AuxNs6353.aux_sym_8 X 0 1 ∞)
        (X.aux_sym_1545 0).aux_sym_9054 ≤ 0 := by
      have := aux_lem_27896 (AuxNs6353.aux_sym_8 X 0 1 ∞) (X.aux_sym_1545 0).up (X.aux_sym_1545 0).aux_sym_9054
      rwa [(X.aux_sym_1545 0).aux_sym_2786, aux_eq_zero_lem_235] at this
    rw [aux_sym_876 (X.aux_sym_1545 0).aux_sym_9054, h_step_45341, AuxNs2134.aux_eq_lem_13061, aux_eq_lem_2483 b fr aux_sym_5944, aux_sym_4106, g₁]
    rw [aux_sym_876, h_step_45341 (X.aux_sym_1545 0).up, AuxNs2134.aux_eq_lem_13061, aux_eq_lem_2483 b fr aux_sym_5944, zmod_lem_32, zmod_lem_122 b fr aux_sym_5944,
        g₂] at aux_sym_2786
    rw [zmod_lem_32]
    linarith
  have hgen : ∃ a c : aux_sym_7932 p, a ≠ c ∧ a ≠ 0 ∧ a ≠ 1 ∧ c ≠ 0 ∧ c ≠ 1 ∧
      κ ≤ aux_sym_2804 (AuxNs2044.aux_sym_5632 X) ^ 2 - aux_sym_6129 (AuxNs6353.aux_sym_8 X 0 1 (a : aux_sym_7932 p))
          (AuxNs6353.aux_sym_8 X 0 1 (c : aux_sym_7932 p)) := by
    obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset (aux_sym_7932 p))
    obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset ({0, 1, a} : Finset (aux_sym_7932 p))
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha hc
    refine ⟨a, c, Ne.symm hc.2.2, ha.1, ha.2, hc.1, hc.2.1, ?_⟩
    rw [h_step_45341, fibre, fibre, witt_lem_26 fr aux_sym_5944 hαγ (Ne.symm hc.2.2), aux_sym_2888, g₃]
    linarith
  obtain ⟨fin, dg, con⟩ := AuxNs2044.le_of_zmod_lem_39 X (zmod_lem_32 X) hsum hgen
  have h_step_5815 := aux_le_lem_1842 (b.φ ()) (b.aux_sym_6360 ()) (AuxNs2044.aux_sym_5632 X)
  refine ⟨(AuxNs2044.aux_sym_5632 X).hom (b.φ ()) (b.aux_sym_6360 () Unit), ne_top_of_le_ne_top fin h_step_5815, ?_, ∅,
      Finset.disjoint_empty_left F,
    fun t _ t' ht' => ?_⟩
  · rw [aux_eq_lem_4829 hαγ]
    exact (ENNReal.toReal_mono fin h_step_5815).trans dg
  · have hf : ((AuxNs2044.aux_sym_5632 X).hom (b.φ ()) (b.aux_sym_6360 () Unit)).aux_sym_347 (t : OnePoint (aux_sym_7932 p)) =
        ξ Z (matrixDef_187 α γ t' 1) (nnrealDef_150 α γ j) := by
      rw [aux_sym_10033.AuxNs4528.aux_eq_lem_14799, AuxNs2044.aux_eq_lem_6962, ← aux_sym_2222, fibre,
          witt_coeff_lem_13 fr aux_sym_5944 hαγ t', ht']
    refine ⟨hf, ?_⟩
    have key : aux_sym_2804 (AuxNs2044.aux_sym_5632 X) ^ 2 ≤
        ((AuxNs2044.aux_sym_5632 X).hom (b.φ ()) (b.aux_sym_6360 () Unit)).aux_sym_281 t
            (((AuxNs2044.aux_sym_5632 X).hom (b.φ ()) (b.aux_sym_6360 () Unit)).aux_sym_347 t) := by
      rw [aux_sym_10033.AuxNs4528.aux_eq_lem_14799, aux_sym_10033.AuxNs4528.aux_eq_lem_3652]
      exact con t
    rw [hf, aux_sym_2888] at key
    exact key

end aux_sym_5167.aux_sym_10058.AuxNs4129.AuxStruct209

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129.AuxStruct209
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_5167.aux_sym_10058

namespace AuxNs3593

variable {n : ℕ} {σ B : Type}

theorem eq_of_nnreal_lem_352 (a : Fin n → ℝ≥0) (i : Fin n) : aux_sym_5807 a i = a i + aux_sym_5807 a ((i : ℕ) + 1) := by
  have h : ∀ j : Fin n, (if (i : ℕ) ≤ j then a j else 0) =
      (if i = j then a j else 0) + if (i : ℕ) + 1 ≤ j then a j else 0 := by
    intro j
    by_cases hij : i = j
    · subst hij
      simp
    · have aux_sym_6589 : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
      by_cases hle : (i : ℕ) ≤ j
      · rw [ite_eq_left hle, ite_eq_right hij, ite_eq_left (by omega), zero_add]
      · rw [ite_eq_right hle, ite_eq_right hij, ite_eq_right (by omega), zero_add]
  simp only [aux_sym_5807, h, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem eq_zero_of_nnreal_lem_38 (a : Fin n → ℝ≥0) {l : ℕ} (h : n ≤ l) : aux_sym_5807 a l = 0 :=
  Finset.sum_eq_zero fun j _ => ite_eq_right (by omega)

def nnrealDef_65 (top bot : B → σ) (a : σ × Fin n → ℝ≥0) (β : B) (l : ℕ) : ℝ≥0 :=
  aux_sym_5807 (fun j => a (top β, j)) l - aux_sym_5807 (fun j => a (bot β, j)) l

def aux_sym_5493 [DecidableEq σ] [Fintype B] (top bot : B → σ) (a : σ × Fin n → ℝ≥0) : σ × Fin n → ℝ≥0 :=
  ∑ x : B × Fin n, nnrealDef_65 top bot a x.1 x.2 • nnrealDef_150 (top x.1) (bot x.1) x.2

variable [DecidableEq σ] [Fintype B]

theorem eq_of_nnreal_lem_199 (top bot : B → σ) (hinj : Function.Injective (Sum.elim top bot))
    (a : σ × Fin n → ℝ≥0) (β : B)
    (i : Fin n) : aux_sym_5493 top bot a (top β, i) = nnrealDef_65 top bot a β i := by
  simp only [aux_sym_5493, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single (β, i)]
  · simp [nnrealDef_150]
  · rintro ⟨β', j⟩ _ aux_sym_8036
    simp only [nnrealDef_150]
    rw [ite_eq_right, ite_eq_right, mul_zero]
    · rintro ⟨h, _⟩
      exact Sum.inl_ne_inr (@hinj (.inl β) (.inr β') h)
    · rintro ⟨h, hj⟩
      have hb : β = β' := Sum.inl_injective (@hinj (.inl β) (.inl β') h)
      exact aux_sym_8036 (by rw [← hb, ← hj])
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem eq_of_nnreal_lem_321 (top bot : B → σ) (hinj : Function.Injective (Sum.elim top bot))
    (a : σ × Fin n → ℝ≥0) (β : B)
    (i : Fin n) : aux_sym_5493 top bot a (bot β, i) = nnrealDef_65 top bot a β ((i : ℕ) + 1) := by
  classical
  simp only [aux_sym_5493, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have h_step_12338 : ∀ x : B × Fin n, nnrealDef_65 top bot a x.1 x.2 * nnrealDef_150 (top x.1) (bot x.1) x.2
      (bot β, i) =
      if x.1 = β ∧ (i : ℕ) + 1 = x.2 then nnrealDef_65 top bot a β ((i : ℕ) + 1) else 0 := by
    rintro ⟨β', j⟩
    simp only [nnrealDef_150]
    rw [ite_eq_right (fun h => Sum.inl_ne_inr (@hinj (.inl β') (.inr β) h.1.symm))]
    by_cases h : β' = β ∧ (i : ℕ) + 1 = j
    · obtain ⟨rfl, hj⟩ := h
      simp [hj]
    · rw [ite_eq_right h, ite_eq_right, mul_zero]
      rintro ⟨hb, hj⟩
      exact h ⟨Sum.inr_injective (@hinj (.inr β') (.inr β) hb.symm), hj⟩
  simp only [h_step_12338]
  by_cases hn : (i : ℕ) + 1 < n
  · rw [Finset.sum_eq_single (β, ⟨(i : ℕ) + 1, hn⟩)]
    · simp
    · rintro ⟨β', j⟩ _ aux_sym_8036
      rw [ite_eq_right]
      rintro ⟨rfl, hj⟩
      exact aux_sym_8036 (by rw [Prod.mk.injEq]; exact ⟨rfl, Fin.ext hj.symm⟩)
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rw [Finset.sum_eq_zero, nnrealDef_65, eq_zero_of_nnreal_lem_38 _ (by omega), eq_zero_of_nnreal_lem_38 _ (by omega), tsub_zero]
    rintro ⟨β', j⟩ _
    rw [ite_eq_right]
    rintro ⟨_, hj⟩
    have := j.isLt
    omega

theorem eq_zero_of_nnreal_lem_46 (top bot : B → σ) (a : σ × Fin n → ℝ≥0) (r : σ) (hr : ∀ β, r ≠ top β ∧ r ≠ bot β)
    (i : Fin n) : aux_sym_5493 top bot a (r, i) = 0 := by
  simp only [aux_sym_5493, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_eq_zero fun x _ => ?_
  simp only [nnrealDef_150]
  rw [ite_eq_right (fun h => (hr x.1).1 h.1), ite_eq_right (fun h => (hr x.1).2 h.1), mul_zero]

theorem aux_le_lem_2767 {x y : Fin n → ℝ≥0} (hI : aux_sym_437 x y) (i : Fin n) :
    aux_sym_5807 x i - aux_sym_5807 y i ≤ x i ∧ x i - (aux_sym_5807 x i - aux_sym_5807 y i) = aux_sym_5807 y i - aux_sym_5807 x ((i : ℕ) + 1) ∧
    aux_sym_5807 x ((i : ℕ) + 1) - aux_sym_5807 y ((i : ℕ) + 1) ≤ y i ∧
    y i - (aux_sym_5807 x ((i : ℕ) + 1) - aux_sym_5807 y ((i : ℕ) + 1)) = aux_sym_5807 y i - aux_sym_5807 x ((i : ℕ) + 1) := by
  obtain ⟨h1, -, h3⟩ := hI i
  obtain ⟨h_step_48525, -, -⟩ := hI ((i : ℕ) + 1)
  have hx := eq_of_nnreal_lem_352 x i
  have hy := eq_of_nnreal_lem_352 y i
  have r1 : ((aux_sym_5807 x i - aux_sym_5807 y i : ℝ≥0) : ℝ) = aux_sym_5807 x i - aux_sym_5807 y i := NNReal.coe_sub h1
  have r2 : ((aux_sym_5807 x ((i : ℕ) + 1) - aux_sym_5807 y ((i : ℕ) + 1) : ℝ≥0) : ℝ) =
      aux_sym_5807 x ((i : ℕ) + 1) - aux_sym_5807 y ((i : ℕ) + 1) :=
    NNReal.coe_sub h_step_48525
  have aux_sym_1252 : ((aux_sym_5807 y i - aux_sym_5807 x ((i : ℕ) + 1) : ℝ≥0) : ℝ) = aux_sym_5807 y i - aux_sym_5807 x ((i : ℕ) + 1) :=
      NNReal.coe_sub h3
  have hx' : (aux_sym_5807 x i : ℝ) = x i + aux_sym_5807 x ((i : ℕ) + 1) := by rw [hx, NNReal.coe_add]
  have hy' : (aux_sym_5807 y i : ℝ) = y i + aux_sym_5807 y ((i : ℕ) + 1) := by rw [hy, NNReal.coe_add]
  have h_step_54981 : (aux_sym_5807 x ((i : ℕ) + 1) : ℝ) ≤ aux_sym_5807 y i := NNReal.coe_le_coe.mpr h3
  have h_step_16367 : (aux_sym_5807 y ((i : ℕ) + 1) : ℝ) ≤ aux_sym_5807 x ((i : ℕ) + 1) := NNReal.coe_le_coe.mpr h_step_48525
  have l1 : aux_sym_5807 x i - aux_sym_5807 y i ≤ x i := by
    rw [← NNReal.coe_le_coe, r1]; linarith
  have aux_sym_2187 : aux_sym_5807 x ((i : ℕ) + 1) - aux_sym_5807 y ((i : ℕ) + 1) ≤ y i := by
    rw [← NNReal.coe_le_coe, r2]; linarith
  refine ⟨l1, ?_, aux_sym_2187, ?_⟩
  · apply NNReal.eq
    rw [NNReal.coe_sub l1, r1, aux_sym_1252]; linarith
  · apply NNReal.eq
    rw [NNReal.coe_sub aux_sym_2187, r2, aux_sym_1252]; linarith

theorem le_of_nnreal_lem_3 (top bot : B → σ) (hinj : Function.Injective (Sum.elim top bot))
    (a : σ × Fin n → ℝ≥0)
    (hI : ∀ β, aux_sym_437 (fun i => a (top β, i)) fun i => a (bot β, i)) : aux_sym_5493 top bot a ≤ a := by
  rintro ⟨r, i⟩
  by_cases h : ∃ β, r = top β ∨ r = bot β
  · obtain ⟨β, rfl | rfl⟩ := h
    · rw [eq_of_nnreal_lem_199 top bot hinj]
      exact (aux_le_lem_2767 (hI β) i).1
    · rw [eq_of_nnreal_lem_321 top bot hinj]
      exact (aux_le_lem_2767 (hI β) i).2.2.1
  · push Not at h
    rw [eq_zero_of_nnreal_lem_46 top bot a r h]
    simp

theorem eq_of_nnreal_lem_202 (top bot : B → σ) (hinj : Function.Injective (Sum.elim top bot))
    (a : σ × Fin n → ℝ≥0)
    (hI : ∀ β, aux_sym_437 (fun i => a (top β, i)) fun i => a (bot β, i)) (β : B) (i : Fin n) :
    (a - aux_sym_5493 top bot a) (top β, i) = (a - aux_sym_5493 top bot a) (bot β, i) := by
  rw [Pi.sub_apply, Pi.sub_apply, eq_of_nnreal_lem_199 top bot hinj, eq_of_nnreal_lem_321 top bot hinj]
  exact (aux_le_lem_2767 (hI β) i).2.1.trans (aux_le_lem_2767 (hI β) i).2.2.2.symm

end AuxNs3593

open AuxNs3593

theorem aux_lem_32072 : AuxNs3593 := by
  intro h_step_40271 h_step_5656 h_step_25942 h_step_37416 h_step_16311 h_step_2609 h_step_47995 h_step_27016 h_step_10567 p _ _ W n ζ ξ κ hn hp2 h_step_9502 h_step_54099 h_step_19766 h_step_41516 h_step_40153
  refine h_step_40271 p W n ξ κ ζ h_step_41516 (h_step_5656 p W n ξ κ ζ h_step_41516 ?_)
  intro A σ B _ _ _ _ _ Z w a top bot k N s hU hF hinj hI hN hs
  classical
  have aux_sym_3753 : ∀ x : B × Fin n, ∃ c, WittMatrixZmodStruct ξ κ Z w top bot N s a
      (nnrealDef_65 top bot a x.1 x.2 • nnrealDef_150 (top x.1) (bot x.1) x.2) c := by
    rintro ⟨β, j⟩
    have aux_sym_8036 : top β ≠ bot β := fun h => Sum.inl_ne_inr (@hinj (.inl β) (.inr β) h)
    obtain ⟨c, hc⟩ := h_step_47995 h_step_10567 p W n ζ ξ κ hn hp2 h_step_9502 h_step_54099 h_step_19766 h_step_41516
      (h_step_2609 h_step_10567 h_step_27016 p W n ζ ξ κ hn hp2 h_step_9502 h_step_54099 h_step_19766 h_step_41516 h_step_40153) Z w (top β) (bot β) j
      (insert ((s.coeff 0 : aux_sym_1256.aux_sym_7932 p))
          (Finset.univ.image fun v => ((N v : AuxNs265 p).coeff 0 : aux_sym_1256.aux_sym_7932 p)))
      aux_sym_8036 hU hF
    exact ⟨_, h_step_16311 p W n ξ κ ζ h_step_41516 Z w top bot k N s a β j _ c hU hF hinj hI hc⟩
  choose c hc using aux_sym_3753
  have hsum : ∀ S : Finset (B × Fin n), ∃ d, WittMatrixZmodStruct ξ κ Z w top bot N s a
      (∑ x ∈ S, nnrealDef_65 top bot a x.1 x.2 • nnrealDef_150 (top x.1) (bot x.1) x.2 +
          (a - aux_sym_5493 top bot a)) d := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, zero_add]
      exact ⟨_, h_step_37416 p W n ξ κ ζ h_step_41516 Z w top bot k N s a _ hU hF hinj
          (eq_of_nnreal_lem_202 top bot hinj a hI)⟩
    | insert x S hx ih =>
      obtain ⟨d, hd⟩ := ih
      rw [Finset.sum_insert hx, add_assoc]
      exact ⟨_, h_step_25942 p W n ξ κ ζ h_step_41516 Z w top bot k N s a _ _ _ _ hU hF hinj hN (hc x) hd⟩
  obtain ⟨d, hd⟩ := hsum Finset.univ
  rw [← aux_sym_5493, add_tsub_cancel_of_le (le_of_nnreal_lem_3 top bot hinj a hI)] at hd
  exact ⟨d, hd⟩

end aux_sym_5167.aux_sym_10058.AuxNs4129.AuxStruct209

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129.AuxStruct209
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_5167.aux_sym_10058

namespace AuxNs1200

variable {p : ℕ} [Fact p.Prime] [NeZero p]

omit [NeZero p] in
theorem aux_lem_15481 {A : Type} (t : AuxNs265 p) {w : Matrix Bool A (AuxNs265 p)} (hw : AuxNs564 w) :
    AuxNs564 (matrixDef_12 t w) := by
  unfold AuxNs564 at hw ⊢
  rw [Fintype.linearIndependent_iff] at hw ⊢
  intro g hg
  have row : ∀ α l, (matrixDef_12 t w α l).coeff 0 =
      (w α l).coeff 0 + if α = false then t.coeff 0 * (w true l).coeff 0 else 0 := by
    intro α l
    cases α <;> simp [matrixDef_12, matrixDef_287, WittVector.add_coeff_zero, WittVector.mul_coeff_zero]
  have aux_sym_3958 := hw (fun α => if α then g true + g false * t.coeff 0 else g false) (by
    rw [Fintype.sum_bool] at hg ⊢
    funext l
    have hl := congrFun hg l
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, row] at hl ⊢
    simp only [Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte, add_zero] at hl ⊢
    linear_combination hl)
  intro α
  have h0 := aux_sym_3958 false
  have h1 := aux_sym_3958 true
  cases α
  · simpa using h0
  · simp only [↓reduceIte] at h1
    simp only [Bool.false_eq_true, ↓reduceIte] at h0
    rw [h0, zero_mul, add_zero] at h1
    exact h1

theorem aux_le_lem_5172 {n : ℕ} (j : Fin n) (l : ℕ) :
    aux_sym_5807 (fun i => nnrealDef_161 j (false, i)) l = if l ≤ (j : ℕ) then 1 else 0 := by
  unfold aux_sym_5807 nnrealDef_161
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [Finset.sum_eq_single j (fun i _ hi => by simp [hi]) (by simp)]
  simp

theorem aux_le_lem_4176 {n : ℕ} (j : Fin n) (l : ℕ) :
    aux_sym_5807 (fun i => nnrealDef_161 j (true, i)) l = if l + 1 ≤ (j : ℕ) then 1 else 0 := by
  unfold aux_sym_5807 nnrealDef_161
  simp only [↓reduceIte]
  rcases Nat.eq_zero_or_pos (j : ℕ) with hj | hj
  · rw [Finset.sum_eq_zero (fun i _ => by simp [hj])]
    simp [hj]
  · let i₀ : Fin n := ⟨(j : ℕ) - 1, by omega⟩
    rw [Finset.sum_eq_single i₀ (fun i _ hi => ?_) (by simp)]
    · simp only [show (i₀ : ℕ) = (j : ℕ) - 1 from rfl]
      split_ifs <;> first | rfl | omega
    · have aux_sym_8036 : (i : ℕ) + 1 ≠ j := fun h => hi (Fin.ext (by simp only [i₀]; omega))
      simp [aux_sym_8036]

theorem aux_lem_13554 {n : ℕ} (j : Fin n) :
    aux_sym_437 (fun i => nnrealDef_161 j (false, i)) fun i => nnrealDef_161 j (true, i) := by
  intro l
  rw [aux_le_lem_5172, aux_le_lem_5172, aux_le_lem_4176]
  refine ⟨?_, ?_, ?_⟩ <;> split_ifs <;> first | omega | simp

theorem aux_eq_lem_11295 {n : ℕ} (j : Fin n) (κ : ℝ) :
    AuxNs1028.aux_sym_127 n κ (fun i => nnrealDef_161 j (false, i)) - AuxNs1028.aux_sym_127 n κ
        (fun i => nnrealDef_161 j (true, i)) = κ := by
  have hX : AuxNs1028.aux_sym_127 n κ (fun i => nnrealDef_161 j (false, i)) = ((j : ℕ) + 1) * κ := by
    unfold AuxNs1028.aux_sym_127 nnrealDef_161
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [Finset.sum_eq_single j (fun i _ hi => by simp [hi]) (by simp)]
    simp
  have hY : AuxNs1028.aux_sym_127 n κ (fun i => nnrealDef_161 j (true, i)) = (j : ℕ) * κ := by
    unfold AuxNs1028.aux_sym_127 nnrealDef_161
    simp only [↓reduceIte]
    rcases Nat.eq_zero_or_pos (j : ℕ) with hj | hj
    · rw [Finset.sum_eq_zero (fun i _ => by simp [hj])]
      simp [hj]
    · let i₀ : Fin n := ⟨(j : ℕ) - 1, by omega⟩
      rw [Finset.sum_eq_single i₀ (fun i _ hi => ?_) (by simp)]
      · have e : (i₀ : ℕ) + 1 = j := by simp only [i₀]; omega
        simp only [e, ↓reduceIte, NNReal.coe_one, one_mul]
        rw [← e]; push_cast; ring
      · have aux_sym_8036 : (i : ℕ) + 1 ≠ j := fun h => hi (Fin.ext (by simp only [i₀]; omega))
        simp [aux_sym_8036]
  rw [hX, hY]; ring

theorem eq_of_matrix_zmod_lem_44 {W : aux_sym_1256.zmodPrimeDef_17 p} {n : ℕ} {ζ : AuxNs5297 W n}
    {ξ : matrixZmodNnrealDef_2 W n} {κ : ℝ}
    (hR : MatrixZmodNnrealStruct ζ ξ κ) {A : Type} [Fintype A] [DecidableEq A] (Z : A → aux_sym_1797 → ZMod (p ^ n))
    {w w' : Matrix Bool A (AuxNs265 p)} (j : Fin n) (aux_sym_5944 : AuxNs2909 (fun ω α => Z α ω)) (hw : AuxNs564 w)
    (hw' : AuxNs564 w') :
    aux_sym_2804 (ξ Z w (nnrealDef_161 j)) = aux_sym_2804 (ξ Z w' (nnrealDef_161 j)) := by
  have h := hR.gram Z w (nnrealDef_161 j) (nnrealDef_161 j) aux_sym_5944 hw
  have h' := hR.gram Z w' (nnrealDef_161 j) (nnrealDef_161 j) aux_sym_5944 hw'
  rw [AuxNs3948.aux_sym_2604] at h h'
  rw [← h'] at h
  exact (pow_left_inj₀ (AuxNs3948.aux_sym_6881 _) (AuxNs3948.aux_sym_6881 _) two_ne_zero).1 h

theorem dist_eq_of_nnreal_lem_10 {X : Type*} [MetricSpace X] [aux_sym_10020 X] {c : ℝ≥0} (hc : c ≤ 1) (x : X) :
    dist (c • x) x = (1 - c) * aux_sym_2804 x := by
  have h := aux_sym_10020.dist_nnreal_fld c 1 x
  rw [one_smul] at h
  rw [h, aux_sym_10020.aux_sym_2804, NNReal.coe_one, abs_of_nonpos (by simpa using hc)]
  ring

end AuxNs1200

open AuxNs1200 in
theorem aux_lem_6135 : AuxNs1200 := by
  intro p _ _ W n ζ ξ κ hR hC A _ _ Z w j k N c s aux_sym_5944 hw hN hs hc
  have inj : Function.Injective (Sum.elim (fun _ : Unit => false) fun _ : Unit => true) := by
    rintro (⟨⟩ | ⟨⟩) (⟨⟩ | ⟨⟩) h <;> simp_all
  have law := hC Z w (nnrealDef_161 j) (fun _ : Unit => false) (fun _ => true) k N
    (fun v => c v • ξ Z (matrixDef_12 (N v : AuxNs265 p) w) (nnrealDef_161 j)) s aux_sym_5944 hw inj
    (fun _ => aux_lem_13554 j) hN hs
  have aux_sym_3599 : ∀ t : AuxNs265 p, aux_sym_2804 (ξ Z (matrixDef_12 t w) (nnrealDef_161 j)) =
      aux_sym_2804 (ξ Z w (nnrealDef_161 j)) :=
    fun t => eq_of_matrix_zmod_lem_44 hR Z j aux_sym_5944 (aux_lem_15481 t hw) hw
  refine le_trans (le_of_eq ?_) law
  simp only [Fintype.sum_unique, aux_eq_lem_11295]
  change _ = ∑ v, aux_sym_2804 (ξ Z w (nnrealDef_161 j)) * (aux_sym_2804 (ξ Z w (nnrealDef_161 j)) -
    dist (c v • ξ Z (matrixDef_12 (N v : AuxNs265 p) w) (nnrealDef_161 j))
        (ξ Z (matrixDef_12 (N v : AuxNs265 p) w) (nnrealDef_161 j))) - κ
  simp only [dist_eq_of_nnreal_lem_10 (hc _), aux_sym_3599, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun v _ => ?_
  ring

end aux_sym_5167.aux_sym_10058.AuxNs4129.AuxStruct209

end

end
