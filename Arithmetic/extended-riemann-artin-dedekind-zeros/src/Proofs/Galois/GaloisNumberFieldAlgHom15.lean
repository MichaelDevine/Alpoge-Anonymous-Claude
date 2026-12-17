module

public import Proofs.Measure.MeasureGaloisNumberField207
public import Proofs.Finset.FinsetEq15
public import Proofs.Galois.GaloisNumberFieldDistLe33
public import Proofs.General.LogLe40
public import Proofs.Galois.GaloisNumberFieldDist16
public import Proofs.Galois.GaloisNumberFieldDistLe32
public import Proofs.Measure.MeasureGaloisNumberField197
public import Proofs.Measure.MeasureFilterDistEqZero3
public import Proofs.Galois.GaloisNumberFieldAlgHomLe40

@[expose] public section

namespace aux_sym_10207.AuxNs404

open aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020
open scoped NNReal

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem card_sum_of_alg_hom_lem_2 (w : AuxNs1686 L) {β : Type} [Fintype β] [DecidableEq β] {σ : β → Type}
    [∀ b, Fintype (σ b)] [∀ b, DecidableEq (σ b)] {sc : AuxStruct286} {q : ∀ b, σ b → ℕ}
    [∀ b α, NeZero (q b α)] {a : ∀ b, σ b → (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    (J : ∀ b α, w.AuxNs3532 sc (q b α) (a b α)) {R ε : ℝ} (D : β → ℝ) (hR : 1 ≤ R) (hε : 0 ≤ ε)
    (hRT : (Fintype.card β : ℝ) * R ≤ sc.T) (hN : (Fintype.card (Σ b, σ b) : ℝ) ≤ sc.T)
    (aux_sym_10160 : w.aux_sym_9065 ^ 10 ≤ sc.T) (hΛ : sc.T ^ 40 ≤ sc.ω.Λ)
    (aux_sym_5952 : ∀ b, AuxNs1108 w (J b) R (D b) ε) :
    AuxNs1108 w (fun p : (Σ b, σ b) => J p.1 p.2) (2 * w.aux_sym_9065 * Fintype.card β * R + 1)
      (∑ b, D b + w.aux_sym_9065 * sc.T ^ 3) (4 * w.aux_sym_9065 * (ε + 1 / sc.T)) := by
  classical
  intro X hX
  have h_step_49552 : 100 ≤ sc.T := sc.aux_sym_5686
  have aux_sym_4786 : 0 < sc.T := by linarith
  have hc : (100 : ℝ) ≤ w.aux_sym_9065 := w.fld_2853.hundred
  have hc0 : 0 ≤ w.aux_sym_9065 := by linarith
  obtain ⟨h_step_45997, hXI⟩ := (aux_iff_lem_1763 (E := X)).mp hX
  let aux_sym_5370 : (∀ p : (Σ b, σ b), aux_sym_8728 w.D (q p.1 p.2)) ≃ (∀ b, ∀ α : σ b, aux_sym_8728 w.D (q b α)) :=
    ⟨fun f b α => f ⟨b, α⟩, fun f p => f p.1 p.2, fun _ => rfl, fun _ => rfl⟩
  let aux_sym_8165 : ∀ b, aux_sym_1797 → ∀ α : σ b, aux_sym_8728 w.D (q b α) := fun b o α => X ⟨b, α⟩ o
  have h_step_35108 : AuxNs2909 fun o (b : β) => aux_sym_8165 b o := aux_sym_1069.aux_lem_17925 hX aux_sym_5370
  obtain ⟨h_step_50981, h_step_36807⟩ := (aux_iff_lem_1763 (E := aux_sym_8165)).mp h_step_35108
  have hD0 : ∀ b, 0 ≤ D b := by
    intro b
    obtain ⟨E, -, -, hE, -⟩ := aux_lem_31689 (∀ α : σ b, aux_sym_8728 w.D (q b α)) ∅
    obtain ⟨y, hy, -⟩ := aux_sym_5952 b (fun α ω => E ω α) hE
    exact le_trans (Ext.aux_sym_5700 _ hy.fin) hy.ht
  let aux_sym_7616 : ∀ b, (aux_sym_1797 → ∀ α : σ b, aux_sym_8728 w.D (q b α)) → w.W.M.F := fun b E =>
    w.algHomNnrealFinsetDef (J b) fun α ω => E ω α
  have h_step_51467 : ∀ b, Eqv (aux_sym_7616 b) := by
    intro b g' E hE
    show g' • aux_sym_4518 Finset.univ _ = aux_sym_4518 Finset.univ _
    rw [eq_of_finset_lem_52]
    congr 1
    funext α
    show g' • aux_sym_4518 Finset.univ _ = aux_sym_4518 Finset.univ _
    rw [eq_of_finset_lem_52]
    congr 1
    funext τ'
    exact (AuxNs1686.AuxStruct96.aux_sym_2841 w (J b α τ').toAuxStruct96).eqv g' (fun ω => E ω α)
      (((aux_iff_lem_1763 (E := fun α ω => E ω α)).mp hE).1 α)
  have h_step_34274 : ∀ b E, AuxNs2909 E → AuxNs3846 (aux_sym_7616 b E) := fun b E hE =>
    (AuxNs1686.aux_lem_27160 w (J b) (fun α ω => E ω α)
      fun α => ((aux_iff_lem_1763 (E := fun α ω => E ω α)).mp hE).1 α).2.2
  have hreg : w.algHomNnrealFinsetDef (fun p : (Σ b, σ b) => J p.1 p.2) X = aux_sym_4518 Finset.univ fun b => aux_sym_7616 b (aux_sym_8165 b) := by
    haveI : w.W.IsDense := w.toExt.aux_lem_6289
    have aux_sym_4296 := AuxNs1686.aux_lem_27160 w (fun p : (Σ b, σ b) => J p.1 p.2) X h_step_45997
    obtain ⟨aux_sym_2312, hK, hmem, -⟩ := aux_mem_lem_1470 hXI (x := fun p => w.aux_sym_8035 (J p.1 p.2) (X p))
      fun p => ⟨(aux_sym_4296.1 p).2, (aux_sym_4296.1 p).1⟩
    exact AuxNs6828.finset_eq_lem_24 hK _ hmem
  rcases isEmpty_or_nonempty (Σ b, σ b) with h_step_7437 | hNe
  ·
    have h0 : w.algHomNnrealFinsetDef (fun p : (Σ b, σ b) => J p.1 p.2) X = 0 := by
      unfold AuxNs1686.algHomNnrealFinsetDef
      rw [Finset.univ_eq_empty, finset_eq_zero_lem_4]
    refine ⟨0, (Ext.IsRat.aux_sym_256 (h := w.toExt)).mono (by positivity)
      (add_nonneg (Finset.sum_nonneg fun b _ => hD0 b) (by positivity)), ?_⟩
    rw [h0, dist_self]
    exact mul_nonneg (by positivity) (Real.sqrt_nonneg _)
  have hK1 : (1 : ℝ) ≤ Fintype.card (Σ b, σ b) := by exact_mod_cast Fintype.card_pos
  haveI : Nonempty β := ⟨(Classical.arbitrary (Σ b, σ b)).1⟩
  have h_step_36862 : (1 : ℝ) ≤ Fintype.card β := by exact_mod_cast Fintype.card_pos
  have h_step_19476 : (Fintype.card β : ℝ) ≤ sc.T := by nlinarith
  set δ : ℝ := 1 / sc.T ^ 2 with h_step_52427
  have hδ : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by
    rw [h_step_52427, div_le_one (by positivity)]; nlinarith
  have h_step_17860 : (Fintype.card β : ℝ) * δ ≤ 1 / 100 := by
    have e : (Fintype.card β : ℝ) * δ = (Fintype.card β : ℝ) / sc.T * (1 / sc.T) := by
      rw [h_step_52427]; field_simp
    have h1 : (Fintype.card β : ℝ) / sc.T ≤ 1 := by rw [div_le_one aux_sym_4786]; exact h_step_19476
    have h2 : 1 / sc.T ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) h_step_49552
    rw [e]
    calc (Fintype.card β : ℝ) / sc.T * (1 / sc.T) ≤ 1 * (1 / 100) :=
          mul_le_mul h1 h2 (by positivity) (by norm_num)
      _ = 1 / 100 := one_mul _
  obtain ⟨g, I, hId, hIn⟩ := h_step_36807.aux_lem_24768
  let aux_sym_2741 : ∀ b, aux_sym_1797 → ∀ α : σ b, aux_sym_8728 w.D (q b α) := fun b => aux_decl_574 g (aux_sym_8165 b)
  have h_step_9699 : ∀ b, AuxNs2909 (aux_sym_2741 b) := fun b => (h_step_50981 b).aux_decl_574 g
  have hy₀ : ∀ b, ∃ y₀, w.IsRat y₀ (w.aux_sym_9065 * R) (D b + w.aux_sym_9065 * R * Real.log (2 * R / δ)) ∧
      dist y₀ (aux_sym_7616 b (aux_sym_2741 b)) ≤ (w.aux_sym_9065 + 1) * (ε * √(Fintype.card (σ b))) + δ ∧ aux_sym_2804 (aux_sym_10645 y₀) ≤ δ :=
    fun b => GaloisNumberFieldNs7.dist_log_le_lem_28 w (h_step_34274 b _ (h_step_9699 b))
      (aux_sym_5952 b (fun α ω => aux_sym_2741 b ω α) (h_step_9699 b)) hR hδ hδ1
  obtain ⟨y, hyR, h_step_33282⟩ := AuxNs6828.dist_finset_le_lem_5 w aux_sym_7616 h_step_51467 h_step_34274
    (fun b => D b + w.aux_sym_9065 * R * Real.log (2 * R / δ))
    (fun b => (w.aux_sym_9065 + 1) * (ε * √(Fintype.card (σ b))) + δ) aux_sym_2741 h_step_9699 hy₀ I hIn hId
  set aux_sym_8586 : ℝ := w.aux_sym_9065 * R + 2 * δ - 2 with h_step_19549
  have h_step_26370 : 1 ≤ aux_sym_8586 := by rw [h_step_19549]; nlinarith
  have key : ∀ b, ∃ aux_sym_5581 : w.W.M.F, w.AuxNs1526 aux_sym_5581 ∧ AuxNs3783 aux_sym_5581 δ (aux_sym_8586 + 2) ∧
      w.aux_decl_136 aux_sym_5581 ≤ D b + w.aux_sym_9065 * R * Real.log (2 * R / δ) ∧ dist aux_sym_5581 (y b) ≤ 2 * δ ∧ |aux_sym_5581.aux_sym_181| ≤ 2 * δ := by
    intro b
    obtain ⟨aux_sym_5581, h1, h2, h3, h4, h5⟩ := (hyR b).aux_decl_82 hδ (R' := aux_sym_8586 + 2) (by rw [h_step_19549]; linarith)
    exact ⟨aux_sym_5581, h1, ⟨h2.1, h2.2.1, h2.2.2⟩, h3, h4, h5⟩
  choose qq hq using key
  set S : ℝ := (Fintype.card β : ℝ) * (aux_sym_8586 + 2) with h_step_38171
  have h_step_23863 := log_list_le_lem w hδ hδ1 h_step_26370 (N := Fintype.card β) (S := S) rfl
    (Finset.univ.toList.map qq) (by simp) (by
      intro x hx
      rw [List.mem_map] at hx
      obtain ⟨i, -, rfl⟩ := hx
      exact ⟨(hq i).1, (hq i).2.1⟩)
  have hsum : ∀ f : w.W.M.F → ℝ, ((Finset.univ.toList.map qq).map f).sum = ∑ b, f (qq b) := fun f => by
    rw [List.map_map]
    exact Finset.sum_map_toList _ _
  have hlen : (Finset.univ.toList.map qq).length = Fintype.card β := by simp
  have hne' : Finset.univ.toList.map qq ≠ [] := by
    simpa using (Finset.univ_nonempty (α := β)).ne_empty
  have hbq : (Finset.univ.toList.map qq).foldr (· ⊞₂ ·) 0 = aux_sym_4518 Finset.univ qq := rfl
  rw [hbq, hlen] at h_step_23863
  obtain ⟨hfin, h_step_6298, h_step_16403⟩ := h_step_23863
  have hm := h_step_6298 hne'
  have hr : aux_sym_1256.aux_sym_740 (aux_sym_4518 Finset.univ qq) S := ⟨hm.2.1, hm.2.2⟩
  have h_step_47938 : |(aux_sym_4518 Finset.univ qq).aux_sym_181| ≤ 2 * Fintype.card β * δ := by
    rw [show (aux_sym_4518 Finset.univ qq).aux_sym_181 = ∑ b, (qq b).aux_sym_181 from of_finset_lem_230 (h := w.toAuxStruct6) _ _]
    calc |∑ b, (qq b).aux_sym_181| ≤ ∑ b, |(qq b).aux_sym_181| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _b : β, 2 * δ := Finset.sum_le_sum fun b _ => (hq b).2.2.2.2
      _ = 2 * Fintype.card β * δ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  let h_step_20693 : w.AuxNs3 := ⟨∅, fun _ => AuxNs423.o, fun p => (w.aux_sym_195 p).aux_eq_zero_lem_1065⟩
  have h_step_24295 : ∀ z : w.W.M.F, w.aux_sym_7532 h_step_20693 z = w.aux_decl_136 z := fun z => by simp [AuxStruct6.aux_sym_7532, h_step_20693]
  have h_step_43670 : w.aux_decl_136 (aux_sym_4518 Finset.univ qq) ≤ ∑ b, D b +
      Fintype.card β * (w.aux_sym_9065 * R * Real.log (2 * R / δ)) +
      Fintype.card β * (w.aux_sym_9065 * S * Real.log (2 * S / δ)) := by
    have h := h_step_16403 h_step_20693
    rw [hsum] at h
    simp only [h_step_24295] at h
    have h2 : ∑ b, w.aux_decl_136 (qq b) ≤ ∑ b, (D b + w.aux_sym_9065 * R * Real.log (2 * R / δ)) :=
      Finset.sum_le_sum fun b _ => (hq b).2.2.1
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h2
    linarith
  have hS' : S = Fintype.card β * (w.aux_sym_9065 * R + 2 * δ) := by rw [h_step_38171, h_step_19549]; ring
  have h_step_4059 := AuxNs6828.log_le_lem_606 h_step_49552 hc aux_sym_10160 hR h_step_36862 hRT h_step_52427 hS'
  have aux_sym_6589 := Ext.IsRat.aux_sym_2728 hfin hr
  refine ⟨g⁻¹ • (aux_sym_4518 Finset.univ qq).aux_sym_2728, AuxNs1686.IsRat.g w (aux_sym_6589.mono ?_ ?_) g⁻¹, ?_⟩
  ·
    have h1 : S ≤ w.aux_sym_9065 * Fintype.card β * R + 2 * Fintype.card β * δ := by rw [hS']; ring_nf; rfl
    have h2 : 0 ≤ w.aux_sym_9065 * Fintype.card β * R := by positivity
    linarith
  · linarith
  · have hB : g • aux_sym_4518 Finset.univ (fun b => aux_sym_7616 b (aux_sym_8165 b)) = aux_sym_4518 Finset.univ fun b => aux_sym_7616 b (aux_sym_2741 b) := by
      rw [eq_of_finset_lem_52]
      congr 1
      funext b
      exact h_step_51467 b g (aux_sym_8165 b) (h_step_50981 b)
    rw [hreg, ← _root_.dist_smul g, smul_inv_smul, hB]
    have h_step_31961 : dist (aux_sym_4518 Finset.univ qq) (aux_sym_4518 Finset.univ y) ≤ 2 * Fintype.card β * δ := by
      calc dist (aux_sym_4518 Finset.univ qq) (aux_sym_4518 Finset.univ y) ≤ ∑ b, dist (qq b) (y b) := dist_sum_le_of_finset_lem_2 _ _ _
        _ ≤ ∑ _b : β, 2 * δ := Finset.sum_le_sum fun b _ => (hq b).2.2.2.1
        _ = 2 * Fintype.card β * δ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    have h_step_46732 : dist (aux_sym_4518 Finset.univ qq).aux_sym_2728 (aux_sym_4518 Finset.univ fun b => aux_sym_7616 b (aux_sym_2741 b)) ≤
        √(∑ b, ((w.aux_sym_9065 + 1) * (ε * √(Fintype.card (σ b))) + δ) ^ 2) + Fintype.card β * δ +
          4 * Fintype.card β * δ := by
      have h1 := dist_triangle (aux_sym_4518 Finset.univ qq).aux_sym_2728 (aux_sym_4518 Finset.univ qq)
        (aux_sym_4518 Finset.univ fun b => aux_sym_7616 b (aux_sym_2741 b))
      have h2 := dist_triangle (aux_sym_4518 Finset.univ qq) (aux_sym_4518 Finset.univ y)
        (aux_sym_4518 Finset.univ fun b => aux_sym_7616 b (aux_sym_2741 b))
      have h3 : dist (aux_sym_4518 Finset.univ qq).aux_sym_2728 (aux_sym_4518 Finset.univ qq) = |(aux_sym_4518 Finset.univ qq).aux_sym_181| :=
        dist_eq_lem_156 (h := w.toAuxStruct6) _
      linarith
    have hsq : ∑ b, ((w.aux_sym_9065 + 1) * (ε * √(Fintype.card (σ b))) + δ) ^ 2 ≤
        2 * (w.aux_sym_9065 + 1) ^ 2 * ε ^ 2 * Fintype.card (Σ b, σ b) + 2 * Fintype.card β * δ ^ 2 := by
      have aux_sym_3753 : ∀ b, ((w.aux_sym_9065 + 1) * (ε * √(Fintype.card (σ b))) + δ) ^ 2 ≤
          2 * (w.aux_sym_9065 + 1) ^ 2 * ε ^ 2 * Fintype.card (σ b) + 2 * δ ^ 2 := by
        intro b
        have hs : √(Fintype.card (σ b) : ℝ) ^ 2 = Fintype.card (σ b) := Real.sq_sqrt (Nat.cast_nonneg _)
        have e : ((w.aux_sym_9065 + 1) * (ε * √(Fintype.card (σ b)))) ^ 2 =
            (w.aux_sym_9065 + 1) ^ 2 * ε ^ 2 * √(Fintype.card (σ b) : ℝ) ^ 2 := by ring
        rw [hs] at e
        nlinarith [sq_nonneg ((w.aux_sym_9065 + 1) * (ε * √(Fintype.card (σ b))) - δ)]
      calc ∑ b, ((w.aux_sym_9065 + 1) * (ε * √(Fintype.card (σ b))) + δ) ^ 2
          ≤ ∑ b, (2 * (w.aux_sym_9065 + 1) ^ 2 * ε ^ 2 * Fintype.card (σ b) + 2 * δ ^ 2) :=
            Finset.sum_le_sum fun b _ => aux_sym_3753 b
        _ = 2 * (w.aux_sym_9065 + 1) ^ 2 * ε ^ 2 * Fintype.card (Σ b, σ b) + 2 * Fintype.card β * δ ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Fintype.card_sigma, Nat.cast_sum,
            Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
    have h_step_1806 := AuxNs6828.aux_le_lem_6833 h_step_49552 hc hε hK1 (Nat.cast_nonneg _) h_step_19476 h_step_52427
      (Finset.sum_nonneg fun b _ => sq_nonneg _) hsq
    linarith

end aux_sym_10207.AuxNs404
