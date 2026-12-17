module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly29
public import Proofs.Polynomial.PolyTraceRingHom4
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceDefs6

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module aux_sym_4157 Polynomial IntermediateField aux_sym_6463.V AuxNs4718
open aux_sym_5167.V.aux_sym_7037
open scoped Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

variable {G : ℕ → ℕ} {hT : AuxStruct81} {s : AuxNs1294} {d b : ℕ} {Ω : Type} {V : AuxNs1083 hT s d Ω}
  {pivot : Fin (auxDef_6044 s.σ.g 4)} {A : ℕ} {c δ : ℝ} {Λ : Set (aux_sym_6423 s)} {o : Ω}
  {h : AuxNs5542 V pivot A c δ o} {D : AuxNs1784 s Λ (V.X o).F}

private theorem matrix_det_eq_lem_92 {α K : Type*} [Fintype α] [DecidableEq α] [Field K] {N B : Matrix α α K}
    (hN : N * B = 1) : N = B.det⁻¹ • B.adjugate := by
  rw [← Matrix.inv_eq_left_inv hN, Matrix.inv_def, Ring.inverse_eq_inv']

private theorem aux_sym_6423.aux_le_lem_6947 {R : Type} [CommRing R] (ν : AuxStruct2 R) (hG : aux_sym_8606 G) (t : aux_sym_6423 s)
    {aux_sym_8689 : auxDef_13761 s.σ.g → R} {aux_sym_4614 : R} (ht : ∀ i, ν.size (aux_sym_8689 i) ≤ b) (hq : ν.size aux_sym_4614 ≤ b) (hA : A ≤ b)
    (c : auxDef_12251 s.σ.g) : ν.size (t.aux_sym_226 A aux_sym_8689 aux_sym_4614 c) ≤ G^[1] b := by
  rcases c with i | _ | _
  · exact ν.aux_le_lem_6902 hG (ν.aux_le_lem_6902 hG (hG.up (i := 0) (ht i) (Nat.zero_le 1)) (ν.aux_sym_32 hG (i := 0) hq hA)) (ν.aux_sym_95 hG)
  · exact ν.aux_le_lem_6902 hG (ν.aux_sym_95 hG) (ν.aux_le_lem_111 hG)
  · exact ν.aux_sym_95 hG

theorem AuxNs5542.AuxNs566.aux_lem_23 (hG : aux_sym_8606 G) (hs : s.AuxNs5898 b) (hd : d ≤ b) (hV : V.AuxNs5898 b) (hA : A ≤ b)
    (hc : c ≤ b) (hD : h.AuxNs566 D) (hΛ : h.aux_sym_4169 = Λ) :
    D.classes.AuxNs5898 (auxDef_12916 _) (aux_sym_1727^[7] G b) ∧
      (∀ f, ∀ z ∈ D.aux_sym_69 (aux_sym_6423.aux_sym_16 Λ A pivot) f,
        (auxDef_6454 (V.X o).F (V.J o)).size z ≤ aux_sym_1727^[7] G b) ∧
      ∀ f, (auxDef_6454 (V.X o).F (V.J o)).size (D.aux_sym_199 (aux_sym_6423.aux_sym_16 Λ A pivot) f) ≤ aux_sym_1727^[7] G b := by
  classical
  set ν := auxDef_6454 (V.X o).F (V.J o)
  have hinv : ∀ x : (V.X o).F, ν.size x⁻¹ = ν.size x := fun x => aux_eq_lem_3499 x
  have h_step_15598 : c * V.J o ≤ b * max 1 (V.J o) := by
    have aux_sym_5952 : 1 ≤ V.J o := (V.X o).aux_le_lem_10575.trans (V.size_le o)
    rw [max_eq_right aux_sym_5952]
    exact mul_le_mul_of_nonneg_right hc (by linarith)
  have hq : ν.size (h.q : (V.X o).F) ≤ b := le_of_log_lem_9 (h.aux_sym_1894.trans h_step_15598)
  have hU : ν.size (h.U : (V.X o).F) ≤ b := le_of_log_lem_9 (h.aux_sym_4943.trans h_step_15598)
  have h_step_44071 : ν.size (h.q : (V.X o).F)⁻¹ ≤ b := (hinv _).trans_le hq
  have aux_sym_9897 : ∀ l c, ν.size (h.aux_sym_226 l c) ≤ G^[1] b := fun l =>
    l.aux_le_lem_6947 ν hG (fun i => (hinv _).trans_le (aux_iff_lem_399.mpr ((h.fld_2064 i).trans h_step_15598))) h_step_44071 hA
  have hε : ∀ f, (aux_sym_6423.aux_sym_16 Λ A pivot).ε f ≤ G^[1] b := fun f =>
    ((aux_sym_6423.aux_sym_16 Λ A pivot).aux_sym_4997 f).trans hG.aux_sym_95
  have hH : aux_sym_8606 (aux_sym_1727^[6] G) := hG.aux_sym_9103 6
  have up : ∀ {x n l : ℕ}, n ≤ 10 ^ 9 → x ≤ G^[n] b → 1 ≤ l → x ≤ aux_sym_1727^[l] G b := fun hn hx hl =>
    hG.aux_le_lem_8421 (k := 1) (by rw [Function.iterate_one]; exact hG.aux_le_lem_498 hn hx) hl
  have aux_sym_4939 : G^[1] b ≤ (aux_sym_1727^[6] G)^[1] b := by
    rw [Function.iterate_one (f := aux_sym_1727^[6] G)]
    exact up (n := 1) (by norm_num) le_rfl (by norm_num)
  have low : ∀ {x n : ℕ}, n ≤ 10 ^ 9 → x ≤ G^[n] b → x ≤ aux_sym_1727^[7] G b := fun hn hx => up hn hx (by norm_num)
  have top : ∀ {x n : ℕ}, n ≤ 10 ^ 9 → x ≤ (aux_sym_1727^[6] G)^[n] b → x ≤ aux_sym_1727^[7] G b := fun hn hx =>
    hG.aux_le_lem_2422 hn hx
  have h_step_24489 : ∀ f η, (D.classes.table f η).AuxNs5898 ν ((aux_sym_1727^[6] G)^[2] b) := fun f η => by
    have hb : b ≤ (aux_sym_1727^[6] G)^[1] b := hH.aux_sym_582 1 b
    have := AuxNs1083.AuxNs5898.aux_decl_225 hG (hs.mono hb) (hd.trans hb) (hV.mono hb) o η
      (fun c => (aux_sym_9897 f.1 c).trans aux_sym_4939) (hD.table f η)
    exact ⟨fun c => hG.aux_le_lem_10429 le_rfl (this.eqn c), fun γ => hG.aux_le_lem_10429 le_rfl (this.trace γ)⟩
  refine ⟨⟨fun _ _ => aux_le_lem_10174 _, fun f η => (h_step_24489 f η).aux_sym_327.mono (top (n := 2) (by norm_num) le_rfl)⟩,
    fun f z hz => ?_, fun f => ?_⟩
  · simp only [AuxNs1784.aux_sym_69, aux_sym_10522.aux_sym_69, AuxNs1363.aux_decl_325, polyCoeffDef_23, coeffDef_19, Set.mem_union,
      Set.mem_insert_iff, Set.mem_iUnion, Set.mem_range] at hz
    rcases hz with ((rfl | ⟨η, -, (⟨c', aux_sym_9412, rfl⟩ | ⟨γ, k, rfl⟩)⟩) | ⟨a, rfl⟩) | ⟨j, rfl⟩
    · rw [hD.aux_sym_4614]
      exact low (n := 2) (by norm_num) (ν.aux_sym_32 hG (hG.up (i := 0) h_step_44071 (Nat.zero_le 1)) (hε f))
    · exact top (n := 4) (by norm_num) (ν.aux_le_lem_10105 hH (ν.aux_decl_80.aux_le_lem_10105 hH ((h_step_24489 f η).eqn c') _) _)
    · exact top (n := 3) (by norm_num) (ν.aux_le_lem_10105 hH ((h_step_24489 f η).trace γ) _)
    · rw [hD.θ]
      have ht : ν.size (h.t ⟨AuxNs175.aux_decl_324 s.σ.g s.σ.two_le, a⟩) ≤ b :=
        aux_iff_lem_399.mpr ((h.fld_2064 _).trans h_step_15598)
      exact low (n := 4) (by norm_num) (ν.aux_le_lem_6902 hG (ν.aux_sym_351 hG (hG.up (i := 0) ht (by norm_num))
        (ν.aux_sym_32 hG (hG.up (i := 0) h_step_44071 (by norm_num)) (hG.aux_le_lem_107 (i := 0) (by norm_num)))) (ν.aux_sym_95 hG))
    · obtain ⟨N, hN⟩ : ∃ N, N * (V.C o).matrixCoeffProdDef (V.f o) f.1 (h.aux_sym_226 f.1) = 1 := by
        rcases (hΛ.symm ▸ f.2 : f.1 ∈ h.aux_sym_4169) with ⟨l, hl⟩ | ⟨v, aux_sym_6589⟩
        · obtain ⟨N, hN, -⟩ := (h.fld_1287 l).inverse
          exact ⟨N, by rw [← hl]; exact hN⟩
        · obtain ⟨N, hN, -⟩ := (h.fld_1580 v).inverse
          exact ⟨N, by rw [← aux_sym_6589]; exact hN⟩
      rw [hD.M f N hN j, matrix_det_eq_lem_92 hN, Matrix.smul_apply, smul_eq_mul]
      have hB : ∀ l a, ν.size ((V.C o).matrixCoeffProdDef (V.f o) f.1 (h.aux_sym_226 f.1) l a) ≤ (aux_sym_1727^[6] G)^[7] b := by
        intro l a
        rw [AuxNs3311.matrixCoeffProdDef, Matrix.of_apply, ← (hD.table f (f.1.line l)).trace]
        exact hH.up (ν.aux_le_lem_10105 hH ((h_step_24489 f _).trace _) _) (by norm_num)
      have hcard : Nat.card (Fin (auxDef_6044 s.σ.g 4)) ≤ (aux_sym_1727^[6] G)^[7] b :=
        hH.card_le_lem_283 (aux_le_lem_10246 hH (hH.aux_sym_224 3 hs.model.aux_sym_2928) (hH.aux_le_lem_107 (i := 1) (by norm_num)))
      have h_step_19525 := ν.aux_sym_351 hH (by rw [hinv]; exact ν.aux_le_lem_104 hH hcard hB) (ν.matrix_le_of_card_lem_3 hH hcard hB pivot j)
      have he : f.1.aux_sym_203 ≤ 1 := (aux_sym_6423.aux_sym_16 Λ A pivot).aux_sym_4997 f
      have h_step_3475 := ν.aux_sym_351 hH (hH.aux_sym_224 12 hU)
        (ν.aux_sym_32 hH (hH.aux_sym_224 11 hq) (hH.aux_le_lem_107 (x := 8 * f.1.aux_sym_203) (i := 9) (by omega)))
      exact top (n := 15) (by norm_num) (ν.aux_sym_351 hH (ν.aux_sym_351 hH h_step_3475 (hH.up ((aux_sym_9897 _ _).trans aux_sym_4939) (by norm_num)))
        (hH.up h_step_19525 (by norm_num)))
  · rw [AuxNs1784.aux_sym_199, hD.aux_sym_7085, hD.aux_sym_4614]
    exact low (n := 3) (by norm_num) (ν.aux_sym_351 hG (hG.up (i := 0) ((hinv _).trans_le hU) (by norm_num))
      (ν.aux_sym_32 hG (hG.up (i := 0) h_step_44071 (Nat.zero_le 1)) (hε f)))

end aux_sym_5167.aux_sym_3096
