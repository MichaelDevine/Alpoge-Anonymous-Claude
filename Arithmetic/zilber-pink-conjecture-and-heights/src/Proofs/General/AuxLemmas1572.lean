import Proofs.Matrix.MatrixDetComplex68
import Proofs.Prime.PrimeMod17
import Proofs.IntermediateField.IntermediateFieldPolyMatrix28
import Proofs.Matrix.MatrixDetLinIndep8
import Proofs.MvPolynomial.MvpolyMatrixDet191
import Proofs.General.AuxLeLemmas206
import Proofs.MvPolynomial.MvpolyMatrixFinrank33
import Proofs.MvPolynomial.MvpolyMatrixComplex63

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.aux_sym_10314
open aux_sym_6671
variable {R : ℕ} {D : AuxStruct54} {y : aux_sym_3583 D.n ℝ} {t : Fin 2 → aux_sym_5046 D.n ℚ}
theorem aux_lem_31222 (h : aux_sym_5021.AuxNs6845 R D y t) : (aux_sym_1100 D y t).p R :=
  let ⟨s, J, j, E, r, A, P, a, b, c, d, e⟩ := h.2.1
  ⟨⟨aux_iff_lem_965.2 s, R, le_rfl, J, j, E, r, A, P, a, b, c, d, e.1, e.2⟩, h.2.2.1, fun i => iff_of_matrix_lem_23.2 (h.2.2.2 i)⟩
theorem aux_lem_725 {s H φ c} (h : aux_sym_5021.AuxNs3941 R D s H φ c) : (aux_sym_4529 H φ c).p R := ⟨aux_iff_lem_965.2 h.2.1, iff_of_matrix_lem_23.2 h.2.2.1, h.2.2.2⟩
theorem aux_lem_12263 (h : aux_sym_5021.aux_sym_2857 R D y t) : aux_sym_10278.aux_sym_2857 D y t ∧ (aux_sym_5085 D y t).p R :=
  let ⟨m, ρ, ψ, a, z, e, d⟩ := h
  ⟨⟨m, ρ, ψ, a, z, e, d.aux_sym_10990.1⟩, aux_lem_31222 d.aux_sym_10990.2, R, le_rfl, m, ρ, ψ, a, z, e, d.aux_sym_10990.1, ⟨aux_lem_31222 d.aux_sym_10990.2, d.sz.1, fun i => iff_of_matrix_lem_23.2 (d.sz.2.1 i),
    iff_of_matrix_lem_23.2 d.sz.2.2.1, iff_of_matrix_lem_23.2 d.sz.2.2.2.1, fun p => d.sz.2.2.2.2.1 p.1 p.2, fun i => iff_of_matrix_lem_23.2 (d.sz.2.2.2.2.2 i)⟩, fun i =>
    let ⟨H, φ, c, y', t', h1, h2, v⟩ := d.sub i
    ⟨H, φ, c, y', t', h1.1, h2.1, ⟨aux_lem_31222 h2, aux_lem_725 h1⟩, fun j => let ⟨H', φ', c', e', g1, g2, aux_sym_8244, aux_sym_10718⟩ := v j
      ⟨H', φ', c', e', g1.1, g2, aux_sym_8244, aux_sym_10718.1, aux_lem_725 g1, iff_of_matrix_lem_23.2 aux_sym_10718.2.1, R, le_rfl, aux_sym_10718.2.2⟩⟩⟩
theorem aux_lem_11244 (aux_sym_1028 : aux_sym_7188.complexDef_243) {F : ℕ → ℕ} (g : AuxStruct114 F) : X.AuxNs3175 (aux_sym_8270 F) := fun n R b l => (aux_sym_7188.aux_sym_5292.aux_le_lem_3557 b aux_sym_1028 l).imp fun _ h =>
  ⟨h.1.trans (((ack_mono_right 6).iterate 18 (J.aux_le_lem_12 g R)).trans (AuxNs4961.aux_le_lem_6760 g (by decide))), h.2⟩
theorem aux_lem_27510 [Sc] {S : aux_sym_10109} (aux_sym_1771 : aux_sym_298.auxDef_11976) (aux_sym_1028 : aux_sym_7188.complexDef_243) (aux_sym_9445 : aux_sym_10278.complexDef_314 S) (aux_sym_5026 : W.auxDef_4220 S) (aux_sym_10261 : aux_sym_6671.auxDef_369) (pr : aux_sym_10278.compactDef_4) (aux_sym_9054 : aux_sym_7188.mvpolyIdealComplexDef_3)
    (aux_sym_3501 : aux_sym_7188.derivationDef_32) (sc : aux_sym_7188.detComplexDerivDef) (aux_sym_7980 : aux_sym_7188.auxDef_6107) (tb : W.measureMvpolyComplexDef) (aux_sym_3836 : aux_sym_7188.auxDef_10081) (aux_sym_6198 : aux_sym_7188.complexDerivDef_6) (em : aux_sym_10278.AuxNs6125) (aux_sym_3644 : aux_sym_10278.AuxNs3214) (zp : aux_sym_7303.AuxNs3440)
    (aux_sym_7835 : aux_sym_6529.AuxNs3148) (fa : aux_sym_10278.AuxNs3305) (aux_sym_1254 : aux_sym_6529.AuxNs2601) : X.aux_sym_10315 (aux_sym_8743 (aux_sym_326 105)) S := by
  rintro D n R ⟨y, t, c⟩ d l
  obtain ⟨cr, z⟩ := aux_lem_12263 c
  have b : aux_sym_6058 R := (aux_iff_lem_965.1 z.1.1.1).1
  have cut : aux_sym_10278.AuxNs200 D y t := let ⟨_, _, _, _, _, _, h⟩ := cr; h.cut
  have m : ∀ k x, Nat.ble k (aux_sym_326 104) = true → aux_sym_8743 k x ≤ aux_sym_8743 (aux_sym_326 104) x := fun k x h => aux_lem_29977 (Nat.le_of_ble_eq_true h) le_rfl
  have m' : ∀ k, Nat.ble k (aux_sym_326 104) = true → aux_sym_8743 k R ≤ aux_sym_8743 (aux_sym_326 104) (aux_sym_8743 (aux_sym_326 104) R) := fun k h => (m k R h).trans (aux_le_lem_2368 _ _)
  have u : ∀ {P : ℕ → Prop} k, Nat.ble k (aux_sym_326 104) = true → (∃ c ≤ aux_sym_8743 k R, P c) → ∃ c ≤ aux_sym_8743 (aux_sym_326 104) (aux_sym_8743 (aux_sym_326 104) R), P c :=
    fun k h => .imp fun _ a => ⟨a.1.trans (m' k h), a.2⟩
  have v : ∀ {P : ℕ → Prop} k, Nat.ble k (aux_sym_326 104) = true → (∃ c ≤ A k R, P c) → ∃ c ≤ aux_sym_8743 (aux_sym_326 104) (aux_sym_8743 (aux_sym_326 104) R), P c :=
    fun k h => .imp fun _ a => ⟨a.1.trans ((aux_sym_4136 k R).trans (m' k h)), a.2⟩
  obtain ⟨c₁, l₁, h⟩ := (zp D y t cr n).aux_sym_249 (R := R) ⟨z, l, trivial⟩
  obtain ⟨w₀, l₂, aux_sym_6643, h⟩ := h.aux_sym_249 (R := R) ⟨z, l, trivial⟩
  obtain ⟨c₂, l₃, e⟩ := (em w₀ aux_sym_6643 D y t cut n).aux_sym_249 (R := aux_sym_8743 (aux_sym_326 104) R) ⟨(aux_sym_1100 D y t).mono z.1 (aux_le_lem_2368 _ _), l.trans (aux_le_lem_2368 _ _), l₂⟩
  obtain ⟨c, lc, h⟩ := aux_sym_7188.T.aux_lem_4255 (w₀ := w₀) (b.trans (m' 0 rfl)) aux_sym_1771 aux_sym_1028 aux_sym_9445 aux_sym_5026 cut (l.trans (m' 0 rfl)) d
    ⟨c₁, le_trans l₁ (aux_le_lem_2368 _ _), aux_sym_6643, fun D ι X t a b c d M w B e f g => let ⟨r, z, w', v, h1, h2, h3, h4, h5⟩ := h D ι X t a b c d M w B e f g
      ⟨r, z, w', v, h1, h2, h3, h4, fun l y a b c d e => (h5 l y a b c d e).imp_right (.imp fun _ x => ⟨x.1, fun i => ⟨(x.2 i).1, (x.2 i).2⟩⟩)⟩⟩
    ⟨c₂, le_trans l₃ (m _ _ rfl), e.aux_sym_6542.elim fun _ x => x⟩
    (u _ rfl (((aux_sym_3644 D y t cut n).aux_sym_249 (R := R) ⟨z.1, l, trivial⟩).imp fun _ x => ⟨x.1, x.2.aux_sym_6542.elim fun _ x => x⟩))
    (u _ rfl (((aux_sym_7835 D y t cut n).aux_sym_249 (R := R) ⟨z.1, l, trivial⟩).imp fun _ x => ⟨x.1, x.2.aux_sym_6542.elim fun _ x => x⟩))
    (v _ rfl (aux_sym_7188.aux_le_lem_8347 b aux_sym_1028 pr l)) (v _ rfl (aux_sym_7188.K.aux_le_lem_6316 b aux_sym_10261 aux_sym_1028 pr aux_sym_9054 aux_sym_3836 aux_sym_6198 l)) (v _ rfl (aux_sym_7188.H.X.aux_le_lem_7715 b aux_sym_10261 aux_sym_1028 pr aux_sym_9054 aux_sym_3501 sc aux_sym_7980 tb aux_sym_3836 aux_sym_6198 l))
    (v _ rfl (aux_sym_7188.aux_sym_5292.aux_le_lem_3557 b aux_sym_1028 l)) (u _ rfl ((fa n).aux_sym_249 (R := R) l)) (u _ rfl ((aux_sym_1254 n).aux_sym_249 (R := R) l))
  refine ⟨c, lc.trans ((aux_sym_4136 99 _).trans ?_), h⟩
  rw [← aux_eq_lem_5506, ← aux_eq_lem_5506]
  exact aux_lem_29977 (Nat.le_of_ble_eq_true rfl) le_rfl
end aux_sym_4729.aux_sym_10314
