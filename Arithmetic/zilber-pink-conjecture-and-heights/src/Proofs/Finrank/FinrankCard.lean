import Proofs.Matrix.MatrixDetRingHom42
import Proofs.Matrix.MatrixComplexFilterMem
import Proofs.Matrix.MatrixDetTraceMem2
import Proofs.MvPolynomial.MvpolyMatrixDet211
import Proofs.Matrix.MatrixSubmoduleSubmonoidLe
import Proofs.MvPolynomial.MvpolyMatrixSubmodule50
import Proofs.MvPolynomial.MvpolyMatrixComplexLe16

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.H.G
open aux_sym_6671 aux_sym_6671.H aux_sym_6671.aux_sym_4730 aux_sym_4729.K aux_sym_5800 Ab
theorem aux_decl_137 : auxDef_4819 := fun ch aux_sym_1524 lv aux_sym_10256 aux_sym_5791 aux_sym_5655 aux_sym_6077 aux_sym_8744 D R c₀ h l => by
  have z := aux_sym_5578 h
  have b := AuxNs4961.aux_sym_7269 h.aux_sym_7269 (j := 6)
  have le : ∀ {P : ℕ → Prop} {c}, P c → c ≤ (aux_sym_10768 b).aux_sym_326 99 → Le R 120 P := fun p q => ⟨_, q.trans (AuxNs4961.aux_eq_lem_6854.le.trans (AuxNs4961.aux_le_lem_8047 (by decide))), p⟩
  have := z.aux_sym_6
  have := z.dt
  have : aux_sym_2733 (aux_sym_10768 b) c₀ 0 := ⟨AuxNs4961.aux_sym_151 (j := 6) l⟩
  obtain ⟨g, g1, g2⟩ := aux_decl_580 (aux_sym_8744 (Fin D.n × Fin D.n) _ (AuxNs4961.aux_sym_7269 b (j := 1)) (aux_sym_5 (aux_sym_10768 b) _ 1))
  have : aux_sym_2733 (aux_sym_10768 b) g 9 := ⟨g1.trans (AuxNs4961.aux_eq_lem_6854.le.trans (AuxNs4961.aux_le_lem_8047 (by decide)))⟩
  have : aux_sym_2733 (aux_sym_10768 b) (Module.finrank ℝ (aux_sym_5046 D.n ℝ) + 2 * (Fintype.card (Fin D.n) + 2)) 9 := ⟨by
    rw [Module.finrank_matrix, Module.finrank_self]; exact aux_sym_5 _ _ _⟩
  obtain ⟨u, u1, aux_sym_8753⟩ := z.us
  have : aux_sym_2733 (aux_sym_10768 b) u 0 := ⟨u1⟩
  obtain ⟨e, _, e2⟩ := aux_lem_29212 z
  obtain ⟨p, _, p2⟩ := aux_lem_24215 lv z
  obtain ⟨t, _, t2⟩ := aux_lem_17404 z
  obtain ⟨n, _, aux_sym_6544⟩ := aux_lem_12317 (s := aux_sym_10768 b) lv (aux_lem_8975 D) g2
  obtain ⟨k, _, aux_sym_5555⟩ := aux_lem_17172 (s := aux_sym_10768 b) (c₀ := c₀) aux_sym_10256 aux_sym_6077 e2 (aux_lem_17198 aux_sym_8753) p2 (aux_lem_9809 ch aux_sym_1524 z) aux_sym_6544
  exact ⟨le e2 (aux_sym_5 _ _ _), le (aux_lem_8975 D) (aux_sym_5 _ _ _), le (aux_lem_30177 g2) (aux_sym_5 _ _ _), le (aux_lem_23887 lv aux_sym_2347 aux_lem_16277 (aux_lem_8975 D) t2) (aux_sym_5 _ _ _),
    le (aux_lem_3543 lv aux_sym_5791 aux_sym_5655 (AuxNs2096.det_lem_52 D)) (aux_sym_5 _ _ _), le (aux_lem_17198 aux_sym_8753) (aux_sym_5 _ _ _), le aux_sym_5555 (aux_sym_5 _ _ _)⟩
end aux_sym_4729.H.G
