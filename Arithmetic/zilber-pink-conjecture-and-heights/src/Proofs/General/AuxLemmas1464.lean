import Proofs.NumberField.NumberFieldMvpolyMatrixLe48
import Proofs.MvPolynomial.MvpolyMatrixFinrank37
import Proofs.MvPolynomial.MvpolyPolyMatrix168
import Proofs.Matrix.MatrixComplexFilter12
import Proofs.NumberField.NumberFieldMvpolyMatrix131

set_option autoImplicit false

noncomputable section
namespace AuxNs893.G
open aux_sym_9078 aux_sym_9078.N aux_sym_3620 aux_sym_3620.G

theorem aux_lem_5457 {g M b : ℕ} (h : AuxNs34 2 g M) (aux_sym_1573 : aux_sym_3620.aux_sym_8606 g M b) : aux_sym_2832.aux_sym_8606 g M (1 / aux_sym_27 g) (aux_sym_1465 g M) := by
  have hg : g ≤ g + 65536 := Nat.le_add_right _ _
  have r1 := aux_lem_17724 (AuxNs34.aux_sym_7269 g) hg
  have aux_sym_3055 := (aux_le_lem_4193 (D := aux_sym_27 g) ((AuxNs34.aux_sym_7269 g).E 1) (aux_sym_8093 1 hg) (by omega)).1
  rw [aux_eq_lem_9873] at aux_sym_3055
  exact ⟨aux_sym_1573.aux_sym_5190, ⟨one_div_pos.2 (Nat.cast_pos.2 (aux_lt_lem_743 g)), fun τ hτ => (aux_sym_1573.red.1 τ hτ).imp fun γ h => aux_sym_1573.red.2.1 _ h⟩,
    aux_sym_1573.base, ⟨_, Nat.cast_pos.2 (Nat.succ_pos _), AuxNs1741.aux_lem_23747 (aux_lt_lem_743 g) (aux_sym_3055.trans h.le) le_rfl⟩, aux_sym_1573.aux_sym_7594⟩

theorem aux_lem_16063 (h : auxDef_6421) {k : ℕ} (hk : 5 ≤ k) : aux_sym_2832.auxDef_13305 k := fun g M l =>
  ⟨_, _, aux_lem_5457 (l.mono (by omega) le_rfl) (h g M (l.mono hk le_rfl))⟩

theorem aux_lem_25843 (h : auxDef_6421) (hq : ∀ g M, 0 < M → ∀ T, T ∈ aux_sym_1465 g M ↔ aux_sym_6091.finsetCardDef_52 T) {g M : ℕ} (l : AuxNs34 6 g M)
    (lc : aux_sym_2832.aux_sym_7288.numberFieldFinrankDef_75 (g + g) M) : aux_sym_2832.aux_sym_7288.Lw g M := by
  have k : ∀ G, AuxNs34 5 G M → ∃ c 𝒯, aux_sym_2832.aux_sym_8606 G M c 𝒯 ∧ ∀ U, U ∈ 𝒯 ↔ aux_sym_6091.finsetCardDef_52 U := fun G l =>
    ⟨_, _, aux_lem_5457 (l.mono (by norm_num) le_rfl) (h G M l), hq G M l.1⟩
  refine ⟨(h g M (l.mono (by norm_num) le_rfl)).dvd, ?_, lc⟩
  rintro G (rfl | rfl)
  exacts [k _ (l.mono (by norm_num) le_rfl), k _ l.aux_decl_394]

structure AuxStruct299 (k : ℕ) : Prop where
  good : aux_sym_2832.auxDef_13305 k
  aux_sym_3079 : aux_sym_2832.auxDef_9830 k
  alg : aux_sym_2832.schemeFinrankDef_2 k
  pair : aux_sym_2832.mvpolyComplexFinsetDef_23 k
  as : aux_sym_2832.complexDistDef_5 k
  aux_sym_6313 : aux_sym_2832.complexSumDef_44 k
  aux_sym_1727 : aux_sym_2832.complexDistDef_22 k
  aux_sym_7230 : aux_sym_2832.auxDef_547 k
  aux_sym_1840 : aux_sym_2832.complexDistDef_10 k
  aux_sym_7633 : aux_sym_2832.aux_sym_7288.sumProdDef_6 k

theorem aux_lem_53 (h : auxDef_6421) (c : aux_sym_5475.Core) (m : aux_sym_5475.AuxNs400) (G : aux_sym_2832.AuxStruct184) (l : aux_sym_2832.aux_sym_3875) (k : aux_sym_2832.aux_sym_6675) (b : aux_sym_2832.aux_sym_10213) {n : ℕ}
    (hn : 5 ≤ n) : AuxStruct299 (n + 1) :=
  have go := aux_lem_16063 h (hn.trans n.le_succ)
  have al := aux_sym_2832.C.aux_lem_31861 G l b.hB1 go b.aux_sym_9596 b.fld_2635 b.aux_sym_1388 b.aux_sym_7630 b.aux_sym_7773 b.aux_sym_10487
  have fa := aux_sym_2832.aux_sym_5475.aux_lem_23208 aux_sym_2832.aux_sym_5475.aux_sym_6674 (aux_sym_2832.aux_sym_5475.aux_lem_14575 c m G l k b) go
  have ju := aux_sym_2832.aux_lem_5334 G l k b (aux_sym_2832.aux_sym_5475.aux_decl_347 c m G l k b).1 go al fa.1
  have aux_sym_7230 := aux_sym_2832.aux_lem_4042 G l b go al
  ⟨go, aux_sym_2832.C.aux_lem_19997 G l b.hB1 go b.aux_sym_9596 b.aux_sym_7773, al, aux_sym_2832.C.aux_lem_11537 G l b.hB1 (aux_lem_16063 h hn) b.aux_sym_9596 b.aux_sym_1388 b.aux_sym_7773, fa.1, fa.2,
    ju, aux_sym_7230, aux_sym_2832.aux_lem_18383 G l b go ju aux_sym_7230, aux_sym_2832.aux_sym_7288.K.aux_lem_31315 _⟩

end AuxNs893.G
