module

public import Proofs.Measure.MeasureMatrixDet23
public import Proofs.Measure.MeasureMatrixZmodLe3
public import Proofs.WittVector.WittMatrixDet24
public import Proofs.General.CardExists
public import Proofs.Measure.MeasureFilterDistEq14
public import Proofs.Measure.MeasureFilterDistEq13
public import Proofs.Measure.MeasureLinIndepZmodEq2
public import Proofs.Measure.MeasureFilterDistExists3
public import Proofs.Measure.MeasureFilterDist28

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs829.MeasureMatrixNs9
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_1256.aux_sym_1069 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355 Matrix aux_sym_10207.AuxNs2450

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} {ξ : matrixZmodNnrealDef_2 W (m + 1)} {Z : Fin (r + 1) → aux_sym_1797 → ZMod (p ^ (m + 1))}
  {c : Fin (r + 1) → ℕ → ℝ≥0}

theorem aux_lem_19868 (hξ : auxDef_1628 S U lam m ξ) (aux_sym_5944 : AuxNs2909 fun ω α => Z α ω) (x : AuxNs265 p) (a) :
    aux_sym_34 (fun ω α => Z α ω) (ξ Z (matrixDef_314 r x) a) := by
  intro g hg
  rw [hξ.2.aux_sym_2144 Z (matrixDef_314 r x) _ g aux_sym_5944
    (aux_sym_10207.AuxNs2450.AuxNs4129.AuxNs100.AuxNs3195.of_matrix_det_lem_2 (by rw [det_eq_lem_36]; exact isUnit_one))]
  have e : (fun α => aux_decl_574 g (Z α)) = Z := by
    funext α ω
    exact congrArg (fun F => F ω α) hg
  rw [e]

theorem aux_le_lem_5748 (hU : IsOpen U) (hUI : U ⊆ aux_decl_165 p) (ok : AuxNs149 p (aux_sym_9676 U) lam) (hξ : auxDef_1628 S U lam m ξ)
    (hc : nnrealDef_51 (m + 1) c) (aux_sym_5944 : AuxNs2909 fun ω α => Z α ω) (x : AuxNs265 p) (B : aux_sym_788) {i : Fin (r + 1)}
    (aux_sym_10077 : ∀ l, l ≠ i → c l = 0) :
    -aux_sym_8858 p (m + 1) (aux_sym_10075 c U) ≤ aux_sym_6129 (ξ Z (matrixDef_314 r x) (aux_decl_62 (m + 1) c)) (B.aux_sym_191 W) := by
  classical
  set F : aux_sym_1797 → Fin (r + 1) → ZMod (p ^ (m + 1)) := fun ω α => Z α ω with h_step_29193
  set f := ξ Z (matrixDef_314 r x) (aux_decl_62 (m + 1) c) with h_step_21895
  have hfix : aux_sym_34 F f := aux_lem_19868 S hξ aux_sym_5944 x _
  obtain ⟨K, hK⟩ := aux_sym_5944.1.aux_decl_574 B.g⁻¹
  have hd : Disjoint B.I (K \ B.I) := Finset.disjoint_sdiff
  have hsplit := AuxNs2796.of_finset_lem_311 B.g hd
  have hneg : B.aux_sym_191 W = (⟨B.g, K \ B.I⟩ : aux_sym_788).top W ⊞₂ (⟨B.g, B.I ∪ (K \ B.I)⟩ : aux_sym_788).aux_sym_191 W :=
    (hsplit.aux_sym_1207 (W := W)).2.2
  have step₁ : aux_sym_6129 f ((⟨B.g, K \ B.I⟩ : aux_sym_788).top W) +
      aux_sym_6129 f ((⟨B.g, B.I ∪ (K \ B.I)⟩ : aux_sym_788).aux_sym_191 W) ≤ aux_sym_6129 f (B.aux_sym_191 W) := by
    rw [hneg]
    exact aux_lem_27896 _ _ _
  have hloc : Loc (aux_decl_574 B.g (aux_sym_9859 (K \ B.I))) := (of_finset_lem_390 _).aux_decl_574 B.g
  have h_step_13645 : AuxNs3134 ((⟨B.g, K \ B.I⟩ : aux_sym_788).top W) := by
    rw [aux_sym_788.aux_sym_155, aux_sym_7913 B.g (of_finset_lem_390 _)]
    exact (aux_sym_9660 hloc).aux_lem_32935 hloc
  have step₂ : 0 ≤ aux_sym_6129 f ((⟨B.g, K \ B.I⟩ : aux_sym_788).top W) := by
    have h := MeasureMatrixNs25.zmod_lem_131 S hU hUI ok hξ hc x
    exact aux_le_lem_4315 h.1 h.2 aux_sym_5944 h_step_13645
  have hIs : (⟨B.g, B.I ∪ (K \ B.I)⟩ : aux_sym_788).Is (aux_decl_574 B.g (aux_sym_9859 (B.I ∪ (K \ B.I)))) := by
    have h₀ : (aux_sym_788.aux_decl_51 (B.I ∪ (K \ B.I))).Is (aux_sym_9859 (B.I ∪ (K \ B.I))) :=
      aux_sym_1069.iff_of_finset_lem_31.2 (eq_of_finset_lem_348 _)
    simpa [aux_sym_788.move, aux_sym_788.aux_decl_51] using aux_sym_1069.aux_lem_25213 h₀ B.g
  have hKL : K ⊆ B.I ∪ (K \ B.I) := fun k hk => by
    by_cases h : k ∈ B.I
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨hk, h⟩)
  have key : ∀ ν ν' : aux_sym_1797, aux_sym_9859 (B.I ∪ (K \ B.I)) ν = aux_sym_9859 (B.I ∪ (K \ B.I)) ν' →
      aux_decl_574 B.g⁻¹ F ν = aux_decl_574 B.g⁻¹ F ν' := by
    intro ν ν' hν
    have h_step_19710 : aux_sym_9859 K ν = aux_sym_9859 K ν' := funext fun k => congrFun hν ⟨k.1, hKL k.2⟩
    rw [← eq_of_finset_lem_437 hK ν, ← eq_of_finset_lem_437 hK ν', h_step_19710]
  have h_step_50040 : auxDef_10189 F (aux_decl_574 B.g (aux_sym_9859 (B.I ∪ (K \ B.I)))) := by
    intro ω ω' hω
    calc F ω = aux_decl_574 B.g (aux_decl_574 B.g⁻¹ F) ω := by rw [aux_eq_lem_2021]
      _ = aux_decl_574 B.g⁻¹ F (B.g.1.symm ω) := rfl
      _ = aux_decl_574 B.g⁻¹ F (B.g.1.symm ω') := key _    _ hω
      _ = aux_decl_574 B.g (aux_decl_574 B.g⁻¹ F) ω' := rfl
      _ = F ω' := by rw [aux_eq_lem_2021]
  have h_step_23016 : (⟨B.g, B.I ∪ (K \ B.I)⟩ : aux_sym_788).aux_sym_7508 f := (hfix.mono h_step_50040).on hIs.ge
  have h_step_24877 : aux_sym_6129 f ((⟨B.g, B.I ∪ (K \ B.I)⟩ : aux_sym_788).top W) +
      aux_sym_6129 f ((⟨B.g, B.I ∪ (K \ B.I)⟩ : aux_sym_788).aux_sym_191 W) = 0 :=
    ((aux_sym_788.aux_sym_2786 (W := W) _).aux_sym_6701 _).1 (aux_sym_788.aux_lem_21342 h_step_23016)
  have h_step_2853 : AuxNs2909 (aux_decl_574 B.g (aux_sym_9859 (B.I ∪ (K \ B.I)))) := (of_finset_lem_335 _).aux_decl_574 B.g
  have h_step_44203 : aux_sym_6129 f ((⟨B.g, B.I ∪ (K \ B.I)⟩ : aux_sym_788).top W) ≤ aux_sym_8858 p (m + 1) (aux_sym_10075 c U) := by
    rw [hIs.top, aux_sym_876]
    obtain ⟨k, Y, hind, h₁, h₂⟩ := aux_sym_9833.Cone.aux_exists_lem_99 h_step_2853 aux_sym_5944 h_step_50040
    rw [aux_eq_lem_12077 h₂ h₁]
    exact MeasureMatrixNs43.aux_le_lem_7864 S hU hUI ok hξ hc aux_sym_5944 x hind aux_sym_10077
  linarith

def nnrealFinsetDef_10 (s : Finset (Fin (r + 1))) (c : Fin (r + 1) → ℕ → ℝ≥0) : Fin (r + 1) → ℕ → ℝ≥0 :=
  fun l k => if l ∈ s then c l k else 0

omit [NeZero p] [W.IsDense] in
theorem of_finset_lem_369 {n : ℕ} (hc : nnrealDef_51 n c) (s : Finset (Fin (r + 1))) : nnrealDef_51 n (nnrealFinsetDef_10 s c) := by
  refine ⟨fun l a b hab => ?_, fun l j hj => ?_⟩
  · by_cases h : l ∈ s
    · simpa [nnrealFinsetDef_10, h] using hc.1 l hab
    · simp [nnrealFinsetDef_10, h]
  · by_cases h : l ∈ s <;> simp [nnrealFinsetDef_10, h, hc.2 l j hj]

omit [NeZero p] [W.IsDense] in
theorem eq_of_finset_lem_86 {n : ℕ} {j : Fin (r + 1)} {s : Finset (Fin (r + 1))} (hj : j ∉ s) :
    aux_decl_62 n (nnrealFinsetDef_10 (insert j s) c) = aux_decl_62 n (nnrealFinsetDef_10 {j} c) + aux_decl_62 n (nnrealFinsetDef_10 s c) := by
  funext q
  simp only [aux_decl_62, nnrealFinsetDef_10, Pi.add_apply, Finset.mem_insert, Finset.mem_singleton]
  by_cases h1 : q.1 = j
  · subst h1
    simp [hj]
  · by_cases h2 : q.1 ∈ s <;> simp [h1, h2]

omit [NeZero p] [W.IsDense] in
theorem nnreal_eq_zero_lem_13 {n : ℕ} : aux_sym_9833.Cone.aux_sym_127 p n (0 : ℕ → ℝ → ℝ≥0) = 0 := by
  unfold aux_sym_9833.Cone.aux_sym_127
  refine Finset.sum_eq_zero fun k _ => ?_
  have h : aux_sym_9833.aux_sym_23 p ((0 : ℕ → ℝ → ℝ≥0) k) = 0 := by
    funext μ
    simp [aux_sym_9833.aux_sym_23]
  rw [h]
  simp [integralPrimeNnrealDef_3]

omit [NeZero p] [W.IsDense] in
theorem eq_of_finset_lem_115 {n : ℕ} {j : Fin (r + 1)} {s : Finset (Fin (r + 1))} (hj : j ∉ s) :
    aux_sym_8858 p n (aux_sym_10075 (nnrealFinsetDef_10 (insert j s) c) U) = aux_sym_8858 p n (aux_sym_10075 (nnrealFinsetDef_10 {j} c) U) + aux_sym_8858 p n (aux_sym_10075 (nnrealFinsetDef_10 s c) U) := by
  unfold aux_sym_8858
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases h1 : l = j
  · subst h1
    have z₁ : aux_sym_10075 (nnrealFinsetDef_10 s c) U l = 0 := by
      funext k μ
      simp [aux_sym_10075, nnrealFinsetDef_10, hj]
    have z₂ : aux_sym_10075 (nnrealFinsetDef_10 (insert l s) c) U l = aux_sym_10075 (nnrealFinsetDef_10 {l} c) U l := by
      funext k μ
      simp [aux_sym_10075, nnrealFinsetDef_10]
    rw [z₁, z₂, nnreal_eq_zero_lem_13, add_zero]
  · have z₁ : aux_sym_10075 (nnrealFinsetDef_10 {j} c) U l = 0 := by
      funext k μ
      simp [aux_sym_10075, nnrealFinsetDef_10, h1]
    have z₂ : aux_sym_10075 (nnrealFinsetDef_10 (insert j s) c) U l = aux_sym_10075 (nnrealFinsetDef_10 s c) U l := by
      funext k μ
      simp [aux_sym_10075, nnrealFinsetDef_10, h1]
    rw [z₁, z₂, nnreal_eq_zero_lem_13, zero_add]

theorem aux_le_lem_7148 (hU : IsOpen U) (hUI : U ⊆ aux_decl_165 p) (ok : AuxNs149 p (aux_sym_9676 U) lam) (hξ : auxDef_1628 S U lam m ξ)
    (hc : nnrealDef_51 (m + 1) c) (aux_sym_5944 : AuxNs2909 fun ω α => Z α ω) (x : AuxNs265 p) (B : aux_sym_788) :
    -aux_sym_8858 p (m + 1) (aux_sym_10075 c U) ≤ aux_sym_6129 (ξ Z (matrixDef_314 r x) (aux_decl_62 (m + 1) c)) (B.aux_sym_191 W) := by
  have hframe : AuxNs564 (matrixDef_314 r x) :=
    aux_sym_10207.AuxNs2450.AuxNs4129.AuxNs100.AuxNs3195.of_matrix_det_lem_2 (by rw [det_eq_lem_36]; exact isUnit_one)
  have key : ∀ s : Finset (Fin (r + 1)), -aux_sym_8858 p (m + 1) (aux_sym_10075 (nnrealFinsetDef_10 s c) U) ≤
      aux_sym_6129 (ξ Z (matrixDef_314 r x) (aux_decl_62 (m + 1) (nnrealFinsetDef_10 s c))) (B.aux_sym_191 W) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      exact aux_le_lem_5748 S hU hUI ok hξ (of_finset_lem_369 hc ∅) aux_sym_5944 x B (i := 0) fun l _ => by
        funext k
        simp [nnrealFinsetDef_10]
    | insert j s hj ih =>
      have h1 := aux_le_lem_5748 S hU hUI ok hξ (of_finset_lem_369 hc {j}) aux_sym_5944 x B (i := j) fun l hl => by
        funext k
        simp [nnrealFinsetDef_10, hl]
      have h2 := aux_lem_27896 (B.aux_sym_191 W) (ξ Z (matrixDef_314 r x) (aux_decl_62 (m + 1) (nnrealFinsetDef_10 {j} c)))
        (ξ Z (matrixDef_314 r x) (aux_decl_62 (m + 1) (nnrealFinsetDef_10 s c)))
      rw [aux_sym_876 (B.aux_sym_191 W), aux_sym_876 (B.aux_sym_191 W), aux_sym_876 (B.aux_sym_191 W)] at h2
      have aux_sym_1264 : ξ Z (matrixDef_314 r x) (aux_decl_62 (m + 1) (nnrealFinsetDef_10 {j} c) + aux_decl_62 (m + 1) (nnrealFinsetDef_10 s c)) =
          ξ Z (matrixDef_314 r x) (aux_decl_62 (m + 1) (nnrealFinsetDef_10 {j} c)) ⊞₂ ξ Z (matrixDef_314 r x) (aux_decl_62 (m + 1) (nnrealFinsetDef_10 s c)) :=
        hξ.2.add Z (matrixDef_314 r x) (aux_decl_62 (m + 1) (nnrealFinsetDef_10 {j} c)) (aux_decl_62 (m + 1) (nnrealFinsetDef_10 s c)) aux_sym_5944 hframe
      rw [eq_of_finset_lem_86 hj, eq_of_finset_lem_115 hj, aux_sym_1264]
      linarith
  have e : nnrealFinsetDef_10 Finset.univ c = c := by
    funext l k
    simp [nnrealFinsetDef_10]
  simpa [e] using key Finset.univ

end aux_sym_10207.AuxNs829.MeasureMatrixNs9
