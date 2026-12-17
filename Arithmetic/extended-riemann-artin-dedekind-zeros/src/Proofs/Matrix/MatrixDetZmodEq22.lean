module

public import Proofs.Measure.MeasureMatrixZmod11
public import Proofs.Measure.MeasurableMeasureIntegral104
public import Proofs.Measure.MeasurableMeasurePrime6
public import Proofs.Measure.MeasureIntegralZmod12
public import Proofs.Measure.MeasureFinsetCard2
public import Proofs.Measure.MeasureSubgroupTendstoDefs2

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs214.AuxNs543

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 aux_sym_10207.AuxNs829

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W}

theorem det_eq_lem_36 {R : Type*} [CommRing R] (r : ℕ) (s : R) : (matrixDef_314 r s).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular]
  · simp [matrixDef_314]
  · intro i j hij
    simp only [matrixDef_314]
    rw [Nat.choose_eq_zero_of_lt (show (j : ℕ) < i from hij), Nat.cast_zero, zero_mul]

def auxDef_12074 {R : Type*} [CommRing R] (r : ℕ) (s : R) : (Fin (r + 1) → R) ≃ (Fin (r + 1) → R) :=
  (Matrix.toLinearEquiv' (matrixDef_314 r s)
    (Matrix.invertibleOfIsUnitDet _ (by rw [det_eq_lem_36]; exact isUnit_one))).toEquiv

theorem aux_eq_lem_11346 {R : Type*} [CommRing R] (r : ℕ) (s : R) (Z : Fin (r + 1) → R) :
    auxDef_12074 r s Z = aux_sym_8814 s Z := rfl

theorem of_zmod_lem_269 {n r : ℕ} {Z : aux_sym_1797 → Fin (r + 1) → ZMod (p ^ n)} (aux_sym_5944 : AuxNs2909 Z) (s : ZMod (p ^ n)) :
    AuxNs2909 fun ω => aux_sym_8814 s (Z ω) :=
  aux_sym_1069.aux_lem_17925 aux_sym_5944 (auxDef_12074 r s)

theorem aux_lem_30377 {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] {F : aux_sym_1797 → σ → ZMod (p ^ n)}
    (hF : AuxNs2909 F) (α : σ) : AuxNs2909 fun ω => F ω α :=
  ((aux_iff_lem_1763 (E := fun α ω => F ω α)).1 hF).1 α

def zmodDef_252 {n r : ℕ} {𝔅 : Type} (Z : aux_sym_1797 → 𝔅 → Fin (r + 1) → ZMod (p ^ n)) (t : ℤ) :
    aux_sym_1797 → 𝔅 × Fin (r + 1) → ZMod (p ^ n) :=
  fun ω q => aux_sym_8814 (t : ZMod (p ^ n)) (Z ω q.1) q.2

theorem of_zmod_lem_92 {n r : ℕ} {𝔅 : Type} [Fintype 𝔅] [DecidableEq 𝔅]
    {Z : aux_sym_1797 → 𝔅 → Fin (r + 1) → ZMod (p ^ n)} (aux_sym_5944 : AuxNs2909 Z) (t : ℤ) : AuxNs2909 (zmodDef_252 Z t) :=
  aux_sym_1069.aux_lem_17925 aux_sym_5944 ((Equiv.piCongrRight fun _ => auxDef_12074 r (t : ZMod (p ^ n))).trans (Equiv.curry _ _ _).symm)

theorem mem_of_zmod_lem_3 (S : aux_sym_10109 D) {n r : ℕ} {𝔅 : Type} [Fintype 𝔅] [DecidableEq 𝔅]
    {Z : aux_sym_1797 → 𝔅 → Fin (r + 1) → ZMod (p ^ n)} (aux_sym_5944 : AuxNs2909 Z) (T : 𝔅 → aux_decl_584 r) (hT : ∀ β, auxDef_3059 n (T β))
    (t : ℤ) : ∃ ℒ : Set W.M.F, AuxNs938 ℒ ∧ (∀ β, zmodDef_34 S n (T β) (fun ω => Z ω β) t ∈ ℒ) ∧
      ∀ x ∈ ℒ, AuxNs3134 x := by
  have hF := of_zmod_lem_92 aux_sym_5944 t
  obtain ⟨ℒ, h_step_50765, hmem, hN, -⟩ := S.eq_zero_of_zmod_lem_25 (n := n) (E := fun q ω => zmodDef_252 Z t ω q) hF
  refine ⟨ℒ, h_step_50765, fun β => ?_, fun x hx => (hN x hx).2.aux_lem_32935 hF.1⟩
  unfold zmodDef_34 aux_sym_9833.Cone.aux_decl_413
  exact aux_sym_9833.Cone.AuxNs2022.aux_mem_lem_868 h_step_50765 fun i _ => hmem (β, i) _ (aux_sym_9833.Cone.aux_sym_6999 S (hT β i))

theorem eq_zero_of_zmod_lem_18 (S : aux_sym_10109 D) {n r : ℕ} (Z : aux_sym_1797 → Fin (r + 1) → ZMod (p ^ n)) (aux_sym_5944 : AuxNs2909 Z)
    (w : AuxNs269) : zmodDef_159 S n (0 : aux_decl_584 r) Z w = 0 := by
  cases w with
  | none =>
    simp only [zmodDef_159, zmodDef_173, aux_sym_9833.Cone.aux_decl_413]
    exact aux_eq_zero_lem_1626 fun i _ => aux_sym_9833.Cone.aux_eq_zero_lem_1251 S (aux_lem_30377 aux_sym_5944 i)
  | some v =>
    simp only [zmodDef_159, zmodDef_34, aux_sym_9833.Cone.aux_decl_413]
    exact aux_eq_zero_lem_1626 fun i _ => aux_sym_9833.Cone.aux_eq_zero_lem_1251 S (aux_lem_30377 (of_zmod_lem_269 aux_sym_5944 _) i)

theorem of_zmod_finset_lem_23 (S : aux_sym_10109 D) {n r : ℕ} {𝔅 : Type} [Fintype 𝔅] [DecidableEq 𝔅]
    {Z : aux_sym_1797 → 𝔅 → Fin (r + 1) → ZMod (p ^ n)} (aux_sym_5944 : AuxNs2909 Z) (T : 𝔅 → aux_decl_584 r) (hT : ∀ β, auxDef_3059 n (T β))
    (s : Finset 𝔅) (t : ℤ) : AuxNs3134 (aux_sym_4518 s fun β => zmodDef_34 S n (T β) (fun ω => Z ω β) t) := by
  obtain ⟨ℒ, h_step_50765, hmem, h_step_13645⟩ := mem_of_zmod_lem_3 S aux_sym_5944 T hT t
  exact h_step_13645 _ (aux_sym_9833.Cone.AuxNs2022.aux_mem_lem_868 h_step_50765 fun β _ => hmem β)

theorem finset_of_zmod_lem_10 (S : aux_sym_10109 D) {n r : ℕ} {𝔅 : Type} [Fintype 𝔅] [DecidableEq 𝔅]
    {Z : aux_sym_1797 → 𝔅 → Fin (r + 1) → ZMod (p ^ n)} (aux_sym_5944 : AuxNs2909 Z) (T : 𝔅 → aux_decl_584 r) (hT : ∀ β, auxDef_3059 n (T β))
    (β : 𝔅) (t : ℤ) :
    aux_sym_4518 Finset.univ (fun β' => zmodDef_34 S n (T β') (fun ω => Z ω β') t) =
      zmodDef_34 S n (T β) (fun ω => Z ω β) t ⊞₂ aux_sym_4518 (Finset.univ.erase β) fun β' => zmodDef_34 S n (T β') (fun ω => Z ω β') t := by
  obtain ⟨ℒ, h_step_50765, hmem, -⟩ := mem_of_zmod_lem_3 S aux_sym_5944 T hT t
  conv_lhs => rw [← Finset.insert_erase (Finset.mem_univ β)]
  exact aux_sym_9833.Cone.AuxNs2022.eq_of_finset_lem_113 h_step_50765 (Finset.notMem_erase β _) fun i _ => hmem i

end aux_sym_10207.AuxNs214.AuxNs543
