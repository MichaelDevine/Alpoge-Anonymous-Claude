module

public import Proofs.Measure.MeasureMatrixZmod11
public import Proofs.Submodule.SubmodulePrimeFilterDefs2
public import Proofs.Measure.MeasureMatrixDetEq8
public import Proofs.Measure.MeasureMatrixDet17
public import Proofs.Matrix.MatrixDetFinsetMem
public import Proofs.Measure.MeasurableMeasureIntegrable73
public import Proofs.Measure.MeasureIntegralPolyEq3

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs829.AuxNs668
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355 aux_sym_10033

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D) {r n : ℕ}
  {Z : aux_sym_1797 → Fin (r + 1) → ZMod (p ^ n)}

open Classical in
def zmodDef_117 (U : Set ℝ) (Z : aux_sym_1797 → Fin (r + 1) → ZMod (p ^ n)) (v₁ v₂ : OnePoint (ZMod p))
    (ℓ : OnePoint (ZMod p) → AuxNs269) (v : OnePoint (ZMod p)) : W.M.F :=
  if v = v₁ ∨ v = v₂ then zmodDef_159 S n (auxDef_280 r n (aux_sym_9676 U)) Z (ℓ v) else 0


omit [Fact p.Prime] [W.IsDense] in
private theorem of_nnreal_lem_348 (γ : ℝ → ℝ≥0) : AuxNs3837 p (auxDef_280 r n γ) := by
  intro i j μ _
  simp only [auxDef_280, Pi.smul_apply]
  exact nsmul_le_nsmul_left zero_le (by simp; omega)

omit [Fact p.Prime] [W.IsDense] in
private theorem of_nnreal_lem_97 (γ : ℝ → ℝ≥0) : AuxNs3837 p (aux_sym_10817 r n γ) := by
  intro _ j μ _
  simp [aux_sym_10817]

omit [Fact p.Prime] [W.IsDense] in
private theorem of_nnreal_lem_91 (γ : ℝ → ℝ≥0) : auxDef_11061 p (aux_sym_10817 r n γ) := by
  intro _ j μ _
  simp [aux_sym_10817]

private theorem of_nnreal_lem_437 {a : ℕ → ℝ → ℝ≥0} (ha : aux_sym_9833.AuxNs5949 n a) (k : ℕ) : aux_sym_9833.AuxNs5949 n (k • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  refine ⟨fun m => ?_, ⟨k • B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm' => ?_⟩
  · simpa [Pi.smul_apply] using (hm m).const_smul k
  · simp only [Pi.smul_apply]
    exact nsmul_le_nsmul_right (hB m μ) k
  · simp only [Pi.smul_apply]
    exact nsmul_le_nsmul_right (hd m μ) k
  · simp [hz m hm']

private theorem aux_lem_3949 (hW : aux_sym_9833.auxDef_5356) {U : Set ℝ} (hUo : IsOpen U) (hUI : U ⊆ aux_decl_165 p) :
    auxDef_3059 n (auxDef_280 r n (aux_sym_9676 U)) := fun _ =>
  of_nnreal_lem_437 (aux_sym_9833.Cone.AuxNs2527.of_measurable_lem_19 hW hUo.measurableSet hUI le_rfl) _

private theorem aux_lem_20341 (hW : aux_sym_9833.auxDef_5356) {U : Set ℝ} (hUo : IsOpen U) (hUI : U ⊆ aux_decl_165 p) :
    auxDef_3059 n (aux_sym_10817 r n (aux_sym_9676 U)) := fun _ =>
  of_nnreal_lem_437 (aux_sym_9833.Cone.AuxNs2527.of_measurable_lem_19 hW hUo.measurableSet hUI le_rfl) _

private theorem eq_of_nnreal_lem_12 (γ : ℝ → ℝ≥0) : auxDef_280 r n γ + auxDef_280 r n γ ∘ Fin.rev = aux_sym_10817 r n γ := by
  funext i
  simp only [Pi.add_apply, Function.comp_apply, auxDef_280, aux_sym_10817, Fin.val_rev, ← add_nsmul]
  congr 1
  have := i.isLt
  omega

private theorem eq_of_nnreal_lem_172 (γ : ℝ → ℝ≥0) : auxDef_280 r n γ ∘ Fin.rev + auxDef_280 r n γ = aux_sym_10817 r n γ := by
  funext i
  simp only [Pi.add_apply, Function.comp_apply, auxDef_280, aux_sym_10817, Fin.val_rev, ← add_nsmul]
  congr 1
  have := i.isLt
  omega


omit [Fact p.Prime] [W.IsDense] in
private theorem aux_eq_lem_11112 (x : Fin (r + 1) → ZMod (p ^ n)) : aux_sym_8814 ((0 : ℤ) : ZMod (p ^ n)) x = x := by
  simp [aux_sym_8814, aux_eq_lem_9915]

private theorem eq_of_zmod_lem_65 {a b : aux_decl_584 r} (ha : auxDef_3059 n a) (hb : auxDef_3059 n b)
    {F : aux_sym_1797 → Fin (r + 1) → ZMod (p ^ n)} (hF : AuxNs2909 F) :
    aux_sym_9833.Cone.aux_decl_413 S n (a + b) F = aux_sym_9833.Cone.aux_decl_413 S n a F ⊞₂ aux_sym_9833.Cone.aux_decl_413 S n b F := by
  have h := aux_eq_lem_12746 S ha hb hF (some 0)
  simp only [zmodDef_159, zmodDef_34, aux_eq_lem_11112] at h
  exact h

private theorem of_zmod_lem_141 (hW : aux_sym_9833.auxDef_5356) {U : Set ℝ} (hUo : IsOpen U) (hUI : U ⊆ aux_decl_165 p)
    {F : aux_sym_1797 → Fin (r + 1) → ZMod (p ^ n)} (hF : AuxNs2909 F) :
    aux_sym_9833.Cone.aux_decl_413 S n (auxDef_280 r n (aux_sym_9676 U)) F ⊞₂ aux_sym_9833.Cone.aux_decl_413 S n (auxDef_280 r n (aux_sym_9676 U) ∘ Fin.rev) F =
        aux_sym_9833.Cone.aux_decl_413 S n (aux_sym_10817 r n (aux_sym_9676 U)) F ∧
      aux_sym_9833.Cone.aux_decl_413 S n (auxDef_280 r n (aux_sym_9676 U) ∘ Fin.rev) F ⊞₂ aux_sym_9833.Cone.aux_decl_413 S n (auxDef_280 r n (aux_sym_9676 U)) F =
        aux_sym_9833.Cone.aux_decl_413 S n (aux_sym_10817 r n (aux_sym_9676 U)) F := by
  have hU := aux_lem_3949 (n := n) (r := r) hW hUo hUI
  have h_step_7080 : auxDef_3059 n (auxDef_280 r n (aux_sym_9676 U) ∘ Fin.rev) := fun i => hU (Fin.rev i)
  constructor
  · rw [← eq_of_zmod_lem_65 S hU h_step_7080 hF, eq_of_nnreal_lem_12]
  · rw [← eq_of_zmod_lem_65 S h_step_7080 hU hF, eq_of_nnreal_lem_172]

open Matrix in
private theorem aux_eq_lem_5870 (hW : aux_sym_9833.auxDef_5356) (aux_sym_5944 : AuxNs2909 Z) {U : Set ℝ} (hUo : IsOpen U) (hUI : U ⊆ aux_decl_165 p)
    {u v : AuxNs269} (huv : u.aux_sym_205 p ≠ v.aux_sym_205 p) :
    zmodDef_159 S n (auxDef_280 r n (aux_sym_9676 U)) Z u ⊞₂ zmodDef_159 S n (auxDef_280 r n (aux_sym_9676 U)) Z v = zmodDef_34 S n (aux_sym_10817 r n (aux_sym_9676 U)) Z 0 := by
  have hU := aux_lem_3949 (n := n) (r := r) hW hUo hUI
  have h_step_7080 : auxDef_3059 n (auxDef_280 r n (aux_sym_9676 U) ∘ Fin.rev) := fun i => hU (Fin.rev i)
  have hV := aux_lem_20341 (n := n) (r := r) hW hUo hUI
  have hfU := of_nnreal_lem_348 (p := p) (r := r) (n := n) (aux_sym_9676 U)
  have h_step_11437 := AuxNs1417.aux_lem_6454 hfU
  rcases u with _ | a <;> rcases v with _ | b
  · exact absurd rfl huv
  ·
    obtain ⟨T₂, h1, aux_sym_10464, h_step_55018⟩ := matrix_eq_lem_206 r (b : ZMod (p ^ n))
    have hF := AuxNs1417.of_zmod_lem_269 aux_sym_5944 (b : ZMod (p ^ n))
    have eZ : Z = fun ω => T₂ *ᵥ aux_sym_8814 (b : ZMod (p ^ n)) (Z ω) := by
      funext ω
      rw [aux_sym_8814, Matrix.mulVec_mulVec, ← h1, Matrix.one_mulVec]
    have hx : zmodDef_159 S n (auxDef_280 r n (aux_sym_9676 U)) Z none =
        aux_sym_9833.Cone.aux_decl_413 S n (auxDef_280 r n (aux_sym_9676 U) ∘ Fin.rev) fun ω => aux_sym_8814 (b : ZMod (p ^ n)) (Z ω) := by
      show aux_sym_9833.Cone.aux_decl_413 S n (auxDef_280 r n (aux_sym_9676 U) ∘ Fin.rev) Z = _
      conv_lhs => rw [eZ]
      exact eq_of_matrix_zmod_lem_78 S h_step_7080 h_step_11437 aux_sym_10464 h_step_55018 hF
    rw [hx]
    show _ ⊞₂ aux_sym_9833.Cone.aux_decl_413 S n (auxDef_280 r n (aux_sym_9676 U)) (fun ω => aux_sym_8814 (b : ZMod (p ^ n)) (Z ω)) = _
    rw [(of_zmod_lem_141 S hW hUo hUI hF).2]
    exact aux_eq_lem_5180 S hV (of_nnreal_lem_91 _) aux_sym_5944 b
  ·
    obtain ⟨T₂, h1, aux_sym_10464, h_step_55018⟩ := matrix_eq_lem_206 r (a : ZMod (p ^ n))
    have hF := AuxNs1417.of_zmod_lem_269 aux_sym_5944 (a : ZMod (p ^ n))
    have eZ : Z = fun ω => T₂ *ᵥ aux_sym_8814 (a : ZMod (p ^ n)) (Z ω) := by
      funext ω
      rw [aux_sym_8814, Matrix.mulVec_mulVec, ← h1, Matrix.one_mulVec]
    have hx : zmodDef_159 S n (auxDef_280 r n (aux_sym_9676 U)) Z none =
        aux_sym_9833.Cone.aux_decl_413 S n (auxDef_280 r n (aux_sym_9676 U) ∘ Fin.rev) fun ω => aux_sym_8814 (a : ZMod (p ^ n)) (Z ω) := by
      show aux_sym_9833.Cone.aux_decl_413 S n (auxDef_280 r n (aux_sym_9676 U) ∘ Fin.rev) Z = _
      conv_lhs => rw [eZ]
      exact eq_of_matrix_zmod_lem_78 S h_step_7080 h_step_11437 aux_sym_10464 h_step_55018 hF
    rw [hx]
    show aux_sym_9833.Cone.aux_decl_413 S n (auxDef_280 r n (aux_sym_9676 U)) (fun ω => aux_sym_8814 (a : ZMod (p ^ n)) (Z ω)) ⊞₂ _ = _
    rw [(of_zmod_lem_141 S hW hUo hUI hF).1]
    exact aux_eq_lem_5180 S hV (of_nnreal_lem_91 _) aux_sym_5944 a
  ·
    have hab : ((a : ℤ) : ZMod p) ≠ (b : ZMod p) := fun h => huv (by simp [AuxNs269.aux_sym_205, h])
    obtain ⟨C, T₁, T₂, hC, h1, h2, aux_sym_9572, h_step_20074, aux_sym_10464, h_step_55018⟩ :=
      matrix_det_eq_lem_5 r (a : ZMod (p ^ n)) (b : ZMod (p ^ n)) (MeasureMatrixNs14.zmod_lem_49 hab)
    have hF := AuxNs1417.of_matrix_det_lem_47 aux_sym_5944 hC
    have aux_sym_8738 : (fun ω => aux_sym_8814 (b : ZMod (p ^ n)) (Z ω)) = fun ω => T₁ *ᵥ (C *ᵥ Z ω) := by
      funext ω
      rw [aux_sym_8814, h1, Matrix.mulVec_mulVec]
    have aux_sym_10896 : (fun ω => aux_sym_8814 (a : ZMod (p ^ n)) (Z ω) ∘ Fin.rev) = fun ω => T₂ *ᵥ (C *ᵥ Z ω) := by
      funext ω
      rw [Matrix.mulVec_mulVec, ← h2]
      rfl
    have aux_sym_7898 : zmodDef_159 S n (auxDef_280 r n (aux_sym_9676 U)) Z (some b) = aux_sym_9833.Cone.aux_decl_413 S n (auxDef_280 r n (aux_sym_9676 U)) fun ω => C *ᵥ Z ω := by
      show aux_sym_9833.Cone.aux_decl_413 S n (auxDef_280 r n (aux_sym_9676 U)) (fun ω => aux_sym_8814 (b : ZMod (p ^ n)) (Z ω)) = _
      rw [aux_sym_8738]
      exact eq_of_matrix_zmod_lem_79 S hU hfU aux_sym_9572 h_step_20074 hF
    have xa : zmodDef_159 S n (auxDef_280 r n (aux_sym_9676 U)) Z (some a) =
        aux_sym_9833.Cone.aux_decl_413 S n (auxDef_280 r n (aux_sym_9676 U) ∘ Fin.rev) fun ω => C *ᵥ Z ω := by
      show aux_sym_9833.Cone.aux_decl_413 S n (auxDef_280 r n (aux_sym_9676 U)) (fun ω => aux_sym_8814 (a : ZMod (p ^ n)) (Z ω)) = _
      rw [AuxNs1417.eq_of_zmod_lem_145 S hU (AuxNs1417.of_zmod_lem_269 aux_sym_5944 _), aux_sym_10896]
      exact eq_of_matrix_zmod_lem_78 S h_step_7080 h_step_11437 aux_sym_10464 h_step_55018 hF
    rw [xa, aux_sym_7898, (of_zmod_lem_141 S hW hUo hUI hF).2, ← eq_of_matrix_zmod_lem_79 S hV (of_nnreal_lem_97 _) aux_sym_9572 h_step_20074 hF, ← aux_sym_8738]
    exact aux_eq_lem_5180 S hV (of_nnreal_lem_91 _) aux_sym_5944 b

omit [W.IsDense] in
private theorem eq_of_zmod_finset_lem_9 {M : aux_sym_3844.{0} (aux_sym_7932 p)} {z : OnePoint (ZMod p) → M.F} {v₁ v₂ : OnePoint (ZMod p)}
    (h₁₂ : v₁ ≠ v₂) {N : Finset (OnePoint (ZMod p))} (h₁ : v₁ ∈ N) (h₂ : v₂ ∈ N)
    (h0 : ∀ v ∈ N, v ≠ v₁ → v ≠ v₂ → z v = 0) (s : OnePoint (ZMod p)) :
    aux_sym_312 p N z s = z v₁ ⊞₂ z v₂ := by
  classical
  unfold aux_sym_312
  have hinj := (aux_sym_138 (K := aux_sym_7932 p) p).injective
  have hg : ∀ v, z (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) (aux_sym_138 p v)) = z v := fun v => by
    rw [Function.leftInverse_invFun hinj v]
  rw [eq_of_finset_lem_73 (p := p) (z := fun w => z (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) w)) (s := aux_sym_138 p s)
    (N := {aux_sym_138 p v₁, aux_sym_138 p v₂}) (N' := N.map (aux_sym_138 p)) ?_ ?_]
  · rw [aux_eq_lem_6162 (p := p) (z := fun w => z (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) w)) (s := aux_sym_138 p s)
      (hinj.ne h₁₂)]
    simp only [hg]
  · intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact Finset.mem_map_of_mem _ h₁
    · exact Finset.mem_map_of_mem _ h₂
  · intro w hw hwn
    obtain ⟨v, aux_sym_6589, rfl⟩ := Finset.mem_map.1 hw
    rw [hg]
    refine h0 v aux_sym_6589 (fun e => hwn ?_) (fun e => hwn ?_) <;> simp [e]

open Classical in
theorem eq_of_zmod_nnreal_lem_43 (hW : aux_sym_9833.auxDef_5356) (hn : 1 ≤ n) (aux_sym_5944 : AuxNs2909 Z) {U : Set ℝ} (hUo : IsOpen U)
    (hUI : U ⊆ aux_decl_165 p) {lam : ℝ≥0} (h_step_11736 : AuxNs149 p (aux_sym_9676 U) lam) {v₁ v₂ : OnePoint (ZMod p)} (h₁₂ : v₁ ≠ v₂) {K : Finset (OnePoint (ZMod p))}
    (h₁ : v₁ ∉ K) (h₂ : v₂ ∉ K) (ℓ : OnePoint (ZMod p) → AuxNs269) (hℓ : ∀ v, (ℓ v).aux_sym_205 p = v)
    (s : OnePoint (ZMod p)) :
    aux_sym_312 p (insert v₁ (insert v₂ K)) (zmodDef_117 S U Z v₁ v₂ ℓ) s = zmodDef_34 S n (aux_sym_10817 r n (aux_sym_9676 U)) Z 0 := by
  have aux_sym_8036 : ∀ v ∈ insert v₁ (insert v₂ K), v ≠ v₁ → v ≠ v₂ → zmodDef_117 S U Z v₁ v₂ ℓ v = 0 :=
    fun v _ e1 e2 => by simp [zmodDef_117, e1, e2]
  rw [eq_of_zmod_finset_lem_9 h₁₂ (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) aux_sym_8036 s]
  have e1 : zmodDef_117 S U Z v₁ v₂ ℓ v₁ = zmodDef_159 S n (auxDef_280 r n (aux_sym_9676 U)) Z (ℓ v₁) := by simp [zmodDef_117]
  have e2 : zmodDef_117 S U Z v₁ v₂ ℓ v₂ = zmodDef_159 S n (auxDef_280 r n (aux_sym_9676 U)) Z (ℓ v₂) := by simp [zmodDef_117]
  rw [e1, e2]
  exact aux_eq_lem_5870 S hW aux_sym_5944 hUo hUI (by rw [hℓ, hℓ]; exact h₁₂)

end aux_sym_10207.AuxNs829.AuxNs668
