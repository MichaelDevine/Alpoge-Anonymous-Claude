module
public import Proofs.Measure.MeasureSubmoduleZmod
public import Proofs.Measure.MeasureZmodPrime14
import Proofs.Metric.ZmodPrimeDist8

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs4096
open aux_sym_10020 aux_sym_1256
variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {D : AuxNs413 W} [W.IsDense] {η l : ℝ}

def zmodDef_14 {n : ℕ} (x y : aux_sym_6687 W n) (X Y : aux_sym_1797 → ZMod (p ^ n)) : OnePoint (aux_sym_7932 p) → W.M.F :=
  aux_sym_8347 (x X) (x (fun ω => X ω + Y ω) ⊞₂ y Y) (x Y)
def auxDef_9347 {n : ℕ} (x y : aux_sym_6687 W n) (X Y : aux_sym_1797 → ZMod (p ^ n)) : OnePoint (aux_sym_7932 p) → W.M.F :=
  aux_sym_8347 (x X ⊞₂ y Y) (x fun ω => X ω + Y ω) (x Y)
def zmodDef_269 {n : ℕ} (x y : aux_sym_6687 W n) (X Y : aux_sym_1797 → ZMod (p ^ n)) (s : ZMod p) : W.M.F :=
  (x X ⊞₂ x Y) ⊞₂ (x (fun ω => X ω + (s.val : ZMod (p ^ n)) * Y ω) ⊞₂ y Y)

omit [W.IsDense] in
private theorem aux_eq_lem_5668 (σ : auxDef_4947) (a b c : W.M.F) (v : OnePoint (aux_sym_7932 p)) :
    σ • aux_sym_8347 a b c v = aux_sym_8347 (σ • a) (σ • b) (σ • c) v := by
  unfold aux_sym_8347
  split_ifs <;> rfl

theorem of_zmod_lem_43 (h : aux_sym_1256.aux_sym_5591 p η l) (L : AuxNs896 D η l) (j : ℕ) {X Y : aux_sym_1797 → ZMod (p ^ (j + 1))}
    (hE : AuxNs2909 (aux_sym_352 X Y)) :
    let x := aux_sym_6687.mul (lo η l).toNNReal (L.G (j + 1))
    let y := aux_sym_6687.mul (lo η l).toNNReal ((L.G j).up (j + 1))
    aux_sym_48 p (auxDef_8627 p) (zmodDef_14 x y X Y) = aux_sym_48 p (auxDef_8627 p) (auxDef_9347 x y X Y) ∧
      ∀ s : ZMod p, dist (aux_sym_10283 p (auxDef_8627 p) (zmodDef_14 x y X Y) (aux_sym_138 p s)) (zmodDef_269 x y X Y s) ^ 2 ≤
        2 * (η * l) ^ 2 * aux_sym_197 η := by
  intro x y
  obtain ⟨O, hG', -⟩ := L.step j
  have hG := L.good j
  have hx : O.Lift (lo η l).toNNReal ((lo η l).toNNReal • aux_sym_6937 η l) x := by
    simpa using hG'.smul h hG (lo η l).toNNReal
  have ex := hx.aux_sym_2841.eqv
  have aux_sym_5223 : Eqv y := (O.of_nnreal_lem_43 h hG _).aux_sym_2841.eqv
  obtain ⟨σ, aux_sym_4936, aux_sym_7699⟩ := AuxNs1557.aux_lem_28708 hE
  have sum : ∀ c : ZMod (p ^ (j + 1)), σ • x (fun ω => X ω + c * Y ω) =
      x fun ω => AuxNs396.aux_sym_4936 p j ω + c * AuxNs396.aux_sym_7699 p j ω := fun c => by
    rw [ex σ _ (hE.aux_lem_5600 (c * ·)).aux_decl_90, AuxNs396.aux_sym_4936, AuxNs396.aux_sym_7699, ← aux_sym_4936, ← aux_sym_7699]
    rfl
  have h_step_28577 := sum 1
  simp only [one_mul] at h_step_28577
  refine ⟨AuxNs396.aux_eq_lem_10166 fun s hs => MulAction.injective σ ?_, fun s => ?_⟩
  · obtain ⟨aux_sym_9163, h_step_46900⟩ := AuxNs396.aux_lem_17179 h hG hx (.inl hs)
    obtain ⟨h_step_6001, h_step_22951⟩ := AuxNs396.aux_lem_16114 h hG hx (.inl hs)
    simp only [AuxNs396.aux_eq_lem_15075, zmodDef_14, auxDef_9347, aux_eq_lem_5668, aux_sym_5795, ex σ _ hE.aux_decl_90, ex σ _ hE.snd, aux_sym_5223 σ _ hE.snd, h_step_28577, aux_sym_4936, aux_sym_7699]
    exact O.aux_eq_lem_3793 h hG aux_sym_9163 h_step_6001 (h_step_46900.trans h_step_22951.symm)
  · rw [← dist_smul σ]
    simp only [AuxNs396.aux_eq_lem_15075, zmodDef_14, zmodDef_269, aux_eq_lem_5668, aux_sym_5795, ex σ _ hE.aux_decl_90, ex σ _ hE.snd, aux_sym_5223 σ _ hE.snd, h_step_28577, sum, aux_sym_4936, aux_sym_7699]
    exact AuxNs396.of_zmod_lem_38 h hG hx s

end aux_sym_4249.AuxNs4096
