module
public import Proofs.Measure.MeasureSubmoduleZmod9
public import Proofs.Measure.MeasureZmodPrime157
import Proofs.Metric.ZmodPrimeDist34

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.AuxNs4096
open _root_.aux_sym_4249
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
  unfold aux_sym_8347; split_ifs <;> rfl
theorem of_zmod_lem_43 (h : aux_sym_1256.aux_sym_5591 p η l) (L : AuxNs896 D η l) (j : ℕ)
    {X Y : aux_sym_1797 → ZMod (p ^ (j + 1))}
    (hE : AuxNs2909 (aux_sym_352 X Y)) :
    let x := aux_sym_6687.mul (lo η l).toNNReal (L.G (j + 1))
    let y := aux_sym_6687.mul (lo η l).toNNReal ((L.G j).up (j + 1))
    aux_sym_48 p (auxDef_8627 p) (zmodDef_14 x y X Y) = aux_sym_48 p (auxDef_8627 p) (auxDef_9347 x y X Y) ∧
      ∀ s : ZMod p, dist (aux_sym_10283 p (auxDef_8627 p) (zmodDef_14 x y X Y) (aux_sym_138 p s)) (zmodDef_269 x y X Y s) ^ 2 ≤
        2 * (η * l) ^ 2 * aux_sym_197 η := by
  intro x y
  obtain ⟨O, aux_sym_4939, -⟩ := L.step j
  have hG := L.good j
  have hq := aux_sym_4939.smul h hG (lo η l).toNNReal
  rw [mul_one] at hq
  have hP := AuxNs2796.aux_lem_33160 (1 : aux_sym_2902 p j) zero_ne_one
  obtain ⟨σ, rfl, rfl⟩ := AuxNs2909.aux_lem_2523 hP hE
  have hy (E) (h_step_42058 : AuxNs2909 E) :
      σ • ((lo η l).toNNReal • (L.G j).up (j + 1) E) = y (aux_decl_574 σ E) := by
    rw [smul_comm, AuxNs1557.aux_lem_1014 h hG σ E h_step_42058]
  have uS (s) := (aux_lem_14401 (p := p) hP s).1
  have uXY : AuxNs2909 fun ω => AuxNs396.aux_sym_4936 p j ω + AuxNs396.aux_sym_7699 p j ω := (hP.aux_lem_5600 id).aux_decl_90
  refine ⟨AuxNs396.aux_eq_lem_10166 fun s hs => ?_, fun s => ?_⟩
  on_goal 2 =>
    have := AuxNs396.of_zmod_lem_38 h hG hq s
    dsimp only at this
    rw [← _root_.dist_smul σ] at this
  on_goal 1 =>
    obtain ⟨a1, a2⟩ := AuxNs396.aux_lem_17179 h hG hq (Or.inl hs)
    obtain ⟨aux_sym_8407, aux_sym_6691⟩ := AuxNs396.aux_lem_16114 h hG hq (Or.inl hs)
    have := congrArg (σ • ·) (O.aux_eq_lem_3793 h hG a1 aux_sym_8407 (a2.trans aux_sym_6691.symm))
  all_goals
    simp only [AuxNs396.aux_eq_lem_15075, aux_eq_lem_5668, aux_sym_5795, AuxNs1557.zmodDef_68, aux_sym_5829, hq.aux_sym_2841.eqv σ _ hP.aux_decl_90,
      hq.aux_sym_2841.eqv σ _ hP.snd, hy _ hP.snd, hq.aux_sym_2841.eqv σ _ uXY, hq.aux_sym_2841.eqv σ _ (uS _).aux_decl_90,
      hy _ (uS _).snd] at this
    exact this
end aux_sym_4249.aux_sym_6157.aux_sym_4249.AuxNs4096
