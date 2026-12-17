module
public import Proofs.Submodule.SubmodulePrimeNnreal
import Proofs.Finset.NnrealFinsetListEqZero

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs4096
open aux_sym_10020 aux_sym_1256
variable {p m : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {D : AuxNs413 W} [W.IsDense] (S : aux_sym_10109 D) {γ : ℝ → ℝ≥0}
  {ι : ℕ ↪ ℕ} (hγ : aux_sym_8188 p γ) {N N' : aux_sym_10453 p m}

private theorem aux_lem_3622 (g : aux_sym_2902 p m) {d : ℕ} (l : Fin d) :
    Indep (fun ω (k : {k : Fin d // k ≠ l}) => aux_sym_4243 ι (aux_sym_1256.aux_sym_53 g k.1) ω) (aux_sym_4243 ι (aux_sym_1256.aux_sym_53 g l)) :=
  (aux_sym_3104.1 (aux_sym_1069.aux_lem_17925 (aux_lem_18355 (ι := ι) g d) (Equiv.funSplitAt l _))).2.2.symm

namespace aux_sym_10109
include hγ

private theorem finset_eq_lem_66 {g : aux_sym_2902 p m} {d : ℕ} {j : Fin d → ℕ} (hj : ∀ k, j k ≤ m + 1) (l : Fin d) :
    S.aux_sym_6809 γ ι g j = (aux_sym_4518 (Finset.univ.erase l) fun k => S.G γ (m + 1) (j k) (aux_sym_4243 ι (aux_sym_1256.aux_sym_53 g k))) ⊞₂
      S.G γ (m + 1) (j l) (aux_sym_4243 ι (aux_sym_1256.aux_sym_53 g l)) ∧
    AuxNs3846 (aux_sym_4518 (Finset.univ.erase l) fun k => S.G γ (m + 1) (j k) (aux_sym_4243 ι (aux_sym_1256.aux_sym_53 g k))) := by
  obtain ⟨ℒ, flat, sub, aux_sym_3123, -⟩ := S.eq_zero_of_zmod_lem_25 (E := fun k : Fin d => aux_sym_4243 ι (aux_sym_1256.aux_sym_53 g k)) (aux_lem_18355 g d)
  have mem : ∀ k : Fin d, S.G γ (m + 1) (j k) (aux_sym_4243 ι (aux_sym_1256.aux_sym_53 g k)) ∈ ℒ := fun k =>
    sub k _ (.gen (.inl ⟨γ, j k, hγ, hj k, rfl⟩))
  refine ⟨?_, (aux_sym_3123 _ (flat.aux_mem_lem_868 fun k _ => mem k)).1⟩
  rw [aux_sym_7494, ← eq_of_finset_lem_289 flat (Finset.notMem_erase l _) fun k _ => mem k,
    Finset.insert_erase (Finset.mem_univ l), aux_sym_6809]

private theorem aux_eq_lem_7751 {g : aux_sym_2902 p m} {d : ℕ} {j : Fin d → ℕ} (hj : ∀ k, j k ≤ m + 1) {l : Fin d} (hl : j l ≤ m) :
    aux_decl_921 (zmodDef_144 ι (aux_decl_431 g j)) (S.aux_sym_6809 γ ι g (Function.update j l (j l + 1))) = S.aux_sym_6809 γ ι g j := by
  have aux_sym_4795 : ∀ k : Fin d, AuxNs2909 (aux_sym_4243 ι (aux_sym_1256.aux_sym_53 g k)) := fun k => aux_lem_10788 (aux_lem_20529 g k)
  have hl' : j l + 1 ≤ m + 1 := Nat.succ_le_succ hl
  have hj' : ∀ k, Function.update j l (j l + 1) k ≤ m + 1 := Function.forall_update_iff j (fun _ i => i ≤ m + 1) |>.2
    ⟨hl', fun k _ => hj k⟩
  obtain ⟨split, aux_sym_3123⟩ := S.finset_eq_lem_66 (ι := ι) (g := g) hγ hj l
  let Z₁ : aux_sym_1797 → ∀ k : {k : Fin d // k ≠ l}, ZMod (p ^ j k.1) := fun ω k => aux_sym_27 p (j k.1) (aux_sym_4243 ι (aux_sym_1256.aux_sym_53 g k.1) ω)
  obtain ⟨fn, aux_sym_9588⟩ := aux_lem_13255 (ι := ι) (g := g) hj
  have toPair : auxDef_10189 (zmodDef_144 ι (aux_decl_431 g j)) (aux_sym_352 Z₁ (aux_sym_27 p (j l) ∘ aux_sym_4243 ι (aux_sym_1256.aux_sym_53 g l))) := fun ω ω' e =>
    fn ω ω' (funext fun k => (eq_or_ne k l).elim (fun h => h ▸ congrArg Prod.snd e)
      fun h => congrFun (congrArg Prod.fst e) ⟨k, h⟩)
  have aux_sym_2525 : auxDef_10189 (aux_sym_352 Z₁ (aux_sym_27 p (j l) ∘ aux_sym_4243 ι (aux_sym_1256.aux_sym_53 g l))) (zmodDef_144 ι (aux_decl_431 g j)) := fun ω ω' e =>
    Prod.ext (funext fun k => congrFun (aux_sym_9588 ω ω' e) k.1) (congrFun (aux_sym_9588 ω ω' e) l)
  have ind : Indep Z₁ (aux_sym_4243 ι (aux_sym_1256.aux_sym_53 g l)) :=
    (aux_lem_3622 g l).mono (fun _ _ e => funext fun k => congrArg (aux_sym_27 p (j k.1)) (congrFun e k)) fun _ _ e => e
  have fix : aux_sym_34 Z₁ (aux_sym_4518 (Finset.univ.erase l) fun k => S.G γ (m + 1) (j k) (aux_sym_4243 ι (aux_sym_1256.aux_sym_53 g k))) :=
    (aux_lem_5172 Z₁).1.aux_sym_4518 fun k hk => (S.aux_lem_10548 hγ (hj k) (aux_sym_4795 k)).mono
      fun _ _ e => congrFun e ⟨k, Finset.ne_of_mem_erase hk⟩
  rw [(S.finset_eq_lem_66 hγ hj' l).1, Function.update_self,
    aux_eq_lem_11186 fun k hk => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)], aux_eq_lem_9214 toPair aux_sym_2525,
    aux_eq_lem_11515 (Z := aux_sym_27 p (j l) ∘ aux_sym_4243 ι (aux_sym_1256.aux_sym_53 g l)) ind (fun _ _ e => congrArg (aux_sym_27 p (j l)) e) aux_sym_3123 fix
      ((S.aux_sym_10068 hγ hl').eqv.aux_sym_35 (aux_sym_4795 l)),
    S.eq_of_zmod_lem_143 hγ hl' (aux_sym_4795 l), split]

private theorem aux_le_lem_4939 (h : N'.FG) (le : N ≤ N') {u : W.M.F} (hu : aux_sym_34 (zmodDef_144 ι N) u) :
    aux_sym_6129 (S.aux_sym_10777 γ ι N') u ≤ aux_sym_6129 (S.aux_sym_10777 γ ι N) u := by
  refine aux_lem_21045 h le (P := fun B => aux_sym_6129 (S.aux_sym_10777 γ ι B) u ≤ aux_sym_6129 (S.aux_sym_10777 γ ι N) u) le_rfl
    fun g d j l hj hl hN ih => le_trans ?_ ih
  have hj' : ∀ k, Function.update j l (j l + 1) k ≤ m + 1 := Function.forall_update_iff j (fun _ i => i ≤ m + 1) |>.2
    ⟨Nat.succ_le_succ hl, fun k _ => hj k⟩
  rw [S.aux_eq_lem_9565 hγ hj, S.aux_eq_lem_9565 hγ hj', ← S.aux_eq_lem_7751 hγ hj hl]
  exact (dist_le_lem_121 (aux_lem_5172 _).1 (aux_lem_5172 _).2 _).2.2.1 u (hu.mono (aux_lem_10252 hN))

private theorem aux_eq_lem_13219 (h : N'.FG) (le : N ≤ N') :
    aux_sym_6129 (S.aux_sym_10777 γ ι N) (S.aux_sym_10777 γ ι N') = integralPrimeNnrealDef p γ γ * auxDef_5109 N ⊥ := by
  obtain ⟨-, fix, norm⟩ := S.aux_eq_lem_5915 (ι := ι) hγ (aux_lem_31501 h le)
  refine le_antisymm ?_ (S.aux_le_lem_3905 hγ h le)
  rw [aux_sym_876, ← norm, ← aux_sym_2604]
  exact S.aux_le_lem_4939 hγ h le fix

theorem aux_eq_lem_10182 (h : N'.FG) (le : N ≤ N') : aux_decl_921 (zmodDef_144 ι N) (S.aux_sym_10777 γ ι N') = S.aux_sym_10777 γ ι N := by
  obtain ⟨-, fix, norm⟩ := S.aux_eq_lem_5915 (ι := ι) hγ (aux_lem_31501 h le)
  obtain ⟨mem, self, -, -, aux_sym_3679⟩ := dist_le_lem_121 (aux_lem_5172 (zmodDef_144 ι N)).1 (aux_lem_5172 _).2 (S.aux_sym_10777 γ ι N')
  have close := aux_sym_3679 _ fix
  have up := S.aux_le_lem_4939 hγ h le mem
  have dist_eq := dist_lem (S.aux_sym_10777 γ ι N) (aux_decl_921 (zmodDef_144 ι N) (S.aux_sym_10777 γ ι N'))
  rw [aux_sym_876, S.aux_eq_lem_13219 hγ h le, ← norm] at close
  rw [self] at up
  refine (eq_of_dist_eq_zero (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm ?_ (sq_nonneg _)))).symm
  rw [aux_decl_921] at dist_eq ⊢
  linarith

private theorem aux_le_lem_1568 (h : N.FG) (h' : N'.FG) :
    aux_sym_6129 (S.aux_sym_10777 γ ι N) (S.aux_sym_10777 γ ι N') ≤ integralPrimeNnrealDef p γ γ * auxDef_5109 (N ⊓ N') ⊥ := by
  have pr : aux_decl_921 (zmodDef_144 ι N) (S.aux_sym_10777 γ ι N') = S.aux_sym_10777 γ ι (N ⊓ N') := by
    rw [aux_sym_1126 (aux_lem_24382 h h') (aux_lem_10252 inf_le_left) (S.aux_eq_lem_5915 hγ h').2.1, S.aux_eq_lem_10182 hγ h' inf_le_right]
  rw [← S.aux_eq_lem_13219 (ι := ι) hγ h inf_le_left, ← pr, aux_sym_876]
  exact (dist_le_lem_121 (aux_lem_5172 _).1 (aux_lem_5172 _).2 _).2.2.1 _ (S.aux_eq_lem_5915 hγ h).2.1

private theorem aux_eq_lem_3044 (h : N.FG) (h' : N'.FG) :
    aux_sym_6129 (S.aux_sym_10777 γ ι N) (S.aux_sym_10777 γ ι N') = integralPrimeNnrealDef p γ γ * auxDef_5109 (N ⊓ N') ⊥ ∧
    S.aux_sym_10777 γ ι N ⊞₂ S.aux_sym_10777 γ ι N' = S.aux_sym_10777 γ ι (N ⊔ N') ⊞₂ S.aux_sym_10777 γ ι (N ⊓ N') := by
  have hs : (N ⊔ N').FG := h.sup h'
  have len := congrArg (integralPrimeNnrealDef p γ γ * ·) (aux_eq_lem_2468 h h')
  have left := aux_eq_lem_15214 (S.aux_sym_10777 γ ι N) (S.aux_sym_10777 γ ι N')
  have right := aux_eq_lem_15214 (S.aux_sym_10777 γ ι (N ⊔ N')) (S.aux_sym_10777 γ ι (N ⊓ N'))
  rw [(S.aux_eq_lem_5915 hγ h).2.2, (S.aux_eq_lem_5915 hγ h').2.2] at left
  rw [(S.aux_eq_lem_5915 hγ hs).2.2, (S.aux_eq_lem_5915 hγ (aux_lem_31501 h inf_le_left)).2.2, aux_sym_876,
    S.aux_eq_lem_13219 hγ hs inf_le_sup] at right
  have prod := aux_lem_27896 (S.aux_sym_10777 γ ι (N ⊔ N') ⊞₂ S.aux_sym_10777 γ ι (N ⊓ N')) (S.aux_sym_10777 γ ι N) (S.aux_sym_10777 γ ι N')
  have h_step_20586 := aux_lem_27896 (S.aux_sym_10777 γ ι N) (S.aux_sym_10777 γ ι (N ⊔ N')) (S.aux_sym_10777 γ ι (N ⊓ N'))
  have h_step_38303 := aux_lem_27896 (S.aux_sym_10777 γ ι N') (S.aux_sym_10777 γ ι (N ⊔ N')) (S.aux_sym_10777 γ ι (N ⊓ N'))
  rw [S.aux_eq_lem_13219 hγ hs le_sup_left, aux_sym_876, S.aux_eq_lem_13219 hγ h inf_le_left, aux_sym_876] at h_step_20586
  rw [S.aux_eq_lem_13219 hγ hs le_sup_right, aux_sym_876, S.aux_eq_lem_13219 hγ h' inf_le_right, aux_sym_876] at h_step_38303
  have le := S.aux_le_lem_1568 (ι := ι) hγ h h'
  have dist_eq := dist_lem (S.aux_sym_10777 γ ι (N ⊔ N') ⊞₂ S.aux_sym_10777 γ ι (N ⊓ N')) (S.aux_sym_10777 γ ι N ⊞₂ S.aux_sym_10777 γ ι N')
  have nonneg := sq_nonneg (dist (S.aux_sym_10777 γ ι (N ⊔ N') ⊞₂ S.aux_sym_10777 γ ι (N ⊓ N')) (S.aux_sym_10777 γ ι N ⊞₂ S.aux_sym_10777 γ ι N'))
  simp only [mul_add] at len
  exact ⟨by linarith,
    (eq_of_dist_eq_zero (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) nonneg))).symm⟩

theorem aux_eq_lem_4492 (h : N.FG) (h' : N'.FG) : aux_sym_6129 (S.aux_sym_10777 γ ι N) (S.aux_sym_10777 γ ι N') = integralPrimeNnrealDef p γ γ * auxDef_5109 (N ⊓ N') ⊥ :=
  (S.aux_eq_lem_3044 hγ h h').1
theorem aux_eq_lem_13564 (h : N.FG) (h' : N'.FG) :
    S.aux_sym_10777 γ ι N ⊞₂ S.aux_sym_10777 γ ι N' = S.aux_sym_10777 γ ι (N ⊔ N') ⊞₂ S.aux_sym_10777 γ ι (N ⊓ N') :=
  (S.aux_eq_lem_3044 hγ h h').2

end aux_sym_10109
end aux_sym_4249.AuxNs4096
