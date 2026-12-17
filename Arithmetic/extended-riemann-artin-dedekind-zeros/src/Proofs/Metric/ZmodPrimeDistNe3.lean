module
public import Proofs.Submodule.SubmodulePrimeNnreal4
import Proofs.Metric.DistNnrealFinsetEq12

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs4096
open aux_sym_10020 aux_sym_1256
variable {p m : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {D : AuxNs413 W} [W.IsDense] (S : aux_sym_10109 D)
  {γ : ℝ → ℝ≥0} {ι : ℕ ↪ ℕ} (hγ : aux_sym_8188 p γ) {N N' : aux_sym_10453 p m}

private theorem aux_lem_3622 (g : aux_sym_2902 p m) {d : ℕ} (l : Fin d) :
    Indep (fun ω (k : {k : Fin d // k ≠ l}) => aux_sym_4243 ι (aux_sym_1256.aux_sym_53 g k.1) ω)
      (aux_sym_4243 ι (aux_sym_1256.aux_sym_53 g l)) :=
  AuxNs2909.aux_lem_150 (E := aux_sym_4243 ι (aux_sym_1256.aux_sym_53 g l)) ((aux_lem_18355 (ι := ι) g d).comp
    (aux_lem_18682 (Equiv.piSplitAt l fun _ => ZMod (p ^ (m + 1))))) |>.symm

private theorem aux_le_lem_7376 {d : ℕ} {j : Fin d → ℕ} (hj : ∀ k, j k ≤ m + 1) {l : Fin d}
    (hl : j l ≤ m) (k : Fin d) : Function.update j l (j l + 1) k ≤ m + 1 := by
  by_cases hk : k = l <;> simp [hk, hj, hl]

namespace aux_sym_10109
include hγ

private theorem finset_eq_lem_66 {g : aux_sym_2902 p m} {d : ℕ} {j : Fin d → ℕ} (hj : ∀ k, j k ≤ m + 1)
    (l : Fin d) :
    S.aux_sym_6809 γ ι g j = (aux_sym_4518 (Finset.univ.erase l) fun k =>
      S.G γ (m + 1) (j k) (aux_sym_4243 ι (aux_sym_1256.aux_sym_53 g k))) ⊞₂
      S.G γ (m + 1) (j l) (aux_sym_4243 ι (aux_sym_1256.aux_sym_53 g l)) ∧
    AuxNs3846 (aux_sym_4518 (Finset.univ.erase l) fun k => S.G γ (m + 1) (j k) (aux_sym_4243 ι (aux_sym_1256.aux_sym_53 g k))) := by
  obtain ⟨ℒ, flat, mem, hL, -⟩ := S.eq_zero_of_zmod_lem_25 (n := m + 1)
    (E := fun k : Fin d => aux_sym_4243 ι (aux_sym_1256.aux_sym_53 g k)) (aux_lem_18355 (ι := ι) g d)
  have hm : ∀ k, S.G γ (m + 1) (j k) (aux_sym_4243 ι (aux_sym_1256.aux_sym_53 g k)) ∈ ℒ :=
    fun k => mem k _ (.gen (.inl ⟨γ, j k, hγ, hj k, rfl⟩))
  refine ⟨?_, (hL _ (flat.aux_mem_lem_868 fun k _ => hm k)).1⟩
  conv_lhs => rw [aux_sym_6809, ← Finset.insert_erase (Finset.mem_univ l)]
  rw [eq_of_finset_lem_289 flat (Finset.notMem_erase l _) fun k _ => hm k, aux_sym_7494]

private theorem aux_eq_lem_7751 {g : aux_sym_2902 p m} {d : ℕ} {j : Fin d → ℕ} (hj : ∀ k, j k ≤ m + 1)
    {l : Fin d} (hl : j l ≤ m) :
    aux_decl_921 (zmodDef_144 ι (aux_decl_431 g j)) (S.aux_sym_6809 γ ι g (Function.update j l (j l + 1))) = S.aux_sym_6809 γ ι g j := by
  have aux_sym_4795 : ∀ k, AuxNs2909 (aux_sym_4243 ι (aux_sym_1256.aux_sym_53 g k)) := fun k => aux_lem_10788 (ι := ι) (aux_lem_20529 g k)
  let Z₁ := fun ω (k : {k : Fin d // k ≠ l}) => aux_sym_27 p (j k) (aux_sym_4243 ι (aux_sym_1256.aux_sym_53 g k.1) ω)
  let Z := aux_sym_27 p (j l) ∘ aux_sym_4243 ι (aux_sym_1256.aux_sym_53 g l)
  have ind : Indep Z₁ (aux_sym_4243 ι (aux_sym_1256.aux_sym_53 g l)) :=
    (aux_lem_3622 (ι := ι) g l).mono (fun _ _ e => funext fun k => by
      simp only [Z₁]; rw [show aux_sym_4243 ι (aux_sym_1256.aux_sym_53 g k.1) _ = _ from congrFun e k]) fun _ _ e => e
  have fix : aux_sym_34 Z₁ (aux_sym_4518 (Finset.univ.erase l) fun k =>
      S.G γ (m + 1) (j k) (aux_sym_4243 ι (aux_sym_1256.aux_sym_53 g k))) :=
    (aux_lem_5172 Z₁).1.aux_sym_4518 fun k hk =>
      (S.aux_lem_10548 hγ (hj k) (aux_sym_4795 k)).mono fun _ _ e => congrFun e ⟨k, Finset.ne_of_mem_erase hk⟩
  have key := aux_eq_lem_11515 ind (Z := Z) (fun _ _ e => congrArg (aux_sym_27 p (j l)) e)
    (S.finset_eq_lem_66 hγ hj l).2 fix ((S.aux_lem_10548 (j := j l + 1) hγ (by omega) (aux_sym_4795 l)).mono
      fun _ _ e => congrArg (aux_sym_27 p (j l + 1)) e)
  obtain ⟨v, v'⟩ := aux_lem_13255 (ι := ι) (g := g) hj
  have toT : auxDef_10189 (fun ω k => aux_sym_27 p (j k) (aux_sym_4243 ι (aux_sym_1256.aux_sym_53 g k) ω)) (aux_sym_352 Z₁ Z) :=
    fun _ _ e => funext fun k => by
      rcases eq_or_ne k l with rfl | hk
      exacts [congrArg Prod.snd e, congrFun (congrArg Prod.fst e) ⟨k, hk⟩]
  rw [aux_eq_lem_9214 (fun _ _ e => v _ _ (toT _ _ e))
      (fun _ _ e => Prod.ext (funext fun k => congrFun (v' _ _ e) k.1) (congrFun (v' _ _ e) l)),
    (S.finset_eq_lem_66 hγ (aux_le_lem_7376 hj hl) l).1, (S.finset_eq_lem_66 hγ hj l).1, Function.update_self,
    aux_eq_lem_11186 fun k hk => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)], key,
    S.eq_of_zmod_lem_143 hγ (by omega) (aux_sym_4795 l)]

private theorem aux_le_lem_4939 (h : N'.FG) (le : N ≤ N') {u : W.M.F} (hu : aux_sym_34 (zmodDef_144 ι N) u) :
    aux_sym_6129 (S.aux_sym_10777 γ ι N') u ≤ aux_sym_6129 (S.aux_sym_10777 γ ι N) u := by
  refine aux_lem_21045 h le (P := fun M => aux_sym_6129 (S.aux_sym_10777 γ ι M) u ≤ aux_sym_6129 (S.aux_sym_10777 γ ι N) u) le_rfl ?_
  intro g d j l hj hl hN ih
  have up := (dist_le_lem_121 (aux_lem_5172 (zmodDef_144 ι (aux_decl_431 g j))).1 (aux_lem_5172 _).2
    (S.aux_sym_6809 γ ι g (Function.update j l (j l + 1)))).2.2.1 u (hu.mono (aux_lem_10252 (ι := ι) hN))
  rw [S.aux_eq_lem_9565 hγ (aux_le_lem_7376 hj hl)]
  rw [S.aux_eq_lem_9565 hγ hj] at ih
  exact (up.trans_eq (congrArg (aux_sym_6129 · u) (S.aux_eq_lem_7751 hγ hj hl))).trans ih

private theorem aux_eq_lem_13219 (h : N'.FG) (le : N ≤ N') :
    aux_sym_6129 (S.aux_sym_10777 γ ι N) (S.aux_sym_10777 γ ι N') = integralPrimeNnrealDef p γ γ * auxDef_5109 N ⊥ := by
  obtain ⟨-, fix, hn⟩ := S.aux_eq_lem_5915 (ι := ι) hγ (aux_lem_31501 h le)
  refine le_antisymm ?_ (S.aux_le_lem_3905 hγ h le)
  rw [aux_sym_876, ← hn, ← aux_sym_2604]
  exact S.aux_le_lem_4939 hγ h le fix

theorem aux_eq_lem_10182 (h : N'.FG) (le : N ≤ N') : aux_decl_921 (zmodDef_144 ι N) (S.aux_sym_10777 γ ι N') = S.aux_sym_10777 γ ι N := by
  obtain ⟨-, fix, hn⟩ := S.aux_eq_lem_5915 (ι := ι) hγ (aux_lem_31501 h le)
  obtain ⟨mem, self, -, -, aux_sym_3679⟩ :=
    dist_le_lem_121 (aux_lem_5172 (zmodDef_144 ι N)).1 (aux_lem_5172 _).2 (S.aux_sym_10777 γ ι N')
  rw [aux_decl_921]
  refine (dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm ?_ (sq_nonneg _)))).symm
  have a := aux_sym_3679 _ fix
  rw [dist_lem] at a ⊢
  linarith [S.aux_le_lem_4939 hγ h le mem, self, hn, S.aux_eq_lem_13219 (ι := ι) hγ h le,
    aux_sym_876 (S.aux_sym_10777 γ ι N) (S.aux_sym_10777 γ ι N')]

private theorem aux_le_lem_1568 (h : N.FG) (h' : N'.FG) :
    aux_sym_6129 (S.aux_sym_10777 γ ι N) (S.aux_sym_10777 γ ι N') ≤ integralPrimeNnrealDef p γ γ * auxDef_5109 (N ⊓ N') ⊥ := by
  have up := (dist_le_lem_121 (aux_lem_5172 (zmodDef_144 ι N)).1 (aux_lem_5172 _).2 (S.aux_sym_10777 γ ι N')).2.2.1 _
    (S.aux_eq_lem_5915 (ι := ι) hγ h).2.1
  rw [← aux_decl_921, aux_sym_1126 (aux_lem_24382 (ι := ι) h h') (aux_lem_10252 (ι := ι) inf_le_left)
    (S.aux_eq_lem_5915 (ι := ι) hγ h').2.1, S.aux_eq_lem_10182 hγ h' inf_le_right,
    S.aux_eq_lem_13219 hγ h inf_le_left] at up
  rwa [aux_sym_876]

private theorem aux_eq_lem_3044 (h : N.FG) (h' : N'.FG) :
    aux_sym_6129 (S.aux_sym_10777 γ ι N) (S.aux_sym_10777 γ ι N') = integralPrimeNnrealDef p γ γ * auxDef_5109 (N ⊓ N') ⊥ ∧
    S.aux_sym_10777 γ ι N ⊞₂ S.aux_sym_10777 γ ι N' = S.aux_sym_10777 γ ι (N ⊔ N') ⊞₂ S.aux_sym_10777 γ ι (N ⊓ N') := by
  have hs := h.sup h'
  have hi : N ⊓ N' ≤ N := inf_le_left
  have mod : integralPrimeNnrealDef p γ γ * auxDef_5109 (N ⊔ N') ⊥ + integralPrimeNnrealDef p γ γ * auxDef_5109 (N ⊓ N') ⊥ =
      integralPrimeNnrealDef p γ γ * auxDef_5109 N ⊥ + integralPrimeNnrealDef p γ γ * auxDef_5109 N' ⊥ := by
    rw [← mul_add, ← mul_add, aux_eq_lem_2468 h h']
  have n {M : aux_sym_10453 p m} (hM : M.FG) := (S.aux_eq_lem_5915 (ι := ι) hγ hM).2.2
  have e {M M' : aux_sym_10453 p m} (hM : M'.FG) (le : M ≤ M') := S.aux_eq_lem_13219 (ι := ι) hγ hM le
  set x := S.aux_sym_10777 γ ι N
  set y := S.aux_sym_10777 γ ι N'
  set s := S.aux_sym_10777 γ ι (N ⊔ N')
  set i := S.aux_sym_10777 γ ι (N ⊓ N')
  have le := S.aux_le_lem_1568 (ι := ι) hγ h h'
  refine ⟨le.antisymm ?_, dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ?_)⟩ <;>
  linarith [n h, n h', n hs, n (aux_lem_31501 h hi), e hs le_sup_left,
    e hs le_sup_right, e h hi, e h' (inf_le_right : N ⊓ N' ≤ N'), e hs (hi.trans le_sup_left),
    aux_eq_lem_15214 x y, aux_eq_lem_15214 s i, aux_lem_27896 (x ⊞₂ y) s i, aux_lem_27896 s x y, aux_lem_27896 i x y,
    aux_sym_876 (x ⊞₂ y) s, aux_sym_876 (x ⊞₂ y) i, aux_sym_876 x s, aux_sym_876 y s, aux_sym_876 i s,
    dist_lem (x ⊞₂ y) (s ⊞₂ i), sq_nonneg (dist (x ⊞₂ y) (s ⊞₂ i))]

theorem aux_eq_lem_4492 (h : N.FG) (h' : N'.FG) :
    aux_sym_6129 (S.aux_sym_10777 γ ι N) (S.aux_sym_10777 γ ι N') = integralPrimeNnrealDef p γ γ * auxDef_5109 (N ⊓ N') ⊥ :=
  (S.aux_eq_lem_3044 hγ h h').1

theorem aux_eq_lem_13564 (h : N.FG) (h' : N'.FG) :
    S.aux_sym_10777 γ ι N ⊞₂ S.aux_sym_10777 γ ι N' = S.aux_sym_10777 γ ι (N ⊔ N') ⊞₂ S.aux_sym_10777 γ ι (N ⊓ N') :=
  (S.aux_eq_lem_3044 hγ h h').2

end aux_sym_10109
end aux_sym_4249.AuxNs4096
