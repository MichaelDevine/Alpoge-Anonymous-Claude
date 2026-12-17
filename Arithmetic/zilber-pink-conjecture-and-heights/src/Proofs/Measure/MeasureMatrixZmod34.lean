module

public import Proofs.Measure.MeasureZmodPrime194

namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
export _root_.aux_sym_4249.aux_sym_1256 (AuxStruct139 zmod_lem_154 eq_of_finset_lem_289 conj aux_lem_9289 aux_lem_1103)
export _root_.aux_sym_4249.aux_sym_1256 (tendsto_nhds_le_lem_16 of_nnreal_lem_163)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs5943
export _root_.aux_sym_4249.aux_sym_1256.AuxNs5943 (aux_sym_4518)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs5943
namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs1266
open _root_.aux_sym_4249 _root_.aux_sym_4249.aux_sym_1256

open aux_sym_10020 AuxNs355

section Seq

variable {Γ : Type} [Fintype Γ]

def AuxNs1144 (E : ℕ → aux_sym_1797 → Γ) : Prop :=
  ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (i : σ ↪ ℕ), AuxNs2909 fun ω α => E (i α) ω

variable {E : ℕ → aux_sym_1797 → Γ} (hE : AuxNs1144 E)

include hE

theorem AuxNs1144.aux_sym_352 {a b : ℕ} (h : a ≠ b) : AuxNs2909 (aux_sym_352 (E a) (E b)) := by
  have inj : Function.Injective ![a, b] := by
    intro x y hxy
    fin_cases x <;> fin_cases y <;> simp_all [eq_comm]
  exact aux_lem_17925 (hE (Fin 2) ⟨_, inj⟩) (piFinTwoEquiv fun _ => _)

theorem AuxNs1144.aux_lem_412 : ∃ g, AuxStruct139 (E 0) (fun i => E (i + 1)) g := by
  have conj : ∀ i : ℕ, ∃ g : auxDef_4947, aux_decl_574 g (E 0) = E 0 ∧ aux_decl_574 g (E 1) = E (i + 1) := fun i => by
    obtain ⟨g, hg⟩ := conj' (hE.aux_sym_352 one_ne_zero).1 (hE.aux_sym_352 i.succ_ne_zero).1 fun c =>
      ((hE.aux_sym_352 one_ne_zero).2 c).trans ((hE.aux_sym_352 i.succ_ne_zero).2 c).symm
    exact ⟨g, congrArg (Prod.snd ∘ ·) hg, congrArg (Prod.fst ∘ ·) hg⟩
  choose g hg using conj
  refine ⟨g, ⟨fun i => (hg i).1, fun i => (hg i).2, fun i => ?_⟩⟩
  refine (aux_lem_14674 (hE (Fin (i + 2)) Fin.valEmbedding) (Fin.last (i + 1))).mono (fun _ _ e => e)
    fun ω ω' e => Prod.ext ?_ (funext fun l => ?_)
  · exact congrFun e ⟨0, fun h => by simp [Fin.ext_iff] at h⟩
  · exact congrFun e ⟨l.succ.castSucc, fun h => by simp [Fin.ext_iff] at h; omega⟩

end Seq

section AuxNs3089

variable {K : Type} [Field K] {W : AuxStruct53 K} {Γ : Type} [Fintype Γ] [AddCommGroup Γ]

omit [AddCommGroup Γ] in
theorem AuxNs1144.tendsto_nhds_lem_151 {E : ℕ → aux_sym_1797 → Γ} (hE : AuxNs1144 E) {z : (aux_sym_1797 → Γ) → (aux_sym_1797 → Γ) → W.M.F}
    (hz : ∀ (g : auxDef_4947) L L', AuxNs2909 (aux_sym_1256.aux_sym_352 L L') → g • z L L' = z (aux_decl_574 g L) (aux_decl_574 g L')) :
    Tendsto (aux_sym_2528 fun i => z (E 0) (E (i + 1))) atTop (𝓝 (aux_decl_921 (E 0) (z (E 0) (E 1)))) := by
  have fx : ∀ {a b : ℕ}, a ≠ b → aux_sym_34 (aux_sym_1256.aux_sym_352 (E a) (E b)) (z (E a) (E b)) :=
    fun {a b} hab g hg => by
      rw [hz g _ _ (hE.aux_sym_352 hab),
        show aux_decl_574 g (E a) = E a from funext fun ω => congrArg Prod.fst (congrFun hg ω),
        show aux_decl_574 g (E b) = E b from funext fun ω => congrArg Prod.snd (congrFun hg ω)]
  obtain ⟨g, hg⟩ := hE.aux_lem_412
  refine ((tendsto_nhds_le_lem_16 hg (fx (a := 0) (b := 1) one_ne_zero.symm)).2).congr fun N => aux_eq_lem_10742 fun i _ => ?_
  rw [hz (g i) _ _ (hE.aux_sym_352 (by decide : (0 : ℕ) ≠ 1)), hg.keep i, hg.move i]

def auxDef_2135 (c : ℝ≥0) (y : (aux_sym_1797 → Γ) → W.M.F) (L L' : aux_sym_1797 → Γ) : W.M.F :=
  y L' ⊞₂ c • aux_sym_9505 W fun ω => L ω + L' ω

theorem eq_of_nnreal_lem_427 {y : (aux_sym_1797 → Γ) → W.M.F} (hy : Eqv y) (c : ℝ≥0) (g : auxDef_4947) (L L' : aux_sym_1797 → Γ)
    (h : AuxNs2909 (aux_sym_352 L L')) :
    g • auxDef_2135 c y L L' = auxDef_2135 c y (aux_decl_574 g L) (aux_decl_574 g L') := by
  rw [auxDef_2135, auxDef_2135, aux_sym_5795, hy g L' (aux_sym_3104.1 h).2.1, smul_comm,
    aux_sym_7913 g (show Loc fun ω => L ω + L' ω from h.1.comp fun p => p.1 + p.2)]
  rfl

theorem AuxNs1144.tendsto_nhds_of_nnreal_lem_2 {E : ℕ → aux_sym_1797 → Γ} (hE : AuxNs1144 E) {y : (aux_sym_1797 → Γ) → W.M.F} (hy : Eqv y)
    (c : ℝ≥0) :
    Tendsto (aux_sym_2528 fun i => auxDef_2135 c y (E 0) (E (i + 1))) atTop (𝓝 (aux_decl_243 W c y (E 0))) := by
  convert hE.tendsto_nhds_lem_151 (z := auxDef_2135 c y) fun g L L' h => eq_of_nnreal_lem_427 hy c g L L' h using 2
  exact eq_of_nnreal_lem_159 hy c (hE.aux_sym_352 zero_ne_one)

end AuxNs3089

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {n : ℕ}

theorem zmod_eq_zero_lem_7 : aux_sym_1611 p 0 (0 : ZMod (p ^ (n + 1))) = 0 := by
  simp [aux_sym_1611]

theorem zmod_eq_lem_245 : aux_sym_1611 p 0 (1 : ZMod (p ^ (n + 1))) = 1 := by
  have : Fact (1 < p ^ (n + 1)) := ⟨Nat.one_lt_pow (Nat.succ_ne_zero _) (Fact.out : p.Prime).one_lt⟩
  simp [aux_sym_1611, ZMod.val_one]

def zmodNnrealDef_35 (D : AuxNs413 W) (c : ℝ≥0) (β : ℕ → ℝ → ℝ≥0) (L L' : aux_sym_1797 → ZMod (p ^ n)) : W.M.F :=
  aux_sym_8216 D β (zmodPrimeDef_23 p n ∘ L') ⊞₂ aux_sym_8216 D (fun _ _ => c) fun ω => zmodPrimeDef_23 p n (L ω) + zmodPrimeDef_23 p n (L' ω)

variable [W.IsDense] (D : AuxNs413 W) (c : ℝ≥0) {β : ℕ → ℝ → ℝ≥0} (hβ : ∀ i, aux_sym_5666 p (β i))

omit [W.IsDense] in
theorem aux_sym_8692 {L L' : aux_sym_1797 → ZMod (p ^ n)} (h : AuxNs2909 (aux_sym_352 L L')) :
    AuxNs2909 (aux_sym_352 (zmodPrimeDef_23 p n ∘ L) (zmodPrimeDef_23 p n ∘ L')) := by
  exact h.comp (aux_lem_18682 ((zmodPrimeDef_23 p n).prodCongr (zmodPrimeDef_23 p n)))

omit [W.IsDense] in
theorem eq_of_zmod_nnreal_lem_67 (β : ℕ → ℝ → ℝ≥0) (L : aux_sym_1797 → ZMod (p ^ n)) :
    aux_sym_8216 D β (zmodPrimeDef_23 p n ∘ L) = nnreal_aux_3 D n β L := by
  show nnreal_aux_3 D n β ((zmodPrimeDef_23 p n).symm ∘ zmodPrimeDef_23 p n ∘ L) = _
  rw [← Function.comp_assoc, Equiv.symm_comp_self]
  rfl

omit [W.IsDense] in
theorem finset_of_zmod_nnreal_lem_3 (β : ℕ → ℝ → ℝ≥0) (L L' : aux_sym_1797 → ZMod (p ^ n)) : zmodNnrealDef_35 D c β L L' =
    aux_sym_4518 (Finset.range n) (fun i => D.aux_sym_2265 (β i) (aux_sym_1611 p i ∘ L')) ⊞₂
      aux_sym_4518 (Finset.range n) fun i =>
        D.aux_sym_2265 (fun _ => c) fun ω => aux_sym_1611 p i (L ω) + aux_sym_1611 p i (L' ω) := by
  have e : ∀ (x : ZMod (p ^ n)) (i : Fin n), zmodPrimeDef_23 p n x i = aux_sym_1611 p i x := fun x i => by
    simpa using (eq_of_zmod_lem_326 i.2 (zmodPrimeDef_23 p n x)).symm
  rw [zmodNnrealDef_35, finset_eq_of_zmod_lem D (E := zmodPrimeDef_23 p n ∘ L') (u := fun i => D.aux_sym_2265 (β i) (aux_sym_1611 p i ∘ L')) fun i =>
      congrArg _ (funext fun ω => e _ i),
    finset_eq_of_zmod_lem D (u := fun i => D.aux_sym_2265 (fun _ => c) fun ω => aux_sym_1611 p i (L ω) + aux_sym_1611 p i (L' ω))
      fun i => congrArg _ (funext fun ω => by simp [e])]

include hβ

theorem eq_of_zmod_lem_106 (g : auxDef_4947) (L L' : aux_sym_1797 → ZMod (p ^ n)) (h : AuxNs2909 (aux_sym_352 L L')) :
    g • zmodNnrealDef_35 D c β L L' = zmodNnrealDef_35 D c β (aux_decl_574 g L) (aux_decl_574 g L') := by
  have u := aux_sym_8692 h
  rw [zmodNnrealDef_35, zmodNnrealDef_35, aux_sym_5795]
  congr 1
  · exact (aux_lem_16717 D hβ).eqv g _ (aux_sym_10511 u)
  · exact (aux_lem_16717 D fun _ => aux_sym_5666.const c).eqv g _ (aux_sym_10511 (aux_lem_3356 u))

theorem eq_of_zmod_nnreal_lem_63 {ϱ : ℝ≥0} (h0 : ϱ ≠ 0) (h_step_2350 : ∀ i μ, β i μ ≤ ϱ) {L L' : aux_sym_1797 → ZMod (p ^ n)}
    (h : AuxNs2909 (aux_sym_352 L L')) : aux_decl_921 L (zmodNnrealDef_35 D c β L L') = nnreal_aux_3 D n ((fun _ _ => c) ⊓ β) L := by
  rw [aux_eq_lem_9214 (Z := L) (Z' := zmodPrimeDef_23 p n ∘ L) (fun _ _ e => (zmodPrimeDef_23 p n).injective e)
    (fun _ _ e => congrArg (zmodPrimeDef_23 p n) e), ← eq_of_zmod_nnreal_lem_67]
  exact eq_of_nnreal_lem_282 D hβ (fun _ => aux_sym_5666.const c) h0 h_step_2350 (aux_sym_8692 h)

theorem of_zmod_lem_64 (hp : 3 ≤ p) {x : aux_sym_6687 W (n + 1)} (hx : Eqv x)
    (aux_sym_3679 : ∀ L, AuxNs2909 L → aux_sym_7087 (aux_sym_6141 W (n + 1) L) (x L) (nnreal_aux_3 D (n + 1) β L))
    {L L' : aux_sym_1797 → ZMod (p ^ (n + 1))} (h : AuxNs2909 (aux_sym_352 L L')) :
    aux_sym_7087 (zmodFinsetDef_2 W (n + 1) ![L, L']) (auxDef_2135 c x L L') (zmodNnrealDef_35 D c β L L') := by
  have hL : AuxNs2909 fun ω => L ω + L' ω := aux_sym_10511 (aux_lem_3356 h)
  have one : ∀ _ : ℕ, aux_sym_5666 p 1 := fun _ => aux_sym_5666.const 1
  have aux_sym_8653 : nnreal_aux_3 D (n + 1) (fun _ _ => c) (fun ω => L ω + L' ω) =
      c • aux_sym_9505 W (fun ω => L ω + L' ω) := by
    rw [show (fun (_ : ℕ) (_ : ℝ) => c) = c • fun _ : ℕ => (1 : ℝ → ℝ≥0) by funext i μ; simp,
      (integral_finset_eq_of_zmod_lem one one c hL).2.1, aux_sym_10185 hL]
  have aux_sym_2947 : AuxNs2909 fun ω α => ![L, L'] α ω := by
    convert aux_lem_17925 h (piFinTwoEquiv fun _ => _).symm using 1
    funext ω α; fin_cases α <;> rfl
  let g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (n + 1))) := !![1, 1; 0, 1]
  have hg : IsUnit g := by simp [g, Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two_of]
  have aux_sym_7933 : aux_sym_378 (g 0) ![L, L'] = fun ω => L ω + L' ω := by funext ω; simp [aux_sym_378, g, Fin.sum_univ_two]
  have l1 : aux_sym_378 (g 1) ![L, L'] = L' := by funext ω; simp [aux_sym_378, g, Fin.sum_univ_two]
  have ch := aux_sym_7565 (D := D) aux_sym_2947 g hg ![fun _ _ => c, β]
    (Fin.forall_fin_two.2 ⟨fun _ => aux_sym_5666.const c, hβ⟩)
    ![c • aux_sym_9505 W fun ω => L ω + L' ω, x L']
    (Fin.forall_fin_two.2
      ⟨by simp only [Matrix.cons_val_zero, aux_sym_7933]; exact (aux_lem_5172 _).1.smul c _ (aux_sym_9660 hL.1),
        by simp only [Matrix.cons_val_one, l1]; exact hx.aux_sym_35 (aux_sym_10511 h)⟩)
    (Fin.forall_fin_two.2 ⟨by simp only [Matrix.cons_val_zero, aux_sym_7933, aux_sym_8653]; simp [aux_sym_7087, distNnrealIInfDef],
      by simp only [Matrix.cons_val_one, l1]; exact aux_sym_3679 L' (aux_sym_10511 h)⟩) hp
  rw [finset_eq_lem_94, finset_eq_lem_94] at ch
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at ch
  rw [auxDef_2135, finset_of_zmod_nnreal_lem_3, aux_sym_7494 (x L'), aux_sym_7494 (aux_sym_4518 _ fun i => D.aux_sym_2265 (β i) _)]
  convert ch using 3 <;> funext i <;> congr 1 <;> funext ω <;>
    simp [aux_sym_623, aux_sym_378, g, Fin.sum_univ_two, zmod_eq_lem_245, zmod_eq_zero_lem_7]

omit [W.IsDense] in
theorem of_zmod_lem_87 {Ξ h_step_14826 : W.M.F} (aux_sym_2786 : aux_sym_6440.aux_sym_9799 Ξ h_step_14826) {L L' : aux_sym_1797 → ZMod (p ^ n)}
    (h : AuxNs2909 (aux_sym_352 L L'))
    (aux_sym_10934 : ∀ i < n, ∀ y, aux_sym_34 (aux_sym_352 (aux_sym_1611 p i ∘ L) (aux_sym_1611 p i ∘ L')) y → aux_sym_6440.AuxNs5301 Ξ h_step_14826 y) :
    aux_sym_6440.AuxNs5301 Ξ h_step_14826 (zmodNnrealDef_35 D c β L L') := by
  have cone := (aux_lem_1103 W.mass aux_sym_2786).cone
  have hd : ∀ i < n, AuxNs2909 (aux_sym_352 (aux_sym_1611 p i ∘ L) (aux_sym_1611 p i ∘ L')) := fun i hi =>
    aux_sym_3104.2 ⟨(aux_sym_9113 h).comp (zmod_lem_154 hi), (aux_sym_10511 h).comp (zmod_lem_154 hi),
      (aux_lem_29603 h).mono (fun _ _ e => by simp [e]) fun _ _ e => by simp [e]⟩
  rw [finset_of_zmod_nnreal_lem_3 D c β L L']
  refine cone.box _ (AuxNs5943.aux_sym_4518 cone fun i hi => ?_) _ (AuxNs5943.aux_sym_4518 cone fun i hi => ?_) <;>
    rw [Finset.mem_range] at hi
  · exact aux_sym_10934 i hi _ (aux_sym_34.mono (Eqv.aux_sym_35 (D.eqv _ (hβ i))
      (aux_sym_10511 (hd i hi)))
      fun _ _ e => congrArg Prod.snd e)
  · exact aux_sym_10934 i hi _ (aux_sym_34.mono (Eqv.aux_sym_35 (D.eqv _ (aux_sym_5666.const c))
      (aux_sym_10511 (aux_lem_3356 (hd i hi))))
      fun _ _ e => congrArg (fun z : ZMod p × ZMod p => z.1 + z.2) e)

omit hβ in
include D in
theorem eq_of_zmod_lem_212 {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → aux_sym_1797 → ZMod (p ^ n)}
    (hE : AuxNs2909 fun ω α => E α ω)
    (a : σ) {x y : W.M.F} (hx : aux_sym_34 (E a) x) (hy : aux_sym_34 (E a) y) :
    distNnrealIInfDef (zmodFinsetDef_2 W n E) x y = distNnrealIInfDef (aux_sym_6141 W n (E a)) x y := by
  have hF : AuxNs2909 fun ω (k : σ × Fin n) => (aux_sym_1611 p k.2 ∘ E k.1) ω :=
    hE.comp (aux_lem_18682 ((Equiv.arrowCongr (Equiv.refl σ)
      (Equiv.ofBijective _ (zmod_bijective_lem_5 n))).trans (Equiv.curry _ _ _).symm))
  obtain ⟨𝒦, flat, mem, aux_sym_3123, -⟩ := D.flat hF
  have aux_sym_4795 := (aux_iff_lem_1763.1 hE).1
  have aux_sym_6817 : ∀ α, aux_sym_6141 W n (E α) ∈ 𝒦 := fun α => (aux_lem_28937 flat).aux_sym_4518 fun i hi => by
    have hi := Finset.mem_range.1 hi
    rw [← aux_sym_10185 (D := D) ((aux_sym_4795 α).comp (zmod_lem_146 hi.le))]
    exact (aux_lem_28937 flat).aux_sym_4518 fun k hk => by
      have hk := Finset.mem_range.1 hk
      rw [show aux_sym_1611 p k ∘ aux_sym_27 p i ∘ E α = aux_sym_1611 p k ∘ E α from funext fun ω => eq_of_zmod_lem_174 hk hi.le _]
      exact mem _ (α, ⟨k, hk.trans hi⟩) (aux_sym_5666.const 1)
  have fix : ∀ α, aux_sym_34 (E α) (aux_sym_6141 W n (E α)) := fun α => (aux_lem_3171 n).aux_sym_35 (aux_sym_4795 α)
  rw [zmodFinsetDef_2, ← Finset.insert_erase (Finset.mem_univ a),
    eq_of_finset_lem_289 flat (Finset.notMem_erase a _) fun α _ => aux_sym_6817 α]
  refine aux_eq_lem_16358 (aux_lem_14674 hE a).symm (aux_sym_3123 _ ((aux_lem_28937 flat).aux_sym_4518 fun α _ => aux_sym_6817 α)).1
    ((aux_lem_5172 _).1.aux_sym_4518 fun β hβ =>
      (fix β).mono fun _ _ e => congrFun e ⟨β, Finset.ne_of_mem_erase hβ⟩) (fix a) hx hy

theorem aux_decl_293 (hp : 3 ≤ p) {ϱ : ℝ≥0} (h0 : ϱ ≠ 0) (h_step_2350 : ∀ i μ, β i μ ≤ ϱ) {x : aux_sym_6687 W (n + 1)}
    (hx : Eqv x)
    (aux_sym_3679 : ∀ L, AuxNs2909 L → aux_sym_7087 (aux_sym_6141 W (n + 1) L) (x L) (nnreal_aux_3 D (n + 1) β L))
    {E : ℕ → aux_sym_1797 → ZMod (p ^ (n + 1))} (hE : AuxNs1144 E) :
    aux_sym_2804 (aux_decl_243 W c x (E 0)) ^ 2 +
      distNnrealIInfDef (aux_sym_6141 W (n + 1) (E 0)) (aux_decl_243 W c x (E 0))
          (nnreal_aux_3 D (n + 1) ((fun _ _ => c) ⊓ β) (E 0)) ^ 2 ≤
        aux_sym_2804 (nnreal_aux_3 D (n + 1) ((fun _ _ => c) ⊓ β) (E 0)) ^ 2 := by
  have u0 : AuxNs2909 (E 0) := aux_sym_9113 (hE.aux_sym_352 zero_ne_one)
  have hy' := hE.tendsto_nhds_lem_151 (z := zmodNnrealDef_35 D c β) fun g L L' h => eq_of_zmod_lem_106 D c hβ g L L' h
  rw [eq_of_zmod_nnreal_lem_63 D c hβ h0 h_step_2350 (hE.aux_sym_352 zero_ne_one)] at hy'
  refine le_of_tendsto_nhds_lem_9 (hE.tendsto_nhds_of_nnreal_lem_2 hx c) hy' fun N => ?_
  have hU := hE (Fin (N + 2)) Fin.valEmbedding
  obtain ⟨Z, -, ind⟩ := aux_lem_9289 Unit hU.1
  obtain ⟨B, hB, -⟩ := hU.aux_lem_17258 ind.symm
  obtain ⟨h_step_14826, aux_sym_2786, -, -, -, aux_sym_10934⟩ :=
    lt_of_zmod_lem_11 (W := W) (n := n + 1) (E := fun α : Fin (N + 2) => E α) hU hB
  refine ⟨_, h_step_14826, aux_sym_2786, fun i hi => ⟨?_, ?_⟩, ?_⟩
  · exact of_zmod_lem_87 D c hβ aux_sym_2786 (hE.aux_sym_352 (by omega : 0 ≠ i + 1)) fun j hj y hy => aux_sym_10934 j hj y
      (hy.mono fun _ _ e => Prod.ext (congrFun e ⟨0, by omega⟩) (congrFun e ⟨i + 1, by omega⟩))
  · have hp2 := hE.aux_sym_352 (by omega : 0 ≠ i + 1)
    have aux_sym_10648 := of_zmod_lem_64 D c hβ hp hx aux_sym_3679 hp2
    let emb : Fin 2 ↪ Fin (N + 2) := ⟨![⟨0, by omega⟩, ⟨i + 1, by omega⟩], by
      intro a b h; fin_cases a <;> fin_cases b <;> simp_all [Fin.ext_iff]⟩
    have fx : ∀ {z : _ → _ → W.M.F},
        (∀ g : auxDef_4947, g • z (E 0) (E (i + 1)) = z (aux_decl_574 g (E 0)) (aux_decl_574 g (E (i + 1)))) →
          aux_sym_34 (fun ω β => E (emb β) ω) (z (E 0) (E (i + 1))) := fun hz g hg => by
      rw [hz g, show aux_decl_574 g (E 0) = E 0 from funext fun ω => congrFun (congrFun hg ω) 0,
        show aux_decl_574 g (E (i + 1)) = E (i + 1) from funext fun ω => congrFun (congrFun hg ω) 1]
    refine (iff_of_zmod_lem_17 (E := fun α : Fin (N + 2) => E α) hU emb (fx fun g => eq_of_nnreal_lem_427 hx c g _ _ hp2)
      (fx fun g => eq_of_zmod_lem_106 D c hβ g _ _ hp2)).2 ?_
    convert aux_sym_10648 using 2
    funext β
    fin_cases β <;> rfl
  · exact (eq_of_zmod_lem_212 D hU ⟨0, by omega⟩ ((of_nnreal_lem_163 hx c).aux_sym_35 u0)
      ((of_nnreal_lem_153 fun i => (aux_sym_5666.const c).min (hβ i).1).eqv.aux_sym_35 u0)).ge

end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs1266
