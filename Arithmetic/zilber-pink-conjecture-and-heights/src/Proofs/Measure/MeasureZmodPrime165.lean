module

public import Proofs.Measure.MeasureMatrixZmodLe10

namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs2796
export _root_.aux_sym_4249.aux_sym_1256.AuxNs2796 (aux_eq_lem_10742 aux_eq_lem_493 aux_lem_12544 aux_lem_9340 finsetDef_306 aux_lem_19688)
export _root_.aux_sym_4249.aux_sym_1256.AuxNs2796 (aux_lem_2025)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs2796
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
export _root_.aux_sym_4249.aux_sym_1256 (aux_sym_2528 dist_le_lem_277 aux_le_lem_8617 aux_le_lem_4739 aux_eq_lem_981 aux_le_lem_7215)
export _root_.aux_sym_4249.aux_sym_1256 (aux_le_lem_8444)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs2796
open _root_.aux_sym_4249 _root_.aux_sym_4249.aux_sym_1256 _root_.aux_sym_4249.aux_sym_1256.AuxNs2796

open aux_sym_10020 AuxNs355

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {j : ℕ}

abbrev aux_sym_9334 (p j a b : ℕ) : aux_sym_1797 → ZMod (p ^ (j + 1)) × ZMod (p ^ (j + 1)) := aux_sym_352 (aux_sym_7866 p j a) (aux_sym_7866 p j b)

def aux_sym_7406 (p j a b : ℕ) [Fact p.Prime] : aux_sym_1797 → (Fin (j + 1) → ZMod p) × (Fin (j + 1) → ZMod p) :=
  Prod.map (aux_sym_7883 p (j + 1)) (aux_sym_7883 p (j + 1)) ∘ aux_sym_9334 p j a b

def auxDef_1906 (W : zmodPrimeDef_17 p) (j m m' : ℕ) : W.M.F :=
  finsetDef_306 W (aux_sym_1563 p j 0 1 ∪ aux_sym_1563 p j m m') (aux_sym_9334 p j 0 1) (aux_sym_9334 p j m m')

def auxDef_7207 (W : zmodPrimeDef_17 p) (j m m' : ℕ) : W.M.F :=
  finsetDef_306 W (aux_sym_1563 p j 0 1 ∪ aux_sym_1563 p j m m') (aux_sym_7406 p j 0 1) (aux_sym_7406 p j m m')

def nnrealDef_220 (j : ℕ) (θ : ℝ≥0) (u : W.M.F) (i : ℕ) : W.M.F := u ⊞₂ θ • auxDef_1906 W j (2 * i + 2) (2 * i + 3)

def auxDef_1815 (W : zmodPrimeDef_17 p) (j : ℕ) : W.M.F := aux_sym_6141 W (j + 1) (aux_sym_7866 p j 0) ⊞₂ aux_sym_6141 W (j + 1) (aux_sym_7866 p j 1)

theorem aux_lem_6561 {a b : ℕ} (h : a ≠ b) : AuxStruct27 (aux_sym_1563 p j a b) (aux_sym_7406 p j a b) := by
  unfold aux_sym_7406
  exact (aux_lem_31127 h).aux_lem_472 ((aux_sym_7883 p (j + 1)).bijective.prodMap (aux_sym_7883 p (j + 1)).bijective)

theorem of_nnreal_lem_71 (D : AuxNs413 W) (γ γ' : ℕ → ℝ → ℝ≥0) (a b : ℕ) :
    aux_decl_828 (aux_sym_8429 D γ) (aux_sym_8429 D γ') (aux_sym_7406 p j a b) =
      nnreal_aux_3 D (j + 1) γ (aux_sym_7866 p j a) ⊞₂ nnreal_aux_3 D (j + 1) γ' (aux_sym_7866 p j b) := by
  simp only [aux_decl_828, aux_sym_8429, aux_sym_7406]
  congr 2 <;> funext ω <;> simp [Function.comp]

omit [Fact p.Prime] in
theorem aux_subset_lem_124 {a b d : ℕ} (ha : a < d) (hb : b < d) :
    aux_sym_1563 p j a b ⊆ finsetDef_233 (p ^ (j + 1)) aux_sym_5913 d := by
  intro x hx
  simp only [aux_sym_1563, finsetDef_233, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_range] at hx ⊢
  rcases hx with rfl | rfl
  exacts [⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩]

theorem aux_lem_3356 {Γ : Type} [Fintype Γ] [AddCommGroup Γ] {e e' : aux_sym_1797 → Γ} (h : AuxNs2909 (aux_sym_352 e e')) :
    AuxNs2909 (aux_sym_352 (fun ω => e ω + e' ω) e') := by
  have hf : Function.Bijective fun q : Γ × Γ => (q.1 + q.2, q.2) :=
    Function.bijective_iff_has_inverse.2 ⟨fun q => (q.1 - q.2, q.2), fun q => by simp,
        fun q => by simp⟩
  exact aux_lem_29502 h hf

private theorem aux_lem_1596 {A B C : Type} {a : aux_sym_1797 → A} {b : aux_sym_1797 → B} (f : A → B → C) :
    auxDef_10189 (fun ω => f (a ω) (b ω)) (aux_sym_352 a b) :=
  fun _ _ h => congrArg (fun q : A × B => f q.1 q.2) h

private theorem of_zmod_lem_181 {Z : aux_sym_1797 → ZMod (p ^ (j + 1))} (aux_sym_5944 : Loc Z) {a b : ℕ} (hab : a ≠ b)
    (h : auxDef_10189 Z (aux_sym_352 (aux_sym_7866 p j a) (aux_sym_7866 p j b))) : AuxNs6681 (aux_sym_1563 p j a b) (aux_sym_9505 W Z) :=
  ((aux_sym_9660 aux_sym_5944).mono h).aux_sym_7447 (aux_lem_31127 hab).aux_sym_242

private theorem of_zmod_lem_103 (c c' : ZMod p) (a b : ℕ) :
    auxDef_10189 (aux_sym_68 c c' (aux_sym_7866 p j a) (aux_sym_7866 p j b)) (aux_sym_352 (aux_sym_7866 p j a) (aux_sym_7866 p j b)) :=
  aux_lem_1596 fun x y => (aux_sym_7883 p (j + 1)).symm (c • aux_sym_7883 p (j + 1) x + c' • aux_sym_7883 p (j + 1) y)

private theorem aux_lem_32240 (a b : ℕ) : auxDef_10189 (aux_sym_7406 p j a b) (aux_sym_9334 p j a b) := by
  unfold aux_sym_7406; exact aux_lem_24822 _ _

private theorem aux_lem_29485 (a b : ℕ) : auxDef_10189 (aux_sym_9334 p j a b) (aux_sym_7406 p j a b) := fun ω ω' h => by
  simpa [aux_sym_7406] using congrArg (Prod.map (aux_sym_7883 p (j + 1)).symm (aux_sym_7883 p (j + 1)).symm) h

variable [W.IsDense] {d : ℕ} {Ξ h_step_14826 : W.M.F}

private theorem aux_lem_21547 (D : AuxNs413 W) : aux_sym_9505 W (aux_sym_7406 p j 0 1) =
    nnreal_aux_3 D (j + 1) (fun _ => 1) (aux_sym_7866 p j 0) ⊞₂ nnreal_aux_3 D (j + 1) (fun _ => 1) (aux_sym_7866 p j 1) := by
  rw [aux_sym_10185 (aux_lem_10079 0).aux_sym_4795, aux_sym_10185 (aux_lem_10079 1).aux_sym_4795,
    ← ((aux_lem_10079 0).aux_lem_150 (aux_lem_10079 1)
      (Finset.disjoint_singleton.2 (aux_iff_lem_757.not.2 zero_ne_one)) |> aux_sym_9780).1]
  exact aux_eq_lem_12077 (aux_lem_32240 0 1) (aux_lem_29485 0 1)

theorem AuxNs465.aux_lem_19108 (R : AuxNs465 W j d Ξ h_step_14826) {a b : ℕ} (ha : a < d) (hb : b < d) (hab : a ≠ b) :
    aux_sym_6440.AuxNs5301 Ξ h_step_14826 (aux_sym_9505 W (aux_sym_68 1 1 (aux_sym_7866 p j a) (aux_sym_7866 p j b))) := by
  obtain ⟨D⟩ := aux_lem_16472 (W := W)
  have hU : AuxNs2909 (aux_sym_68 (1 : ZMod p) 1 (aux_sym_7866 p j a) (aux_sym_7866 p j b)) :=
    (aux_lem_16389 (of_zmod_lem_124 one_ne_zero 1 (aux_lem_31127 hab).aux_sym_4795)).1
  have h := R.aux_sym_1611 D (fun _ => 1) (fun _ => aux_sym_5666.const 1) _ hU fun i hi => by
    rw [eq_of_zmod_lem_198 1 1 _ _ hi]
    intro ω ω' h
    have ha' := congrFun h ⟨a, ha⟩
    have hb' := congrFun h ⟨b, hb⟩
    simp only at ha' hb'
    simp [ha', hb']
  rwa [aux_sym_10185 hU] at h

omit [W.IsDense] in
theorem AuxNs465.of_nnreal_lem_182 (R : AuxNs465 W j d Ξ h_step_14826) (D : AuxNs413 W) {γ : ℕ → ℝ → ℝ≥0}
    (hγ : ∀ i, aux_sym_5666 p (γ i)) {a : ℕ}
    (ha : a < d) : aux_sym_6440.AuxNs5301 Ξ h_step_14826 (nnreal_aux_3 D (j + 1) γ (aux_sym_7866 p j a)) := by
  refine R.aux_sym_1611 D γ hγ _ (aux_lem_10079 a).aux_sym_4795 fun i _ ω ω' h => ?_
  have := congrFun h ⟨a, ha⟩
  simpa using this

theorem AuxNs465.aux_lem_9986 (R : AuxNs465 W j d Ξ h_step_14826) (hp : 3 ≤ p) {a b : ℕ} (ha : a < d) (hb : b < d)
    (hab : a ≠ b) :
    aux_sym_7087 Ξ (aux_sym_9505 W fun ω => aux_sym_7866 p j a ω + aux_sym_7866 p j b ω) (aux_sym_9505 W (aux_sym_68 1 1 (aux_sym_7866 p j a) (aux_sym_7866 p j b))) := by
  have hU := (aux_lem_31127 (p := p) (j := j) hab).aux_sym_4795
  have hP : AuxNs2909 (aux_sym_68 (1 : ZMod p) 1 (aux_sym_7866 p j a) (aux_sym_7866 p j b)) :=
      (aux_lem_16389 (of_zmod_lem_124 one_ne_zero 1 hU)).1
  have hS : AuxNs2909 fun ω => aux_sym_7866 p j a ω + aux_sym_7866 p j b ω := (aux_lem_16389 (aux_lem_3356 hU)).1
  unfold aux_sym_7087
  rw [R.two a ha b hb hab _ _ (of_zmod_lem_181 hS.1 hab (aux_lem_1596 (· + ·)))
    (of_zmod_lem_181 hP.1 hab (of_zmod_lem_103 1 1 a b))]
  exact aux_lem_17566 hp hU

theorem AuxNs465.of_nnreal_lem_187 (R : AuxNs465 W j d Ξ h_step_14826) (hp : 3 ≤ p) {m m' : ℕ} (hm : 2 ≤ m ∧ 2 ≤ m' ∧ m ≠ m')
    (hd : m < d ∧ m' < d)
    {u b : W.M.F} (hu : aux_sym_34 (aux_sym_9334 p j 0 1) u) (hb : aux_sym_34 (aux_sym_9334 p j 0 1) b) (aux_sym_1352 : aux_sym_6440.AuxNs5301 Ξ h_step_14826 b)
    (aux_sym_3679 : aux_sym_7087 (auxDef_1815 W j) u b) (θ : ℝ≥0) :
    aux_sym_7087 Ξ (u ⊞₂ θ • auxDef_1906 W j m m') (b ⊞₂ θ • auxDef_7207 W j m m') ∧
      aux_sym_6440.AuxNs5301 Ξ h_step_14826 (b ⊞₂ θ • auxDef_7207 W j m m') := by
  obtain ⟨h_step_15217, h_step_52451, hmm⟩ := hm
  obtain ⟨h_step_23904, h_step_10397⟩ := hd
  have d0 : 0 < d := by omega
  have d1 : 1 < d := by omega
  have hIJ : Disjoint (aux_sym_1563 p j 0 1) (aux_sym_1563 p j m m') := aux_lem_10111 (by omega)
  have aux_sym_1691 : aux_sym_6440.AuxNs5301 Ξ h_step_14826 (finsetDef_215 W (aux_sym_1563 p j 0 1 ∪ aux_sym_1563 p j m m')) :=
    R.neg _ (Finset.union_subset (aux_subset_lem_124 d0 d1) (aux_subset_lem_124 h_step_23904 h_step_10397))
  have aux_sym_6304 := aux_lem_18574 R.aux_sym_2786
  have i0 := (aux_lem_31127 (p := p) (j := j) (show 0 ≠ m by omega)).aux_lem_150
      (aux_lem_31127 (show 1 ≠ m' by omega))
    (aux_lem_10111 (by omega))
  have aux_sym_6936 : Indep (fun ω => aux_sym_7866 p j 0 ω + aux_sym_7866 p j m ω) (fun ω => aux_sym_7866 p j 1 ω + aux_sym_7866 p j m' ω) :=
    i0.mono (aux_lem_1596 (· + ·)) (aux_lem_1596 (· + ·))
  have h_step_20903 : Indep (aux_sym_68 (1 : ZMod p) 1 (aux_sym_7866 p j 0) (aux_sym_7866 p j m))
      (aux_sym_68 (1 : ZMod p) 1 (aux_sym_7866 p j 1) (aux_sym_7866 p j m')) :=
    i0.mono (of_zmod_lem_103 1 1 0 m) (of_zmod_lem_103 1 1 1 m')
  have aux_sym_5370 : aux_sym_9505 W (fun ω => aux_sym_9334 p j 0 1 ω + aux_sym_9334 p j m m' ω) =
      aux_sym_9505 W (fun ω => aux_sym_7866 p j 0 ω + aux_sym_7866 p j m ω) ⊞₂ aux_sym_9505 W (fun ω => aux_sym_7866 p j 1 ω + aux_sym_7866 p j m' ω) :=
    (aux_sym_9780 aux_sym_6936).1
  have aux_sym_1682 : aux_sym_9505 W (fun ω => aux_sym_7406 p j 0 1 ω + aux_sym_7406 p j m m' ω) =
      aux_sym_9505 W (aux_sym_68 (1 : ZMod p) 1 (aux_sym_7866 p j 0) (aux_sym_7866 p j m)) ⊞₂
        aux_sym_9505 W (aux_sym_68 (1 : ZMod p) 1 (aux_sym_7866 p j 1) (aux_sym_7866 p j m')) := by
    rw [← (aux_sym_9780 h_step_20903).1]
    refine aux_eq_lem_12077 (fun ω ω' h => ?_) (fun ω ω' h => ?_) <;>
      [have e := congrArg (Prod.map (aux_sym_7883 p (j + 1)) (aux_sym_7883 p (j + 1))) h;
        have e := congrArg (Prod.map (aux_sym_7883 p (j + 1)).symm (aux_sym_7883 p (j + 1)).symm) h] <;>
      exact Prod.ext (by simpa [aux_sym_68, aux_sym_7406] using congrArg Prod.fst e)
        (by simpa [aux_sym_68, aux_sym_7406] using congrArg Prod.snd e)
  have h_step_28570 : aux_sym_6440.AuxNs5301 Ξ h_step_14826 (aux_sym_9505 W (fun ω => aux_sym_7406 p j 0 1 ω + aux_sym_7406 p j m m' ω)) :=
    aux_sym_1682 ▸ aux_sym_6304.box _ (R.aux_lem_19108 d0 h_step_23904 (by omega)) _ (R.aux_lem_19108 d1 h_step_10397 (by omega))
  have h_step_46425 : aux_sym_7087 Ξ (aux_sym_9505 W (fun ω => aux_sym_9334 p j 0 1 ω + aux_sym_9334 p j m m' ω))
      (aux_sym_9505 W (fun ω => aux_sym_7406 p j 0 1 ω + aux_sym_7406 p j m m' ω)) := by
    rw [aux_sym_5370, aux_sym_1682]
    refine (aux_le_lem_9550 R.aux_sym_2786 (R.aux_lem_19108 d0 h_step_23904 (by omega)) (R.aux_lem_19108 d1 h_step_10397 (by omega))
      (R.aux_lem_9986 hp d0 h_step_23904 (by omega)) (R.aux_lem_9986 hp d1 h_step_10397 (by omega))).2 (le_of_eq ?_)
    rw [(aux_sym_9780 aux_sym_6936).2, (aux_sym_9780 h_step_20903).2]
  have hI := aux_lem_31127 (p := p) (j := j) zero_ne_one
  have aux_sym_8570 := hI.aux_sym_352 (aux_lem_31127 hmm) hIJ
  have h_step_13284 : ∀ {Γ : Type} {Z : aux_sym_1797 → Γ}, Loc Z →
      auxDef_10189 Z (aux_sym_352 (aux_sym_9334 p j 0 1) (aux_sym_9334 p j m m')) →
      aux_sym_6129 (aux_sym_9505 W Z) (finsetDef_215 W (aux_sym_1563 p j 0 1 ∪ aux_sym_1563 p j m m')) = -aux_sym_2804 (aux_sym_9505 W Z) ^ 2 := by
    intro Γ Z aux_sym_5944 hf
    have hon : (aux_sym_788.aux_decl_51 (aux_sym_1563 p j 0 1 ∪ aux_sym_1563 p j m m')).aux_sym_7508 (aux_sym_9505 W Z) :=
      aux_lem_19688 aux_sym_8570.is ((aux_sym_9660 aux_sym_5944).mono hf)
    have := aux_lem_2025 hon
    rw [aux_sym_8570.is.top (W := W), eq_of_finset_lem_426] at this
    rw [aux_eq_lem_12804 (W := W) aux_sym_5944, ← aux_eq_lem_981 (W := W) aux_sym_8570.aux_sym_4795.1 hf]
    unfold aux_sym_10020.aux_sym_5591 at this
    linarith [aux_sym_10020.aux_sym_876 (aux_sym_9505 W Z) (finsetDef_215 W (aux_sym_1563 p j 0 1 ∪ aux_sym_1563 p j m m')),
      aux_sym_10020.aux_sym_876 (aux_sym_9505 W Z) (aux_sym_9505 W (aux_sym_352 (aux_sym_9334 p j 0 1) (aux_sym_9334 p j m m')))]
  have aux_sym_7881 : Loc fun ω => aux_sym_9334 p j 0 1 ω + aux_sym_9334 p j m m' ω := aux_sym_8570.aux_sym_4795.1.aux_decl_1006 (aux_lem_1596 (· + ·))
  have aux_sym_9992 : auxDef_10189 (fun ω => aux_sym_7406 p j 0 1 ω + aux_sym_7406 p j m m' ω) (aux_sym_352 (aux_sym_9334 p j 0 1) (aux_sym_9334 p j m m')) :=
    aux_lem_1596 fun x y =>
      Prod.map (aux_sym_7883 p (j + 1)) (aux_sym_7883 p (j + 1)) x + Prod.map (aux_sym_7883 p (j + 1)) (aux_sym_7883 p (j + 1)) y
  have aux_sym_10039 : aux_sym_7087 Ξ (auxDef_1906 W j m m') (auxDef_7207 W j m m') := by
    refine (aux_le_lem_9550 R.aux_sym_2786 h_step_28570 aux_sym_1691 h_step_46425 (aux_lem_9468 _ _)).2 (le_of_eq ?_)
    rw [h_step_13284 (aux_sym_8570.aux_sym_4795.1.aux_decl_1006 aux_sym_9992) aux_sym_9992, h_step_13284 aux_sym_7881 (aux_lem_1596 (· + ·)), h_step_46425.aux_decl_3.2.1]
  have h_step_35361 : aux_sym_6440.AuxNs5301 Ξ h_step_14826 (auxDef_7207 W j m m') := aux_sym_6304.box _ h_step_28570 _ aux_sym_1691
  have aux_sym_6092 : aux_sym_7087 Ξ u b := by
    unfold aux_sym_7087; rwa [R.two 0 d0 1 d1 zero_ne_one u b (hu.aux_sym_7447 hI.aux_sym_242) (hb.aux_sym_7447 hI.aux_sym_242)]
  have h_step_5901 : aux_sym_9505 W (aux_sym_7406 p j 0 1) = aux_sym_9505 W (aux_sym_9334 p j 0 1) := aux_eq_lem_12077 (aux_lem_32240 0 1) (aux_lem_29485 0 1)
  have h_step_30108 : aux_sym_6440.AuxNs5301 Ξ h_step_14826 (aux_sym_9505 W (aux_sym_9334 p j 0 1)) := by
    obtain ⟨D⟩ := aux_lem_16472 (W := W)
    rw [← h_step_5901, aux_lem_21547 D]
    exact aux_sym_6304.box _ (R.of_nnreal_lem_182 D (fun _ => aux_sym_5666.const 1) d0) _
        (R.of_nnreal_lem_182 D (fun _ => aux_sym_5666.const 1) d1)
  have h_step_45341 := aux_le_lem_7215 R.aux_sym_2786 aux_sym_1352 h_step_30108 (x := u)
  rw [show distNnrealIInfDef Ξ u b = 0 from aux_sym_6092, zero_mul, add_zero] at h_step_45341
  obtain ⟨B, hB, h_step_6099⟩ := (aux_eq_lem_493 (W := W) hI (aux_lem_31127 hmm) hIJ).1
  obtain ⟨B', hB', h_step_33642⟩ := (aux_eq_lem_493 (W := W) (aux_lem_6561 zero_ne_one) (aux_lem_6561 hmm) hIJ).1
  have h_step_34884 : aux_sym_34 (aux_sym_7406 p j 0 1) b := hb.mono (aux_lem_29485 0 1)
  have pu := aux_lem_2025 (aux_lem_19688 hB hu)
  have pb := aux_lem_2025 (aux_lem_19688 hB' h_step_34884)
  unfold aux_sym_10020.aux_sym_5591 at pu pb
  rw [hB.top, h_step_6099] at pu
  rw [hB'.top, h_step_33642, h_step_5901] at pb
  refine ⟨(aux_le_lem_9550 R.aux_sym_2786 aux_sym_1352 (aux_sym_6304.smul θ _ h_step_35361) aux_sym_6092 (aux_lem_9340 aux_sym_10039 θ)).2 ?_,
    aux_sym_6304.box _ aux_sym_1352 _ (aux_sym_6304.smul θ _ h_step_35361)⟩
  rw [aux_sym_10020.eq_of_nnreal_lem_359, aux_sym_10020.eq_of_nnreal_lem_359]
  exact mul_le_mul_of_nonneg_left (by unfold auxDef_1906 auxDef_7207; linarith) θ.coe_nonneg

omit [W.IsDense] in
theorem of_nnreal_lem_148 {u : W.M.F} (hu : aux_sym_34 (aux_sym_9334 p j 0 1) u) (θ : ℝ≥0) (i : ℕ) :
    AuxNs6681 (aux_sym_1563 p j 0 1 ∪ aux_sym_1563 p j (2 * i + 2) (2 * i + 3)) (nnrealDef_220 j θ u i) := by
  have C := (of_finset_lem_31 (X := W.M.F) (aux_sym_1563 p j 0 1 ∪ aux_sym_1563 p j (2 * i + 2) (2 * i + 3))).1
  exact C.box _ ((hu.aux_sym_7447 (aux_lem_31127 (by omega)).aux_sym_242).mono Finset.subset_union_left) _
    (C.smul θ _ (aux_lem_12544 (aux_lem_31127 (by omega)) (aux_lem_31127 (by omega))
      (aux_lem_10111 (by omega))))

theorem aux_decl_293 (D : AuxNs413 W) (hp : 3 ≤ p) {γ γ' : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, aux_sym_5666 p (γ i))
    (hγ' : ∀ i, aux_sym_5666 p (γ' i)) (θ : ℝ≥0) {u ξ : W.M.F} (hu : aux_sym_34 (aux_sym_9334 p j 0 1) u)
    (aux_sym_3679 : aux_sym_7087 (auxDef_1815 W j) u (nnreal_aux_3 D (j + 1) γ (aux_sym_7866 p j 0) ⊞₂ nnreal_aux_3 D (j + 1) γ' (aux_sym_7866 p j 1)))
    (hξ : ξ = nnreal_aux_3 D (j + 1) (γ - fun _ _ => θ) (aux_sym_7866 p j 0) ⊞₂
      nnreal_aux_3 D (j + 1) (γ' - fun _ _ => θ) (aux_sym_7866 p j 1)) :
    ∃ C : ℝ, ∀ m N : ℕ, ∃ r, 0 ≤ r ∧
      aux_sym_2804 (aux_sym_2528 (fun i => nnrealDef_220 j θ u (m + i)) N) ^ 2 + r ^ 2 ≤ aux_sym_2804 ξ ^ 2 + C / (N + 1) ∧
      ∀ x, AuxNs6681 (aux_sym_1563 p j 0 1) x →
        distNnrealIInfDef (auxDef_1815 W j) x ξ ≤ dist x (aux_sym_2528 (fun i => nnrealDef_220 j θ u (m + i)) N) + r + √(C / (N + 1)) := by
  have aux_sym_3303 := aux_lem_6561 (p := p) (j := j) zero_ne_one
  have hU := (aux_lem_31127 (p := p) (j := j) zero_ne_one).aux_sym_4795
  have hs : ∀ {g : ℕ → ℝ → ℝ≥0}, (∀ i, aux_sym_5666 p (g i)) →
      (∀ i, aux_sym_5666 p ((g - fun _ _ => θ : ℕ → ℝ → ℝ≥0) i)) ∧
        ∀ i, aux_sym_5666 p ((g ⊓ fun _ _ => θ : ℕ → ℝ → ℝ≥0) i) :=
    fun h => ⟨fun i => (h i).aux_sym_60 measurable_const, fun i => (h i).min measurable_const⟩
  obtain ⟨hα, hβ⟩ := hs hγ
  obtain ⟨hα', hβ'⟩ := hs hγ'
  have h1 : ∀ i, aux_sym_5666 p ((fun _ => 1 : ℕ → ℝ → ℝ≥0) i) := fun _ => aux_sym_5666.const 1
  have aux_sym_3402 := (of_nnreal_lem_208 (n := j + 1) D hγ θ).aux_decl_828 (of_nnreal_lem_208 (n := j + 1) D hγ' θ)
  have h_step_14710 := of_nnreal_lem_71 (j := j) D (γ ⊓ fun _ _ => θ) (γ' ⊓ fun _ _ => θ) 0 1
  set aux_sym_9930 := aux_decl_828 (aux_sym_8429 (n := j + 1) D (γ ⊓ fun _ _ => θ)) (aux_sym_8429 D (γ' ⊓ fun _ _ => θ)) with h_step_388
  have hb : nnreal_aux_3 D (j + 1) γ (aux_sym_7866 p j 0) ⊞₂ nnreal_aux_3 D (j + 1) γ' (aux_sym_7866 p j 1) =
      ξ ⊞₂ aux_sym_9930 (aux_sym_7406 p j 0 1) := by
    rw [hξ, h_step_14710, ← (aux_lem_18576 D hα hα' hβ hβ' hU).1]
    congr 2 <;> funext i μ <;> simp only [Pi.add_apply, Pi.sub_apply, Pi.inf_apply] <;>
      [rcases le_total (γ i μ) θ with h | h; rcases le_total (γ' i μ) θ with h | h] <;>
          simp [h, tsub_add_cancel_of_le, tsub_eq_zero_of_le]
  have h_step_40957 : aux_sym_34 (aux_sym_7406 p j 0 1) ξ := by
    rw [hξ, ← of_nnreal_lem_71]
    exact aux_lem_10403 (aux_lem_15069 D hα).eqv (aux_lem_15069 D hα').eqv aux_sym_3303.aux_sym_4795
  have hip : θ * aux_sym_6129 ξ (aux_sym_9505 W (aux_sym_7406 p j 0 1)) ≤ aux_sym_6129 ξ (aux_sym_9930 (aux_sym_7406 p j 0 1)) := by
    rw [aux_lem_21547 D, h_step_14710, hξ, (aux_lem_18576 D hα hα' h1 h1 hU).2, (aux_lem_18576 D hα hα' hβ hβ' hU).2,
      (integral_finset_eq_of_zmod_lem hα h1 0 (aux_lem_10079 0).aux_sym_4795).2.2, (integral_finset_eq_of_zmod_lem hα' h1 0 (aux_lem_10079 1).aux_sym_4795).2.2,
      (integral_finset_eq_of_zmod_lem hα hβ 0 (aux_lem_10079 0).aux_sym_4795).2.2, (integral_finset_eq_of_zmod_lem hα' hβ' 0 (aux_lem_10079 1).aux_sym_4795).2.2]
    apply le_of_eq
    rw [mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ => ?_ <;>
        rw [← MeasureTheory.integral_const_mul] <;>
      congr 1 <;> funext μ <;> simp only [Pi.sub_apply, Pi.inf_apply]
    all_goals
      rcases le_total (γ i μ) θ with h | h <;> rcases le_total (γ' i μ) θ with h' | h' <;>
        simp [tsub_eq_zero_of_le, h, h', mul_comm]
  refine ⟨aux_sym_2804 (aux_decl_828 (aux_sym_8429 (n := j + 1) D ((fun _ _ => θ) - γ)) (aux_sym_8429 D ((fun _ _ => θ) - γ'))
      (aux_sym_7406 p j 0 1)) ^ 2, fun m N => ?_⟩
  obtain ⟨Ξ, h_step_14826, R⟩ := aux_exists_lem_588 W j (2 * (m + N) + 4)
  have B := aux_sym_3402.aux_sym_2528 aux_sym_3303 (J := fun i => aux_sym_1563 p j (2 * (m + i) + 2) (2 * (m + i) + 3))
    (w := fun i => aux_sym_7406 p j (2 * (m + i) + 2) (2 * (m + i) + 3)) (fun i => aux_lem_6561 (by omega))
    (fun i => aux_lem_10111 (by omega)) (fun i i' h => aux_lem_10111 (by omega)) h_step_40957 hip N
  have aux_sym_1352 : aux_sym_6440.AuxNs5301 Ξ h_step_14826 (ξ ⊞₂ aux_sym_9930 (aux_sym_7406 p j 0 1)) :=
    hb ▸ (aux_lem_18574 R.aux_sym_2786).box _ (R.of_nnreal_lem_182 D hγ (by omega)) _ (R.of_nnreal_lem_182 D hγ' (by omega))
  have hbf : aux_sym_34 (aux_sym_9334 p j 0 1) (ξ ⊞₂ aux_sym_9930 (aux_sym_7406 p j 0 1)) := by
    rw [← hb, ← of_nnreal_lem_71]
    exact (aux_lem_10403 (aux_lem_15069 D hγ).eqv (aux_lem_15069 D hγ').eqv aux_sym_3303.aux_sym_4795).mono (aux_lem_32240 0 1)
  have aux_sym_4092 : aux_sym_7087 (auxDef_1815 W j) u (ξ ⊞₂ aux_sym_9930 (aux_sym_7406 p j 0 1)) := hb ▸ aux_sym_3679
  let y : ℕ → W.M.F := fun i => if i ≤ N then (ξ ⊞₂ aux_sym_9930 (aux_sym_7406 p j 0 1)) ⊞₂ θ • finsetDef_306 W (aux_sym_1563 p j 0 1 ∪
    aux_sym_1563 p j (2 * (m + i) + 2) (2 * (m + i) + 3)) (aux_sym_7406 p j 0 1)
      (aux_sym_7406 p j (2 * (m + i) + 2) (2 * (m + i) + 3)) else 0
  let x : ℕ → W.M.F := fun i => if i ≤ N then nnrealDef_220 j θ u (m + i) else 0
  have hxy : ∀ i, aux_sym_7087 Ξ (x i) (y i) ∧ aux_sym_6440.AuxNs5301 Ξ h_step_14826 (y i) := fun i => by
    by_cases hi : i ≤ N
    · simp only [x, y, if_pos hi]
      exact R.of_nnreal_lem_187 hp ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩ hu hbf aux_sym_1352 aux_sym_4092 θ
    · simp only [x, y, if_neg hi]
      exact ⟨aux_lem_9468 _ _, (aux_lem_18574 R.aux_sym_2786).zero⟩
  have aux_sym_4453 := aux_le_lem_8444 R.aux_sym_2786 (fun i => (hxy i).2) (fun i => (hxy i).1) N
  have ex : aux_sym_2528 x N = aux_sym_2528 (fun i => nnrealDef_220 j θ u (m + i)) N := aux_eq_lem_10742 fun i hi => if_pos hi
  have aux_sym_5223 := aux_eq_lem_10742 (u := y) (N := N) fun i hi => if_pos hi
  rw [ex] at aux_sym_4453
  rw [← aux_sym_5223] at B
  refine ⟨distNnrealIInfDef Ξ (aux_sym_2528 (fun i => nnrealDef_220 j θ u (m + i)) N) (aux_sym_2528 y N), aux_le_lem_8617 _ _ _,
    by nlinarith [B.1, aux_sym_4453], ?_⟩
  intro z hz
  have h_step_16436 : AuxNs6681 (aux_sym_1563 p j 0 1) ξ := h_step_40957.aux_sym_7447 aux_sym_3303.aux_sym_242
  have e2 : distNnrealIInfDef (auxDef_1815 W j) z ξ = distNnrealIInfDef Ξ z ξ :=
    (R.two 0 (by omega) 1 (by omega) zero_ne_one z ξ hz h_step_16436).symm
  have aux_sym_9739 := Real.abs_le_sqrt B.2
  rw [abs_of_nonneg dist_nonneg] at aux_sym_9739
  linarith [aux_le_lem_4739 Ξ z (aux_sym_2528 (fun i => nnrealDef_220 j θ u (m + i)) N) ξ,
    aux_le_lem_4739 Ξ (aux_sym_2528 (fun i => nnrealDef_220 j θ u (m + i)) N) (aux_sym_2528 y N) ξ,
    dist_le_lem_277 Ξ z (aux_sym_2528 (fun i => nnrealDef_220 j θ u (m + i)) N), dist_le_lem_277 Ξ (aux_sym_2528 y N) ξ]

end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs2796
