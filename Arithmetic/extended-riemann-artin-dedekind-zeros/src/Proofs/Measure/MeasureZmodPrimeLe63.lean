module
public import Proofs.Measure.MeasureZmodPrimeEq28
public import Proofs.Measure.MeasurableMatrixZmod
public import Proofs.Measure.MeasureMatrixDet16
public import Proofs.Measure.MeasureZmodNnreal24
public import Proofs.Finset.FinsetSumProd10
public import Proofs.Measure.MeasureMatrixDetEq8
public import Proofs.Measure.MeasureIntegralLinIndepEq2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200.AuxNs1915

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.AuxNs214 aux_sym_10207.AuxNs4689

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D) {r n : ℕ}

theorem dist_sqrt_le_of_zmod_lem_4 (hW : aux_sym_9833.auxDef_5356) (hn : 1 ≤ n) (hp : 7 ≤ p) (hrp : r < p) {𝔅 : Type}
    [Fintype 𝔅] [DecidableEq 𝔅] (L : 𝔅 → NnrealStruct2 p n) {N : Finset (OnePoint (ZMod p))} (hN : N.card = 3)
    (ℓ : OnePoint (ZMod p) → AuxNs269) (hℓ : ∀ v, (ℓ v).aux_sym_205 p = v)
    (hhi : ∀ b j μ, μ ∉ auxDef_1974 (L b).a → (L b).b j μ = 0 ∧ (L b).c j μ = 0)
    {E : aux_sym_1797 → 𝔅 × Fin (r + 1) → ZMod (p ^ n)} (hE : AuxNs2909 E) (s : AuxNs269) :
    dist (aux_sym_312 p N (fun v => aux_sym_4518 Finset.univ fun b =>
        zmodDef_159 S n ((L b).a • nnrealDef_146 r (L b).b (L b).c) (fun o l => E o (b, l)) (ℓ v)) (s.aux_sym_205 p))
      (aux_sym_4518 Finset.univ fun b => zmodDef_159 S n (nnrealIndicatorDef_4 r (L b).a (L b).b (L b).c) (fun o l => E o (b, l)) s) ≤
      (Fintype.card 𝔅 : ℝ) * Real.sqrt (aux_decl_862 p r n) := by
  classical
  have hX : ∀ b, auxDef_3059 n ((L b).a • nnrealDef_146 r (L b).b (L b).c) := fun b => by
    have hb : aux_sym_9833.AuxNs5949 n (L b).b := by
      obtain ⟨hm, hB, ha, hz⟩ := (L b).fld_371
      exact ⟨hm, hB, ha, fun m hm' => hz m ((L b).fld_2396.trans hm')⟩
    have hc : aux_sym_9833.AuxNs5949 n (L b).c := by
      obtain ⟨hm, hB, ha, hz⟩ := (L b).fld_1563
      exact ⟨hm, hB, ha, fun m hm' => hz m ((L b).fld_2396.trans hm')⟩
    exact aux_sym_10207.AuxNs214.MeasurableMatrixNs.of_nnreal_lem_409 (L b).a hb hc
  have h_step_2853 : ∀ b, AuxNs2909 (fun o (i : Fin (r + 1)) => E o (b, i)) := fun b => by
    let φ : (𝔅 × Fin (r + 1) → ZMod (p ^ n)) →+ (Fin (r + 1) → ZMod (p ^ n)) :=
      { toFun := fun x i => x (b, i)
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    have hφ : Function.Surjective φ := fun y => ⟨fun x => if x.1 = b then y x.2 else 0, by
      funext i
      simp [φ]⟩
    exact aux_sym_10207.AuxNs207.aux_lem_24513 (aux_sym_10207.AuxNs124.AuxNs4137.aux_lem_9671 φ hφ) E hE
  have h_step_53596 := ((aux_iff_lem_1763 (E := fun x o => E o x)).1 hE).2
  have key : ∀ l : List 𝔅, l.Nodup →
      dist (aux_sym_312 p N (fun v => (l.map fun b =>
          zmodDef_159 S n ((L b).a • nnrealDef_146 r (L b).b (L b).c) (fun o i => E o (b, i)) (ℓ v)).foldr (· ⊞₂ ·) 0) (s.aux_sym_205 p))
        ((l.map fun b => zmodDef_159 S n (nnrealIndicatorDef_4 r (L b).a (L b).b (L b).c) (fun o i => E o (b, i)) s).foldr (· ⊞₂ ·) 0) ≤
        (l.length : ℝ) * Real.sqrt (aux_decl_862 p r n) := by
    intro l
    induction l with
    | nil =>
      intro _
      simp only [List.map_nil, List.foldr_nil, List.length_nil, Nat.cast_zero, zero_mul]
      rw [aux_sym_4249.aux_sym_1256.AuxNs5099.aux_eq_zero_lem_2115, dist_self]
    | cons b l ih =>
      intro hl
      have hbl : b ∉ l := (List.nodup_cons.1 hl).1
      have ih' := ih (List.nodup_cons.1 hl).2
      set Z' : aux_sym_1797 → 𝔅 × Fin (r + 1) → ZMod (p ^ n) := fun o x => if x.1 = b then 0 else E o x with hZ'
      have h_step_10385 : ∀ β ∈ l, ∀ v, aux_sym_34 Z' (zmodDef_159 S n ((L β).a • nnrealDef_146 r (L β).b (L β).c) (fun o i => E o (β, i)) v) := by
        intro β hβ v
        have aux_sym_8036 : β ≠ b := fun h => hbl (h ▸ hβ)
        refine aux_sym_34.mono (aux_lem_4526 S (hX β) (h_step_2853 β) v) fun o o' h => ?_
        funext i
        have := congrFun h (β, i)
        simpa [hZ', aux_sym_8036] using this
      have h_step_23863 : ∀ (l' : List 𝔅) (g : 𝔅 → W.M.F), (∀ β ∈ l', aux_sym_34 Z' (g β)) →
          aux_sym_34 Z' ((l'.map g).foldr (· ⊞₂ ·) 0) := by
        intro l' g
        induction l' with
        | nil => intro _; exact fun g' _ => aux_sym_9332 g'
        | cons β l' ih2 =>
          intro hg
          have h1 := hg β (List.mem_cons_self ..)
          have h2 := ih2 fun γ hγ => hg γ (List.mem_cons_of_mem _ hγ)
          exact fun g' hg' => by
            show g' • (g β ⊞₂ (l'.map g).foldr (· ⊞₂ ·) 0) = g β ⊞₂ (l'.map g).foldr (· ⊞₂ ·) 0
            rw [aux_sym_5795, h1 g' hg', h2 g' hg']
      set y : OnePoint (ZMod p) → W.M.F := fun v => (l.map fun β =>
        zmodDef_159 S n ((L β).a • nnrealDef_146 r (L β).b (L β).c) (fun o i => E o (β, i)) (ℓ v)).foldr (· ⊞₂ ·) 0 with hy
      have h_step_2463 : ∀ v ∈ N, aux_sym_34 Z' (y v) := fun v _ => h_step_23863 l _ fun β hβ => h_step_10385 β hβ (ℓ v)
      have hind : Indep (fun o (i : Fin (r + 1)) => E o (b, i)) Z' := by
        have hT := aux_sym_9833.aux_lem_22004 h_step_53596
          (A := fun x o => if x.1 = b then E o x else (0 : ZMod (p ^ n)))
          (B := fun x o => if x.1 = b then (0 : ZMod (p ^ n)) else E o x)
          (fun x o o' h => by simp only [h])
          (fun x o o' h => by simp only [h])
          (fun x => by
            by_cases hx : x.1 = b
            · simp only [hx, if_true]
              exact (aux_sym_9833.aux_lem_29309 0 (h_step_53596.1 x)).symm
            · simp only [hx, if_false]
              exact aux_sym_9833.aux_lem_29309 0 (h_step_53596.1 x))
        refine hT.mono ?_ ?_
        · intro o o' h
          funext i
          have := congrFun h (b, i)
          simpa using this
        · intro o o' h
          exact h
      have hH := dist_le_of_zmod_finset_lem S hW hn hp hrp (L b) hN ℓ hℓ h_step_2463 (h_step_2853 b) hind (hhi b) s
      have aux_sym_1538 : dist (zmodFinsetDef_15 S (L b) r N ℓ y (fun o i => E o (b, i)) s)
          (zmodDef_159 S n (nnrealIndicatorDef_4 r (L b).a (L b).b (L b).c) (fun o i => E o (b, i)) s ⊞₂ aux_sym_312 p N y (s.aux_sym_205 p)) ≤
          Real.sqrt (aux_decl_862 p r n) := by
        have := Real.abs_le_sqrt hH
        rwa [abs_of_nonneg dist_nonneg] at this
      have aux_sym_5488 : dist (zmodDef_159 S n (nnrealIndicatorDef_4 r (L b).a (L b).b (L b).c) (fun o i => E o (b, i)) s ⊞₂ aux_sym_312 p N y (s.aux_sym_205 p))
          (zmodDef_159 S n (nnrealIndicatorDef_4 r (L b).a (L b).b (L b).c) (fun o i => E o (b, i)) s ⊞₂
            (l.map fun β => zmodDef_159 S n (nnrealIndicatorDef_4 r (L β).a (L β).b (L β).c) (fun o i => E o (β, i)) s).foldr (· ⊞₂ ·) 0) ≤
          (l.length : ℝ) * Real.sqrt (aux_decl_862 p r n) := by
        refine (dist_lem_19 _ _ _ _).trans ?_
        rw [dist_self, zero_add]
        exact ih'
      show dist (zmodFinsetDef_15 S (L b) r N ℓ y (fun o i => E o (b, i)) s)
          (zmodDef_159 S n (nnrealIndicatorDef_4 r (L b).a (L b).b (L b).c) (fun o i => E o (b, i)) s ⊞₂
            (l.map fun β => zmodDef_159 S n (nnrealIndicatorDef_4 r (L β).a (L β).b (L β).c) (fun o i => E o (β, i)) s).foldr (· ⊞₂ ·) 0) ≤
          ((b :: l).length : ℝ) * Real.sqrt (aux_decl_862 p r n)
      calc _ ≤ Real.sqrt (aux_decl_862 p r n) + (l.length : ℝ) * Real.sqrt (aux_decl_862 p r n) :=
            (dist_triangle _ _ _).trans (add_le_add aux_sym_1538 aux_sym_5488)
        _ = ((b :: l).length : ℝ) * Real.sqrt (aux_decl_862 p r n) := by
            rw [List.length_cons, Nat.cast_succ]
            ring
  have h := key (Finset.univ : Finset 𝔅).toList (Finset.nodup_toList _)
  rw [Finset.length_toList, Finset.card_univ] at h
  exact h

end aux_sym_10207.AuxNs200.AuxNs1915
