module
public import Proofs.Measure.MeasureZmodPrime105
public import Proofs.Measure.MeasurableMeasureMatrix11
public import Proofs.Measure.MeasureMatrixDetEq8
public import Proofs.Matrix.MatrixDetFinsetMem
public import Proofs.Measure.MeasureIntegrableIntegral105
public import Proofs.Measure.MeasureZmodPrime123
public import Proofs.Measure.MeasureIntegralMatrixEq6
public import Proofs.Measure.MeasureZmodPrime149
public import Proofs.ZMod.ZmodPrimeNnrealLe4
public import Proofs.Measure.MeasureIntegralZmod13
public import Proofs.Measure.MeasureFinsetCard2
public import Proofs.Measure.MeasureZmodFinsetIff2
public import Proofs.Measure.MeasureFilterDistEqZero3
public import Proofs.Measure.MeasureFilterDistEq14
public import Proofs.Measure.MeasureMatrixTendsto13
public import Proofs.Measure.MeasureFilterDistEq13
public import Proofs.Measure.MeasureFilterDistLe15
public import Proofs.Finset.NnrealFinsetCardEq5
public import Proofs.Metric.DistNnrealFinsetEq12
public import Proofs.ZMod.ZmodPrimeNnrealMem

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs829.AuxNs5731
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355 aux_sym_10033

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} {r n : ℕ}

variable (S : aux_sym_10109 D)

omit [W.IsDense] in
private theorem of_finset_lem_51 {Ξ h_step_14826 : W.M.F} (h : aux_sym_6440.aux_sym_9799 Ξ h_step_14826) {σ : Type} (s : Finset σ) (u : σ → W.M.F)
    (hu : ∀ i ∈ s, aux_sym_6440.AuxNs5301 Ξ h_step_14826 (u i)) : aux_sym_6440.AuxNs5301 Ξ h_step_14826 (aux_sym_4518 s u) := by
  unfold aux_sym_4518
  have hl : ∀ i ∈ s.toList, aux_sym_6440.AuxNs5301 Ξ h_step_14826 (u i) := fun i hi => hu i (Finset.mem_toList.mp hi)
  generalize s.toList = l at hl ⊢
  induction l with
  | nil => exact h.aux_lem_30355 0
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact h.aux_lem_29127 (hl a (by simp)) (ih fun i hi => hl i (by simp [hi]))

omit [W.IsDense] in
private theorem aux_lem_19753 (Ξ x : W.M.F) : aux_sym_1256.aux_sym_7087 Ξ x x :=
  le_antisymm ((dist_le_lem_277 Ξ x x).trans (by simp)) (aux_le_lem_8617 Ξ x x)

private theorem aux_lem_25377 {R σ : Type} [CommRing R] [Fintype R] [Fintype σ] [DecidableEq σ]
    {X : aux_sym_1797 → σ → R} (hX : AuxNs2909 X) (g : Matrix σ σ R) (k : σ) (hk : g k k = 1) :
    AuxNs2909 fun ω => ∑ l, g k l * X ω l := by
  let f : (σ → R) →+ R :=
    { toFun := fun x => ∑ l, g k l * x l
      map_zero' := by simp
      map_add' := fun x y => by simp [mul_add, Finset.sum_add_distrib] }
  have hf : Function.Surjective f := by
    intro t
    refine ⟨Pi.single k t, ?_⟩
    simp [f, Pi.single_apply, hk]
  exact hX.comp (aux_lem_30302 f hf)

private theorem zmod_eq_lem_138 {m : ℕ} (x : ZMod (p ^ (m + 1))) :
    aux_sym_1611 p 0 x = ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero m)) (ZMod p) x := by
  rw [ZMod.castHom_apply, ZMod.cast_eq_val]
  unfold aux_sym_1611
  rw [pow_zero, Nat.div_one]

omit [Fact p.Prime] in
private theorem of_nnreal_lem_115 {m : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : aux_sym_9833.AuxNs5949 m a) (i : ℕ) : aux_sym_5666 p (a i) := by
  obtain ⟨hm, ⟨B, hB⟩, -, -⟩ := ha
  exact ⟨hm i, ⟨B, by rintro _ ⟨μ, -, rfl⟩; exact hB i μ⟩⟩

omit [Fact p.Prime] in
private theorem nnreal_lem_57 : aux_sym_5666 p (0 : ℝ → ℝ≥0) :=
  ⟨measurable_const, ⟨0, by rintro _ ⟨μ, -, rfl⟩; simp⟩⟩

omit [Fact p.Prime] in
private theorem nnreal_eq_zero_lem_3 : aux_sym_9833.aux_sym_23 p (0 : ℝ → ℝ≥0) = 0 := by
  funext μ; unfold aux_sym_9833.aux_sym_23; simp

theorem finset_le_of_zmod_lem_2 {Z : aux_sym_1797 → Fin (r + 1) → ZMod (p ^ n)} (aux_sym_5944 : AuxNs2909 Z) {Δ : Type} {Z' : aux_sym_1797 → Δ}
    (h_step_29191 : Indep Z Z') (N : Finset (OnePoint (ZMod p))) (T : OnePoint (ZMod p) → aux_decl_584 r)
    (hT : ∀ v, auxDef_3059 n (T v)) (ℓ : OnePoint (ZMod p) → AuxNs269) {y : OnePoint (ZMod p) → W.M.F}
    (hy : ∀ v ∈ N, aux_sym_34 Z' (y v)) (s : OnePoint (ZMod p)) :
    aux_sym_2804 (aux_sym_312 p N (fun v => zmodDef_159 S n (T v) Z (ℓ v) ⊞₂ y v) s) ≤
      aux_sym_2804 (aux_sym_312 p N (fun v => aux_sym_4518 (Finset.range n) (fun j => zmodNnrealFinsetDef_4 D (fun i => T v i j) (zmodDef_142 Z j) (ℓ v)) ⊞₂
        y v) s) := by
  classical
  rcases n with _ | m
  · have h0 : ∀ v, zmodDef_159 S 0 (T v) Z (ℓ v) ⊞₂ y v =
        aux_sym_4518 (Finset.range 0) (fun j => zmodNnrealFinsetDef_4 D (fun i => T v i j) (zmodDef_142 Z j) (ℓ v)) ⊞₂ y v := by
      intro v
      have hc : ∀ (a : ℕ → ℝ → ℝ≥0) (X : aux_sym_1797 → ZMod (p ^ 0)), aux_sym_9833.zmodPrimeNnrealDef_6 S 0 a X = 0 := by
        intro a X
        simp [aux_sym_9833.zmodPrimeNnrealDef_6, aux_sym_4518]
      have hz : ∀ (a : Fin (r + 1) → ℕ → ℝ → ℝ≥0) (X : aux_sym_1797 → Fin (r + 1) → ZMod (p ^ 0)),
          aux_sym_9833.Cone.aux_decl_413 S 0 a X = 0 := by
        intro a X
        exact AuxNs2796.eq_zero_of_finset_lem_6 fun α _ => hc _ _
      have ht : zmodDef_159 S 0 (T v) Z (ℓ v) = 0 := by
        rcases ℓ v with _ | u
        · exact hz _ _
        · exact hz _ _
      have hb : (aux_sym_4518 (Finset.range 0) fun j => zmodNnrealFinsetDef_4 D (fun i => T v i j) (zmodDef_142 Z j) (ℓ v)) = 0 :=
        AuxNs2796.eq_zero_of_finset_lem_6 (by simp)
      rw [ht, hb]
    exact le_of_eq (congrArg aux_sym_2804 (aux_eq_lem_16612 (fun v _ => h0 v) s))
  · have hp : 3 ≤ p := le_trans (by norm_num) S.aux_sym_9678
    set E : Fin (r + 1) → aux_sym_1797 → ZMod (p ^ (m + 1)) := fun α ω => Z ω α with hE
    have h_step_54047 : AuxNs2909 fun ω α => E α ω := aux_sym_5944
    obtain ⟨B, hB, h_step_10233⟩ := AuxNs2909.aux_lem_17258 h_step_54047 h_step_29191
    obtain ⟨h_step_14826, h_step_19063, -, -, hoff, h_step_24235⟩ := aux_lt_lem_943 (W := W) h_step_54047 hB
    have hud : ∀ j < m + 1, AuxNs2909 (zmodDef_142 Z j) := by
      intro j hj
      have h := AuxNs4970.aux_sym_8692 h_step_54047
      let f : (Fin (r + 1) × Fin (m + 1) → ZMod p) →+ (Fin (r + 1) → ZMod p) :=
        { toFun := fun x α => x (α, ⟨j, hj⟩), map_zero' := rfl, map_add' := fun _ _ => rfl }
      have hf : Function.Surjective f := fun z => ⟨fun q => z q.1, rfl⟩
      exact h.comp (aux_lem_30302 f hf)
    have h_step_3006 : ∀ v i j, aux_sym_5666 p (T v i j) := fun v i j => of_nnreal_lem_115 (hT v i) j
    have h_step_30964 : ∀ v (w : AuxNs269), ∀ j < m + 1, AuxNs3846 (zmodNnrealFinsetDef_4 D (fun i => T v i j) (zmodDef_142 Z j) w) ∧
        aux_sym_34 (zmodDef_142 Z j) (zmodNnrealFinsetDef_4 D (fun i => T v i j) (zmodDef_142 Z j) w) :=
      fun v w j hj => of_zmod_nnreal_lem (hud j hj) (fun i => h_step_3006 v i j) w
    have h_step_47341 : ∀ v (w : AuxNs269), aux_sym_6440.AuxNs5301 (zmodFinsetDef_2 W (m + 1) E) h_step_14826
        (aux_sym_4518 (Finset.range (m + 1)) fun j => zmodNnrealFinsetDef_4 D (fun i => T v i j) (zmodDef_142 Z j) w) := fun v w =>
      of_finset_lem_51 h_step_19063 _ _ fun j hj => h_step_24235 j (Finset.mem_range.mp hj) _ (h_step_30964 v w j (Finset.mem_range.mp hj)).2
    have h_step_48183 : ∀ v (w : AuxNs269), AuxNs3846 (aux_sym_4518 (Finset.range (m + 1)) fun j => zmodNnrealFinsetDef_4 D (fun i => T v i j) (zmodDef_142 Z j) w) ∧
        aux_sym_34 Z (aux_sym_4518 (Finset.range (m + 1)) fun j => zmodNnrealFinsetDef_4 D (fun i => T v i j) (zmodDef_142 Z j) w) := by
      intro v w
      obtain ⟨𝒦, h_step_11735, hmem, h_step_1732⟩ := nnreal_lt_of_zmod_lem (D := D) aux_sym_5944 w
      exact h_step_1732 _ (h_step_11735.aux_mem_lem_868 fun j hj => hmem _ (fun i => h_step_3006 v i j) j (Finset.mem_range.mp hj))
    have h_step_7688 : ∀ v (w : AuxNs269), aux_sym_1256.aux_sym_7087 (zmodFinsetDef_2 W (m + 1) E) (zmodDef_159 S (m + 1) (T v) Z w)
        (aux_sym_4518 (Finset.range (m + 1)) fun j => zmodNnrealFinsetDef_4 D (fun i => T v i j) (zmodDef_142 Z j) w) := by
      intro v w
      cases w with
      | none =>
        obtain ⟨𝒦, h_step_11735, hmem, -⟩ := nnreal_lt_of_zmod_lem (D := D) aux_sym_5944 none
        let g : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ (m + 1))) := 1
        have aux_sym_8385 : ∀ α, aux_sym_378 (g α) E = fun ω => Z ω α := by
          intro α
          funext ω
          simp [g, aux_sym_378, Matrix.one_apply, hE]
        have hunif : ∀ α, AuxNs2909 (aux_sym_378 (g α) E) := by
          intro α
          rw [aux_sym_8385 α]
          exact aux_sym_5944.comp (aux_lem_30302 (Pi.evalAddMonoidHom (fun _ => ZMod (p ^ (m + 1))) α)
            (fun t => ⟨fun _ => t, rfl⟩))
        have hut : ∀ i < m + 1, ∀ k, AuxNs2909 fun ω => zmodDef_142 Z i ω k := fun i hi k =>
          (hud i hi).comp (aux_lem_30302 (Pi.evalAddMonoidHom (fun _ => ZMod p) k) (fun t => ⟨fun _ => t, rfl⟩))
        let γ : Fin (r + 1) → ℕ → ℝ → ℝ≥0 := fun α i => aux_sym_9833.aux_sym_23 p (T v (Fin.rev α) i)
        let x : Fin (r + 1) → W.M.F := fun α => aux_sym_9833.zmodPrimeNnrealDef_6 S (m + 1) (T v (Fin.rev α)) (aux_sym_378 (g α) E)
        have key := aux_sym_7565 h_step_54047 g isUnit_one γ
          (fun α i => aux_sym_9833.Cone.AuxNs933.aux_lem_31717 (hT v (Fin.rev α)) i) x
          (fun α => aux_sym_9833.Cone.AuxNs933.of_zmod_nnreal_lem_85 S (hT v (Fin.rev α)) (hunif α))
          (fun α => aux_sym_9833.Cone.aux_lem_26495 S (hT v (Fin.rev α)) (hunif α)) hp
        have hx : aux_sym_4518 Finset.univ x = zmodDef_159 S (m + 1) (T v) Z none := by
          simp only [x, aux_sym_8385]
          rfl
        have hdl : ∀ α i, aux_sym_623 i (g α) E = fun ω => zmodDef_142 Z i ω α := by
          intro α i
          funext ω
          simp [aux_sym_623, aux_sym_378, zmod_eq_lem_138, g, Matrix.one_apply, apply_ite, zmodDef_142, hE]
        have hb : ∀ α, ∀ i < m + 1, D.aux_sym_2265 (γ α i) (aux_sym_623 i (g α) E) ∈ 𝒦 := by
          intro α i hi
          have h1 := hmem (Pi.single (Fin.rev α) (T v (Fin.rev α) i)) (fun k => by
            by_cases hk : k = Fin.rev α
            · subst hk
              simpa using h_step_3006 v (Fin.rev α) i
            · simpa [Pi.single_eq_of_ne hk] using (nnreal_lem_57 (p := p))) i hi
          have hs : zmodNnrealFinsetDef_4 D (Pi.single (Fin.rev α) (T v (Fin.rev α) i)) (zmodDef_142 Z i) none =
              D.aux_sym_2265 (γ α i) (aux_sym_623 i (g α) E) := by
            rw [hdl]
            simp only [zmodNnrealFinsetDef_4]
            rw [AuxNs2796.aux_eq_lem_3505 (Finset.mem_univ α) (fun k _ hk => by
              rw [Pi.single_eq_of_ne (fun h => hk (Fin.rev_injective h)), nnreal_eq_zero_lem_3]
              exact D.aux_sym_256 (hut i hi k))]
            simp [γ]
          rw [← hs]
          exact h1
        rw [← hx]
        have hc := h_step_11735.eq_of_finset_lem_68 (s := Finset.univ) (t := Finset.range (m + 1))
          (u := fun α i => D.aux_sym_2265 (γ α i) (aux_sym_623 i (g α) E)) (fun α _ i hi => hb α i (Finset.mem_range.mp hi))
        rw [hc] at key
        convert key using 1
        simp only [zmodNnrealFinsetDef_4, γ, hdl]
      | some u =>
        obtain ⟨𝒦, h_step_11735, hmem, -⟩ := nnreal_lt_of_zmod_lem (D := D) aux_sym_5944 (some u)
        let g : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ (m + 1))) := matrixDef_314 r (u : ZMod (p ^ (m + 1)))
        have hgU : IsUnit g := by
          rw [Matrix.isUnit_iff_isUnit_det]
          simp only [g, det_eq_lem_36]
          exact isUnit_one
        have aux_sym_8385 : ∀ α, aux_sym_378 (g α) E = fun ω => aux_sym_8814 (u : ZMod (p ^ (m + 1))) (Z ω) α := by
          intro α
          funext ω
          simp [g, aux_sym_378, aux_sym_8814, Matrix.mulVec, dotProduct, hE]
        have hunif : ∀ α, AuxNs2909 (aux_sym_378 (g α) E) := fun α =>
          aux_lem_25377 aux_sym_5944 g α ((aux_eq_lem_12580 (r := r) _).2 α)
        have hut : ∀ i < m + 1, ∀ k, AuxNs2909 fun ω => aux_sym_8814 (u : ZMod p) (zmodDef_142 Z i ω) k := by
          intro i hi k
          simpa [aux_sym_8814, Matrix.mulVec, dotProduct] using
            aux_lem_25377 (hud i hi) (matrixDef_314 r (u : ZMod p)) k ((aux_eq_lem_12580 (r := r) _).2 k)
        let γ : Fin (r + 1) → ℕ → ℝ → ℝ≥0 := fun α i => aux_sym_9833.aux_sym_23 p (T v α i)
        let x : Fin (r + 1) → W.M.F := fun α => aux_sym_9833.zmodPrimeNnrealDef_6 S (m + 1) (T v α) (aux_sym_378 (g α) E)
        have key := aux_sym_7565 h_step_54047 g hgU γ (fun α i => aux_sym_9833.Cone.AuxNs933.aux_lem_31717 (hT v α) i) x
          (fun α => aux_sym_9833.Cone.AuxNs933.of_zmod_nnreal_lem_85 S (hT v α) (hunif α))
          (fun α => aux_sym_9833.Cone.aux_lem_26495 S (hT v α) (hunif α)) hp
        have hx : aux_sym_4518 Finset.univ x = zmodDef_159 S (m + 1) (T v) Z (some u) := by
          simp only [x, aux_sym_8385]
          rfl
        have hdl : ∀ α i, aux_sym_623 i (g α) E = fun ω => aux_sym_8814 (u : ZMod p) (zmodDef_142 Z i ω) α := by
          intro α i
          funext ω
          simp [aux_sym_623, aux_sym_378, zmod_eq_lem_138, g, matrixDef_314, aux_sym_8814, Matrix.mulVec, dotProduct, zmodDef_142, hE]
        have hb : ∀ α, ∀ i < m + 1, D.aux_sym_2265 (γ α i) (aux_sym_623 i (g α) E) ∈ 𝒦 := by
          intro α i hi
          have h1 := hmem (Pi.single α (T v α i)) (fun k => by
            by_cases hk : k = α
            · subst hk
              simpa using h_step_3006 v k i
            · simpa [Pi.single_eq_of_ne hk] using (nnreal_lem_57 (p := p))) i hi
          have hs : zmodNnrealFinsetDef_4 D (Pi.single α (T v α i)) (zmodDef_142 Z i) (some u) =
              D.aux_sym_2265 (γ α i) (aux_sym_623 i (g α) E) := by
            rw [hdl]
            simp only [zmodNnrealFinsetDef_4]
            rw [AuxNs2796.aux_eq_lem_3505 (Finset.mem_univ α) (fun k _ hk => by
              rw [Pi.single_eq_of_ne hk, nnreal_eq_zero_lem_3]
              exact D.aux_sym_256 (hut i hi k))]
            simp [γ]
          rw [← hs]
          exact h1
        rw [← hx]
        have hc := h_step_11735.eq_of_finset_lem_68 (s := Finset.univ) (t := Finset.range (m + 1))
          (u := fun α i => D.aux_sym_2265 (γ α i) (aux_sym_623 i (g α) E)) (fun α _ i hi => hb α i (Finset.mem_range.mp hi))
        rw [hc] at key
        convert key using 1
        simp only [zmodNnrealFinsetDef_4, γ, hdl]
    have h_step_42453 : ∀ v ∈ N, aux_sym_1256.aux_sym_7087 (zmodFinsetDef_2 W (m + 1) E) (zmodDef_159 S (m + 1) (T v) Z (ℓ v) ⊞₂ y v)
        ((aux_sym_4518 (Finset.range (m + 1)) fun j => zmodNnrealFinsetDef_4 D (fun i => T v i j) (zmodDef_142 Z j) (ℓ v)) ⊞₂ y v) := by
      intro v aux_sym_6589
      refine (aux_le_lem_9550 h_step_19063 (h_step_47341 v (ℓ v)) (hoff _ ((hy v aux_sym_6589).aux_sym_90 h_step_10233)) (h_step_7688 v (ℓ v))
        (aux_lem_19753 _ _)).2 ?_
      rw [aux_eq_zero_lem_338 h_step_29191 (h_step_48183 v (ℓ v)).1 (h_step_48183 v (ℓ v)).2 (hy v aux_sym_6589),
        aux_eq_zero_lem_338 h_step_29191 (aux_lem_11483 S (hT v) aux_sym_5944 (ℓ v)) (aux_lem_4526 S (hT v) aux_sym_5944 (ℓ v)) (hy v aux_sym_6589)]
    have h_step_1592 : ∀ v ∈ N, aux_sym_6440.AuxNs5301 (zmodFinsetDef_2 W (m + 1) E) h_step_14826
        ((aux_sym_4518 (Finset.range (m + 1)) fun j => zmodNnrealFinsetDef_4 D (fun i => T v i j) (zmodDef_142 Z j) (ℓ v)) ⊞₂ y v) :=
      fun v aux_sym_6589 => h_step_19063.aux_lem_29127 (h_step_47341 v (ℓ v)) (hoff _ ((hy v aux_sym_6589).aux_sym_90 h_step_10233))
    exact (card_le_of_zmod_finset_lem_4 h_step_19063 N h_step_1592 h_step_42453 s).1

end aux_sym_10207.AuxNs829.AuxNs5731
