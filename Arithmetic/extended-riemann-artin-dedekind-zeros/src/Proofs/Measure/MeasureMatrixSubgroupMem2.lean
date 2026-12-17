module

public import Proofs.Measure.MeasureZmodFilter12
public import Proofs.Measure.MeasureZmodDistLe34
public import Proofs.General.LogNnrealLe6
public import Proofs.Matrix.MatrixDetFinsetMem
public import Proofs.Measure.MeasureFilterDistEqZero3
public import Proofs.Measure.MeasureFilterDist28
public import Proofs.Measure.MeasureFilterDistLe15
public import Proofs.Measure.MeasureFilterDistEq10
public import Proofs.Measure.MeasureLinIndepZmodEq2
public import Proofs.Measure.MeasureTendstoNhdsLe6
public import Proofs.Measure.MeasureDistLogLe13
public import Proofs.Measure.MeasureZmodFinsetLe4
public import Proofs.ZMod.ZmodFinsetSum
public import Proofs.Measure.MeasureZmodPrime68

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.MeasureMatrixNs7

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.Filter aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_86 aux_sym_10207.aux_sym_86.MeasureZmodNs111
open aux_sym_4249.AuxNs4096 Matrix AuxNs355

variable {w : aux_sym_9833.AuxNs1686}

section Gen
variable {K : Type} [Field K] {W : AuxStruct53 K} {ι : Type}

theorem mem_of_finset_lem_49 (S : Set W.M.F) (h0 : (0 : W.M.F) ∈ S) (hb : ∀ x ∈ S, ∀ y ∈ S, x ⊞₂ y ∈ S)
    (s : Finset ι) (u : ι → W.M.F) (hu : ∀ i ∈ s, u i ∈ S) : aux_sym_4518 s u ∈ S := by
  unfold aux_sym_4518
  have : ∀ l : List ι, (∀ i ∈ l, u i ∈ S) → (l.map u).foldr (· ⊞₂ ·) 0 ∈ S := by
    intro l
    induction l with
    | nil => intro _; simpa using h0
    | cons a l ih =>
      intro hl
      simp only [List.map_cons, List.foldr_cons]
      exact hb _ (hl a (by simp)) _ (ih fun i hi => hl i (by simp [hi]))
  exact this _ fun i hi => hu i (Finset.mem_toList.1 hi)

theorem eq_of_finset_lem_308 (g : auxDef_4947) (s : Finset ι) (u : ι → W.M.F) : g • aux_sym_4518 s u = aux_sym_4518 s fun i => g • u i := by
  unfold aux_sym_4518
  generalize s.toList = l
  induction l with
  | nil => simp [aux_sym_9332]
  | cons a l ih => simp only [List.map_cons, List.foldr_cons, aux_sym_5795, ih]

theorem dist_sum_le_of_finset_lem_10 (s : Finset ι) (u u' : ι → W.M.F) :
    dist (aux_sym_4518 s u) (aux_sym_4518 s u') ≤ ∑ i ∈ s, dist (u i) (u' i) := by
  unfold aux_sym_4518
  have : ∀ l : List ι, dist ((l.map u).foldr (· ⊞₂ ·) 0) ((l.map u').foldr (· ⊞₂ ·) 0) ≤
      (l.map fun i => dist (u i) (u' i)).sum := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.foldr_cons, List.sum_cons]
      exact (dist_lem_19 _ _ _ _).trans (add_le_add le_rfl ih)
  exact (this _).trans (le_of_eq (Finset.sum_map_toList s fun i => dist (u i) (u' i)))

end Gen


section Table
variable (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) (n : ℕ) {r : ℕ}

theorem of_zmod_lem_269 {Z : aux_sym_1797 → Fin (r + 1) → ZMod ((P : ℕ) ^ n)} (aux_sym_5944 : AuxNs2909 Z) (u : ℤ) :
    AuxNs2909 fun o => aux_sym_8814 (u : ZMod ((P : ℕ) ^ n)) (Z o) := by
  refine aux_sym_5944.comp (aux_lem_30302 (matrixDef_314 r (u : ZMod ((P : ℕ) ^ n))).mulVecLin.toAddMonoidHom fun y => ⟨matrixDef_314 r (-(u : ZMod ((P : ℕ) ^ n))) *ᵥ y, ?_⟩)
  show matrixDef_314 r (u : ZMod ((P : ℕ) ^ n)) *ᵥ (matrixDef_314 r (-(u : ZMod ((P : ℕ) ^ n))) *ᵥ y) = y
  rw [Matrix.mulVec_mulVec, aux_eq_lem_11843, add_neg_cancel, aux_eq_lem_9915, Matrix.one_mulVec]

theorem zmod_lem_46 {a : aux_decl_584 r} (ha : auxDef_3059 n a) (v : AuxNs269) :
    Eqv fun Z : aux_sym_1797 → Fin (r + 1) → ZMod ((P : ℕ) ^ n) => zmodDef_159 (w.sys P h7) n a Z v := by
  intro g Z aux_sym_5944
  cases v with
  | none => exact (aux_sym_9833.Cone.aux_lem_11819 (w.sys P h7) fun i => ha (Fin.rev i)).eqv g Z aux_sym_5944
  | some u => exact (aux_sym_9833.Cone.aux_lem_11819 (w.sys P h7) ha).eqv g _ (of_zmod_lem_269 P n aux_sym_5944 u)

theorem dist_le_of_zmod_nnreal_lem_9 {a : aux_decl_584 r} (ha : auxDef_3059 n a) {ϱ : ℝ≥0} (h_step_2350 : ∀ i, ∀ μ ∈ aux_decl_165 (P : ℕ), a i 0 μ ≤ ϱ)
    (v : AuxNs269) {Z₁ Z₂ : aux_sym_1797 → Fin (r + 1) → ZMod ((P : ℕ) ^ n)} (h₁ : AuxNs2909 Z₁) (h₂ : AuxNs2909 Z₂) :
    dist (zmodDef_159 (w.sys P h7) n a Z₁ v) (zmodDef_159 (w.sys P h7) n a Z₂ v) ≤ 4 * ϱ * √(H fun o => Z₁ o - Z₂ o) := by
  cases v with
  | none =>
    exact aux_sym_9833.Cone.dist_le_of_zmod_nnreal_lem_27 (w.sys P h7) (fun i => ha (Fin.rev i)) (fun i μ hμ => h_step_2350 (Fin.rev i) μ hμ) h₁ h₂
  | some u =>
    refine (aux_sym_9833.Cone.dist_le_of_zmod_nnreal_lem_27 (w.sys P h7) ha h_step_2350 (of_zmod_lem_269 P n h₁ u) (of_zmod_lem_269 P n h₂ u)).trans ?_
    gcongr
    refine aux_le_lem_9674 ((h₁.1.aux_sym_352 h₂.1).comp fun x => x.1 - x.2) fun o o' h => ?_
    simp only [aux_sym_8814, ← Matrix.mulVec_sub]
    exact congrArg _ h

end Table

section AuxNs5457
variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} (P : Nat.Primes) (n : ℕ)

theorem of_zmod_lem_27 {E : aux_sym_1797 → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ n)} (hE : AuxNs2909 E) (φ : Φ) :
    AuxNs2909 fun o (l : Fin (r + 1)) => E o (φ, l) := by
  classical
  refine hE.comp (aux_lem_30302 (AddMonoidHom.pi fun l : Fin (r + 1) =>
    Pi.evalAddMonoidHom (fun _ : Φ × Fin (r + 1) => ZMod ((P : ℕ) ^ n)) (φ, l)) fun y =>
      ⟨fun α => if α.1 = φ then y α.2 else 0, ?_⟩)
  funext l
  show (if (φ, l).1 = φ then y (φ, l).2 else 0) = y l
  simp

theorem eq_of_zmod_lem_331 (h7 : 7 ≤ (P : ℕ)) (a : Φ → aux_decl_584 r) (ha : ∀ φ, auxDef_3059 n (a φ)) (v : AuxNs269)
    {E : aux_sym_1797 → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ n)} (hE : AuxNs2909 E) (g : auxDef_4947) :
    g • zmodFinsetDef_11 (w := w) P n a E v = zmodFinsetDef_11 (w := w) P n a (aux_decl_574 g E) v := by
  unfold zmodFinsetDef_11
  simp only [h7, ↓reduceDIte]
  rw [eq_of_finset_lem_308]
  refine aux_eq_lem_11186 fun φ _ => ?_
  exact zmod_lem_46 P h7 n (ha φ) v g _ (of_zmod_lem_27 P n hE φ)

theorem dist_card_le_of_zmod_lem_10 (h7 : 7 ≤ (P : ℕ)) (a : Φ → aux_decl_584 r) (ha : ∀ φ, auxDef_3059 n (a φ)) {ϱ : ℝ≥0}
    (h_step_2350 : ∀ φ i, ∀ μ ∈ aux_decl_165 (P : ℕ), a φ i 0 μ ≤ ϱ) (v : AuxNs269)
    {E₁ E₂ : aux_sym_1797 → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ n)} (h₁ : AuxNs2909 E₁) (h₂ : AuxNs2909 E₂) :
    dist (zmodFinsetDef_11 (w := w) P n a E₁ v) (zmodFinsetDef_11 (w := w) P n a E₂ v) ≤
      Fintype.card Φ * (4 * ϱ * √(H fun o => E₁ o - E₂ o)) := by
  unfold zmodFinsetDef_11
  simp only [h7, ↓reduceDIte]
  refine (dist_sum_le_of_finset_lem_10 _ _ _).trans ?_
  have hsum : ∑ _φ : Φ, (4 * (ϱ : ℝ) * √(H fun o => E₁ o - E₂ o)) =
      Fintype.card Φ * (4 * ϱ * √(H fun o => E₁ o - E₂ o)) := by
    simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← hsum]
  refine Finset.sum_le_sum fun φ _ => ?_
  refine (dist_le_of_zmod_nnreal_lem_9 P h7 n (ha φ) (h_step_2350 φ) v (of_zmod_lem_27 P n h₁ φ) (of_zmod_lem_27 P n h₂ φ)).trans ?_
  gcongr
  refine aux_le_lem_9674 ((h₁.1.aux_sym_352 h₂.1).comp fun x => x.1 - x.2) fun o o' h => ?_
  funext l
  have := congrFun h (φ, l)
  simpa using this

end AuxNs5457

section aux_sym_7087
variable {K : Type} [Field K] {W : AuxStruct53 K}

theorem dist_le_lem_337 {Γ : Type} (Z : aux_sym_1797 → Γ) {η : ℝ} {u : W.M.F}
    (h : ∀ g : auxDef_4947, aux_decl_574 g Z = Z → dist (g • u) u ≤ η) : ∃ q : W.M.F, aux_sym_34 Z q ∧ dist q u ≤ η := by
  let G : Subgroup auxDef_4947 := aux_sym_472 (Setoid.ker Z)
  have : IsIsometricSMul G W.M.F := ⟨fun c => isometry_smul W.M.F (c : auxDef_4947)⟩
  have hK : AuxNs2133 (Set.univ : Set W.M.F) :=
    ⟨isClosed_univ, fun _ _ _ _ _ _ => Set.mem_univ _, Set.univ_nonempty⟩
  obtain ⟨q, -, hq, h_step_22354⟩ := dist_le_lem_221 (G := G) hK u η (fun _ => Set.mem_univ _)
    (fun c => h c.1 (aux_iff_lem_827.2 c.2))
  exact ⟨q, fun c hc => hq ⟨c, aux_iff_lem_827.1 hc⟩, h_step_22354⟩

end aux_sym_7087


section h_step_24182

theorem aux_lem_722 {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]
    {A : aux_sym_1797 → ∀ α, ZMod (q α)} (hA : AuxNs2909 A) : AuxNs2970 fun α o => A o α := by
  have hU : AuxNs2909 fun o α => (fun α o => A o α) α o := hA
  refine ⟨fun α => (of_zmod_lem_169 hU α).1, fun c => ?_⟩
  have h1 : aux_sym_297 (fun ω => ∀ α, A ω α = c α) = 1 / Fintype.card (∀ α, ZMod (q α)) := by
    rw [← hA.2 c]
    congr 1
    funext ω
    exact propext funext_iff.symm
  have h2 : ∀ α, aux_sym_297 (fun ω => A ω α = c α) = 1 / (q α : ℝ) := by
    intro α
    rw [(of_zmod_lem_169 hU α).2 (c α), ZMod.card]
  rw [h1, Finset.prod_congr rfl fun α _ => h2 α, Fintype.card_pi]
  simp [ZMod.card]

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {Q : Φ × Fin (r + 1) → ℕ} [∀ α, NeZero (Q α)]

theorem of_zmod_lem_23 {A : aux_sym_1797 → ∀ α, ZMod (Q α)} (hA : AuxNs2909 A) (i : ℕ) :
    AuxNs2909 fun o => zmodDef_88 i (A o) := by
  classical
  refine hA.comp (aux_lem_30302 (AddMonoidHom.pi fun p : Φ × {l : Fin (r + 1) // (l : ℕ) ≤ i} =>
    Pi.evalAddMonoidHom (fun α => ZMod (Q α)) (p.1, p.2.1)) fun y =>
      ⟨fun α => if h : (α.2 : ℕ) ≤ i then y (α.1, ⟨α.2, h⟩) else 0, ?_⟩)
  funext p
  show (if h : (p.2.1 : ℕ) ≤ i then y (p.1, ⟨p.2.1, h⟩) else 0) = y p
  simp only [p.2.2, ↓reduceDIte]

theorem of_zmod_nnreal_lem_75 (P : Nat.Primes) (ρ₀ : ℝ≥0) {A : aux_sym_1797 → ∀ α, ZMod (Q α)} (hA : AuxNs2909 A) :
    AuxNs3846 (zmodNnrealFinsetDef_23 (w := w) P ρ₀ A) ∧ aux_sym_34 A (zmodNnrealFinsetDef_23 (w := w) P ρ₀ A) := by
  classical
  set W := (w.core P).W'
  have hL : ∀ α, Loc fun o => A o α := fun α => hA.1.comp fun x => x α
  obtain ⟨𝒦, h_step_11735, hmem, hN⟩ := aux_mem_lem_1470 (W := W) (aux_lem_722 hA) (x := fun α => aux_sym_9505 W fun o => A o α)
    fun α => ⟨aux_lem_13361 (hL α), aux_sym_9660 (hL α)⟩
  have aux_sym_10077 : ∀ i, aux_sym_9505 W (fun o => zmodDef_88 i (A o)) ∈ 𝒦 := fun i => by
    have hU := of_zmod_lem_23 hA i
    have h_step_26368 : ∀ p : Φ × {l : Fin (r + 1) // (l : ℕ) ≤ i}, Loc fun o => zmodDef_88 i (A o) p :=
      fun p => hU.1.comp fun x => x p
    have hm := aux_sym_9833.aux_eq_lem_4154 W (aux_lem_722 hU) h_step_26368
    rw [show (aux_sym_9505 W fun o => zmodDef_88 i (A o)) = aux_sym_9505 W (fun ω j => zmodDef_88 i (A ω) j) from rfl, ← hm]
    exact mem_of_finset_lem_49 𝒦 h_step_11735.zero h_step_11735.box _ _ fun p _ => h_step_11735.smul _ _ (hmem (p.1, p.2.1))
  have aux_sym_3246 : aux_sym_9505 W A ∈ 𝒦 := by
    have hm := aux_sym_9833.aux_eq_lem_4154 W (aux_lem_722 hA) hL
    rw [show aux_sym_9505 W A = aux_sym_9505 W (fun ω j => A ω j) from rfl, ← hm]
    exact mem_of_finset_lem_49 𝒦 h_step_11735.zero h_step_11735.box _ _ fun p _ => h_step_11735.smul _ _ (hmem p)
  have h_step_7877 : zmodNnrealFinsetDef_23 (w := w) P ρ₀ A ∈ 𝒦 :=
    h_step_11735.box _ (mem_of_finset_lem_49 𝒦 h_step_11735.zero h_step_11735.box _ _ fun i _ => aux_sym_10077 i) _ (h_step_11735.smul _ _ aux_sym_3246)
  refine ⟨hN _ h_step_7877, ?_⟩
  have hS0 : aux_sym_34 A (0 : W.M.F) := fun g _ => aux_sym_9332 g
  have h_step_43592 : ∀ x : W.M.F, aux_sym_34 A x → ∀ y : W.M.F, aux_sym_34 A y → aux_sym_34 A (x ⊞₂ y) := fun x hx y hy g hg => by
    rw [aux_sym_5795, hx g hg, hy g hg]
  have h_step_54115 : ∀ (c : ℝ≥0) (x : W.M.F), aux_sym_34 A x → aux_sym_34 A (c • x) := fun c x hx g hg => by
    rw [smul_comm, hx g hg]
  refine h_step_43592 _ (mem_of_finset_lem_49 {y | aux_sym_34 A y} hS0 h_step_43592 _ _ fun i _ => ?_) _ (h_step_54115 _ _ (aux_sym_9660 hA.1))
  exact (aux_sym_9660 (hA.1.comp fun x => zmodDef_88 i x)).mono fun o o' h => by simp only [Function.comp, h]

end h_step_24182


section AuxNs4543
variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {Q' : Φ × Fin (r + 1) → ℕ}

theorem le_of_zmod_card_lem {sc : AuxStruct286} (aux_sym_9897 : aux_sym_7357.auxDef_12108 sc) (P : Nat.Primes) (h_step_32314 : P ∈ sc.ω.S)
    (hnm : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (X : aux_sym_1797 → ∀ α, ZMod (Q' α)) (hX : Loc X)
    (E : aux_sym_1797 → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ sc.n)) (hE : AuxNs2909 E)
    (h_step_37732 : ∀ α, aux_sym_297 (fun o => E o α ≠ aux_sym_4713 _ (fun o' => ((X o' α).val : ℤ)) o) ≤ sc.τ / sc.T)
    (g : auxDef_4947) (hg : aux_decl_574 g X = X) :
    √(H fun o => E o - aux_decl_574 g E o) ≤ 2 * sc.e := by
  classical
  set N : ℕ := Fintype.card (Φ × Fin (r + 1)) with hN
  set R : aux_sym_1797 → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ sc.n) := fun o α => (((X o α).val : ℤ) : ZMod ((P : ℕ) ^ sc.n))
    with hR
  have h_step_4125 : aux_decl_574 g R = R := by
    show (fun o α => (((aux_decl_574 g X o α).val : ℤ) : ZMod ((P : ℕ) ^ sc.n))) = R
    rw [hg]
  have hLE : Loc E := hE.1
  have h_step_36402 : Loc R := hX.comp fun x α => (((x α).val : ℤ) : ZMod ((P : ℕ) ^ sc.n))
  set π₁ := aux_sym_297 fun o => E o ≠ R o with hπ₁
  have h_step_42199 : π₁ ≤ N * (sc.τ / sc.T) := by
    calc π₁ ≤ aux_sym_297 (fun o => ∃ α ∈ (Finset.univ : Finset (Φ × Fin (r + 1))), E o α ≠ R o α) :=
          aux_sym_9833.AuxNs5438.aux_le_lem_3836 fun o h => by
            by_contra hc
            simp only [not_exists, not_and, not_not] at hc
            exact h (funext fun α => hc α (Finset.mem_univ _))
      _ ≤ ∑ α ∈ (Finset.univ : Finset (Φ × Fin (r + 1))), aux_sym_297 (fun o => E o α ≠ R o α) :=
          aux_sym_9833.sum_le_lem_174 _ _
      _ ≤ ∑ _α ∈ (Finset.univ : Finset (Φ × Fin (r + 1))), sc.τ / sc.T := Finset.sum_le_sum fun α _ => h_step_37732 α
      _ = N * (sc.τ / sc.T) := by simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hN]
  have hπ₂ : aux_sym_297 (fun o => aux_decl_574 g E o ≠ R o) = π₁ := by
    have hloc : Loc fun o => E o ≠ R o := (hLE.aux_sym_352 h_step_36402).comp fun x => x.1 ≠ x.2
    rw [hπ₁, ← aux_eq_lem_7317 g hloc]
    congr 1
    funext o
    show (aux_decl_574 g E o ≠ R o) = (aux_decl_574 g E o ≠ aux_decl_574 g R o)
    rw [h_step_4125]
  set D := fun o => E o - aux_decl_574 g E o with hD
  have h_step_6363 : Loc D := (hLE.aux_sym_352 (hE.aux_decl_574 g).1).comp fun x => x.1 - x.2
  set π := aux_sym_297 fun o => D o ≠ 0 with hπ
  have h_step_29870 : π ≤ 2 * (N * (sc.τ / sc.T)) := by
    calc π ≤ aux_sym_297 (fun o => E o ≠ R o ∨ aux_decl_574 g E o ≠ R o) :=
          aux_sym_9833.AuxNs5438.aux_le_lem_3836 fun o h => by
            by_contra hc
            simp only [not_or, not_not] at hc
            exact h (by simp only [hD, hc.1, hc.2, sub_self])
      _ ≤ π₁ + aux_sym_297 (fun o => aux_decl_574 g E o ≠ R o) := aux_sym_9833.AuxNs5438.aux_le_lem_7950 _ _
      _ ≤ 2 * (N * (sc.τ / sc.T)) := by rw [hπ₂]; linarith
  have hF := log_card_le_lem_33 h_step_6363 0
  set L := Real.log (Fintype.card (Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ sc.n))) with hL
  have hT : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have h_step_31128 := sc.aux_sym_3445
  have hu := aux_sym_10207.aux_sym_7357.LogNnrealNs4.aux_le_lem_3718 aux_sym_9897
  have hc3 := aux_sym_10207.aux_sym_7357.LogNnrealNs4.aux_le_lem_5866 (sc := sc)
  set u := sc.T ^ (1 / 1000 : ℝ) with h_step_24134
  have hu0 : 0 ≤ u := Real.rpow_nonneg (by linarith) _
  have hP1 : (1 : ℝ) ≤ (P : ℕ) := by exact_mod_cast P.2.one_lt.le
  have h_step_43370 : ((P : ℕ) : ℝ) ≤ sc.Y := (sc.aux_sym_7862 P h_step_32314).2
  have h_step_660 : 0 ≤ Real.log ((P : ℕ) : ℝ) := Real.log_nonneg hP1
  have h_step_1441 : Real.log ((P : ℕ) : ℝ) ≤ Real.log sc.Y := Real.log_le_log (by linarith) h_step_43370
  have h_step_55190 : (sc.n : ℝ) * Real.log sc.Y ≤ u := aux_sym_9897.2.1
  have h_step_38524 : (sc.n : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ u :=
    le_trans (mul_le_mul_of_nonneg_left h_step_1441 (Nat.cast_nonneg _)) h_step_55190
  have h_step_5667 : L = N * (sc.n * Real.log ((P : ℕ) : ℝ)) := by
    rw [hL, Fintype.card_fun, ZMod.card, ← hN]
    push_cast
    rw [Real.log_pow, Real.log_pow]
  have h_step_14704 : 0 ≤ L := by rw [h_step_5667]; positivity
  have h_step_8996 : L ≤ u * u := by
    rw [h_step_5667]
    exact mul_le_mul hnm h_step_38524 (by positivity) hu0
  have aux_sym_5293 : 0 ≤ π := aux_sym_1069.aux_sym_9130 _
  have h_step_41466 : 0 < sc.T := by linarith
  have h_step_30697 : π ≤ 2 * u * sc.τ / sc.T := by
    have : 2 * (N * (sc.τ / sc.T)) ≤ 2 * (u * (sc.τ / sc.T)) := by gcongr
    calc π ≤ 2 * (u * (sc.τ / sc.T)) := h_step_29870.trans this
      _ = 2 * u * sc.τ / sc.T := by ring
  have h_step_51153 : sc.τ * sc.T ^ 3 ≤ sc.e ^ 4 := hc3
  have h_step_53543 : sc.τ ≤ sc.e ^ 4 := by
    have : sc.τ ≤ sc.τ * sc.T ^ 3 := le_mul_of_one_le_right h_step_31128.le (one_le_pow₀ (by linarith))
    linarith
  have h_step_3958 : u ≤ sc.T := by linarith
  have h_step_13317 : π ≤ sc.τ := by
    refine h_step_30697.trans ?_
    rw [div_le_iff₀ h_step_41466]
    nlinarith
  have h_step_10879 : π * L ≤ sc.e ^ 4 := by
    have h1 : π * L ≤ (2 * u * sc.τ / sc.T) * (u * u) := mul_le_mul h_step_30697 h_step_8996 h_step_14704 (by positivity)
    have h2 : (2 * u * sc.τ / sc.T) * (u * u) ≤ sc.τ * sc.T ^ 3 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ h_step_41466]
      have hu3 : u * u * u ≤ sc.T * sc.T * sc.T := by
        have := mul_le_mul h_step_3958 h_step_3958 hu0 (by linarith)
        exact mul_le_mul this h_step_3958 hu0 (by positivity)
      have aux_sym_10464 : 2 * sc.T ^ 3 ≤ sc.T ^ 4 := by nlinarith [pow_pos h_step_41466 3]
      nlinarith [mul_le_mul_of_nonneg_left hu3 h_step_31128.le]
    linarith
  have aux_sym_9274 := aux_sym_10207.aux_sym_7357.LogNnrealNs4.aux_le_lem_3951 (sc := sc) aux_sym_5293 (h_step_13317.trans h_step_53543) h_step_10879
  have hH : H D ≤ (2 * sc.e) ^ 2 := hF.trans aux_sym_9274
  calc √(H D) ≤ √((2 * sc.e) ^ 2) := Real.sqrt_le_sqrt hH
    _ = 2 * sc.e := Real.sqrt_sq (by linarith [sc.aux_sym_1729])

end AuxNs4543


end aux_sym_10207.MeasureMatrixNs7
