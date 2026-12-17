module

public import Proofs.General.NnrealEqZero4
public import Proofs.Metric.DistNnrealLe17
public import Proofs.Measure.MeasureDistLogLe22
public import Proofs.Measure.MeasureFilterDistEq13
public import Proofs.Measure.MeasureMatrixRingHom5
public import Proofs.Measure.MeasureFilterDistEqZero3
public import Proofs.Measure.MeasureFilterDistEq14
public import Proofs.Measure.MeasureZmodFinsetIff2
public import Proofs.Measure.MeasureFilterDist32

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal
namespace aux_sym_9833
open aux_sym_4249 aux_sym_10020 aux_sym_4249.aux_sym_1256

section Vars
variable {Γ Δ Θ : Type}

theorem aux_lem_5839 {Λ : Type} {Z₁ : aux_sym_1797 → Γ} {Z₂ : aux_sym_1797 → Δ} {Z₃ : aux_sym_1797 → Λ} (h : auxDef_10189 Z₁ Z₂) (h' : auxDef_10189 Z₂ Z₃) :
    auxDef_10189 Z₁ Z₃ := fun ω ω' e => h ω ω' (h' ω ω' e)

theorem aux_lem_12004 {Z : aux_sym_1797 → Γ} {B : aux_sym_1797 → Δ} {D : aux_sym_1797 → Θ} (h : Indep Z B) (h' : Indep (aux_sym_352 Z B) D) :
    Indep Z (aux_sym_352 B D) :=
  (Indep.aux_lem_58 (Z₁ := D) (Z₂ := Z) (Z₃ := B) h'.symm h).2.mono (aux_sym_1069.aux_lem_22342 Z)
    fun ω ω' e => by
      simp only [aux_sym_352, Prod.mk.injEq] at e ⊢
      exact ⟨e.2, e.1⟩

theorem aux_lem_18645 {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type} [∀ α, Fintype (Γ α)] [Fintype Θ]
    {T : ∀ α, aux_sym_1797 → Γ α} {G : aux_sym_1797 → Θ} (h : AuxNs2909 (aux_sym_352 (fun ω α => T α ω) G)) (α : σ) :
    Indep (T α) (aux_sym_352 (fun ω (β : {β // β ≠ α}) => T β ω) G) := by
  obtain ⟨hT, -, h_step_41943⟩ := aux_sym_3104.1 h
  have hs := aux_sym_1069.aux_lem_17925 hT (Equiv.piSplitAt α Γ)
  have hs' : AuxNs2909 (aux_sym_352 (T α) fun ω (β : {β // β ≠ α}) => T β ω) := hs
  refine aux_lem_12004 (aux_sym_3104.1 hs').2.2 (h_step_41943.mono ?_ (aux_sym_1069.aux_lem_22342 G))
  intro ω ω' e
  simp only [aux_sym_352, Prod.mk.injEq]
  exact ⟨congrFun e α, funext fun β => congrFun e β⟩

end Vars

theorem aux_lem_27302 {Γ Δ Θ : Type} {Z₁ : aux_sym_1797 → Γ} {Z₂ : aux_sym_1797 → Δ} {Z : aux_sym_1797 → Θ} (h₁ : auxDef_10189 Z₁ Z) (h₂ : auxDef_10189 Z₂ Z) :
    auxDef_10189 (aux_sym_352 Z₁ Z₂) Z := fun ω ω' e => by
  simp only [aux_sym_352, Prod.mk.injEq]
  exact ⟨h₁ ω ω' e, h₂ ω ω' e⟩

section Cone
variable {A : aux_sym_279}

theorem aux_lem_24811 {Γ : Type} (Z : aux_sym_1797 → Γ) : AuxNs5943 {y : A.M.F | y.aux_sym_181 = 0 ∧ aux_sym_1256.aux_sym_34 Z y} where
  zero := ⟨aux_sym_6440.aux_sym_8397, (aux_lem_5172 Z).1.zero⟩
  smul a x hx := ⟨by rw [aux_sym_6440.aux_sym_1080, hx.1, mul_zero], (aux_lem_5172 Z).1.smul a x hx.2⟩
  box x hx y hy := ⟨by rw [aux_sym_6440.aux_eq_lem_2289, hx.1, hy.1, add_zero], (aux_lem_5172 Z).1.box x hx.2 y hy.2⟩

theorem of_nnreal_lem_288 {Γ Δ : Type} {T : aux_sym_1797 → Γ} {Z : aux_sym_1797 → Δ} (hT : Loc T) (aux_sym_5944 : auxDef_10189 Z T) (c : ℝ≥0) :
    c • aux_sym_9505 A.toAuxStruct53 Z ∈ {y : A.M.F | y.aux_sym_181 = 0 ∧ aux_sym_1256.aux_sym_34 T y} :=
  (aux_lem_24811 T).smul c _ ⟨(aux_lem_13361 (hT.aux_decl_1006 aux_sym_5944)).aux_sym_181, (aux_sym_9660 (hT.aux_decl_1006 aux_sym_5944)).mono aux_sym_5944⟩

variable {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type} {T : ∀ α, aux_sym_1797 → Γ α} {Θ : Type} {G : aux_sym_1797 → Θ}

theorem finset_lem_44 (hT : AuxNs2970 T) (h_step_41943 : Indep (fun ω α => T α ω) G) {x : σ → A.M.F}
    (hx : ∀ β, x β ∈ {y : A.M.F | y.aux_sym_181 = 0 ∧ aux_sym_1256.aux_sym_34 (T β) y}) {r : A.M.F} (hr : aux_sym_1256.aux_sym_34 G r)
    (α : σ) {v u : A.M.F} (aux_sym_6589 : v ∈ {y : A.M.F | y.aux_sym_181 = 0 ∧ aux_sym_1256.aux_sym_34 (T α) y})
    (hu : u ∈ {y : A.M.F | y.aux_sym_181 = 0 ∧ aux_sym_1256.aux_sym_34 (T α) y}) :
    (aux_sym_4518 Finset.univ (Function.update x α v) ⊞₂ r) ⊞₂ u =
      aux_sym_4518 Finset.univ (Function.update x α (v ⊞₂ u)) ⊞₂ r := by
  set x₁ := Function.update x α v
  have hK : ∀ β, AuxNs5943 {y : A.M.F | y.aux_sym_181 = 0 ∧ aux_sym_1256.aux_sym_34 (T β) y} := fun β => aux_lem_24811 (T β)
  have hN : ∀ β, ∀ z ∈ {y : A.M.F | y.aux_sym_181 = 0 ∧ aux_sym_1256.aux_sym_34 (T β) y}, AuxNs3846 z ∧ aux_sym_1256.aux_sym_34 (T β) z :=
    fun β z hz => ⟨aux_lem_17726 hz.1, hz.2⟩
  have hx₁ : ∀ β, x₁ β ∈ {y : A.M.F | y.aux_sym_181 = 0 ∧ aux_sym_1256.aux_sym_34 (T β) y} := by
    intro β
    by_cases hb : β = α
    · subst hb; simpa [x₁] using aux_sym_6589
    · simpa [x₁, Function.update_of_ne hb] using hx β
  set x₂ : σ → A.M.F := fun β => if β = α then u else 0
  have hx₂ : ∀ β, x₂ β ∈ {y : A.M.F | y.aux_sym_181 = 0 ∧ aux_sym_1256.aux_sym_34 (T β) y} := by
    intro β
    by_cases hb : β = α
    · subst hb; simpa [x₂] using hu
    · simpa [x₂, hb] using (hK β).zero
  have e₄ := (dist_finset_eq_lem_9 hT h_step_41943 hK hN hx₁ hx₂ hr hr).2.2.2
  have hs : aux_sym_4518 Finset.univ x₂ = u := by
    rw [AuxNs2796.aux_eq_lem_3505 (Finset.mem_univ α) fun i _ hi => by simp [x₂, hi]]
    simp [x₂]
  have aux_sym_5490 : ∀ β (z : A.M.F), aux_sym_1256.aux_sym_34 (T β) z → aux_sym_1256.aux_sym_34 (fun ω α => T α ω) z :=
    fun β z h => h.mono fun ω ω' e => congrFun e β
  have hb : aux_sym_4518 Finset.univ x₁ ∈ {y : A.M.F | y.aux_sym_181 = 0 ∧ aux_sym_1256.aux_sym_34 (fun ω α => T α ω) y} :=
    (aux_lem_24811 _).aux_sym_4518 fun β _ => ⟨(hx₁ β).1, aux_sym_5490 β _ (hx₁ β).2⟩
  have e₃ := (dist_eq_lem_155 h_step_41943 (aux_lem_17726 hb.1) (aux_lem_17726 hu.1)
    (aux_lem_17726 (by rw [aux_sym_6440.aux_eq_lem_2289, hb.1, hu.1, add_zero])) hb.2 (aux_sym_5490 α u hu.2) hr (aux_lem_5172 G).1.zero).2.2
  rw [aux_sym_4274, aux_sym_4274] at e₃
  rw [e₃]
  congr 1
  conv_lhs => rw [← hs]
  rw [e₄]
  congr 1
  funext β
  by_cases hb : β = α
  · subst hb; simp [x₁, x₂]
  · simp [x₁, x₂, hb, aux_sym_4274]

end Cone

theorem sum_le_of_finset_lem_9 {σ : Type} [Fintype σ] [DecidableEq σ] {X : Type} (ψ : (σ → X) → ℝ) (x₀ x₁ : σ → X)
    (δ : σ → ℝ)
    (h : ∀ (S : Finset σ) (α : σ), α ∉ S → ψ (fun β => if β ∈ S then x₁ β else x₀ β) + δ α ≤
      ψ (Function.update (fun β => if β ∈ S then x₁ β else x₀ β) α (x₁ α))) :
    ψ x₀ + ∑ α, δ α ≤ ψ x₁ := by
  have key : ∀ S : Finset σ, ψ x₀ + ∑ α ∈ S, δ α ≤ ψ (fun β => if β ∈ S then x₁ β else x₀ β) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert α S ha ih =>
      rw [Finset.sum_insert ha]
      have step := h S α ha
      have e : Function.update (fun β => if β ∈ S then x₁ β else x₀ β) α (x₁ α) =
          fun β => if β ∈ insert α S then x₁ β else x₀ β := by
        funext β
        by_cases hb : β = α
        · subst hb; simp
        · simp [hb]
      rw [e] at step
      linarith
  simpa using key Finset.univ

section h_step_47628
variable {A : aux_sym_279} {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type} {T : ∀ α, aux_sym_1797 → Γ α} {Θ : Type}
  {G : aux_sym_1797 → Θ}

theorem aux_sym_2483 {x : σ → A.M.F} (hx : ∀ β, x β ∈ {y : A.M.F | y.aux_sym_181 = 0 ∧ aux_sym_1256.aux_sym_34 (T β) y}) {r : A.M.F}
    (hr : aux_sym_1256.aux_sym_34 G r) (hr0 : r.aux_sym_181 = 0) (α : σ) {h_step_2850 : Type} {V : aux_sym_1797 → h_step_2850} {v : A.M.F} (aux_sym_10642 : v.aux_sym_181 = 0)
    (h_step_699 : aux_sym_1256.aux_sym_34 V v) :
    aux_sym_4518 Finset.univ (Function.update x α v) ⊞₂ r ∈
      {y : A.M.F | y.aux_sym_181 = 0 ∧ aux_sym_1256.aux_sym_34 (aux_sym_352 V (aux_sym_352 (fun ω (β : {β // β ≠ α}) => T β ω) G)) y} := by
  refine (aux_lem_24811 _).box _ ((aux_lem_24811 _).aux_sym_4518 fun β _ => ?_) _ ⟨hr0, hr.mono ?_⟩
  · by_cases hb : β = α
    · subst hb
      simpa using ⟨aux_sym_10642, h_step_699.mono (aux_sym_1069.aux_sym_10186 _ _)⟩
    · simp only [Function.update_of_ne hb]
      refine ⟨(hx β).1, (hx β).2.mono fun ω ω' e => ?_⟩
      simp only [aux_sym_352, Prod.mk.injEq] at e
      exact congrFun e.2.1 ⟨β, hb⟩
  · intro ω ω' e
    simp only [aux_sym_352, Prod.mk.injEq] at e
    exact e.2.2

theorem finset_le_of_nnreal_lem (hI : distDef_18 A) (ℓ : Nat.Primes) (hT : AuxNs2970 T) (h_step_41943 : Indep (fun ω α => T α ω) G)
    {x : σ → A.M.F} (hx : ∀ β, x β ∈ {y : A.M.F | y.aux_sym_181 = 0 ∧ aux_sym_1256.aux_sym_34 (T β) y}) {r : A.M.F}
    (hr : aux_sym_1256.aux_sym_34 G r) (hr0 : r.aux_sym_181 = 0) {y : A.M.F} (hy : y.aux_sym_181 = 0) (α : σ) {h_step_2850 h_step_1451 : Type}
    {V : aux_sym_1797 → h_step_2850} {Z : aux_sym_1797 → h_step_1451} {v : A.M.F} (aux_sym_6589 : v ∈ {y : A.M.F | y.aux_sym_181 = 0 ∧ aux_sym_1256.aux_sym_34 (T α) y})
    (h_step_699 : aux_sym_1256.aux_sym_34 V v) (aux_sym_5944 : Indep Z (aux_sym_352 V (aux_sym_352 (fun ω (β : {β // β ≠ α}) => T β ω) G)))
    (hZT : auxDef_10189 Z (T α)) (c : ℝ≥0) :
    (A.pl ℓ).b y ((A.pl ℓ).aux_sym_344 (aux_sym_4518 Finset.univ (Function.update x α v) ⊞₂ r)) +
        c * aux_sym_6129 y (aux_sym_9505 A.toAuxStruct53 Z) ≤
      (A.pl ℓ).b y ((A.pl ℓ).aux_sym_344
        (aux_sym_4518 Finset.univ (Function.update x α (v ⊞₂ c • aux_sym_9505 A.toAuxStruct53 Z)) ⊞₂ r)) := by
  rw [← finset_lem_44 hT h_step_41943 hx hr α aux_sym_6589 (of_nnreal_lem_288 (hT.1 α) hZT c)]
  have hP := aux_sym_2483 hx hr hr0 α aux_sym_6589.1 h_step_699
  by_cases hc : c = 0
  · subst hc
    simp [aux_sym_4274]
  · have hc' : (0 : ℝ) < c := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hc)
    have hp : ((aux_sym_1917.F (Setoid.ker Z)).aux_sym_226 (c : ℝ)).AuxNs392 := (aux_lem_15041 aux_sym_5944.1).imp fun _ h => h.aux_sym_226 hc'
    have hF : A.F ((aux_sym_1917.F (Setoid.ker Z)).aux_sym_226 (c : ℝ)) = c • aux_sym_9505 A.toAuxStruct53 Z :=
      A.toAuxStruct53.scale c _ hc (aux_lem_15041 aux_sym_5944.1)
    have hu : aux_sym_1256.aux_sym_34 Z (A.F ((aux_sym_1917.F (Setoid.ker Z)).aux_sym_226 (c : ℝ))) := by
      rw [hF]; exact (aux_lem_5172 Z).1.smul c _ (aux_sym_9660 aux_sym_5944.1)
    have h := aux_le_lem_9190 hI ℓ aux_sym_5944 hp hu hP.2 hP.1 hy
    rwa [hF, eq_of_nnreal_lem_359] at h

theorem dist_of_nnreal_lem_4 (hI : distDef_18 A) (ℓ : Nat.Primes) {h_step_1422 : Type} {B : aux_sym_788} {Y : aux_sym_1797 → h_step_1422} (hB : B.Is Y) (c t : ℝ≥0) :
    dist ((A.pl ℓ).aux_sym_344 (t • c • B.aux_sym_191 A.toAuxStruct53)) ((A.pl ℓ).aux_sym_344 (t • c • B.top A.toAuxStruct53)) =
      t * dist (c • B.aux_sym_191 A.toAuxStruct53) (c • B.top A.toAuxStruct53) := by
  have hL : Loc Y := hB.aux_decl_367
  have hn : (aux_sym_1917.move (↑B.g) (aux_sym_1917.aux_sym_8411 ⊤ B.I)).AuxNs392 :=
    aux_sym_1917.AuxNs392.move (⟨B.I, aux_sym_1917.aux_lem_19386 le_top⟩ : (aux_sym_1917.aux_sym_8411 ⊤ B.I).AuxNs392) B.g.2
  have h_step_26572 : B.aux_sym_191 A.toAuxStruct53 = A.F (aux_sym_1917.move (↑B.g) (aux_sym_1917.aux_sym_8411 ⊤ B.I)) :=
    aux_eq_lem_8788 B.g ⟨B.I, aux_sym_1917.aux_lem_19386 le_top⟩
  have h_step_46188 : B.top A.toAuxStruct53 = A.F (aux_sym_1917.F (Setoid.ker Y)) := hB.top
  rw [smul_smul, smul_smul, aux_sym_10020.dist_eq_of_nnreal_lem]
  by_cases hk : t * c = 0
  · rcases mul_eq_zero.1 hk with h | h
    · subst h; simp
    · subst h; simp
  · have hk' : (0 : ℝ) < (t * c : ℝ≥0) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hk)
    have hn' := hn.imp fun _ h => h.aux_sym_226 hk'
    have ht' := (aux_lem_15041 hL).imp fun _ h => h.aux_sym_226 hk'
    rw [h_step_26572, h_step_46188, ← A.toAuxStruct53.scale _ _ hk hn, ← A.toAuxStruct53.scale _ _ hk (aux_lem_15041 hL), hI ℓ _ _ hn' ht',
      aux_eq_lem_12444 (A.toAuxStruct53.aux_eq_zero_lem_665 hn').1, aux_eq_lem_12444 (A.toAuxStruct53.aux_eq_zero_lem_665 ht').1,
      A.toAuxStruct53.scale _ _ hk hn, A.toAuxStruct53.scale _ _ hk (aux_lem_15041 hL), aux_sym_10020.dist_eq_of_nnreal_lem]
    push_cast
    ring

theorem finset_le_of_nnreal_lem_2 (hI : distDef_18 A) (ℓ : Nat.Primes) (hT : AuxNs2970 T) (h_step_41943 : Indep (fun ω α => T α ω) G)
    {x : σ → A.M.F} (hx : ∀ β, x β ∈ {y : A.M.F | y.aux_sym_181 = 0 ∧ aux_sym_1256.aux_sym_34 (T β) y}) {r : A.M.F}
    (hr : aux_sym_1256.aux_sym_34 G r) (hr0 : r.aux_sym_181 = 0) {y : A.M.F} (hy : y.aux_sym_181 = 0) (α : σ) {h_step_2850 h_step_1422 : Type} [Fintype h_step_1422]
    {V : aux_sym_1797 → h_step_2850} {Y : aux_sym_1797 → h_step_1422} {v : A.M.F} (aux_sym_6589 : v ∈ {y : A.M.F | y.aux_sym_181 = 0 ∧ aux_sym_1256.aux_sym_34 (T α) y})
    (h_step_699 : aux_sym_1256.aux_sym_34 V v) (h_step_21911 : AuxNs2909 Y) (hY : Indep Y (aux_sym_352 V (aux_sym_352 (fun ω (β : {β // β ≠ α}) => T β ω) G)))
    (h_step_27748 : auxDef_10189 Y (T α)) (hyV : aux_sym_1256.aux_sym_34 (aux_sym_352 V (aux_sym_352 (fun ω (β : {β // β ≠ α}) => T β ω) G)) y)
    (c : ℝ≥0) :
    (A.pl ℓ).b y ((A.pl ℓ).aux_sym_344
        (aux_sym_4518 Finset.univ (Function.update x α (v ⊞₂ c • aux_sym_9505 A.toAuxStruct53 Y)) ⊞₂ r)) ≤
      (A.pl ℓ).b y ((A.pl ℓ).aux_sym_344 (aux_sym_4518 Finset.univ (Function.update x α v) ⊞₂ r)) := by
  rw [← finset_lem_44 hT h_step_41943 hx hr α aux_sym_6589 (of_nnreal_lem_288 (hT.1 α) h_step_27748 c)]
  have hP := aux_sym_2483 hx hr hr0 α aux_sym_6589.1 h_step_699
  set P := aux_sym_4518 Finset.univ (Function.update x α v) ⊞₂ r
  obtain ⟨B, hB, h_step_43842⟩ := h_step_21911.aux_lem_17258 hY
  have h_step_46188 : B.top A.toAuxStruct53 = aux_sym_9505 A.toAuxStruct53 Y := hB.top
  have hsum : c • B.aux_sym_191 A.toAuxStruct53 ⊞₂ c • B.top A.toAuxStruct53 = 0 := aux_lem_20007 (AuxNs2796.aux_eq_zero_lem_9 B) c
  have h_step_17909 : ∀ z : A.M.F, aux_sym_1256.aux_sym_34 (aux_sym_352 V (aux_sym_352 (fun ω (β : {β // β ≠ α}) => T β ω) G)) z →
      aux_sym_10020.aux_sym_5591 (c • B.aux_sym_191 A.toAuxStruct53) (c • B.top A.toAuxStruct53) z := fun z hz => by
    have h := AuxNs2796.aux_lem_2137 B.aux_sym_2786 (aux_sym_788.aux_lem_1993 (hz.aux_sym_90 h_step_43842))
    unfold aux_sym_10020.aux_sym_5591 at h ⊢
    rw [eq_of_nnreal_lem_359, eq_of_nnreal_lem_359]
    linear_combination (c : ℝ) * h
  have h_step_13955 := h_step_17909 P hP.2
  have hon : B.aux_sym_7508 (B.top A.toAuxStruct53) := by
    rw [h_step_46188]; exact (aux_sym_9660 h_step_21911.1).on hB.ge
  have h_step_20958 : aux_sym_10020.aux_sym_5591 (c • B.aux_sym_191 A.toAuxStruct53) (c • B.top A.toAuxStruct53) (c • B.top A.toAuxStruct53) := by
    have h := AuxNs2796.aux_lem_2025 hon
    unfold aux_sym_10020.aux_sym_5591 at h ⊢
    rw [aux_sym_3973, aux_sym_3973]
    linear_combination (c : ℝ) * c * h
  have h_step_23031 : (B.top A.toAuxStruct53).aux_sym_181 = 0 := by rw [h_step_46188]; exact (aux_lem_13361 h_step_21911.1).aux_sym_181
  have h_step_35251 : (B.aux_sym_191 A.toAuxStruct53).aux_sym_181 = 0 := by
    have h := congrArg aux_sym_6440.aux_sym_181 (AuxNs2796.aux_eq_zero_lem_9 (W := A.toAuxStruct53) B)
    rw [aux_sym_6440.aux_eq_lem_2289, h_step_23031, aux_sym_6440.aux_sym_8397, add_zero] at h
    exact h
  have h_step_21861 : (P ⊞₂ c • B.top A.toAuxStruct53).aux_sym_181 = 0 := by
    rw [aux_sym_6440.aux_eq_lem_2289, aux_sym_6440.aux_sym_1080, hP.1, h_step_23031, mul_zero, add_zero]
  have aux_sym_6806 := aux_lem_12011 (A.pl ℓ) h_step_21861 (by rw [aux_sym_6440.aux_sym_1080, h_step_35251, mul_zero]) (by rw [aux_sym_6440.aux_sym_1080, h_step_23031, mul_zero])
    hy hsum (dist_of_nnreal_lem_4 hI ℓ hB c) (aux_sym_5591.box hsum h_step_13955 h_step_20958)
  have e : P ⊞₂ c • B.top A.toAuxStruct53 ⊞₂ c • B.aux_sym_191 A.toAuxStruct53 = P := by
    rw [aux_sym_5591.aux_lem_58 hsum h_step_13955 h_step_20958, aux_sym_7494 (c • B.top A.toAuxStruct53), hsum, aux_sym_4274]
  have h_step_16070 : aux_sym_6129 y (c • B.aux_sym_191 A.toAuxStruct53) = 0 := by
    have h := AuxNs2796.aux_lem_2137 B.aux_sym_2786 (aux_sym_788.aux_lem_1993 (hyV.aux_sym_90 h_step_43842))
    have h0 : aux_sym_6129 y (aux_sym_9505 A.toAuxStruct53 Y) = 0 := (aux_eq_zero_lem_205 hY.symm hyV).2
    unfold aux_sym_10020.aux_sym_5591 at h
    rw [h_step_46188, h0, zero_add] at h
    rw [eq_of_nnreal_lem_359, h, mul_zero]
  rw [e, h_step_16070, add_zero, h_step_46188] at aux_sym_6806
  exact aux_sym_6806

theorem finset_sum_le_of_nnreal_lem_2 (hI : distDef_18 A) (ℓ : Nat.Primes) (hT : AuxNs2970 T) (h_step_41943 : Indep (fun ω α => T α ω) G)
    {r : A.M.F} (hr : aux_sym_1256.aux_sym_34 G r) (hr0 : r.aux_sym_181 = 0) {y : A.M.F} (hy : y.aux_sym_181 = 0) {h_step_2850 h_step_1451 : σ → Type}
    {V : ∀ α, aux_sym_1797 → h_step_2850 α} {Z : ∀ α, aux_sym_1797 → h_step_1451 α} {x₀ : σ → A.M.F}
    (hx₀ : ∀ α, x₀ α ∈ {y : A.M.F | y.aux_sym_181 = 0 ∧ aux_sym_1256.aux_sym_34 (T α) y}) (hV : ∀ α, aux_sym_1256.aux_sym_34 (V α) (x₀ α))
    (aux_sym_5944 : ∀ α, Indep (Z α) (aux_sym_352 (V α) (aux_sym_352 (fun ω (β : {β // β ≠ α}) => T β ω) G)))
    (hZT : ∀ α, auxDef_10189 (Z α) (T α)) (c : σ → ℝ≥0) :
    (A.pl ℓ).b y ((A.pl ℓ).aux_sym_344 (aux_sym_4518 Finset.univ x₀ ⊞₂ r)) + ∑ α, (c α : ℝ) * aux_sym_6129 y (aux_sym_9505 A.toAuxStruct53 (Z α)) ≤
      (A.pl ℓ).b y ((A.pl ℓ).aux_sym_344
        (aux_sym_4518 Finset.univ (fun α => x₀ α ⊞₂ c α • aux_sym_9505 A.toAuxStruct53 (Z α)) ⊞₂ r)) := by
  refine sum_le_of_finset_lem_9 (fun x => (A.pl ℓ).b y ((A.pl ℓ).aux_sym_344 (aux_sym_4518 Finset.univ x ⊞₂ r))) x₀ _ _ ?_
  intro S α h_step_2338
  set aux_sym_4665 : σ → A.M.F := fun β => if β ∈ S then x₀ β ⊞₂ c β • aux_sym_9505 A.toAuxStruct53 (Z β) else x₀ β
  have hmem : ∀ β, aux_sym_4665 β ∈ {y : A.M.F | y.aux_sym_181 = 0 ∧ aux_sym_1256.aux_sym_34 (T β) y} := by
    intro β
    by_cases hb : β ∈ S
    · simp only [aux_sym_4665, hb, ↓reduceIte]
      exact (aux_lem_24811 _).box _ (hx₀ β) _ (of_nnreal_lem_288 (hT.1 β) (hZT β) (c β))
    · simp only [aux_sym_4665, hb, ↓reduceIte]
      exact hx₀ β
  have h := finset_le_of_nnreal_lem hI ℓ hT h_step_41943 hmem hr hr0 hy α (hx₀ α) (hV α) (aux_sym_5944 α) (hZT α) (c α)
  have e : Function.update aux_sym_4665 α (x₀ α) = aux_sym_4665 := by
    funext β
    by_cases hb : β = α
    · subst hb; simp [aux_sym_4665, h_step_2338]
    · simp [Function.update_of_ne hb]
  rw [e] at h
  exact h

theorem finset_le_of_nnreal_lem_3 (hI : distDef_18 A) (ℓ : Nat.Primes) (hT : AuxNs2970 T) (h_step_41943 : Indep (fun ω α => T α ω) G)
    {r : A.M.F} (hr : aux_sym_1256.aux_sym_34 G r) (hr0 : r.aux_sym_181 = 0) {y : A.M.F} (hy : y.aux_sym_181 = 0) {h_step_2850 h_step_1422 : σ → Type}
    [∀ α, Fintype (h_step_1422 α)] {V : ∀ α, aux_sym_1797 → h_step_2850 α} {Y : ∀ α, aux_sym_1797 → h_step_1422 α} {v : σ → A.M.F}
    (aux_sym_6589 : ∀ α, v α ∈ {y : A.M.F | y.aux_sym_181 = 0 ∧ aux_sym_1256.aux_sym_34 (T α) y}) (hV : ∀ α, aux_sym_1256.aux_sym_34 (V α) (v α))
    (h_step_21911 : ∀ α, AuxNs2909 (Y α)) (hY : ∀ α, Indep (Y α) (aux_sym_352 (V α) (aux_sym_352 (fun ω (β : {β // β ≠ α}) => T β ω) G)))
    (h_step_27748 : ∀ α, auxDef_10189 (Y α) (T α))
    (hyV : ∀ α, aux_sym_1256.aux_sym_34 (aux_sym_352 (V α) (aux_sym_352 (fun ω (β : {β // β ≠ α}) => T β ω) G)) y) (c : σ → ℝ≥0) :
    (A.pl ℓ).b y ((A.pl ℓ).aux_sym_344
        (aux_sym_4518 Finset.univ (fun α => v α ⊞₂ c α • aux_sym_9505 A.toAuxStruct53 (Y α)) ⊞₂ r)) ≤
      (A.pl ℓ).b y ((A.pl ℓ).aux_sym_344 (aux_sym_4518 Finset.univ v ⊞₂ r)) := by
  have h := sum_le_of_finset_lem_9 (fun x => (A.pl ℓ).b y ((A.pl ℓ).aux_sym_344 (aux_sym_4518 Finset.univ x ⊞₂ r)))
    (fun α => v α ⊞₂ c α • aux_sym_9505 A.toAuxStruct53 (Y α)) v (fun _ => 0) ?_
  · simpa using h
  intro S α h_step_2338
  set aux_sym_4665 : σ → A.M.F := fun β => if β ∈ S then v β else v β ⊞₂ c β • aux_sym_9505 A.toAuxStruct53 (Y β)
  have hmem : ∀ β, aux_sym_4665 β ∈ {y : A.M.F | y.aux_sym_181 = 0 ∧ aux_sym_1256.aux_sym_34 (T β) y} := by
    intro β
    by_cases hb : β ∈ S
    · simp only [aux_sym_4665, hb, ↓reduceIte]
      exact aux_sym_6589 β
    · simp only [aux_sym_4665, hb, ↓reduceIte]
      exact (aux_lem_24811 _).box _ (aux_sym_6589 β) _ (of_nnreal_lem_288 (hT.1 β) (h_step_27748 β) (c β))
  have h := finset_le_of_nnreal_lem_2 hI ℓ hT h_step_41943 hmem hr hr0 hy α (aux_sym_6589 α) (hV α) (h_step_21911 α) (hY α) (h_step_27748 α) (hyV α) (c α)
  have e : Function.update aux_sym_4665 α (v α ⊞₂ c α • aux_sym_9505 A.toAuxStruct53 (Y α)) = aux_sym_4665 := by
    funext β
    by_cases hb : β = α
    · subst hb; simp [aux_sym_4665, h_step_2338]
    · simp [Function.update_of_ne hb]
  rw [e] at h
  simpa using h

omit [Fintype σ] [DecidableEq σ] in
theorem aux_lem_16044 {h_step_54067 : σ → Type} {X : ∀ α, aux_sym_1797 → h_step_54067 α} {y : A.M.F} (hy : aux_sym_1256.aux_sym_34 (fun ω α => X α ω) y)
    (h_step_1663 : ∀ β, auxDef_10189 (X β) (T β)) (α : σ) {h_step_2850 : Type} {V : aux_sym_1797 → h_step_2850} (h_step_5023 : auxDef_10189 (X α) V) :
    aux_sym_1256.aux_sym_34 (aux_sym_352 V (aux_sym_352 (fun ω (β : {β // β ≠ α}) => T β ω) G)) y := by
  refine hy.mono fun ω ω' e => funext fun β => ?_
  simp only [aux_sym_352, Prod.mk.injEq] at e
  by_cases hb : β = α
  · subst hb; exact h_step_5023 ω ω' e.1
  · exact h_step_1663 β ω ω' (congrFun e.2.1 ⟨β, hb⟩)

end h_step_47628

end aux_sym_9833
