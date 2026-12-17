module

public import Proofs.Measure.MeasureZmodPrime27

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs4126
open aux_sym_10020

variable {Γ Δ Θ : Type}

theorem aux_lem_27302 {Γ' : Type} {A : aux_sym_1797 → Γ} {B : aux_sym_1797 → Δ} {Z : aux_sym_1797 → Γ'} (hA : auxDef_10189 A Z) (hB : auxDef_10189 B Z) :
    auxDef_10189 (aux_sym_352 A B) Z := fun _ _ e => Prod.ext (hA _ _ e) (hB _ _ e)

theorem aux_eq_lem_4762 {K : Type} [Field K] {W : AuxStruct53 K} [W.IsDense] {A : aux_sym_1797 → Γ} {B : aux_sym_1797 → Δ} {Z : aux_sym_1797 → Θ}
    (hA : Indep A (aux_sym_352 B Z)) (hB : Indep B Z) {a b y d : W.M.F} (aux_sym_2268 : AuxNs3846 a) (fa : aux_sym_34 A a) (nb : AuxNs3846 b)
    (fb : aux_sym_34 B b) (aux_sym_10730 : aux_sym_34 Z y) (fd : aux_sym_34 Z d) : (a ⊞₂ b) ⊞₂ (y ⊞₂ d) = (a ⊞₂ y) ⊞₂ (b ⊞₂ d) := by
  have h_step_31102 : aux_sym_34 (aux_sym_352 B Z) b := fb.mono aux_sym_10186
  have h_step_11047 : aux_sym_34 (aux_sym_352 B Z) y := aux_sym_10730.mono aux_sym_2975
  have h_step_28277 : aux_sym_34 (aux_sym_352 B Z) d := fd.mono aux_sym_2975
  rw [← (dist_eq_lem_62 hA aux_sym_2268 fa h_step_31102 (aux_sym_459 h_step_11047 h_step_28277)).2, ← (dist_eq_lem_62 hA aux_sym_2268 fa h_step_11047 (aux_sym_459 h_step_31102 h_step_28277)).2,
    aux_sym_7494 y (b ⊞₂ d), ← (dist_eq_lem_62 hB nb fb fd aux_sym_10730).2, aux_sym_7494 d]

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} [W.IsDense] {n : ℕ} {lam η : ℝ} {T : AuxStruct14 W n lam η}
  {j : ℕ} {E₁ E₂ : aux_sym_1797 → ZMod (p ^ n)}

abbrev AuxNs3026 (T : AuxStruct14 W n lam η) (j : ℕ) (E₁ E₂ : aux_sym_1797 → ZMod (p ^ n)) (s : ℤ) : W.M.F :=
  T.q j (aux_decl_292 E₁ E₂ s) ⊞₂ aux_sym_11024 η lam • T.G j E₂

omit [Fact p.Prime] in
theorem aux_lem_24797 {Z : aux_sym_1797 → Θ} (h₁ : AuxNs2909 E₁) (hi : Indep E₁ (aux_sym_352 E₂ Z)) (s : ℤ) :
    AuxNs2909 (aux_decl_292 E₁ E₂ s) ∧ Indep (aux_decl_292 E₁ E₂ s) (aux_sym_352 E₂ Z) :=
  hi.aux_sym_4519 h₁ fun c => Equiv.addRight ((s : ZMod (p ^ n)) * c.1)

theorem aux_lem_31063 (h : AuxNs2909 (aux_sym_352 E₁ E₂)) (s : ℤ) : AuxNs2909 (aux_sym_352 (aux_decl_292 E₁ E₂ s) E₂) := by
  obtain ⟨h₁, h₂, hi⟩ := aux_sym_3104.1 h
  obtain ⟨u, i⟩ := aux_lem_24797 h₁ (hi.mono aux_lem_22342 (aux_lem_27302 aux_lem_22342 aux_lem_22342)) s
  exact aux_sym_3104.2 ⟨u, h₂, i.mono aux_lem_22342 aux_sym_10186⟩

theorem aux_lem_28657 (hj : j < n) (h : AuxNs2909 (aux_sym_352 E₁ E₂)) (s : ℤ) :
    AuxNs3846 (AuxNs3026 T j E₁ E₂ s) ∧ aux_sym_34 (aux_sym_352 E₁ E₂) (AuxNs3026 T j E₁ E₂ s) := by
  obtain ⟨u, h₂, i⟩ := aux_sym_3104.1 (aux_lem_31063 h s)
  have aux_sym_8277 := (T.fld_474 j hj).eqv.aux_sym_35 u
  have aux_sym_6904 := of_nnreal_lem_478 ((T.aux_sym_10068 j hj.le).eqv.aux_sym_35 h₂) (aux_sym_11024 η lam)
  refine ⟨(aux_eq_lem_716 i ((T.fld_474 j hj).aux_sym_3123 _ u) aux_sym_8277 aux_sym_6904).2 (((T.aux_sym_10068 j hj.le).aux_sym_3123 _ h₂).smul _),
    aux_sym_459 (aux_sym_8277.mono fun _ _ e => ?_) (aux_sym_6904.mono aux_sym_2975)⟩
  simp only [aux_decl_292, (Prod.mk.inj e).1, (Prod.mk.inj e).2]

variable {q : ℕ} [NeZero q] {δ : ℝ} {yo : (aux_sym_1797 → ZMod q) → W.M.F} {X : aux_sym_1797 → ZMod q} {Z : aux_sym_1797 → Θ}

abbrev aux_sym_81 (p n : ℕ) {q : ℕ} (x : ZMod q) : ZMod (p ^ n) := (x.val : ZMod (p ^ n))

theorem dist_le_of_zmod_lem_11 (hj : j < n) (h : AuxStruct242 T j δ yo) (hX : AuxNs2909 X) (hi : Indep X Z) {E : aux_sym_1797 → ZMod (p ^ n)} (hE : AuxNs2909 E)
    (aux_sym_9634 : auxDef_10189 E Z) (h₁ : AuxNs2909 E₁) (h₂ : AuxNs2909 E₂) (i₁ : Indep E₁ (aux_sym_352 E₂ (aux_sym_352 X Z))) (i₂ : Indep E₂ (aux_sym_352 X Z))
    {g : auxDef_4947} (g₁ : aux_decl_574 g E₁ = fun ω => E₁ ω + aux_sym_81 p n (X ω)) (g₂ : aux_decl_574 g E₂ = fun ω => E₂ ω + E ω)
    (aux_sym_2350 : aux_decl_574 g (aux_sym_352 X Z) = aux_sym_352 X Z) (s : ℤ) (f : Θ → ℤ) {τ κ : ℝ}
    (wrap : aux_sym_297 (fun ω => aux_sym_81 p n (X ω) + s * E ω ≠ aux_sym_81 p n (aux_sym_76 X (fun ω => f (Z ω)) ω)) ≤ τ)
    (mod : ∀ L L', AuxNs2909 L → AuxNs2909 L' → aux_sym_297 (fun ω => L ω ≠ L' ω) ≤ τ → dist (T.q j L) (T.q j L') ≤ κ) :
    dist (g • (AuxNs3026 T j E₁ E₂ s ⊞₂ (yo (aux_sym_76 X fun ω => f (Z ω)) ⊞₂ aux_sym_11024 η lam • T.G j E)))
      (AuxNs3026 T j E₁ E₂ s ⊞₂ (yo (aux_sym_76 X fun ω => f (Z ω)) ⊞₂ aux_sym_11024 η lam • T.G j E)) ≤ δ + κ := by
  obtain ⟨hV, -⟩ := aux_lem_30143 hX hi f
  obtain ⟨hL, iL⟩ := aux_lem_24797 h₁ i₁ s
  set V := aux_sym_76 X fun ω => f (Z ω)
  have aux_sym_3082 : auxDef_10189 V (aux_sym_352 X Z) := aux_lem_1050 f
  have h_step_43305 : auxDef_10189 E (aux_sym_352 X Z) := fun _ _ e => aux_sym_9634 _ _ (Prod.mk.inj e).2
  have aux_sym_7007 : Indep (aux_decl_292 E₁ E₂ s) V := iL.mono aux_lem_22342 fun _ _ e => aux_sym_3082 _ _ (Prod.mk.inj e).2
  have q := T.fld_474 j hj
  have G := T.aux_sym_10068 j hj.le
  have aux_sym_10730 : aux_sym_34 (aux_sym_352 X Z) (yo V) := (h.eqv.aux_sym_35 hV).mono aux_sym_3082
  have fd : aux_sym_34 (aux_sym_352 X Z) (aux_sym_11024 η lam • T.G j E) := of_nnreal_lem_478 ((G.eqv.aux_sym_35 hE).mono h_step_43305) _
  have flat := (T.fld_1174 j hj.le).smul (aux_sym_11024 η lam) E₂ E (aux_sym_3104.2 ⟨h₂, hE, i₂.mono aux_lem_22342 h_step_43305⟩)
  rw [aux_eq_lem_4762 iL i₂ (q.aux_sym_3123 _ hL) (q.eqv.aux_sym_35 hL) ((G.aux_sym_3123 _ h₂).smul _) (of_nnreal_lem_478 (G.eqv.aux_sym_35 h₂) _) aux_sym_10730 fd,
    aux_sym_5795, aux_sym_5795, aux_sym_5795, aux_sym_10730 g aux_sym_2350, fd g aux_sym_2350, q.eqv g _ hL, smul_comm g, G.eqv g _ h₂, g₂, flat]
  refine (dist_lem_19 _ _ _ _).trans ?_
  have shift := h.aux_sym_9054 V hV _ hL aux_sym_7007
  have hL' : AuxNs2909 fun ω => aux_decl_292 E₁ E₂ s ω + aux_sym_81 p n (V ω) := (aux_sym_7007.aux_sym_4519 hL fun c => Equiv.addRight (aux_sym_81 p n c)).1
  have aux_sym_3679 := mod _ _ (hL.aux_decl_574 g) hL' (le_of_eq_of_le (congrArg aux_sym_297 (funext fun ω => ?_)) wrap)
  · have aux_sym_9805 := dist_lem_19 (T.q j (aux_decl_574 g (aux_decl_292 E₁ E₂ s))) (yo V) (T.q j fun ω => aux_decl_292 E₁ E₂ s ω + aux_sym_81 p n (V ω)) (yo V)
    rw [dist_self] at aux_sym_9805 ⊢
    linarith [dist_triangle (T.q j (aux_decl_574 g (aux_decl_292 E₁ E₂ s)) ⊞₂ yo V)
      ((T.q j fun ω => aux_decl_292 E₁ E₂ s ω + aux_sym_81 p n (V ω)) ⊞₂ yo V) (T.q j (aux_decl_292 E₁ E₂ s) ⊞₂ yo V)]
  · have e₁ : E₁ (g.1.symm ω) = E₁ ω + aux_sym_81 p n (X ω) := congrFun g₁ ω
    have e₂ : E₂ (g.1.symm ω) = E₂ ω + E ω := congrFun g₂ ω
    have e : aux_decl_574 g (aux_decl_292 E₁ E₂ s) ω = aux_decl_292 E₁ E₂ s ω + (aux_sym_81 p n (X ω) + s * E ω) := by
      simp only [aux_decl_292, Function.comp, e₁, e₂]
      ring
    rw [e, ne_eq, add_right_inj]

omit [NeZero q] in
theorem dist_le_lem_358 (hj : j < n) (h₁ : AuxNs2909 E₁) (h₂ : AuxNs2909 E₂) (i₁ : Indep E₁ (aux_sym_352 E₂ (aux_sym_352 X Z)))
    (i₂ : Indep E₂ (aux_sym_352 X Z)) {g : auxDef_4947} (g₁ : aux_decl_574 g E₁ = fun ω => E₁ ω + aux_sym_81 p n (X ω)) (aux_sym_3776 : aux_decl_574 g X = X)
    {u : W.M.F} (hu : aux_sym_34 (aux_sym_352 X Z) u) :
    dist (T.q j (fun ω => E₁ ω + aux_sym_81 p n (X ω)) ⊞₂ aux_decl_921 X u) (T.q j E₁ ⊞₂ aux_decl_921 X u) ≤
      dist (g • (AuxNs3026 T j E₁ E₂ 0 ⊞₂ u)) (AuxNs3026 T j E₁ E₂ 0 ⊞₂ u) := by
  have q := T.fld_474 j hj
  have G := T.aux_sym_10068 j hj.le
  have aux_sym_6904 : aux_sym_34 E₂ (aux_sym_11024 η lam • T.G j E₂) := of_nnreal_lem_478 (G.eqv.aux_sym_35 h₂) _
  have zero : aux_decl_292 E₁ E₂ 0 = E₁ := funext fun ω => by simp [aux_decl_292]
  have h_step_9144 : aux_decl_574 g (aux_sym_352 E₁ X) = aux_sym_352 (fun ω => E₁ ω + aux_sym_81 p n (X ω)) X :=
    funext fun ω => Prod.ext (congrFun g₁ ω) (congrFun aux_sym_3776 ω)
  have proj := dist_le_lem_225 (g := g) (Z := aux_sym_352 E₁ X) (h_step_9144 ▸ fun ω ω' e => by
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    exact Prod.ext (add_right_cancel (e₁.trans (congrArg _ (congrArg _ e₂.symm)))) e₂) (h_step_9144 ▸ fun ω ω' e => by
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    exact Prod.ext (congrArg₂ _ e₁ (congrArg _ e₂)) e₂) (AuxNs3026 T j E₁ E₂ 0 ⊞₂ u)
  refine le_of_eq_of_le ?_ proj
  rw [AuxNs3026, zero, ← (dist_eq_lem_62 i₁ (q.aux_sym_3123 _ h₁) (q.eqv.aux_sym_35 h₁) (aux_sym_6904.mono aux_sym_10186) (hu.mono aux_sym_2975)).2,
    aux_eq_lem_3106 i₁ i₂ aux_sym_10186 (q.aux_sym_3123 _ h₁) (q.eqv.aux_sym_35 h₁) ((G.aux_sym_3123 _ h₂).smul _) aux_sym_6904 hu, aux_sym_5795, q.eqv g _ h₁, g₁,
    aux_lem_12094 X u g aux_sym_3776]

theorem of_zmod_dist_lem_3 (hj : j < n) (h : AuxStruct242 T j δ yo) (hX : AuxNs2909 X) (hi : Indep X Z) {ε : Θ → ZMod (p ^ n)}
    (hE : AuxNs2909 fun ω => ε (Z ω)) {ι : Type} [Fintype ι] (c : ι → ℤ) (f : ι → Θ → ℤ) {y : W.M.F}
    {L : AuxNs2646 W.M W.mass} {ν : ι → AlgebraicClosure (ZMod p)} (hν : ∀ i, ν i = c i) {ϑ R τ τ' κ D : ℝ}
    {u : W.M.F} (hu : aux_sym_34 (aux_sym_352 X Z) u)
    (hs : AuxNs55 L ν ϑ R τ D (aux_sym_352 X Z) (fun i => yo (aux_sym_76 X fun ω => f i (Z ω)) ⊞₂ y) u)
    (hy : dist y (aux_sym_11024 η lam • T.G j fun ω => ε (Z ω)) ≤ τ) {a : ℝ≥0} (ha : (a : ℝ) ≤ R)
    (clip : ∀ E₁ E₂ s, AuxNs2909 (aux_sym_352 E₁ E₂) → dist (AuxNs3026 T j E₁ E₂ s) ((AuxNs3026 T j E₁ E₂ s).aux_decl_133 a) ≤ τ)
    (aux_sym_5632 : ∀ E₁ E₂, AuxNs2909 (aux_sym_352 E₁ E₂) → ∃ χ : aux_sym_6440 L.S, aux_sym_740 χ R ∧ L.integralEnnrealNnrealDef χ ≠ ∞ ∧ ϑ * (L.integralEnnrealNnrealDef χ).toReal ≤ 1 ∧
      ∀ s : ℤ, dist (L.aux_sym_7362 (s : AlgebraicClosure (ZMod p)) χ) (AuxNs3026 T j E₁ E₂ s) ≤ 3)
    (wrap : ∀ i, aux_sym_297 (fun ω => aux_sym_81 p n (X ω) + c i * ε (Z ω) ≠ aux_sym_81 p n (aux_sym_76 X (fun ω => f i (Z ω)) ω)) ≤ τ')
    (mod : ∀ L L', AuxNs2909 L → AuxNs2909 L' → aux_sym_297 (fun ω => L ω ≠ L' ω) ≤ τ' → dist (T.q j L) (T.q j L') ≤ κ)
    (X' : aux_sym_1797 → ZMod q) (hX' : AuxNs2909 X') :
    AuxNs1023 (δ + κ + 4 * τ + D) (T.q j) X' (aux_sym_81 p n) (auxDef_13770 X (aux_decl_921 X u) X') := by
  obtain ⟨E₂, h₂, i₂⟩ := aux_lem_9289 (ZMod (p ^ n)) (hX.1.aux_sym_352 hi.2.1)
  obtain ⟨E₁, h₁, i₁⟩ := aux_lem_9289 (ZMod (p ^ n)) (h₂.1.aux_sym_352 i₂.2.1)
  have h₁₂ : AuxNs2909 (aux_sym_352 E₁ E₂) := aux_sym_3104.2 ⟨h₁, h₂, i₁.mono aux_lem_22342 aux_sym_10186⟩
  have i₁₂ := (i₁.aux_lem_58 i₂).1
  obtain ⟨g, aux_sym_3303, aux_sym_2350⟩ := aux_lem_23983 h₁₂ i₁₂ fun z => Equiv.addRight (aux_sym_81 p n z.1, ε z.2)
  have g₁ : aux_decl_574 g E₁ = fun ω => E₁ ω + aux_sym_81 p n (X ω) := congrArg (Prod.fst ∘ ·) aux_sym_3303
  have g₂ : aux_decl_574 g E₂ = fun ω => E₂ ω + ε (Z ω) := congrArg (Prod.snd ∘ ·) aux_sym_3303
  obtain ⟨χ, range, fin, dg, aux_sym_3679⟩ := aux_sym_5632 E₁ E₂ h₁₂
  have aux_sym_864 := hs (aux_sym_352 E₁ E₂) (fun i => AuxNs3026 T j E₁ E₂ (c i)) (fun i => (AuxNs3026 T j E₁ E₂ (c i)).aux_decl_133 a)
    (AuxNs3026 T j E₁ E₂ 0) χ g (δ + κ + 4 * τ) h₁₂ i₁₂ (fun i => ⟨(aux_lem_28657 hj h₁₂ _).1, (aux_lem_28657 hj h₁₂ _).2,
      (of_nnreal_lem_88 a _).mono ha, dist_comm _ _ |>.trans_le (clip E₁ E₂ _ h₁₂)⟩) (aux_lem_28657 hj h₁₂ 0).1
    (aux_lem_28657 hj h₁₂ 0).2 range fin dg (fun i => hν i ▸ aux_sym_3679 (c i)) (by simpa using aux_sym_3679 0) fun i => by
      set v := yo (aux_sym_76 X fun ω => f i (Z ω))
      have inner := dist_lem_19 v y v (aux_sym_11024 η lam • T.G j fun ω => ε (Z ω))
      have aux_sym_6262 := dist_lem_19 ((AuxNs3026 T j E₁ E₂ (c i)).aux_decl_133 a) (v ⊞₂ y) (AuxNs3026 T j E₁ E₂ (c i))
        (v ⊞₂ aux_sym_11024 η lam • T.G j fun ω => ε (Z ω))
      rw [dist_self] at inner
      rw [dist_comm (aux_sym_6440.aux_decl_133 _ _)] at aux_sym_6262
      linarith [dist_le_lem_183 g ((AuxNs3026 T j E₁ E₂ (c i)).aux_decl_133 a ⊞₂ (v ⊞₂ y))
        (AuxNs3026 T j E₁ E₂ (c i) ⊞₂ (v ⊞₂ aux_sym_11024 η lam • T.G j fun ω => ε (Z ω))), clip E₁ E₂ (c i) h₁₂,
        dist_le_of_zmod_lem_11 hj h hX hi hE (fun _ _ e => congrArg ε e) h₁ h₂ i₁ i₂ g₁ g₂ aux_sym_2350 (c i) (f i) (wrap i) mod]
  obtain ⟨eqv, self⟩ := aux_eq_lem_10563 hX (aux_lem_12094 X u)
  refine of_dist_lem_8 (T.fld_474 j hj).eqv eqv (E := E₁) (X := X) (aux_sym_3104.2 ⟨h₁, hX, i₁.mono aux_lem_22342
    fun _ _ e => (Prod.mk.inj (Prod.mk.inj e).2).1⟩) ?_ X' hX'
  rw [self]
  exact (dist_le_lem_358 hj h₁ h₂ i₁ i₂ g₁ (congrArg (Prod.fst ∘ ·) aux_sym_2350) hu).trans aux_sym_864

end aux_sym_4249.aux_sym_1256.AuxNs4126
