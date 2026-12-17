module

public import Proofs.Topology.ZmodFilterExp2
public import Proofs.Measure.MeasureZmodDistDefs
public import Proofs.Measure.MeasureIntegralDistLe4
public import Proofs.Measure.MeasureZmodDist30
public import Proofs.ZMod.ZmodNnrealFinset5
public import Proofs.Measure.MeasureDistNnreal
public import Proofs.Measure.MeasureZmodSqrtEq
public import Proofs.Measure.MeasureNnrealFinsetEq4
public import Proofs.Measure.MeasureDistSqrt2
public import Proofs.Measure.MeasureZmodDist39
public import Proofs.Measure.MeasureZmodDistLe
public import Proofs.Measure.MeasureZmodExpLe5
public import Proofs.Finset.NnrealFinsetCard19

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs259.AuxNs819

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_1256.aux_sym_1069 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs200.AuxNs319 aux_sym_10207.AuxNs259

open Classical

variable {w : aux_sym_9833.AuxNs1686}

def aux_sym_5301 (σ : Type) (q q₂ : ℕ) : σ ⊕ σ → ℕ := Sum.elim (fun _ => q₂) (fun _ => q)

instance h_step_40985 {σ : Type} {q q₂ : ℕ} [NeZero q] [NeZero q₂] (α : σ ⊕ σ) : NeZero (aux_sym_5301 σ q q₂ α) := by
  cases α <;> simp only [aux_sym_5301, Sum.elim_inl, Sum.elim_inr] <;> infer_instance

def zmodDef_203 (σ : Type) (q q₂ N : ℕ) :
    (∀ k : (σ ⊕ σ) × Fin N, ZMod (aux_sym_5301 σ q q₂ k.1)) ≃
      (Fin N → (Box fun _ : σ => q) × (Box fun _ : σ => q₂)) where
  toFun X i := (fun α => X (Sum.inr α, i), fun α => X (Sum.inl α, i))
  invFun Y k := match k with
    | (Sum.inl α, i) => (Y i).2 α
    | (Sum.inr α, i) => (Y i).1 α
  left_inv X := by
    funext k
    rcases k with ⟨α | α, i⟩ <;> rfl
  right_inv _ := rfl

def auxDef_7499 (σ : Type) (eq eq₂ : ℕ) : σ ⊕ σ → ℕ := Sum.elim (fun _ => eq₂) (fun _ => eq)

theorem aux_eq_lem_5530 {σ : Type} (eq eq₂ : ℕ) (α : σ ⊕ σ) : aux_sym_5301 σ (2 ^ eq) (2 ^ eq₂) α = 2 ^ auxDef_7499 σ eq eq₂ α := by
  cases α <;> rfl

def auxDef_5890 {σ : Type} (a : σ → aux_sym_2427) : σ ⊕ σ → aux_sym_2427 :=
  Sum.elim (fun α => nnrealDef_143 (a α) (1 / 2)) fun α => nnrealDef_27 (a α) (1 / 2)

def nnrealDef_12 {σ : Type} (h η : ℝ) (a : σ → aux_sym_2427) : σ ⊕ σ → ℕ → ℝ → ℝ≥0 := fun α => (auxDef_5890 a α).aux_sym_3831 h η

theorem aux_eq_lem_10518 {σ : Type} (h η : ℝ) (a : σ → aux_sym_2427) :
    nnrealDef_12 h η a = Sum.elim (fun α => (nnrealDef_143 (a α) (1 / 2)).aux_sym_3831 h η) fun α => (nnrealDef_27 (a α) (1 / 2)).aux_sym_3831 h η := by
  funext α
  cases α <;> rfl

variable {σ : Type} [Fintype σ] [DecidableEq σ] {q q₂ : ℕ} [NeZero q] [NeZero q₂]

def auxDef_7160 (N : ℕ) (y : AuxStruct302 w ((Box fun _ : σ => q) × (Box fun _ : σ => q₂))) :
    AuxStruct302 w (∀ k : (σ ⊕ σ) × Fin N, ZMod (aux_sym_5301 σ q q₂ k.1)) :=
  aux_sym_254 (zmodDef_203 σ q q₂ N) (AuxNs207.aux_lem_18682 _) (AuxStruct302.aux_decl_151 fun _ : Fin N => y)

def zmodDef_101 (F₁ : σ → AuxStruct302 w (ZMod q)) (F₂ : σ → AuxStruct302 w (ZMod q₂)) (N : ℕ) :
    ∀ k : (σ ⊕ σ) × Fin N, AuxStruct302 w (ZMod (aux_sym_5301 σ q q₂ k.1))
  | (Sum.inl α, _) => F₂ α
  | (Sum.inr α, _) => F₁ α

def aux_decl_548 (σ : Type) (q₃ N : ℕ) : (Box fun _ : σ × Fin N => q₃) → σ × Fin N → ℤ :=
  fun d k => ((d k).val : ℤ)

theorem sqrt_sum_eq_lem_2 (N : ℕ) {e : ℝ} (he : 0 ≤ e) : Real.sqrt (∑ _i : Fin N, e ^ 2) = Real.sqrt N * e := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _),
    Real.sqrt_sq he]

def auxDef_10805 {N : ℕ} (Γ Δ : Fin N → Type) : ((∀ i, Γ i) × ∀ i, Δ i) ≃ ∀ i, Γ i × Δ i where
  toFun p i := (p.1 i, p.2 i)
  invFun z := (fun i => (z i).1, fun i => (z i).2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem sqrt_lem_5 {N : ℕ} {Γ : Fin N → Type} [∀ i, Fintype (Γ i)] {F F' : ∀ i, AuxStruct302 w (Γ i)} {e : ℝ}
    (h : ∀ i, aux_sym_7087 (F i) (F' i) e) : aux_sym_7087 (AuxStruct302.aux_decl_151 F) (AuxStruct302.aux_decl_151 F') (Real.sqrt N * e) := by
  intro X hX
  have h2 := aux_sym_7087.aux_decl_151 h X hX
  by_cases he : 0 ≤ e
  · exact h2.trans_eq (sqrt_sum_eq_lem_2 N he)
  · rcases Nat.eq_zero_or_pos N with hN | hN
    · subst hN
      simpa using h2
    · exfalso
      have hi := ((aux_iff_lem_1763 (E := fun i o => X o i)).mp hX).1 ⟨0, hN⟩
      have h3 := h ⟨0, hN⟩ _ hi
      exact he (le_trans dist_nonneg h3)

theorem sqrt_lem_2 {N : ℕ} {Γ Δ : Fin N → Type} [∀ i, Fintype (Γ i)] [∀ i, Fintype (Δ i)]
    {act : ∀ i, Γ i → Δ i → Γ i} {F : ∀ i, AuxStruct302 w (Γ i)} {G : ∀ i, AuxStruct302 w (Δ i)} {d c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i, Le (act i) (F i) (G i) (d * Real.sqrt c)) :
    Le (fun a x i => act i (a i) (x i)) (AuxStruct302.aux_decl_151 F) (AuxStruct302.aux_decl_151 G) (d * Real.sqrt (c * N)) := by
  have hp := sqrt_sum_lem_2 (act := act) h
  refine ⟨hp.1, fun A X h_step_34477 => ?_⟩
  have h2 := hp.2 A X h_step_34477
  by_cases h0 : 0 ≤ d * Real.sqrt c
  · refine h2.trans_eq ?_
    rw [sqrt_sum_eq_lem_2 N h0, Real.sqrt_mul hc]
    ring
  · rcases Nat.eq_zero_or_pos N with hN | hN
    · subst hN
      simpa using h2
    · exfalso
      have aux_sym_5944 : AuxNs2909 fun o i => (A o i, X o i) :=
        AuxNs207.aux_lem_24513 (AuxNs207.aux_lem_18682 (auxDef_10805 Γ Δ)) _ h_step_34477
      have hi := ((aux_iff_lem_1763 (E := fun i o => (A o i, X o i))).mp aux_sym_5944).1 ⟨0, hN⟩
      have h3 := (h ⟨0, hN⟩).2 (fun o => A o ⟨0, hN⟩) (fun o => X o ⟨0, hN⟩) hi
      exact h0 (le_trans dist_nonneg h3)

theorem aux_lem_2085 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act : Γ → Δ → Γ}
    (hb : ∀ d, Function.Bijective fun a => act a d) : AuxNs234 fun p : Γ × Δ => act p.1 p.2 := by
  intro c
  let e : {p : Γ × Δ // act p.1 p.2 = c} ≃ Δ :=
    { toFun := fun p => p.1.2
      invFun := fun d => ⟨((Equiv.ofBijective _ (hb d)).symm c, d),
        (Equiv.ofBijective _ (hb d)).apply_symm_apply c⟩
      left_inv := by
        rintro ⟨⟨a, d⟩, hp⟩
        refine Subtype.ext (Prod.ext ?_ rfl)
        exact (Equiv.symm_apply_eq _).2 hp.symm
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod, mul_comm]

theorem aux_lem_21792 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act : Γ → Δ → Γ} {ξ aux_sym_444 : AuxStruct302 w Γ}
    {y y' : AuxStruct302 w Δ} {δ : ℝ} (h : Le act ξ y δ) (hξ : ∀ X, AuxNs2909 X → aux_sym_444.Y X = ξ.Y X)
    (hy : ∀ X, AuxNs2909 X → y'.Y X = y.Y X) : Le act aux_sym_444 y' δ := by
  refine ⟨h.1, fun A X h_step_34477 => ?_⟩
  have hA : AuxNs2909 A := AuxNs207.aux_lem_24513 AuxNs207.aux_lem_22755 _ h_step_34477
  have hX : AuxNs2909 X := AuxNs207.aux_lem_24513 AuxNs207.aux_lem_22134 _ h_step_34477
  have hB : AuxNs2909 fun o => act (A o) (X o) := AuxNs207.aux_lem_24513 (aux_lem_2085 h.1) _ h_step_34477
  rw [hξ A hA, hξ _ hB, hy X hX]
  exact h.2 A X h_step_34477

theorem aux_lem_24109 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act act' : Γ → Δ → Γ} {ξ : AuxStruct302 w Γ}
    {y : AuxStruct302 w Δ} {δ : ℝ} (h : Le act ξ y δ) (hact : ∀ a d, act a d = act' a d) : Le act' ξ y δ := by
  have h_step_12015 : act = act' := funext fun a => funext fun d => hact a d
  subst h_step_12015
  exact h

def auxDef_14187 (σ : Type) (N : ℕ) : Fin N × (σ ⊕ σ) ≃ (σ ⊕ σ) × Fin N where
  toFun p := (p.2.swap, p.1)
  invFun k := (k.2, k.1.swap)
  left_inv p := by
    rcases p with ⟨i, s⟩
    simp
  right_inv k := by
    rcases k with ⟨s, i⟩
    simp

def auxDef_11046 {N : ℕ} {Γ : (σ ⊕ σ) × Fin N → Type} : (∀ k, Γ k) ≃ ∀ p, Γ (auxDef_14187 σ N p) where
  toFun X p := X (auxDef_14187 σ N p)
  invFun Y k := match k with
    | (Sum.inl α, i) => Y (i, Sum.inr α)
    | (Sum.inr α, i) => Y (i, Sum.inl α)
  left_inv X := by
    funext k
    rcases k with ⟨α | α, i⟩ <;> rfl
  right_inv Y := by
    funext p
    rcases p with ⟨i, α | α⟩ <;> rfl

def auxDef_665 {N : ℕ} {Γ : (σ ⊕ σ) × Fin N → Type} : (∀ k, Γ k) ≃ ∀ (i : Fin N) (s : σ ⊕ σ), Γ (s.swap, i) where
  toFun X i s := X (s.swap, i)
  invFun Y k := match k with
    | (Sum.inl α, i) => Y i (Sum.inr α)
    | (Sum.inr α, i) => Y i (Sum.inl α)
  left_inv X := by
    funext k
    rcases k with ⟨α | α, i⟩ <;> rfl
  right_inv Y := by
    funext i s
    cases s <;> rfl

theorem aux_eq_lem_8648 {N : ℕ} {Γ : (σ ⊕ σ) × Fin N → Type} [∀ k, Fintype (Γ k)] (G : ∀ k, AuxStruct302 w (Γ k))
    (X : aux_sym_1797 → ∀ k, Γ k) (hX : AuxNs2909 X) :
    (AuxStruct302.aux_decl_151 G).Y X = (AuxStruct302.aux_decl_151 fun i : Fin N => AuxStruct302.aux_decl_151 fun s : σ ⊕ σ => G (s.swap, i)).Y
      fun o i s => X o (s.swap, i) := by
  have aux_sym_5944 : AuxNs2909 fun o p => X o (auxDef_14187 σ N p) :=
    AuxNs207.aux_lem_24513 (AuxNs207.aux_lem_18682 (auxDef_11046 (Γ := Γ))) X hX
  rw [aux_sym_10207.AuxNs200.AuxNs5531.aux_eq_lem_1052 (auxDef_14187 σ N) G X hX]
  exact aux_sym_10207.AuxNs200.AuxNs5531.aux_eq_lem_11172 (fun p => G (auxDef_14187 σ N p)) _ aux_sym_5944

def auxDef_4119 {N : ℕ} {Γ : σ × Fin N → Type} : (∀ k, Γ k) ≃ ∀ p, Γ (Equiv.prodComm (Fin N) σ p) where
  toFun X p := X (Equiv.prodComm (Fin N) σ p)
  invFun Y k := Y (k.2, k.1)
  left_inv _ := rfl
  right_inv _ := rfl

theorem aux_eq_lem_8504 {N : ℕ} {Γ : σ × Fin N → Type} [∀ k, Fintype (Γ k)] (G : ∀ k, AuxStruct302 w (Γ k))
    (X : aux_sym_1797 → ∀ k, Γ k) (hX : AuxNs2909 X) :
    (AuxStruct302.aux_decl_151 G).Y X = (AuxStruct302.aux_decl_151 fun i : Fin N => AuxStruct302.aux_decl_151 fun α : σ => G (α, i)).Y fun o i α => X o (α, i) := by
  have aux_sym_5944 : AuxNs2909 fun o p => X o (Equiv.prodComm (Fin N) σ p) :=
    AuxNs207.aux_lem_24513 (AuxNs207.aux_lem_18682 (auxDef_4119 (Γ := Γ))) X hX
  rw [aux_sym_10207.AuxNs200.AuxNs5531.aux_eq_lem_1052 (Equiv.prodComm (Fin N) σ) G X hX]
  exact aux_sym_10207.AuxNs200.AuxNs5531.aux_eq_lem_11172 (fun p => G (Equiv.prodComm (Fin N) σ p)) _ aux_sym_5944

def zmodDef_282 (σ : Type) (q q₂ N : ℕ) :
    (∀ k : (σ ⊕ σ) × Fin N, ZMod (aux_sym_5301 σ q q₂ k.1)) ≃
      (Fin N → ∀ s : σ ⊕ σ, ZMod (Sum.elim (fun _ : σ => q) (fun _ : σ => q₂) s)) where
  toFun X i s := match s with
    | Sum.inl α => X (Sum.inr α, i)
    | Sum.inr α => X (Sum.inl α, i)
  invFun Y k := match k with
    | (Sum.inl α, i) => Y i (Sum.inr α)
    | (Sum.inr α, i) => Y i (Sum.inl α)
  left_inv X := by
    funext k
    rcases k with ⟨α | α, i⟩ <;> rfl
  right_inv Y := by
    funext i s
    cases s <;> rfl

def auxDef_2277 (σ : Type) (q₃ N : ℕ) : (Box fun _ : σ × Fin N => q₃) ≃ (Fin N → Box fun _ : σ => q₃) where
  toFun d i α := d (α, i)
  invFun e k := e k.2 k.1
  left_inv _ := rfl
  right_inv _ := rfl

def nnrealDef_159 {sc : AuxStruct286} {p₁ p₂ : σ → ℕ → ℝ → ℝ≥0} {N : ℕ} {Q : (σ ⊕ σ) × Fin N → ℕ} [∀ k, NeZero (Q k)]
    (J : ∀ k : (σ ⊕ σ) × Fin N, w.AuxNs3805 sc (Q k) (Sum.elim p₂ p₁ k.1)) (i : Fin N) :
    ∀ s : σ ⊕ σ, w.AuxNs3805 sc (Q (s.swap, i)) (Sum.elim p₁ p₂ s)
  | Sum.inl α => J (Sum.inr α, i)
  | Sum.inr α => J (Sum.inl α, i)

theorem log_sqrt_lem_3 {S S₁ h_step_27043 : ℝ} (hr : AuxStruct74 S S₁ h_step_27043) {y : AuxStruct302 w ((Box fun _ : σ => q) × (Box fun _ : σ => q₂))}
    {R D o ν : ℝ} {N : ℕ} (hR : R ≤ S₁) (hN₁ : (N : ℝ) ≤ S₁) (hD : N * D ≤ S / 10 ^ 9) (h : AuxNs243 y R D o)
    (hν : aux_sym_1607 y ≤ ν) (hN : R ^ 2 ≤ N) (h1 : 1 ≤ ν + o) :
    AuxNs243 (auxDef_7160 N y) (10 * Real.sqrt N * (ν + o + 1) * Real.log S₁) (N * D + S₁ ^ 5 * Real.log S)
      (Real.sqrt N * o + 1 / S₁) :=
  aux_lem_9576 _ (log_sqrt_lem_5 hr hR hN₁ hD h hν hN h1)

theorem aux_lem_12886 {y : AuxStruct302 w ((Box fun _ : σ => q) × (Box fun _ : σ => q₂))} {S Λ e : ℝ} (N : ℕ)
    (h : AuxNs462 y S Λ e) : AuxNs462 (auxDef_7160 N y) S (N * Λ) (N * e) := by
  exact aux_lem_29905 _ (aux_sym_10207.AuxNs200.AuxNs1923.aux_lem_9926 fun _ => h)

theorem sqrt_of_zmod_lem {y : AuxStruct302 w ((Box fun _ : σ => q) × (Box fun _ : σ => q₂))} (F₁ : σ → AuxStruct302 w (ZMod q))
    (F₂ : σ → AuxStruct302 w (ZMod q₂)) {e : ℝ} (N : ℕ) (h : aux_sym_7087 y (AuxStruct302.box (AuxStruct302.aux_decl_151 F₁) (AuxStruct302.aux_decl_151 F₂)) e) :
    aux_sym_7087 (auxDef_7160 N y) (AuxStruct302.aux_decl_151 (zmodDef_101 F₁ F₂ N)) (Real.sqrt N * e) := by
  intro X hX
  have h2 := aux_sym_7087.aux_sym_254 (AuxNs207.aux_lem_18682 (zmodDef_203 σ q q₂ N)) (sqrt_lem_5 fun _ : Fin N => h) X hX
  have key : (aux_sym_254 (zmodDef_203 σ q q₂ N) (AuxNs207.aux_lem_18682 _)
      (AuxStruct302.aux_decl_151 fun _ : Fin N => AuxStruct302.box (AuxStruct302.aux_decl_151 F₁) (AuxStruct302.aux_decl_151 F₂))).Y X = (AuxStruct302.aux_decl_151 (zmodDef_101 F₁ F₂ N)).Y X := by
    rw [aux_eq_lem_8648 (zmodDef_101 F₁ F₂ N) X hX]
    show aux_sym_4518 Finset.univ (fun i => (AuxStruct302.box (AuxStruct302.aux_decl_151 F₁) (AuxStruct302.aux_decl_151 F₂)).Y fun o => zmodDef_203 σ q q₂ N (X o) i) =
      aux_sym_4518 Finset.univ (fun i => (AuxStruct302.aux_decl_151 fun s : σ ⊕ σ => zmodDef_101 F₁ F₂ N (s.swap, i)).Y
        fun o s => X o (s.swap, i))
    congr 1
    funext i
    have aux_sym_5944 : AuxNs2909 fun o => zmodDef_282 σ q q₂ N (X o) i :=
      ((aux_iff_lem_1763 (E := fun i o => zmodDef_282 σ q q₂ N (X o) i)).mp
        (AuxNs207.aux_lem_24513 (AuxNs207.aux_lem_18682 (zmodDef_282 σ q q₂ N)) X hX)).1 i
    have e0 := aux_sym_10207.AuxNs3428.zmod_lem_83 (q := fun _ : σ => q) (q' := fun _ : σ => q₂) F₁ F₂ _ aux_sym_5944
    calc (AuxStruct302.box (AuxStruct302.aux_decl_151 F₁) (AuxStruct302.aux_decl_151 F₂)).Y (fun o => zmodDef_203 σ q q₂ N (X o) i)
        = (AuxStruct302.aux_decl_151 fun s => Sum.rec (motive := fun s => AuxStruct302 w (ZMod (Sum.elim (fun _ : σ => q)
            (fun _ : σ => q₂) s))) F₁ F₂ s).Y (fun o => zmodDef_282 σ q q₂ N (X o) i) := dist_le_zero.mp e0
      _ = _ := by
        show aux_sym_4518 Finset.univ _ = aux_sym_4518 Finset.univ _
        congr 1
        funext s
        cases s <;> rfl
  rw [← key]
  exact h2

theorem of_zmod_nnreal_lem_21 {sc : AuxStruct286} {y : AuxStruct302 w ((Box fun _ : σ => q) × (Box fun _ : σ => q₂))}
    {p₁ p₂ : σ → ℕ → ℝ → ℝ≥0} {lo U δ : ℝ} (N : ℕ)
    (h : aux_sym_7357.AuxNs6750 sc (Sum.elim p₁ p₂)
      (aux_sym_254 (Equiv.sumPiEquivProdPi fun s : σ ⊕ σ => ZMod (Sum.elim (fun _ : σ => q) (fun _ : σ => q₂) s))
        (aux_sym_1256.aux_lem_18682 _) y) lo U δ) :
    aux_sym_7357.AuxNs6750 sc (fun k : (σ ⊕ σ) × Fin N => Sum.elim p₂ p₁ k.1) (auxDef_7160 N y) lo U δ := by
  intro Q _ hQq hlo J
  have hi := fun i : Fin N => h (fun s => Q (s.swap, i)) (fun s => by
      cases s with
      | inl α => exact hQq (Sum.inr α, i)
      | inr α => exact hQq (Sum.inl α, i))
    (fun s => hlo _) (nnrealDef_159 J i)
  have h2 := sqrt_lem_2 (Nat.cast_nonneg _) hi
  have h3 := aux_lem_28672 h2 (AuxNs207.aux_lem_18682 (zmodDef_282 σ q q₂ N))
  have h4 := aux_lem_17874 h3 (auxDef_665 (Γ := fun k => ZMod (Q k)))
  have aux_sym_9871 : (fun i : Fin N => AuxStruct302.aux_decl_151 fun s : σ ⊕ σ => (J (s.swap, i)).toAuxStruct96.toAuxStruct302) =
      fun i => AuxStruct302.aux_decl_151 fun s => (nnrealDef_159 J i s).toAuxStruct96.toAuxStruct302 := by
    funext i
    exact congrArg AuxStruct302.aux_decl_151 (funext fun s => by cases s <;> rfl)
  have h5 := aux_lem_21792 (aux_sym_444 := AuxStruct302.aux_decl_151 fun k => (J k).toAuxStruct96.toAuxStruct302) (y' := auxDef_7160 N y) h4
    (fun A hA => by
      rw [aux_eq_lem_8648 _ A hA]
      exact congrArg (fun G : ∀ i : Fin N, AuxStruct302 w (∀ s : σ ⊕ σ, ZMod (Q (s.swap, i))) =>
        (AuxStruct302.aux_decl_151 G).Y fun o i s => A o (s.swap, i)) aux_sym_9871)
    (fun _ _ => rfl)
  have hcard : ((Fintype.card ((σ ⊕ σ) × Fin N) : ℕ) : ℝ) = (Fintype.card (σ ⊕ σ) : ℝ) * N := by
    rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  rw [hcard]
  refine aux_lem_24109 h5 fun a x => ?_
  funext k
  rcases k with ⟨α | α, i⟩ <;> rfl

theorem sqrt_card_of_nnreal_lem {sc : AuxStruct286} {h η : ℝ} {q₃ : ℕ} [NeZero q₃] {b : σ → aux_sym_2427} {c : ℝ≥0} {δ₁ : ℝ}
    {y : AuxStruct302 w ((Box fun _ : σ => q) × (Box fun _ : σ => q₂))}
    (hU : ∀ ζ : ∀ α, ZmodDistLogStruct2 w sc q₃ ((b α).aux_sym_3831 h η), (∀ α, aux_sym_7357.ZmodNnrealStruct (ζ α)) →
      Le auxDef_7392 y (AuxStruct302.smul c (AuxStruct302.aux_decl_151 fun α => (ζ α).toAuxStruct302)) (δ₁ * Real.sqrt (Fintype.card σ))) (N : ℕ) :
    ∀ ζ : ∀ k : σ × Fin N, ZmodDistLogStruct2 w sc q₃ ((b k.1).aux_sym_3831 h η), (∀ k, aux_sym_7357.ZmodNnrealStruct (ζ k)) →
      Le (auxDef_8762 (auxDef_4307 (σ₀ := σ) (aux_decl_548 σ q₃ N))) (auxDef_7160 N y) (AuxStruct302.smul c (AuxStruct302.aux_decl_151 fun k => (ζ k).toAuxStruct302))
        (δ₁ * Real.sqrt (Fintype.card (σ × Fin N))) := by
  intro ζ hG
  have hi := fun i : Fin N => hU (fun α => ζ (α, i)) fun α => hG (α, i)
  have h2 := sqrt_lem_2 (Nat.cast_nonneg _) hi
  have h3 := aux_lem_28672 h2 (AuxNs207.aux_lem_18682 (auxDef_2277 σ q₃ N))
  have h4 := aux_lem_17874 h3 (zmodDef_203 σ q q₂ N)
  have h5 := aux_lem_21792 (aux_sym_444 := auxDef_7160 N y) (y' := AuxStruct302.smul c (AuxStruct302.aux_decl_151 fun k => (ζ k).toAuxStruct302)) h4
    (fun _ _ => rfl)
    (fun D hD => by
      show c • (AuxStruct302.aux_decl_151 fun k => (ζ k).toAuxStruct302).Y D =
        aux_sym_4518 Finset.univ fun i => c • (AuxStruct302.aux_decl_151 fun α => (ζ (α, i)).toAuxStruct302).Y fun o => auxDef_2277 σ q₃ N (D o) i
      rw [aux_eq_lem_8504 _ D hD]
      show c • aux_sym_4518 Finset.univ (fun i => (AuxStruct302.aux_decl_151 fun α => (ζ (α, i)).toAuxStruct302).Y fun o α => D o (α, i)) = _
      rw [aux_sym_4249.aux_sym_1256.aux_sym_4366.aux_sym_670]
      rfl)
  have hcard : ((Fintype.card (σ × Fin N) : ℕ) : ℝ) = (Fintype.card σ : ℝ) * N := by
    rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  rw [hcard]
  refine aux_lem_24109 h5 fun a x => ?_
  funext k
  rcases k with ⟨α | α, i⟩
  · exact congrArg (fun t => a (Sum.inl α, i) + t)
      (Int.cast_natCast (R := ZMod (aux_sym_5301 σ q q₂ (Sum.inl α, i).1)) (x (α, i)).val).symm
  · exact (add_zero (a (Sum.inr α, i))).symm.trans
      (congrArg (fun t => a (Sum.inr α, i) + t) (Int.cast_zero (R := ZMod (aux_sym_5301 σ q q₂ (Sum.inr α, i).1))).symm)

end aux_sym_10207.AuxNs259.AuxNs819

