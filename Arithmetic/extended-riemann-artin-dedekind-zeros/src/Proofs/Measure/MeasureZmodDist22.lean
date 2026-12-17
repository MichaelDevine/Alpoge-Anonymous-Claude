module
public import Proofs.Measure.MeasureNnrealFinset5
import Proofs.Finset.NnrealFinsetCardEq5

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs3752

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs124 aux_sym_10207.AuxNs124.AuxNs4137

variable {w : aux_sym_9833.AuxNs1686}

section Blocks

variable {Pl h_step_43816 σ : Type}

def aux_sym_7739 (e : aux_sym_6449 Pl h_step_43816 σ) (α : σ) : Pl ⊕ h_step_43816 :=
  match e.symm α with
  | .inl (π, _) => .inl π
  | .inr i => .inr i

theorem aux_eq_lem_3431 (e : aux_sym_6449 Pl h_step_43816 σ) (π : Pl) (i : Fin 2) : aux_sym_7739 e (e (.inl (π, i))) = .inl π := by
  simp [aux_sym_7739]

theorem aux_eq_lem_8846 (e : aux_sym_6449 Pl h_step_43816 σ) (j : h_step_43816) : aux_sym_7739 e (e (.inr j)) = .inr j := by
  simp [aux_sym_7739]

theorem aux_iff_lem_1185 (e : aux_sym_6449 Pl h_step_43816 σ) (α : σ) (π : Pl) :
    aux_sym_7739 e α = .inl π ↔ α = e.up π ∨ α = e.lo π := by
  obtain ⟨x, rfl⟩ := e.surjective α
  rcases x with ⟨π', i⟩ | j
  · rw [aux_eq_lem_3431]
    simp only [Sum.inl.injEq, aux_sym_6449.up, aux_sym_6449.lo, e.injective.eq_iff, Prod.mk.injEq]
    fin_cases i <;> simp
  · rw [aux_eq_lem_8846]
    simp [aux_sym_6449.up, aux_sym_6449.lo, e.injective.eq_iff]

theorem aux_iff_lem_785 (e : aux_sym_6449 Pl h_step_43816 σ) (α : σ) (j : h_step_43816) : aux_sym_7739 e α = .inr j ↔ α = e (.inr j) := by
  obtain ⟨x, rfl⟩ := e.surjective α
  rcases x with ⟨π', i⟩ | j'
  · rw [aux_eq_lem_3431]
    simp [e.injective.eq_iff]
  · rw [aux_eq_lem_8846]
    simp [e.injective.eq_iff]

theorem aux_ne_lem_118 (e : aux_sym_6449 Pl h_step_43816 σ) (π : Pl) : e.up π ≠ e.lo π := by
  intro h
  have := e.injective h
  simp at this

theorem aux_lem_27214 (e : aux_sym_6449 Pl h_step_43816 σ) (π : Pl) : ¬ e.auxDef_12998 (e.lo π) := by
  rintro ⟨π', h⟩
  have := e.injective h
  simp at this

theorem aux_lem_20190 (e : aux_sym_6449 Pl h_step_43816 σ) (j : h_step_43816) : ¬ e.auxDef_12998 (e (.inr j)) := by
  rintro ⟨π', h⟩
  have := e.injective h
  simp at this

theorem aux_eq_lem_9970 (e : aux_sym_6449 Pl h_step_43816 σ) {Q : σ → ℕ} (u : ℤ) (X X' : Box Q) (α : σ)
    (h : ∀ β, aux_sym_7739 e β = aux_sym_7739 e α → X β = X' β) : e.aux_sym_4519 u X α = e.aux_sym_4519 u X' α := by
  by_cases aux_sym_10764 : e.auxDef_12998 α
  · obtain ⟨π, rfl⟩ := aux_sym_10764
    have hlo : aux_sym_7739 e (e.lo π) = aux_sym_7739 e (e.up π) := by
      rw [aux_sym_6449.up, aux_sym_6449.lo, aux_eq_lem_3431, aux_eq_lem_3431]
    rw [e.zmod_eq_lem_116, e.zmod_eq_lem_116, h (e.up π) rfl, h (e.lo π) hlo]
  · rw [e.aux_eq_lem_869 u X α aux_sym_10764, e.aux_eq_lem_869 u X' α aux_sym_10764]
    exact h α rfl

end Blocks

section finsetSumDef_52

variable {Pl h_step_43816 σ : Type}

def zmodDef_19 (e : aux_sym_6449 Pl h_step_43816 σ) (Q : σ → ℕ) : Pl ⊕ h_step_43816 → Type
  | .inl π => Box fun i : Fin 2 => Q (auxDef_1851 e π i)
  | .inr j => ZMod (Q (e (.inr j)))

instance h_step_30496 (e : aux_sym_6449 Pl h_step_43816 σ) (Q : σ → ℕ) [∀ α, NeZero (Q α)] :
    ∀ x, Fintype (zmodDef_19 e Q x)
  | .inl π => (inferInstance : Fintype (Box fun i : Fin 2 => Q (auxDef_1851 e π i)))
  | .inr j => (inferInstance : Fintype (ZMod (Q (e (.inr j)))))

def aux_sym_2044 (e : aux_sym_6449 Pl h_step_43816 σ) (Q : σ → ℕ) (X : Box Q) : ∀ x, zmodDef_19 e Q x
  | .inl π => fun i => X (auxDef_1851 e π i)
  | .inr j => X (e (.inr j))

def unblock (e : aux_sym_6449 Pl h_step_43816 σ) (Q : σ → ℕ) (Y : ∀ x, zmodDef_19 e Q x) :
    ∀ y : (Pl × Fin 2) ⊕ h_step_43816, ZMod (Q (e y))
  | .inl (π, i) => Y (.inl π) i
  | .inr j => Y (.inr j)

def zmodDef_157 (e : aux_sym_6449 Pl h_step_43816 σ) (Q : σ → ℕ) : Box Q ≃ ∀ x, zmodDef_19 e Q x where
  toFun := aux_sym_2044 e Q
  invFun Y := Equiv.piCongrLeft (fun α => ZMod (Q α)) e (unblock e Q Y)
  left_inv X := by
    funext α
    obtain ⟨y, rfl⟩ := e.surjective α
    show (Equiv.piCongrLeft (fun α => ZMod (Q α)) e (unblock e Q (aux_sym_2044 e Q X))) (e y) = X (e y)
    rw [Equiv.piCongrLeft_apply_apply]
    rcases y with ⟨π, i⟩ | j <;> rfl
  right_inv Y := by
    funext x
    rcases x with π | j
    · funext i
      show (Equiv.piCongrLeft (fun α => ZMod (Q α)) e (unblock e Q Y)) (e (.inl (π, i))) = _
      rw [Equiv.piCongrLeft_apply_apply]
      rfl
    · show (Equiv.piCongrLeft (fun α => ZMod (Q α)) e (unblock e Q Y)) (e (.inr j)) = _
      rw [Equiv.piCongrLeft_apply_apply]
      rfl

theorem aux_lem_9781 (e : aux_sym_6449 Pl h_step_43816 σ) {Q : σ → ℕ} [∀ α, NeZero (Q α)] [Fintype σ] [DecidableEq σ]
    [Fintype Pl] [Fintype h_step_43816] [DecidableEq Pl] [DecidableEq h_step_43816] {X : aux_sym_1797 → Box Q} (hX : AuxNs2909 X) : AuxNs2909 fun o => aux_sym_2044 e Q (X o) :=
  AuxNs207.aux_lem_24513 (AuxNs207.aux_lem_18682 (zmodDef_157 e Q)) X hX

def zmodDef_33 (e : aux_sym_6449 Pl h_step_43816 σ) {Q : σ → ℕ} [∀ α, NeZero (Q α)] (J : ∀ α, AuxStruct302 w (ZMod (Q α))) (u : ℤ) :
    ∀ x, AuxStruct302 w (zmodDef_19 e Q x)
  | .inl π => zmodDef_145 auxDef_8470 (fun i => J (auxDef_1851 e π i)) u
  | .inr j => J (e (.inr j))

end finsetSumDef_52

section h_step_22270

variable {Pl h_step_43816 σ : Type} [Fintype Pl] [Fintype h_step_43816] [DecidableEq Pl] [DecidableEq h_step_43816] [Fintype σ]
  [DecidableEq σ]

theorem eq_of_zmod_lem_268 (e : aux_sym_6449 Pl h_step_43816 σ) {Q : σ → ℕ} [∀ α, NeZero (Q α)] (J : ∀ α, AuxStruct302 w (ZMod (Q α))) (u : ℤ)
    (X : aux_sym_1797 → Box Q) (hX : AuxNs2909 X) :
    (zmodDef_145 e J u).Y X = (AuxStruct302.aux_decl_151 (zmodDef_33 e J u)).Y (fun o => aux_sym_2044 e Q (X o)) := by
  set p : σ → w.A.M.F := fun α => (J α).Y (fun o => e.aux_sym_4519 u (X o) α) with hp
  have hU : ∀ α, AuxNs2909 (fun o => e.aux_sym_4519 u (X o) α) := fun α =>
    (aux_iff_lem_1763.mp (AuxNs207.aux_lem_24513 (e.aux_lem_9120 u) X hX)).1 α
  have hL : (zmodDef_145 e J u).Y X = aux_sym_5526 (Finset.univ : Finset σ).toList p := rfl
  have hR : (AuxStruct302.aux_decl_151 (zmodDef_33 e J u)).Y (fun o => aux_sym_2044 e Q (X o)) =
      aux_sym_5526 (Finset.univ : Finset (Pl ⊕ h_step_43816)).toList
        (fun k => (zmodDef_33 e J u k).Y (fun o => aux_sym_2044 e Q (X o) k)) := rfl
  have hind : ∀ k, Indep (fun o (β : {β // aux_sym_7739 e β = k}) => X o β) (fun o (β : {β // ¬ aux_sym_7739 e β = k}) => X o β) :=
    fun k => AuxNs2909.aux_lem_150 (AuxNs207.aux_lem_24513
      (AuxNs207.aux_lem_18682 (Equiv.piEquivPiSubtypeProd (fun β => aux_sym_7739 e β = k) fun α => ZMod (Q α))) X hX)
  have hm : ∀ α, (p α).aux_sym_181 = 0 := fun α => (J α).mean _ (hU α)
  have aux_sym_7472 : ∀ k α, aux_sym_7739 e α = k → aux_sym_34 (fun o (β : {β // aux_sym_7739 e β = k}) => X o β) (p α) := fun k α hk =>
    aux_sym_34.mono ((J α).fix _ (hU α)) fun ω ω' h =>
      aux_eq_lem_9970 e u (X ω) (X ω') α fun β hβ => congrFun h ⟨β, hβ.trans hk⟩
  have hout : ∀ k α, aux_sym_7739 e α ≠ k → aux_sym_34 (fun o (β : {β // ¬ aux_sym_7739 e β = k}) => X o β) (p α) := fun k α hk =>
    aux_sym_34.mono ((J α).fix _ (hU α)) fun ω ω' h =>
      aux_eq_lem_9970 e u (X ω) (X ω') α fun β hβ => congrFun h ⟨β, by rw [hβ]; exact hk⟩
  rw [hL, hR, list_eq_lem_7 p (aux_sym_7739 e) _ _ hind hm aux_sym_7472 hout _ (Finset.nodup_toList _) _
    (fun i _ => Finset.mem_toList.mpr (Finset.mem_univ _))]
  apply eq_of_list_lem_57
  intro k _
  have hnd : ((Finset.univ : Finset σ).toList.filter fun i => decide (aux_sym_7739 e i = k)).Nodup :=
    (Finset.nodup_toList _).filter _
  rcases k with π | j
  · rw [eq_of_list_lem_112 hnd (aux_ne_lem_118 e π) (fun i => by simp [aux_iff_lem_1185]) p]
    show _ = aux_sym_4518 Finset.univ (fun i : Fin 2 => (J (auxDef_1851 e π i)).Y
      (fun o => auxDef_8470.aux_sym_4519 u (fun i => X o (auxDef_1851 e π i)) i))
    rw [finset_eq_lem_70]
    congr 1
    · show (J (e.up π)).Y _ = (J (e.up π)).Y _
      congr 1
      funext o
      have h1 := auxDef_8470.zmod_eq_lem_116 u (fun i => X o (auxDef_1851 e π i)) ()
      rw [e.zmod_eq_lem_116]
      exact h1.symm
    · show (J (e.lo π)).Y _ = (J (e.lo π)).Y _
      congr 1
      funext o
      have h1 := auxDef_8470.aux_eq_lem_869 u (fun i => X o (auxDef_1851 e π i)) 1 (by
        rintro ⟨x, h⟩
        cases x
        have h0 : (auxDef_8470.up () : Fin 2) = 0 := rfl
        rw [h0] at h
        exact absurd h (by decide))
      rw [e.aux_eq_lem_869 u (X o) _ (aux_lem_27214 e π)]
      exact h1.symm
  · rw [eq_of_list_lem_16 hnd (a := e (.inr j)) (fun i => by simp [aux_iff_lem_785]) p]
    show (J (e (.inr j))).Y _ = (J (e (.inr j))).Y _
    congr 1
    funext o
    exact e.aux_eq_lem_869 u (X o) _ (aux_lem_20190 e j)

theorem of_zmod_nnreal_lem_22 (e : aux_sym_6449 Pl h_step_43816 σ) {Q : σ → ℕ} [∀ α, NeZero (Q α)] (J : ∀ α, AuxStruct302 w (ZMod (Q α)))
    {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν) (pt : ℤ × ℤ) (t : ℝ≥0) (R : ℕ) (X : aux_sym_1797 → Box Q)
    (hX : AuxNs2909 X) :
    (AuxNs207.aux_sym_5632 hν pt t R fun v => zmodDef_145 e J (ν v)).Y X =
      (AuxNs207.aux_sym_5632 hν pt t R fun v => AuxStruct302.aux_decl_151 (zmodDef_33 e J (ν v))).Y (fun o => aux_sym_2044 e Q (X o)) := by
  show AuxNs207.nnrealDef_80 hν pt t R _ X = AuxNs207.nnrealDef_80 hν pt t R _ _
  unfold AuxNs207.nnrealDef_80 AuxNs207.nnrealDef_29
  simp only [eq_of_zmod_lem_268 e J _ X hX]

end h_step_22270

section Range

theorem aux_lem_32340 {L : Type} [aux_sym_7861 L] {x : aux_sym_6440 L} {R R'' : ℝ} (hx : aux_sym_740 x R) (hR : R ≤ R'') :
    aux_sym_740 x R'' := by
  refine ⟨eq_top_iff.mpr ?_, fun a ha => hx.2 a (by linarith)⟩
  rw [← hx.1]
  exact x.anti (by linarith)

theorem aux_lem_14612 {L : Type} [aux_sym_7861 L] {x y : aux_sym_6440 L} {R R' : ℝ} (hx : aux_sym_740 x R) (hy : aux_sym_740 y R') :
    aux_sym_740 (x ⊞₂ y) (R + R') := by
  refine ⟨?_, ?_⟩
  · rw [aux_sym_6440.aux_lem_27740]
    refine eq_top_iff.mpr (le_iInf₂ fun c' hc' => ?_)
    refine le_trans ?_ (le_iSup _ (-R))
    rw [hx.1, top_inf_eq]
    have hc : c' - -R ≤ -R' := by
      simp only [Set.mem_Iio] at hc'
      linarith
    have h1 : y.step (-R') ≤ y.step (c' - -R) := y.anti hc
    rw [hy.1] at h1
    exact h1
  · intro a ha
    rw [aux_sym_6440.aux_lem_27740]
    refine eq_bot_iff.mpr ((iInf₂_le ((R + R' + a) / 2) (by simp only [Set.mem_Iio]; linarith)).trans ?_)
    refine iSup_le fun b => ?_
    by_cases hb : R < b
    · rw [hx.2 b hb, bot_inf_eq]
    · rw [not_lt] at hb
      rw [hy.2 _ (by linarith), inf_bot_eq]

end Range

section AuxNs1832

theorem of_nnreal_lem_222 {sc : AuxStruct286} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.AuxNs3805 sc q a) {ρ : ℝ}
    (hρ : sc.G ≤ ρ) : AuxNs207.AuxNs5581 J.toAuxStruct96.toAuxStruct302 ρ (2 * sc.e) := by
  intro Y hY
  obtain ⟨y, hy, hd⟩ := J.toAuxStruct96.approx Y hY
  exact ⟨y, aux_lem_32340 hy.range hρ, hd.trans (by linarith [sc.aux_sym_1729])⟩

theorem of_nnreal_lem_83 {sc : AuxStruct286} {Q : Fin 2 → ℕ} [∀ i, NeZero (Q i)] {a : Fin 2 → ℕ → ℝ → ℝ≥0}
    (J : ∀ i, w.AuxNs3805 sc (Q i) (a i)) (u : ℤ) {ρ : ℝ} (hρ : 2 * sc.G ≤ ρ) :
    AuxNs207.AuxNs5581 (zmodDef_145 auxDef_8470 (fun i => (J i).toAuxStruct96.toAuxStruct302) u) ρ (2 * sc.e) := by
  intro Y hY
  have hU : ∀ i, AuxNs2909 (fun o => auxDef_8470.aux_sym_4519 u (Y o) i) := fun i =>
    (aux_iff_lem_1763.mp (AuxNs207.aux_lem_24513 (auxDef_8470.aux_lem_9120 u) Y hY)).1 i
  choose y hy hd using fun i => (J i).toAuxStruct96.approx _ (hU i)
  refine ⟨aux_sym_4518 Finset.univ y, ?_, ?_⟩
  · rw [finset_eq_lem_70]
    exact aux_lem_32340 (aux_lem_14612 (hy 0).range (hy 1).range) (by linarith)
  · show dist (aux_sym_4518 Finset.univ y)
      (aux_sym_4518 Finset.univ fun i => (J i).toAuxStruct96.Y fun o => auxDef_8470.aux_sym_4519 u (Y o) i) ≤ _
    refine (dist_sum_le_of_finset_lem_2 _ _ _).trans ?_
    rw [Fin.sum_univ_two]
    linarith [hd 0, hd 1]

end AuxNs1832

theorem aux_le_lem_4111 (T : ℝ) (hT : 100 ≤ T) {c₁ c : ℕ} (hc : c₁ + 4 ≤ c) : 12 * T * (T ^ c)⁻¹ ≤ (T ^ c₁)⁻¹ := by
  have aux_sym_4786 : 0 < T := by linarith
  have aux_sym_5406 : T ^ (c₁ + 4) ≤ T ^ c := pow_le_pow_right₀ (by linarith) hc
  have aux_sym_10464 : 100 * T ≤ T ^ 2 := by nlinarith
  have aux_sym_2708 : T ^ 2 ≤ T ^ 4 := by
    rw [show T ^ 4 = T ^ 2 * T ^ 2 by ring]
    nlinarith
  have h12 : 12 * T ≤ T ^ 4 := by linarith
  have aux_sym_8200 : T ^ c₁ * (12 * T) ≤ T ^ c := by
    calc T ^ c₁ * (12 * T) ≤ T ^ c₁ * T ^ 4 := by gcongr
      _ = T ^ (c₁ + 4) := by ring
      _ ≤ T ^ c := aux_sym_5406
  rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity)]
  linarith

end aux_sym_10207.AuxNs3752
