module

public import Proofs.Measure.MeasureZmodLog4
public import Proofs.Measure.MeasureMatrixDet16
public import Proofs.Measure.MeasureDistSqrt2
public import Proofs.Measure.MeasureFilterDistLe15
public import Proofs.Measure.MeasurePrimeFilterLe12
public import Proofs.Measure.MeasureFilterDist32
public import Proofs.Measure.MeasureFilterDistEqZero3
public import Proofs.Metric.DistNnrealFinset19
public import Proofs.Measure.MeasurableMeasureIntegrable95
public import Proofs.Measure.MeasureNnrealFinsetEq2
public import Proofs.Metric.DistNnrealFinset16

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.aux_sym_7357

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207

variable {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {σ σ₁ σ₀ : Type} [Fintype σ] [DecidableEq σ] [Fintype σ₁]
  [DecidableEq σ₁] [Fintype σ₀] [DecidableEq σ₀] {q : σ → ℕ} [∀ α, NeZero (q α)]


private theorem aux_lem_33016 {Γ Δ Φ : Type} [Fintype Γ] [Fintype Δ] [Fintype Φ] (E : Γ ≃ Δ × Φ) :
    AuxNs234 fun a => (E a).1 := by
  intro c
  have h1 : Nat.card {a // (E a).1 = c} = Nat.card {b : Δ × Φ // b.1 = c} :=
    Nat.card_congr (E.subtypeEquiv fun _ => Iff.rfl)
  have h2 : Nat.card {b : Δ × Φ // b.1 = c} = Fintype.card Φ := by
    rw [Nat.card_congr (⟨fun b => b.1.2, fun f => ⟨(c, f), rfl⟩, fun b => by
      obtain ⟨⟨aux_sym_8407, aux_sym_6691⟩, hb⟩ := b
      simp only at hb
      subst hb
      rfl, fun _ => rfl⟩ : {b : Δ × Φ // b.1 = c} ≃ Φ)]
    exact Nat.card_eq_fintype_card
  rw [h1, h2, Fintype.card_congr E, Fintype.card_prod, mul_comm]

private theorem aux_lem_23719 {Γ Δ Φ : Type} [Fintype Γ] [Fintype Δ] [Fintype Φ] (E : Γ ≃ Δ × Φ) :
    AuxNs234 fun a => (E a).2 :=
  aux_lem_33016 (E.trans (Equiv.prodComm Δ Φ))

private theorem aux_bijective_lem_11 {τ : Type} {Q q : τ → ℕ} (d : ∀ i, ZMod (q i)) :
    Function.Bijective fun a : (∀ i, ZMod (Q i)) => zmodDef_292 a d := by
  refine ⟨fun a b hab => funext fun i => ?_, fun b => ⟨fun i => b i - ((d i).val : ZMod (Q i)), ?_⟩⟩
  · have := congrFun hab i
    simpa [zmodDef_292] using this
  · funext i
    simp [zmodDef_292]

private theorem finset_lem_6 {σ σ₁ σ₀ : Type} [Fintype σ] [DecidableEq σ] [Fintype σ₁]
    [DecidableEq σ₁] [Fintype σ₀] [DecidableEq σ₀] (e : σ ≃ σ₁ ⊕ σ₀) {Γ : σ → Type} [∀ α, Fintype (Γ α)]
    (A : aux_sym_1797 → ∀ α, Γ α) (hA : AuxNs2909 A) (u : σ → w.A.M.F)
    (hu : ∀ α, aux_sym_34 (fun o => A o α) (u α) ∧ (u α).aux_sym_181 = 0) :
    aux_sym_4518 Finset.univ u =
      aux_sym_4518 Finset.univ (fun i => u (e.symm (Sum.inl i))) ⊞₂ aux_sym_4518 Finset.univ (fun j => u (e.symm (Sum.inr j))) := by
  obtain ⟨𝒦, h_step_11735, hmem, -⟩ := aux_mem_lem_1470 (W := w.A.toAuxStruct53)
    ((aux_iff_lem_1763 (E := fun α o => A o α)).1 hA).2 (x := u) (fun α => ⟨aux_lem_17726 (hu α).2, (hu α).1⟩)
  rw [h_step_11735.finset_eq_lem_158 e.symm.toEmbedding hmem (fun a ha => absurd ⟨e a, by simp⟩ ha)]
  exact finset_eq_lem_92 h_step_11735 (u := u ∘ e.symm) (fun s => hmem _)

private theorem of_zmod_nnreal_lem_86 {τ : Type} [Fintype τ] [DecidableEq τ]
    {a : τ → ℕ → ℝ → ℝ≥0} {q₁ : τ → ℕ} [∀ i, NeZero (q₁ i)] {Q Q' : τ → ℕ} [∀ i, NeZero (Q i)] [∀ i, NeZero (Q' i)]
    (hQ : Q' = Q) (J' : ∀ i, w.AuxNs3805 sc (Q' i) (a i)) (J : ∀ i, w.AuxNs3805 sc (Q i) (a i))
    (aux_sym_5952 : ∀ i, HEq (J' i) (J i)) (y : AuxStruct302 w (∀ i, ZMod (q₁ i))) {ε : ℝ}
    (h : Le zmodDef_292 (AuxStruct302.aux_decl_151 fun i => (J' i).toAuxStruct96.toAuxStruct302) y ε) :
    Le zmodDef_292 (AuxStruct302.aux_decl_151 fun i => (J i).toAuxStruct96.toAuxStruct302) y ε := by
  subst hQ
  have h_step_16957 : J' = J := funext fun i => eq_of_heq (aux_sym_5952 i)
  subst h_step_16957
  exact h

private theorem le_of_zmod_nnreal_lem_37 {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.AuxNs3805 sc q a)
    (ha : ∀ m μ, a m μ = 0) {X : aux_sym_1797 → ZMod q} (hX : AuxNs2909 X) : aux_sym_2804 (J.Y X) ≤ sc.e := by
  obtain ⟨P, h_step_32314, hP⟩ := AuxNs26.AuxNs6603.exists sc.ω (J.names X hX) sc.aux_lt_lem_115
  obtain ⟨E, hE⟩ := J.zmod_exists_of_nnreal_lem_2 w hX P h_step_32314
  have hd := hP E (AuxNs2068.mono hE (by linarith [sc.aux_sym_3445]))
  have h7 := sc.ω.aux_sym_9979 P h_step_32314
  have hlo : sc.lo ≤ (P : ℝ) := (sc.aux_sym_7862 P h_step_32314).1
  have hc : aux_sym_2804 (w.aux_decl_194 P sc.n a E) ^ 2 = integralNnrealFinsetDef sc.n a a := by
    rw [← aux_sym_2604, w.of_nnreal_lem_367 P h7 J.aux_sym_3831 J.aux_sym_3831 (AuxNs2068.aux_sym_4795 hE), eq_of_prime_nnreal_lem_5 w.aux_sym_545 hlo J.supp J.supp]
  have h0 : integralNnrealFinsetDef sc.n a a = 0 := by
    have : a = fun _ _ => 0 := funext fun m => funext fun μ => ha m μ
    subst this
    simp [integralNnrealFinsetDef]
  have hc0 : aux_sym_2804 (w.aux_decl_194 P sc.n a E) = 0 := by
    rw [h0] at hc
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hc
  have hxc : |aux_sym_2804 (J.Y X) - aux_sym_2804 (w.aux_decl_194 P sc.n a E)| ≤ sc.e := by
    rw [← aux_sym_4249.aux_sym_279.aux_eq_lem_7953 P (J.Y X)]
    exact (abs_dist_sub_le _ _ 0).trans hd
  rw [hc0, sub_zero] at hxc
  exact (le_abs_self _).trans hxc

private theorem dist_finset_eq_lem_3 {τ : Type} [Fintype τ] [DecidableEq τ] {Γ : τ → Type} [∀ j, Fintype (Γ j)]
    (A : aux_sym_1797 → ∀ j, Γ j) (hA : AuxNs2909 A) (u : τ → w.A.M.F)
    (hu : ∀ j, aux_sym_34 (fun o => A o j) (u j) ∧ (u j).aux_sym_181 = 0) :
    dist (aux_sym_4518 Finset.univ u) 0 = √(∑ j, aux_sym_2804 (u j) ^ 2) := by
  have hI := ((aux_iff_lem_1763 (E := fun j o => A o j)).1 hA).2
  have h0 : ∀ j, (0 : w.A.M.F) ∈ auxDef_11741 w.A (fun o => A o j) := fun j => (aux_lem_16178 w.A _).1
  have hd := (dist_finset_eq_lem_6 w.A hI (x := u) (x' := fun _ => 0) (fun j => ⟨(hu j).1, (hu j).2⟩) h0).1
  rw [aux_eq_zero_lem_1626 (fun _ _ => rfl)] at hd
  have hn : ∀ k, dist (u k) 0 = aux_sym_2804 (u k) := fun k => rfl
  simp only [hn] at hd
  rw [← hd, Real.sqrt_sq dist_nonneg]

def zmodDef_107 (e : σ ≃ σ₁ ⊕ σ₀) (q : σ → ℕ) :
    (∀ α, ZMod (q α)) ≃ (∀ i, ZMod (q (e.symm (Sum.inl i)))) × (∀ j, ZMod (q (e.symm (Sum.inr j)))) :=
  (Equiv.piCongrLeft (fun α => ZMod (q α)) e.symm).symm.trans
    (Equiv.sumPiEquivProdPi fun s => ZMod (q (e.symm s)))

theorem zmod_lem_128 (e : σ ≃ σ₁ ⊕ σ₀) :
    AuxNs234 fun X : (∀ α, ZMod (q α)) => (zmodDef_107 e q X).1 :=
  aux_lem_33016 (zmodDef_107 e q)

omit [Fintype σ] [DecidableEq σ] [Fintype σ₁] [DecidableEq σ₁] [Fintype σ₀] [DecidableEq σ₀] in
private theorem eq_of_zmod_lem_303 (e : σ ≃ σ₁ ⊕ σ₀) (q : σ → ℕ) (X : ∀ α, ZMod (q α)) (i : σ₁) :
    (zmodDef_107 e q X).1 i = X (e.symm (Sum.inl i)) := rfl

omit [Fintype σ] [DecidableEq σ] [Fintype σ₁] [DecidableEq σ₁] [Fintype σ₀] [DecidableEq σ₀] in
private theorem eq_of_zmod_lem_88 (e : σ ≃ σ₁ ⊕ σ₀) (q : σ → ℕ) (X : ∀ α, ZMod (q α)) (j : σ₀) :
    (zmodDef_107 e q X).2 j = X (e.symm (Sum.inr j)) := rfl

def zmodDef_52 (e : σ ≃ σ₁ ⊕ σ₀) (y : AuxStruct302 w (∀ i, ZMod (q (e.symm (Sum.inl i))))) : AuxStruct302 w (∀ α, ZMod (q α)) :=
  aux_sym_254 (fun X => (zmodDef_107 e q X).1) (zmod_lem_128 e) y

def zmodDef_248 (e : σ ≃ σ₁ ⊕ σ₀) (y : AuxStruct302 w (∀ α, ZMod (q α))) :
    AuxStruct302 w (∀ i, ZMod (q (e.symm (Sum.inl i)))) :=
  push (aux_sym_254 (zmodDef_107 e q).symm (aux_sym_1256.aux_lem_18682 _) y)

variable {p : σ → ℕ → ℝ → ℝ≥0} {lo U δ : ℝ}

theorem of_zmod_lem_221 (e : σ ≃ σ₁ ⊕ σ₀) (y : AuxStruct302 w (∀ i, ZMod (q (e.symm (Sum.inl i)))))
    (hp0 : ∀ j m μ, p (e.symm (Sum.inr j)) m μ = 0)
    (hδ : 0 ≤ δ) (h : AuxNs6750 sc (fun i => p (e.symm (Sum.inl i))) y lo U δ) :
    AuxNs6750 sc p (zmodDef_52 e y) lo U (δ + 300 * sc.e) := by
  intro Q _ hQ hQl J
  have h1 := h (fun i => Q (e.symm (Sum.inl i))) (fun i => hQ _) (fun i => hQl _)
    (fun i => J (e.symm (Sum.inl i)))
  refine ⟨fun d => aux_bijective_lem_11 d, fun A X h_step_34477 => ?_⟩
  let E : (∀ α, ZMod (Q α)) × (∀ α, ZMod (q α)) ≃ (∀ α, ZMod (Q α)) × (∀ α, ZMod (q α)) :=
    { toFun := fun pr => (zmodDef_292 pr.1 pr.2, pr.2)
      invFun := fun pr => (fun α => pr.1 α - ((pr.2 α).val : ZMod (Q α)), pr.2)
      left_inv := fun pr => by ext <;> simp [zmodDef_292]
      right_inv := fun pr => by ext <;> simp [zmodDef_292] }
  let A' : aux_sym_1797 → ∀ α, ZMod (Q α) := fun o => zmodDef_292 (A o) (X o)
  have hA : AuxNs2909 A := AuxNs2909.comp h_step_34477 (aux_lem_33016 (Equiv.refl _))
  have hA' : AuxNs2909 A' := AuxNs2909.comp h_step_34477 (aux_lem_33016 E)
  have aux_sym_8118 : AuxNs2909 fun o => ((zmodDef_107 e Q (A o)).1, (zmodDef_107 e q (X o)).1) :=
    AuxNs2909.comp h_step_34477 (aux_lem_33016
      (((zmodDef_107 e Q).prodCongr (zmodDef_107 e q)).trans (Equiv.prodProdProdComm _ _ _ _)))
  have aux_sym_1538 := h1.2 (fun o => (zmodDef_107 e Q (A o)).1) (fun o => (zmodDef_107 e q (X o)).1) aux_sym_8118
  have h_step_30459 := ((aux_iff_lem_1763 (E := fun α o => A o α)).1 hA).1
  have h_step_8277 := ((aux_iff_lem_1763 (E := fun α o => A' o α)).1 hA').1
  have hsA := finset_lem_6 e A hA (fun α => (J α).Y (fun o => A o α))
    (fun α => ⟨(J α).fix _ (h_step_30459 α), (J α).mean _ (h_step_30459 α)⟩)
  have h_step_50775 := finset_lem_6 e A' hA' (fun α => (J α).Y (fun o => A' o α))
    (fun α => ⟨(J α).fix _ (h_step_8277 α), (J α).mean _ (h_step_8277 α)⟩)
  have aux_sym_6647 : ∀ B : aux_sym_1797 → ∀ α, ZMod (Q α), AuxNs2909 B →
      dist (aux_sym_4518 Finset.univ fun j => (J (e.symm (Sum.inr j))).Y (fun o => B o (e.symm (Sum.inr j)))) 0 ≤
        sc.e * √(Fintype.card σ₀) := by
    intro B hB
    have hB0 : AuxNs2909 fun o => (zmodDef_107 e Q (B o)).2 := AuxNs2909.comp hB (aux_lem_23719 (zmodDef_107 e Q))
    have h_step_46215 := ((aux_iff_lem_1763 (E := fun j o => (zmodDef_107 e Q (B o)).2 j)).1 hB0).1
    rw [dist_finset_eq_lem_3 (fun o => (zmodDef_107 e Q (B o)).2) hB0
      (fun j => (J (e.symm (Sum.inr j))).Y (fun o => B o (e.symm (Sum.inr j))))
      (fun j => ⟨(J _).fix _ (h_step_46215 j), (J _).mean _ (h_step_46215 j)⟩)]
    have hle : ∑ j, aux_sym_2804 ((J (e.symm (Sum.inr j))).Y (fun o => B o (e.symm (Sum.inr j)))) ^ 2 ≤
        (sc.e * √(Fintype.card σ₀)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      calc ∑ j, aux_sym_2804 ((J (e.symm (Sum.inr j))).Y (fun o => B o (e.symm (Sum.inr j)))) ^ 2
          ≤ ∑ _j : σ₀, sc.e ^ 2 := Finset.sum_le_sum fun j _ =>
            pow_le_pow_left₀ (aux_sym_6881 _) (le_of_zmod_nnreal_lem_37 (J _) (hp0 j) (h_step_46215 j)) 2
        _ = sc.e ^ 2 * Fintype.card σ₀ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
    exact (Real.sqrt_le_sqrt hle).trans (Real.sqrt_sq (mul_nonneg sc.aux_sym_1729.le (Real.sqrt_nonneg _))).le
  have hz := aux_sym_6647 A hA
  have hz' := aux_sym_6647 A' hA'
  show dist (aux_sym_4518 Finset.univ (fun α => (J α).Y (fun o => A o α)) ⊞₂ y.Y _)
    (aux_sym_4518 Finset.univ (fun α => (J α).Y (fun o => A' o α)) ⊞₂ y.Y _) ≤ _
  rw [hsA, h_step_50775]
  set Y := y.Y fun o => (zmodDef_107 e q (X o)).1
  set P₁ := aux_sym_4518 Finset.univ fun i => (J (e.symm (Sum.inl i))).Y (fun o => A o (e.symm (Sum.inl i)))
  set P₁' := aux_sym_4518 Finset.univ fun i => (J (e.symm (Sum.inl i))).Y (fun o => A' o (e.symm (Sum.inl i)))
  set P₀ := aux_sym_4518 Finset.univ fun j => (J (e.symm (Sum.inr j))).Y (fun o => A o (e.symm (Sum.inr j)))
  set h_step_13039 := aux_sym_4518 Finset.univ fun j => (J (e.symm (Sum.inr j))).Y (fun o => A' o (e.symm (Sum.inr j)))
  have h_step_47959 : dist (P₁ ⊞₂ Y) (P₁' ⊞₂ Y) ≤ δ * √(Fintype.card σ₁) := aux_sym_1538
  have aux_sym_5024 : ∀ a b : w.A.M.F, dist ((a ⊞₂ b) ⊞₂ Y) (a ⊞₂ Y) ≤ dist b 0 := fun a b => by
    refine (AuxNs5947.dist_le_lem_191 _ _ _).trans ?_
    calc dist (a ⊞₂ b) a = dist (a ⊞₂ b) (a ⊞₂ 0) := by rw [aux_sym_4274]
      _ ≤ dist b 0 := AuxNs1721.dist_le_lem_191 _ _ _
  have h_step_35581 : dist ((P₁ ⊞₂ P₀) ⊞₂ Y) ((P₁' ⊞₂ h_step_13039) ⊞₂ Y) ≤
      sc.e * √(Fintype.card σ₀) + δ * √(Fintype.card σ₁) + sc.e * √(Fintype.card σ₀) := by
    calc _ ≤ dist ((P₁ ⊞₂ P₀) ⊞₂ Y) (P₁ ⊞₂ Y) + dist (P₁ ⊞₂ Y) (P₁' ⊞₂ Y) + dist (P₁' ⊞₂ Y) ((P₁' ⊞₂ h_step_13039) ⊞₂ Y) :=
          dist_triangle4 _ _ _ _
      _ ≤ _ := by
        gcongr
        · exact (aux_sym_5024 _ _).trans hz
        · rw [dist_comm]; exact (aux_sym_5024 _ _).trans hz'
  refine h_step_35581.trans ?_
  have hcard : Fintype.card σ = Fintype.card σ₁ + Fintype.card σ₀ := by
    rw [Fintype.card_congr e, Fintype.card_sum]
  have h0 : √(Fintype.card σ₀ : ℝ) ≤ √(Fintype.card σ) :=
    Real.sqrt_le_sqrt (by rw [hcard]; push_cast; linarith [(Nat.cast_nonneg (Fintype.card σ₁) : (0 : ℝ) ≤ _)])
  have h_step_48525 : √(Fintype.card σ₁ : ℝ) ≤ √(Fintype.card σ) :=
    Real.sqrt_le_sqrt (by rw [hcard]; push_cast; linarith [(Nat.cast_nonneg (Fintype.card σ₀) : (0 : ℝ) ≤ _)])
  have he := sc.aux_sym_1729
  have hsq : 0 ≤ √(Fintype.card σ : ℝ) := Real.sqrt_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left h_step_48525 hδ, mul_le_mul_of_nonneg_left h0 he.le]

theorem card_of_zmod_log_lem_5 (e : σ ≃ σ₁ ⊕ σ₀) (y : AuxStruct302 w (∀ α, ZMod (q α))) {Q₀ : σ₀ → ℕ} [∀ j, NeZero (Q₀ j)]
    (h_step_38679 : ∀ j, (q (e.symm (Sum.inr j)) : ℝ) * sc.T ^ 10 ≤ Q₀ j)
    (h_step_36513 : ∀ j, lo ≤ Real.log (Q₀ j) ∧ Real.log (Q₀ j) ≤ U)
    (h_step_44599 : ∀ j, w.AuxNs3805 sc (Q₀ j) (p (e.symm (Sum.inr j)))) (h : AuxNs6750 sc p y lo U δ) :
    AuxNs6750 sc (fun i => p (e.symm (Sum.inl i))) (zmodDef_248 e y) lo U
      (δ * √((Fintype.card σ : ℝ) / Fintype.card σ₁)) := by
  intro Q₁ _ hQ₁ h_step_46475 J₁
  by_cases hc : Fintype.card σ₁ = 0
  · have : IsEmpty σ₁ := Fintype.card_eq_zero_iff.1 hc
    refine ⟨fun d => aux_bijective_lem_11 d, fun A X _ => ?_⟩
    have h_step_34477 : (fun o => zmodDef_292 (A o) (X o)) = A := funext fun o => funext fun i => isEmptyElim i
    rw [h_step_34477, dist_self, hc]
    simp
  have hc0 : (0 : ℝ) < Fintype.card σ₁ := by exact_mod_cast Nat.pos_of_ne_zero hc
  have hS : ∀ s, NeZero (Sum.elim Q₁ Q₀ s) := fun s => by cases s <;> dsimp only [Sum.elim_inl, Sum.elim_inr] <;> infer_instance
  let Q : σ → ℕ := fun α => Sum.elim Q₁ Q₀ (e α)
  have h_step_4690 : ∀ α, NeZero (Q α) := fun α => hS (e α)
  let K : ∀ s, w.AuxNs3805 sc (Sum.elim Q₁ Q₀ s) (p (e.symm s)) := fun s =>
    Sum.rec (motive := fun s => w.AuxNs3805 sc (Sum.elim Q₁ Q₀ s) (p (e.symm s))) (fun i => J₁ i) (fun j => h_step_44599 j) s
  let J : ∀ α, w.AuxNs3805 sc (Q α) (p α) := fun α =>
    cast (congrArg (fun b => w.AuxNs3805 sc (Q α) b) (congrArg p (e.symm_apply_apply α))) (K (e α))
  have hJK : ∀ α, HEq (J α) (K (e α)) := fun α => cast_heq _ _
  have h_step_1917 : ∀ s, (q (e.symm s) : ℝ) * sc.T ^ 10 ≤ ((Sum.elim Q₁ Q₀ s : ℕ) : ℝ) := by
    intro s; cases s with
    | inl i => exact hQ₁ i
    | inr j => exact h_step_38679 j
  have hsL : ∀ s, lo ≤ Real.log ((Sum.elim Q₁ Q₀ s : ℕ) : ℝ) ∧ Real.log ((Sum.elim Q₁ Q₀ s : ℕ) : ℝ) ≤ U := by
    intro s; cases s with
    | inl i => exact h_step_46475 i
    | inr j => exact h_step_36513 j
  have hQ : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α := fun α => by
    have := h_step_1917 (e α); rwa [e.symm_apply_apply] at this
  have hQl : ∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U := fun α => hsL (e α)
  have h_step_36575 := h Q hQ hQl J
  have h2 := aux_lem_28672 h_step_36575 (aux_sym_1256.aux_lem_18682 (zmodDef_107 e q).symm)
  have h3 := aux_lem_17874 h2 (zmodDef_107 e Q).symm
  have hfst : ∀ (pr : (∀ i, ZMod (Q (e.symm (Sum.inl i)))) × (∀ j, ZMod (Q (e.symm (Sum.inr j)))))
      (d : (∀ i, ZMod (q (e.symm (Sum.inl i)))) × (∀ j, ZMod (q (e.symm (Sum.inr j))))),
      ((zmodDef_107 e Q).symm.symm (zmodDef_292 ((zmodDef_107 e Q).symm pr) ((zmodDef_107 e q).symm d))).1 =
        zmodDef_292 pr.1 d.1 := by
    intro pr d
    funext i
    have h1 : (zmodDef_107 e Q).symm pr (e.symm (Sum.inl i)) = pr.1 i :=
      congrArg (fun z => z.1 i) ((zmodDef_107 e Q).apply_symm_apply pr)
    have h2 : (zmodDef_107 e q).symm d (e.symm (Sum.inl i)) = d.1 i :=
      congrArg (fun z => z.1 i) ((zmodDef_107 e q).apply_symm_apply d)
    show (zmodDef_107 e Q).symm pr (e.symm (Sum.inl i)) +
      (((zmodDef_107 e q).symm d (e.symm (Sum.inl i))).val : ZMod (Q (e.symm (Sum.inl i)))) = _
    rw [h1, h2]
    rfl
  have h4 := aux_lem_14883 (h_step_36240 := fun (a : ∀ i, ZMod (Q (e.symm (Sum.inl i))))
    (d : (∀ i, ZMod (q (e.symm (Sum.inl i)))) × (∀ j, ZMod (q (e.symm (Sum.inr j))))) => zmodDef_292 a d.1)
    (fun d => aux_bijective_lem_11 d.1) hfst h3
  have h5 := aux_lem_29895 (h_step_36240 := zmodDef_292) (fun _ _ => rfl) h4
  have hn : aux_sym_7087 (push (aux_sym_254 (zmodDef_107 e Q).symm (AuxNs207.aux_lem_18682 (zmodDef_107 e Q).symm)
      (AuxStruct302.aux_decl_151 fun α => (J α).toAuxStruct96.toAuxStruct302)))
      (AuxStruct302.aux_decl_151 fun i => (J (e.symm (Sum.inl i))).toAuxStruct96.toAuxStruct302) 0 := by
    intro X₁ hX₁
    obtain ⟨V, hV, h_step_1174⟩ := aux_lem_9289 (∀ j, ZMod (Q (e.symm (Sum.inr j)))) hX₁.1
    have hp : AuxNs2909 (aux_sym_352 X₁ V) :=
      AuxNs2909.comp (aux_sym_3104.2 ⟨hV, hX₁, h_step_1174⟩) (aux_sym_1256.aux_lem_18682 (Equiv.prodComm _ _))
    rw [aux_eq_lem_14559 _ X₁ V hp]
    let A : aux_sym_1797 → ∀ α, ZMod (Q α) := fun o => (zmodDef_107 e Q).symm (X₁ o, V o)
    have hA : AuxNs2909 A := AuxNs2909.comp hp (aux_sym_1256.aux_lem_18682 (zmodDef_107 e Q).symm)
    have h_step_30459 := ((aux_iff_lem_1763 (E := fun α o => A o α)).1 hA).1
    have hsplit := finset_lem_6 e A hA (fun α => (J α).Y (fun o => A o α))
      (fun α => ⟨(J α).fix _ (h_step_30459 α), (J α).mean _ (h_step_30459 α)⟩)
    have hA1 : ∀ i, (fun o => A o (e.symm (Sum.inl i))) = fun o => X₁ o i := fun i => funext fun o =>
      congrArg (fun z => z.1 i) ((zmodDef_107 e Q).apply_symm_apply (X₁ o, V o))
    have h_step_37854 : ∀ j, (fun o => A o (e.symm (Sum.inr j))) = fun o => V o j := fun j => funext fun o =>
      congrArg (fun z => z.2 j) ((zmodDef_107 e Q).apply_symm_apply (X₁ o, V o))
    simp only [hA1, h_step_37854] at hsplit
    have hY : (aux_sym_254 (zmodDef_107 e Q).symm (AuxNs207.aux_lem_18682 (zmodDef_107 e Q).symm)
        (AuxStruct302.aux_decl_151 fun α => (J α).toAuxStruct96.toAuxStruct302)).Y (aux_sym_352 X₁ V) =
        aux_sym_4518 Finset.univ (fun α => (J α).Y (fun o => A o α)) := rfl
    rw [hY, hsplit]
    set P₁ := aux_sym_4518 Finset.univ fun i => (J (e.symm (Sum.inl i))).Y fun o => X₁ o i with hP₁
    set P₀ := aux_sym_4518 Finset.univ fun j => (J (e.symm (Sum.inr j))).Y fun o => V o j with hP₀
    have h_step_17301 : P₁ = (AuxStruct302.aux_decl_151 fun i => (J (e.symm (Sum.inl i))).toAuxStruct96.toAuxStruct302).Y X₁ := rfl
    have h_step_13792 : P₀ = (AuxStruct302.aux_decl_151 fun j => (J (e.symm (Sum.inr j))).toAuxStruct96.toAuxStruct302).Y V := rfl
    have h_step_23875 : aux_sym_34 X₁ P₁ := h_step_17301 ▸ (AuxStruct302.aux_decl_151 fun i => (J (e.symm (Sum.inl i))).toAuxStruct96.toAuxStruct302).fix X₁ hX₁
    have h_step_24615 : aux_sym_34 V P₀ := h_step_13792 ▸ (AuxStruct302.aux_decl_151 fun j => (J (e.symm (Sum.inr j))).toAuxStruct96.toAuxStruct302).fix V hV
    have h_step_25161 : P₀.aux_sym_181 = 0 := h_step_13792 ▸ (AuxStruct302.aux_decl_151 fun j => (J (e.symm (Sum.inr j))).toAuxStruct96.toAuxStruct302).mean V hV
    rw [aux_sym_7494, aux_eq_lem_2134 h_step_1174 (aux_sym_1069.aux_lem_22342 X₁) (aux_lem_17726 h_step_25161) h_step_24615 h_step_23875,
      AuxNs1721.aux_eq_lem_14152 h_step_23875, ← h_step_17301, dist_self]
  have aux_sym_10106 := aux_lem_29511 (aux_lem_9056 h5 hn) (le_of_eq (by ring : δ * √(Fintype.card σ) + 2 * 0 = δ * √(Fintype.card σ)))
  have hfin : δ * √(Fintype.card σ) = δ * √((Fintype.card σ : ℝ) / Fintype.card σ₁) * √(Fintype.card σ₁) := by
    rw [mul_assoc, ← Real.sqrt_mul (div_nonneg (Nat.cast_nonneg _) hc0.le), div_mul_cancel₀ _ hc0.ne']
  rw [← hfin]
  have hQe : (fun i => Q (e.symm (Sum.inl i))) = Q₁ := funext fun i => by
    show Sum.elim Q₁ Q₀ (e (e.symm (Sum.inl i))) = Q₁ i
    rw [e.apply_symm_apply]; rfl
  refine of_zmod_nnreal_lem_86 (q₁ := fun i => q (e.symm (Sum.inl i))) hQe (fun i => J (e.symm (Sum.inl i))) J₁
    (fun i => ?_) (zmodDef_248 e y) aux_sym_10106
  refine (hJK _).trans ?_
  exact congr_arg_heq K (e.apply_symm_apply (Sum.inl i))

end aux_sym_10207.aux_sym_7357
