module
public import Proofs.CombinatoricsGraph.CoreArithmeticNs214CombinatoricsGraphNs734

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs214
open Finset CombinatoricsGraphNs1028 Classical
open TensorSpectrum (BitHypercube)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

namespace WalshCayleyExpander

section h_step_hyp_41538
variable {I : Type} [Fintype I] {w : I → ℕ} {i i' : I} {k k' s : ℕ}

def IsTensorLiouvilleLtPred (w : I → ℕ) (i : I) : ℕ := ∑ i', if Fintype.equivFin I i' < Fintype.equivFin I i then w i' else 0

lemma sum_le_lem_566 (w : I → ℕ) (i : I) :
    IsTensorLiouvilleLtPred w i + w i = ∑ i', if Fintype.equivFin I i' ≤ Fintype.equivFin I i then w i' else 0 := by
  have hw : w i = ∑ i', if i' = i then w i' else 0 := by simp
  rw [IsTensorLiouvilleLtPred, hw, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i' _ => ?_
  rcases lt_trichotomy (Fintype.equivFin I i') (Fintype.equivFin I i) with h | h | h
  · have : i' ≠ i := fun e => by subst e; exact lt_irrefl _ h
    simp [h, h.le, this]
  · obtain rfl := (Fintype.equivFin I).injective h
    simp
  · have : i' ≠ i := fun e => by subst e; exact lt_irrefl _ h
    simp [not_lt.2 h.le, not_le.2 h, this]

lemma sum_le_lem_36 (h : Fintype.equivFin I i < Fintype.equivFin I i') : IsTensorLiouvilleLtPred w i + w i ≤ IsTensorLiouvilleLtPred w i' := by
  rw [sum_le_lem_566, IsTensorLiouvilleLtPred]
  refine Finset.sum_le_sum fun j _ => ?_
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (h1.trans_lt h) h2
  · exact Nat.zero_le _
  · exact le_rfl

lemma sum_le_lem_806 (w : I → ℕ) (i : I) : IsTensorLiouvilleLtPred w i + w i ≤ ∑ i, w i := by
  rw [sum_le_lem_566]
  exact Finset.sum_le_sum fun j _ => by split_ifs <;> simp

lemma abs_eq_lem_186 (hk : k < w i) (hk' : k' < w i') (h : IsTensorLiouvilleLtPred w i + k = IsTensorLiouvilleLtPred w i' + k') : i = i' := by
  rcases lt_trichotomy (Fintype.equivFin I i) (Fintype.equivFin I i') with h' | h' | h'
  · have := sum_le_lem_36 (w := w) h'; omega
  · exact (Fintype.equivFin I).injective h'
  · have := sum_le_lem_36 (w := w) h'; omega

lemma sum_exists_lem_90 (hs : s < ∑ i, w i) : ∃ i k, k < w i ∧ IsTensorLiouvilleLtPred w i + k = s := by
  let f : (Σ i, Fin (w i)) → Fin (∑ i, w i) := fun a =>
    ⟨IsTensorLiouvilleLtPred w a.1 + a.2, by have := sum_le_lem_806 w a.1; omega⟩
  have hf : f.Injective := by
    rintro ⟨i, k⟩ ⟨i', k'⟩ h
    have h : IsTensorLiouvilleLtPred w i + k = IsTensorLiouvilleLtPred w i' + k' := congrArg Fin.val h
    obtain rfl := abs_eq_lem_186 k.2 k'.2 h
    obtain rfl : k = k' := Fin.ext (by omega)
    rfl
  obtain ⟨⟨i, k⟩, hk⟩ := ((Fintype.bijective_iff_injective_and_card f).2 ⟨hf, by simp⟩).2 ⟨s, hs⟩
  exact ⟨i, k, k.2, congrArg Fin.val hk⟩
end h_step_hyp_41538

variable {𝓦 : CoreArithmeticNs2594} {V P E I S Λ U C : Type} [Fintype V] [Fintype P] [Fintype I] [Fintype S] [Fintype U] [Fintype C]
  {z M N : ℕ} {en : P → Bool → V}

def MatrixLinearNs2798 (en : P → Bool → V) (sl : S → Fin z) (θ : S → P → 𝓦.W) (v : V) (s : P × Fin z) : 𝓦.W :=
  if ∃ b, en s.1 b = v then Function.extend sl (fun a => θ a s.1) 0 s.2 else 0

lemma witt_subspace_eq_zero_of_inj_lem {sl : S → Fin z} (hi : sl.Injective) (θ : S → P → 𝓦.W) {v : V} {p : P} (h : ∃ b, en p b = v)
    (a : S) : MatrixLinearNs2798 en sl θ v (p, sl a) = θ a p := by
  simp [MatrixLinearNs2798, h, hi.extend_apply]

lemma core_arithmetic_exists_of_inj_sum_lem {sl : S → Fin z} (hi : sl.Injective) (hr : ∀ s : Fin z, (∃ a, sl a = s) ↔ s < M)
    (Φ : (V → P × Fin z → 𝓦.W) → ConvexMeasureNs1494) : ∑ θ : S → P → 𝓦.W, Φ (MatrixLinearNs2798 en sl θ) =
      ∑ y : V → P × Fin z → 𝓦.W, propIndicator (∀ v s, ¬ ((∃ b, en s.1 b = v) ∧ s.2 < M) → y v s = 0) * Φ y *
        propIndicator (PolynomialRingsNs712 en (fun _ => M) y) := by
  have h0 : ∀ (θ : S → P → 𝓦.W) v s, ¬ ((∃ b, en s.1 b = v) ∧ s.2 < M) → MatrixLinearNs2798 en sl θ v s = 0 := by
    intro θ v s hs
    unfold MatrixLinearNs2798
    split_ifs with core_arithmetic_eq_lem_15176
    · exact Function.extend_apply' _ _ _ fun ⟨a, ha⟩ => hs ⟨core_arithmetic_eq_lem_15176, (hr _).1 ⟨a, ha⟩⟩
    · rfl
  have hg : ∀ θ : S → P → 𝓦.W, PolynomialRingsNs712 en (fun _ => M) (MatrixLinearNs2798 en sl θ) := by
    intro θ p j hj
    obtain ⟨a, rfl⟩ := (hr j).2 hj
    rw [witt_subspace_eq_zero_of_inj_lem hi θ ⟨false, rfl⟩, witt_subspace_eq_zero_of_inj_lem hi θ ⟨true, rfl⟩]
  refine Finset.sum_of_injOn (MatrixLinearNs2798 en sl) (fun θ _ θ' _ h => ?_) (by simp [Set.MapsTo])
    (fun y _ hy => ?_) (fun θ _ => ?_)
  · funext a p
    have := congrFun (congrFun h (en p false)) (p, sl a)
    rwa [witt_subspace_eq_zero_of_inj_lem hi θ ⟨false, rfl⟩, witt_subspace_eq_zero_of_inj_lem hi θ' ⟨false, rfl⟩] at this
  · by_contra coeff_ne_zero_of_val_lem
    have h1 := prod_eq_lem_388 (left_ne_zero_of_mul (left_ne_zero_of_mul coeff_ne_zero_of_val_lem))
    have h2 := prod_eq_lem_388 (right_ne_zero_of_mul coeff_ne_zero_of_val_lem)
    refine hy ⟨fun a p => y (en p true) (p, sl a), by simp, funext fun v => funext fun s => ?_⟩
    obtain ⟨p, j⟩ := s
    by_cases hs : (∃ b, en p b = v) ∧ j < M
    · obtain ⟨⟨b, rfl⟩, hM⟩ := hs
      obtain ⟨a, rfl⟩ := (hr j).2 hM
      rw [witt_subspace_eq_zero_of_inj_lem hi _ ⟨b, rfl⟩]
      cases b
      · exact (h2 p (sl a) hM).symm
      · rfl
    · rw [h0 _ _ _ hs, h1 v _ hs]
  · rw [core_arithmetic_eq_zero_lem_194 (h0 θ), core_arithmetic_eq_zero_lem_194 (hg θ)]
    ring

variable [hz : Fact (2 ≤ z)]
def artinGaloisDef_450 (z : ℕ) [hz : Fact (2 ≤ z)] (n : ℕ) : Fin z := ⟨n % z, Nat.mod_lt _ (by have := hz.out; omega)⟩
lemma core_arithmetic_eq_lem_14470 {n : ℕ} (h : n < z) : (artinGaloisDef_450 z n : ℕ) = n := by
  simp [artinGaloisDef_450, Nat.mod_eq_of_lt h]

def coreArithmeticDef_592 (eg : V → E → P) {m : ℕ} (A : V → (Λ ⊕ E × Fin m → 𝓦.W) → ConvexMeasureNs1494) (on : Prop) (o : ℕ) (v : V)
    (w : Λ ⊕ P × Fin z → 𝓦.W) : ConvexMeasureNs1494 :=
  if on then A v fun l => w (l.map id fun q => (eg v q.1, artinGaloisDef_450 z (o + q.2))) else 1

lemma core_arithmetic_prop_lem_1970 (eg : V → E → P) {m : ℕ} {A : V → (Λ ⊕ E × Fin m → 𝓦.W) → ConvexMeasureNs1494} (hA : ∀ v, 𝓦.ArtinGaloisNs1958 _ (A v)) (on : Prop)
    (o : ℕ) (v : V) : 𝓦.ArtinGaloisNs1958 (Λ ⊕ P × Fin z) (coreArithmeticDef_592 eg A on o v) := by
  unfold coreArithmeticDef_592
  split_ifs
  · exact CoreArithmeticNs2594.comp (hA v) _
  · exact 𝓦.IsAbelianHeightsLePred24 1 (.inr rfl)

lemma sum_prod_eq_lem_56 (eg : V → E → P) (h_eq_hyp_1312 : ∀ v e, ∃ b, en (eg v e) b = v) (on : I → Prop) (m : I → ℕ)
    (A : ∀ i, V → (Λ ⊕ E × Fin (m i) → 𝓦.W) → ConvexMeasureNs1494) (hA : ∀ i v, 𝓦.ArtinGaloisNs1958 _ (A i v)) {wd : I → ℕ}
    (hw : ∀ i, wd i = if on i then m i else 0) (hM : M = ∑ i, wd i) (h_ne_zero_hyp_434 : M ≤ z) :
    CoreArithmeticNs1002 (card V * (card P * M + absDef on)) en (fun _ => M)
      (fun x => ∏ i, if on i then
        ∑ θ : P → Fin (m i) → 𝓦.W, ∏ v, A i v (Sum.elim (x v) fun q => θ (eg v q.1) q.2) else 1)
      (id : P × Fin z → P × Fin z) (fun v s => (∃ b, en s.1 b = v) ∧ s.2 < M)
      fun v i => coreArithmeticDef_592 eg (A i) (on i) (IsTensorLiouvilleLtPred wd i) v := by
  have hm : ∀ i, on i → wd i = m i := fun i h => by rw [hw, ite_eq_left h]
  have hle : ∀ i, IsTensorLiouvilleLtPred wd i + wd i ≤ M := fun i => hM ▸ sum_le_lem_806 wd i
  let sl : (Σ i : {i // on i}, Fin (m i)) → Fin z := fun a => artinGaloisDef_450 z (IsTensorLiouvilleLtPred wd a.1.1 + a.2)
  have polynomial_rings_eq_lem_5442 : ∀ a, (sl a : ℕ) = IsTensorLiouvilleLtPred wd a.1.1 + a.2 := fun a => core_arithmetic_eq_lem_14470 (by
    have := hle a.1.1; have := hm _ a.1.2; have := a.2.2; omega)
  have hi : sl.Injective := by
    rintro ⟨i, k⟩ ⟨i', k'⟩ h
    have h := congrArg Fin.val h
    simp only [polynomial_rings_eq_lem_5442] at h
    obtain rfl : i = i' := Subtype.ext (abs_eq_lem_186 (by rw [hm _ i.2]; exact k.2) (by rw [hm _ i'.2]; exact k'.2) h)
    obtain rfl : k = k' := Fin.ext (by omega)
    rfl
  have hr : ∀ s : Fin z, (∃ a, sl a = s) ↔ s < M := by
    intro s
    constructor
    · rintro ⟨⟨i, k⟩, rfl⟩
      simp only [polynomial_rings_eq_lem_5442]
      have := hle i.1; have := hm _ i.2; have := k.2; omega
    · intro hs
      obtain ⟨i, k, hk, he⟩ := sum_exists_lem_90 (w := wd) (hM ▸ hs)
      have hon : on i := by_contra fun h => by rw [hw, ite_eq_right h] at hk; omega
      exact ⟨⟨⟨i, hon⟩, ⟨k, hm i hon ▸ hk⟩⟩, Fin.ext (by rw [polynomial_rings_eq_lem_5442]; exact he)⟩
  have hoff : ∀ i v (w : Λ ⊕ P × Fin z → 𝓦.W), ¬ on i → coreArithmeticDef_592 eg (A i) (on i) (IsTensorLiouvilleLtPred wd i) v w = 1 := fun _ _ _ hn => ite_eq_right hn
  refine ⟨fun v i => core_arithmetic_prop_lem_1970 eg (hA i) _ _ v, ?_, fun x => ?_⟩
  ·
    have hl : ∀ v, absDef (fun s : P × Fin z => (∃ b, en s.1 b = v) ∧ s.2 < M) ≤ card P * M := fun v => by
      rw [sum_eq_lem_1042]
      calc _ ≤ ∑ p : P, absDef (fun j : Fin z => (j : ℕ) < M) :=
            Finset.sum_le_sum fun p _ => inj_sum_prod_exists_lem fun j h => h.2
        _ = card P * M := by simp [card_le_lem_1030, Fin.card_filter_val_lt, min_eq_right h_ne_zero_hyp_434]
    have ho : ∀ v, absDef (fun i => coreArithmeticDef_592 eg (A i) (on i) (IsTensorLiouvilleLtPred wd i) v ≠ 1) ≤ absDef on := fun v =>
      inj_sum_prod_exists_lem fun i h => by_contra fun hn => h (funext fun w => hoff i v w hn)
    calc _ ≤ ∑ v : V, (card P * M + absDef on) :=
          Finset.sum_le_sum fun v _ => Nat.add_le_add (hl v) (ho v)
      _ = _ := by simp
  ·
    have hF : ∀ (θ : (Σ i : {i // on i}, Fin (m i)) → P → 𝓦.W) (i : {i // on i}) v,
        coreArithmeticDef_592 eg (A i) (on i) (IsTensorLiouvilleLtPred wd i) v (Sum.elim (x v) (MatrixLinearNs2798 en sl θ v)) =
          A i v (Sum.elim (x v) fun q => θ ⟨i, q.2⟩ (eg v q.1)) := by
      intro θ i v
      rw [coreArithmeticDef_592, ite_eq_left i.2]
      congr 1
      funext l
      rcases l with l | q
      · rfl
      · exact witt_subspace_eq_zero_of_inj_lem hi θ (h_eq_hyp_1312 v q.1) ⟨i, q.2⟩
    dsimp only
    symm
    calc _ = ∑ y : V → P × Fin z → 𝓦.W, propIndicator (∀ v s, ¬ ((∃ b, en s.1 b = v) ∧ s.2 < M) → y v s = 0) *
            (∏ v, ∏ i, coreArithmeticDef_592 eg (A i) (on i) (IsTensorLiouvilleLtPred wd i) v (Sum.elim (x v) (y v))) *
              propIndicator (PolynomialRingsNs712 en (fun _ => M) y) :=
          Finset.sum_congr rfl fun y _ => by
            simp only [Finset.prod_mul_distrib, PlacedTensorLiouville.PlaquetteModels.prod_eq_lem_438, id]
      _ = ∑ θ : (Σ i : {i // on i}, Fin (m i)) → P → 𝓦.W,
            ∏ v, ∏ i, coreArithmeticDef_592 eg (A i) (on i) (IsTensorLiouvilleLtPred wd i) v (Sum.elim (x v) (MatrixLinearNs2798 en sl θ v)) :=
          (core_arithmetic_exists_of_inj_sum_lem hi hr _).symm
      _ = ∑ θ : (Σ i : {i // on i}, Fin (m i)) → P → 𝓦.W,
            ∏ i : {i // on i}, ∏ v, A i v (Sum.elim (x v) fun q => θ ⟨i, q.2⟩ (eg v q.1)) := by
          refine Finset.sum_congr rfl fun θ _ => ?_
          rw [Finset.prod_comm, ← Finset.prod_filter_of_ne (p := on) fun i _ h => by_contra fun hn =>
              h (Finset.prod_eq_one fun v _ => hoff i v _ hn),
            Finset.prod_subtype (p := on) (univ.filter on) (by simp)]
          exact Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun v _ => hF θ i v
      _ = ∏ i : {i // on i}, ∑ u : Fin (m i) → P → 𝓦.W, ∏ v, A i v (Sum.elim (x v) fun q => u q.2 (eg v q.1)) :=
          sum_prod_eq_lem_34 (U := fun i : {i // on i} => Fin (m i)) fun i (u : Fin (m i) → P → 𝓦.W) => ∏ v, A i v (Sum.elim (x v) fun q => u q.2 (eg v q.1))
      _ = _ := by
          symm
          rw [← Finset.prod_filter_of_ne (p := on) fun i _ h => by_contra fun hn => h (ite_eq_right hn),
            Finset.prod_subtype (p := on) (univ.filter on) (by simp)]
          exact Finset.prod_congr rfl fun i _ => by
            rw [ite_eq_left i.2]
            exact Fintype.sum_equiv (Equiv.piComm _) _ _ fun _ => rfl

lemma CoreArithmeticNs1002.guard [Nonempty V] {n : P → ℕ} {g : (V → Λ → 𝓦.W) → ConvexMeasureNs1494} {cl : P × Fin z → U} {lv : V → U → Prop}
    {op : V → C → (Λ ⊕ U → 𝓦.W) → ConvexMeasureNs1494} (h : CoreArithmeticNs1002 N en n g cl lv op) (schemes_curves_prop_lem_1272 : I → Prop) :
    CoreArithmeticNs1002 (N + card V * absDef schemes_curves_prop_lem_1272) en n (fun x => propIndicator (∀ i, ¬ schemes_curves_prop_lem_1272 i) * g x) cl lv
      fun v (c : C ⊕ I) => c.elim (op v) fun i _ => propIndicator (¬ schemes_curves_prop_lem_1272 i) := by
  refine ⟨fun v c => ?_, ?_, fun x => ?_⟩
  · rcases c with c | i
    · exact h.1 v c
    · refine 𝓦.IsAbelianHeightsLePred24 (propIndicator (¬ schemes_curves_prop_lem_1272 i)) ?_
      by_cases hb : schemes_curves_prop_lem_1272 i <;> simp [propIndicator, hb]
  · dsimp only
    have hb : ∀ v, absDef (fun c : C ⊕ I => c.elim (op v) (fun i _ => propIndicator (¬ schemes_curves_prop_lem_1272 i)) ≠ 1) ≤
        absDef (op v · ≠ 1) + absDef schemes_curves_prop_lem_1272 := fun v => by
      rw [core_arithmetic_eq_lem_20748]
      exact Nat.add_le_add_left (inj_sum_prod_exists_lem fun i hi => by_contra fun hb => hi (funext fun _ => by simp [propIndicator, hb])) _
    calc _ ≤ ∑ v, (absDef (lv v) + absDef (op v · ≠ 1) + absDef schemes_curves_prop_lem_1272) :=
          Finset.sum_le_sum fun v _ => by have := hb v; omega
      _ ≤ _ := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul]
        exact Nat.add_le_add_right h.2.1 _
  · dsimp only
    rw [h.2.2 x, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.prod_mul_distrib,
      PlacedTensorLiouville.PlaquetteModels.prod_eq_lem_438, forall_const]
    ring

end WalshCayleyExpander

end
end PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs214
