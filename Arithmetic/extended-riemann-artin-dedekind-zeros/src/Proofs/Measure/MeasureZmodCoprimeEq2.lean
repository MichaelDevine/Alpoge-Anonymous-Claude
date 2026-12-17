module
public import Proofs.Measure.MeasureZmodNnreal28
public import Proofs.Measure.MeasureDistLogLe13
public import Proofs.General.NnrealEqZero2
public import Proofs.ZMod.ZmodNnrealFinsetEqZero
public import Proofs.Measure.MeasureZmodLogLe2
public import Proofs.Finset.FinsetSumProd10
public import Proofs.Metric.DistNnrealFinset20
public import Proofs.Metric.ZmodDistLog2
public import Proofs.Measure.MeasureZmodNnrealLe
public import Proofs.Finset.NnrealFinsetCardEq5
public import Proofs.Measure.MeasureFilterDistEqZero3
public import Proofs.Measure.MeasureLinIndepZmodEq2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.MeasureZmodNs28

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207

theorem coprime_eq_of_finset_lem {σ : Type} [DecidableEq σ] {m : ℕ} {Q : Fin m → Nat.Primes}
    (hQ : Function.Injective Q) (A : Fin m → Finset σ) {j : Fin m} {α : σ} (hα : α ∈ A j) :
    (Q j : ℕ) * (finsetProdDef_17 Q A α / Q j) = finsetProdDef_17 Q A α ∧
      Nat.Coprime (Q j) (finsetProdDef_17 Q A α / Q j) := by
  classical
  have hj : j ∈ Finset.univ.filter (fun i => α ∈ A i) := by simp [hα]
  have hsplit : finsetProdDef_17 Q A α = (Q j : ℕ) * ∏ i ∈ (Finset.univ.filter (fun i => α ∈ A i)).erase j, (Q i : ℕ) := by
    unfold finsetProdDef_17
    exact (Finset.mul_prod_erase _ (fun i => (Q i : ℕ)) hj).symm
  have hpos : 0 < (Q j : ℕ) := (Q j).2.pos
  have aux_sym_2075 : finsetProdDef_17 Q A α / Q j = ∏ i ∈ (Finset.univ.filter (fun i => α ∈ A i)).erase j, (Q i : ℕ) := by
    rw [hsplit, Nat.mul_div_cancel_left _ hpos]
  refine ⟨by rw [aux_sym_2075, ← hsplit], ?_⟩
  rw [aux_sym_2075]
  refine Nat.Coprime.prod_right fun i hi => ?_
  have hij : i ≠ j := Finset.ne_of_mem_erase hi
  exact (Nat.coprime_primes (Q j).2 (Q i).2).2 fun h => hij (hQ (Subtype.ext h.symm))

def zmodDef_86 (q n P D Ω : ℕ) [NeZero q] [NeZero n] (h_step_54887 : 0 < Ω) (hq : Ω ∣ q) :
    ZMod q × ZMod n → (ZMod P × Fin (q / Ω)) × (Fin Ω × ZMod D) := fun p =>
  (((((p.1.val + p.2.val : ℕ)) : ZMod P), ⟨p.1.val / Ω, Nat.div_lt_div_of_lt_of_dvd hq (ZMod.val_lt p.1)⟩),
    (⟨p.1.val % Ω, Nat.mod_lt _ h_step_54887⟩, ((p.1.val + p.2.val : ℕ) : ZMod D)))

theorem injective_of_coprime_lem_2 (q n P D Ω : ℕ) [NeZero q] [NeZero n] (h_step_54887 : 0 < Ω) (hq : Ω ∣ q)
    (h_step_49761 : P * D = n) (hcop : Nat.Coprime P D) : Function.Injective (zmodDef_86 q n P D Ω h_step_54887 hq) := by
  rintro ⟨x, e⟩ ⟨x', e'⟩ h
  simp only [zmodDef_86, Prod.mk.injEq, Fin.mk.injEq] at h
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  have hx : x.val = x'.val := by rw [← Nat.div_add_mod x.val Ω, ← Nat.div_add_mod x'.val Ω, h2, h3]
  have hxx : x = x' := ZMod.val_injective q hx
  subst hxx
  rw [ZMod.natCast_eq_natCast_iff] at h1 h4
  have hm : x.val + e.val ≡ x.val + e'.val [MOD n] := by
    have := (Nat.modEq_and_modEq_iff_modEq_mul hcop).1 ⟨h1, h4⟩
    rwa [h_step_49761] at this
  have he : e.val ≡ e'.val [MOD n] := Nat.ModEq.add_left_cancel' _ hm
  have aux_sym_7719 : e.val = e'.val := by
    unfold Nat.ModEq at he
    rwa [Nat.mod_eq_of_lt (ZMod.val_lt e), Nat.mod_eq_of_lt (ZMod.val_lt e')] at he
  exact Prod.ext rfl (ZMod.val_injective n aux_sym_7719)

theorem bijective_of_coprime_lem (q n P D Ω : ℕ) [NeZero q] [NeZero n] [NeZero P] [NeZero D] (h_step_54887 : 0 < Ω)
    (hq : Ω ∣ q) (h_step_49761 : P * D = n) (hcop : Nat.Coprime P D) : Function.Bijective (zmodDef_86 q n P D Ω h_step_54887 hq) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨injective_of_coprime_lem_2 q n P D Ω h_step_54887 hq h_step_49761 hcop, ?_⟩
  simp only [Fintype.card_prod, ZMod.card, Fintype.card_fin]
  obtain ⟨r, rfl⟩ := hq
  rw [Nat.mul_div_cancel_left _ h_step_54887, ← h_step_49761]
  ring

theorem aux_lem_14739 {ι : Type} [Fintype ι] {Γ Δ : ι → Type} {U : ∀ k, aux_sym_1797 → Γ k}
    {R : ∀ k, aux_sym_1797 → Δ k} (hW : AuxNs2970 fun k => aux_sym_352 (U k) (R k)) (hU : AuxNs2970 U) (hR : AuxNs2970 R)
    (h : ∀ k, Indep (U k) (R k)) : Indep (fun ω k => U k ω) (fun ω k => R k ω) := by
  refine ⟨aux_lem_10195 hU.1, aux_lem_10195 hR.1, fun c z => ?_⟩
  have e1 : (fun ω => (fun k => U k ω) = c ∧ (fun k => R k ω) = z) =
      fun ω => ∀ k, aux_sym_352 (U k) (R k) ω = (c k, z k) := by
    funext ω; apply propext; simp only [funext_iff, aux_sym_352, Prod.mk.injEq, forall_and]
  have e2 : (fun ω => (fun k => U k ω) = c) = fun ω => ∀ k, U k ω = c k := by
    funext ω; exact propext funext_iff
  have aux_sym_7858 : (fun ω => (fun k => R k ω) = z) = fun ω => ∀ k, R k ω = z k := by
    funext ω; exact propext funext_iff
  rw [e1, e2, aux_sym_7858, hW.2 (fun k => (c k, z k)), hU.2 c, hR.2 z, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  have aux_sym_755 : (fun ω => aux_sym_352 (U k) (R k) ω = (c k, z k)) = fun ω => U k ω = c k ∧ R k ω = z k := by
    funext ω; exact propext Prod.ext_iff
  rw [aux_sym_755]
  exact (h k).2.2 (c k) (z k)

theorem aux_lem_24835 {κ : Type} [Fintype κ] [DecidableEq κ] {q n q' : κ → ℕ} [∀ k, NeZero (q k)]
    [∀ k, NeZero (n k)] [∀ k, NeZero (q' k)] {X₁ : ∀ k, aux_sym_1797 → ZMod (q k)} {E : ∀ k, aux_sym_1797 → ZMod (n k)}
    {X' : ∀ k, aux_sym_1797 → ZMod (q' k)} (hU : AuxNs2909 fun ω k => (X₁ k ω, E k ω, X' k ω)) :
    AuxNs2970 (fun k => aux_sym_352 (X₁ k) (aux_sym_352 (E k) (X' k))) ∧ (∀ k, AuxNs2909 (aux_sym_352 (X₁ k) (aux_sym_352 (E k) (X' k)))) ∧
      ∀ k, AuxNs2909 (aux_sym_352 (X₁ k) (E k)) := by
  have h := (aux_iff_lem_1763 (E := fun k => aux_sym_352 (X₁ k) (aux_sym_352 (E k) (X' k)))).1 hU
  refine ⟨h.2, h.1, fun k => ?_⟩
  obtain ⟨h1, h2, h3⟩ := aux_sym_3104.1 (h.1 k)
  obtain ⟨h4, -, -⟩ := aux_sym_3104.1 h2
  exact aux_sym_3104.2 ⟨h1, h4, h3.mono (aux_sym_1069.aux_lem_22342 _) fun ω ω' e => by
    simp only [aux_sym_352, Prod.mk.injEq] at e; exact e.1⟩

theorem zmod_of_coprime_lem {q n : ℕ} [NeZero q] [NeZero n] {x : aux_sym_1797 → ZMod q} {e : aux_sym_1797 → ZMod n}
    (hxe : AuxNs2909 (aux_sym_352 x e)) (P D Ω : ℕ) [NeZero P] [NeZero D] (h_step_54887 : 0 < Ω) (hq : Ω ∣ q) (h_step_49761 : P * D = n)
    (hcop : Nat.Coprime P D) :
    Indep (fun ω => ((((x ω).val + (e ω).val : ℕ) : ZMod P), (x ω).val / Ω))
        (fun ω => ((x ω).val % Ω, ((x ω).val + (e ω).val) % D)) ∧
      auxDef_10189 (aux_sym_352 x e) (aux_sym_352 (fun ω => ((((x ω).val + (e ω).val : ℕ) : ZMod P), (x ω).val / Ω))
        (fun ω => ((x ω).val % Ω, ((x ω).val + (e ω).val) % D))) := by
  have hb := bijective_of_coprime_lem q n P D Ω h_step_54887 hq h_step_49761 hcop
  have hI := aux_lem_32021 hxe (Equiv.ofBijective _ hb)
  refine ⟨hI.mono (fun ω ω' h => ?_) (fun ω ω' h => ?_), fun ω ω' h => ?_⟩
  · simp only [Equiv.ofBijective_apply, zmodDef_86, aux_sym_352, Prod.mk.injEq, Fin.mk.injEq] at h ⊢
    exact h
  · simp only [Equiv.ofBijective_apply, zmodDef_86, aux_sym_352, Prod.mk.injEq, Fin.mk.injEq] at h ⊢
    refine ⟨h.1, ?_⟩
    rw [← ZMod.natCast_eq_natCast_iff']
    exact h.2
  · apply injective_of_coprime_lem_2 q n P D Ω h_step_54887 hq h_step_49761 hcop
    simp only [aux_sym_352, Prod.mk.injEq] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    simp only [zmodDef_86, Prod.mk.injEq, Fin.mk.injEq]
    refine ⟨⟨h1, h2⟩, h3, ?_⟩
    rw [ZMod.natCast_eq_natCast_iff']
    exact h4

theorem finset_eq_lem_82 {X : Type} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] {𝒦 : Set X} (h : AuxNs938 𝒦)
    {κ : Type} [Fintype κ] (p : κ → Prop) [DecidablePred p] {u : κ → X} (hu : ∀ k, p k → u k ∈ 𝒦) :
    aux_sym_4518 (Finset.univ.filter p) u = aux_sym_4518 Finset.univ fun k => if p k then u k else 0 := by
  refine AuxNs938.eq_of_finset_sum_lem_3 h (fun i hi => hu i (Finset.mem_filter.1 hi).2) (fun i _ => ?_) fun z _ => ?_
  · split_ifs with hp
    · exact hu i hp
    · exact h.zero
  · rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> simp [aux_eq_zero_lem_235]

theorem le_of_nnreal_lem_176 {A : aux_sym_279} (hI : distDef_18 A) (ℓ : Nat.Primes) {Γ Δ : Type} {Z : aux_sym_1797 → Γ} {Z' : aux_sym_1797 → Δ}
    (aux_sym_5944 : Indep Z Z') {x : A.M.F} (hx : aux_sym_34 Z' x) (hx0 : x.aux_sym_181 = 0) {y : A.M.F} (hy : y.aux_sym_181 = 0) (c : ℝ≥0) :
    (A.pl ℓ).b y ((A.pl ℓ).aux_sym_344 x) + c * aux_sym_6129 y (aux_sym_9505 A.toAuxStruct53 Z) ≤
      (A.pl ℓ).b y ((A.pl ℓ).aux_sym_344 (x ⊞₂ c • aux_sym_9505 A.toAuxStruct53 Z)) := by
  by_cases hc : c = 0
  · subst hc
    simp [aux_sym_4274]
  · have hc' : (0 : ℝ) < c := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hc)
    have hp : ((aux_sym_1917.F (Setoid.ker Z)).aux_sym_226 (c : ℝ)).AuxNs392 := (aux_lem_15041 aux_sym_5944.1).imp fun _ h => h.aux_sym_226 hc'
    have hF : A.F ((aux_sym_1917.F (Setoid.ker Z)).aux_sym_226 (c : ℝ)) = c • aux_sym_9505 A.toAuxStruct53 Z :=
      A.toAuxStruct53.scale c _ hc (aux_lem_15041 aux_sym_5944.1)
    have hu : aux_sym_34 Z (A.F ((aux_sym_1917.F (Setoid.ker Z)).aux_sym_226 (c : ℝ))) := by
      rw [hF]; exact (aux_lem_5172 Z).1.smul c _ (aux_sym_9660 aux_sym_5944.1)
    have h := aux_le_lem_9190 hI ℓ aux_sym_5944 hp hu hx hx0 hy
    rwa [hF, eq_of_nnreal_lem_359] at h

theorem finset_eq_of_nnreal_lem {K : Type} [Field K] (W : AuxStruct53 K) {ι : Type} [Fintype ι] {Γ : ι → Type}
    {V : ∀ k, aux_sym_1797 → Γ k} (hV : AuxNs2970 V) (hL : ∀ k, Loc (V k)) (c : ℝ≥0) :
    aux_sym_4518 Finset.univ (fun k => c • aux_sym_9505 W (V k)) = c • aux_sym_9505 W (fun ω k => V k ω) := by
  rw [← aux_eq_lem_4154 W hV hL, aux_sym_9833.aux_sym_4646, aux_sym_9833.aux_sym_670]
  simp only [Pi.one_apply, one_smul]

theorem aux_le_lem_8224 {T β e z S t M : ℝ} (hT : 100 ≤ T) (hS : 100 ≤ S) (h_step_3067 : z ≤ S) (hST : S ≤ T)
    (he0 : 0 ≤ e) (he : e * T ^ 6 ≤ 1) (hβ : 0 ≤ β) (ht : t ≤ 2 * z * β) (hM : 0 ≤ M) :
    t * (M * (100 * e * T)) ≤ M * β / (2 * S ^ 2) := by
  have hS0 : 0 < S := by linarith
  have hA : 0 ≤ M * (100 * e * T) := by positivity
  have h1 : t * (M * (100 * e * T)) ≤ (2 * S * β) * (M * (100 * e * T)) :=
    mul_le_mul_of_nonneg_right (ht.trans (by nlinarith)) hA
  have aux_sym_6639 : S ^ 3 ≤ T ^ 3 := pow_le_pow_left₀ hS0.le hST 3
  have aux_sym_10464 : 400 ≤ T ^ 2 := by nlinarith
  have h2 : 400 * S ^ 3 * e * T ≤ 1 := by
    have h3 : 400 * S ^ 3 * T ≤ T ^ 6 := by
      have : 400 * S ^ 3 * T ≤ T ^ 2 * T ^ 3 * T := by
        have aux_sym_4786 : 0 ≤ T := by linarith
        have : 400 * S ^ 3 ≤ T ^ 2 * T ^ 3 := mul_le_mul aux_sym_10464 aux_sym_6639 (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_right this aux_sym_4786
      calc 400 * S ^ 3 * T ≤ T ^ 2 * T ^ 3 * T := this
        _ = T ^ 6 := by ring
    calc 400 * S ^ 3 * e * T = e * (400 * S ^ 3 * T) := by ring
      _ ≤ e * T ^ 6 := mul_le_mul_of_nonneg_left h3 he0
      _ ≤ 1 := he
  rw [le_div_iff₀ (by positivity)]
  calc t * (M * (100 * e * T)) * (2 * S ^ 2) ≤ (2 * S * β) * (M * (100 * e * T)) * (2 * S ^ 2) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = (400 * S ^ 3 * e * T) * (M * β) := by ring
    _ ≤ 1 * (M * β) := mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = M * β := one_mul _

end aux_sym_10207.MeasureZmodNs28
