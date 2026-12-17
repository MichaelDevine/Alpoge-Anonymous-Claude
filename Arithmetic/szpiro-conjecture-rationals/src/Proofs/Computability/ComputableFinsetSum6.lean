module
public import Proofs.General.AuxLemmas1162
public import Proofs.Computability.Computable13

@[expose] public section

namespace aux_sym_5167.aux_sym_10678.AuxNs239
open aux_sym_5167.aux_sym_10678.Core aux_sym_5167.aux_sym_10678.AuxNs6472 aux_sym_5167.aux_sym_10678.AuxNs6472.IntermediateFieldMvpolyNs3

section Calculus
variable {α : Type} [Primcodable α]

theorem aux_lem_27408 : Computable fun a : ℕ => a := Computable.id

theorem computable_lem_847 {f : α → ℕ} (hf : Computable f) : Computable fun a => (f a).factorial := by
  have key : ∀ k : ℕ, Nat.rec (motive := fun _ => ℕ) 1 (fun y IH => (y + 1) * IH) k = k.factorial := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => exact congrArg (fun x => (k + 1) * x) ih
  have step : Computable fun q : α × ℕ × ℕ => (q.2.1 + 1) * q.2.2 :=
    aux_sym_828 (aux_sym_10502 (Computable.fst.comp Computable.snd) (aux_sym_435 1)) (Computable.snd.comp Computable.snd)
  exact (Computable.nat_rec (h := fun _ p => (p.1 + 1) * p.2) hf (aux_sym_435 1) step.to₂).of_eq fun _ => key _

theorem computable_lem_33 {G : ℕ → ℕ} {m n : α → ℕ} (hG : Computable G) (hm : Computable m) (hn : Computable n) :
    Computable fun a => G^[m a] (n a) := by
  have key : ∀ k a : ℕ, Nat.rec (motive := fun _ => ℕ) a (fun _ IH => G IH) k = G^[k] a := by
    intro k a
    induction k with
    | zero => rfl
    | succ k ih => exact (congrArg G ih).trans (Function.iterate_succ_apply' G k a).symm
  exact (Computable.nat_rec (h := fun _ p => G p.2) hm hn
    (hG.comp (Computable.snd.comp Computable.snd)).to₂).of_eq fun _ => key _ _

theorem computable_finset_mem_lem_3 {f : ℕ → ℕ} (hf : Computable f) : Computable fun b => ∑ i ∈ Finset.range (b + 1), f i := by
  have key : ∀ k : ℕ, Nat.rec (motive := fun _ => ℕ) 0 (fun y IH => IH + f y) k = ∑ i ∈ Finset.range k, f i := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => exact (congrArg (fun x => x + f k) ih).trans (Finset.sum_range_succ f k).symm
  have step : Computable fun q : ℕ × ℕ × ℕ => q.2.2 + f q.2.1 :=
    aux_sym_10502 (Computable.snd.comp Computable.snd) (hf.comp (Computable.fst.comp Computable.snd))
  exact (Computable.nat_rec (h := fun _ p => p.2 + f p.1) (aux_sym_10502 aux_lem_27408 (aux_sym_435 1)) (aux_sym_435 0) step.to₂).of_eq
    fun b => key (b + 1)

end Calculus

theorem computable_lem_628 {G : ℕ → ℕ} {aux_sym_7575 : ℕ → ℕ → ℕ} (hG : Computable G) (ht : Computable₂ aux_sym_7575) :
    Computable₂ (auxDef_11820 G aux_sym_7575) := by
  have key : ∀ s b j : ℕ, j ≤ s → Nat.rec (motive := fun _ => ℕ) (G (G^[4 * s] b))
      (fun y IH => aux_sym_7575 (G (G^[4 * (s - (y + 1))] b)) (2 * IH) + 4 * IH + 2 * G (G (G^[4 * (s - (y + 1))] b))) j =
      auxDef_11820 G aux_sym_7575 j (G^[4 * (s - j)] b) := by
    intro s b j
    induction j with
    | zero => exact fun _ => rfl
    | succ j ih =>
      intro h
      have e : 4 + 4 * (s - (j + 1)) = 4 * (s - j) := by omega
      have e' : G^[4] (G^[4 * (s - (j + 1))] b) = G^[4 * (s - j)] b := by rw [← Function.iterate_add_apply, e]
      rw [auxDef_11820, e']
      exact congrArg (fun x => aux_sym_7575 (G (G^[4 * (s - (j + 1))] b)) (2 * x) + 4 * x +
        2 * G (G (G^[4 * (s - (j + 1))] b))) (ih (by omega))
  have hs : Computable fun q : (ℕ × ℕ) × ℕ × ℕ => q.1.1 := Computable.fst.comp Computable.fst
  have hb : Computable fun q : (ℕ × ℕ) × ℕ × ℕ => q.1.2 := Computable.snd.comp Computable.fst
  have hy : Computable fun q : (ℕ × ℕ) × ℕ × ℕ => q.2.1 := Computable.fst.comp Computable.snd
  have hq : Computable fun q : (ℕ × ℕ) × ℕ × ℕ => q.2.2 := Computable.snd.comp Computable.snd
  have hsub : Computable fun q : (ℕ × ℕ) × ℕ × ℕ => q.1.1 - (q.2.1 + 1) :=
    Primrec.nat_sub.to_comp.comp hs (aux_sym_10502 hy (aux_sym_435 1))
  have hβ : Computable fun q : (ℕ × ℕ) × ℕ × ℕ => G (G^[4 * (q.1.1 - (q.2.1 + 1))] q.1.2) :=
    hG.comp (computable_lem_33 hG (aux_sym_828 (aux_sym_435 4) hsub) hb)
  have step : Computable fun q : (ℕ × ℕ) × ℕ × ℕ => aux_sym_7575 (G (G^[4 * (q.1.1 - (q.2.1 + 1))] q.1.2)) (2 * q.2.2) +
      4 * q.2.2 + 2 * G (G (G^[4 * (q.1.1 - (q.2.1 + 1))] q.1.2)) :=
    aux_sym_10502 (aux_sym_10502 (ht.comp hβ (aux_sym_828 (aux_sym_435 2) hq)) (aux_sym_828 (aux_sym_435 4) hq)) (aux_sym_828 (aux_sym_435 2) (hG.comp hβ))
  have base : Computable fun a : ℕ × ℕ => G (G^[4 * a.1] a.2) :=
    hG.comp (computable_lem_33 hG (aux_sym_828 (aux_sym_435 4) Computable.fst) Computable.snd)
  refine Computable₂.mk ((Computable.nat_rec (h := fun (a : ℕ × ℕ) (p : ℕ × ℕ) =>
    aux_sym_7575 (G (G^[4 * (a.1 - (p.1 + 1))] a.2)) (2 * p.2) + 4 * p.2 + 2 * G (G (G^[4 * (a.1 - (p.1 + 1))] a.2)))
    Computable.fst base step.to₂).of_eq fun a => (key a.1 a.2 a.1 le_rfl).trans ?_)
  rw [Nat.sub_self, Nat.mul_zero, Function.iterate_zero_apply]

theorem computable_lem_761 : Computable auxDef_3428 ∧ Computable AuxNs3106.auxDef_3957 ∧
    Computable AuxNs279.auxDef_12750 ∧ Computable auxDef_9888 ∧ Computable IntermediateFieldMvpolyNs51.auxDef_1975 ∧
    Computable AuxNs2154.auxDef_3344 ∧ Computable IntermediateFieldMvpolyNs67.auxDef_7805 ∧
    Computable IntermediateFieldDerivationNs35.auxDef_532 ∧ Computable auxDef_4738 ∧ Computable auxDef_5330 ∧ Computable auxDef_7229 := by
  delta auxDef_3428 AuxNs3106.auxDef_3957 AuxNs279.auxDef_12750 AuxNs279.auxDef_1392 AuxNs279.auxDef_3870
    AuxNs279.auxDef_3549 AuxNs279.auxDef_11136 auxDef_9888 IntermediateFieldMvpolyNs51.auxDef_1975 AuxNs2154.auxDef_3344
    AuxNs2154.auxDef_10155 AuxNs2154.auxDef_562 AuxNs2154.auxDef_8271
    AuxNs2154.auxDef_4348 IntermediateFieldMvpolyNs67.auxDef_7805 IntermediateFieldMvpolyNs67.auxDef_12393
    IntermediateFieldMvpolyNs67.auxDef_13615 IntermediateFieldDerivationNs35.auxDef_532 IntermediateFieldDerivationNs35.auxDef_7262 IntermediateFieldDerivationNs35.auxDef_11547 IntermediateFieldDerivationNs35.auxDef_8585
    IntermediateFieldDerivationNs35.auxDef_8690 auxDef_4738 auxDef_7229 auxDef_5330 auxDef_9015
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  repeat' first
    | with_reducible exact aux_lem_27408
    | with_reducible exact aux_sym_435 _
    | with_reducible apply aux_sym_10502
    | with_reducible apply aux_sym_828
    | with_reducible apply aux_lem_67
    | with_reducible apply computable_lem_847

theorem computable_lem_791 : Computable auxDef_5837 := by
  obtain ⟨-, -, -, hP, hI, hE, hC, hF, hS, hN, -⟩ := computable_lem_761
  have field : Computable (IntermediateFieldMvpolyNs51.auxDef_10407 auxDef_9888) := aux_sym_10502 ((computable_finset_mem_lem_3 hP).comp hI) hI
  have values : Computable auxDef_1087 := hF.comp (aux_sym_10502 (aux_sym_10502 (aux_sym_828 (aux_sym_435 2) aux_lem_27408) (aux_sym_435 1)) hS)
  have u₁ : Computable fun b => auxDef_1087 b + 2 * b + 2 := aux_sym_10502 (aux_sym_10502 values (aux_sym_828 (aux_sym_435 2) aux_lem_27408)) (aux_sym_435 2)
  have aux_sym_2424 := aux_sym_10502 (hF.comp u₁) u₁
  have family : Computable (IntermediateFieldMvpolyNs19.auxDef_5779 IntermediateFieldDerivationNs35.auxDef_532 auxDef_1087) := aux_sym_10502 (hF.comp aux_sym_2424) aux_sym_2424
  have v₀ : Computable fun b : ℕ => 2 * (b * b + b) := aux_sym_828 (aux_sym_435 2) (aux_sym_10502 (aux_sym_828 aux_lem_27408 aux_lem_27408) aux_lem_27408)
  have v₁ := aux_sym_10502 (aux_sym_10502 aux_lem_27408 v₀) (aux_sym_828 aux_lem_27408 v₀)
  have v₂ := aux_sym_10502 (hC.comp v₁) v₁
  have v₃ : Computable fun b : ℕ => b + 1 := aux_sym_10502 aux_lem_27408 (aux_sym_435 1)
  have rep : Computable (auxDef_6040 IntermediateFieldMvpolyNs67.auxDef_7805) :=
    aux_sym_828 v₃ (aux_sym_828 v₃ (aux_sym_10502 v₂ (aux_sym_828 aux_lem_27408 (hC.comp v₂))))
  have parts : Computable (auxDef_9245 (IntermediateFieldMvpolyNs51.auxDef_10407 auxDef_9888) AuxNs2154.auxDef_3344
      IntermediateFieldMvpolyNs67.auxDef_7805) := aux_sym_10502 (aux_sym_10502 (aux_sym_10502 (aux_sym_10502 field hE) rep) values) family
  delta auxDef_5837
  generalize auxDef_9245 (IntermediateFieldMvpolyNs51.auxDef_10407 auxDef_9888) AuxNs2154.auxDef_3344
    IntermediateFieldMvpolyNs67.auxDef_7805 = G at parts ⊢
  have step : Computable (auxDef_8440 G) := aux_sym_10502 aux_lem_27408 parts
  exact aux_sym_10502 (step.comp (aux_sym_10502 (step.comp (step.comp (step.comp step))) hN)) (computable_lem_847 (aux_sym_10502 parts aux_lem_27408))

theorem computable_lem_562 {aux_sym_10288 : ℕ → ℕ} {aux_sym_7575 : ℕ → ℕ → ℕ} (hk : Computable aux_sym_10288) (ht : Computable₂ aux_sym_7575) :
    Computable₂ (auxDef_13638 aux_sym_10288 aux_sym_7575) := by
  obtain ⟨aux_sym_5944, hH, hD, -, -, -, -, -, -, -, hF⟩ := computable_lem_761
  have hG : Computable (auxDef_2302 AuxNs279.auxDef_12750 AuxNs3106.auxDef_3957 auxDef_5837
      fun b => aux_sym_10288 (auxDef_7229 b)) :=
    computable_finset_mem_lem_3 (aux_sym_10502 (aux_sym_10502 (aux_sym_10502 (aux_sym_10502 (aux_sym_10502 hD aux_sym_5944) hH) computable_lem_791) (hk.comp hF))
      (aux_sym_828 (aux_sym_435 100) (aux_lem_67 (aux_sym_10502 aux_lem_27408 (aux_sym_435 1)) (aux_sym_435 5))))
  have hF₁ : Computable fun p : ℕ × ℕ => auxDef_7229 p.1 := hF.comp Computable.fst
  have hT : Computable₂ fun b m => 2 * auxDef_7485 auxDef_7229 aux_sym_7575 b m :=
    Computable₂.mk (aux_sym_828 (aux_sym_435 2) (aux_sym_828 (aux_sym_10502 (ht.comp hF₁ Computable.snd) (aux_sym_435 1)) hF₁))
  have hb : Computable fun p : ℕ × ℕ => p.1 + 2 * p.2 + 5 :=
    aux_sym_10502 (aux_sym_10502 Computable.fst (aux_sym_828 (aux_sym_435 2) Computable.snd)) (aux_sym_435 5)
  exact Computable₂.mk ((computable_lem_628 hG hT).comp Computable.fst hb)

theorem of_computable_lem_44 {aux_sym_10288 : ℕ → ℕ} {aux_sym_7575 : ℕ → ℕ → ℕ} (hV : AuxNs3934 aux_sym_10288 aux_sym_7575) (hk : Computable aux_sym_10288)
    (ht : Computable₂ aux_sym_7575) : aux_sym_4157.computableDef_48 :=
  ⟨auxDef_13638 aux_sym_10288 aux_sym_7575, computable_lem_562 hk ht, aux_lem_30902 hV⟩

end aux_sym_5167.aux_sym_10678.AuxNs239
