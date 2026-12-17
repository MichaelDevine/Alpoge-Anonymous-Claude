module

public import Proofs.Measure.MeasurableMeasureSubmodule7
public import Proofs.Measure.MeasureMvpolyMatrix36
public import Proofs.ZMod.ZmodPrimeNnreal42

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs4096.AuxNs5507
open aux_sym_3844 AuxStruct26
open aux_sym_10020 aux_sym_4249.aux_sym_1256
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} {n : ℕ} {ζ : AuxNs1028.AuxNs5297 W n}
  {κ : ℝ}

private def auxDef_10602 (n : ℕ) :
    aux_sym_788 n → AuxNs4096.aux_sym_9450.aux_sym_384 (AuxNs4096.aux_sym_9450.auxDef_13604 n)
  | none => AuxNs4096.aux_sym_9450.aux_sym_4387 n
  | some q => AuxNs4096.aux_sym_9450.aux_sym_6265 q

private theorem aux_eq_lem_10605 (β : aux_sym_788 n) : (auxDef_10602 n β).1 = (β.aux_sym_73, β.aux_decl_404) := by
  cases β <;> rfl
private theorem aux_bijective_lem_15 (n : ℕ) : Function.Bijective (auxDef_10602 n) := by
  refine ⟨fun a b h => ?_, fun ⟨⟨l, k⟩, hk⟩ => ?_⟩
  · have h' := congrArg Subtype.val h
    rw [aux_eq_lem_10605, aux_eq_lem_10605] at h'
    rcases a with _ | ⟨a, i⟩ <;> rcases b with _ | ⟨b, k⟩ <;>
      simp_all [aux_sym_788.aux_sym_73, aux_sym_788.aux_decl_404, Fin.ext_iff, Prod.ext_iff] <;> omega
  by_cases hl : l = 6
  · subst hl
    obtain rfl : k = 0 := by simpa [AuxNs4096.aux_sym_9450.auxDef_13604] using hk
    exact ⟨none, rfl⟩
  exact ⟨some (⟨l, Fin.lt_last_iff_ne_last.2 hl⟩,
    ⟨k, by simpa [AuxNs4096.aux_sym_9450.auxDef_13604, hl] using hk⟩),
    Subtype.ext (by rw [aux_eq_lem_10605]; rfl)⟩
theorem aux_lem_31511 (n : ℕ) :
    ∃ e : AuxNs4096.aux_sym_9450.aux_sym_384 (AuxNs4096.aux_sym_9450.auxDef_13604 n) ≃ aux_sym_788 n,
    ∀ β, (e β).aux_sym_73 = β.1.1 ∧ (e β).aux_decl_404 = β.1.2 := by
  refine ⟨(Equiv.ofBijective _ (aux_bijective_lem_15 n)).symm, fun β => ?_⟩
  have h := aux_eq_lem_10605 ((Equiv.ofBijective _ (aux_bijective_lem_15 n)).symm β)
  rw [Equiv.ofBijective_apply_symm_apply _ (aux_bijective_lem_15 n)] at h
  exact ⟨(congrArg Prod.fst h).symm, (congrArg Prod.snd h).symm⟩
def aux_decl_23 (n : ℕ) : AuxNs4096.aux_sym_9450.aux_sym_384 (AuxNs4096.aux_sym_9450.auxDef_13604 n) ≃ aux_sym_788 n :=
  (aux_lem_31511 n).choose
theorem aux_lem_1844 (β : AuxNs4096.aux_sym_9450.aux_sym_384 (AuxNs4096.aux_sym_9450.auxDef_13604 n)) :
    (aux_decl_23 n β).aux_sym_73 = β.1.1 :=
  ((aux_lem_31511 n).choose_spec β).1
theorem aux_eq_lem_10771 (β : AuxNs4096.aux_sym_9450.aux_sym_384 (AuxNs4096.aux_sym_9450.auxDef_13604 n)) :
    (aux_decl_23 n β).aux_decl_404 = β.1.2 :=
  ((aux_lem_31511 n).choose_spec β).2
def zmodDef_21 (E : AuxStruct196 n → aux_sym_1797 → ZMod (p ^ n)) :
    AuxNs4096.aux_sym_9450.aux_sym_384 (AuxNs4096.aux_sym_9450.auxDef_13604 n) × Bool → aux_sym_1797 → ZMod (p ^ n) :=
  fun q => E (aux_decl_23 n q.1, q.2)
private def auxDef_3592 (n : ℕ) :
    AuxNs4096.aux_sym_9450.aux_sym_384 (AuxNs4096.aux_sym_9450.auxDef_13604 n) × Bool ≃ AuxStruct196 n :=
  (aux_decl_23 n).prodCongr (Equiv.refl Bool)
omit [Fact p.Prime] in
private theorem aux_lem_11207 {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
    (i : τ ≃ σ) {E : σ → aux_sym_1797 → ZMod (p ^ n)} (h : AuxNs2909 fun ω α => E α ω) :
    AuxNs2909 fun ω α => E (i α) ω :=
  h.comp (aux_lem_18682 (i.symm.arrowCongr (Equiv.refl _)))
theorem of_zmod_lem_225 {E : AuxStruct196 n → aux_sym_1797 → ZMod (p ^ n)} (h : AuxNs2909 fun ω α => E α ω) :
    AuxNs2909 fun ω α => zmodDef_21 E α ω :=
  aux_lem_11207 (auxDef_3592 n) h
theorem aux_lt_lem_81 (hn : 0 < n) (β : AuxNs4096.aux_sym_9450.aux_sym_384 (AuxNs4096.aux_sym_9450.auxDef_13604 n)) :
    aux_sym_10603 _ β < n := by
  show β.1.2 < n
  have h := β.2
  unfold AuxNs4096.aux_sym_9450.auxDef_13604 at h
  split_ifs at h <;> omega
theorem aux_lem_31066 (hn : 0 < n) (l : Fin 7) :
    ∃ β : AuxNs4096.aux_sym_9450.aux_sym_384 (AuxNs4096.aux_sym_9450.auxDef_13604 n), β.1.1 = l := by
  refine ⟨⟨(l, 0), ?_⟩, rfl⟩
  show 0 < AuxNs4096.aux_sym_9450.auxDef_13604 n l
  unfold AuxNs4096.aux_sym_9450.auxDef_13604
  split_ifs <;> omega
theorem nonempty_of_finset_lem_3 (hn : 0 < n) {T : Finset (Fin 7)} (h : T.Nonempty) :
    (aux_sym_325 (AuxNs4096.aux_sym_9450.auxDef_13604 n) T).Nonempty := by
  obtain ⟨l, hl⟩ := h
  obtain ⟨β, rfl⟩ := aux_lem_31066 hn l
  exact ⟨β, by simp [aux_sym_325, hl]⟩
private theorem aux_eq_lem_13941 (T : Finset (Fin 7)) :
    aux_sym_5 n T = (aux_sym_325 (AuxNs4096.aux_sym_9450.auxDef_13604 n) T).card := by
  unfold aux_sym_5 aux_sym_325
  refine Finset.card_equiv (aux_decl_23 n).symm fun β => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [← aux_lem_1844 ((aux_decl_23 n).symm β), Equiv.apply_symm_apply]
section Finite
variable {Ω L B : Type} [MeasurableSpace Ω] [aux_sym_7861 L] (C : AuxNs3234 Ω L) {F : B → Set Ω}

variable [Fintype B]

private theorem iff_of_measurable_lem_2 [Nonempty B] {q : B → Ω → Prop} (hq : ∀ β, MeasurableSet {ω | q β ω})
    {S : L} : S ≤ C.cell {ω | ∀ β, q β ω} ↔ ∀ β, S ≤ C.cell {ω | q β ω} := by
  obtain ⟨e, he⟩ := exists_surjective_nat B
  rw [Set.ofPred_forall, ← he.iInter_comp, C.i_inf_i_inter_eq_of_measurable_lem fun k => hq (e k), le_iInf_iff, he.forall]
private theorem iff_of_measurable_lem_4 [Nonempty B] {q : B → Ω → Prop} (hq : ∀ β, MeasurableSet {ω | q β ω})
    {S : L} : C.cell {ω | ∃ β, q β ω} ≤ S ↔ ∀ β, C.cell {ω | q β ω} ≤ S := by
  obtain ⟨e, he⟩ := exists_surjective_nat B
  rw [Set.ofPred_exists, ← he.iUnion_comp, C.i_sup_i_union_eq_of_measurable_lem_3 fun k => hq (e k), iSup_le_iff, he.forall]
end Finite

section AuxNs5246
variable (β : AuxNs4096.aux_sym_9450.aux_sym_384 (AuxNs4096.aux_sym_9450.auxDef_13604 n))
  (ω : AuxNs34 (AuxNs4096.aux_sym_9450.aux_sym_384 (AuxNs4096.aux_sym_9450.auxDef_13604 n)))

private theorem nnreal_eq_lem_78 :
    (Pi.single (aux_decl_23 n β) 1 : aux_sym_788 n → ℝ≥0) ∘ aux_decl_23 n = Pi.single β 1 := by
  funext γ
  simp [Pi.single_apply, (aux_decl_23 n).injective.eq_iff]
private theorem aux_eq_lem_8677 : aux_sym_378 (Pi.single β 1) (Pi.single β 1) ω = aux_sym_4028 ω β := by
  rw [aux_sym_378, Finset.sum_eq_single β (fun b _ hb => by simp [hb]) (by simp)]
  simp [aux_sym_4028]
private theorem aux_eq_lem_1498 : aux_sym_378 0 (Pi.single β 1) ω = (ω β).2 := by
  rw [aux_sym_378, Finset.sum_eq_single β (fun b _ hb => by simp [hb]) (by simp)]
  simp
private theorem sum_eq_lem_953 : aux_sym_378 0 1 ω = ∑ β, (ω β).2 := by
  simp [aux_sym_378]
end AuxNs5246

variable {E : AuxStruct196 n → aux_sym_1797 → ZMod (p ^ n)}
  (d : AuxStruct249 ζ κ (aux_sym_10603 (AuxNs4096.aux_sym_9450.auxDef_13604 n)) (zmodDef_21 E)) (σ : ℝ)
omit [Fact p.Prime] in
private theorem eq_of_zmod_lem_219 (y : aux_sym_3628 (ZMod (p ^ n))) (E : AuxStruct196 n → aux_sym_1797 → ZMod (p ^ n)) :
    aux_sym_53 y E ∘ auxDef_3592 n = zmodDef_134 (fun β => ((y β.1.1).val : ℤ)) (zmodDef_21 E) := by
  funext ⟨β, b⟩
  cases b <;> simp [aux_sym_53, zmodDef_134, zmodDef_21, auxDef_3592, aux_lem_1844]
include d in
theorem of_zmod_lem_41 (x : AuxNs470 (aux_sym_3628 (ZMod (p ^ n))) n) : aux_sym_7011 ζ E σ x =
    d.aux_sym_3431.Y (fun β => ((x.y β.1.1).val : ℤ)) (x.s ∘ aux_decl_23 n) (x.t ∘ aux_decl_23 n) (x.β * σ) := by
  obtain ⟨_, _, zeta⟩ := d.ex.zeta
  refine congrArg (fun y : W.M.F => y.step (x.β * σ)) (Eq.trans ?_ (zeta.sub _
    (auxDef_3592 n).symm.toEmbedding _ (d.aux_lem_10642 _) fun q hq => (hq ⟨auxDef_3592 n q.1, by simp⟩).elim).symm)
  congr 1
  · rw [Equiv.coe_toEmbedding, ← eq_of_zmod_lem_219 x.y E, Function.comp_assoc, Equiv.self_comp_symm,
      Function.comp_id]
  · funext ⟨⟨β, b⟩, k⟩
    simp [wt, nnrealDef_67, auxDef_3592, aux_sym_10603, ← aux_eq_lem_10771]
private theorem le_of_nnreal_lem_136 (s t : aux_sym_788 n → ℝ≥0) (c : ℝ) :
    aux_sym_7011 ζ E σ ⟨0, s, t, c⟩ = d.aux_sym_3431.C.cell {ω | c * σ ≤ aux_sym_378 (s ∘ aux_decl_23 n) (t ∘ aux_decl_23 n) ω} := by
  rw [of_zmod_lem_41 d, ← d.aux_sym_3431.aux_sym_6181]
  congr 1
  funext β
  simp
private theorem aux_le_lem_7349 (β : AuxNs4096.aux_sym_9450.aux_sym_384 (AuxNs4096.aux_sym_9450.auxDef_13604 n))
    (α : ℝ) :
    aux_sym_7011 ζ E σ (AuxStruct286.aux_sym_10069 n (aux_decl_23 n β) α) = d.aux_sym_3431.C.cell {ω | α * σ ≤ aux_sym_4028 ω β} := by
  rw [AuxStruct286.aux_sym_10069, le_of_nnreal_lem_136 d, nnreal_eq_lem_78]
  simp only [aux_eq_lem_8677]
private theorem aux_le_lem_5551 (β : AuxNs4096.aux_sym_9450.aux_sym_384 (AuxNs4096.aux_sym_9450.auxDef_13604 n)) :
    aux_sym_7011 ζ E σ ⟨0, 0, Pi.single (aux_decl_23 n β) 1, 0⟩ = d.aux_sym_3431.C.cell {ω | 0 ≤ (ω β).2} := by
  rw [le_of_nnreal_lem_136 d, nnreal_eq_lem_78]
  simp only [Pi.zero_comp, zero_mul, aux_eq_lem_1498]
private theorem measurable_le_lem_5 (β : AuxNs4096.aux_sym_9450.aux_sym_384 (AuxNs4096.aux_sym_9450.auxDef_13604 n))
    (a : ℝ) :
    MeasurableSet {ω : AuxNs34 _ | a ≤ aux_sym_4028 ω β} :=
  measurableSet_le measurable_const (by unfold aux_sym_4028; fun_prop)
private theorem measurable_le_lem_9 (β : AuxNs4096.aux_sym_9450.aux_sym_384 (AuxNs4096.aux_sym_9450.auxDef_13604 n)) :
    MeasurableSet {ω : AuxNs34 _ | 0 ≤ (ω β).2} :=
  measurableSet_le measurable_const (by fun_prop)
variable {σ} {s : AuxStruct286} {P : aux_sym_5591} (hA : P.A = s.A * σ) (hN : P.N = s.N * σ)
  (hΔ : P.Δ = s.ε * P.N)
include hA in
theorem aux_sym_2783 : (s.M n).eval (aux_sym_7011 ζ E σ) = d.aux_sym_3431.M P := by
  have key : ∀ β, aux_sym_7011 ζ E σ (AuxStruct286.aux_sym_10069 n (aux_decl_23 n β) s.A) ⊓ aux_sym_7011 ζ E σ
      ⟨0, 0, Pi.single (aux_decl_23 n β) 1, 0⟩ =
      d.aux_sym_3431.C.cell {ω | P.A ≤ aux_sym_4028 ω β ∧ 0 ≤ (ω β).2} := fun β => by
    rw [aux_le_lem_7349 d, aux_le_lem_5551 d, ← d.aux_sym_3431.C.measurable_fld_2 _ _ (measurable_le_lem_5 β _) (measurable_le_lem_9 β), hA]
    rfl
  have := (aux_decl_23 n).nonempty
  refine eq_of_forall_le_iff fun S => ?_
  unfold AuxStruct92.M aux_sym_5591.aux_sym_2331
  rw [iff_of_measurable_lem_2 _ ?_]
  · simp only [AuxStruct286.M, aux_sym_7815.eval_iff_of_list_lem, List.forall_mem_map, Finset.mem_toList, Finset.mem_univ,
      true_implies, aux_sym_7815.eval_eq_lem_21, aux_sym_7815.eval_eq_lem_46, ← key]
    refine ⟨fun h β => h.2 _, fun h => ⟨?_, fun b => ?_⟩⟩
    · simpa only [Equiv.apply_symm_apply] using (le_inf_iff.1 (h ((aux_decl_23 n).symm none))).1
    · simpa only [Equiv.apply_symm_apply] using h ((aux_decl_23 n).symm b)
  exact fun β => (measurable_le_lem_5 β _).inter (measurable_le_lem_9 β)
include hA hN hΔ
theorem aux_sym_2056 : (s.AuxStruct4 n).eval (aux_sym_7011 ζ E σ) = d.aux_sym_3431.AuxStruct4 P := by
  have := (aux_decl_23 n).nonempty
  have h_step_26491 : aux_sym_7011 ζ E σ (s.aux_sym_23 n 1 1) = d.aux_sym_3431.C.cell {ω | P.N ≤ ∑ β, (ω β).2} := by
    rw [AuxStruct286.aux_sym_23, le_of_nnreal_lem_136 d, hN, one_mul]
    congr 1; ext ω; simp [aux_sym_378]
  have hvol : ∀ β, aux_sym_7011 ζ E σ (AuxStruct286.aux_sym_10069 n (aux_decl_23 n β) (s.A + s.ε * s.N)) =
      d.aux_sym_3431.C.cell {ω | P.A + P.Δ ≤ aux_sym_4028 ω β} := fun β => by
    rw [aux_le_lem_7349 d, hΔ, hA, hN, show (s.A + s.ε * s.N) * σ = s.A * σ + s.ε * (s.N * σ) by ring]
  rw [AuxStruct286.AuxStruct4, aux_sym_7815.eval_eq_lem_21, aux_sym_2783 d hA, AuxStruct92.AuxStruct4, aux_sym_5591.aux_sym_2339,
    d.aux_sym_3431.C.measurable_fld_2 _ _ P.measurable_lem_72 (.union ?_ ?_), d.aux_sym_3431.C.measurable_fld_5 _ _ ?_ ?_]
  · refine congrArg₂ (· ⊓ ·) rfl (eq_of_forall_ge_iff fun S => ?_)
    rw [aux_sym_7815.eval_iff_of_list_lem_2, sup_le_iff, iff_of_measurable_lem_4 _ fun β => measurable_le_lem_5 β (P.A + P.Δ)]
    simp only [aux_sym_7815.eval_eq_lem_46, List.forall_mem_map, Finset.mem_toList, Finset.mem_univ, true_implies,
      h_step_26491, ← hvol]
    refine and_comm.trans (and_congr_left' ⟨fun h β => h _, fun h b => ?_⟩)
    simpa only [Equiv.apply_symm_apply] using h ((aux_decl_23 n).symm b)
  all_goals first
    | exact measurableSet_le measurable_const (by fun_prop)
    | (rw [Set.ofPred_exists]; exact .iUnion fun β => measurable_le_lem_5 β _)
theorem aux_sym_7982 (z : aux_sym_3628 (ZMod (p ^ n))) (T : Finset (Fin 7)) (θ : ℝ) :
    (s.S n (.t z T θ)).eval (aux_sym_7011 ζ E σ) =
    d.aux_sym_3431.M P ⊓ d.aux_sym_3431.Y (fun β => ((z β.1.1).val : ℤ)) (aux_sym_4076 (aux_sym_325 _ T)) 0
      ((aux_sym_325 (AuxNs4096.aux_sym_9450.auxDef_13604 n) T).card * P.A - θ * P.N) ⊔ d.aux_sym_3431.AuxStruct4 P := by
  rw [AuxStruct286.S, aux_sym_7815.eval_eq_lem_45, aux_sym_7815.eval_eq_lem_21, aux_sym_7815.eval_eq_lem_46, aux_sym_2783 d hA, aux_sym_2056 d hA hN hΔ,
    AuxStruct286.aux_sym_3679, of_zmod_lem_41 d]
  refine congrArg (d.aux_sym_3431.M P ⊓ · ⊔ d.aux_sym_3431.AuxStruct4 P) ?_
  congr 1 <;> first
    | rfl
    | (funext β; simp [aux_sym_4076, aux_sym_325, aux_lem_1844])
    | (dsimp only; rw [aux_eq_lem_13941, hA, hN]; ring)
theorem aux_sym_2845 (ω : Fin 7 → ℝ≥0) (γ : ℝ) : (s.S n (.c ω γ)).eval (aux_sym_7011 ζ E σ) =
    d.aux_sym_3431.M P ⊓ d.aux_sym_3431.Y 0 0 (fun β => ω β.1.1) (γ * P.N) ⊔ d.aux_sym_3431.AuxStruct4 P := by
  rw [AuxStruct286.S, aux_sym_7815.eval_eq_lem_45, aux_sym_7815.eval_eq_lem_21, aux_sym_7815.eval_eq_lem_46, aux_sym_2783 d hA, aux_sym_2056 d hA hN hΔ,
    AuxStruct286.aux_sym_23, of_zmod_lem_41 d]
  refine congrArg (d.aux_sym_3431.M P ⊓ · ⊔ d.aux_sym_3431.AuxStruct4 P) ?_
  congr 1 <;> first
    | rfl
    | (funext β; simp [aux_lem_1844])
    | (dsimp only; rw [hN]; ring)
end aux_sym_4249.AuxNs4096.AuxNs5507
