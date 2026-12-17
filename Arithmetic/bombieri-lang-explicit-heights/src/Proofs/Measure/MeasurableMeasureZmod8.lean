module

public import Proofs.Measure.MeasurableMeasureZmod2
public import Proofs.Measure.MeasureMvpolyMatrix8
public import Proofs.ZMod.ZmodPrimeNnreal5

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs4096.AuxNs5507
open aux_sym_3844 AuxStruct26
open aux_sym_10020 aux_sym_4249.aux_sym_1256
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} {n : ℕ} {ζ : AuxNs1028.AuxNs5297 W n} {κ : ℝ}

private def auxDef_10602 (n : ℕ) : aux_sym_788 n → AuxNs4096.aux_sym_9450.aux_sym_384 (AuxNs4096.aux_sym_9450.auxDef_13604 n)
  | none => AuxNs4096.aux_sym_9450.aux_sym_4387 n
  | some q => AuxNs4096.aux_sym_9450.aux_sym_6265 q

private theorem aux_eq_lem_10605 (β : aux_sym_788 n) : (auxDef_10602 n β).1 = (β.aux_sym_73, β.aux_decl_404) := by cases β <;> rfl

private theorem aux_bijective_lem_15 (n : ℕ) : Function.Bijective (auxDef_10602 n) := by
  constructor
  · intro β β' h
    have h' : (β.aux_sym_73, β.aux_decl_404) = (β'.aux_sym_73, β'.aux_decl_404) := by rw [← aux_eq_lem_10605, ← aux_eq_lem_10605, h]
    obtain ⟨hl, hj⟩ := Prod.mk.inj h'
    rcases β with _ | ⟨l, j⟩ <;> rcases β' with _ | ⟨l', j'⟩
    · rfl
    · exact absurd hl.symm (Fin.castSucc_lt_last l').ne
    · exact absurd hl (Fin.castSucc_lt_last l).ne
    · exact congrArg some (Prod.ext (Fin.castSucc_injective _ hl) (Fin.ext hj))
  · rintro ⟨⟨l, j⟩, hj⟩
    induction l using Fin.lastCases with
    | last =>
      have : j = 0 := by simpa [AuxNs4096.aux_sym_9450.auxDef_13604] using hj
      subst this
      exact ⟨none, rfl⟩
    | cast l =>
      have hl : l.castSucc ≠ (6 : Fin 7) := (Fin.castSucc_lt_last l).ne
      exact ⟨some (l, ⟨j, by simpa [AuxNs4096.aux_sym_9450.auxDef_13604, hl] using hj⟩), rfl⟩

theorem aux_lem_31511 (n : ℕ) : ∃ e : AuxNs4096.aux_sym_9450.aux_sym_384 (AuxNs4096.aux_sym_9450.auxDef_13604 n) ≃ aux_sym_788 n, ∀ β, (e β).aux_sym_73 = β.1.1 ∧ (e β).aux_decl_404 = β.1.2 := by
  refine ⟨(Equiv.ofBijective _ (aux_bijective_lem_15 n)).symm, fun β => ?_⟩
  obtain ⟨β, rfl⟩ := (aux_bijective_lem_15 n).2 β
  rw [Equiv.ofBijective_symm_apply_apply, aux_eq_lem_10605]
  exact ⟨rfl, rfl⟩
def aux_decl_23 (n : ℕ) : AuxNs4096.aux_sym_9450.aux_sym_384 (AuxNs4096.aux_sym_9450.auxDef_13604 n) ≃ aux_sym_788 n := (aux_lem_31511 n).choose
theorem aux_lem_1844 (β : AuxNs4096.aux_sym_9450.aux_sym_384 (AuxNs4096.aux_sym_9450.auxDef_13604 n)) : (aux_decl_23 n β).aux_sym_73 = β.1.1 := ((aux_lem_31511 n).choose_spec β).1
theorem aux_eq_lem_10771 (β : AuxNs4096.aux_sym_9450.aux_sym_384 (AuxNs4096.aux_sym_9450.auxDef_13604 n)) : (aux_decl_23 n β).aux_decl_404 = β.1.2 := ((aux_lem_31511 n).choose_spec β).2
def zmodDef_21 (E : AuxStruct196 n → aux_sym_1797 → ZMod (p ^ n)) : AuxNs4096.aux_sym_9450.aux_sym_384 (AuxNs4096.aux_sym_9450.auxDef_13604 n) × Bool → aux_sym_1797 → ZMod (p ^ n) :=
  fun q => E (aux_decl_23 n q.1, q.2)
private def auxDef_3592 (n : ℕ) : AuxNs4096.aux_sym_9450.aux_sym_384 (AuxNs4096.aux_sym_9450.auxDef_13604 n) × Bool ≃ AuxStruct196 n := (aux_decl_23 n).prodCongr (Equiv.refl Bool)
omit [Fact p.Prime] in
private theorem aux_lem_11207 {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] (i : τ ≃ σ)
    {E : σ → aux_sym_1797 → ZMod (p ^ n)} (h : AuxNs2909 fun ω α => E α ω) : AuxNs2909 fun ω α => E (i α) ω :=
  h.comp (aux_lem_18682 (i.symm.arrowCongr (Equiv.refl _)))
theorem of_zmod_lem_225 {E : AuxStruct196 n → aux_sym_1797 → ZMod (p ^ n)} (h : AuxNs2909 fun ω α => E α ω) : AuxNs2909 fun ω α => zmodDef_21 E α ω :=
  aux_lem_11207 (auxDef_3592 n) h
theorem aux_lt_lem_81 (hn : 0 < n) (β : AuxNs4096.aux_sym_9450.aux_sym_384 (AuxNs4096.aux_sym_9450.auxDef_13604 n)) : aux_sym_10603 _ β < n := by
  refine β.2.trans_le ?_
  unfold AuxNs4096.aux_sym_9450.auxDef_13604
  split_ifs
  exacts [hn, le_rfl]
theorem aux_lem_31066 (hn : 0 < n) (l : Fin 7) : ∃ β : AuxNs4096.aux_sym_9450.aux_sym_384 (AuxNs4096.aux_sym_9450.auxDef_13604 n), β.1.1 = l := by
  refine ⟨⟨(l, 0), ?_⟩, rfl⟩
  unfold AuxNs4096.aux_sym_9450.auxDef_13604
  split_ifs
  exacts [one_pos, hn]
theorem nonempty_of_finset_lem_3 (hn : 0 < n) {T : Finset (Fin 7)} (h : T.Nonempty) : (aux_sym_325 (AuxNs4096.aux_sym_9450.auxDef_13604 n) T).Nonempty := by
  obtain ⟨l, hl⟩ := h
  obtain ⟨β, rfl⟩ := aux_lem_31066 hn l
  exact ⟨β, Finset.mem_filter.2 ⟨Finset.mem_univ β, hl⟩⟩
private theorem aux_eq_lem_13941 (T : Finset (Fin 7)) : aux_sym_5 n T = (aux_sym_325 (AuxNs4096.aux_sym_9450.auxDef_13604 n) T).card :=
  (Finset.card_equiv (aux_decl_23 n) fun β => by simp [aux_sym_325, aux_lem_1844]).symm

section Finite
variable {Ω L B : Type} [MeasurableSpace Ω] [aux_sym_7861 L] (C : AuxNs3234 Ω L) {F : B → Set Ω}

private theorem i_inter_eq_of_measurable_finset_lem (hF : ∀ β, MeasurableSet (F β)) (t : Finset B) :
    C.cell (⋂ β ∈ t, F β) = t.inf fun β => C.cell (F β) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using C.fld_1812
  | insert β t _ ih =>
    rw [Finset.set_biInter_insert, C.measurable_fld_2 _ _ (hF β) (t.measurableSet_biInter fun β _ => hF β), ih,
      Finset.inf_insert]

private theorem i_union_eq_of_measurable_finset_lem (hF : ∀ β, MeasurableSet (F β)) (t : Finset B) :
    C.cell (⋃ β ∈ t, F β) = t.sup fun β => C.cell (F β) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using C.aux_eq_lem_8136
  | insert β t _ ih =>
    rw [Finset.set_biUnion_insert, C.measurable_fld_5 _ _ (hF β) (t.measurableSet_biUnion fun β _ => hF β), ih,
      Finset.sup_insert]

variable [Fintype B]

private theorem iff_of_measurable_lem_3 (hF : ∀ β, MeasurableSet (F β)) {S : L} :
    S ≤ C.cell {ω | ∀ β, ω ∈ F β} ↔ ∀ β, S ≤ C.cell (F β) := by
  have e : {ω | ∀ β, ω ∈ F β} = ⋂ β ∈ Finset.univ, F β := by ext ω; simp
  rw [e, i_inter_eq_of_measurable_finset_lem C hF]
  simp

private theorem iff_of_measurable_lem (hF : ∀ β, MeasurableSet (F β)) {S : L} :
    C.cell {ω | ∃ β, ω ∈ F β} ≤ S ↔ ∀ β, C.cell (F β) ≤ S := by
  have e : {ω | ∃ β, ω ∈ F β} = ⋃ β ∈ Finset.univ, F β := by ext ω; simp
  rw [e, i_union_eq_of_measurable_finset_lem C hF]
  simp
end Finite

section AuxNs5246
variable (β : AuxNs4096.aux_sym_9450.aux_sym_384 (AuxNs4096.aux_sym_9450.auxDef_13604 n)) (ω : AuxNs34 (AuxNs4096.aux_sym_9450.aux_sym_384 (AuxNs4096.aux_sym_9450.auxDef_13604 n)))

private theorem nnreal_eq_lem_78 : (Pi.single (aux_decl_23 n β) 1 : aux_sym_788 n → ℝ≥0) ∘ aux_decl_23 n = Pi.single β 1 := by
  ext β'
  simp [Pi.single_apply]

private theorem aux_eq_lem_8677 : aux_sym_378 (Pi.single β 1) (Pi.single β 1) ω = aux_sym_4028 ω β := by
  simp [aux_sym_378, aux_sym_4028, Pi.single_apply, apply_ite NNReal.toReal, Finset.sum_add_distrib]

private theorem aux_eq_lem_1498 : aux_sym_378 0 (Pi.single β 1) ω = (ω β).2 := by
  simp [aux_sym_378, Pi.single_apply, apply_ite NNReal.toReal]

private theorem sum_eq_lem_953 : aux_sym_378 0 1 ω = ∑ β, (ω β).2 := by
  simp [aux_sym_378]
end AuxNs5246

variable {E : AuxStruct196 n → aux_sym_1797 → ZMod (p ^ n)} (d : AuxStruct249 ζ κ (aux_sym_10603 (AuxNs4096.aux_sym_9450.auxDef_13604 n)) (zmodDef_21 E)) (σ : ℝ)
omit [Fact p.Prime] in
private theorem eq_of_zmod_lem_219 (y : aux_sym_3628 (ZMod (p ^ n))) (E : AuxStruct196 n → aux_sym_1797 → ZMod (p ^ n)) :
    aux_sym_53 y E ∘ auxDef_3592 n = zmodDef_134 (fun β => ((y β.1.1).val : ℤ)) (zmodDef_21 E) := by
  funext ⟨β, b⟩
  cases b
  · simp [auxDef_3592, aux_sym_53, zmodDef_134, zmodDef_21, aux_lem_1844]
  · rfl
include d in
theorem of_zmod_lem_41 (x : AuxNs470 (aux_sym_3628 (ZMod (p ^ n))) n) : aux_sym_7011 ζ E σ x =
    d.aux_sym_3431.Y (fun β => ((x.y β.1.1).val : ℤ)) (x.s ∘ aux_decl_23 n) (x.t ∘ aux_decl_23 n) (x.β * σ) := by
  obtain ⟨κ₁, l, hζ⟩ := d.ex.zeta
  have aux_sym_4795 : AuxNs2909 fun ω α => aux_sym_53 x.y E α ω := by
    have h := aux_lem_11207 (auxDef_3592 n).symm (d.aux_lem_10642 fun β => ((x.y β.1.1).val : ℤ))
    simpa only [← eq_of_zmod_lem_219, Function.comp_apply, Equiv.apply_symm_apply] using h
  have sub := hζ.sub (aux_sym_53 x.y E) (auxDef_3592 n).toEmbedding (wt x.s x.t) aux_sym_4795
    fun q hq => absurd ((auxDef_3592 n).surjective q.1) hq
  have weights : (fun q : (AuxNs4096.aux_sym_9450.aux_sym_384 (AuxNs4096.aux_sym_9450.auxDef_13604 n) × Bool) × Fin n => wt x.s x.t (auxDef_3592 n q.1, q.2)) =
      nnrealDef_67 n (aux_sym_10603 _) (x.s ∘ aux_decl_23 n) (x.t ∘ aux_decl_23 n) := by
    funext q
    simp [wt, nnrealDef_67, auxDef_3592, aux_eq_lem_10771]
  rw [Equiv.coe_toEmbedding, eq_of_zmod_lem_219, weights] at sub
  exact congrArg (fun y : W.M.F => y.step (x.β * σ)) sub
private theorem le_of_nnreal_lem_136 (s t : aux_sym_788 n → ℝ≥0) (c : ℝ) :
    aux_sym_7011 ζ E σ ⟨0, s, t, c⟩ = d.aux_sym_3431.C.cell {ω | c * σ ≤ aux_sym_378 (s ∘ aux_decl_23 n) (t ∘ aux_decl_23 n) ω} := by
  rw [of_zmod_lem_41 d, ← d.aux_sym_3431.aux_sym_6181]
  simp only [Pi.zero_apply, ZMod.val_zero, Nat.cast_zero]
  rfl
private theorem aux_le_lem_7349 (β : AuxNs4096.aux_sym_9450.aux_sym_384 (AuxNs4096.aux_sym_9450.auxDef_13604 n)) (α : ℝ) :
    aux_sym_7011 ζ E σ (AuxStruct286.aux_sym_10069 n (aux_decl_23 n β) α) = d.aux_sym_3431.C.cell {ω | α * σ ≤ aux_sym_4028 ω β} := by
  simp only [AuxStruct286.aux_sym_10069, le_of_nnreal_lem_136 d, nnreal_eq_lem_78, aux_eq_lem_8677]
private theorem aux_le_lem_5551 (β : AuxNs4096.aux_sym_9450.aux_sym_384 (AuxNs4096.aux_sym_9450.auxDef_13604 n)) :
    aux_sym_7011 ζ E σ ⟨0, 0, Pi.single (aux_decl_23 n β) 1, 0⟩ = d.aux_sym_3431.C.cell {ω | 0 ≤ (ω β).2} := by
  simp only [le_of_nnreal_lem_136 d, nnreal_eq_lem_78, Pi.zero_comp, aux_eq_lem_1498, zero_mul]
private theorem measurable_le_lem_5 (β : AuxNs4096.aux_sym_9450.aux_sym_384 (AuxNs4096.aux_sym_9450.auxDef_13604 n)) (a : ℝ) : MeasurableSet {ω : AuxNs34 _ | a ≤ aux_sym_4028 ω β} :=
  measurableSet_le measurable_const ((measurable_pi_apply β).comp measurable_lem_27)
private theorem measurable_le_lem_9 (β : AuxNs4096.aux_sym_9450.aux_sym_384 (AuxNs4096.aux_sym_9450.auxDef_13604 n)) : MeasurableSet {ω : AuxNs34 _ | 0 ≤ (ω β).2} :=
  measurableSet_le measurable_const (by fun_prop)

variable {σ} {s : AuxStruct286} {P : aux_sym_5591} (hA : P.A = s.A * σ) (hN : P.N = s.N * σ) (hΔ : P.Δ = s.ε * P.N)
include hA in
theorem aux_sym_2783 : (s.M n).eval (aux_sym_7011 ζ E σ) = d.aux_sym_3431.M P := by
  refine eq_of_forall_le_iff fun S => ?_
  have cell := iff_of_measurable_lem_3 d.aux_sym_3431.C (S := S) fun β => (measurable_le_lem_5 (n := n) β P.A).inter (measurable_le_lem_9 β)
  simp only [d.aux_sym_3431.C.measurable_fld_2 _ _ (measurable_le_lem_5 _ _) (measurable_le_lem_9 _), le_inf_iff] at cell
  refine Iff.trans ?_ cell.symm
  simp only [AuxStruct286.M, aux_sym_7815.eval_iff_of_list_lem, List.forall_mem_map, Finset.mem_toList, Finset.mem_univ, forall_const,
    aux_sym_7815.eval_eq_lem_21, aux_sym_7815.eval_eq_lem_46, le_inf_iff, (aux_decl_23 n).forall_congr_right.symm, aux_le_lem_7349 d, aux_le_lem_5551 d, hA]
  refine and_iff_right_of_imp fun h => ?_
  rw [← (aux_decl_23 n).apply_symm_apply none, aux_le_lem_7349 d]
  exact (h _).1
include hA hN hΔ
theorem aux_sym_2056 : (s.AuxStruct4 n).eval (aux_sym_7011 ζ E σ) = d.aux_sym_3431.AuxStruct4 P := by
  have h_step_41828 : MeasurableSet {ω : AuxNs34 (AuxNs4096.aux_sym_9450.aux_sym_384 (AuxNs4096.aux_sym_9450.auxDef_13604 n)) | ∃ β, P.A + P.Δ ≤ aux_sym_4028 ω β} := by
    rw [Set.ofPred_exists]
    exact .iUnion fun β => measurable_le_lem_5 β _
  have h_step_17084 : MeasurableSet {ω : AuxNs34 (AuxNs4096.aux_sym_9450.aux_sym_384 (AuxNs4096.aux_sym_9450.auxDef_13604 n)) | P.N ≤ ∑ β, (ω β).2} :=
    measurableSet_le measurable_const (by fun_prop)
  have cut : aux_sym_7011 ζ E σ (s.aux_sym_23 n 1 1) = d.aux_sym_3431.C.cell {ω | P.N ≤ ∑ β, (ω β).2} := by
    simp only [AuxStruct286.aux_sym_23, le_of_nnreal_lem_136 d, ← sum_eq_lem_953, one_mul, hN]
    rfl
  have scale : (s.A + s.ε * s.N) * σ = P.A + P.Δ := by rw [hΔ, hA, hN]; ring
  rw [AuxStruct286.AuxStruct4, aux_sym_7815.eval_eq_lem_21, aux_sym_2783 d hA, AuxStruct92.AuxStruct4, aux_sym_5591.aux_sym_2339, d.aux_sym_3431.C.measurable_fld_2 _ _ P.measurable_lem_72 (h_step_41828.union h_step_17084),
    d.aux_sym_3431.C.measurable_fld_5 _ _ h_step_41828 h_step_17084]
  refine congrArg _ (eq_of_forall_ge_iff fun S => ?_)
  rw [sup_le_iff, and_comm]
  refine Iff.trans ?_ (and_congr_right' (iff_of_measurable_lem d.aux_sym_3431.C fun β => measurable_le_lem_5 (n := n) β (P.A + P.Δ)).symm)
  simp only [aux_sym_7815.eval_iff_of_list_lem_2, List.forall_mem_map, Finset.mem_toList, Finset.mem_univ, forall_const, aux_sym_7815.eval_eq_lem_46,
    (aux_decl_23 n).forall_congr_right.symm, aux_le_lem_7349 d, cut, scale]
theorem aux_sym_7982 (z : aux_sym_3628 (ZMod (p ^ n))) (T : Finset (Fin 7)) (θ : ℝ) : (s.S n (.t z T θ)).eval (aux_sym_7011 ζ E σ) =
    d.aux_sym_3431.M P ⊓ d.aux_sym_3431.Y (fun β => ((z β.1.1).val : ℤ)) (aux_sym_4076 (aux_sym_325 _ T)) 0
      ((aux_sym_325 (AuxNs4096.aux_sym_9450.auxDef_13604 n) T).card * P.A - θ * P.N) ⊔ d.aux_sym_3431.AuxStruct4 P := by
  have weight : (fun β : aux_sym_788 n => if β.aux_sym_73 ∈ T then (1 : ℝ≥0) else 0) ∘ aux_decl_23 n = aux_sym_4076 (aux_sym_325 _ T) := by
    funext β
    simp [aux_sym_4076, aux_sym_325, aux_lem_1844]
  have scale : (aux_sym_5 n T * s.A - θ * s.N) * σ = (aux_sym_325 (AuxNs4096.aux_sym_9450.auxDef_13604 n) T).card * P.A - θ * P.N := by
    rw [aux_eq_lem_13941, hA, hN]; ring
  simp only [AuxStruct286.S, aux_sym_7815.eval_eq_lem_45, aux_sym_7815.eval_eq_lem_21, aux_sym_7815.eval_eq_lem_46, aux_sym_2783 d hA, aux_sym_2056 d hA hN hΔ, of_zmod_lem_41 d, AuxStruct286.aux_sym_3679,
    weight, scale, Pi.zero_comp]
theorem aux_sym_2845 (ω : Fin 7 → ℝ≥0) (γ : ℝ) : (s.S n (.c ω γ)).eval (aux_sym_7011 ζ E σ) =
    d.aux_sym_3431.M P ⊓ d.aux_sym_3431.Y 0 0 (fun β => ω β.1.1) (γ * P.N) ⊔ d.aux_sym_3431.AuxStruct4 P := by
  have weight : (fun β : aux_sym_788 n => ω β.aux_sym_73) ∘ aux_decl_23 n = fun β => ω β.1.1 := funext fun β => congrArg ω (aux_lem_1844 β)
  simp only [AuxStruct286.S, aux_sym_7815.eval_eq_lem_45, aux_sym_7815.eval_eq_lem_21, aux_sym_7815.eval_eq_lem_46, aux_sym_2783 d hA, aux_sym_2056 d hA hN hΔ, AuxStruct286.aux_sym_23, le_of_nnreal_lem_136 d,
    d.aux_sym_3431.aux_sym_6181, weight, Pi.zero_comp, hN, mul_assoc]

end aux_sym_4249.AuxNs4096.AuxNs5507
