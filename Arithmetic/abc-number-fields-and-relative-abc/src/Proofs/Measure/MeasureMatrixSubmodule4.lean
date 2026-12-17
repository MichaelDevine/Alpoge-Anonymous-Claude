module

public import Proofs.Measure.MeasureMatrixFinrankLe
public import Proofs.Measure.MeasureFilterNnreal7

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355
variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {j : ℕ}

namespace aux_sym_7945
def aux_sym_283 (G : aux_sym_6687 W j) (c : Prop) [Decidable c] : aux_sym_6687 W (j + 1) := fun L => if c then auxDef_6216 G L else G.up (j + 1) L
theorem finset_eq_lem_14 (G : aux_sym_6687 W j) (g : aux_sym_2902 p j) (s : Finset ℕ) (d : ℕ) :
    finsetDef_130 G g s d = aux_sym_4518 (Finset.range d) fun l => aux_sym_283 G (l ∈ s) (aux_sym_9634 (aux_sym_53 g l)) := rfl
theorem aux_eq_lem_13372 (G : aux_sym_6687 W j) {c : Prop} [Decidable c] (hc : c) : aux_sym_283 G c = auxDef_6216 G := funext fun _ => ite_eq_left hc
theorem aux_eq_lem_297 (G : aux_sym_6687 W j) {c : Prop} [Decidable c] (hc : ¬c) : aux_sym_283 G c = G.up (j + 1) :=
  funext fun _ => ite_eq_right hc

theorem aux_lem_5230 (g : aux_sym_2902 p j) (l : ℕ) : AuxNs2909 (aux_sym_9634 (aux_sym_53 g l)) := aux_lem_17204 (aux_ne_zero_lem_581 g l)
theorem aux_lem_21082 (g : aux_sym_2902 p j) (s : Finset ℕ) : AuxNs2970 fun i : s => aux_sym_9634 (aux_sym_53 g i) :=
  (aux_iff_lem_1763.1 (aux_lem_14047 g (Function.Embedding.subtype (· ∈ s)))).2
theorem finset_lem_27 {σ Γ : Type} [Fintype σ] [DecidableEq σ] [Fintype Γ] {E : σ → aux_sym_1797 → Γ}
    (hE : AuxNs2909 fun ω α => E α ω) : AuxNs2970 fun i : (Finset.univ : Finset σ) => E i :=
  (aux_iff_lem_1763.1 (hE.comp (aux_lem_18682 (Equiv.arrowCongr (Equiv.subtypeUnivEquiv Finset.mem_univ).symm
    (Equiv.refl Γ))))).2
theorem aux_lem_21941 {σ Γ : Type} [Fintype σ] [DecidableEq σ] [Fintype Γ] [AddCommGroup Γ] {E : σ → aux_sym_1797 → Γ}
    (hE : AuxNs2909 fun ω α => E α ω) {a b : σ} (hab : a ≠ b) : AuxNs2909 (aux_sym_352 (E a) (E b)) :=
  hE.comp (aux_lem_30302 ((Pi.evalAddMonoidHom (fun _ => Γ) a).prod (Pi.evalAddMonoidHom (fun _ => Γ) b))
    fun x => ⟨Function.update (fun _ => x.2) a x.1, by simp [hab.symm]⟩)
theorem aux_lem_19530 {σ Γ : Type} [Fintype σ] [DecidableEq σ] [Fintype Γ] {E : σ → aux_sym_1797 → Γ}
    (hE : AuxNs2909 fun ω α => E α ω) (a : σ) (φ : (σ → Γ) → Γ)
    (hφ : ∀ v w, (∀ i ≠ a, v i = w i) → φ v = φ w → v a = w a) :
    AuxNs2909 fun ω α => Function.update E a (fun ω => φ fun β => E β ω) α ω := by
  have inj : Function.Injective fun v : σ → Γ => Function.update v a (φ v) := fun v w e => by
    have off : ∀ i ≠ a, v i = w i := fun i hi => by simpa [hi] using congrFun e i
    funext i
    rcases eq_or_ne i a with rfl | hi
    exacts [hφ v w off (by simpa using congrFun e i), off i hi]
  convert hE.comp (aux_lem_18682 (Equiv.ofBijective _ (Finite.injective_iff_bijective.1 inj))) using 3 with ω α
  rcases eq_or_ne α a with rfl | hα
  · simp
  · simp [hα]

theorem aux_lem_17585 {q : ℕ} (ι : ℕ ↪ ℕ) {σ : Type} [Fintype σ] (c : σ → ZMod q) (a : σ → ℕ →₀ ZMod q) :
    aux_sym_198 q ι (∑ β, c β • a β) = aux_sym_378 c fun β => aux_sym_198 q ι (a β) := by
  classical
  funext ω
  rw [aux_sym_378]
  induction (Finset.univ : Finset σ) using Finset.induction_on with
  | empty => simp [aux_sym_198]
  | insert b s hb ih => rw [Finset.sum_insert hb, Finset.sum_insert hb, aux_lem_32335, aux_eq_lem_4425, ← ih]
theorem eq_of_matrix_lem_61 {R σ : Type} [CommRing R] [Fintype σ] [DecidableEq σ] (M : Matrix σ σ R) (E : σ → aux_sym_1797 → R)
    (a : σ) (r : σ → R) :
    (fun α => aux_sym_378 (M.updateRow a r α) E) = Function.update (fun α => aux_sym_378 (M α) E) a (aux_sym_378 r E) := by
  funext α
  rcases eq_or_ne α a with rfl | hα
  · simp
  · simp [hα]

variable [W.IsDense] {D : AuxNs413 W} {η l : ℝ} (h : aux_sym_5591 p η l) {G : aux_sym_6687 W j} (hG : aux_sym_8606 D η l j G)
  {c c' : Prop} [Decidable c] [Decidable c'] {L L' : aux_sym_1797 → ZMod (p ^ (j + 1))}
include h hG
theorem aux_lem_14732 : AuxStruct273 (aux_sym_283 G c) := by
  by_cases hc : c
  exacts [aux_eq_lem_13372 G hc ▸ hG.aux_sym_7143 h, aux_eq_lem_297 G hc ▸ (hG.zmod_lt_lem_8 h j.le_succ).1]
theorem aux_eq_lem_12475 (β : (ZMod (p ^ (j + 1)))ˣ) (hL : AuxNs2909 L) : aux_sym_283 G c (fun ω => β * L ω) = aux_sym_283 G c L := by
  by_cases hc : c
  exacts [aux_eq_lem_13372 G hc ▸ hG.aux_lem_22668 h β hL, aux_eq_lem_297 G hc ▸ (hG.zmod_lt_lem_8 h j.le_succ).2.2.2.1 β L hL]
theorem aux_sym_3047 (hc : c → c') : Le (aux_sym_283 G c) (aux_sym_283 G c') := by
  by_cases h₁ : c
  · rw [aux_eq_lem_13372 G h₁, aux_eq_lem_13372 G (hc h₁)]
    exact hG.aux_sym_8879 h
  by_cases h₂ : c'
  · rw [aux_eq_lem_297 G h₁, aux_eq_lem_13372 G h₂]
    exact hG.aux_sym_3049
  · rw [aux_eq_lem_297 G h₁, aux_eq_lem_297 G h₂]
    exact (hG.zmod_lt_lem_8 h j.le_succ).2.1
theorem aux_lem_1019 : Le (aux_sym_283 G c) (aux_sym_9505 W) := by
  by_cases hc : c
  exacts [aux_eq_lem_13372 G hc ▸ hG.aux_sym_3726 h, aux_eq_lem_297 G hc ▸ (hG.zmod_lt_lem_8 h j.le_succ).2.2.1]
theorem aux_eq_lem_2497 (hL : AuxNs2909 (aux_sym_352 L L')) :
    aux_sym_283 G c (fun ω => L ω + p * L' ω) ⊞₂ aux_sym_283 G c' L' = aux_sym_283 G c L ⊞₂ aux_sym_283 G c' L' := by
  by_cases hc : c → c'
  · simpa only [nsmul_eq_mul] using (aux_sym_3047 h hG hc).aux_lem_143 (aux_lem_14732 h hG).eqv (aux_lem_14732 h hG).eqv p hL
  · rw [aux_eq_lem_13372 G (Classical.not_imp.1 hc).1, aux_eq_lem_297 G (Classical.not_imp.1 hc).2]
    exact hG.aux_sym_2203 h hL
theorem aux_lem_10371 (hL : AuxNs2909 L) : AuxNs3846 (aux_sym_283 G c L) ∧ aux_sym_34 L (aux_sym_283 G c L) := ⟨(aux_lem_14732 h hG).aux_sym_3123 L hL, (aux_lem_14732 h hG).eqv.aux_sym_35 hL⟩

theorem finset_of_zmod_lem {σ : Type} [Fintype σ] [DecidableEq σ] (s : Finset σ) {E : σ → aux_sym_1797 → ZMod (p ^ (j + 1))}
    (hE : AuxNs2909 fun ω α => E α ω) {a b : σ} (hab : a ≠ b) (m : ZMod (p ^ (j + 1)))
    (e : aux_sym_283 G (a ∈ s) (fun ω => E a ω + m * E b ω) ⊞₂ aux_sym_283 G (b ∈ s) (E b) = aux_sym_283 G (a ∈ s) (E a) ⊞₂ aux_sym_283 G (b ∈ s) (E b))
    {E' : σ → aux_sym_1797 → ZMod (p ^ (j + 1))} (h_step_42058 : E' = Function.update E a fun ω => E a ω + m * E b ω) :
    AuxNs2909 (fun ω α => E' α ω) ∧
      aux_sym_4518 Finset.univ (fun α => aux_sym_283 G (α ∈ s) (E' α)) = aux_sym_4518 Finset.univ fun α => aux_sym_283 G (α ∈ s) (E α) := by
  have u : AuxNs2909 fun ω α => E' α ω :=
    h_step_42058 ▸ aux_lem_19530 hE a (fun v => v a + m * v b) fun v w off e => by simpa [off b hab.symm] using e
  have flat : ∀ {E : σ → aux_sym_1797 → ZMod (p ^ (j + 1))}, AuxNs2909 (fun ω α => E α ω) →
      AuxNs3828 Finset.univ fun α => aux_sym_283 G (α ∈ s) (E α) := fun hE =>
    aux_lem_18019 (finset_lem_27 hE) fun α _ => aux_lem_10371 h hG ((aux_iff_lem_1763.1 hE).1 α)
  refine ⟨u, ?_⟩
  rw [(flat u).aux_eq_lem_7357 (Finset.mem_univ a) (Finset.mem_univ b) hab,
    (flat hE).aux_eq_lem_7357 (Finset.mem_univ a) (Finset.mem_univ b) hab, h_step_42058, Function.update_self,
    Function.update_of_ne hab.symm, e]
  refine congrArg _ (aux_eq_lem_11186 fun α hα => ?_)
  rw [Function.update_of_ne (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hα))]

theorem finset_of_matrix_zmod_lem_3 {σ : Type} [Fintype σ] [DecidableEq σ] (s : Finset σ) {E : σ → aux_sym_1797 → ZMod (p ^ (j + 1))}
    (hE : AuxNs2909 fun ω α => E α ω) {M : Matrix σ σ (ZMod (p ^ (j + 1)))} (hM : IsUnit M)
    (hs : ∀ a ∈ s, ∀ b ∉ s, aux_sym_1611 p 0 (M a b) = 0) :
    aux_sym_4518 Finset.univ (fun α => aux_sym_283 G (α ∈ s) (aux_sym_378 (M α) E)) = aux_sym_4518 Finset.univ fun α => aux_sym_283 G (α ∈ s) (E α) := by
  refine (of_matrix_zmod_lem_18 s (fun M => AuxNs2909 (fun ω α => aux_sym_378 (M α) E ω) ∧
    aux_sym_4518 Finset.univ (fun α => aux_sym_283 G (α ∈ s) (aux_sym_378 (M α) E)) = aux_sym_4518 Finset.univ fun α => aux_sym_283 G (α ∈ s) (E α))
    ?_ ?_ ?_ ?_ M hM hs).2
  · have one : ∀ α, aux_sym_378 ((1 : Matrix σ σ (ZMod (p ^ (j + 1)))) α) E = E α := fun α => by
      funext ω
      simp [aux_sym_378, Matrix.one_apply]
    simpa only [one] using ⟨hE, trivial⟩
  · rintro M a β ⟨u, e⟩
    have row : aux_sym_378 ((β : ZMod (p ^ (j + 1))) • M a) E = fun ω => β * aux_sym_378 (M a) E ω := by
      funext ω
      simp [aux_sym_378, Finset.mul_sum, mul_assoc]
    have aux_sym_2698 := eq_of_matrix_lem_61 M E a ((β : ZMod (p ^ (j + 1))) • M a)
    rw [row] at aux_sym_2698
    refine ⟨?_, Eq.trans (aux_eq_lem_11186 fun α _ => ?_) e⟩
    · simpa only [← aux_sym_2698] using aux_lem_19530 u a (fun v => β * v a) fun v w _ e => by simpa using e
    · rw [congrFun aux_sym_2698 α]
      rcases eq_or_ne α a with rfl | hα
      · rw [Function.update_self, aux_eq_lem_12475 h hG β ((aux_iff_lem_1763.1 u).1 α)]
      · rw [Function.update_of_ne hα]
  · rintro M a b hab hs ⟨u, e⟩
    have := finset_of_zmod_lem h hG s u hab 1 (by simpa only [one_mul] using aux_sym_3047 h hG (by tauto) _ _ (aux_lem_21941 u hab))
      ((eq_of_matrix_lem_61 M E a (M a + M b)).trans (congrArg _ (by
        funext ω
        simp [aux_sym_378, add_mul, Finset.sum_add_distrib])))
    exact ⟨this.1, this.2.trans e⟩
  · rintro M a b hab ⟨u, e⟩
    have := finset_of_zmod_lem h hG s u hab p (aux_eq_lem_2497 h hG (aux_lem_21941 u hab))
      ((eq_of_matrix_lem_61 M E a (M a + (p : ZMod (p ^ (j + 1))) • M b)).trans (congrArg _ (by
        funext ω
        simp [aux_sym_378, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc])))
    exact ⟨this.1, this.2.trans e⟩

theorem of_finset_lem_392 (g : aux_sym_2902 p j) (s : Finset ℕ) (c : ℕ → Prop) [DecidablePred c] :
    AuxNs3828 s fun l => aux_sym_283 G (c l) (aux_sym_9634 (aux_sym_53 g l)) :=
  aux_lem_18019 (Z := fun l => aux_sym_9634 (aux_sym_53 g l)) (aux_lem_21082 g s) fun l _ => aux_lem_10371 h hG (aux_lem_5230 g l)

theorem finset_eq_lem_7 (g : aux_sym_2902 p j) (s : Finset ℕ) {d : ℕ} (π : Equiv.Perm (Fin d)) :
    finsetDef_130 G g s d = aux_sym_4518 Finset.univ fun α : Fin d => aux_sym_283 G ((π α : ℕ) ∈ s) (aux_sym_9634 (aux_sym_53 g (π α))) := by
  have e : Finset.univ.map (π.toEmbedding.trans Fin.valEmbedding) = Finset.range d := by
    rw [← Finset.map_map, Finset.map_univ_equiv, Fin.map_valEmbedding_univ, Nat.Iio_eq_range]
  rw [finset_eq_lem_14, ← e]
  exact AuxNs3828.map _ (of_finset_lem_392 h hG g _ _)

theorem eq_of_submodule_zmod_lem_2 {g g' : aux_sym_2902 p j} {s s' : Finset ℕ} {d : ℕ} {AuxStruct50 : Submodule (ZMod p) (auxDef_270 p)}
    (ha : AuxNs464 g s d AuxStruct50) (ha' : AuxNs464 g' s' d AuxStruct50) : finsetDef_130 G g' s' d = finsetDef_130 G g s d := by
  obtain ⟨π, M, hM, hπ, hs, row⟩ := matrix_lem_41 ha ha'
  have := finset_of_matrix_zmod_lem_3 h hG (Finset.univ.filter fun α : Fin d => (α : ℕ) ∈ s) (aux_lem_14047 g Fin.valEmbedding) hM
    fun a ha b hb => hs a b (by simpa using ha) (by simpa using hb)
  rw [finset_eq_lem_7 h hG g' s' π, finset_eq_lem_7 h hG g s 1]
  refine (aux_eq_lem_11186 fun α _ => ?_).trans (this.trans (aux_eq_lem_11186 fun α _ => ?_))
  · simp only [aux_sym_283, hπ, row, aux_sym_9634, aux_lem_17585, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply]
  · exact if_congr (by simp) rfl rfl
end aux_sym_7945
open aux_sym_7945

variable [W.IsDense] {D : AuxNs413 W} {η l : ℝ} (h : aux_sym_5591 p η l) {G : aux_sym_6687 W j} (hG : aux_sym_8606 D η l j G)
  {AuxStruct50 h_step_46006 : Submodule (ZMod p) (auxDef_270 p)} {d : ℕ}
include h hG
theorem aux_eq_lem_9755 {g : aux_sym_2902 p j} {s} (ha : AuxNs464 g s d AuxStruct50) : aux_sym_3952 G AuxStruct50 d = finsetDef_130 G g s d := by
  have ex : ∃ aux_sym_7356 : aux_sym_2902 p j × Finset ℕ, AuxNs464 aux_sym_7356.1 aux_sym_7356.2 d AuxStruct50 := ⟨(g, s), ha⟩
  rw [aux_sym_3952, dite_eq_left ex]
  exact eq_of_submodule_zmod_lem_2 h hG ha ex.choose_spec

end aux_sym_4249.aux_sym_1256
