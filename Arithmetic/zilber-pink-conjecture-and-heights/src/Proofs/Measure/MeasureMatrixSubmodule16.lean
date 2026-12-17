module

public import Proofs.Measure.MeasureMatrixFinrankLe3
public import Proofs.Measure.MeasureFilterNnreal14

namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.aux_sym_7945
export _root_.aux_sym_4249.aux_sym_1256.aux_sym_7945 (AuxNs3828 aux_eq_lem_11186 aux_lem_18019)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.aux_sym_7945
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.aux_sym_7945.AuxNs3828
export _root_.aux_sym_4249.aux_sym_1256.aux_sym_7945.AuxNs3828 (map)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.aux_sym_7945.AuxNs3828
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
export _root_.aux_sym_4249.aux_sym_1256 (aux_lem_30302 of_matrix_zmod_lem_18 aux_iff_lem_1763)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
open _root_.aux_sym_4249 _root_.aux_sym_4249.aux_sym_1256

open aux_sym_10020 AuxNs355

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {j : ℕ}

namespace aux_sym_7945
open _root_.aux_sym_4249.aux_sym_1256.aux_sym_7945

def aux_sym_283 (G : aux_sym_6687 W j) (c : Prop) [Decidable c] : aux_sym_6687 W (j + 1) :=
  fun L => if c then auxDef_6216 G L else G.up (j + 1) L

theorem finset_eq_lem_14 (G : aux_sym_6687 W j) (g : aux_sym_2902 p j) (s : Finset ℕ) (d : ℕ) :
    finsetDef_130 G g s d = aux_sym_4518 (Finset.range d) fun l => aux_sym_283 G (l ∈ s) (aux_sym_9634 (aux_sym_53 g l)) := rfl

theorem aux_eq_lem_13372 (G : aux_sym_6687 W j) {c : Prop} [Decidable c] (hc : c) : aux_sym_283 G c = auxDef_6216 G :=
  funext fun _ => by simp [aux_sym_283, hc]

theorem aux_eq_lem_297 (G : aux_sym_6687 W j) {c : Prop} [Decidable c] (hc : ¬c) : aux_sym_283 G c = G.up (j + 1) :=
  funext fun _ => by simp [aux_sym_283, hc]

theorem aux_lem_5230 (g : aux_sym_2902 p j) (l : ℕ) : AuxNs2909 (aux_sym_9634 (aux_sym_53 g l)) := aux_lem_17204 (aux_ne_zero_lem_581 g l)

theorem aux_lem_21082 (g : aux_sym_2902 p j) (s : Finset ℕ) : AuxNs2970 fun i : s => aux_sym_9634 (aux_sym_53 g i) :=
  (aux_iff_lem_1763.1 (aux_lem_14047 g (Function.Embedding.subtype (· ∈ s)))).2

theorem finset_lem_27 {σ Γ : Type} [Fintype σ] [DecidableEq σ] [Fintype Γ] {E : σ → aux_sym_1797 → Γ}
    (hE : AuxNs2909 fun ω α => E α ω) : AuxNs2970 fun i : (Finset.univ : Finset σ) => E i := by
  obtain ⟨hloc, hpr⟩ := (aux_iff_lem_1763.1 hE).2
  refine ⟨fun i => hloc i, fun c => ?_⟩
  convert hpr fun α => c ⟨α, Finset.mem_univ α⟩ using 1
  · congr 1; funext ω
    exact propext ⟨fun hc α => hc ⟨α, Finset.mem_univ α⟩, fun hc i => hc i⟩
  · exact Fintype.prod_equiv (Equiv.subtypeUnivEquiv Finset.mem_univ) _ _ fun _ => rfl

theorem aux_lem_21941 {σ Γ : Type} [Fintype σ] [DecidableEq σ] [Fintype Γ] [AddCommGroup Γ]
    {E : σ → aux_sym_1797 → Γ} (hE : AuxNs2909 fun ω α => E α ω) {a b : σ} (hab : a ≠ b) :
    AuxNs2909 (aux_sym_352 (E a) (E b)) :=
  hE.comp (aux_lem_30302 ((Pi.evalAddMonoidHom (fun _ => Γ) a).prod (Pi.evalAddMonoidHom _ b))
    fun ⟨u, v⟩ => ⟨Function.update (fun _ => v) a u, by simp [Function.update_of_ne hab.symm]⟩)

theorem aux_lem_19530 {σ Γ : Type} [Fintype σ] [DecidableEq σ] [Fintype Γ] {E : σ → aux_sym_1797 → Γ}
    (hE : AuxNs2909 fun ω α => E α ω) (a : σ) (φ : (σ → Γ) → Γ)
    (hφ : ∀ v w, (∀ i ≠ a, v i = w i) → φ v = φ w → v a = w a) :
    AuxNs2909 fun ω α => Function.update E a (fun ω => φ fun β => E β ω) α ω := by
  let F : (σ → Γ) → (σ → Γ) := fun v => Function.update v a (φ v)
  have hF : Function.Injective F := fun v w hvw => by
    have aux_sym_8036 : ∀ i, i ≠ a → v i = w i := fun i hi => by
      simpa [F, Function.update_of_ne hi] using congrFun hvw i
    funext i
    by_cases hi : i = a
    · subst hi; exact hφ v w aux_sym_8036 (by simpa [F] using congrFun hvw i)
    · exact aux_sym_8036 i hi
  convert hE.comp (aux_lem_18682 (Equiv.ofBijective F (Finite.injective_iff_bijective.1 hF)))
    using 2 with ω
  funext α; by_cases hα : α = a <;> simp [F, hα]

private theorem aux_lem_30312 {Γ : Type} [Fintype Γ] [CommRing Γ] {x y : (aux_sym_1797 → Γ) → W.M.F} (hxy : Le x y)
    {L L' : aux_sym_1797 → Γ} (hL : AuxNs2909 (aux_sym_352 L L')) (k : ℕ) :
    aux_sym_10020.box (x fun ω => L ω + k * L' ω) (y L') = aux_sym_10020.box (x L) (y L') := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hu : AuxNs2909 (aux_sym_352 (fun ω => L ω + k * L' ω) L') := hL.comp (aux_lem_18682
      (⟨fun v : Γ × Γ => (v.1 + k * v.2, v.2), fun v : Γ × Γ => (v.1 - k * v.2, v.2),
        fun v => by simp, fun v => by simp⟩ : Γ × Γ ≃ Γ × Γ))
    rw [← ih, ← hxy _ _ hu]
    congr 2; funext ω; push_cast; ring

theorem aux_lem_17585 {q : ℕ} (ι : ℕ ↪ ℕ) {σ : Type} [Fintype σ] (c : σ → ZMod q)
    (a : σ → ℕ →₀ ZMod q) :
    aux_sym_198 q ι (∑ β, c β • a β) = aux_sym_378 c fun β => aux_sym_198 q ι (a β) := by
  funext ω
  simp only [aux_sym_198, aux_sym_378]
  rw [← Finsupp.sum_finsetSum_index (fun _ => by simp) (fun _ _ _ => by ring)]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [Finsupp.sum_smul_index (fun _ => by simp), Finsupp.mul_sum]
  exact Finsupp.sum_congr fun _ _ => by simp [mul_assoc]

theorem eq_of_matrix_lem_61 {R σ : Type} [CommRing R] [Fintype σ] [DecidableEq σ] (M : Matrix σ σ R)
    (E : σ → aux_sym_1797 → R) (a : σ) (r : σ → R) :
    (fun α => aux_sym_378 (M.updateRow a r α) E) = Function.update (fun α => aux_sym_378 (M α) E) a (aux_sym_378 r E) := by
  funext α; by_cases hα : α = a <;> simp [hα]

variable [W.IsDense] {D : AuxNs413 W} {η l : ℝ} (h : aux_sym_5591 p η l) {G : aux_sym_6687 W j} (hG : aux_sym_8606 D η l j G)
  {c c' : Prop} [Decidable c] [Decidable c'] {L L' : aux_sym_1797 → ZMod (p ^ (j + 1))}

include h hG

theorem aux_lem_14732 : AuxStruct273 (aux_sym_283 G c) :=
  if hc : c then aux_eq_lem_13372 G hc ▸ hG.aux_sym_7143 h else aux_eq_lem_297 G hc ▸ (hG.zmod_lt_lem_8 h (Nat.le_succ j)).1

theorem aux_eq_lem_12475 (β : (ZMod (p ^ (j + 1)))ˣ) (hL : AuxNs2909 L) :
    aux_sym_283 G c (fun ω => β * L ω) = aux_sym_283 G c L :=
  if hc : c then aux_eq_lem_13372 G hc ▸ hG.aux_lem_22668 h β hL
  else aux_eq_lem_297 G hc ▸ (hG.zmod_lt_lem_8 h (Nat.le_succ j)).2.2.2.1 β L hL

theorem aux_sym_3047 (hc : c → c') : Le (aux_sym_283 G c) (aux_sym_283 G c') := by
  by_cases h1 : c
  · rw [aux_eq_lem_13372 G h1, aux_eq_lem_13372 G (hc h1)]; exact hG.aux_sym_8879 h
  · rw [aux_eq_lem_297 G h1]
    by_cases h2 : c'
    · rw [aux_eq_lem_13372 G h2]; exact hG.aux_sym_3049
    · rw [aux_eq_lem_297 G h2]; exact (hG.zmod_lt_lem_8 h (Nat.le_succ j)).2.1

theorem aux_lem_1019 : Le (aux_sym_283 G c) (aux_sym_9505 W) :=
  if hc : c then aux_eq_lem_13372 G hc ▸ hG.aux_sym_3726 h else aux_eq_lem_297 G hc ▸ (hG.zmod_lt_lem_8 h (Nat.le_succ j)).2.2.1

theorem aux_eq_lem_2497 (hL : AuxNs2909 (aux_sym_352 L L')) :
    aux_sym_283 G c (fun ω => L ω + p * L' ω) ⊞₂ aux_sym_283 G c' L' = aux_sym_283 G c L ⊞₂ aux_sym_283 G c' L' := by
  by_cases hc : c
  · by_cases hd : c'
    · exact aux_lem_30312 (aux_sym_3047 h hG (fun _ => hd)) hL p
    · rw [aux_eq_lem_13372 G hc, aux_eq_lem_297 G hd]; exact hG.aux_sym_2203 h hL
  · exact aux_lem_30312 (aux_sym_3047 h hG (fun e => absurd e hc)) hL p

theorem aux_lem_10371 (hL : AuxNs2909 L) : AuxNs3846 (aux_sym_283 G c L) ∧ aux_sym_34 L (aux_sym_283 G c L) :=
  ⟨(aux_lem_14732 h hG).aux_sym_3123 L hL, fun g hg => by rw [(aux_lem_14732 h hG).eqv g L hL, hg]⟩

theorem finset_of_zmod_lem {σ : Type} [Fintype σ] [DecidableEq σ] (s : Finset σ)
    {E : σ → aux_sym_1797 → ZMod (p ^ (j + 1))} (hE : AuxNs2909 fun ω α => E α ω) {a b : σ} (hab : a ≠ b)
    (m : ZMod (p ^ (j + 1)))
    (e : aux_sym_283 G (a ∈ s) (fun ω => E a ω + m * E b ω) ⊞₂ aux_sym_283 G (b ∈ s) (E b) =
      aux_sym_283 G (a ∈ s) (E a) ⊞₂ aux_sym_283 G (b ∈ s) (E b))
    {E' : σ → aux_sym_1797 → ZMod (p ^ (j + 1))}
    (h_step_42058 : E' = Function.update E a fun ω => E a ω + m * E b ω) :
    AuxNs2909 (fun ω α => E' α ω) ∧
      aux_sym_4518 Finset.univ (fun α => aux_sym_283 G (α ∈ s) (E' α)) =
        aux_sym_4518 Finset.univ fun α => aux_sym_283 G (α ∈ s) (E α) := by
  have hU : AuxNs2909 (fun ω α => E' α ω) := h_step_42058 ▸ aux_lem_19530 hE a (fun v => v a + m * v b)
    fun v w aux_sym_8036 hvw => add_right_cancel (aux_sym_8036 b hab.symm ▸ hvw)
  refine ⟨hU, ?_⟩
  have fl : ∀ {F : σ → aux_sym_1797 → _}, (AuxNs2909 fun ω α => F α ω) →
      AuxNs3828 Finset.univ fun α => aux_sym_283 G (α ∈ s) (F α) := fun hF =>
    aux_lem_18019 (finset_lem_27 hF) fun i _ => aux_lem_10371 h hG ((aux_iff_lem_1763.1 hF).1 i)
  rw [(fl hU).aux_eq_lem_7357 (Finset.mem_univ a) (Finset.mem_univ b) hab,
    (fl hE).aux_eq_lem_7357 (Finset.mem_univ a) (Finset.mem_univ b) hab]
  subst h_step_42058
  simp only [Function.update_self, Function.update_of_ne hab.symm]
  rw [e]; congr 1
  exact aux_eq_lem_11186 fun i hi => by simp at hi; simp [Function.update_of_ne hi.2]

theorem finset_of_matrix_zmod_lem_3 {σ : Type} [Fintype σ] [DecidableEq σ] (s : Finset σ)
    {E : σ → aux_sym_1797 → ZMod (p ^ (j + 1))} (hE : AuxNs2909 fun ω α => E α ω)
    {M : Matrix σ σ (ZMod (p ^ (j + 1)))} (hM : IsUnit M)
    (hs : ∀ a ∈ s, ∀ b ∉ s, aux_sym_1611 p 0 (M a b) = 0) :
    aux_sym_4518 Finset.univ (fun α => aux_sym_283 G (α ∈ s) (aux_sym_378 (M α) E)) =
      aux_sym_4518 Finset.univ fun α => aux_sym_283 G (α ∈ s) (E α) := by
  have aux_sym_4866 : ∀ a b, aux_sym_378 (a + b) E = fun ω => aux_sym_378 a E ω + aux_sym_378 b E ω :=
    fun a b => funext fun ω => by simp [aux_sym_378, add_mul, Finset.sum_add_distrib]
  have aux_sym_3983 : ∀ t (a : σ → _), aux_sym_378 (t • a) E = fun ω => t * aux_sym_378 a E ω :=
    fun t a => funext fun ω => by simp [aux_sym_378, Finset.mul_sum, mul_assoc]
  have pre : ∀ (g : Matrix σ σ _) l r (φ : (σ → _) → _)
      (hφ : ∀ v w, (∀ i ≠ l, v i = w i) → φ v = φ w → v l = w l)
      (hw : ∀ ω, φ (fun β => aux_sym_378 (g.updateRow l r β) E ω) = aux_sym_378 (g l) E ω),
      (AuxNs2909 fun ω α => aux_sym_378 (g.updateRow l r α) E ω) → AuxNs2909 fun ω α => aux_sym_378 (g α) E ω := by
    intro g l r φ hφ hw hn
    convert aux_lem_19530 hn l φ hφ using 2 with ω
    funext α; by_cases hα : α = l <;> simp [hα, hw, Matrix.updateRow_ne]
  have aux_sym_8203 : AuxNs2909 fun ω α => aux_sym_378 (M α) E ω := by
    convert hE.comp (aux_lem_18682 (Matrix.toLinearEquiv' M hM.invertible).toEquiv) using 1
    rfl
  refine of_matrix_zmod_lem_18 s (fun g => (AuxNs2909 fun ω α => aux_sym_378 (g α) E ω) →
      aux_sym_4518 Finset.univ (fun α => aux_sym_283 G (α ∈ s) (aux_sym_378 (g α) E)) =
        aux_sym_4518 Finset.univ fun α => aux_sym_283 G (α ∈ s) (E α))
    (fun _ => aux_eq_lem_11186 fun α _ => by
      rw [show aux_sym_378 ((1 : Matrix σ σ _) α) E = E α from
        funext fun ω => by simp [aux_sym_378, Matrix.one_apply]])
    ?_ ?_ ?_ M hM hs aux_sym_8203
  · intro g l β ih hn
    have hp : AuxNs2909 fun ω α => aux_sym_378 (g α) E ω :=
      pre g l _ (fun v => ↑β⁻¹ * v l)
        (fun v w _ hvw => (Units.mul_right_inj β⁻¹).1 hvw) (fun ω => by simp [aux_sym_3983]) hn
    rw [← ih hp]
    refine aux_eq_lem_11186 fun α _ => ?_
    by_cases hα : α = l
    · subst hα; rw [Matrix.updateRow_self, aux_sym_3983]; exact aux_eq_lem_12475 h hG β ((aux_iff_lem_1763.1 hp).1 α)
    · rw [Matrix.updateRow_ne hα]
  · intro g l l' hll' h_step_22216 ih hn
    have hp : AuxNs2909 fun ω α => aux_sym_378 (g α) E ω :=
      pre g l _ (fun v => v l - v l') (fun v w aux_sym_6589 hvw => sub_left_inj.1 (aux_sym_6589 l' hll'.symm ▸ hvw))
        (fun ω => by simp [Matrix.updateRow_ne hll'.symm, aux_sym_4866]) hn
    rw [← ih hp]
    refine (finset_of_zmod_lem h hG s hp hll' 1 ?_ ?_).2
    · have hle := aux_sym_3047 h hG (G := G) (c := l ∈ s) (c' := l' ∈ s) (by tauto)
      simpa using hle _ _ (aux_lem_21941 hp hll')
    · funext α; by_cases hα : α = l <;> simp [hα, aux_sym_4866, Matrix.updateRow_ne]
  · intro g l l' hll' ih hn
    have hp : AuxNs2909 fun ω α => aux_sym_378 (g α) E ω :=
      pre g l _ (fun v => v l - p * v l')
        (fun v w aux_sym_6589 hvw => sub_left_inj.1 (aux_sym_6589 l' hll'.symm ▸ hvw))
        (fun ω => by simp [Matrix.updateRow_ne hll'.symm, aux_sym_4866, aux_sym_3983]) hn
    rw [← ih hp]
    refine (finset_of_zmod_lem h hG s hp hll' p (aux_eq_lem_2497 h hG (aux_lem_21941 hp hll')) ?_).2
    funext α; by_cases hα : α = l <;> simp [hα, aux_sym_4866, aux_sym_3983, Matrix.updateRow_ne]

theorem of_finset_lem_392 (g : aux_sym_2902 p j) (s : Finset ℕ) (c : ℕ → Prop) [DecidablePred c] :
    AuxNs3828 s fun l => aux_sym_283 G (c l) (aux_sym_9634 (aux_sym_53 g l)) :=
  aux_lem_18019 (aux_lem_21082 g s) fun i _ => aux_lem_10371 h hG (aux_lem_5230 g i)

theorem finset_eq_lem_7 (g : aux_sym_2902 p j) (s : Finset ℕ) {d : ℕ} (π : Equiv.Perm (Fin d)) :
    finsetDef_130 G g s d = aux_sym_4518 Finset.univ fun α : Fin d => aux_sym_283 G ((π α : ℕ) ∈ s) (aux_sym_9634 (aux_sym_53 g (π α))) := by
  have hfl : AuxNs3828 Finset.univ fun α : Fin d => aux_sym_283 G ((α : ℕ) ∈ s) (aux_sym_9634 (aux_sym_53 g α)) :=
    aux_lem_18019 (finset_lem_27 (aux_lem_14047 g Fin.valEmbedding)) fun i _ => aux_lem_10371 h hG (aux_lem_5230 g i)
  have hr : Finset.range d = (Finset.univ : Finset (Fin d)).map Fin.valEmbedding := by ext; simp
  rw [finset_eq_lem_14, hr, AuxNs3828.map _ (of_finset_lem_392 h hG g _ (· ∈ s))]
  have e := AuxNs3828.map (s := Finset.univ)
    (u := fun α : Fin d => aux_sym_283 G ((α : ℕ) ∈ s) (aux_sym_9634 (aux_sym_53 g α)))
    π.toEmbedding (by rw [Finset.map_univ_equiv]; exact hfl)
  rwa [Finset.map_univ_equiv] at e

theorem eq_of_submodule_zmod_lem_2 {g g' : aux_sym_2902 p j} {s s' : Finset ℕ} {d : ℕ} {AuxStruct50 : Submodule (ZMod p) (auxDef_270 p)}
    (ha : AuxNs464 g s d AuxStruct50) (ha' : AuxNs464 g' s' d AuxStruct50) : finsetDef_130 G g' s' d = finsetDef_130 G g s d := by
  obtain ⟨π, M, hM, hπ, hb, hfr⟩ := matrix_lem_41 ha ha'
  have hU := aux_lem_14047 g (Fin.valEmbedding (n := d))
  rw [finset_eq_lem_7 h hG g' s' π, finset_eq_lem_7 h hG g s (Equiv.refl _)]
  have key := finset_of_matrix_zmod_lem_3 h hG (Finset.univ.filter fun α : Fin d => (α : ℕ) ∈ s) hU hM
    (fun a ha b hb' => hb a b (Finset.mem_filter.1 ha).2
      fun h' => hb' (Finset.mem_filter.2 ⟨Finset.mem_univ _, h'⟩))
  refine (aux_eq_lem_11186 fun α _ => ?_).trans (key.trans (aux_eq_lem_11186 fun α _ => ?_))
  · rw [hfr α]; simp only [aux_sym_9634, aux_lem_17585]; simp [aux_sym_283, hπ α]
  · simp [aux_sym_283]; congr

end aux_sym_7945

open aux_sym_7945

variable [W.IsDense] {D : AuxNs413 W} {η l : ℝ} (h : aux_sym_5591 p η l) {G : aux_sym_6687 W j} (hG : aux_sym_8606 D η l j G)
  {AuxStruct50 h_step_46006 : Submodule (ZMod p) (auxDef_270 p)} {d : ℕ}

include h hG

theorem aux_eq_lem_9755 {g : aux_sym_2902 p j} {s} (ha : AuxNs464 g s d AuxStruct50) : aux_sym_3952 G AuxStruct50 d = finsetDef_130 G g s d := by
  rw [aux_sym_3952, dite_cond_eq_true (eq_true ⟨(g, s), ha⟩)]
  exact aux_sym_7945.eq_of_submodule_zmod_lem_2 h hG ha
    (Exists.choose_spec (p := fun aux_sym_7356 : aux_sym_2902 p j × Finset ℕ => AuxNs464 aux_sym_7356.1 aux_sym_7356.2 d AuxStruct50) ⟨(g, s), ha⟩)

end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
