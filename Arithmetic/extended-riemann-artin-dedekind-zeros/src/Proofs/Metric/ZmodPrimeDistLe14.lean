module

public import Proofs.Metric.ZmodPrimeDist30
import Proofs.Finset.NnrealFinsetCardEq5

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs214.AuxNs5055

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 aux_sym_10207.AuxNs214

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W}


namespace AuxNs1263

theorem dist_sum_le_lem_13 {X : Type*} [PseudoMetricSpace X] : ∀ (m : ℕ) (f : Fin m → X → X)
    (_ : ∀ l a b, dist (f l a) (f l b) ≤ dist a b) (Z : ℕ → X) (e : Fin m → ℝ)
    (_ : ∀ l : Fin m, dist (f l (Z ((l : ℕ) + 1))) (Z l) ≤ e l) (a : X),
    dist ((List.finRange m).reverse.foldl (fun x l => f l x) a) (Z 0) ≤ dist a (Z m) + ∑ l, e l
  | 0, f, hf, Z, e, aux_sym_5024, a => by simp
  | m + 1, f, hf, Z, e, aux_sym_5024, a => by
    rw [List.finRange_succ_last, List.reverse_append, ← List.map_reverse]
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append,
      List.foldl_cons, List.foldl_map]
    have ih := dist_sum_le_lem_13 m (fun l => f (Fin.castSucc l))
      (fun l a b => hf _ a b) Z (fun l => e (Fin.castSucc l))
      (fun l => by simpa only [Fin.val_castSucc] using aux_sym_5024 (Fin.castSucc l)) (f (Fin.last m) a)
    have h1 := hf (Fin.last m) a (Z (m + 1))
    have h2 := aux_sym_5024 (Fin.last m)
    simp only [Fin.val_last] at h2
    have h3 := dist_triangle (f (Fin.last m) a) (f (Fin.last m) (Z (m + 1))) (Z m)
    rw [Fin.sum_univ_castSucc]
    linarith

theorem aux_injective_lem_182 {ι R : Type} [Ring R] {r : ℕ} (rk : ι → Fin (r + 1)) (u : ι → Rˣ)
    (ψ : ι → (ι → R) → R) (hψ : ∀ x (X X' : ι → R), (∀ x', rk x' < rk x → X x' = X' x') → ψ x X = ψ x X') :
    Function.Injective fun (X : ι → R) x => (u x : R) * X x + ψ x X := by
  intro X X' h
  have key : ∀ k : ℕ, ∀ x, (rk x : ℕ) = k → X x = X' x := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro x hx
      have hl : ∀ x', rk x' < rk x → X x' = X' x' := fun x' hx' =>
        ih (rk x') (hx ▸ (Fin.lt_def.1 hx')) x' rfl
      have hx := congrFun h x
      simp only at hx
      rw [hψ x X X' hl] at hx
      exact (Units.mul_right_inj (u x)).1 (add_right_cancel hx)
  funext x
  exact key _ x rfl

variable {n : ℕ}

theorem aux_lem_19588 {ι Θ : Type} [Fintype ι] [DecidableEq ι] [Fintype Θ] {r : ℕ} (rk : ι → Fin (r + 1))
    {V : aux_sym_1797 → Θ} {E : aux_sym_1797 → ι → ZMod (p ^ n)} (h_step_41553 : AuxNs2909 (aux_sym_352 E V)) (u : ι → (ZMod (p ^ n))ˣ)
    (ψ : ι → Θ → (ι → ZMod (p ^ n)) → ZMod (p ^ n))
    (hψ : ∀ x t (X X' : ι → ZMod (p ^ n)), (∀ x', rk x' < rk x → X x' = X' x') → ψ x t X = ψ x t X') :
    AuxNs2909 fun ω x => (u x : ZMod (p ^ n)) * E ω x + ψ x (V ω) (E ω) := by
  let e : Θ → (ι → ZMod (p ^ n)) ≃ (ι → ZMod (p ^ n)) := fun t =>
    Equiv.ofBijective _ (Finite.injective_iff_bijective.mp
      (aux_injective_lem_182 rk u (fun x X => ψ x t X) fun x X X' h => hψ x t X X' h))
  exact aux_sym_1069.aux_sym_9113 (h_step_41553.aux_sym_4519 e)

theorem aux_lem_2270 {ι : Type} [Fintype ι] [DecidableEq ι] (P : ι → Prop) [DecidablePred P]
    {F : aux_sym_1797 → ι → ZMod (p ^ n)} (hF : AuxNs2909 F) : AuxNs2909 fun ω (x : {x // P x}) => F ω x := by
  let f : (ι → ZMod (p ^ n)) →+ ({x // P x} → ZMod (p ^ n)) :=
    { toFun := fun X x => X x, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hs : Function.Surjective f := fun Y =>
    ⟨fun x => if h : P x then Y ⟨x, h⟩ else 0, by funext x; simp [f, x.2]⟩
  exact hF.comp (aux_lem_30302 f hs)

theorem eq_of_zmod_lem_363 (S : aux_sym_10109 D) {ι : Type} [Fintype ι] [DecidableEq ι] (P Q : ι → Prop) [DecidablePred P]
    [DecidablePred Q] (hPQ : ∀ x, Q x ↔ ¬ P x) {A : ι → ℕ → ℝ → ℝ≥0} (hA : ∀ x, aux_sym_9833.AuxNs5949 n (A x))
    {F : aux_sym_1797 → ι → ZMod (p ^ n)} (hF : AuxNs2909 F) :
    aux_sym_9833.Cone.aux_decl_413 S n A F = aux_sym_9833.Cone.aux_decl_413 S n (fun x : {x // P x} => A x) (fun ω x => F ω x) ⊞₂
      aux_sym_9833.Cone.aux_decl_413 S n (fun x : {x // Q x} => A x) (fun ω x => F ω x) := by
  obtain ⟨ℒ, h_step_50765, hmem, -, -⟩ := S.eq_zero_of_zmod_lem_25 (n := n) (E := fun α ω => F ω α) hF
  have hu := fun α => hmem α _ (aux_sym_9833.Cone.aux_sym_6999 S (hA α) (E := fun ω => F ω α))
  have huniv : (Finset.univ : Finset ι) = Finset.univ.map (Function.Embedding.subtype P) ∪
      Finset.univ.map (Function.Embedding.subtype Q) := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_map, Function.Embedding.coe_subtype, true_and,
      true_iff]
    by_cases h : P x
    · exact Or.inl ⟨⟨x, h⟩, rfl⟩
    · exact Or.inr ⟨⟨x, (hPQ x).2 h⟩, rfl⟩
  have hd : Disjoint (Finset.univ.map (Function.Embedding.subtype P))
      (Finset.univ.map (Function.Embedding.subtype Q)) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    simp only [Finset.mem_map, Finset.mem_univ, Function.Embedding.coe_subtype, true_and] at ha hb
    obtain ⟨⟨a, hPa⟩, rfl⟩ := ha
    obtain ⟨⟨b, hQb⟩, hb⟩ := hb
    simp only at hb
    subst hb
    exact (hPQ b).1 hQb hPa
  simp only [aux_sym_9833.Cone.aux_decl_413]
  rw [huniv, h_step_50765.eq_of_finset_lem_148 hd (fun i _ => hu i), h_step_50765.eq_of_finset_lem_98 _ (fun i _ => hu _),
    h_step_50765.eq_of_finset_lem_98 _ (fun i _ => hu _)]
  rfl

end AuxNs1263


end aux_sym_10207.AuxNs214.AuxNs5055
