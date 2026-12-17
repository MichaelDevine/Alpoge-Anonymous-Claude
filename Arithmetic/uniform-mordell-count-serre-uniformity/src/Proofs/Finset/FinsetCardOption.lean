module

public import Proofs.Finset.FinsetCardOption26
public import Proofs.Finset.FinsetCardLe3
public import Proofs.Finset.FinsetCardOption39

@[expose] public section

namespace aux_sym_4249.AuxNs385.AuxNs429
open Finset aux_sym_10366 Classical
open aux_sym_6343 (zmodDef)
open W (F)
open Comp (aux_sym_9419 aux_sym_8261 aux_sym_7789 aux_sym_845 aux_lt_lem_699 aux_injective_lem_145 aux_sym_4844)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

section
variable {V K : Type} [CommRing K]

def aux_decl_679 (row : Bool) (a b : Bool → V) : Fin 4 → V := ![a true, cond row b a false, b true, cond row a b false]

lemma prod_eq_lem_103 (row : Bool) (f : Fin 4 → K) : ∏ v, f v = ∏ sd, ∏ b, f (auxDef_9173 row sd b) := by
  cases row <;> simp [Fin.prod_univ_four, auxDef_9173] <;> ring

def aux_sym_4875 (row : Bool) (cut int : Bool → V) : Fin 4 → V :=
  cond row ![cut false, cut true, int false, int true] ![int false, int true, cut false, cut true]
lemma aux_eq_lem_7261 (row sd b c : Bool) (cut int : Bool → V) :
    aux_sym_4875 row cut int (auxDef_1111 (auxDef_9173 row sd b) c) = if c = row then int sd else cut (b == sd) := by
  cases row <;> cases sd <;> cases b <;> cases c <;> rfl
lemma sum_eq_lem_885 [Fintype V] (row : Bool) (f : (Fin 4 → V) → K) :
    ∑ u, f u = ∑ cut, ∑ int, f (aux_sym_4875 row cut int) := by
  rw [← Fintype.sum_prod_type']
  refine (Fintype.sum_bijective (fun q : (Bool → V) × (Bool → V) => aux_sym_4875 row q.1 q.2) ?_ _ _ fun _ => rfl).symm
  refine Function.bijective_iff_has_inverse.2 ⟨fun u => (fun t => u (auxDef_1111 (auxDef_9173 row false !t) !row),
    fun sd => u (auxDef_1111 (auxDef_9173 row sd true) row)), fun q => ?_, fun u => ?_⟩
  · ext t <;> simp [aux_eq_lem_7261]
  · ext e; cases row <;> fin_cases e <;> rfl

lemma option_sum_eq_lem_2 {A B : Type} [Fintype V] [Fintype A] [Fintype B] (f : V → (A → B → V) → K) :
    ∑ θ, ∑ u, f θ u = ∑ z : Option (A × B) → V, f (z none) fun a b => z (some (a, b)) := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv ⟨fun q o => o.elim q.1 fun p => q.2 p.1 p.2, fun z => (z none, fun a b => z (some (a, b))),
    fun _ => rfl, fun z => by ext (_ | _) <;> rfl⟩ _ _ fun _ => rfl

lemma option_sum_ne_zero_of_card_lem {O M : Type} [Fintype O] [Fintype M] [Fintype V] [Zero V] (aux_sym_7490 : O → Prop)
    (h : card {o // aux_sym_7490 o} = card M) : ∃ aux_sym_3555 : O → Option M, ∀ f : (O → V) → K,
      (∀ z, f z ≠ 0 → ∀ o, ¬ aux_sym_7490 o → z o = 0) → ∑ z, f z = ∑ θ : M → V, f fun o => (aux_sym_3555 o).elim 0 θ := by
  let e := Fintype.equivOfCardEq h
  refine ⟨fun o => if c : aux_sym_7490 o then some (e ⟨o, c⟩) else none, fun f hf => ?_⟩
  refine (Fintype.sum_of_injective (fun (θ : M → V) o => (if c : aux_sym_7490 o then some (e ⟨o, c⟩) else none).elim 0 θ)
    (fun θ θ' k => funext fun m => ?_) _ _ (fun z hz => ?_) fun _ => rfl).symm
  · simpa [(e.symm m).2] using congrFun k (e.symm m).1
  · by_contra aux_sym_8036
    refine hz ⟨fun m => z (e.symm m).1, funext fun o => ?_⟩
    by_cases c : aux_sym_7490 o
    · simp [c]
    · simp [c, hf z aux_sym_8036 o c]

lemma sum_prod_eq_lem_41 {C : Type} [Fintype C] [Fintype V] [Nonempty V] (Φ : C → V → K)
    (h : ∀ c c' v v', Φ c v ≠ 0 → Φ c' v' ≠ 0 → c = c') : ∏ v, ∑ c, Φ c v = ∑ c, ∏ v, Φ c v := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  by_cases e : ∃ c v, Φ c v ≠ 0
  · obtain ⟨c, v, hc⟩ := e
    have aux_sym_3195 : ∀ c' v', c' ≠ c → Φ c' v' = 0 := fun c' v' n => by_contra fun k => n (h _ _ _ _ k hc)
    rw [Fintype.sum_eq_single c fun c' n => prod_eq_zero (mem_univ v₀) (aux_sym_3195 c' v₀ n)]
    exact prod_congr rfl fun v _ => Fintype.sum_eq_single c fun c' n => aux_sym_3195 c' v n
  · push Not at e
    rw [prod_eq_zero (mem_univ v₀) (by simp [e]), sum_eq_zero fun c _ => prod_eq_zero (mem_univ v₀) (e c v₀)]
end

variable [Val] {D j l s : ℕ} {M : Type} [Fintype M] {row : Bool} {ψ : (Fin 4 → Fin 4 → aux_sym_7815 l) → aux_sym_7418}

def AuxNs2019 (D j s : ℕ) (row : Bool) (M : Type) [Fintype M] (ψ : (Fin 4 → Fin 4 → aux_sym_7815 l) → aux_sym_7418) : Prop :=
  ∃ B : Bool → (Bool × Fin 4 ⊕ M → aux_sym_7815 l) → aux_sym_7418, (∀ sd, AuxNs3295 D j s (B sd)) ∧
    ∀ x, ψ x = ∑ θ, ∏ sd, B sd (Sum.elim (fun p => x (auxDef_9173 row sd p.1) p.2) θ)

lemma AuxNs2019.mono {s' : ℕ} (h : AuxNs2019 D j s row M ψ) (hs : s ≤ s') : AuxNs2019 D j s' row M ψ :=
  let ⟨B, h1, h2⟩ := h; ⟨B, fun sd => (h1 sd).mono hs, h2⟩

lemma AuxNs2019.aux_sym_10171 (h : AuxNs2019 D j s row M ψ) :
    AuxNs3295 D j (card M * 2 ^ l + 2 * s) fun a : Fin 4 × Fin 4 → aux_sym_7815 l => ψ fun v t => a (v, t) := by
  obtain ⟨B, h1, h2⟩ := h
  have side := fun sd => (h1 sd).comp (κ := Fin 4 × Fin 4 ⊕ M)
    (t := fun y => Sum.elim (fun p => y (.inl (auxDef_9173 row sd p.1, p.2))) fun m => y (.inr m))
    (by rintro (p | m) <;> exact aux_sym_4067.aux_sym_353 _)
  exact ((AuxNs3295.aux_decl_100 side).aux_sym_39.mono (by simp)).congr fun a => h2 _

lemma AuxNs2019.of_card_lem (h : AuxNs3295 D j s fun a : Fin 4 × Fin 4 → aux_sym_7815 l => ψ fun v t => a (v, t)) (hM : card M = 8) :
    AuxNs2019 D j (s + 8 * 2 ^ l) row M ψ := by
  let q : Bool × Fin 4 ≃ M := Fintype.equivOfCardEq (by simp [hM])
  let z : Fin 4 → Fin 4 → Bool × Fin 4 ⊕ M := fun v t =>
    aux_decl_679 row (fun b => Sum.inl (b, t)) (fun b => Sum.inr (q (b, t))) v
  refine ⟨fun sd w => cond sd (aux_sym_294 (∀ m, w (.inr m) = w (.inl (q.symm m)))) (ψ fun v t => w (z v t)), ?_, fun x => ?_⟩
  · rintro (_ | _)
    · exact (h.comp (t := fun w p => w (z p.1 p.2)) fun _ => aux_sym_4067.aux_sym_353 _).mono (by omega)
    · exact (AuxNs3295.eq Sum.inr fun m => Sum.inl (q.symm m)).mono (by rw [hM]; omega)
  · simp only [Fintype.prod_bool, Bool.cond_true, Bool.cond_false, Sum.elim_inl, Sum.elim_inr, ← funext_iff, sum_eq_lem_921]
    congr 1; funext v t
    cases row <;> fin_cases v <;> simp [z, aux_decl_679, auxDef_9173]

abbrev aux_sym_10993 := Option (Fin 4 ⊕ Bool × Fin 5)
def aux_sym_2167 {W : Type} (θ : W) (x : Fin 4 → W) (u : Bool → Fin 5 → W) : aux_sym_10993 → W :=
  fun o => o.elim θ (Sum.elim x fun p => u p.1 p.2)
def aux_decl_437 (B : Fin 4 → (aux_sym_10993 → aux_sym_7815 l) → aux_sym_7418) (x : Fin 4 → Fin 4 → aux_sym_7815 l) : aux_sym_7418 :=
  ∑ θ, ∑ u : Fin 4 → Fin 5 → aux_sym_7815 l, ∏ v, B v (aux_sym_2167 θ (x v) fun c => u (auxDef_1111 v c))

def auxDef_7490 (B : Fin 4 → (aux_sym_10993 → aux_sym_7815 l) → aux_sym_7418) (row sd : Bool) (x : Bool × Fin 4 → aux_sym_7815 l)
    (z : Option (Bool × Fin 5) → aux_sym_7815 l) : aux_sym_7418 :=
  ∑ i : Fin 5 → aux_sym_7815 l, ∏ b, B (auxDef_9173 row sd b)
    (aux_sym_2167 (z none) (fun t => x (b, t)) fun c => if c = row then i else fun q => z (some (b == sd, q)))

variable {B : Fin 4 → (aux_sym_10993 → aux_sym_7815 l) → aux_sym_7418}

omit [Val] in
lemma sum_prod_eq_lem_29 (row : Bool) (x : Fin 4 → Fin 4 → aux_sym_7815 l) :
    aux_decl_437 B x = ∑ z, ∏ sd, auxDef_7490 B row sd (fun p => x (auxDef_9173 row sd p.1) p.2) z := by
  simp only [aux_decl_437, sum_eq_lem_885 row, prod_eq_lem_103 row, aux_eq_lem_7261]
  exact (option_sum_eq_lem_2 _).trans (sum_congr rfl fun z _ => sum_prod_eq_lem_34 fun sd (i : Fin 5 → aux_sym_7815 l) =>
    ∏ b, B (auxDef_9173 row sd b) (aux_sym_2167 (z none) (x (auxDef_9173 row sd b)) fun c =>
      if c = row then i else fun q => z (some (b == sd, q))))

lemma of_option_lem_16 (hB : ∀ v, AuxNs3295 D j s (B v)) (aux_sym_3555 : Option (Bool × Fin 5) → Option M) (row sd : Bool) :
    AuxNs3295 D j (5 * 2 ^ l + 2 * s) fun a : Bool × Fin 4 ⊕ M → aux_sym_7815 l =>
      auxDef_7490 B row sd (fun p => a (.inl p)) fun o => (aux_sym_3555 o).elim 0 fun m => a (.inr m) := by
  have aux_sym_8746 := fun b => (hB (auxDef_9173 row sd b)).comp (κ := (Bool × Fin 4 ⊕ M) ⊕ Fin 5)
    (t := fun y => aux_sym_2167 ((aux_sym_3555 none).elim 0 fun m => y (.inl (.inr m))) (fun t => y (.inl (.inl (b, t))))
      fun c => if c = row then fun q => y (.inr q)
        else fun q => (aux_sym_3555 (some (b == sd, q))).elim 0 fun m => y (.inl (.inr m))) (by
      rintro (_ | t | ⟨c, q⟩)
      · exact aux_sym_4067.opt _ _
      · exact aux_sym_4067.aux_sym_353 _
      · by_cases e : c = row <;> simp only [aux_sym_2167, e, Option.elim_some, Sum.elim_inr, ite_true, ite_false]
        exacts [aux_sym_4067.aux_sym_353 _, aux_sym_4067.opt _ _])
  exact ((AuxNs3295.aux_decl_100 aux_sym_8746).aux_sym_39.mono (by simp)).congr fun a => rfl

omit [Val] in
lemma aux_eq_zero_lem_1277 {aux_sym_1814 : Fin 5 → Prop} (h0 : ∀ v y, B v y ≠ 0 → ∀ q, ¬ aux_sym_1814 q → y (some (.inr (!row, q))) = 0)
    {x z} (h : auxDef_7490 B row false x z ≠ 0) (t : Bool) {q : Fin 5} (hq : ¬ aux_sym_1814 q) : z (some (t, q)) = 0 := by
  obtain ⟨i, -, hi⟩ := exists_ne_zero_of_sum_ne_zero h
  have := h0 _ _ (prod_ne_zero_iff.1 hi (!t) (mem_univ _)) q hq
  simpa [aux_sym_2167] using this

lemma AuxNs2019.aux_sym_23 (hB : ∀ v, AuxNs3295 D j s (B v)) (aux_sym_1814 : Fin 5 → Prop)
    (h0 : ∀ v y, B v y ≠ 0 → ∀ q, ¬ aux_sym_1814 q → y (some (.inr (!row, q))) = 0)
    (hM : card {o : Option (Bool × Fin 5) // ∀ p ∈ o, aux_sym_1814 p.2} = card M) :
    AuxNs2019 D j (5 * 2 ^ l + 2 * s) row M (aux_decl_437 B) := by
  obtain ⟨aux_sym_3555, hrd⟩ := option_sum_ne_zero_of_card_lem (V := aux_sym_7815 l) (K := aux_sym_7418) (M := M)
    (fun o : Option (Bool × Fin 5) => ∀ p ∈ o, aux_sym_1814 p.2) (by convert hM)
  refine ⟨_, of_option_lem_16 hB aux_sym_3555 row, fun x => ?_⟩
  rw [sum_prod_eq_lem_29 row x, hrd]
  · rfl
  rintro z hz (_ | ⟨t, q⟩) ho
  · simp at ho
  · exact aux_eq_zero_lem_1277 h0 (prod_ne_zero_iff.1 hz false (mem_univ _)) t (by simpa using ho)

end
end aux_sym_4249.AuxNs385.AuxNs429
