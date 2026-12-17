module

public import Proofs.Finset.FinsetOptionSumEq4

@[expose] public section

open Finset
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs1794
open aux_sym_10314

section aux_sym_1333
variable {ι : Type} {L : ι → Type} {X : ∀ i, L i → Type} [∀ i, Fintype (L i)]
  [∀ i, DecidableEq (L i)] [∀ i l, Fintype (X i l)] {i : ι} {T : (∀ l, X i l) → ℚ}
  {z : ∀ p : Σ i, L i, Option (X p.1 p.2)}

theorem aux_eq_lem_14139 {x : ∀ l, X i l} (h0 : ∀ j l, j ≠ i → z ⟨j, l⟩ = none)
    (h : ∀ l, z ⟨i, l⟩ = some (x l)) : aux_sym_1333 i T z = T x := by
  rw [aux_sym_1333, ite_eq_left h0, sum_eq_single x (fun y _ hy => ite_eq_right fun hy' => hy <|
    funext fun l => Option.some_injective _ ((hy' l).symm.trans (h l))) (by simp), ite_eq_left h]

theorem aux_iff_lem_1406 (h : aux_sym_1333 i T z ≠ 0) (p : Σ i, L i) : z p ≠ none ↔ i = p.1 := by
  classical
  unfold aux_sym_1333 at h
  obtain ⟨h0, hs⟩ := ite_ne_right_iff.1 h
  obtain ⟨x, -, hx⟩ := exists_ne_zero_of_sum_ne_zero hs
  obtain ⟨j, l⟩ := p
  refine ⟨fun hz => of_not_not fun hj => hz (h0 j l (Ne.symm hj)), ?_⟩
  rintro rfl
  simp [(ite_ne_right_iff.1 hx).1]
end aux_sym_1333

section compress
variable {A : Type} {n k : ℕ}

def AuxNs5 (P : Finset (Fin n)) (h : #P = k) (η : Fin n → Option A) (ξ : Fin k → A) : Prop :=
  (∀ i ∉ P, η i = none) ∧ ∀ j, η (P.orderEmbOfFin h j) = some (ξ j)

variable {P : Finset (Fin n)} {h : #P = k} {η η' : Fin n → Option A} {ξ aux_sym_444 : Fin k → A}

theorem aux_eq_lem_14454 (h : #P = k) {i : Fin n} (hi : i ∈ P) : ∃ j, P.orderEmbOfFin h j = i := by
  rwa [← Set.mem_range, range_orderEmbOfFin]

theorem AuxNs5.aux_iff_lem_64 (hc : AuxNs5 P h η ξ) (i : Fin n) : η i ≠ none ↔ i ∈ P := by
  refine ⟨fun hi => of_not_not (mt (hc.1 i) hi), fun hi => ?_⟩
  obtain ⟨j, rfl⟩ := aux_eq_lem_14454 h hi
  simp [hc.2 j]

theorem AuxNs5.aux_eq_lem_228 (hc : AuxNs5 P h η ξ) (hc' : AuxNs5 P h η' ξ) : η = η' := by
  funext i
  by_cases hi : i ∈ P
  · obtain ⟨j, rfl⟩ := aux_eq_lem_14454 h hi
    rw [hc.2, hc'.2]
  · rw [hc.1 i hi, hc'.1 i hi]

theorem AuxNs5.aux_eq_lem_79 (hc : AuxNs5 P h η ξ) (hc' : AuxNs5 P h η aux_sym_444) : ξ = aux_sym_444 :=
  funext fun j => Option.some_injective _ ((hc.2 j).symm.trans (hc'.2 j))

theorem aux_exists_lem_566 (h : #P = k) (ξ : Fin k → A) : ∃ η, AuxNs5 P h η ξ := by
  refine ⟨Function.extend (P.orderEmbOfFin h) (some ∘ ξ) fun _ => none, fun i hi => ?_,
    fun j => (P.orderEmbOfFin h).injective.extend_apply _ _ j⟩
  exact Function.extend_apply' _ _ _ fun ⟨j, hj⟩ => hi (hj ▸ orderEmbOfFin_mem P h j)

theorem aux_exists_lem_254 (h : #P = k) (hη : ∀ i, η i ≠ none ↔ i ∈ P) : ∃ ξ, AuxNs5 P h η ξ := by
  choose ξ hξ using fun j => Option.ne_none_iff_exists'.mp ((hη _).2 (orderEmbOfFin_mem P h j))
  exact ⟨ξ, fun i hi => of_not_not (mt (hη i).1 hi), hξ⟩

@[to_additive] theorem prod_orderEmb {R : Type} [CommMonoid R] (h : #P = k) (g : Fin n → R) :
    ∏ i ∈ P, g i = ∏ j, g (P.orderEmbOfFin h j) := by
  conv_lhs => rw [← map_orderEmbOfFin_univ P h, prod_map]
  rfl

theorem AuxNs5.sum_lem_2 (hc : AuxNs5 P h η ξ) (w : A → ℝ) : ∑ i, (η i).elim 0 w = ∑ j, w (ξ j) := by
  rw [← sum_subset (subset_univ P), sum_orderEmb h]
  · simp [hc.2]
  · exact fun i _ hi => by simp [hc.1 i hi]
end compress

variable {M : Type} [Fintype M] {n : ℕ} (Y : M → aux_sym_10314)

open Classical in
def aux_sym_347 (ω : Fin n → M) (m : M) : Finset (Fin n) := {i | ω i = m}

omit [Fintype M] in
theorem aux_lem_6036 {ω : Fin n → M} {m : M} {i : Fin n} : i ∈ aux_sym_347 ω m ↔ ω i = m := by
  simp [aux_sym_347]

variable {ω : Fin n → M} {k : M → ℕ} (h : ∀ m, #(aux_sym_347 ω m) = k m)
  {η : ∀ p : Σ m, (Y m).V, Fin n → Option ((Y p.1).X p.2)}
  {ξ : ∀ p : Σ m, (Y m).V, Fin (k p.1) → (Y p.1).X p.2}
  (hc : ∀ p, AuxNs5 (aux_sym_347 ω p.1) (h p.1) (η p) (ξ p))
include hc

theorem prod_lem_8 : ∏ i, aux_sym_1333 (X := fun m => (Y m).X) (ω i) (Y (ω i)).T (fun p => η p i) =
    (aux_decl_151 fun m => pow (Y m) (k m)).T ξ := by
  classical
  rw [← prod_fiberwise univ ω]
  refine prod_congr rfl fun m _ => ?_
  change ∏ i ∈ aux_sym_347 ω m, _ = _
  rw [prod_congr rfl fun i hi => by rw [aux_lem_6036.1 hi], prod_orderEmb (h m)]
  refine prod_congr rfl fun j _ =>
    aux_eq_lem_14139 (fun m' l hm => (hc ⟨m', l⟩).1 _ ?_) fun l => (hc ⟨m, l⟩).2 j
  rw [aux_lem_6036, aux_lem_6036.1 (orderEmbOfFin_mem _ (h m) j)]
  exact fun e => hm e.symm

theorem sum_lem_134 : ∑ i, ((Y (ω i)).aux_sym_6643 + ∑ p : Σ m, (Y m).V, (η p i).elim 0 ((Y p.1).wt p.2)) =
    (aux_decl_151 fun m => pow (Y m) (k m)).aux_decl_350 ξ := by
  rw [sum_add_distrib, add_comm]
  refine congrArg₂ (· + ·) (sum_comm.trans (sum_congr rfl fun p _ => (hc p).sum_lem_2 _)) ?_
  refine (sum_eq_lem_473 id ω fun m => (Y m).aux_sym_6643).trans (sum_congr rfl fun m _ => ?_)
  rw [mul_comm, show aux_sym_4293 id ω m = k m from h m]

end aux_sym_4249.AuxNs65.AuxNs1794
