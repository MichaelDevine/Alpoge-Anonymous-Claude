import Proofs.IntermediateField.IntermediateFieldValuationSubmodule5

noncomputable section

namespace aux_sym_5167.AuxNs727.AuxNs266

open AuxNs6291 IntermediateField Module Set
open scoped NNReal

section
variable {ι M : Type}

theorem aux_le_lem_10575 (u : ι → ℝ≥0) (s : Finset ι) : 1 ≤ size u s := le_sup_left

theorem aux_le_lem_131 (u : ι → ℝ≥0) {s : Finset ι} {i : ι} (h : i ∈ s) : u i ≤ size u s :=
  (Finset.le_sup h).trans le_sup_right

theorem aux_lem_23 {u : ι → ℝ≥0} {s : Finset ι} {c : ℝ≥0} : size u s ≤ c ↔ 1 ≤ c ∧ ∀ i ∈ s, u i ≤ c := by
  simp [size]

theorem aux_lt_lem_477 (u : ι → ℝ≥0) (s : Finset ι) : 0 < (size u s : ℝ) :=
  NNReal.coe_pos.2 (one_pos.trans_le (aux_le_lem_10575 u s))

variable [Field M]

theorem exp_eq_of_valuation_nnreal_lem (a : ι → M) (s : Finset ι) (v : Valuation M ℝ≥0) :
    Real.exp (aux_decl_224 a s v) = size (fun i => v (a i)) s := Real.exp_log (aux_lt_lem_477 _ _)

theorem le_of_finset_lem_35 (a : ι → M) (s : Finset ι) : 0 ≤ aux_decl_224 a s := fun _ =>
  Real.log_nonneg (by exact_mod_cast aux_le_lem_10575 _ _)

end

section
variable {F M : Type} [Field F] [Field M] [Algebra F M] {φ ψ : Valuation M ℝ≥0 → ℝ} {f g : M}

theorem AuxNs1014.aux_lem_507 {v : Valuation M ℝ≥0} (h : AuxNs1014 F v) (c : F) : v (algebraMap F M c) ≤ 1 := by
  by_cases hc : c = 0
  · simp [hc]
  · exact (h c hc).le

theorem aux_sym_10526.mono (h : φ ≤ ψ) : aux_sym_10526 F φ ⊆ aux_sym_10526 F ψ := fun _ hf v aux_sym_6589 => (hf v aux_sym_6589).trans (Real.exp_le_exp.2 (h v))

theorem aux_sym_10526.mul (hf : f ∈ aux_sym_10526 F φ) (hg : g ∈ aux_sym_10526 F ψ) : f * g ∈ aux_sym_10526 F (φ + ψ) := fun v aux_sym_6589 => by
  rw [map_mul, NNReal.coe_mul, Pi.add_apply, Real.exp_add]
  exact mul_le_mul (hf v aux_sym_6589) (hg v aux_sym_6589) (by positivity) (by positivity)

theorem aux_sym_10526.const (c : F) : algebraMap F M c ∈ aux_sym_10526 F (0 : Valuation M ℝ≥0 → ℝ) := fun v aux_sym_6589 => by
  simpa using aux_sym_6589.aux_lem_507 c

theorem aux_sym_10526.aux_sym_62 : (1 : M) ∈ aux_sym_10526 F (0 : Valuation M ℝ≥0 → ℝ) := by simpa using aux_sym_10526.const (M := M) (1 : F)

theorem aux_sym_10526.pow (hf : f ∈ aux_sym_10526 F φ) (n : ℕ) : f ^ n ∈ aux_sym_10526 F (n • φ) := by
  induction n with
  | zero => simpa using aux_sym_10526.aux_sym_62
  | succ n ih => rw [pow_succ, succ_nsmul]; exact aux_sym_10526.mul ih hf

theorem aux_sym_10526.aux_decl_100 {ι : Type} (s : Finset ι) {f : ι → M} {φ : ι → Valuation M ℝ≥0 → ℝ} (h : ∀ i ∈ s, f i ∈ aux_sym_10526 F (φ i)) :
    ∏ i ∈ s, f i ∈ aux_sym_10526 F (∑ i ∈ s, φ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using aux_sym_10526.aux_sym_62
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact aux_sym_10526.mul (h i (by simp)) (ih fun j hj => h j (by simp [hj]))

theorem aux_sym_10526.aux_decl_224 {ι : Type} (a : ι → M) {s : Finset ι} {i : ι} (h : i ∈ s) : a i ∈ aux_sym_10526 F (aux_decl_224 a s) := fun v _ => by
  rw [exp_eq_of_valuation_nnreal_lem]; exact_mod_cast aux_le_lem_131 (fun i => v (a i)) h

variable (F φ) in
def submoduleNnrealDef_5 : Submodule F M where
  carrier := aux_sym_10526 F φ
  zero_mem' v _ := by simpa using (Real.exp_pos _).le
  add_mem' {a b} ha hb v aux_sym_6589 := by
    refine le_trans (NNReal.coe_le_coe.2 (v.map_add a b)) ?_
    rw [NNReal.coe_max]; exact max_le (ha v aux_sym_6589) (hb v aux_sym_6589)
  smul_mem' c a ha := by
    rw [Algebra.smul_def]; simpa using aux_sym_10526.mul (aux_sym_10526.const c) ha

theorem aux_sym_10526.aux_decl_369 {S : Set M} (h : S ⊆ aux_sym_10526 F φ) (hf : f ∈ Submodule.span F S) : f ∈ aux_sym_10526 F φ :=
  Submodule.span_le (p := submoduleNnrealDef_5 F φ) |>.2 h hf

theorem aux_sym_10526.aux_lem_17425 {ι : Type} (a : ι → M) (s : Finset ι) :
    f ∈ aux_sym_10526 F (φ - AuxNs266.aux_decl_224 a s) ↔ f ∈ aux_sym_10526 F φ ∧ ∀ i ∈ s, f * a i ∈ aux_sym_10526 F φ := by
  refine ⟨fun h => ⟨aux_sym_10526.mono (sub_le_self _ (le_of_finset_lem_35 a s)) h, fun i hi => ?_⟩, fun h v aux_sym_6589 => ?_⟩
  · simpa using aux_sym_10526.mul h (aux_sym_10526.aux_decl_224 a hi)
  · rw [Pi.sub_apply, Real.exp_sub, exp_eq_of_valuation_nnreal_lem, le_div_iff₀ (aux_lt_lem_477 _ _)]
    have : v f * size (fun i => v (a i)) s ≤ NNReal.mk (Real.exp (φ v)) (Real.exp_pos _).le := by
      rw [size, NNReal.mul_sup, NNReal.mul_finset_sup, mul_one, sup_le_iff, Finset.sup_le_iff]
      exact ⟨h.1 v aux_sym_6589, fun i hi => by rw [← map_mul]; exact h.2 i hi v aux_sym_6589⟩
    exact_mod_cast this

theorem aux_sym_7037.aux_mem_lem_7 (h : 0 ≤ φ) : φ ∈ aux_sym_7037 F := ⟨1, one_ne_zero, aux_sym_10526.mono h aux_sym_10526.aux_sym_62⟩

theorem aux_sym_7037.add (h : φ ∈ aux_sym_7037 F) (h' : ψ ∈ aux_sym_7037 F) : φ + ψ ∈ aux_sym_7037 F :=
  let ⟨f, aux_sym_1305, hf⟩ := h
  let ⟨g, aux_sym_6713, hg⟩ := h'
  ⟨f * g, mul_ne_zero aux_sym_1305 aux_sym_6713, aux_sym_10526.mul hf hg⟩

theorem aux_sym_7037.aux_lem_143 (h : φ ∈ aux_sym_7037 F) (n : ℕ) : n • φ ∈ aux_sym_7037 F :=
  let ⟨f, aux_sym_1305, hf⟩ := h
  ⟨f ^ n, pow_ne_zero n aux_sym_1305, aux_sym_10526.pow hf n⟩

theorem AuxNs6264.mono {A B : Finset M} (h : AuxNs6264 F A) (hAB : A ⊆ B) : AuxNs6264 F B :=
  ⟨fun z => (h.1 z).tower_top_of_subalgebra_le (A := (adjoin F (A : Set M)).toSubalgebra)
    (B := (adjoin F (B : Set M)).toSubalgebra) (adjoin.mono F _ _ hAB)⟩

variable {S T : Set M} {d e : ℕ}

theorem AuxNs346.aux_sym_256 : AuxNs346 F S 0 := ⟨Fin.elim0, fun i => i.elim0, linearIndependent_empty_type⟩

theorem AuxNs346.mono (h : AuxNs346 F S d) (hS : S ⊆ T) : AuxNs346 F T d :=
  let ⟨f, hf, hl⟩ := h
  ⟨f, fun i => hS (hf i), hl⟩

theorem AuxNs346.of_lin_indep_card_lem {ι : Type} [Fintype ι] (f : ι → M) (hf : ∀ i, f i ∈ S) (hl : LinearIndependent F f)
    (h : d ≤ Fintype.card ι) : AuxNs346 F S d :=
  ⟨fun i => f ((Fintype.equivFin ι).symm (i.castLE h)), fun _ => hf _,
    hl.comp _ ((Fintype.equivFin ι).symm.injective.comp (Fin.castLE_injective h))⟩

theorem AuxNs6677.mono (h : AuxNs6677 F T d) (hS : S ⊆ T) (hd : d ≤ e) : AuxNs6677 F S e := fun n hn => (h n (hn.mono hS)).trans hd

theorem AuxNs6677.aux_sym_4080 (h : AuxNs6677 F S d) : ∃ e, AuxNs346 F S e ∧ AuxNs6677 F S e := by
  classical
  exact ⟨Nat.findGreatest (AuxNs346 F S) d, Nat.findGreatest_spec d.zero_le AuxNs346.aux_sym_256,
    fun n hn => Nat.le_findGreatest (h n hn) hn⟩

theorem AuxNs6677.aux_lem_3221 (h : AuxNs6677 F S d) : ∃ (e : ℕ) (g : Fin e → M), e ≤ d ∧ (∀ i, g i ∈ S) ∧
    LinearIndependent F g ∧ S ⊆ Submodule.span F (range g) := by
  obtain ⟨e, ⟨g, hg, hl⟩, he⟩ := h.aux_sym_4080
  refine ⟨e, g, h e ⟨g, hg, hl⟩, hg, hl, fun z hz => by_contra fun hn => ?_⟩
  exact absurd (he (e + 1) ⟨Fin.cons z g, Fin.cases hz hg, hl.finCons hn⟩) (by omega)

end

section
variable {G : Type} [AddCommGroup G] {C aux_sym_4167 : Set G} {A : G}

theorem AuxStruct5.aux_mem_lem_30 (h : AuxStruct5 C aux_sym_4167) (hA : A ∈ C) {n : ℕ} (hn : 0 < n) : n • A ∈ C := by
  induction n, hn using Nat.le_induction with
  | base => simpa using hA
  | succ n _ ih => rw [succ_nsmul]; exact h.aux_sym_10502 _ ih _ hA

theorem AuxStruct5.aux_mem_lem_632 (h : AuxStruct5 C aux_sym_4167) (hA : A ∈ aux_sym_4167) (n : ℕ) : n • A ∈ aux_sym_4167 := by
  induction n with
  | zero => simpa using h.zero
  | succ n ih => rw [succ_nsmul]; exact h.aux_sym_898 _ ih _ hA

end

end aux_sym_5167.AuxNs727.AuxNs266
