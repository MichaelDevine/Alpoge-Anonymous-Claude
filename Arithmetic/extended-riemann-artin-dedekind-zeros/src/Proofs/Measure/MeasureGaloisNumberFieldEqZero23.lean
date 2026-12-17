module

public import Proofs.Measure.MeasureGaloisNumberFieldEq30
public import Proofs.Measure.MeasureGaloisNumberFieldEq94
public import Proofs.Measure.MeasureGaloisNumberField115
public import Proofs.Measure.MeasureGaloisNumberFieldEq60
public import Proofs.Measure.MeasureSubgroupZmodEq
public import Proofs.Measure.MeasurableMeasureIntegralEqZero5
public import Proofs.Measure.MeasureZmodPrime101
public import Proofs.Measure.MeasurableMeasurePrime6
public import Proofs.Submodule.FinrankSubmoduleLinearMapEq11
public import Proofs.Finset.NnrealFinsetCard19

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs205.MeasureGaloisNs113
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305

section Aux
open aux_sym_4249.AuxNs4096

theorem eq_zero_of_finset_lem_21 {K : Type} [Field K] {W : AuxStruct53 K} {σ : Type} (s : Finset σ) :
    aux_sym_4518 s (fun _ : σ => (0 : W.M.F)) = 0 := by
  unfold aux_sym_4518
  induction s.toList with
  | nil => rfl
  | cons b l ih => rw [List.map_cons, List.foldr_cons, ih, aux_sym_10020.aux_sym_4274]

theorem of_zmod_lem_216 {T κ Δ : Type} [Fintype T] [DecidableEq T] {m : ℕ} [NeZero m] {Z : aux_sym_1797 → Δ}
    (E' : Unit × T → aux_sym_1797 → ZMod m) (h_step_42058 : AuxNs2909 (fun o i => E' i o)) (hi : Indep (fun o i => E' i o) Z)
    (g : κ × T → Δ → ZMod m) (i : κ × T) :
    AuxNs2909 (fun o => E' ((), i.2) o + g i (Z o)) ∧ Indep (fun o => E' ((), i.2) o + g i (Z o)) Z := by
  have hc : AuxNs2909 (E' ((), i.2)) := ((aux_iff_lem_1763 (E := E')).1 h_step_42058).1 ((), i.2)
  have h_step_12891 : Indep (E' ((), i.2)) Z :=
    Indep.mono hi (fun ω ω' h => congrFun h ((), i.2)) (aux_sym_4249.aux_sym_1256.aux_sym_1069.aux_lem_22342 Z)
  exact Indep.aux_sym_4519 hc h_step_12891 fun d => Equiv.addRight (g i d)

theorem sum_mem_of_nnreal_finset_lem_7 {n : ℕ} {κ : Type} [DecidableEq κ] (b : κ → ℕ → ℝ → ℝ≥0) (hb : ∀ k, AuxNs5949 n (b k))
    (s : Finset κ) : AuxNs5949 n (∑ k ∈ s, b k) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩
  | insert k s hk ih =>
    rw [Finset.sum_insert hk]
    obtain ⟨h1, ⟨A, hA⟩, h3, h4⟩ := hb k
    obtain ⟨g1, ⟨B, hB⟩, aux_sym_8244, aux_sym_10718⟩ := ih
    refine ⟨fun m => (h1 m).add (g1 m), ⟨A + B, fun m μ => add_le_add (hA m μ) (hB m μ)⟩,
      fun m μ => add_le_add (h3 m μ) (aux_sym_8244 m μ), fun m hm => ?_⟩
    rw [Pi.add_apply, h4 m hm, aux_sym_10718 m hm, add_zero]

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D) {n : ℕ}

theorem aux_eq_zero_lem_2159 {Γ Δ : Type} {Z₁ : aux_sym_1797 → Γ} {Z₂ : aux_sym_1797 → Δ} (h : Indep Z₁ Z₂) {x u : W.M.F}
    (hN : AuxNs3846 x) (hx : aux_sym_34 Z₁ x) (hu : aux_sym_34 Z₂ u) : aux_sym_6129 u x = 0 := by
  have h1 := aux_sym_4366.aux_eq_lem_10659 h hN hx hu hu
  have h2 := Top.aux_eq_lem_6650 u x
  rw [aux_sym_10020.aux_sym_7494 u x, aux_sym_876 u (x ⊞₂ u), h1, aux_sym_2604] at h2
  linarith

theorem sum_eq_of_zmod_nnreal_lem_5 [NeZero (p ^ n)] {κ : Type} [DecidableEq κ] {ℒ : Set W.M.F} (h_step_50765 : AuxNs938 ℒ)
    {E : aux_sym_1797 → ZMod (p ^ n)} (hE : AuxNs2909 E) (hmem : ∀ c, AuxNs5949 n c → zmodPrimeNnrealDef_6 S n c E ∈ ℒ)
    (b : κ → ℕ → ℝ → ℝ≥0) (hb : ∀ k, AuxNs5949 n (b k)) (s : Finset κ) :
    zmodPrimeNnrealDef_6 S n (∑ k ∈ s, b k) E = aux_sym_4518 s fun k => zmodPrimeNnrealDef_6 S n (b k) E := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, aux_sym_9833.Cone.aux_eq_zero_lem_1251 S hE]
    simp [aux_sym_4518]
  | insert k s hk ih =>
    rw [Finset.sum_insert hk, aux_sym_9833.Cone.aux_eq_lem_14879 S (hb k) (sum_mem_of_nnreal_finset_lem_7 b hb s) hE, ih,
      aux_sym_4249.aux_sym_1256.eq_of_finset_lem_289 h_step_50765 hk fun i _ => hmem _ (hb i)]

theorem finset_sum_of_zmod_lem [NeZero (p ^ n)] {κ T : Type} [Fintype κ] [DecidableEq κ] [Fintype T] [DecidableEq T]
    (a : κ × T → ℕ → ℝ → ℝ≥0) (ha : ∀ i, AuxNs5949 n (a i)) (aux_sym_4153 : ∀ i j μ, a i j μ ≤ 1)
    (h_step_6597 : ∀ k l τ, k ≠ l → aux_sym_9833.Cone.aux_decl_156 p n (a (k, τ)) (a (l, τ)) = 0) {Δ : Type} {Z : aux_sym_1797 → Δ}
    (aux_sym_5944 : Loc Z) (E' : Unit × T → aux_sym_1797 → ZMod (p ^ n)) (h_step_42058 : AuxNs2909 (fun o i => E' i o))
    (hi : Indep (fun o i => E' i o) Z) (g : κ × T → Δ → ZMod (p ^ n))
    (aux_sym_5952 : AuxNs2909 (fun o (i : κ × T) => E' ((), i.2) o + g i (Z o)))
    (hip : aux_sym_6129 (aux_sym_4518 Finset.univ fun i => zmodPrimeNnrealDef_6 S n (a i) fun o => E' ((), i.2) o + g i (Z o)) (aux_sym_9505 W Z) ≤ 0) :
    (aux_sym_4518 Finset.univ fun i => zmodPrimeNnrealDef_6 S n (a i) fun o => E' ((), i.2) o + g i (Z o)) ⊞₂ aux_sym_9505 W Z =
      (aux_sym_4518 Finset.univ fun q : Unit × T => zmodPrimeNnrealDef_6 S n (∑ k, a (k, q.2)) (E' q)) ⊞₂ aux_sym_9505 W Z := by
  classical
  set F : W.M.F := aux_sym_9505 W Z with hF
  set y : W.M.F := aux_sym_4518 Finset.univ fun i => zmodPrimeNnrealDef_6 S n (a i) fun o => E' ((), i.2) o + g i (Z o) with hy
  set R : W.M.F := aux_sym_4518 Finset.univ fun q : Unit × T => zmodPrimeNnrealDef_6 S n (∑ k, a (k, q.2)) (E' q) with hR
  have hs : ∀ q : Unit × T, AuxNs5949 n (∑ k, a (k, q.2)) := fun q =>
    sum_mem_of_nnreal_finset_lem_7 (fun k => a (k, q.2)) (fun k => ha _) _
  have h_step_18364 : ∀ i, AuxNs2909 (fun o => E' ((), i.2) o + g i (Z o)) ∧ Indep (fun o => E' ((), i.2) o + g i (Z o)) Z :=
    fun i => of_zmod_lem_216 E' h_step_42058 hi g i
  have h_step_7328 : ∀ q, AuxNs2909 (E' q) := fun q => ((aux_iff_lem_1763 (E := E')).1 h_step_42058).1 q
  obtain ⟨ℒ, h_step_50765, hmem, hNF, -⟩ := S.eq_zero_of_zmod_lem_25 (E := E') h_step_42058
  have h_step_26774 : ∀ q c, AuxNs5949 n c → zmodPrimeNnrealDef_6 S n c (E' q) ∈ ℒ := fun q c hc => hmem q _ (aux_sym_9833.Cone.aux_sym_6999 S hc)
  have h_step_10659 : aux_sym_34 Z F := aux_sym_9660 aux_sym_5944
  have h_step_45346 : AuxNs3846 F := aux_lem_13361 aux_sym_5944
  have h_step_36145 : ∀ x ∈ ℒ, aux_sym_6129 F x = 0 := fun x hx => aux_eq_zero_lem_2159 hi (hNF x hx).1 (hNF x hx).2 h_step_10659
  have h_step_31032 : R ∈ ℒ := h_step_50765.aux_lem_24856.aux_sym_4518 fun q _ => h_step_26774 q _ (hs q)
  have hny : aux_sym_2804 y ^ 2 = ∑ i, aux_sym_9833.Cone.aux_decl_156 p n (a i) (a i) := by
    rw [← aux_sym_2604]
    exact aux_sym_9833.Cone.sum_eq_lem_225 S ha ha aux_sym_5952
  have hgs : ∀ q : Unit × T, aux_sym_9833.Cone.aux_decl_156 p n (∑ k, a (k, q.2)) (∑ k, a (k, q.2)) =
      ∑ k, aux_sym_9833.Cone.aux_decl_156 p n (a (k, q.2)) (a (k, q.2)) := by
    intro q
    rw [← aux_sym_9833.Cone.aux_eq_lem_13245 S (hs q) (hs q) (h_step_7328 q),
      sum_eq_of_zmod_nnreal_lem_5 S h_step_50765 (h_step_7328 q) (h_step_26774 q) (fun k => a (k, q.2)) (fun k => ha _) Finset.univ,
      h_step_50765.sum_eq_lem_423 (fun k _ => h_step_26774 q _ (ha _)) (fun k _ => h_step_26774 q _ (ha _))]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_eq_single k (fun l _ hlk => ?_) (by simp)]
    · exact aux_sym_9833.Cone.aux_eq_lem_13245 S (ha _) (ha _) (h_step_7328 q)
    · rw [aux_sym_9833.Cone.aux_eq_lem_13245 S (ha _) (ha _) (h_step_7328 q)]
      exact h_step_6597 k l q.2 (Ne.symm hlk)
  have hnR : aux_sym_2804 R ^ 2 = ∑ i, aux_sym_9833.Cone.aux_decl_156 p n (a i) (a i) := by
    rw [← aux_sym_2604, show aux_sym_6129 R R = ∑ q : Unit × T, aux_sym_9833.Cone.aux_decl_156 p n (∑ k, a (k, q.2)) (∑ k, a (k, q.2)) from
      aux_sym_9833.Cone.sum_eq_lem_225 S hs hs h_step_42058]
    simp only [hgs]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp only [Finset.univ_unique, Finset.sum_singleton]
    exact Finset.sum_comm
  have h_step_47733 : aux_sym_6129 R F = 0 := by rw [aux_sym_876]; exact h_step_36145 R h_step_31032
  have h_step_36822 : aux_sym_6129 (R ⊞₂ F) F = aux_sym_2804 F ^ 2 := by
    rw [aux_sym_4366.aux_eq_lem_10659 hi (hNF R h_step_31032).1 (hNF R h_step_31032).2 h_step_10659 h_step_10659, aux_sym_2604]
  have hci : ∀ i, aux_sym_9833.Cone.aux_decl_156 p n (a i) (a i) ≤
      aux_sym_6129 (zmodPrimeNnrealDef_6 S n (a i) fun o => E' ((), i.2) o + g i (Z o)) (R ⊞₂ F) := by
    rintro ⟨k, τ⟩
    have aux_sym_2439 := h_step_7328 ((), τ)
    have h_step_32528 : Indep (E' ((), τ)) Z :=
      Indep.mono hi (fun ω ω' h => congrFun h ((), τ)) (aux_sym_4249.aux_sym_1256.aux_sym_1069.aux_lem_22342 Z)
    set c := zmodPrimeNnrealDef_6 S n (a (k, τ)) fun o => E' ((), τ) o + g (k, τ) (Z o) with hc
    set c' := zmodPrimeNnrealDef_6 S n (a (k, τ)) (E' ((), τ)) with hc'
    set r1 := aux_sym_4518 (Finset.univ.erase k) fun l => zmodPrimeNnrealDef_6 S n (a (l, τ)) (E' ((), τ)) with hr1
    set r2 := aux_sym_4518 (Finset.univ.erase ((), τ)) fun q : Unit × T => zmodPrimeNnrealDef_6 S n (∑ l, a (l, q.2)) (E' q) with aux_sym_4352
    have h_step_5976 : c' ∈ ℒ := h_step_26774 _ _ (ha _)
    have h_step_42292 : r1 ∈ ℒ := h_step_50765.aux_lem_24856.aux_sym_4518 fun l _ => h_step_26774 _ _ (ha _)
    have h_step_42584 : r2 ∈ ℒ := h_step_50765.aux_lem_24856.aux_sym_4518 fun q _ => h_step_26774 q _ (hs q)
    have e1 : R = zmodPrimeNnrealDef_6 S n (∑ l, a (l, τ)) (E' ((), τ)) ⊞₂ r2 := by
      rw [hR, aux_sym_4352]
      conv_lhs => rw [← Finset.insert_erase (Finset.mem_univ ((), τ))]
      rw [aux_sym_4249.aux_sym_1256.eq_of_finset_lem_289 h_step_50765 (by simp) fun q _ => h_step_26774 q _ (hs q)]
    have e2 : zmodPrimeNnrealDef_6 S n (∑ l, a (l, τ)) (E' ((), τ)) = c' ⊞₂ r1 := by
      rw [sum_eq_of_zmod_nnreal_lem_5 S h_step_50765 aux_sym_2439 (h_step_26774 _) (fun l => a (l, τ)) (fun l => ha _) Finset.univ, hr1, hc']
      conv_lhs => rw [← Finset.insert_erase (Finset.mem_univ k)]
      rw [aux_sym_4249.aux_sym_1256.eq_of_finset_lem_289 h_step_50765 (by simp) fun l _ => h_step_26774 _ _ (ha _)]
    have hr : r1 ⊞₂ r2 ∈ ℒ := h_step_50765.box _ h_step_42292 _ h_step_42584
    have hsplit : R = c' ⊞₂ (r1 ⊞₂ r2) := by
      rw [e1, e2, aux_sym_9833.Cone.AuxNs2022.aux_eq_lem_2416 h_step_50765 h_step_5976 h_step_42292 h_step_42584]
    set r := r1 ⊞₂ r2 with h_step_19755
    have h_step_45126 : c ⊞₂ F = c' ⊞₂ F := by
      have key := eq_of_nnreal_lem_301 (aux_sym_9833.Cone.aux_sym_460 S (ha (k, τ))).eqv
        (aux_sym_9833.Cone.of_nnreal_lem_111 S (ha (k, τ)) (ϱ := 1) fun μ _ => aux_sym_4153 _ 0 μ) aux_sym_2439 h_step_32528 (g (k, τ))
      rw [one_smul] at key
      exact key
    have hx : aux_sym_6129 F (r ⊞₂ c') ≤ aux_sym_6129 F r + aux_sym_6129 F c' := by
      rw [h_step_36145 _ (h_step_50765.box _ hr _ h_step_5976), h_step_36145 _ hr, h_step_36145 _ h_step_5976]; norm_num
    have hy' : aux_sym_6129 r (F ⊞₂ c') ≤ aux_sym_6129 r F + aux_sym_6129 r c' := by
      rw [aux_sym_876 r (F ⊞₂ c'), aux_sym_4366.aux_eq_lem_10659 hi.symm h_step_45346 h_step_10659 (hNF _ h_step_5976).2 (hNF _ hr).2,
        aux_sym_876 r F, h_step_36145 _ hr, aux_sym_876 c' r]
      linarith
    have hcomm : R ⊞₂ F = r ⊞₂ (c ⊞₂ F) := by
      rw [hsplit, h_step_45126]
      calc (c' ⊞₂ r) ⊞₂ F = F ⊞₂ (r ⊞₂ c') := by rw [aux_sym_10020.aux_sym_7494, aux_sym_10020.aux_sym_7494 c' r]
        _ = r ⊞₂ (F ⊞₂ c') := Top.aux_eq_lem_14494 hx      hy'
        _ = r ⊞₂ (c' ⊞₂ F) := by rw [aux_sym_10020.aux_sym_7494 F c']
    have hcF : aux_sym_6129 c F = 0 := by
      rw [aux_sym_876]
      exact aux_eq_zero_lem_2159 (h_step_18364 (k, τ)).2 ((aux_sym_9833.Cone.aux_sym_460 S (ha _)).aux_sym_3123 _ (h_step_18364 (k, τ)).1)
        ((aux_sym_9833.Cone.aux_sym_460 S (ha _)).eqv.aux_sym_35 (h_step_18364 (k, τ)).1) h_step_10659
    have h_step_36781 : 0 ≤ aux_sym_6129 c r := aux_sym_9833.Cone.aux_lem_3482 S (ha _) (h_step_18364 (k, τ)).1 ((hNF _ hr).2.aux_lem_32935 h_step_42058.1)
    have hcc : aux_sym_6129 c c = aux_sym_9833.Cone.aux_decl_156 p n (a (k, τ)) (a (k, τ)) := aux_sym_9833.Cone.aux_eq_lem_13245 S (ha _) (ha _) (h_step_18364 (k, τ)).1
    rw [hcomm]
    have h1 := aux_sym_10020.aux_lem_27896 c r (c ⊞₂ F)
    have h2 := Top.aux_eq_lem_6650 c F
    rw [← aux_sym_2604, hcc] at h2
    linarith
  have h_step_45524 : ∑ i, aux_sym_9833.Cone.aux_decl_156 p n (a i) (a i) + aux_sym_2804 F ^ 2 ≤ aux_sym_6129 (y ⊞₂ F) (R ⊞₂ F) := by
    rw [aux_sym_876]
    have h1 := aux_sym_10020.aux_lem_27896 (R ⊞₂ F) y F
    have h2 : ∑ i, aux_sym_6129 (R ⊞₂ F) (zmodPrimeNnrealDef_6 S n (a i) fun o => E' ((), i.2) o + g i (Z o)) ≤ aux_sym_6129 (R ⊞₂ F) y :=
      aux_sym_4249.aux_sym_1256.sum_lem_175 _ _ _
    have h3 : ∑ i, aux_sym_9833.Cone.aux_decl_156 p n (a i) (a i) ≤
        ∑ i, aux_sym_6129 (R ⊞₂ F) (zmodPrimeNnrealDef_6 S n (a i) fun o => E' ((), i.2) o + g i (Z o)) :=
      Finset.sum_le_sum fun i _ => by rw [aux_sym_876]; exact hci i
    linarith
  apply Top.aux_eq_lem_12062
  · rw [aux_sym_10020.aux_eq_lem_15214, hny]
    linarith
  · rw [aux_sym_10020.aux_eq_lem_15214, hnR, h_step_47733]
    linarith

end Aux

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_lem_575 (w : AuxNs1686 L) {P : Nat.Primes} (hP : P ∈ w.aux_sym_5458) {n : ℕ} [NeZero ((P : ℕ) ^ n)] {κ : Type}
    [Fintype κ] [DecidableEq κ] [DecidableEq (L ≃ₐ[ℚ] L)] (a : κ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0)
    (ha : ∀ i, AuxNs5949 n (a i)) (aux_sym_4153 : ∀ i j μ, a i j μ ≤ 1) (aux_sym_3145 : ∀ i j μ, a i j μ = 0 ∨ a i j μ = 1)
    (h_step_6597 : ∀ k l τ, k ≠ l → aux_sym_9833.Cone.aux_decl_156 (P : ℕ) n (a (k, τ)) (a (l, τ)) = 0) {Δ : Type} [Fintype Δ] {Z : aux_sym_1797 → Δ}
    (aux_sym_5944 : AuxNs2909 Z) (E' : Unit × (L ≃ₐ[ℚ] L) → aux_sym_1797 → ZMod ((P : ℕ) ^ n)) (h_step_42058 : AuxNs2909 (fun o i => E' i o))
    (hi : Indep (fun o i => E' i o) Z) (g : κ × (L ≃ₐ[ℚ] L) → Δ → ZMod ((P : ℕ) ^ n))
    (aux_sym_5952 : AuxNs2909 (fun o (i : κ × (L ≃ₐ[ℚ] L)) => E' ((), i.2) o + g i (Z o))) :
    (aux_sym_4518 Finset.univ fun i : κ × (L ≃ₐ[ℚ] L) =>
        w.aux_sym_345.aux_decl_194 P n (a i) (fun o => E' ((), i.2) o + g i (Z o))) ⊞₂ w.aux_sym_27 P (aux_sym_9505 w.W Z) =
      (aux_sym_4518 Finset.univ fun p : Unit × (L ≃ₐ[ℚ] L) => w.aux_sym_345.aux_decl_194 P n (∑ k, a (k, p.2)) (E' p)) ⊞₂
        w.aux_sym_27 P (aux_sym_9505 w.W Z) := by
  by_cases h7 : 7 ≤ (P : ℕ)
  · have hip := MeasureGaloisNs12.alg_hom_finset_le_of_zmod_lem w hP a ha aux_sym_4153 aux_sym_3145 h_step_6597 aux_sym_5944 E' h_step_42058 hi g aux_sym_5952
    rw [w.aux_eq_lem_15641 hP aux_sym_5944.1] at hip
    erw [← (w.aux_sym_345.core P).aux_eq_lem_12468 aux_sym_5944.1] at hip
    simp only [aux_sym_9833.AuxNs1686.aux_decl_194, dif_pos h7] at hip
    rw [← aux_sym_9833.eq_of_finset_lem_235, ((w.aux_sym_345.core P).aux_eq_lem_14581 _ _).1] at hip
    have key := finset_sum_of_zmod_lem (w.aux_sym_345.sys P h7) a ha aux_sym_4153 h_step_6597 aux_sym_5944.1 E' h_step_42058 hi g aux_sym_5952 hip
    have aux_sym_4918 := congrArg (w.aux_sym_345.core P).aux_decl_62 key
    erw [(w.aux_sym_345.core P).aux_eq_lem_1073, (w.aux_sym_345.core P).aux_eq_lem_1073, (w.aux_sym_345.core P).aux_eq_lem_12468 aux_sym_5944.1] at aux_sym_4918
    simp only [aux_sym_9833.eq_of_finset_lem_235] at aux_sym_4918
    rw [w.aux_eq_lem_15641 hP aux_sym_5944.1]
    simp only [aux_sym_9833.AuxNs1686.aux_decl_194, dif_pos h7]
    exact aux_sym_4918
  · simp only [aux_sym_9833.AuxNs1686.aux_decl_194, dif_neg h7, eq_zero_of_finset_lem_21]

theorem aux_eq_zero_lem_1579 (w : AuxNs1686 L) {P : Nat.Primes} (hP : P ∈ w.aux_sym_5458) {n : ℕ} [NeZero ((P : ℕ) ^ n)] {κ : Type}
    [Fintype κ] [DecidableEq κ] [DecidableEq (L ≃ₐ[ℚ] L)] (a : κ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0)
    (ha : ∀ i, AuxNs5949 n (a i)) (aux_sym_4153 : ∀ i j μ, a i j μ ≤ 1) (aux_sym_3145 : ∀ i j μ, a i j μ = 0 ∨ a i j μ = 1)
    (h_step_6597 : ∀ k l τ, k ≠ l → aux_sym_9833.Cone.aux_decl_156 (P : ℕ) n (a (k, τ)) (a (l, τ)) = 0) {Δ : Type} [Fintype Δ] {Z : aux_sym_1797 → Δ}
    (aux_sym_5944 : AuxNs2909 Z) (E' : Unit × (L ≃ₐ[ℚ] L) → aux_sym_1797 → ZMod ((P : ℕ) ^ n)) (h_step_42058 : AuxNs2909 (fun o i => E' i o))
    (hi : Indep (fun o i => E' i o) Z) (g : κ × (L ≃ₐ[ℚ] L) → Δ → ZMod ((P : ℕ) ^ n))
    (aux_sym_5952 : AuxNs2909 (fun o (i : κ × (L ≃ₐ[ℚ] L)) => E' ((), i.2) o + g i (Z o))) :
    aux_sym_6129 (aux_sym_4518 Finset.univ fun i : κ × (L ≃ₐ[ℚ] L) =>
             w.aux_sym_345.aux_decl_194 P n (a i) (fun o => E' ((), i.2) o + g i (Z o))) (w.aux_sym_27 P (aux_sym_9505 w.W Z)) = 0 := by
  refine le_antisymm (MeasureGaloisNs12.alg_hom_finset_le_of_zmod_lem w hP a ha aux_sym_4153 aux_sym_3145 h_step_6597 aux_sym_5944 E' h_step_42058 hi g aux_sym_5952) ?_
  have hc := aux_sym_876 (aux_sym_4518 Finset.univ fun i : κ × (L ≃ₐ[ℚ] L) =>
      w.aux_sym_345.aux_decl_194 P n (a i) (fun o => E' ((), i.2) o + g i (Z o))) (w.aux_sym_27 P (aux_sym_9505 w.W Z))
  have h := aux_sym_4249.aux_sym_1256.sum_lem_175 (w.aux_sym_27 P (aux_sym_9505 w.W Z)) Finset.univ fun i : κ × (L ≃ₐ[ℚ] L) =>
    w.aux_sym_345.aux_decl_194 P n (a i) (fun o => E' ((), i.2) o + g i (Z o))
  have h0 : ∑ i : κ × (L ≃ₐ[ℚ] L), aux_sym_6129 (w.aux_sym_27 P (aux_sym_9505 w.W Z))
      (w.aux_sym_345.aux_decl_194 P n (a i) (fun o => E' ((), i.2) o + g i (Z o))) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    obtain ⟨hu, hind⟩ := of_zmod_lem_216 E' h_step_42058 hi g i
    rw [w.aux_eq_lem_15641 hP aux_sym_5944.1]
    exact w.eq_zero_of_zmod_nnreal_lem_11 P (ha i) hu hind
  exact le_of_le_of_eq ((le_of_eq h0.symm).trans h) hc.symm

end aux_sym_10207.AuxNs205.MeasureGaloisNs113
