module

public import Proofs.Measure.MeasureGaloisNumberFieldEq30
public import Proofs.Measure.MeasureGaloisNumberFieldLe211
public import Proofs.Measure.MeasureGaloisNumberFieldEq2
public import Proofs.Measure.MeasureGaloisNumberFieldEq
public import Proofs.Measure.MeasureGaloisNumberField192
public import Proofs.Measure.MeasureGaloisNumberFieldExists9
public import Proofs.Measure.MeasureGaloisNumberField202
public import Proofs.Measure.MeasureGaloisNumberFieldEq60
public import Proofs.Measure.MeasureGaloisNumberFieldLe261
public import Proofs.Measure.MeasureGaloisNumberField105
public import Proofs.Measure.MeasureGaloisNumberField36
import Proofs.Measure.MeasurableMeasureIntegralEqZero5
import Proofs.Integration.IntegralZmodPrime2
import Proofs.Measure.MeasureZmodNnreal21
import Proofs.ZMod.ZmodPrimeNnreal30

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs205.MeasureGaloisNs172
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : aux_sym_9833.Field.AuxNs305.AuxNs1686 L} {sc : AuxStruct286} {c : ℕ} {B : ℝ}
  (R : AuxNs205 w sc c B)

def aux_sym_10038 {ν : Type} {m : ℕ} (σ : ν → ZMod m) (e : (ν ⊕ ν) × (L ≃ₐ[ℚ] L) → ZMod m) :
    (ν ⊕ ν) × (L ≃ₐ[ℚ] L) → ZMod m :=
  fun j => Sum.elim (fun i => e (Sum.inl i, j.2) + σ i * e (Sum.inr i, j.2)) (fun i => e (Sum.inr i, j.2)) j.1

def aux_sym_3992 {ν : Type} {m : ℕ} (σ : ν → ZMod m) (E : (ν ⊕ ν) × (L ≃ₐ[ℚ] L) → aux_sym_1797 → ZMod m) :
    (ν ⊕ ν) × (L ≃ₐ[ℚ] L) → aux_sym_1797 → ZMod m :=
  fun j o => aux_sym_10038 σ (fun j' => E j' o) j

theorem eq_of_alg_hom_zmod_lem_6 {ν : Type} {m : ℕ} (σ : ν → ZMod m) (e : (ν ⊕ ν) × (L ≃ₐ[ℚ] L) → ZMod m) :
    aux_sym_10038 (-σ) (aux_sym_10038 σ e) = e := by
  funext j
  obtain ⟨j, τ⟩ := j
  rcases j with i | i
  · simp only [aux_sym_10038, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply]
    ring
  · simp only [aux_sym_10038, Sum.elim_inr]

def algHomZmodDef_2 {ν : Type} {m : ℕ} (σ : ν → ZMod m) :
    ((ν ⊕ ν) × (L ≃ₐ[ℚ] L) → ZMod m) ≃ ((ν ⊕ ν) × (L ≃ₐ[ℚ] L) → ZMod m) where
  toFun := aux_sym_10038 σ
  invFun := aux_sym_10038 (-σ)
  left_inv := eq_of_alg_hom_zmod_lem_6 σ
  right_inv e := by simpa using eq_of_alg_hom_zmod_lem_6 (-σ) e

def aux_sym_244 {ν : Type} (q q' : ν → ℕ) : ν ⊕ ν → ℕ := Sum.elim q q'

instance h_step_28670 {ν : Type} (q q' : ν → ℕ) [∀ i, NeZero (q i)] [∀ i, NeZero (q' i)] :
    ∀ j, NeZero (aux_sym_244 q q' j)
  | Sum.inl i => (inferInstance : NeZero (q i))
  | Sum.inr i => (inferInstance : NeZero (q' i))

def aux_decl_459 {D : Type} {ν : Type} {q q' : ν → ℕ} (X : ∀ i, aux_sym_1797 → aux_sym_8728 D (q i)) (Y : ∀ i, aux_sym_1797 → aux_sym_8728 D (q' i)) :
    ∀ j, aux_sym_1797 → aux_sym_8728 D (aux_sym_244 q q' j)
  | Sum.inl i => X i
  | Sum.inr i => Y i

open Classical in
theorem finset_of_alg_hom_zmod_lem (w : aux_sym_9833.Field.AuxNs305.AuxNs1686 L) {P : Nat.Primes} {n : ℕ} [NeZero ((P : ℕ) ^ n)]
    {ν : Type} [Fintype ν] {A : (ν ⊕ ν) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (hA : ∀ j, AuxNs5949 n (A j))
    (hle : ∀ i τ k μ, A (Sum.inl i, τ) k μ ≤ A (Sum.inr i, τ) k μ)
    {E : (ν ⊕ ν) × (L ≃ₐ[ℚ] L) → aux_sym_1797 → ZMod ((P : ℕ) ^ n)} (hE : AuxNs2909 fun o j => E j o)
    (σ : ν → ZMod ((P : ℕ) ^ n)) :
    (aux_sym_4518 Finset.univ fun j => w.aux_sym_345.aux_decl_194 P n (A j) (aux_sym_3992 σ E j)) =
      aux_sym_4518 Finset.univ fun j => w.aux_sym_345.aux_decl_194 P n (A j) (E j) := by
  by_cases h7 : 7 ≤ (P : ℕ)
  swap
  · simp only [AuxNs1686.aux_decl_194, dif_neg h7]
  change w.aux_sym_345.aux_decl_413 P n A (aux_sym_3992 σ E) = w.aux_sym_345.aux_decl_413 P n A E
  rw [AuxNs1686.eq_of_zmod_nnreal_lem_18 _ P h7, AuxNs1686.eq_of_zmod_nnreal_lem_18 _ P h7]
  congr 1
  have aux_sym_8036 : ∀ p : ν × (L ≃ₐ[ℚ] L),
      ((Sum.inl p.1, p.2) : (ν ⊕ ν) × (L ≃ₐ[ℚ] L)) ≠ (Sum.inr p.1, p.2) := fun p h => by simp at h
  let H : Finset (ν × (L ≃ₐ[ℚ] L)) → (ν ⊕ ν) × (L ≃ₐ[ℚ] L) → aux_sym_1797 → ZMod ((P : ℕ) ^ n) :=
    fun T j o => Sum.elim (fun i => if (i, j.2) ∈ T then E (Sum.inl i, j.2) o + σ i * E (Sum.inr i, j.2) o
      else E (Sum.inl i, j.2) o) (fun i => E (Sum.inr i, j.2) o) j.1
  have step : ∀ (T : Finset (ν × (L ≃ₐ[ℚ] L))) (p : ν × (L ≃ₐ[ℚ] L)), p ∉ T →
      H (insert p T) = zmodDef_11 (H T) (Sum.inl p.1, p.2) (Sum.inr p.1, p.2) (σ p.1) := by
    intro T p hp
    funext j o
    obtain ⟨j, τ⟩ := j
    rcases j with i | i
    · by_cases h : (i, τ) = p
      · subst h
        simp [H, zmodDef_11, hp]
      · have h' : ((Sum.inl i, τ) : (ν ⊕ ν) × (L ≃ₐ[ℚ] L)) ≠ (Sum.inl p.1, p.2) := by
          intro he
          apply h
          simp only [Prod.mk.injEq, Sum.inl.injEq] at he
          exact Prod.ext he.1 he.2
        simp [H, zmodDef_11, Function.update_apply, h', h]
    · simp [H, zmodDef_11, Function.update_apply]
  have key : ∀ T : Finset (ν × (L ≃ₐ[ℚ] L)), (AuxNs2909 fun o j => H T j o) ∧
      Cone.aux_decl_413 (w.aux_sym_345.sys P h7) n A (fun o j => H T j o) = Cone.aux_decl_413 (w.aux_sym_345.sys P h7) n A fun o j => E j o := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      have h0 : H ∅ = E := by
        funext j o
        obtain ⟨j, τ⟩ := j
        rcases j with i | i <;> simp [H]
      rw [h0]
      exact ⟨hE, rfl⟩
    | @insert p T hpT ih =>
      rw [step T p hpT]
      refine ⟨aux_sym_9833.AuxNs4172.aux_lem_15142 ih.1 (aux_sym_8036 p) (σ p.1), ?_⟩
      rw [← ih.2]
      have h_step_28198 : ∀ m, ∀ μ ∈ aux_sym_4249.AuxNs4096.aux_decl_165 (P : ℕ),
          A (Sum.inl p.1, p.2) (m + ((0 : Fin 2) : ℕ)) μ ≤ A (Sum.inr p.1, p.2) m μ :=
        fun m μ _ => by simpa using hle p.1 p.2 m μ
      have h_step_45126 := Cone.zmod_lem_109 (w.aux_sym_345.sys P h7) hA (aux_sym_8036 p) (0 : Fin 2) h_step_28198 1 (σ p.1) ih.1
      rw [← h_step_45126]
      congr 1
      funext o j
      by_cases hj : j = (Sum.inl p.1, p.2)
      · subst hj; simp [zmodDef_11]
      · simp [zmodDef_11, Function.update_apply, hj]
  have aux_sym_3246 : aux_sym_3992 σ E = H Finset.univ := by
    funext j o
    obtain ⟨j, τ⟩ := j
    rcases j with i | i <;> simp [H, aux_sym_3992, aux_sym_10038]
  rw [aux_sym_3246]
  exact (key Finset.univ).2

theorem of_alg_hom_zmod_lem_14 (w : aux_sym_9833.Field.AuxNs305.AuxNs1686 L) {P : Nat.Primes} (hP : P ∈ w.aux_sym_5458) {n : ℕ} {ε δ : ℝ}
    {ν : Type} [Fintype ν] [DecidableEq ν] {E : (ν ⊕ ν) × (L ≃ₐ[ℚ] L) → aux_sym_1797 → ZMod ((P : ℕ) ^ n)}
    {V W V' : ν → aux_sym_1797 → 𝓞 L} (hE : w.algHomZmodDef_5 P n ε E (Sum.elim V W)) (s : ν → 𝓞 L)
    (hs : ∀ i, s i = 1 ∨ s i = -1) (h : ∀ i, aux_sym_297 (fun o => V' i o ≠ V i o + s i * W i o) ≤ δ) :
    w.algHomZmodDef_5 P n (δ + 2 * ε) (aux_sym_3992 (fun i => w.aux_sym_3555 P n (s i)) E) (Sum.elim V' W) := by
  classical
  unfold aux_sym_9833.Field.AuxNs305.AuxNs1686.algHomZmodDef_5 at hE ⊢
  obtain ⟨hU, hpr⟩ := hE
  refine ⟨?_, fun α τ' => ?_⟩
  · have hU' : AuxNs2909 (fun o j => E j o) := by convert hU
    convert aux_sym_4249.aux_sym_1256.aux_sym_1069.aux_lem_17925      hU' (algHomZmodDef_2 fun i => w.aux_sym_3555 P n (s i)) <;> rfl
  · rcases α with i | i
    · have h_step_52148 : τ' • s i = s i := by
        rcases hs i with h1 | h1 <;> rw [h1]
        · exact smul_one τ'
        · rw [smul_neg, smul_one]
      have h0 := hpr (Sum.inl i) τ'
      have h1 := hpr (Sum.inr i) τ'
      simp only [Sum.elim_inl, Sum.elim_inr] at h0 h1 ⊢
      have hsub : {o | aux_sym_3992 (fun i => w.aux_sym_3555 P n (s i)) E (Sum.inl i, τ') o ≠ w.aux_sym_3555 P n (τ' • V' i o)} ⊆
          ({o | E (Sum.inl i, τ') o ≠ w.aux_sym_3555 P n (τ' • V i o)} ∪ {o | E (Sum.inr i, τ') o ≠ w.aux_sym_3555 P n (τ' • W i o)}) ∪
            {o | V' i o ≠ V i o + s i * W i o} := by
        intro o ho
        by_contra hn
        simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at hn
        apply ho
        obtain ⟨⟨e0, e1⟩, aux_sym_10544⟩ := hn
        simp only [aux_sym_3992, aux_sym_10038, Sum.elim_inl]
        rw [e0, e1, aux_sym_10544, smul_add, smul_mul', h_step_52148, map_add, w.aux_eq_lem_5339 hP]
      calc aux_sym_297 (fun o => aux_sym_3992 (fun i => w.aux_sym_3555 P n (s i)) E (Sum.inl i, τ') o ≠ w.aux_sym_3555 P n (τ' • V' i o))
          ≤ aux_sym_7730.real (({o | E (Sum.inl i, τ') o ≠ w.aux_sym_3555 P n (τ' • V i o)} ∪
              {o | E (Sum.inr i, τ') o ≠ w.aux_sym_3555 P n (τ' • W i o)}) ∪ {o | V' i o ≠ V i o + s i * W i o}) :=
            measureReal_mono hsub
        _ ≤ (ε + ε) + δ := by
            refine (measureReal_union_le _ _).trans (add_le_add ?_ (h i))
            exact (measureReal_union_le _ _).trans (add_le_add h0 h1)
        _ = δ + 2 * ε := by ring
    · have h1 := hpr (Sum.inr i) τ'
      have hε : 0 ≤ ε := le_trans measureReal_nonneg h1
      have hδ : 0 ≤ δ := le_trans measureReal_nonneg (h i)
      simp only [Sum.elim_inr] at h1 ⊢
      have h_step_45126 : ∀ o, aux_sym_3992 (fun i => w.aux_sym_3555 P n (s i)) E (Sum.inr i, τ') o = E (Sum.inr i, τ') o := fun o => by
        simp only [aux_sym_3992, aux_sym_10038, Sum.elim_inr]
      simp only [h_step_45126]
      linarith

theorem aux_lem_24402 {D : Type} [Fintype D] [DecidableEq D] {ν : Type} [Fintype ν] [DecidableEq ν] {q q' : ν → ℕ}
    [∀ i, NeZero (q i)] [∀ i, NeZero (q' i)] {X : ∀ i, aux_sym_1797 → aux_sym_8728 D (q i)} {Y : ∀ i, aux_sym_1797 → aux_sym_8728 D (q' i)}
    (h : AuxNs2909 (aux_sym_352 (fun o i => X i o) (fun o i => Y i o))) : AuxNs2909 fun o j => aux_decl_459 X Y j o := by
  have h' := aux_sym_4249.aux_sym_1256.aux_sym_1069.aux_lem_17925 h
    (Equiv.sumPiEquivProdPi fun j => aux_sym_8728 D (aux_sym_244 q q' j)).symm
  convert h' using 1
  funext o j
  rcases j with i | i <;> rfl

theorem aux_lem_10853 {D : Type} [Fintype D] [DecidableEq D] {ν : Type} [Fintype ν] [DecidableEq ν] {q q' : ν → ℕ}
    [∀ i, NeZero (q i)] [∀ i, NeZero (q' i)] {X : ∀ i, aux_sym_1797 → aux_sym_8728 D (q i)} {Y : ∀ i, aux_sym_1797 → aux_sym_8728 D (q' i)}
    (h : AuxNs2909 fun o j => aux_decl_459 X Y j o) (j : ν ⊕ ν) : AuxNs2909 (aux_decl_459 X Y j) :=
  aux_sym_4249.aux_sym_1256.aux_sym_1069.aux_sym_9113 (E := aux_decl_459 X Y j) (E' := fun o (k : {k // k ≠ j}) => aux_decl_459 X Y k o)
    (aux_sym_4249.aux_sym_1256.aux_sym_1069.aux_lem_17925 h (Equiv.piSplitAt j _))

theorem alg_hom_finset_of_card_lem {m : ℕ} {ν : Type} [Fintype ν] [DecidableEq ν] {q q' : ν → ℕ} [∀ i, NeZero (q i)]
    [∀ i, NeZero (q' i)] {a a' : ν → aux_sym_4209 L} (hν : 2 * (Fintype.card ν : ℝ) ≤ sc.T)
    (ha : ∀ i, AuxNs5212 w sc c B m (a i)) (ha' : ∀ i, AuxNs5212 w sc c B m (a' i)) (hq : ∀ i, aux_sym_7570 w sc m (q i))
    (hq' : ∀ i, aux_sym_7570 w sc m (q' i)) {X : ∀ i, aux_sym_1797 → aux_sym_8728 w.D (q i)} {Y : ∀ i, aux_sym_1797 → aux_sym_8728 w.D (q' i)}
    (hXY : AuxNs2909 (aux_sym_352 (fun o i => X i o) (fun o i => Y i o))) :
    w.AuxNs6522 (AuxStruct286.depth sc m) (fun p : (ν ⊕ ν) × (L ≃ₐ[ℚ] L) => Sum.elim a a' p.1 p.2)
      (Sum.elim (fun i => w.algHomDef_175 1 (X i)) fun i => w.algHomDef_175 1 (Y i))
      ((aux_sym_4518 Finset.univ fun i => R.aux_sym_3555 (a i) (q i) (X i)) ⊞₂ aux_sym_4518 Finset.univ fun i => R.aux_sym_3555 (a' i) (q' i) (Y i)) := by
  classical
  have hU := aux_lem_24402 hXY
  have h_step_7917 : ∀ j, AuxNs2909 (aux_decl_459 X Y j) := aux_lem_10853 hU
  have haS : ∀ j, AuxNs5212 w sc c B m (Sum.elim a a' j) := fun j => by
    rcases j with i | i
    exacts [ha i, ha' i]
  have h_step_32101 : ∀ j, aux_sym_7570 w sc m (aux_sym_244 q q' j) := fun j => by
    rcases j with i | i
    exacts [hq i, hq' i]
  have hT : (Fintype.card (ν ⊕ ν) : ℝ) ≤ sc.T := by
    rw [Fintype.card_sum]
    push_cast
    linarith
  have h := R.fld_2934 (ν := ν ⊕ ν) m (Sum.elim a a') (aux_sym_244 q q') (aux_decl_459 X Y) (fun _ => 1) hT haS h_step_32101 h_step_7917
    (fun _ => le_rfl)
  have h_step_3006 : (fun p : (ν ⊕ ν) × (L ≃ₐ[ℚ] L) => (fun _ : ν ⊕ ν => (1 : ℝ≥0)) p.1 • Sum.elim a a' p.1 p.2) =
      fun p => Sum.elim a a' p.1 p.2 := by
    funext p
    exact one_smul _ _
  have h_step_18435 : (fun j => w.algHomDef_175 1 (aux_decl_459 X Y j)) = Sum.elim (fun i => w.algHomDef_175 1 (X i)) fun i => w.algHomDef_175 1 (Y i) := by
    funext j
    rcases j with i | i <;> rfl
  have aux_sym_903 : (aux_sym_4518 Finset.univ fun j => (fun _ : ν ⊕ ν => (1 : ℝ≥0)) j •
      R.aux_sym_3555 (Sum.elim a a' j) (aux_sym_244 q q' j) (aux_decl_459 X Y j)) =
      (aux_sym_4518 Finset.univ fun i => R.aux_sym_3555 (a i) (q i) (X i)) ⊞₂ aux_sym_4518 Finset.univ fun i => R.aux_sym_3555 (a' i) (q' i) (Y i) := by
    simp only [one_smul]
    exact aux_sym_10207.AuxNs205.finset_eq_lem_83 hU _ (fun j => R.aux_sym_3123 _ (haS j) (h_step_32101 j) (h_step_7917 j))
      (fun j => R.fix _ (haS j) (h_step_32101 j) (h_step_7917 j))
  rw [h_step_3006, h_step_18435, aux_sym_903] at h
  exact h

theorem dist_finset_le_of_card_lem_2 {ν : Type} [Fintype ν] [DecidableEq ν] {m : ℕ} {q q' q'' : ν → ℕ}
    [∀ i, NeZero (q i)] [∀ i, NeZero (q' i)] [∀ i, NeZero (q'' i)] {a a' : ν → aux_sym_4209 L}
    (hν : 2 * (Fintype.card ν : ℝ) ≤ sc.T) (hc : 1 ≤ c) (ha : ∀ i, AuxNs5212 w sc c B m (a i)) (ha' : ∀ i, AuxNs5212 w sc c B m (a' i))
    (hle : ∀ i τ k μ, a i τ k μ ≤ a' i τ k μ) (hq : ∀ i, aux_sym_7570 w sc m (q i)) (hq' : ∀ i, aux_sym_7570 w sc m (q' i))
    (hq'' : ∀ i, aux_sym_7570 w sc m (q'' i)) {X : ∀ i, aux_sym_1797 → aux_sym_8728 w.D (q i)} {Y : ∀ i, aux_sym_1797 → aux_sym_8728 w.D (q' i)}
    {X' : ∀ i, aux_sym_1797 → aux_sym_8728 w.D (q'' i)} (hXY : AuxNs2909 (aux_sym_352 (fun o i => X i o) (fun o i => Y i o)))
    (h_step_31549 : AuxNs2909 (aux_sym_352 (fun o i => X' i o) (fun o i => Y i o))) (s : ν → 𝓞 L) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (h : ∀ i, aux_sym_297 (fun o => w.algHomDef_175 1 (X' i) o ≠ w.algHomDef_175 1 (X i) o + s i * w.algHomDef_175 1 (Y i) o) ≤ sc.τ / 8) :
    dist ((aux_sym_4518 Finset.univ fun i => R.aux_sym_3555 (a i) (q'' i) (X' i)) ⊞₂ aux_sym_4518 Finset.univ fun i => R.aux_sym_3555 (a' i) (q' i) (Y i))
      ((aux_sym_4518 Finset.univ fun i => R.aux_sym_3555 (a i) (q i) (X i)) ⊞₂ aux_sym_4518 Finset.univ fun i => R.aux_sym_3555 (a' i) (q' i) (Y i)) ≤
      sc.e * sc.T ^ 2 := by
  classical
  rcases isEmpty_or_nonempty ν with h_step_12390 | ⟨⟨i₀⟩⟩
  ·
    have h0 : ∀ f : ν → w.W.M.F, aux_sym_4518 Finset.univ f = 0 := fun f => by
      rw [Finset.univ_eq_empty]
      unfold aux_sym_4518
      simp
    simp only [h0, dist_self]
    exact mul_nonneg (le_of_lt sc.aux_sym_1729) (sq_nonneg _)
  obtain ⟨hm1, hmn, g, h_step_4520, -, -⟩ := ha i₀
  have h_step_446 : (AuxStruct286.depth sc m).n = m := AuxStruct286.aux_eq_lem_8452 hm1 hmn
  have hx := alg_hom_finset_of_card_lem R hν ha ha' hq'' hq' h_step_31549
  have hx' := alg_hom_finset_of_card_lem R hν ha ha' hq hq' hXY
  obtain ⟨⟨⟨-, h_step_37521⟩, -, -, h_step_49283, h_step_38957, -⟩, -, h_step_12496, aux_sym_10160⟩ := h_step_4520
  have aux_sym_7472 : w.AuxStruct101 sc.ω := aux_sym_9833.Field.AuxNs305.AuxNs1686.AuxNs1736.aux_sym_1790 w h_step_12496
  have aux_sym_1538 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_le_lem_2
  have h_step_40507 : (Fintype.card w.D : ℝ) ≤ w.aux_sym_9065 := w.card_le_lem_138
  have h_step_18879 : 1 ≤ w.aux_sym_9065 := aux_sym_1538.trans h_step_40507
  have hT : 100 ≤ sc.T := sc.aux_sym_5686
  have h_step_45000 : w.aux_sym_9065 ≤ sc.T := (le_self_pow₀ h_step_18879 (by norm_num : (10 : ℕ) ≠ 0)).trans aux_sym_10160
  have h32 : 32 * w.aux_sym_9065 ≤ sc.T := by
    rcases le_or_gt w.aux_sym_9065 2 with h2 | h2
    · linarith
    · have h_step_256 : (2 : ℝ) ^ 9 ≤ w.aux_sym_9065 ^ 9 := pow_le_pow_left₀ (by norm_num) h2.le 9
      have h_step_42554 : w.aux_sym_9065 ^ 10 = w.aux_sym_9065 * w.aux_sym_9065 ^ 9 := by ring
      nlinarith
  have aux_sym_9572 : 1 ≤ sc.T := by linarith
  have hc0 : c ≠ 0 := by omega
  have hβ : sc.T ≤ g.β := (le_self_pow₀ aux_sym_9572 hc0).trans h_step_49283
  have h_step_45916 : 0 < g.β := by linarith
  have h_step_17974 : 1 ≤ g.β * sc.T := by nlinarith
  have hlo : g.β * sc.T ≤ sc.lo := (le_self_pow₀ h_step_17974 hc0).trans h_step_38957
  have h_step_11548 : 1 ≤ sc.lo := h_step_17974.trans hlo
  have hτ : 0 < sc.τ := sc.aux_sym_3445
  have h_step_34208 : 1 ≤ sc.τ * g.β := by
    have := mul_le_mul_of_nonneg_right h_step_37521 h_step_45916.le
    rwa [inv_mul_cancel₀ h_step_45916.ne'] at this
  have h_step_33208 : (Fintype.card w.D : ℝ) ≤ sc.τ / 32 * sc.lo := by
    have e1 : sc.τ * (g.β * sc.T) ≤ sc.τ * sc.lo := mul_le_mul_of_nonneg_left hlo hτ.le
    have e2 : sc.τ * g.β * (32 * w.aux_sym_9065) ≤ sc.τ * g.β * sc.T :=
      mul_le_mul_of_nonneg_left h32 (by positivity)
    have aux_sym_7858 : w.aux_sym_9065 ≤ sc.τ * g.β * w.aux_sym_9065 := le_mul_of_one_le_left (by linarith) h_step_34208
    linarith
  have h_step_46249 : Loc (fun _ : aux_sym_1797 => ()) := ⟨∅, fun _ _ _ => rfl⟩
  have h_step_8519 : H (fun _ : aux_sym_1797 => ()) ≤ (AuxStruct286.depth sc m).T ^ 2 := by
    have : H (fun _ : aux_sym_1797 => ()) = 0 := by simp [H, aux_sym_297]
    rw [this]
    positivity
  have key := dist_le_of_alg_hom_zmod_lem (sd := AuxStruct286.depth sc m) h_step_45000 aux_sym_7472 hx hx' h_step_46249 h_step_46249 h_step_8519 h_step_8519
    (s := 0) (s' := 0) zero_le_one zero_le_one (η := 0) ?_
  · simp only [aux_sym_10020.nnreal_eq_zero_lem_2, aux_sym_10020.aux_sym_4274] at key
    calc _ ≤ 0 + (AuxStruct286.depth sc m).e * (AuxStruct286.depth sc m).T ^ 2 := key
      _ = sc.e * sc.T ^ 2 := by rw [zero_add]; rfl
  intro P hP
  have hSp : P ∈ w.aux_sym_5458 := aux_sym_7472 hP
  have h_step_43370 : (P : ℝ) ≤ sc.Y := (sc.aux_sym_7862 P hP).2
  have h_step_33655 : 0 ≤ sc.Y := (Nat.cast_nonneg _).trans h_step_43370
  have h_step_1237 : ((P : ℕ) : ℝ) ^ m ≤ sc.Y ^ m := pow_le_pow_left₀ (Nat.cast_nonneg _) h_step_43370 m
  have h_step_48348 : 0 ≤ sc.Y ^ m := pow_nonneg h_step_33655 m
  set Q : ℕ := ⌈sc.Y ^ m * sc.lo⌉₊ with h_step_49587
  have h_step_30814 : sc.Y ^ m * sc.lo ≤ (Q : ℝ) := Nat.le_ceil _
  have h_step_12739 : ∀ j, Q ≤ aux_sym_244 q q' j := fun j => by
    rcases j with i | i
    · exact Nat.ceil_le.2 (hq i).1
    · exact Nat.ceil_le.2 (hq' i).1
  have h_step_14637 : ((P : ℕ) : ℝ) ^ m ≤ sc.Y ^ m * sc.lo := h_step_1237.trans (le_mul_of_one_le_right h_step_48348 h_step_11548)
  have hPQ : (P : ℕ) ^ (AuxStruct286.depth sc m).n ≤ Q := by
    rw [h_step_446]
    have : (((P : ℕ) ^ m : ℕ) : ℝ) ≤ (Q : ℝ) := by
      push_cast
      exact h_step_14637.trans h_step_30814
    exact_mod_cast this
  have hP1 : (1 : ℝ) ≤ ((P : ℕ) : ℝ) ^ m := one_le_pow₀ (by exact_mod_cast P.prop.one_lt.le)
  have h_step_18664 : (0 : ℝ) < (Q : ℝ) := by linarith
  have hε : (Fintype.card w.D : ℝ) * (((P : ℕ) ^ (AuxStruct286.depth sc m).n : ℕ) : ℝ) / (Q : ℝ) ≤ sc.τ / 32 := by
    rw [div_le_iff₀ h_step_18664, h_step_446]
    push_cast
    calc (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ m ≤ (Fintype.card w.D : ℝ) * sc.Y ^ m :=
          mul_le_mul_of_nonneg_left h_step_1237 (by positivity)
      _ ≤ sc.τ / 32 * sc.lo * sc.Y ^ m := mul_le_mul_of_nonneg_right h_step_33208 h_step_48348
      _ = sc.τ / 32 * (sc.Y ^ m * sc.lo) := by ring
      _ ≤ sc.τ / 32 * (Q : ℝ) := mul_le_mul_of_nonneg_left h_step_30814 (by positivity)
  obtain ⟨E', h_step_42058⟩ := w.alg_hom_zmod_exists_lem_4 hSp (AuxStruct286.depth sc m).n (ν := ν ⊕ ν) (q := aux_sym_244 q q') Q hPQ h_step_12739
    (aux_decl_459 X Y) (aux_lem_24402 hXY)
  have h_step_18435 : (fun j => w.algHomDef_175 1 (aux_decl_459 X Y j)) = Sum.elim (fun i => w.algHomDef_175 1 (X i)) fun i => w.algHomDef_175 1 (Y i) := by
    funext j
    rcases j with i | i <;> rfl
  rw [h_step_18435] at h_step_42058
  have hE := of_alg_hom_zmod_lem_14 w hSp h_step_42058 s hs h
  have hA : ∀ j : (ν ⊕ ν) × (L ≃ₐ[ℚ] L), AuxNs5949 (AuxStruct286.depth sc m).n (Sum.elim a a' j.1 j.2) := by
    rintro ⟨j, τ⟩
    rw [h_step_446]
    rcases j with i | i
    · obtain ⟨-, -, g, -, -, hon⟩ := ha i
      exact (hon τ).1
    · obtain ⟨-, -, g, -, -, hon⟩ := ha' i
      exact (hon τ).1
  refine ⟨aux_sym_3992 (fun i => w.aux_sym_3555 P (AuxStruct286.depth sc m).n (s i)) E', E',
    ⟨hE.1, fun α τ => (hE.2 α τ).trans (by change _ ≤ sc.τ; linarith)⟩,
    ⟨h_step_42058.1, fun α τ => (h_step_42058.2 α τ).trans (by change _ ≤ sc.τ; linarith)⟩, ?_⟩
  have hcone := finset_of_alg_hom_zmod_lem w (A := fun j => Sum.elim a a' j.1 j.2) (E := E') hA
    (fun i τ k μ => hle i τ k μ) (by convert h_step_42058.1) (fun i => w.aux_sym_3555 P (AuxStruct286.depth sc m).n (s i))
  simp only [hcone, dist_self, le_refl]

end aux_sym_10207.AuxNs205.MeasureGaloisNs172
