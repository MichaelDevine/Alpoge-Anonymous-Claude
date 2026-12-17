module
public import Proofs.Derivation.DerivationMatrixDet3
public import Proofs.NumberField.NumberFieldMvpolyMatrixEq25
public import Proofs.General.AuxLeLemmas21
public import Proofs.IntermediateField.IntermediateFieldDerivationSubmoduleEqZero4

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs1934.aux_sym_66
open aux_sym_4157 Module aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_7037.Field aux_sym_5167.V.aux_sym_6479 aux_sym_5167.V.aux_sym_6479.AuxNs370
open aux_sym_5167.AuxNs105.AuxNs2938.AuxNs2937
open aux_sym_5167.V.aux_sym_6479.aux_sym_66 (aux_sym_195)
open Fintype (card)

private theorem aux_sym_6714 {σ : Type} {P : MvPolynomial σ ℤ} {g g' : ℕ} (h : aux_sym_388 g P)
    (hg : g ≤ g') : aux_sym_388 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

private theorem aux_sym_10705 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ}
    (h : aux_sym_9536 g y x) (hg : g ≤ g') : aux_sym_9536 g' y x := by
  obtain ⟨H, hH, hb, he⟩ := h
  exact ⟨H, hH, aux_sym_6714 hb hg, he⟩

private theorem aux_lem_19447 {τ K : Type} [CommRing K] (y : τ → K) {g : ℕ} (hg : 1 ≤ g) :
    aux_sym_9536 g y 0 := by
  classical
  refine ⟨MvPolynomial.X none, MvPolynomial.X_ne_zero _, ⟨?_, ?_⟩, by simp⟩
  · rw [MvPolynomial.totalDegree_X]
    exact hg
  · rw [MvPolynomial.support_X, Finset.sum_singleton, MvPolynomial.coeff_X_same]
    simpa using Nat.one_le_two_pow

private theorem aux_lem_12297 {τ K : Type} [CommRing K] (y : τ → K) {g : ℕ} (hg : 1 ≤ g) :
    aux_sym_9536 g y 1 := by
  classical
  have aux_sym_8036 : (Finsupp.single (none : Option τ) 1) ≠ 0 := Finsupp.single_ne_zero.2 one_ne_zero
  set P : MvPolynomial (Option τ) ℤ := MvPolynomial.X none - 1 with hP
  have hc : ∀ a, P.coeff a = (if Finsupp.single none 1 = a then 1 else 0) - if 0 = a then 1 else 0 :=
    fun a => by rw [hP, MvPolynomial.coeff_sub, MvPolynomial.coeff_X, MvPolynomial.coeff_one]
  refine ⟨P, fun h => ?_, ⟨?_, ?_⟩, by simp [hP]⟩
  · have h0 := hc 0
    rw [h, if_neg aux_sym_8036, if_pos rfl] at h0
    simp at h0
  · refine (MvPolynomial.totalDegree_sub _ _).trans ?_
    rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_one]
    simpa using hg
  · calc ∑ a ∈ P.support, (P.coeff a).natAbs ≤ ∑ a ∈ {Finsupp.single none 1, 0}, (P.coeff a).natAbs := by
          refine Finset.sum_le_sum_of_subset fun a ha => ?_
          rw [MvPolynomial.mem_support_iff, hc] at ha
          simp only [Finset.mem_insert, Finset.mem_singleton]
          by_contra h
          push_neg at h
          rw [if_neg (Ne.symm h.1), if_neg (Ne.symm h.2)] at ha
          exact ha (sub_self 0)
      _ = 2 := by
          rw [Finset.sum_pair aux_sym_8036, hc, hc, if_pos rfl, if_neg aux_sym_8036.symm, if_neg aux_sym_8036, if_pos rfl]
          norm_num
      _ ≤ 2 ^ g := by simpa using Nat.pow_le_pow_right two_pos hg

private theorem aux_lem_11379 {τ K : Type} [CommRing K] (y : τ → K) {g : ℕ} (hg : 1 ≤ g) (p : Prop)
    [Decidable p] : aux_sym_9536 g y (if p then 1 else 0) := by
  split_ifs
  exacts [aux_lem_12297 y hg, aux_lem_19447 y hg]

private theorem aux_le_lem_9760 {X : AuxStruct121} {g : ℕ} (h : X.AuxNs32 g) : X.s ≤ g :=
  le_trans (Nat.le_add_left _ _) h.card_le

private theorem aux_le_lem_712 {X : AuxStruct121} {g : ℕ} (h : X.AuxNs32 g) (i : Fin X.s) : 1 ≤ g :=
  (Nat.one_le_iff_ne_zero.2 (Fin.pos i).ne').trans (aux_le_lem_9760 h)

private theorem submodule_mem_of_derivation_lem_4 (expansion : intermediateFieldDerivationSumDef_2) (X : AuxStruct121) {E : Derivation ℚ X.K X.K}
    (hE : ∀ x ∈ X.κ, E x = 0) : E ∈ Submodule.span X.K (Set.range X.D) := by
  rw [expansion X.K X.κ X.s X.T X.D X.basis ⟨fun i x hx => X.vertical i x hx, X.dual⟩ E hE]
  exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)

private theorem lin_indep_lem_56 (X : AuxStruct121) : LinearIndependent X.K X.D := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have h := congrArg (fun E : Derivation ℚ X.K X.K => E (X.T i)) hc
  simpa [sum_eq_of_derivation_finset_lem_7, X.dual] using h

private theorem aux_lem_3672 (X : AuxStruct121) {g : ℕ} (hX : X.AuxNs32 g) : X.AuxNs670 g X.D :=
  ⟨X.vertical, lin_indep_lem_56 X, fun a i => by
    rw [X.dual]
    exact aux_lem_11379 _ (aux_le_lem_712 hX i) _⟩

private theorem aux_lem_5432 (expansion : intermediateFieldDerivationSumDef_2) (X : AuxStruct121) {r : ℕ}
    {v : Fin r → Derivation ℚ X.K X.K} (h_step_18910 : ∀ a, ∀ x ∈ X.κ, v a x = 0) (aux_sym_6589 : LinearIndependent X.K v) :
    ∃ (μ : Type) (_ : Fintype μ) (ι : μ → Fin X.s), LinearIndependent X.K (Sum.elim v (X.D ∘ ι)) ∧
      Submodule.span X.K (Set.range (Sum.elim v (X.D ∘ ι))) = Submodule.span X.K (Set.range X.D) := by
  classical
  have hs : LinearIndepOn X.K id (Set.range v) := aux_sym_6589.linearIndepOn_id
  have hst : Set.range v ⊆ Set.range v ∪ Set.range X.D := Set.subset_union_left
  have hbt := hs.extend_subset hst
  have hvb := hs.subset_extend hst
  have aux_sym_8993 := hs.subset_span_extend hst
  have h_step_8315 := hs.linearIndepOn_extend hst
  set b := hs.extend hst
  have hfin : (b \ Set.range v).Finite :=
    ((Set.finite_range v).union (Set.finite_range X.D)).subset (Set.sdiff_subset.trans hbt)
  have h_step_13995 : Set.range v ∪ Set.range X.D ⊆ Submodule.span X.K (Set.range X.D) := by
    rintro _ (⟨a, rfl⟩ | ⟨l, rfl⟩)
    · exact submodule_mem_of_derivation_lem_4 expansion X (h_step_18910 a)
    · exact Submodule.subset_span ⟨l, rfl⟩
  let d : ↥(b \ Set.range v) → Derivation ℚ X.K X.K := fun x => x.1
  have h_step_45764 : ∀ x : ↥(b \ Set.range v), ∃ l, X.D l = x.1 := fun x => by
    rcases hbt x.2.1 with h | h
    · exact absurd h x.2.2
    · exact h
  choose ι hι using h_step_45764
  have h_step_40259 : X.D ∘ ι = d := funext hι
  have hrange : b ⊆ Set.range (Sum.elim v d) := by
    intro y hy
    by_cases h : y ∈ Set.range v
    · obtain ⟨a, rfl⟩ := h
      exact ⟨.inl a, rfl⟩
    · exact ⟨.inr ⟨y, hy, h⟩, rfl⟩
  have hsub : Set.range (Sum.elim v d) ⊆ b := by
    rintro _ ⟨k | x, rfl⟩
    · exact hvb ⟨k, rfl⟩
    · exact x.2.1
  have hinj : Function.Injective (Sum.elim v d) := by
    rintro (a | x) (a' | x') h <;> simp only [Sum.elim_inl, Sum.elim_inr] at h
    · exact congrArg _ (aux_sym_6589.injective h)
    · exact absurd ⟨a, h⟩ x'.2.2
    · exact absurd ⟨a', h.symm⟩ x.2.2
    · exact congrArg _ (Subtype.ext h)
  have hli : LinearIndependent X.K (Sum.elim v d) :=
    h_step_8315.comp (fun k => (⟨Sum.elim v d k, hsub ⟨k, rfl⟩⟩ : b)) fun k k' h => hinj (congrArg Subtype.val h)
  have hmem : ∀ k, Sum.elim v d k ∈ Submodule.span X.K (Set.range X.D) := fun k => h_step_13995 (hbt (hsub ⟨k, rfl⟩))
  refine ⟨↥(b \ Set.range v), hfin.fintype, ι, ?_, ?_⟩ <;> rw [h_step_40259]
  · exact hli
  · refine le_antisymm ?_ ?_
    · exact Submodule.span_le.2 (by rintro _ ⟨k, rfl⟩; exact hmem k)
    · rw [Submodule.span_le]
      intro y hy
      exact Submodule.span_mono hrange (aux_sym_8993 (Or.inr hy))

private theorem eq_zero_of_derivation_submodule_lem_2 (expansion : intermediateFieldDerivationSumDef_2) (X : AuxStruct121) {K' : Type} [Field K']
    (j : X.K →+* K') {κ : Type} [Fintype κ] [DecidableEq κ] (u : κ → Derivation ℚ X.K X.K)
    (hu : LinearIndependent X.K u) (hκ : ∀ k, ∀ x ∈ X.κ, u k x = 0)
    (h_step_26873 : Submodule.span X.K (Set.range u) = Submodule.span X.K (Set.range X.D)) (g : κ → K')
    (hg : ∀ x, ∑ k, g k * j (u k x) = 0) : g = 0 := by
  have hD : ∀ l, ∃ c : κ → X.K, ∑ k, c k • u k = X.D l := fun l => by
    rw [← Submodule.mem_span_range_iff_exists_fun, h_step_26873]
    exact Submodule.subset_span ⟨l, rfl⟩
  choose F hF using hD
  have aux_sym_4200 : ∀ k, u k = ∑ m, u k (X.T m) • X.D m := fun k =>
    expansion X.K X.κ X.s X.T X.D X.basis ⟨fun i x hx => X.vertical i x hx, X.dual⟩ (u k) (hκ k)
  have key : ∀ k i, ∑ m, u k (X.T m) * F m i = if k = i then 1 else 0 := by
    intro k
    have h2 : ∑ i, (∑ m, u k (X.T m) * F m i) • u i = u k := by
      conv_rhs => rw [aux_sym_4200 k]
      simp only [← hF, Finset.smul_sum, smul_smul, Finset.sum_smul]
      exact Finset.sum_comm
    have h1 : ∑ i, ((∑ m, u k (X.T m) * F m i) - if k = i then 1 else 0) • u i = 0 := by
      simp [sub_smul, Finset.sum_sub_distrib, h2, ite_smul]
    intro i
    exact sub_eq_zero.1 (Fintype.linearIndependent_iff.1 hu _ h1 i)
  funext k
  calc g k = ∑ i, g i * j (∑ m, u i (X.T m) * F m k) := by simp [key, apply_ite j]
    _ = ∑ m, (∑ i, g i * j (u i (X.T m))) * j (F m k) := by
        simp only [map_sum, map_mul, Finset.mul_sum, Finset.sum_mul, mul_assoc]
        exact Finset.sum_comm
    _ = 0 := by simp [hg]

variable {X X' : AuxStruct121} (ε : AuxStruct121.AuxNs447 X X')

private theorem sum_eq_of_derivation_lem_9 (ext : AuxNs5957.intermediateFieldDerivationDef_13) (E : Derivation ℚ X'.K X'.K)
    (hE : ∀ x ∈ X'.κ, E x = 0) (x : X.K) : E (ε.j x) = ∑ l, E (X'.T (ε.e l)) * ε.j (X.D l x) := by
  let _ : Algebra X.K X'.K := ε.j.toAlgebra
  let f : X.K →ₗ[ℚ] X'.K := E.toLinearMap.comp ε.j.toRatAlgHom.toLinearMap -
    ∑ l, E (X'.T (ε.e l)) • ε.j.toRatAlgHom.toLinearMap.comp (X.D l).toLinearMap
  have hf : ∀ y, f y = E (ε.j y) - ∑ l, E (X'.T (ε.e l)) * ε.j (X.D l y) := fun y => by simp [f]
  let F : Derivation ℚ X.K X'.K := Derivation.mk' f fun a b => by
    rw [Algebra.smul_def, Algebra.smul_def, RingHom.algebraMap_toAlgebra, hf, hf, hf, map_mul,
      Derivation.leibniz]
    have hs : ∑ l, E (X'.T (ε.e l)) * ε.j (X.D l (a * b)) =
        ε.j a * ∑ l, E (X'.T (ε.e l)) * ε.j (X.D l b) + ε.j b * ∑ l, E (X'.T (ε.e l)) * ε.j (X.D l a) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]
      ring
    rw [hs, smul_eq_mul, smul_eq_mul]
    ring
  have hF0 : ∀ y, F y = f y := fun y => rfl
  have hF : F = 0 := ext X.K X.κ X'.K (Fin X.s) X.T X.basis F (fun y hy => ?_) (fun i => ?_)
  · have h0 := congrArg (fun G : Derivation ℚ X.K X'.K => G x) hF
    simp only [hF0, hf, Derivation.zero_apply, sub_eq_zero] at h0
    exact h0
  · rw [hF0, hf, hE _ (ε.const y hy)]
    simp [X.vertical _ y hy]
  · rw [hF0, hf, ← ε.coord]
    simp [X.dual, apply_ite, Finset.sum_ite_eq']

private theorem aux_eq_lem_10159 (ext : AuxNs5957.intermediateFieldDerivationDef_13) (l : Fin X.s) (y : X.K) :
    X'.D (ε.e l) (ε.j y) = ε.j (X.D l y) := by
  rw [sum_eq_of_derivation_lem_9 ε ext _ (X'.vertical _) y]
  simp [X'.dual]

private theorem aux_eq_zero_lem_713 (ext : AuxNs5957.intermediateFieldDerivationDef_13) {i : Fin X'.s} (hi : ∀ l, ε.e l ≠ i) (y : X.K) :
    X'.D i (ε.j y) = 0 := by
  rw [sum_eq_of_derivation_lem_9 ε ext _ (X'.vertical _) y]
  exact Finset.sum_eq_zero fun m _ => by rw [X'.dual, if_neg (Ne.symm (hi m)), zero_mul]

private def lift (u : Derivation ℚ X.K X.K) : Derivation ℚ X'.K X'.K :=
  ∑ l, ε.j (u (X.T l)) • X'.D (ε.e l)

private theorem aux_eq_lem_116 (u : Derivation ℚ X.K X.K) (x : X'.K) :
    lift ε u x = ∑ l, ε.j (u (X.T l)) * X'.D (ε.e l) x := by
  simp only [lift, sum_eq_of_derivation_finset_lem_7, Derivation.smul_apply, smul_eq_mul]

private theorem eq_zero_of_derivation_lem_44 (u : Derivation ℚ X.K X.K) : ∀ x ∈ X'.κ, lift ε u x = 0 := fun x hx => by
  rw [aux_eq_lem_116]
  simp [X'.vertical _ x hx]

private theorem aux_lem_116 (expansion : intermediateFieldDerivationSumDef_2) (ext : AuxNs5957.intermediateFieldDerivationDef_13) {u : Derivation ℚ X.K X.K}
    (hu : ∀ x ∈ X.κ, u x = 0) (y : X.K) : lift ε u (ε.j y) = ε.j (u y) := by
  rw [aux_eq_lem_116]
  simp_rw [aux_eq_lem_10159 ε ext]
  conv_rhs => rw [expansion X.K X.κ X.s X.T X.D X.basis ⟨fun i z hz => X.vertical i z hz, X.dual⟩ u hu]
  simp [map_sum]

private theorem aux_lem_29869 (u : Derivation ℚ X.K X.K) (l : Fin X.s) :
    lift ε u (X'.T (ε.e l)) = ε.j (u (X.T l)) := by
  rw [aux_eq_lem_116]
  simp [X'.dual]

private theorem eq_zero_of_derivation_lem_48 (u : Derivation ℚ X.K X.K) {i : Fin X'.s} (hi : ∀ l, ε.e l ≠ i) :
    lift ε u (X'.T i) = 0 := by
  rw [aux_eq_lem_116]
  exact Finset.sum_eq_zero fun m _ => by rw [X'.dual, if_neg (hi m), mul_zero]

private theorem submodule_ne_of_derivation_lem (expansion : intermediateFieldDerivationSumDef_2) {E : Derivation ℚ X'.K X'.K}
    (hE : ∀ x ∈ X'.κ, E x = 0) (h0 : ∀ m, E (X'.T (ε.e m)) = 0) :
    E ∈ Submodule.span X'.K (Set.range fun i : {i : Fin X'.s // ∀ l, ε.e l ≠ i} => X'.D i.1) := by
  rw [expansion X'.K X'.κ X'.s X'.T X'.D X'.basis ⟨fun i x hx => X'.vertical i x hx, X'.dual⟩ E hE]
  refine Submodule.sum_mem _ fun i _ => ?_
  by_cases hi : ∃ l, ε.e l = i
  · obtain ⟨l, rfl⟩ := hi
    rw [h0, zero_smul]
    exact Submodule.zero_mem _
  · push_neg at hi
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)

private theorem eq_of_option_lem_5 (w : Option Nat.Primes) : aux_sym_5179 w 1 = 1 := by
  cases w <;> simp [aux_sym_5179]

private theorem aux_le_lem_3525 (x : ℚ) : 0 ≤ ht x := by
  unfold aux_sym_4157.ht
  apply div_nonneg _ (Nat.cast_nonneg _)
  exact Height.zero_le_logHeight₁ x

private theorem aux_lem_20275 {Y : AuxStruct121} {g e e' : ℕ} {J : ℝ} (h : Y.AuxNs1374 g e J) (he : e' ≤ e) :
    Y.AuxNs1374 g e' J := by
  obtain ⟨hs, hT, ⟨aux_sym_5952, hc⟩, hgen⟩ := h
  refine ⟨hs, hT, ⟨le_trans (by exact_mod_cast he) aux_sym_5952, fun k => le_trans ?_ (hc k)⟩,
    fun f hf => hgen f (aux_sym_10705 hf he)⟩
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast he) (aux_le_lem_3525 _)

private abbrev auxDef_10266 : Type := {i : Fin X'.s // ∀ l, ε.e l ≠ i}

private def aux_sym_10879 {r : ℕ} (v : Fin r → Derivation ℚ X.K X.K) :
    Fin r ⊕ auxDef_10266 ε → Derivation ℚ X'.K X'.K :=
  Sum.elim (fun a => lift ε (v a)) fun i => X'.D i.1

private def derivationDef_77 {r : ℕ} (v : Fin r → Derivation ℚ X.K X.K) {μ : Type} (ι : μ → Fin X.s) :
    (Fin r ⊕ auxDef_10266 ε) ⊕ μ → Derivation ℚ X'.K X'.K :=
  Sum.elim (aux_sym_10879 ε v) fun b => X'.D (ε.e (ι b))

omit ε in
theorem aux_lem_32748 : auxDef_14076 := by
  intro expansion ext aux_sym_8360 G G' hGG' aux_sym_8186 aux_sym_4798 aux_sym_4871 quotient X X' ε E Φ Φ' r r' g g' v v' J hgg' h_step_54353
    h_step_42855 hΦ h_step_43071 h_step_23682 aux_sym_6589 hv' hP
  classical
  have hG : aux_sym_8606 G := hGG'.1
  have h_step_51441 : ∀ b, G b ≤ G' b := fun b => hGG'.le (i := 1) (by rw [Function.iterate_one]) (by norm_num)
  have hX : X.AuxNs1374 g (G g) J := aux_lem_20275 h_step_54353 (h_step_51441 g)
  have hX' : X'.AuxNs1374 g' (G g') J := aux_lem_20275 h_step_42855 (h_step_51441 g')
  obtain ⟨μ, _, ι, hli, h_step_26873⟩ := aux_lem_5432 expansion X aux_sym_6589.1 aux_sym_6589.2.1
  have h_step_8036 : ∀ k, ∀ x ∈ X.κ, Sum.elim v (X.D ∘ ι) k x = 0 := by
    rintro (a | b)
    exacts [aux_sym_6589.1 a, X.vertical _]
  have h_step_14556 : X.AuxNs670 g (Sum.elim v (X.D ∘ ι)) := ⟨h_step_8036, hli, by
    rintro (a | b) i
    · exact aux_sym_6589.2.2 a i
    · show aux_sym_9536 g X.y (X.D (ι b) (X.T i))
      rw [X.dual]
      exact aux_lem_11379 _ (aux_le_lem_712 hX.1 i) _⟩
  have hlm : ∀ a y, lift ε (v a) (ε.j y) = ε.j (v a y) := fun a y => aux_lem_116 ε expansion ext (aux_sym_6589.1 a) y
  have f1 : ∀ a y, derivationDef_77 ε v ι (.inl (.inl a)) (ε.j y) = ε.j (v a y) := hlm
  have f2 : ∀ (i : auxDef_10266 ε) y, derivationDef_77 ε v ι (.inl (.inr i)) (ε.j y) = 0 := fun i y =>
    aux_eq_zero_lem_713 ε ext i.2 y
  have aux_sym_2616 : ∀ b y, derivationDef_77 ε v ι (.inr b) (ε.j y) = ε.j (X.D (ι b) y) := fun b y =>
    aux_eq_lem_10159 ε ext (ι b) y
  have h_step_46386 : ∀ k, ∀ x ∈ X'.κ, derivationDef_77 ε v ι k x = 0 := by
    rintro ((a | i) | b)
    exacts [eq_zero_of_derivation_lem_44 ε _, X'.vertical _, X'.vertical _]
  have h_step_45625 : LinearIndependent X'.K (derivationDef_77 ε v ι) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hnew : ∀ i : auxDef_10266 ε, c (.inl (.inr i)) = 0 := by
      intro i
      have e1 : ∀ a, derivationDef_77 ε v ι (.inl (.inl a)) (X'.T i.1) = 0 := fun a => eq_zero_of_derivation_lem_48 ε (v a) i.2
      have e2 : ∀ k : auxDef_10266 ε, derivationDef_77 ε v ι (.inl (.inr k)) (X'.T i.1) = if k = i then 1 else 0 :=
        fun k => by
          show X'.D k.1 (X'.T i.1) = _
          rw [X'.dual]
          simp [Subtype.ext_iff]
      have aux_sym_7858 : ∀ b, derivationDef_77 ε v ι (.inr b) (X'.T i.1) = 0 := fun b => by
        show X'.D (ε.e (ι b)) (X'.T i.1) = 0
        rw [X'.dual, if_neg (i.2 (ι b))]
      have h := congrArg (fun F : Derivation ℚ X'.K X'.K => F (X'.T i.1)) hc
      simpa [sum_eq_of_derivation_finset_lem_7, Fintype.sum_sum_type, e1, e2, aux_sym_7858] using h
    have h_step_12352 : (Sum.elim (fun a => c (.inl (.inl a))) fun b => c (.inr b) : Fin r ⊕ μ → X'.K) = 0 := by
      refine eq_zero_of_derivation_submodule_lem_2 expansion X ε.j _ hli h_step_8036 h_step_26873 _ fun y => ?_
      have h := congrArg (fun F : Derivation ℚ X'.K X'.K => F (ε.j y)) hc
      simp only [Fintype.sum_sum_type, Derivation.add_apply, sum_eq_of_derivation_finset_lem_7, Derivation.smul_apply,
        smul_eq_mul, Derivation.zero_apply] at h
      have aux_sym_5336 : ∑ a, c (.inl (.inl a)) * derivationDef_77 ε v ι (.inl (.inl a)) (ε.j y) =
          ∑ a, c (.inl (.inl a)) * ε.j (v a y) := Finset.sum_congr rfl fun a _ => by rw [f1]
      have aux_sym_5555 : ∑ i, c (.inl (.inr i)) * derivationDef_77 ε v ι (.inl (.inr i)) (ε.j y) = 0 :=
        Finset.sum_eq_zero fun i _ => by rw [f2, mul_zero]
      have aux_sym_3657 : ∑ b, c (.inr b) * derivationDef_77 ε v ι (.inr b) (ε.j y) =
          ∑ b, c (.inr b) * ε.j (X.D (ι b) y) := Finset.sum_congr rfl fun b _ => by rw [aux_sym_2616]
      rw [aux_sym_5336, aux_sym_5555, aux_sym_3657, add_zero] at h
      rw [Fintype.sum_sum_type]
      simpa using h
    rintro ((a | i) | b)
    · exact congrFun h_step_12352 (.inl a)
    · exact hnew i
    · exact congrFun h_step_12352 (.inr b)
  have h_step_18330 : ∀ k i, aux_sym_9536 g' X'.y (derivationDef_77 ε v ι k (X'.T i)) := by
    rintro ((a | k) | b) i
    · show aux_sym_9536 g' X'.y (lift ε (v a) (X'.T i))
      by_cases hi : ∃ l, ε.e l = i
      · obtain ⟨l, rfl⟩ := hi
        rw [aux_lem_29869]
        exact aux_sym_10705 (ε.size g _ (aux_sym_6589.2.2 a l)) hgg'
      · push_neg at hi
        rw [eq_zero_of_derivation_lem_48 ε _ hi]
        exact aux_lem_19447 _ (aux_le_lem_712 hX'.1 i)
    · show aux_sym_9536 g' X'.y (X'.D k.1 (X'.T i))
      rw [X'.dual]
      exact aux_lem_11379 _ (aux_le_lem_712 hX'.1 i) _
    · show aux_sym_9536 g' X'.y (X'.D (ε.e (ι b)) (X'.T i))
      rw [X'.dual]
      exact aux_lem_11379 _ (aux_le_lem_712 hX'.1 i) _
  have h_step_43759 : X'.AuxNs670 g' (derivationDef_77 ε v ι) := ⟨h_step_46386, h_step_45625, h_step_18330⟩
  have h_step_2340 : X'.AuxNs670 g' (aux_sym_10879 ε v) :=
    ⟨fun k => h_step_46386 (.inl k), h_step_45625.comp Sum.inl Sum.inl_injective, fun k => h_step_18330 (.inl k)⟩
  have hS2 : Submodule.span X'.K (Set.range v') = Submodule.span X'.K (Set.range (aux_sym_10879 ε v)) := by
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
    · rintro _ ⟨a', rfl⟩
      obtain ⟨-, c, hc⟩ := (hP (v' a')).1 (Submodule.subset_span ⟨a', rfl⟩)
      have hE : v' a' - ∑ a, c a • lift ε (v a) ∈
          Submodule.span X'.K (Set.range fun i : auxDef_10266 ε => X'.D i.1) := by
        refine submodule_ne_of_derivation_lem ε expansion (fun x hx => ?_) fun m => ?_
        · have hk : ∀ a, lift ε (v a) x = 0 := fun a => eq_zero_of_derivation_lem_44 ε (v a) x hx
          simp [sum_eq_of_derivation_finset_lem_7, hv'.1 a' x hx, hk]
        · rw [ε.coord, Derivation.sub_apply, sum_eq_of_derivation_finset_lem_7, hc]
          simp [hlm]
      have hsub : Submodule.span X'.K (Set.range fun i : auxDef_10266 ε => X'.D i.1) ≤
          Submodule.span X'.K (Set.range (aux_sym_10879 ε v)) :=
        Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨.inr i, rfl⟩)
      have h2 : ∑ a, c a • lift ε (v a) ∈ Submodule.span X'.K (Set.range (aux_sym_10879 ε v)) :=
        Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨.inl a, rfl⟩)
      simpa using Submodule.add_mem _ (hsub hE) h2
    · rintro _ ⟨a | i, rfl⟩
      · refine (hP _).2 ⟨eq_zero_of_derivation_lem_44 ε _, fun b => if b = a then 1 else 0, fun x => ?_⟩
        show lift ε (v a) (ε.j x) = _
        rw [hlm]
        simp
      · refine (hP _).2 ⟨X'.vertical _, 0, fun x => ?_⟩
        show X'.D i.1 (ε.j x) = _
        rw [aux_eq_zero_lem_713 ε ext i.2]
        simp
  have aux_sym_6639 : Submodule.span X'.K (Set.range (derivationDef_77 ε v ι)) = Submodule.span X'.K (Set.range X'.D) := by
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
    · rintro _ ⟨k, rfl⟩
      exact submodule_mem_of_derivation_lem_4 expansion X' (h_step_46386 k)
    · rintro _ ⟨i, rfl⟩
      by_cases hi : ∃ l, ε.e l = i
      · obtain ⟨l, rfl⟩ := hi
        have h_step_44293 : X.D l ∈ Submodule.span X.K (Set.range (Sum.elim v (X.D ∘ ι))) := by
          rw [h_step_26873]
          exact Submodule.subset_span ⟨l, rfl⟩
        obtain ⟨F, hF⟩ := (Submodule.mem_span_range_iff_exists_fun X.K).1 h_step_44293
        let up : Fin r ⊕ μ → Derivation ℚ X'.K X'.K :=
          Sum.elim (fun a => derivationDef_77 ε v ι (.inl (.inl a))) fun b => derivationDef_77 ε v ι (.inr b)
        have aux_sym_10764 : ∀ k y, up k (ε.j y) = ε.j (Sum.elim v (X.D ∘ ι) k y) := by
          rintro (a | b) y
          exacts [f1 a y, aux_sym_2616 b y]
        have h_step_9418 : ∀ k, ∀ x ∈ X'.κ, up k x = 0 := by
          rintro (a | b)
          exacts [h_step_46386 (.inl (.inl a)), h_step_46386 (.inr b)]
        have h_step_34134 : ∀ k, up k ∈ Submodule.span X'.K (Set.range (derivationDef_77 ε v ι)) := by
          rintro (a | b)
          exacts [Submodule.subset_span ⟨.inl (.inl a), rfl⟩, Submodule.subset_span ⟨.inr b, rfl⟩]
        have hE : X'.D (ε.e l) - ∑ k, ε.j (F k) • up k ∈
            Submodule.span X'.K (Set.range fun i : auxDef_10266 ε => X'.D i.1) := by
          refine submodule_ne_of_derivation_lem ε expansion (fun x hx => ?_) fun m => ?_
          · have hk : ∀ k, up k x = 0 := fun k => h_step_9418 k x hx
            simp [X'.vertical _ x hx, hk]
          · rw [ε.coord, Derivation.sub_apply, aux_eq_lem_10159 ε ext, sum_eq_of_derivation_finset_lem_7, ← hF,
              sum_eq_of_derivation_finset_lem_7]
            simp [aux_sym_10764, map_sum]
        have hsub : Submodule.span X'.K (Set.range fun i : auxDef_10266 ε => X'.D i.1) ≤
            Submodule.span X'.K (Set.range (derivationDef_77 ε v ι)) :=
          Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨.inl (.inr i), rfl⟩)
        have h2 : ∑ k, ε.j (F k) • up k ∈ Submodule.span X'.K (Set.range (derivationDef_77 ε v ι)) :=
          Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (h_step_34134 k)
        simpa using Submodule.add_mem _ (hsub hE) h2
      · push_neg at hi
        exact Submodule.subset_span ⟨.inl (.inr ⟨i, hi⟩), rfl⟩
  obtain ⟨h_step_28659, h_step_34187, -, h_step_5866⟩ := aux_sym_4871 X E Φ g (Fin r ⊕ μ) (Sum.elim v (X.D ∘ ι)) J hX hΦ h_step_14556
  obtain ⟨h_step_52339, h_step_27853, -, -⟩ := aux_sym_4871 X E Φ g (Fin r) v J hX hΦ aux_sym_6589
  obtain ⟨h_step_14891, h_step_37242, -, h_step_46341⟩ := aux_sym_4871 X' E Φ' g' _ (aux_sym_10879 ε v) J hX' h_step_43071 h_step_2340
  obtain ⟨h_step_3746, h_step_52665, -, h_step_39730⟩ := aux_sym_4871 X' E Φ' g' _ (derivationDef_77 ε v ι) J hX' h_step_43071 h_step_43759
  have h_step_44010 : X.aux_sym_10069 E Φ X.D = X.aux_sym_10069 E Φ (Sum.elim v (X.D ∘ ι)) :=
    h_step_5866 (Fin X.s) X.D (aux_lem_3672 X hX.1) h_step_26873.symm
  have h_step_23734 : X'.aux_sym_10069 E Φ' v' = X'.aux_sym_10069 E Φ' (aux_sym_10879 ε v) := h_step_46341 (Fin r') v' hv' hS2
  have h_step_12868 : X'.aux_sym_10069 E Φ' X'.D = X'.aux_sym_10069 E Φ' (derivationDef_77 ε v ι) :=
    h_step_39730 (Fin X'.s) X'.D (aux_lem_3672 X' hX'.1) aux_sym_6639.symm
  have hmem : ∀ x ∈ Φ, x ∈ X.z.A ∧ X.z.val x ≠ 0 ∧ ∀ k, Sum.elim v (X.D ∘ ι) k x / x ∈ X.z.A := by
    intro x hx
    have hxs : aux_sym_9536 g X.y x := hΦ.1.2 x hx
    have hxA : x ∈ X.z.A := hX.2.2.2 x (aux_sym_10705 hxs (hG.aux_sym_117 g).le)
    let B : AuxNs1828 := { K := X.K, τ := Fin X.m ⊕ Fin X.s, y := X.y, indep := hX.1.indep }
    have hinv : aux_sym_9536 (G g) X.y x⁻¹ := (aux_sym_8186.1 B g x x hxs hxs).2.2.2.1
    have h_step_55331 : x⁻¹ ∈ X.z.A := hX.2.2.2 _ hinv
    have hx0 : x ≠ 0 := hΦ.2.1 x hx
    have aux_sym_1515 : X.z.val x ≠ 0 := by
      intro h0
      have h1 := aux_lem_585 X.z hxA h_step_55331
      rw [mul_inv_cancel₀ hx0, aux_lem_319, h0, zero_mul] at h1
      exact one_ne_zero h1
    refine ⟨hxA, aux_sym_1515, fun k => ?_⟩
    have hk : Sum.elim v (X.D ∘ ι) k x ∈ X.z.A := hX.2.2.2 _ ((aux_sym_4798 X g _ _ hX.1 h_step_14556).2.1 k x hxs)
    exact (aux_lem_517 X.z X.isLocal hk hxA aux_sym_1515).1
  set aux_sym_9563 := card ↥Φ + card ↥Φ' + card (Fin r) + card (Fin r ⊕ auxDef_10266 ε) + card μ with h_step_45970
  have hloc : ∀ w, X.finsetOptionDef_6 E Φ (Sum.elim v (X.D ∘ ι)) w * X'.finsetOptionDef_6 E Φ' (aux_sym_10879 ε v) w ≤
      aux_decl_754 (aux_sym_195 w) (G aux_sym_9563) * (X'.finsetOptionDef_6 E Φ' (derivationDef_77 ε v ι) w * X.finsetOptionDef_6 E Φ v w) := by
    intro w
    let A : ↥Φ → (Fin r ⊕ μ) → ℚ :=
      fun f => if X.aux_sym_9047 E w f then X.row (Sum.elim v (X.D ∘ ι)) f else 0
    let A' : ↥Φ' → (Fin r ⊕ auxDef_10266 ε) ⊕ μ → ℚ :=
      fun f => if X'.aux_sym_9047 E w f then X'.row (derivationDef_77 ε v ι) f else 0
    let m : Fin r → Fin r ⊕ auxDef_10266 ε → ℚ := fun a => Sum.elim (fun b => if a = b then 1 else 0) fun _ => 0
    have aux_sym_3246 : ∀ f : ↥Φ, X'.aux_sym_9047 E w (ε.j f) ↔ X.aux_sym_9047 E w f := fun f => by
      unfold AuxStruct121.aux_sym_9047
      rw [(ε.val f.1 (hmem f.1 f.2).1).2]
    have aux_sym_10077 : ∀ (f : ↥Φ) k, X'.z.val (ε.j (Sum.elim v (X.D ∘ ι) k f.1 / f.1)) =
        X.z.val (Sum.elim v (X.D ∘ ι) k f.1 / f.1) := fun f k => (ε.val _ ((hmem f.1 f.2).2.2 k)).2
    have h := quotient (↥Φ) (↥Φ') (Fin r) (Fin r ⊕ auxDef_10266 ε) μ ℚ (aux_sym_195 w) A A'
      (fun f => ⟨ε.j f, h_step_23682 f f.2⟩) m (h_step_28659 w).1 (h_step_3746 w).1 ?_ ?_
    · have e1 : (fun α => A α ∘ Sum.inl) = fun f : ↥Φ => if X.aux_sym_9047 E w f then X.row v f else 0 := by
        funext f
        simp only [A]
        split_ifs <;> rfl
      have e2 : (fun α => A' α ∘ Sum.inl) =
          fun f : ↥Φ' => if X'.aux_sym_9047 E w f then X'.row (aux_sym_10879 ε v) f else 0 := by
        funext f
        simp only [A']
        split_ifs <;> rfl
      rw [e1, e2] at h
      exact h
    · intro f a'
      dsimp only [A, A']
      by_cases hf : X.aux_sym_9047 E w f
      · rw [if_pos ((aux_sym_3246 f).2 hf), if_pos hf]
        rcases a' with b | i
        · have h1 := aux_sym_10077 f (.inl b)
          simp only [Sum.elim_inl, map_div₀] at h1
          simpa [AuxStruct121.row, f1, m] using h1
        · simp [AuxStruct121.row, f2, m, aux_sym_290]
      · rw [if_neg (mt (aux_sym_3246 f).1 hf), if_neg hf]
        simp
    · intro f b
      dsimp only [A, A']
      by_cases hf : X.aux_sym_9047 E w f
      · rw [if_pos ((aux_sym_3246 f).2 hf), if_pos hf]
        have h1 := aux_sym_10077 f (.inr b)
        simp only [Sum.elim_inr, map_div₀] at h1
        simpa [AuxStruct121.row, aux_sym_2616] using h1
      · rw [if_neg (mt (aux_sym_3246 f).1 hf), if_neg hf]
        rfl
  obtain ⟨aux_sym_8343, hsa⟩ := aux_sym_5167.V.aux_sym_6479.aux_sym_66.AuxNs6362.log_sum_eq_of_option_lem (fun w => (h_step_28659 w).1) (fun w => (h_step_14891 w).1) h_step_34187 h_step_37242
  obtain ⟨hfa', h_step_48612⟩ := aux_sym_5167.V.aux_sym_6479.aux_sym_66.AuxNs6362.log_sum_eq_of_option_lem (fun w => (h_step_3746 w).1) (fun w => (h_step_52339 w).1) h_step_52665 h_step_27853
  have hsum := aux_sym_8360
    (fun w => X.finsetOptionDef_6 E Φ (Sum.elim v (X.D ∘ ι)) w * X'.finsetOptionDef_6 E Φ' (aux_sym_10879 ε v) w)
    (fun w => X'.finsetOptionDef_6 E Φ' (derivationDef_77 ε v ι) w * X.finsetOptionDef_6 E Φ v w) 0 (G aux_sym_9563) 0 1 one_ne_zero aux_sym_8343 hfa'
    fun w => ⟨mul_pos (h_step_28659 w).1 (h_step_14891 w).1, mul_pos (h_step_3746 w).1 (h_step_52339 w).1, by
      rw [eq_of_option_lem_5, one_mul, pow_zero, mul_one]
      exact hloc w⟩
  have key : X.aux_sym_10069 E Φ (Sum.elim v (X.D ∘ ι)) + X'.aux_sym_10069 E Φ' (aux_sym_10879 ε v) ≤
      X'.aux_sym_10069 E Φ' (derivationDef_77 ε v ι) + X.aux_sym_10069 E Φ v + G aux_sym_9563 := by
    rw [hsa, h_step_48612] at hsum
    simp only [Nat.cast_zero, zero_mul, add_zero] at hsum
    exact hsum
  have h_step_54179 := (aux_sym_4798 X g _ _ hX.1 h_step_14556).1
  have h_step_7559 := (aux_sym_4798 X' g' _ _ hX'.1 h_step_2340).1
  have hs := aux_le_lem_9760 hX.1
  have hs' := aux_le_lem_9760 hX'.1
  have h_step_7858 : card ↥Φ ≤ g := by rw [Fintype.card_coe]; exact hΦ.1.1
  have h_step_24831 : card ↥Φ' ≤ g' := by rw [Fintype.card_coe]; exact h_step_43071.1.1
  rw [Fintype.card_sum, Fintype.card_fin] at h_step_54179
  have h_step_41110 : aux_sym_9563 ≤ 4 * g' := by
    rw [h_step_45970, Fintype.card_fin]
    omega
  have hN : (G aux_sym_9563 : ℝ) ≤ G' g' := by
    have h4 : 4 * g' ≤ G^[3] g' :=
      hG.aux_sym_351 (by have := hG.aux_le_lem_4309 g'; omega) (hG.aux_sym_582 2 g')
    have h5 : G aux_sym_9563 ≤ G^[4] g' := (hG.1 h_step_41110).trans (hG.aux_le_lem_6 h4)
    exact_mod_cast hGG'.le h5 (by norm_num)
  show X.aux_sym_10069 E Φ X.D - X.aux_sym_10069 E Φ v ≤ X'.aux_sym_10069 E Φ' X'.D - X'.aux_sym_10069 E Φ' v' + G' g'
  rw [h_step_44010, h_step_12868, h_step_23734]
  linarith

end aux_sym_5167.V.AuxNs1934.aux_sym_66
