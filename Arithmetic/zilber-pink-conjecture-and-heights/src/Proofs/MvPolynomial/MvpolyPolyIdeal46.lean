import Proofs.Finset.SubgroupFinsetCard3
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrixExists3
import Proofs.Matrix.MatrixDetTraceDefs5
import Proofs.General.AuxLemmas1636

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.Q.H
open MvPolynomial aux_sym_4729.K aux_sym_4729.aux_sym_6412 aux_sym_4729.B.aux_sym_6119 Set Pointwise
variable {B : Type} {r N : ℕ} (X : Set B) (φ : B → Fin r → ℂ)
def aux_sym_4529 (𝒢 : Set (MvPolynomial (Fin r) ℂ)) : Set B := {y ∈ X | ∀ P ∈ 𝒢, ∀ s : ℂ, s ≠ 0 → eval (s • φ y) P = 0}
def aux_sym_10149 (W : Set B) : Set (Fin r → ℂ) := {x | ∃ y ∈ W, ∃ s : ℂ, s ≠ 0 ∧ x = s • φ y}
abbrev aux_sym_5750 (W : Set B) := vanishingIdeal ℂ (aux_sym_10149 φ W)
variable {X φ} {W Z : Set B} {𝒢 𝒢' : Set (MvPolynomial (Fin r) ℂ)} {P f g : MvPolynomial (Fin r) ℂ} {x x' : Fin r → ℂ}
  {p : Ideal (MvPolynomial (Fin r) ℂ)}
theorem complex_eval_iff_lem : P ∈ aux_sym_5750 φ W ↔ ∀ y ∈ W, ∀ s : ℂ, s ≠ 0 → eval (s • φ y) P = 0 :=
  ⟨fun h y u s s0 => h _ ⟨y, u, s, s0, rfl⟩, fun h _ ⟨y, u, s, s0, e⟩ => (congrArg (eval · P) e).trans (h y u s s0)⟩
theorem aux_le_lem_5337 (h : W ⊆ Z) : aux_sym_5750 φ Z ≤ aux_sym_5750 φ W := fun _ a => complex_eval_iff_lem.2 fun y u => complex_eval_iff_lem.1 a y (h u)
theorem aux_subset_lem_23 (h : 𝒢 ⊆ 𝒢') : aux_sym_4529 X φ 𝒢' ⊆ aux_sym_4529 X φ 𝒢 := fun _ a => ⟨a.1, fun P b => a.2 P (h b)⟩
theorem aux_subset_lem_33 (x : W ⊆ X) (h : p ≤ aux_sym_5750 φ W) : W ⊆ aux_sym_4529 X φ p := fun y u => ⟨x u, fun _ a => complex_eval_iff_lem.1 (h a) y u⟩
theorem aux_subset_lem_71 (h : aux_sym_5750 φ (aux_sym_4529 X φ 𝒢) ≤ p) : aux_sym_4529 X φ p ⊆ aux_sym_4529 X φ 𝒢 := aux_subset_lem_23 fun P a => h (complex_eval_iff_lem.2 fun _ u => u.2 P a)
theorem subset_of_ideal_lem (h : p = Ideal.span 𝒢) : aux_sym_4529 X φ 𝒢 ⊆ aux_sym_4529 X φ p := aux_subset_lem_33 (sep_subset _ _) (h.le.trans (Ideal.span_le.2 fun P a =>
  complex_eval_iff_lem.2 fun _ u => u.2 P a))
theorem aux_sym_297 (n : W.Nonempty) (x : W ⊆ X) (h : ∀ f g, W ⊆ aux_sym_4529 X φ {f} ∪ aux_sym_4529 X φ {g} → W ⊆ aux_sym_4529 X φ {f} ∨ W ⊆ aux_sym_4529 X φ {g}) : (aux_sym_5750 φ W).IsPrime := by
  refine ⟨(Ideal.ne_top_iff_one _).2 fun a => n.elim fun y u => by simpa using complex_eval_iff_lem.1 a y u 1 one_ne_zero, fun {f g} a =>
    (h f g fun y u => ?_).imp (fun l => complex_eval_iff_lem.2 fun y u => (l u).2 f rfl) fun l => complex_eval_iff_lem.2 fun y u => (l u).2 g rfl⟩
  have k : ∀ (P : MvPolynomial (Fin r) ℂ) s, (aeval (fun i => Polynomial.C (φ y i) * Polynomial.X) P).eval s = eval (s • φ y) P := fun P s => by
    induction P using MvPolynomial.induction_on with
    | C a => simp
    | add p q a b => rw [map_add, Polynomial.eval_add, a, b, map_add]
    | mul_X p i a => rw [map_mul, Polynomial.eval_mul, a, map_mul, aeval_X, eval_X, Polynomial.eval_C_mul, Polynomial.eval_X, mul_comm _ s]; rfl
  have z : ∀ f, aeval (fun i => Polynomial.C (φ y i) * Polynomial.X) f = 0 → y ∈ aux_sym_4529 X φ {f} := fun f e =>
    ⟨x u, fun P a s _ => by rw [← k, a, e, Polynomial.eval_zero]⟩
  exact (mul_eq_zero.1 ((map_mul _ _ _).symm.trans (Polynomial.funext fun s => (k _ s).trans
    ((eval_eq_zero_of_mvpoly_complex_lem_9 (complex_eval_iff_lem.1 a y u) s).trans Polynomial.eval_zero.symm)))).imp (z f) (z g)
theorem aux_sym_11028 (l : 1 ≤ N) (e : Eqv auxDef_12410 N () x () x') (h : AuxNs30 N P) : eval x P = 0 ↔ eval x' P = 0 := by
  have k : ∀ x : Fin r → ℂ, ev x (rename (fun i => (i, ())) P : MvPolynomial (Fin r × Unit) ℂ) = eval x P := fun x => eval_rename _ _ _
  have := e _ 0 (aux_lem_27216 (f := fun i => (i, ())) l (fun _ _ => congrArg Prod.fst) h) ⟨Nat.zero_le _, fun _ => AuxNs924.aux_sym_738 l⟩
  rwa [k, k, ev, ev, map_zero, map_zero] at this
theorem aux_mem_lem_2295 (l : 1 ≤ N) (d : aux_sym_7604 N (· ∈ aux_sym_10149 φ X)) (h : ∀ P ∈ 𝒢, AuxNs30 N P) : aux_sym_7604 N (· ∈ aux_sym_10149 φ (aux_sym_4529 X φ 𝒢)) := by
  rintro _ _ _ x' e ⟨y, u, s, s0, rfl⟩
  obtain ⟨y', u', s', s1, rfl⟩ := d _ _ _ _ e ⟨y, u.1, s, s0, rfl⟩
  refine ⟨y', ⟨u', fun P a t t0 => ?_⟩, s', s1, rfl⟩
  have := (aux_sym_215 P (s' • φ y')).2 (fun n k => (aux_sym_11028 l e ⟨(homogeneousComponent_isHomogeneous n P).totalDegree_le.trans (k.trans (h P a).1),
    fun m => by
      rw [coeff_homogeneousComponent]
      split_ifs
      exacts [(h P a).2 m, AuxNs924.aux_sym_738 l]⟩).1 ((aux_sym_215 P (s • φ y)).1 (fun t t0 => by
        rw [smul_smul]; exact u.2 P a _ (mul_ne_zero t0 s0)) n k)) _ (div_ne_zero t0 s1)
  rwa [smul_smul, div_mul_cancel₀ _ s1] at this
theorem aux_sym_4790 (σ : Type) [Fintype σ] : aux_decl_368 ℂ (σ → ℂ) = Fintype.card σ := (Fintype.card_congr (β := σ × Unit) (Equiv.refl _)).trans (by simp)
theorem aux_sym_1281 (b : aux_sym_6058 N) (c : r ≤ N) (d : aux_sym_7604 N (· ∈ aux_sym_10149 φ W)) (h : p ∈ insert (aux_sym_5750 φ W) (aux_sym_5750 φ W).minimalPrimes) :
    p = Ideal.span {f ∈ p | AuxNs30 (A 11 N) f} := by
  have : aux_sym_2733 (aux_sym_10768 b) (aux_decl_368 ℂ (Fin r → ℂ)) 0 := ⟨((aux_sym_4790 _).trans (Fintype.card_fin r)).trans_le c⟩
  have := ((AuxNs366.aux_sym_407 Unit (Fin r) (A 2 N) (fun a => a.2 ∈ aux_sym_10149 φ W) () (AuxNs4961.aux_sym_7269 b) (aux_sym_5 (aux_sym_10768 b) _ 2) ((Fintype.card_fin r).le.trans (AuxNs4961.aux_sym_151 c))
    (aux_sym_7622.up (j := 2) ((aux_sym_7622.aux_decl_157 (s := aux_sym_10768 b) d).comp (Unit × (Fin r → ℂ)) Prod.snd _)).h).2 p h).2 (·.elim)
  rwa [AuxNs4961.aux_eq_lem_6854] at this
variable {C : Set B → Prop} (cl : ∀ 𝒢, C (aux_sym_4529 X φ 𝒢)) (aux_sym_7755 : ∀ V, C V → ∃ 𝒢, V = aux_sym_4529 X φ 𝒢)
include cl aux_sym_7755
theorem aux_sym_4779 (x : Z ⊆ X) (m : p ∈ (aux_sym_5750 φ Z).minimalPrimes) (n : (aux_sym_4529 X φ p).Nonempty) : aux_sym_5898 C (aux_sym_4529 X φ p) := by
  classical
  refine ⟨cl _, n, fun U V a b l => by_contra fun k => ?_⟩
  obtain ⟨𝒜, rfl⟩ := aux_sym_7755 U a
  obtain ⟨ℬ, rfl⟩ := aux_sym_7755 V b
  obtain ⟨f, f1, f2⟩ := not_subset.1 fun h => k (.inl (aux_subset_lem_23 h))
  obtain ⟨g, g1, g2⟩ := not_subset.1 fun h => k (.inr (aux_subset_lem_23 h))
  obtain ⟨T, t⟩ : ∃ T : Finset (Ideal _), ∀ q, q ∈ T ↔ q ≠ p ∧ q ∈ (aux_sym_5750 φ Z).minimalPrimes :=
    ⟨(Ideal.finite_minimalPrimes_of_isNoetherianRing _ (aux_sym_5750 φ Z)).toFinset.erase p, fun q => by rw [Finset.mem_erase, Finite.mem_toFinset]⟩
  have : Ideal.span {f * g} ⊓ T.inf id ≤ p := le_trans (fun u h => complex_eval_iff_lem.2 fun y o => by
    have o' := singleton_subset_iff.2 o
    have := aux_sym_297 (φ := φ) (singleton_nonempty y) (o'.trans x) fun _ _ => by simp only [singleton_subset_iff]; exact id
    obtain ⟨q, aux_sym_1323, aux_sym_1492⟩ := Ideal.exists_minimalPrimes_le (aux_le_lem_5337 (φ := φ) o')
    rcases eq_or_ne q p with rfl | e
    · obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 h.1
      intro s s0
      rw [map_mul, map_mul]
      exact mul_eq_zero_of_right _ (mul_eq_zero.2 ((l (aux_subset_lem_33 (o'.trans x) aux_sym_1492 rfl)).imp (·.2 f f1 s s0) (·.2 g g1 s s0)))
    · exact complex_eval_iff_lem.1 (aux_sym_1492 (Finset.inf_le (f := id) ((t q).2 ⟨e, aux_sym_1323⟩) h.2)) y rfl) m.1.2
  rcases m.1.1.inf_le.1 this with h | h
  · exact (m.1.1.mem_or_mem ((Ideal.span_singleton_le_iff_mem _).1 h)).elim f2 g2
  · obtain ⟨q, aux_sym_1323, aux_sym_1492⟩ := m.1.1.inf_le'.1 h
    exact ((t q).1 aux_sym_1323).1 (aux_sym_1492.antisymm (m.2 ((t q).1 aux_sym_1323).2.1 aux_sym_1492))
theorem mem_of_subgroup_lem_28 {G : Type} [Group G] [MulAction G B] {Λ : Subgroup G} {T j C' S S' K K'} (q : aux_sym_3604 Λ T j C C' S S' K K') (b : aux_sym_6058 N) (c : r ≤ N)
    (d : aux_sym_7604 N (· ∈ aux_sym_10149 φ X)) (h : ∀ P ∈ 𝒢, AuxNs30 N P) (i : aux_sym_6407 Λ (aux_sym_4529 X φ 𝒢) ⊆ aux_sym_4529 X φ 𝒢) (w : Maximal (fun Y => aux_sym_5898 C' Y ∧ Y ⊆ aux_sym_4529 X φ 𝒢) W) :
    aux_sym_7604 (A 11 N) (· ∈ aux_sym_10149 φ W) := by
  obtain ⟨Y, a, rfl⟩ := q.aux_sym_158 w.1.1
  rintro _ _ _ x' e ⟨_, ⟨γ, g, y, u, rfl⟩, s, s0, rfl⟩
  have o := q.aux_lem_3552 g a
  have l : γ • Y ⊆ aux_sym_4529 X φ 𝒢 := aux_subset_lem_210.trans ((aux_sym_2610 g).le.trans w.1.2)
  have := aux_sym_297 (φ := φ) o.2.1 (l.trans (sep_subset _ _)) fun _ _ => o.2.2 _ _ (cl _) (cl _)
  obtain ⟨p, m, k⟩ := Ideal.exists_minimalPrimes_le (aux_le_lem_5337 (φ := φ) l)
  have t := aux_subset_lem_33 (l.trans (sep_subset _ _)) k
  obtain ⟨y', u', z⟩ := aux_mem_lem_2295 (𝒢 := {f ∈ p | AuxNs30 (A 11 N) f}) (AuxNs4961.aux_sym_2745 b (by decide)) (aux_sym_4729.F.aux_lem_16257 d (AuxNs4961.aux_sym_151 le_rfl)) (fun _ => And.right) _ _ _ _ e
    ⟨_, aux_subset_lem_23 (fun _ => And.left) (t (smul_mem_smul_set u)), s, s0, rfl⟩
  exact ⟨y', w.2 ⟨q.sbo (aux_sym_4779 cl aux_sym_7755 (sep_subset _ _) m (o.2.1.mono t)), (aux_subset_lem_170 (aux_subset_lem_71 m.1.2)).trans i⟩ ((aux_sym_2610 g).ge.trans (aux_subset_lem_170 t))
    (aux_subset_lem_210 (subset_of_ideal_lem (aux_sym_1281 b c (aux_mem_lem_2295 (le_trans (by decide) b) d h) (.inr m)) u')), z⟩

end aux_sym_4729.Q.H
