import Proofs.IntermediateField.IntermediateFieldMvpolySubring
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace aux_sym_10004.K
open MvPolynomial Module
open AuxNs (aux_sym_7787)
open aux_sym_10583 (aux_sym_407 Over aux_sym_9734)
open aux_sym_10583.D aux_sym_10583.aux_sym_9015 Set
variable {N : ℕ} {ι κ Ω : Type} [Field Ω] [Algebra aux_sym_7787 Ω] {E : IntermediateField ℚ aux_sym_7787}
def aux_decl_224 (s : Set Ω) : Set Ω := (AlgebraicIndependent.matroid aux_sym_7787 Ω).closure s
theorem aux_sym_6566 {s : Set Ω} {a : Ω} : a ∈ aux_decl_224 s ↔ IsAlgebraic (Algebra.adjoin aux_sym_7787 s) a := by
  rw [aux_decl_224, AlgebraicIndependent.matroid_closure_eq]; rfl
theorem aux_lem_17425 (s : Set Ω) : s ⊆ aux_decl_224 s := Matroid.subset_closure _ _ (subset_univ _)
theorem aux_subset_lem_82 {s t : Set Ω} (h : s ⊆ aux_decl_224 t) : aux_decl_224 s ⊆ aux_decl_224 t := Matroid.closure_subset_closure_of_subset_closure h
theorem aux_lem_29683 {s t : Set Ω} (h : s ⊆ t) : aux_decl_224 s ⊆ aux_decl_224 t := aux_subset_lem_82 (h.trans (aux_lem_17425 t))
theorem aux_lem_12645 {s : Set Ω} {a : Ω} (h : a ∈ IntermediateField.adjoin aux_sym_7787 s) : a ∈ aux_decl_224 s :=
  aux_sym_6566.2 (IntermediateField.isAlgebraic_adjoin_iff.1
    (isAlgebraic_algebraMap (⟨a, h⟩ : IntermediateField.adjoin aux_sym_7787 s)))
theorem aux_le_lem_6629 {z : ι → Ω} {z' : κ → Ω} (h : range z ⊆ aux_decl_224 (range z')) : aux_sym_332 aux_sym_7787 z ≤ aux_sym_332 aux_sym_7787 z' :=
  (Matroid.eRk_mono _ h).trans_eq (Matroid.eRk_closure_eq _ _)
theorem aux_le_lem_9043 [Fintype ι] (z : ι → Ω) : (range z).encard ≤ Fintype.card ι := by
  rw [← image_univ]; exact (encard_image_le _ _).trans (by simp)
theorem card_lem_15 [Fintype ι] (z : ι → Ω) : aux_sym_332 aux_sym_7787 z ≤ Fintype.card ι := (Matroid.eRk_le_encard _ _).trans (aux_le_lem_9043 z)
theorem aux_iff_lem_1351 {ξ : Fin N → Ω} : AuxNs292 ξ ↔ (N : ℕ∞) ≤ aux_sym_332 aux_sym_7787 ξ := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [aux_sym_332, (AlgebraicIndependent.matroid_indep_iff.2 h.to_subtype_range).eRk_eq_encard, ← image_univ,
      h.injective.encard_image]; simp
  · have a := aux_le_lem_9043 ξ
    have b := Matroid.eRk_le_encard (AlgebraicIndependent.matroid aux_sym_7787 Ω) (range ξ)
    rw [Fintype.card_fin] at a
    refine .of_subtype_range (injOn_univ.1 (finite_univ.injOn_of_encard_image_eq ?_))
      (AlgebraicIndependent.matroid_indep_iff.1
        ((Matroid.indep_iff_eRk_eq_encard_of_finite (finite_range ξ)).2 (b.antisymm (a.trans h))))
    rw [image_univ, a.antisymm (h.trans b)]; simp
theorem aux_subset_lem_77 {ξ : Fin N → Ω} (h : AuxNs292 ξ) {z : ι → Ω} (k : range ξ ⊆ range z) (r : aux_sym_332 aux_sym_7787 z ≤ N) :
    range z ⊆ aux_decl_224 (range ξ) := fun a ha => by_contra fun n => by
  have := (Matroid.eRk_insert_eq_add_one (M := AlgebraicIndependent.matroid aux_sym_7787 Ω) ⟨trivial, n⟩).ge.trans
    ((Matroid.eRk_mono _ (insert_subset ha k)).trans r)
  have := (add_le_add (aux_iff_lem_1351.1 h) le_rfl).trans this
  norm_cast at this; omega
theorem aux_lem_3904 {Ω' : Type} [Field Ω'] [Algebra aux_sym_7787 Ω'] {z : ι → Ω} {z' : ι → Ω'} (h : aux_sym_407 aux_sym_7787 z' ≤ aux_sym_407 aux_sym_7787 z) (e : κ → ι)
    (k : AuxNs292 (z ∘ e)) : AuxNs292 (z' ∘ e) := algebraicIndependent_iff.2 fun p hp => algebraicIndependent_iff.1 k p
  ((aeval_rename e z p).symm.trans (h ((aeval_rename e z' p).trans hp)))
theorem aeval_mem_of_mvpoly_lem_28 {F : IntermediateField aux_sym_7787 Ω} {a : ι → Ω} (h : ∀ i, a i ∈ F) (p : MvPolynomial ι aux_sym_7787) : aeval a p ∈ F := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simpa using add_mem hp hq
  | mul_X p i hp => simpa using mul_mem hp (h i)
theorem aux_mem_lem_492 {F : IntermediateField aux_sym_7787 Ω} {a : Fin N → Ω} (h : ∀ i, a i ∈ F) (f j n) : ∀ l, aux_sym_1032 f j a n l ∈ F := by
  induction n with
  | zero => exact h
  | succ n ih => exact fun l => div_mem (by rw [← aux_eq_lem_1660]; exact aeval_mem_of_mvpoly_lem_28 ih _) (by rw [den, ← aux_eq_lem_1660]; exact aeval_mem_of_mvpoly_lem_28 ih _)
theorem aux_sym_3962 {z : ι → Ω} {a : ι → aux_sym_7787} (h : aux_sym_407 aux_sym_7787 z ≤ aux_sym_407 aux_sym_7787 a) {q : MvPolynomial ι aux_sym_7787} (k : eval a q ≠ 0) :
    aeval z q ≠ 0 := fun e => k (h e)
theorem mvpoly_prod_lem_4 {J : Type} (s : Finset J) {q : J → MvPolynomial ι aux_sym_7787} {d : ℕ} (h : ∀ j ∈ s, (q j).totalDegree ≤ d) :
    (∏ j ∈ s, q j).totalDegree ≤ s.card * d := (totalDegree_finsetProd _ _).trans (Finset.sum_le_card_nsmul _ _ _ h)

structure aux_sym_360 (O : ValuationSubring Ω) (r : Ω → aux_sym_7787) : Prop where
  aux_sym_7136 : Over aux_sym_7787 O
  red : AuxNs3959 aux_sym_7787 O r
theorem aux_lem_13450 {z : ι → Ω} {a : ι → aux_sym_7787} (h : aux_sym_407 aux_sym_7787 z ≤ aux_sym_407 aux_sym_7787 a) : ∃ O r, aux_sym_360 O r ∧ (∀ i, z i ∈ O) ∧ r ∘ z = a := by
  classical
  obtain ⟨φ, hφ⟩ : ∃ φ : MvPolynomial ι aux_sym_7787 →+* Ω, ∀ p, φ p = aeval z p :=
    ⟨(aeval z : MvPolynomial ι aux_sym_7787 →ₐ[aux_sym_7787] Ω).toRingHom, fun _ => rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : φ.range →+* aux_sym_7787, ∀ p, g (φ.rangeRestrict p) = eval a p :=
    ⟨φ.rangeRestrict.liftOfSurjective φ.rangeRestrict_surjective ⟨eval a, fun p hp =>
      h ((hφ p).symm.trans (congrArg Subtype.val hp))⟩, fun p => RingHom.liftOfRightInverse_comp_apply _ _ _ _ p⟩
  obtain ⟨O, hO, ρ, h1, h2⟩ := aux_sym_10583.ring_hom_iff_of_subring_lem φ.range g
  have k : ∀ p x, aeval z p = x → ∃ hx : x ∈ O, ρ ⟨x, hx⟩ = eval a p := fun p x e => by
    rw [← hφ] at e; subst e
    exact ⟨hO ⟨p, rfl⟩, (h1 (φ.rangeRestrict p)).trans (hg p)⟩
  choose aux_sym_7136 aux_sym_5336 using fun c => k (C c) _ (aeval_C z c)
  choose m aux_sym_5555 using fun i => k (X i) _ (aeval_X z i)
  refine ⟨O, fun x => if hx : x ∈ O then ρ ⟨x, hx⟩ else 0, ⟨aux_sym_7136, of_ring_hom_alg_hom_lem_35 aux_sym_7136 ρ
    (fun c => (aux_sym_5336 c).trans (eval_C c)) h2 fun _ hx => dif_pos hx⟩, m, funext fun i => ?_⟩
  rw [Function.comp_apply, dif_pos (m i), aux_sym_5555, eval_X]
namespace aux_sym_360
variable {O : ValuationSubring Ω} {r : Ω → aux_sym_7787} (P : aux_sym_360 O r) {z : ι → Ω}
include P
theorem ev (h : ∀ i, z i ∈ O) (q : MvPolynomial ι aux_sym_7787) : eval (r ∘ z) q = r (aeval z q) := P.red.aeval P.aux_sym_7136 h q
theorem aux_sym_256 : r 0 = 0 := by simpa using P.red.const 0
theorem aux_sym_407 (h : ∀ i, z i ∈ O) : aux_sym_407 aux_sym_7787 z ≤ aux_sym_407 aux_sym_7787 (r ∘ z) := fun q hq =>
  (P.ev h q).trans (by rw [show aeval z q = 0 from hq, P.aux_sym_256])
theorem aux_le_lem_2025 {ξ η : Fin N → Ω} (h : ∀ i, ξ i ∈ O) (k : ∀ i, η i ∈ O) :
    aux_sym_10583.aux_sym_407 aux_sym_7787 (Sum.elim ξ η) ≤ aux_sym_10583.aux_sym_407 aux_sym_7787 (Sum.elim (r ∘ ξ) (r ∘ η)) :=
  Sum.comp_elim r ξ η ▸ P.aux_sym_407 (by rintro (i | i); exacts [h i, k i])
theorem aux_decl_381 [Fintype ι] (h : ∀ i, z i ∈ O) {D : ℕ} {a : Ω} (k : aux_sym_4240 aux_sym_7787 z D a) : a ∈ O := by
  have := k O P.aux_sym_7136
  rwa [max_eq_left (show aux_sym_9734 O z ≤ 1 from Finset.sup_le fun i _ => (O.valuation_le_one_iff _).2 (h i)), one_pow,
    O.valuation_le_one_iff] at this
theorem aux_sym_303 {a b : Ω} (h : a ∈ O) (k : r a ≠ 0) (m : a * b ∈ O) : b ∈ O := by
  rw [← O.valuation_le_one_iff] at m ⊢
  rwa [map_mul, ((O.valuation_le_one_iff a).2 h).antisymm (not_lt.1 (mt (P.red.zero a h).2 k)), one_mul] at m
end aux_sym_360
def mvpolyAevalEvalDef_3 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ], ∃ c : ℕ, ∀ (T : ℕ) (S : Set (MvPolynomial ι aux_sym_7787)) (Ω : Type)
  [Field Ω] [Algebra aux_sym_7787 Ω] (z : ι → Ω) (e : κ → ι) (q : MvPolynomial ι aux_sym_7787), 2 ≤ T → AuxNs6552 S T → Top S z →
  range z ⊆ aux_decl_224 (range (z ∘ e)) → q.totalDegree ≤ T → aeval z q ≠ 0 → ∃ ρ : MvPolynomial κ aux_sym_7787, ρ.totalDegree ≤ T ^ c ∧
    aeval (z ∘ e) ρ ≠ 0 ∧ ∀ O r, aux_sym_360 O r → (∀ i, z (e i) ∈ O) → eval (r ∘ z ∘ e) ρ ≠ 0 → (∀ i, z i ∈ O) ∧ eval (r ∘ z) q ≠ 0
theorem aux_sym_3811 (h : AuxNs2474) : mvpolyAevalEvalDef_3 := fun ι κ _ _ => (h ι κ).imp fun c h T S Ω _ _ z e q a b t al d n =>
  (h T S Ω z e q a b t (fun i => aux_sym_6566.1 (al ⟨i, rfl⟩)) d n).imp fun ρ ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, fun O r P m k => by
    rw [P.ev (z := z ∘ e) m] at k
    have aux_sym_7014 := fun i => P.aux_sym_303 (aux_sym_8037 P.aux_sym_7136 (y := z ∘ e) m ρ) k (P.aux_decl_381 (z := z ∘ e) m (h3 i))
    refine ⟨aux_sym_7014, fun q0 => k ?_⟩
    rw [← div_mul_cancel₀ (aeval (z ∘ e) ρ) n, P.red.mul _ (P.aux_decl_381 (z := z ∘ e) m h4) _ (aux_sym_8037 P.aux_sym_7136 aux_sym_7014 q), ← P.ev aux_sym_7014, q0,
      mul_zero]⟩

abbrev aux_sym_3505 (N : ℕ) := (Fin N → aux_sym_7787) → (Fin N → aux_sym_7787) → Prop
def AuxNs6466 (P : aux_sym_3505 N) (k : ℕ) : Set (aux_sym_3199 N) := {q | q.totalDegree ≤ k ∧ ∀ a b, P a b → eval (Sum.elim a b) q = 0}
variable {P P' : aux_sym_3505 N} {k k' : ℕ} {ξ η : Fin N → Ω}
theorem aux_sym_7508.aux_sym_7754 (h : aux_sym_7508 (AuxNs6466 P k) (Sum.elim ξ η)) (m : ∀ a b, P a b → P' a b) (l : k' ≤ k) : aux_sym_7508 (AuxNs6466 P' k') (Sum.elim ξ η) :=
  fun q hq => h q ⟨hq.1.trans l, fun a b p => hq.2 a b (m a b p)⟩
theorem AuxNs4233.mono (h : AuxNs4233 ξ η k P) (m : ∀ a b, P a b → P' a b) (l : k' ≤ k) : AuxNs4233 ξ η k' P' := fun q d n =>
  let ⟨a, b, p, r⟩ := h q (d.trans l) n
  ⟨a, b, m a b p, r⟩
theorem AuxNs4233.on (h : AuxNs4233 ξ η k P) : aux_sym_7508 (AuxNs6466 P k) (Sum.elim ξ η) := fun q hq => by_contra fun n =>
  let ⟨a, b, p, _, r⟩ := h q hq.1 n
  r (hq.2 a b p)
theorem AuxNs4233.aux_decl_7 {f f' : ℕ → AuxNs.aux_sym_328 aux_sym_7787 N} {j n : ℕ} (h : AuxNs4233 ξ η k P) (m : ∀ a b, P a b → AuxNs149 f j n a ∧ AuxNs149 f' j n b) :
    AuxNs149 f j n ξ ∧ AuxNs149 f' j n η := by
  obtain ⟨a, b, p, i, -⟩ := h 1 (by simp) (by simp)
  refine ⟨aeval_iff_lem_9.2 ?_, aeval_iff_lem_9.2 ?_⟩
  · simpa [aeval_rename] using aux_sym_3962 i (q := rename Sum.inl (aux_sym_6987 f j n)) (by simpa [eval_rename] using aeval_iff_lem_9.1 (m a b p).1)
  · simpa [aeval_rename] using aux_sym_3962 i (q := rename Sum.inr (aux_sym_6987 f' j n)) (by simpa [eval_rename] using aeval_iff_lem_9.1 (m a b p).2)
theorem AuxNs4233.push {Φ Φ' : AuxNs.aux_sym_328 aux_sym_7787 N} (e : Φ'.d = Φ.d) (h : AuxNs4233 ξ η (k * (2 * Φ.d)) P) (x : den Φ ξ ≠ 0)
    (y : den Φ' η ≠ 0) (m : ∀ a b, P a b → den Φ a ≠ 0 ∧ den Φ' b ≠ 0 ∧ P' (aux_sym_47 Φ a) (aux_sym_47 Φ' b)) :
    AuxNs4233 (aux_sym_47 Φ ξ) (aux_sym_47 Φ' η) k P' := fun q d n => by
  choose p p1 p2 using mvpoly_aeval_iff_lem_6 e
  obtain ⟨a, b, h1, h2, h3⟩ := h (p q) ((p1 q).trans (Nat.mul_le_mul_right _ d)) (mt (p2 q Ω ξ η x y).1 n)
  obtain ⟨m1, aux_sym_1112, aux_sym_9946⟩ := m a b h1
  exact ⟨_, _, aux_sym_9946, fun Q hQ => (p2 Q _ a b m1 aux_sym_1112).1 (h2 ((p2 Q Ω ξ η x y).2 hQ)), mt (p2 q _ a b m1 aux_sym_1112).2 h3⟩
theorem aux_le_lem_10183 (g : aux_sym_10825) (N : ℕ) : ∃ c : ℕ, ∀ (T k : ℕ) (P P' : aux_sym_3505 N) (Ω : Type) [Field Ω] [Algebra aux_sym_7787 Ω] (ξ η : Fin N → Ω),
    2 ≤ T → Top (AuxNs6466 P' T) (Sum.elim ξ η) → (∀ a b, P a b → P' a b) → aux_sym_7508 (AuxNs6466 P (k + T ^ c)) (Sum.elim ξ η) →
      AuxNs4233 ξ η k P := (g (Fin N ⊕ Fin N)).imp fun c g T k P P' Ω _ _ ξ η h t m o q d n => by
  obtain ⟨r, r1, r2, aux_sym_1252⟩ := g T _ Ω _ h (fun _ h => h.1) t
  by_contra! H
  refine mul_ne_zero n r2 ((map_mul _ _ _).symm.trans (o (q * r) ⟨(totalDegree_mul _ _).trans (add_le_add d r1),
    fun a b p => ?_⟩))
  rw [map_mul, mul_eq_zero, or_iff_not_imp_right]
  exact fun h => H a b p (aux_sym_1252 _ (fun q hq => hq.2 a b (m a b p)) h)
def aux_sym_774 (S : Set (aux_sym_3199 N)) (m : ℕ) : Prop := ∀ (Ω : Type) [Field Ω] [Algebra aux_sym_7787 Ω] [IsAlgClosed Ω] (ξ η : Fin N → Ω), AuxNs292 ξ →
  aux_sym_7508 S (Sum.elim ξ η) → aux_sym_332 aux_sym_7787 (Sum.elim ξ η) ≤ m
theorem aux_sym_774.top {S : Set (aux_sym_3199 N)} {m : ℕ} (h : aux_sym_774 S m) (i : AuxNs292 ξ) (o : aux_sym_7508 S (Sum.elim ξ η)) (r : m ≤ aux_sym_332 aux_sym_7787 (Sum.elim ξ η)) :
    Top S (Sum.elim ξ η) := ⟨o, fun Ω' _ _ _ z' o' l => by
  have := h Ω' (z' ∘ Sum.inl) (z' ∘ Sum.inr) (aux_lem_3904 l Sum.inl i)
  rw [Sum.elim_comp_inl_inr] at this
  exact (this o').trans r⟩
theorem mvpoly_finrank_ne_zero_lem (h : auxDef_11769) (N : ℕ) : ∃ c : ℕ, ∀ E p₀ D θ (μ : AuxNs4953 E p₀ D θ) [FiniteDimensional ℚ E] (Φ Φ' : AuxNs.aux_sym_328 aux_sym_7787 N)
    (Ω : Type) [Field Ω] [Algebra aux_sym_7787 Ω] (ξ η : Fin N → Ω) (R : ℕ) (H β₀ : ℝ) (J : Type) [Fintype J] (cc : J → μ.X → aux_sym_7787)
    (ψ : J → _), 2 ≤ R → R ^ c ≤ Φ.d → Φ'.d = Φ.d → finrank ℚ E ≤ R → 1 ≤ H → H ≤ θ * R → AuxNs292 ξ →
    (∀ j, ∃ B, AuxNs790 E R (ψ j) B ∧ aeval η B ≠ 0) →
    AuxNs4233 ξ η (Φ.d ^ c) (fun a b => aux_sym_10453 Φ H a ∧ aux_sym_10453 Φ' H b ∧ ∀ j, μ.aux_sym_246 (cc j) (ψ j) a b ≤ β₀) → ∃ q : aux_sym_3199 N,
      q.totalDegree ≤ Fintype.card J * Φ.d ^ c ∧ aeval (Sum.elim ξ η) q ≠ 0 ∧ ∀ a b,
        aux_sym_407 aux_sym_7787 (Sum.elim ξ η) ≤ aux_sym_407 aux_sym_7787 (Sum.elim a b) → eval (Sum.elim a b) q ≠ 0 → aux_sym_10453 Φ H a → aux_sym_10453 Φ' H b →
          ∀ j, μ.aux_sym_246 (cc j) (ψ j) a b ≤ β₀ + 1 / R := (h N).imp
  fun c h E p₀ D θ μ _ Φ Φ' Ω _ _ ξ η R H β₀ J _ cc ψ a1 a2 a3 aux_sym_6438 aux_sym_6135 aux_sym_1912 a7 t g => by
    choose B t1 t2 using t
    choose q aux_sym_1323 aux_sym_1492 aux_sym_4257 using fun j => h E p₀ D θ μ Φ Φ' Ω ξ η R H β₀ (cc j) (ψ j) (B j) a1 a2 a3 aux_sym_6438 aux_sym_6135 aux_sym_1912 a7 (t1 j) (t2 j)
      (g.mono (fun _ _ p => ⟨p.1, p.2.1, p.2.2 j⟩) le_rfl)
    refine ⟨∏ j, q j, mvpoly_prod_lem_4 _ fun j _ => aux_sym_1323 j, ?_, fun a b i n s s' j => aux_sym_4257 j a b i ?_ s s'⟩
    · rw [map_prod]; exact Finset.prod_ne_zero_iff.2 fun j _ => aux_sym_1492 j
    · rw [map_prod] at n; exact Finset.prod_ne_zero_iff.1 n j (Finset.mem_univ j)
def aux_sym_3755 {p₀ D : ℕ} {θ : ℝ} (μ : AuxNs4953 E p₀ D θ) (P : ℕ) {I : Type} (c : I → μ.X → aux_sym_7787) : Prop := ∀ (J : Type) (s : Finset J)
  (ψ : J → (Fin N → aux_sym_7787) → aux_sym_7787) (a b : Fin N → aux_sym_7787) (y : J → Fin N → aux_sym_7787), s.card ≤ P → (∀ x, μ.τ x ∘ a = b) →
  (∀ j ∈ s, ψ j b ∈ E ∧ ψ j b ≠ 0 ∧ aux_decl_69 (ψ j b) ≤ θ * P ∧ ∀ i, μ.aux_sym_246 (c i) (ψ j) a (y j) ≤ 1 / P ^ 7) →
    ∃ x, ∀ j ∈ s, μ.v x (ψ j (y j) - ψ j b) < μ.v x (ψ j b)
theorem aux_lem_25660 (h : cardDef_83) (d : finrankDef_43) {p₀ D : ℕ} {θ : ℝ} (μ : AuxNs4953 E p₀ D θ) [FiniteDimensional ℚ E] (hE : finrank ℚ E ^ 2 ≤ D)
    (N : ℕ) {P : ℕ} (hP : 4 ≤ P) (hθ : 1 ≤ θ * P) :
    ∃ c : Fin (2 * P ^ 4 + 1) → μ.X → aux_sym_7787, (∀ i x, c i x ∈ E) ∧ aux_sym_3755 (N := N) μ P c := by
  have p : (4 : ℝ) ≤ P := by exact_mod_cast hP
  have t : 0 < θ := pos_of_mul_pos_left (one_pos.trans_le hθ) (by linarith)
  obtain ⟨c, c1, c2⟩ := h E p₀ D θ μ (P ^ 4) t (Nat.one_le_pow _ _ (by omega)) ((Nat.le_self_pow two_ne_zero _).trans hE)
  obtain ⟨d1, d2, d3⟩ := d E p₀ D θ μ
  refine ⟨c, c1, fun J s ψ a b y k e m => c2 J s (fun j => ψ j b) (fun j => ψ j (y j)) (θ * P) (1 / P ^ 7) (fun j hj => ?_) ?_⟩
  · obtain ⟨m1, aux_sym_1112, aux_sym_9946, aux_sym_3185⟩ := m j hj
    refine ⟨m1, aux_sym_1112, aux_sym_9946, fun i => (d2 _ (fun x => (μ.τ x).symm (c i x * ψ j b)) _).trans ?_⟩
    have := aux_sym_3185 i
    simp only [AuxNs4953.aux_sym_246, e] at this
    rwa [d1, d3 hE _ fun x => mul_mem (c1 i x) m1, zero_add]
  · have k' : (s.card : ℝ) ≤ P := by exact_mod_cast k
    have aux_sym_2364 : (1 : ℝ) ≤ P ^ 4 := one_le_pow₀ (by linarith)
    push_cast
    calc _ ≤ P * (3 * (P : ℝ) ^ 4 * (1 / P ^ 7) + 6 * (θ * P) / (θ * P ^ 4)) := by gcongr <;> linarith
      _ = 9 / P ^ 2 := by field_simp; ring
      _ < 1 := (div_lt_one (by positivity)).2 (by nlinarith)

end aux_sym_10004.K
