import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly16
import Proofs.IntermediateField.IntermediateFieldValuationMvpolyLe6
import Proofs.IntermediateField.IntermediateFieldMvpolyPolyLe
import Proofs.IntermediateField.IntermediateFieldMvpolyFinrankEq2
import Proofs.NumberField.NumberFieldMvpolySubmoduleLe2
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AuxNs3482.AuxNs76
theorem aux_le_lem_9988 {a x : ℕ} (k : ℕ) (hk : 2 ≤ k) (h : a ≤ 65536 * ((x + 65536) * (x + 65536))) : a ≤ Q.T k x :=
  h.trans (Q.aux_decl_769 2 0 (Q.Le.mul .aux_sym_373 ((Q.Le.aux_decl_256 (Q.aux_le_lem_8309 0 _)).mul (.aux_decl_256 (Q.aux_le_lem_8309 0 _)))))
end AuxNs3482.AuxNs76

namespace aux_sym_10004.K.AuxNs76
open MvPolynomial Module
open AuxNs (aux_sym_7787)
open aux_sym_10583 (aux_sym_407 Over aux_sym_9734)
noncomputable section

def mvpolyIdealFinsetDef_12 (B : ℕ → ℕ) : Prop := ∀ (ι : Type) [Fintype ι], ∃ c ≤ B (Fintype.card ι), ∀ (T : ℕ) (S : Set (MvPolynomial ι aux_sym_7787)), 2 ≤ T → AuxNs6552 S T →
  ∃ Ps : Finset (Ideal (MvPolynomial ι aux_sym_7787)), Ps.card ≤ T ^ c ∧
    (∀ (Ω : Type) [Field Ω] [Algebra aux_sym_7787 Ω] (z : ι → Ω), Top S z → aux_sym_407 aux_sym_7787 z ∈ Ps) ∧ ∀ a : ι → aux_sym_7787, aux_sym_7508 S a →
      ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra aux_sym_7787 Ω) (_ : IsAlgClosed Ω) (z : ι → Ω), Top S z ∧ aux_sym_407 aux_sym_7787 z ≤ aux_sym_407 aux_sym_7787 a
def mvpolyCardAevalDef_7 (B : ℕ → ℕ) : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ], ∃ c ≤ B (Fintype.card ι), ∀ (T : ℕ) (S : Set (MvPolynomial ι aux_sym_7787)) (Ω : Type) [Field Ω]
  [Algebra aux_sym_7787 Ω] (z : ι → Ω) (q : κ → MvPolynomial ι aux_sym_7787), 2 ≤ T → AuxNs6552 S T → Top S z → (∀ i, (q i).totalDegree ≤ T) →
  ¬ AuxNs292 (fun i => aeval z (q i)) → ∃ χ : MvPolynomial κ aux_sym_7787, χ ≠ 0 ∧ χ.totalDegree ≤ T ^ c ∧ aeval (fun i => aeval z (q i)) χ = 0
def auxDef_12186 (B : ℕ → ℕ) : Prop := ∀ (ι : Type) [Fintype ι], ∃ c ≤ B (Fintype.card ι), ∀ (T : ℕ) (S : Set (MvPolynomial ι aux_sym_7787)) (Ω : Type) [Field Ω]
  [Algebra aux_sym_7787 Ω] (z : ι → Ω), 2 ≤ T → AuxNs6552 S T → Top S z → ∃ r : MvPolynomial ι aux_sym_7787, r.totalDegree ≤ T ^ c ∧ aeval z r ≠ 0 ∧
    ∀ a : ι → aux_sym_7787, aux_sym_7508 S a → eval a r ≠ 0 → aux_sym_407 aux_sym_7787 z ≤ aux_sym_407 aux_sym_7787 a
def mvpolyCardAevalDef_12 (B : ℕ → ℕ) : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ], ∃ c ≤ B (Fintype.card ι), ∀ (T : ℕ) (S : Set (MvPolynomial ι aux_sym_7787)) (Ω : Type) [Field Ω]
  [Algebra aux_sym_7787 Ω] (z : ι → Ω) (e : κ → ι) (q : MvPolynomial ι aux_sym_7787), 2 ≤ T → AuxNs6552 S T → Top S z →
  (∀ i, aux_sym_9507 aux_sym_7787 (z ∘ e) (z i)) → q.totalDegree ≤ T → aeval z q ≠ 0 → ∃ r : MvPolynomial κ aux_sym_7787, r.totalDegree ≤ T ^ c ∧
    aeval (z ∘ e) r ≠ 0 ∧ (∀ i, aux_sym_4240 aux_sym_7787 (z ∘ e) (T ^ c) (aeval (z ∘ e) r * z i)) ∧
      aux_sym_4240 aux_sym_7787 (z ∘ e) (T ^ c) (aeval (z ∘ e) r / aeval z q)
def auxDef_4298 (B : ℕ → ℕ) : Prop := ∀ N, ∃ c ≤ B N, ∀ (T : ℕ) (S : Set (aux_sym_3199 N)) (Ω : Type) [Field Ω] [Algebra aux_sym_7787 Ω] (ξ : Fin N → Ω), 2 ≤ T →
  AuxNs6552 S T → AuxNs292 ξ → {η | Top S (Sum.elim ξ η) ∧ ∀ l, aux_sym_9507 aux_sym_7787 ξ (η l)}.encard ≤ (T ^ c : ℕ)
def mvpolyEvalDef_39 (B : ℕ → ℕ) : Prop := ∀ N, ∃ c ≤ B N, ∀ (T : ℕ) (S : Set (aux_sym_3199 N)), 2 ≤ T → AuxNs6552 S T → ∃ q q' : aux_sym_918 N, q ≠ 0 ∧ q' ≠ 0 ∧
  q.totalDegree ≤ T ^ c ∧ q'.totalDegree ≤ T ^ c ∧ ∀ a b : Fin N → aux_sym_7787, aux_sym_7508 S (Sum.elim a b) → eval a q ≠ 0 → eval b q' ≠ 0 →
    ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra aux_sym_7787 Ω) (_ : IsAlgClosed Ω) (ξ η : Fin N → Ω), AuxNs292 ξ ∧ AuxNs292 η ∧
      aux_sym_7508 S (Sum.elim ξ η) ∧ aux_sym_407 aux_sym_7787 (Sum.elim ξ η) ≤ aux_sym_407 aux_sym_7787 (Sum.elim a b)
def intermediateFieldDef_37 (B : ℕ → ℕ) : Prop := ∀ N, ∃ c ≤ B N, ∀ (T : ℕ) (S : Set (aux_sym_3199 N)) (Φ : AuxNs.aux_sym_328 aux_sym_7787 N) (Ω : Type) [Field Ω] [Algebra aux_sym_7787 Ω]
  [IsAlgClosed Ω] (ξ η : Fin N → Ω) (E : IntermediateField aux_sym_7787 Ω), 2 ≤ T → AuxNs6552 S T → den Φ η ≠ 0 →
  Top S (Sum.elim ξ (aux_sym_47 Φ η)) → (∀ l, ξ l ∈ E) → (∀ x ∈ E, aux_sym_9507 aux_sym_7787 ξ x) →
  (∀ l, η l ∈ E ⊔ IntermediateField.adjoin aux_sym_7787 (Set.range (aux_sym_47 Φ η))) → (∃ l, ¬ aux_sym_9507 aux_sym_7787 ξ (aux_sym_47 Φ η l)) → Φ.d ≤ T ^ c
def finrankDef_61 (B : ℕ → ℕ) : Prop := ∀ N, ∃ c ≤ B N, ∀ (T : ℕ) (S : Set (aux_sym_3199 N)) (Ω : Type) [Field Ω] [Algebra aux_sym_7787 Ω] (ξ η : Fin N → Ω), 2 ≤ T →
  AuxNs6552 S T → Top S (Sum.elim ξ η) → AuxNs292 ξ → (∀ l, aux_sym_9507 aux_sym_7787 ξ (η l)) → ∃ a : ℕ, 0 < a ∧ a ≤ T ^ c ∧ ∀ p q,
    a * (p + N).choose N ≤ finrank aux_sym_7787 (aux_sym_8115 aux_sym_7787 ξ η p a) ∧
      finrank aux_sym_7787 (aux_sym_8115 aux_sym_7787 ξ η p q) ≤ a * (p + (q + 1) * T ^ c + N).choose N
def mvpolyAevalSumDef_12 (B : ℕ → ℕ) : Prop := ∀ N, ∃ c ≤ B N, ∀ (K : Type) [Field K] [CharZero K] (s : ℕ) (F : Fin (N + 1) → MvPolynomial (Fin (N + 1)) K),
  2 ≤ s → (∀ i, (F i).IsHomogeneous s) → (∀ x : Fin (N + 1) → AlgebraicClosure K, (∀ i, aeval x (F i) = 0) → x = 0) →
  ∀ (m : ℕ) (G : MvPolynomial (Fin (N + 1)) K), s ^ c ≤ m → G.IsHomogeneous (m + s) →
    ∃ A : Fin (N + 1) → MvPolynomial (Fin (N + 1)) K, (∀ i, (A i).IsHomogeneous m) ∧ G = ∑ i, A i * F i

section
open MvPolynomial Module Set
open AuxNs (aux_sym_7787)
open aux_sym_10583 (aux_sym_407 Over aux_sym_9734)
open IntermediateField (adjoin)
variable {k Ω Ω' ι σ τ : Type} [Field k] [Field Ω] [Field Ω'] [Algebra k Ω] [Algebra k Ω']
variable [Fintype ι] {S : Set (MvPolynomial ι k)} {T : ℕ}
theorem aux_lem_17992 : auxDef_12186 (fun x => 2 * x + 2 * x) := fun ι _ => ⟨2 * Fintype.card ι + 2 * Fintype.card ι, le_rfl, fun T S Ω _ _ z hT hS hz => by
  obtain ⟨s, r, s1, s2, aux_sym_7098, aux_sym_9858⟩ := aux_lem_1681 (aux_iff_lem_2.1 hz) (fun r => r.totalDegree ≤ T ^ (2 * Fintype.card ι)) fun Q hQ hn => by
    obtain ⟨L, _, _, _, z', rfl⟩ := aux_sym_10583.D.aux_sym_296 hQ.1.1
    rw [← aux_sym_10583.aux_sym_9015.aux_lem_29514 (IsScalarTower.toAlgHom aux_sym_7787 Ω (AlgebraicClosure Ω)) z] at hn ⊢
    exact aux_sym_23 hT hS (aux_iff_lem_2.2 hQ) hn
  refine ⟨_, (totalDegree_finsetProd _ _).trans ((Finset.sum_le_card_nsmul _ _ _ s2).trans ?_), mt aeval_iff_lem_7.2 aux_sym_7098,
    fun a ha h => aux_sym_9858 _ (RingHom.ker_isPrime _) (Ideal.span_le.2 ha) (mt aeval_iff_lem_7.1 h)⟩
  rw [pow_add]
  exact Nat.mul_le_mul_right _ (card_le_of_mvpoly_ideal_lem hT hS s s1)⟩
theorem aux_lem_12966 : mvpolyCardAevalDef_7 (fun x => 2 * x) := fun ι κ _ _ => ⟨2 * Fintype.card ι, le_rfl, fun T S Ω _ _ z q hT hS hz hq hn => by
  classical
  obtain ⟨J, -, aux_sym_7167, aux_sym_4350⟩ := aux_lem_44 (k := aux_sym_7787) (fun i => aeval z (q i)) (J := ∅) algebraicIndependent_empty_type
  obtain ⟨l, hl⟩ : ∃ l, l ∉ J := by
    by_contra! h
    exact hn (aux_sym_7167.comp (fun a => ⟨a, h a⟩) fun _ _ e => congrArg Subtype.val e)
  obtain ⟨I, i0, aux_sym_7635, aux_sym_4725⟩ := aux_lem_44 (k := aux_sym_7787) (fun a : J ⊕ ι => aeval z (Sum.elim (fun j : J => q j) X a))
    (J := Finset.univ.map .inl) (aux_iff_lem_877.2 (le_trans (by rw [Fintype.card_coe, Finset.card_map, Finset.card_univ]) ((aux_iff_lem_877.1 aux_sym_7167).trans (aux_sym_8621 fun a => aux_sym_2342
      (fun b : Finset.univ.map (Function.Embedding.inl : J ↪ J ⊕ ι) => aeval z (Sum.elim (fun j : J => q j) X b.1))
        ⟨.inl a, by simp⟩))))
  obtain ⟨R, r1, r2, aux_sym_1252⟩ := mvpoly_card_iff_lem (by omega) hS (fun o : Option I => o.elim (q l) fun b => Sum.elim (fun j : J => q j) X b.1)
    (by
      rintro (_ | ⟨b | b, _⟩)
      exacts [hq _, hq _, (totalDegree_X b).trans_le (by omega)]) hz aux_sym_7635 fun i => by simpa using aux_sym_4725 (.inr i)
  let f : Option J → Option I := Option.map fun j => ⟨.inl j, i0 (by simp)⟩
  have aux_sym_4494 : Function.Injective f := Option.map_injective fun _ _ e => Sum.inl_injective (congrArg Subtype.val e)
  obtain ⟨P, p1, p0⟩ : ∃ P : MvPolynomial (Option J) aux_sym_7787,
      aeval (fun o : Option J => o.elim (aeval z (q l)) fun j => aeval z (q j)) P = 0 ∧ P ≠ 0 := by
    by_contra! h
    exact (AlgebraicIndependent.option_iff.1 (algebraicIndependent_iff.2 h)).2 (aux_sym_4350 l)
  obtain ⟨R', rfl⟩ := exists_rename_eq_of_vars_subset_range R f aux_sym_4494 fun a ha => by_contra fun n =>
    mem_vars_iff_degreeOf_ne_zero.1 ha (Nat.le_zero.1 ((le_of_mvpoly_lem_178 ((aux_sym_1252 (rename f P)).1 (by
      rw [aeval_rename, ← p1]; congr 2; funext o; cases o <;> rfl)) (fun e => p0 (rename_injective _ aux_sym_4494
        (e.trans (map_zero _).symm))) a).trans_eq (eq_zero_of_mvpoly_lem_8 _ _ fun b e => n ⟨b, e⟩)))
  refine ⟨rename (fun o : Option I => o.elim l fun b => Sum.elim (↑) (fun _ => l) b.1) (rename f R'), fun e => r1.ne_zero ?_,
    (totalDegree_rename_le _ _).trans (r2.trans (aux_sym_32 hT _)), ?_⟩
  · rw [rename_rename] at e
    rw [rename_injective _ ?_ (e.trans (map_zero _).symm), map_zero]
    rintro (_ | a) (_ | b) h
    exacts [rfl, (hl ((show l = b from h) ▸ b.2)).elim, (hl ((show a = l from h) ▸ a.2)).elim, congrArg some (Subtype.ext h)]
  · rw [← (aux_sym_1252 _).2 dvd_rfl, aeval_rename, aeval_rename, aeval_rename]
    congr 2; funext o; cases o <;> rfl⟩
theorem aux_lem_10017 : mvpolyIdealFinsetDef_12 (fun x => 2 * x) := fun ι _ => ⟨2 * Fintype.card ι, le_rfl, fun T S hT hS =>
  ⟨((Ideal.span S).finite_minimalPrimes_of_isNoetherianRing _).toFinset, card_le_of_mvpoly_ideal_lem hT hS _ (by simp),
    fun Ω _ _ z hz => (Finite.mem_toFinset _).2 (aux_iff_lem_2.1 hz), fun a ha => by
      haveI : (aux_sym_407 aux_sym_7787 a).IsPrime := RingHom.ker_isPrime _
      obtain ⟨Q, hQ, le⟩ := Ideal.exists_minimalPrimes_le (J := aux_sym_407 aux_sym_7787 a) (Ideal.span_le.2 ha)
      obtain ⟨L, _, _, _, z, rfl⟩ := aux_sym_10583.D.aux_sym_296 hQ.1.1
      exact ⟨L, _, _, ‹_›, z, aux_iff_lem_2.2 hQ, le⟩⟩⟩
theorem aux_lem_16342 : mvpolyCardAevalDef_12 (fun x => 2 * (2 * (x + 1))) := fun ι κ _ _ => ⟨2 * (2 * (Fintype.card ι + 1)), le_rfl, fun T S Ω _ _ z e q hT hS hz ha hq _ => by
  classical
  choose r r1 r2 aux_sym_1252 using fun o : Option ι => aux_lem_29426 hT hS hz e ha (g := o.elim q X) (a := o.elim (aeval z q)⁻¹ z)
    (by cases o; exacts [hq, (totalDegree_X _).trans_le (by omega)]) (by cases o <;> simp)
  have d : ∀ s : Finset (Option ι), (∏ o ∈ s, r o).totalDegree + T ^ (2 * Fintype.card ι) ≤ T ^ (2 * (2 * (Fintype.card ι + 1))) :=
    fun s => (Nat.add_le_add_right ((totalDegree_finsetProd _ _).trans (Finset.sum_le_card_nsmul _ _ _ fun o _ => r1 o)) _).trans (by
      have := s.card_le_univ
      rw [Fintype.card_option] at this
      rw [smul_eq_mul, ← Nat.succ_mul]
      exact (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) (by omega))).trans (aux_sym_32 hT _))
  have h : ∀ o : Option ι, aux_sym_4240 aux_sym_7787 (z ∘ e) _ (aeval (z ∘ e) (∏ o, r o) * o.elim (aeval z q)⁻¹ z) := fun o => by
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ o), map_mul, mul_assoc]
    exact ((aeval_of_mvpoly_lem_57 _ le_rfl).mul (aux_sym_1252 o)).mono (d _)
  exact ⟨∏ o, r o, (Nat.le_add_right _ _).trans (d _), by rw [map_prod]; exact Finset.prod_ne_zero_iff.2 fun o _ => r2 o,
    fun i => h (some i), by rw [div_eq_mul_inv]; exact h none⟩⟩
theorem aux_lem_5740 : auxDef_4298 (fun N => N + N) := fun N => ⟨Fintype.card (Fin N ⊕ Fin N), (by simp), fun T S Ω _ _ ξ hT hS _ => by
  refine le_trans (encard_le_encard_of_injOn (f := Sum.elim ξ) (fun _ h => ?_) fun _ _ _ _ h => funext fun l => congrFun h (.inr l))
    (aux_sym_369 (by omega) hS (fun a => X (.inl a)) (fun a => (totalDegree_X _).trans_le (by omega)) ξ)
  exact ⟨h.1, by simp only [aeval_X, Sum.elim_inl], Sum.forall.2 ⟨aux_sym_2342 ξ, h.2⟩⟩⟩
theorem aux_lem_13561 : mvpolyEvalDef_39 (fun N => 4 * (N + N)) := fun N => by
  obtain ⟨c, hcb, hc⟩ := aux_lem_12966 (Fin N ⊕ Fin N) (Fin N)
  refine ⟨2 * Fintype.card (Fin N ⊕ Fin N) + c, (by simp only [Fintype.card_sum, Fintype.card_fin] at hcb ⊢; omega), fun T S hT hS => ?_⟩
  have key : ∀ e : Fin N → Fin N ⊕ Fin N, ∃ q : aux_sym_918 N, q ≠ 0 ∧ q.totalDegree ≤ T ^ (2 * Fintype.card (Fin N ⊕ Fin N) + c) ∧
      ∀ Q ∈ (Ideal.span S).minimalPrimes, rename e q ∉ Q → ∀ P, rename e P ∈ Q → P = 0 := fun e => by
    have : ∀ Q ∈ (Ideal.span S).minimalPrimes, ∃ q : aux_sym_918 N, q ≠ 0 ∧ q.totalDegree ≤ T ^ c ∧
        (rename e q ∉ Q → ∀ P, rename e P ∈ Q → P = 0) := fun Q hQ => by
      obtain ⟨L, _, _, _, z, rfl⟩ := aux_sym_10583.D.aux_sym_296 hQ.1.1
      simp only [aeval_iff_lem_7, aeval_rename]
      by_cases i : AuxNs292 (z ∘ e)
      · exact ⟨1, one_ne_zero, by simp, fun _ => algebraicIndependent_iff.1 i⟩
      · obtain ⟨q, a, b, d⟩ := hc T S L z (fun a => X (e a)) hT hS (aux_iff_lem_2.2 hQ)
          (fun a => (totalDegree_X _).trans_le (by omega)) (by simp only [aeval_X]; exact i)
        simp only [aeval_X] at d
        exact ⟨q, a, b, fun n => (n d).elim⟩
    choose! q aux_sym_1323 aux_sym_1492 aux_sym_4257 using this
    have f := (Ideal.span S).finite_minimalPrimes_of_isNoetherianRing _
    refine ⟨∏ Q ∈ f.toFinset, q Q, Finset.prod_ne_zero_iff.2 fun Q hQ => aux_sym_1323 Q (f.mem_toFinset.1 hQ), (totalDegree_finsetProd _ _).trans
      ((Finset.sum_le_card_nsmul _ _ _ fun Q hQ => aux_sym_1492 Q (f.mem_toFinset.1 hQ)).trans ?_), fun Q hQ n => aux_sym_4257 Q hQ fun m => n ?_⟩
    · rw [pow_add]; exact Nat.mul_le_mul_right _ (card_le_of_mvpoly_ideal_lem hT hS _ (by simp))
    · rw [map_prod]; exact Ideal.prod_mem _ (f.mem_toFinset.2 hQ) m
  obtain ⟨q, aux_sym_1323, aux_sym_1492, aux_sym_4257⟩ := key .inl
  obtain ⟨q', h_step_14288, h_step_19344, h_step_47226⟩ := key .inr
  refine ⟨q, q', aux_sym_1323, h_step_14288, aux_sym_1492, h_step_19344, fun a b h ha hb => ?_⟩
  haveI : (aux_sym_407 aux_sym_7787 (Sum.elim a b)).IsPrime := RingHom.ker_isPrime _
  obtain ⟨Q, hQ, le⟩ := Ideal.exists_minimalPrimes_le (J := aux_sym_407 aux_sym_7787 (Sum.elim a b)) (Ideal.span_le.2 h)
  obtain ⟨L, _, _, _, z, rfl⟩ := aux_sym_10583.D.aux_sym_296 hQ.1.1
  refine ⟨L, _, _, ‹_›, z ∘ .inl, z ∘ .inr, algebraicIndependent_iff.2 fun P hP => aux_sym_4257 _ hQ (fun m => ha ?_) P ?_,
    algebraicIndependent_iff.2 fun P hP => h_step_47226 _ hQ (fun m => hb ?_) P ?_, ?_⟩
  · have := aeval_iff_lem_7.1 (le m)
    rwa [aeval_rename] at this
  · rwa [aeval_iff_lem_7, aeval_rename]
  · have := aeval_iff_lem_7.1 (le m)
    rwa [aeval_rename] at this
  · rwa [aeval_iff_lem_7, aeval_rename]
  · rw [Sum.elim_comp_inl_inr]; exact ⟨(aux_iff_lem_2.2 hQ).1, le⟩
end

section
open MvPolynomial Module
open AuxNs (aux_sym_7787)
open aux_sym_10583 (aux_sym_407 Over aux_sym_9734)
open aux_sym_10583.D aux_sym_10583.aux_sym_9015 Set
open IntermediateField (adjoin subset_adjoin)
variable {N : ℕ} {Ω : Type} [Field Ω] [Algebra aux_sym_7787 Ω]
theorem aux_lem_17336 : intermediateFieldDef_37 (fun N => (2 * (2 * (N + N + 1)) + 1) * (N + N)) := fun N => by
  classical
  obtain ⟨c, hcb, int⟩ := aux_lem_16342 (Fin N ⊕ Fin N) (Fin N ⊕ Fin N)
  refine ⟨(c + 1) * Fintype.card (Fin N ⊕ Fin N), (by simp only [Fintype.card_sum, Fintype.card_fin] at hcb ⊢; exact Nat.mul_le_mul_right _ (by omega)), fun T S Φ Ω _ _ _ ξ η E h d n t m al aux_sym_5495 ⟨l₀, h₀⟩ => ?_⟩
  have fr : ∀ i, Φ.aux_sym_387 (aux_sym_41 η) i = aux_sym_41 (aux_sym_47 Φ η) i * den Φ η := fun i => by
    cases i using Fin.cases
    exacts [(one_mul _).symm, (div_mul_cancel₀ _ n).symm]
  have aux_sym_7331 : range (aux_sym_47 Φ η) ⊆ aux_decl_224 (range η) := range_subset_iff.2 fun l => aux_lem_12645
    (aux_mem_lem_492 (a := η) (fun s => subset_adjoin _ _ (mem_range_self s)) (fun _ => Φ) 0 1 l)
  generalize aux_sym_47 Φ η = ζ at t aux_sym_5495 h₀ fr aux_sym_7331
  obtain ⟨A, -, hA⟩ := (toFinite {A : Set (Fin N) | ¬ range ζ ⊆ aux_decl_224 (range ξ ∪ ζ '' A)}).exists_le_maximal (a := ∅)
    fun k => h₀ (aux_sym_6566.1 (by simpa using k (mem_range_self l₀)))
  obtain ⟨l, hl⟩ := not_forall.1 (mt range_subset_iff.2 hA.1)
  have h1 : range ζ ⊆ aux_decl_224 (range ξ ∪ ζ '' insert l A) := by_contra fun k =>
    hl (aux_lem_17425 _ (.inr ⟨l, hA.2 k (subset_insert _ _) (mem_insert _ _), rfl⟩))
  obtain ⟨s, hs⟩ : ∃ s, η s ∉ aux_decl_224 (E ∪ ζ '' A) := not_forall.1 fun k => hl (aux_subset_lem_82 (union_subset
    (fun x hx => aux_lem_29683 subset_union_left (aux_sym_6566.2 (al x hx))) (subset_union_right.trans (aux_lem_17425 _)))
      (aux_subset_lem_82 (range_subset_iff.2 k) (aux_sym_7331 (mem_range_self l))))
  have hx : Transcendental (adjoin aux_sym_7787 (E ∪ ζ '' A)) (η s) := fun k =>
    hs (aux_sym_6566.2 (IntermediateField.isAlgebraic_adjoin_iff.1 k))
  have aux_sym_6829 : E ≤ adjoin aux_sym_7787 (E ∪ ζ '' A) := fun x hx => subset_adjoin _ _ (.inl hx)
  obtain ⟨e, e1, e2⟩ : ∃ e : Fin N ⊕ Fin N → Fin N ⊕ Fin N, range (Sum.elim ξ ζ) ⊆ aux_decl_224 (range (Sum.elim ξ ζ ∘ e)) ∧
      ∀ i, Sum.elim ξ ζ (e i) ∈ adjoin aux_sym_7787 (E ∪ ζ '' A) ∨ Sum.elim ξ ζ (e i) = ζ l := by
    refine ⟨Sum.map id fun i => if i ∈ A then i else l, ?_, ?_⟩
    · rw [Sum.elim_comp_map, Sum.elim_range, Sum.elim_range]
      refine union_subset (subset_union_left.trans (aux_lem_17425 _)) (h1.trans (aux_lem_29683 (union_subset_union_right _ ?_)))
      rintro _ ⟨i, rfl | hi, rfl⟩
      · exact ⟨i, by simp⟩
      · exact ⟨i, by simp [hi]⟩
    · rintro (i | i)
      · exact .inl (aux_sym_6829 (m i))
      · by_cases k : i ∈ A
        · exact .inl (subset_adjoin _ _ (.inr ⟨i, k, by simp [k]⟩))
        · exact .inr (by simp [k])
  generalize adjoin aux_sym_7787 (E ∪ ζ '' A) = κ at hx aux_sym_6829 e2
  obtain ⟨r, -, r2, aux_sym_1252, aux_sym_8663⟩ := int T S Ω _ e 1 h d t (fun i => aux_sym_6566.1 (e1 ⟨i, rfl⟩)) (by simp) (by simp)
  have aux_sym_1531 : 0 < T ^ (c + 1) := by positivity
  have D1 : T ^ c ≤ T ^ (c + 1) := aux_sym_2354 h (by omega)
  have D2 : T ≤ T ^ (c + 1) := Nat.le_self_pow (by omega) T
  rw [pow_mul]
  generalize T ^ (c + 1) = D at aux_sym_1531 D1 D2
  haveI : IsScalarTower aux_sym_7787 (adjoin κ (range ![ζ l ^ D])) Ω := .of_algebraMap_eq fun _ => rfl
  obtain ⟨f1, f2⟩ := finrank_card_le_of_mvpoly_lem_3 aux_sym_1531 (fun q a => (d q a).trans D2) (fun i => X (e i) ^ D) (fun i => (totalDegree_X_pow _ _).le) t
    (fun i => aux_sym_6566.1 (aux_subset_lem_82 (range_subset_iff.2 fun a => aux_sym_6566.2 (IsAlgebraic.of_pow aux_sym_1531 (aux_sym_6566.1
      (aux_lem_17425 _ (mem_range.2 ⟨a, by simp⟩))))) (e1 ⟨i, rfl⟩))) (adjoin κ (range ![ζ l ^ D])) fun a => by
      rw [map_pow, aeval_X]
      rcases e2 a with k | k
      · exact ⟨⟨_, IntermediateField.algebraMap_mem _ (⟨_, pow_mem k D⟩ : κ)⟩, rfl⟩
      · exact ⟨⟨_, subset_adjoin _ _ (mem_range_self (f := ![ζ l ^ D]) 0)⟩, by rw [k]; rfl⟩
  refine (aux_le_lem_8314 (u := ζ l ^ D) hx (div_ne_zero r2 n) fun O hO j hj => ?_).trans (le_trans ?_ f2)
  · have o : Over aux_sym_7787 O := fun a => hO (algebraMap aux_sym_7787 κ a)
    have v1 : max 1 (aux_sym_9734 O (Sum.elim ξ ζ ∘ e)) ^ T ^ c ≤ max 1 (O.valuation (ζ l ^ D)) := by
      refine (pow_le_pow_left' (b := max 1 (O.valuation (ζ l))) (max_le (le_max_left _ _) (Finset.sup_le fun a _ => ?_)) _).trans
        ((pow_le_pow_right' (le_max_left _ _) D1).trans ?_)
      · rcases e2 a with k | k
        · exact le_max_of_le_left ((O.valuation_le_one_iff _).2 (hO ⟨_, k⟩))
        · exact le_max_of_le_right (congrArg O.valuation k).le
      · rcases le_total 1 (O.valuation (ζ l)) with k | k <;> simp [k]
    refine aux_sym_9974 Φ η O o _ _ (fun i => le_trans ?_ v1) s hj
    rw [fr, mul_comm (aux_sym_41 ζ i), ← mul_assoc, div_mul_cancel₀ _ n]
    cases i using Fin.cases
    · simpa [aux_sym_41] using aux_sym_8663 O o
    · exact aux_sym_1252 (.inr _) O o
  · rw [IntermediateField.relfinrank_eq_finrank_of_le (IntermediateField.adjoin.mono _ _ _ subset_union_left)]
    refine IntermediateField.finrank_le_of_le_right ?_
    have aux_sym_7331 : ∀ i, Sum.elim ξ ζ i ∈ ((adjoin (adjoin κ (range ![ζ l ^ D])) (range (Sum.elim ξ ζ))).restrictScalars
      κ).restrictScalars aux_sym_7787 := fun i => (IntermediateField.mem_restrictScalars aux_sym_7787).2
        ((IntermediateField.mem_restrictScalars κ).2 (subset_adjoin _ _ (mem_range_self i)))
    generalize adjoin (adjoin κ (range ![ζ l ^ D])) (range (Sum.elim ξ ζ)) = G at aux_sym_7331
    have h_step_18492 : ∀ i, η i ∈ (G.restrictScalars κ).restrictScalars aux_sym_7787 := fun i => sup_le (fun x hx =>
      (G.restrictScalars κ).algebraMap_mem ⟨x, aux_sym_6829 hx⟩) (IntermediateField.adjoin_le_iff.2
        (range_subset_iff.2 fun a => aux_sym_7331 (.inr a))) (aux_sym_5495 i)
    exact fun x hx => (IntermediateField.adjoin_le_iff (T := G.restrictScalars κ)).2 (union_subset
      (fun y hy => G.algebraMap_mem ⟨y, subset_adjoin _ _ hy⟩) (range_subset_iff.2 fun j => mul_mem (S := IntermediateField aux_sym_7787 Ω)
        (div_mem (aeval_mem_of_mvpoly_lem_28 (fun a => aux_sym_7331 (e a)) r) (by rw [den, ← aux_eq_lem_1660]; exact aeval_mem_of_mvpoly_lem_28 h_step_18492 _)) (pow_mem (h_step_18492 s) _))) hx
theorem aux_lem_12153 : finrankDef_61 (fun N => 2 * (2 * (N + N + 1)) + (N + N)) := fun N => by
  obtain ⟨c, hcb, int⟩ := aux_lem_16342 (Fin N ⊕ Fin N) (Fin N)
  refine ⟨c + Fintype.card (Fin N ⊕ Fin N), (by simp only [Fintype.card_sum, Fintype.card_fin] at hcb ⊢; omega), fun T S Ω' _ _ aux_sym_444 η' h d t i al => ?_⟩
  obtain ⟨Ω, _, _, _, φ⟩ : ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra aux_sym_7787 Ω) (_ : IsAlgClosed Ω), Nonempty (Ω' →ₐ[aux_sym_7787] Ω) :=
    ⟨AlgebraicClosure Ω', _, _, inferInstance, ⟨IsScalarTower.toAlgHom _ _ _⟩⟩
  obtain ⟨φ⟩ := φ
  have e : ∀ p q, finrank aux_sym_7787 (aux_sym_8115 aux_sym_7787 aux_sym_444 η' p q) = finrank aux_sym_7787 (aux_sym_8115 aux_sym_7787 (φ ∘ aux_sym_444) (φ ∘ η') p q) := fun p q => by
    refine (Submodule.equivMapOfInjective φ.toLinearMap φ.injective _).finrank_eq.trans (congrArg
      (fun U : Submodule aux_sym_7787 Ω => finrank aux_sym_7787 U) ((Submodule.map_span _ _).trans (congrArg _ (Set.ext fun x => ?_))))
    simp only [aeval_eq_of_mvpoly_lem_4, ← map_mul]
    exact ⟨fun ⟨_, ⟨A, B, a, b, c⟩, k⟩ => ⟨A, B, a, b, c ▸ k.symm⟩, fun ⟨A, B, a, b, c⟩ => ⟨_, ⟨A, B, a, b, rfl⟩, c.symm⟩⟩
  simp only [e]
  replace t := t.map φ
  rw [Sum.comp_elim] at t
  replace i := i.map' φ.injective
  replace al : ∀ l, aux_sym_9507 aux_sym_7787 (φ ∘ aux_sym_444) ((φ ∘ η') l) := fun l => (al l).map φ
  generalize φ ∘ aux_sym_444 = ξ at t i al
  generalize φ ∘ η' = η at t al
  have h_step_41827 : ∀ s, aux_sym_9507 aux_sym_7787 ξ (Sum.elim ξ η s) := by rintro (l | l); exacts [aux_sym_2342 ξ l, al l]
  obtain ⟨r, r1, r2, aux_sym_1252, -⟩ := int T S Ω _ Sum.inl 1 h d t h_step_41827 (by simp) (by simp)
  obtain ⟨f1, f2⟩ := finrank_card_le_of_mvpoly_lem_3 (by omega) d (fun l => X (.inl l)) (fun l => (totalDegree_X _).trans_le (by omega)) t
    (by simp only [aeval_X]; exact h_step_41827) (adjoin aux_sym_7787 (range ξ)) fun l => ⟨⟨_, subset_adjoin _ _ (mem_range_self l)⟩,
      (aeval_X (Sum.elim ξ η) (.inl l)).symm⟩
  have le : adjoin (adjoin aux_sym_7787 (range ξ)) (range η) ≤ _ := IntermediateField.adjoin.mono _ _ _ (aux_sym_74 ξ η)
  haveI := Module.Finite.of_injective (IntermediateField.inclusion le).toLinearMap (IntermediateField.inclusion_injective le)
  have a1 := (IntermediateField.finrank_le_of_le_right le).trans f2
  have k := le_of_mvpoly_finrank_lem_2 (η := η) i r1 r2 (fun l => aux_sym_1252 (.inr l)) rfl
  refine ⟨_, finrank_pos, a1.trans (aux_sym_2354 h (by omega)), fun p q => ⟨?_, (finrank_le_of_rank_le (k p q).2).trans
    (Nat.mul_le_mul_left _ (Nat.choose_le_choose _ ?_))⟩⟩
  · exact (Cardinal.toNat_natCast _).ge.trans (Cardinal.toNat_le_toNat (k p 0).1 ((k p _).2.trans_lt Cardinal.natCast_lt_aleph0))
  · have := aux_sym_611 h (le_refl (T ^ c)) a1 le_rfl
    have := Nat.mul_le_mul_right q (aux_sym_2354 h (c.le_add_right (Fintype.card (Fin N ⊕ Fin N))))
    nlinarith
end
end
end aux_sym_10004.K.AuxNs76

namespace aux_sym_10004.X.AuxNs76
open MvPolynomial Module Finset
open NumberField Height aux_sym_10004.K
variable {K : Type} [Field K] {N s : ℕ}
noncomputable section
theorem aux_lem_24575 : aux_sym_10004.K.AuxNs76.mvpolyAevalSumDef_12 (fun N => 3 * (N + 1)) := fun N => ⟨3 * (N + 1), le_rfl, fun K _ _ s F hs h1 h2 m G hm hG => aux_sym_7111 ⟨F, h1, h2⟩ (by omega) (by
  have := (Nat.lt_pow_self (n := N + 1) hs).le
  refine le_add_right (le_trans ?_ hm)
  rw [aux_sym_9404, mul_comm 3, pow_mul, mul_left_comm s, ← pow_succ', pow_three]
  gcongr) hG⟩
end
end aux_sym_10004.X.AuxNs76

namespace aux_sym_10004.K.AuxNs76
open aux_sym_10004.X.AuxNs76
theorem aux_lem_10923 : mvpolyCardAevalDef_10 := fun ι _ =>
  (aux_lem_17992 ι).imp fun c h => ⟨h.1.trans (AuxNs3482.AuxNs76.aux_le_lem_9988 20 (by norm_num) (by beta_reduce; nlinarith)), h.2⟩
theorem aux_lem_14115 : mvpolyCardAevalDef_6 := fun ι κ _ _ =>
  (aux_lem_12966 ι κ).imp fun c h => ⟨h.1.trans (AuxNs3482.AuxNs76.aux_le_lem_9988 20 (by norm_num) (by beta_reduce; nlinarith)), h.2⟩
theorem aux_lem_28062 : mvpolyIdealFinsetDef_8 := fun ι _ =>
  (aux_lem_10017 ι).imp fun c h => ⟨h.1.trans (AuxNs3482.AuxNs76.aux_le_lem_9988 20 (by norm_num) (by beta_reduce; nlinarith)), h.2⟩
theorem aux_lem_8171 : mvpolyCardAevalDef_9 := fun ι κ _ _ =>
  (aux_lem_16342 ι κ).imp fun c h => ⟨h.1.trans (AuxNs3482.AuxNs76.aux_le_lem_9988 20 (by norm_num) (by beta_reduce; nlinarith)), h.2⟩
theorem aux_lem_28572 : auxDef_13299 := fun N =>
  (aux_lem_5740 N).imp fun c h => ⟨h.1.trans (AuxNs3482.AuxNs76.aux_le_lem_9988 20 (by norm_num) (by beta_reduce; nlinarith)), h.2⟩
theorem aux_lem_16971 : mvpolyEvalDef_4 := fun N =>
  (aux_lem_13561 N).imp fun c h => ⟨h.1.trans (AuxNs3482.AuxNs76.aux_le_lem_9988 20 (by norm_num) (by beta_reduce; nlinarith)), h.2⟩
theorem aux_lem_9972 : auxDef_6716 := fun N =>
  (aux_lem_17336 N).imp fun c h => ⟨h.1.trans (AuxNs3482.AuxNs76.aux_le_lem_9988 20 (by norm_num) (by beta_reduce; nlinarith)), h.2⟩
theorem aux_lem_19410 : finrankDef_18 := fun N =>
  (aux_lem_12153 N).imp fun c h => ⟨h.1.trans (AuxNs3482.AuxNs76.aux_le_lem_9988 20 (by norm_num) (by beta_reduce; nlinarith)), h.2⟩
theorem aux_lem_22172 : mvpolyAevalSumDef_9 := fun N =>
  (aux_lem_24575 N).imp fun c h => ⟨h.1.trans (AuxNs3482.AuxNs76.aux_le_lem_9988 20 (by norm_num) (by beta_reduce; nlinarith)), h.2⟩
end aux_sym_10004.K.AuxNs76
