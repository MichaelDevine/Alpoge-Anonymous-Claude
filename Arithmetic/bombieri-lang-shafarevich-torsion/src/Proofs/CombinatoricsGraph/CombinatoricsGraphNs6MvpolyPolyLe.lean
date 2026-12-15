import Proofs.ArtinGalois.KMvpolyPolyIdeal
import Proofs.ArtinGalois.KMul
import Proofs.MatrixLinear.KSumLe1416
import Proofs.MatrixLinear.KSumExistsFinrank
import Proofs.AbelianHeights.XNull
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace PolynomialRingsNs1172.CombinatoricsGraphNs6
theorem mvpoly_poly_le_lem_332 {a x : ℕ} (k : ℕ) (hk : 2 ≤ k) (h : a ≤ 65536 * ((x + 65536) * (x + 65536))) : a ≤ Q.T k x :=
  h.trans (Q.tensorLiouvilleDef_134 2 0 (Q.Le.mul .abelian_heights_le_lem_14 ((Q.Le.coreArithmeticDef_56 (Q.core_arithmetic_le_lem_5336 0 _)).mul (.coreArithmeticDef_56 (Q.core_arithmetic_le_lem_5336 0 _)))))
end PolynomialRingsNs1172.CombinatoricsGraphNs6

namespace ArtinGaloisNs2890.K.CombinatoricsGraphNs6
open MvPolynomial Module
open PolynomialRingsNs (ArtinGaloisStruct462)
open ArtinGaloisNs3042 (polyIdealPrimeDef Over valDef_34)
noncomputable section

def MvpolyPolyIdealStruct152 (B : ℕ → ℕ) : Prop := ∀ (ι : Type) [Fintype ι], ∃ c ≤ B (Fintype.card ι), ∀ (T : ℕ) (S : Set (MvPolynomial ι ArtinGaloisStruct462)), 2 ≤ T → PolynomialRingsLemmasNs S T →
  ∃ Ps : Finset (Ideal (MvPolynomial ι ArtinGaloisStruct462)), Ps.card ≤ T ^ c ∧
    (∀ (Ω : Type) [Field Ω] [Algebra ArtinGaloisStruct462 Ω] (z : ι → Ω), Top S z → polyIdealPrimeDef ArtinGaloisStruct462 z ∈ Ps) ∧ ∀ a : ι → ArtinGaloisStruct462, ArtinGaloisNs2186 S a →
      ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra ArtinGaloisStruct462 Ω) (_ : IsAlgClosed Ω) (z : ι → Ω), Top S z ∧ polyIdealPrimeDef ArtinGaloisStruct462 z ≤ polyIdealPrimeDef ArtinGaloisStruct462 a
def MvpolyPolyCardStruct20 (B : ℕ → ℕ) : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ], ∃ c ≤ B (Fintype.card ι), ∀ (T : ℕ) (S : Set (MvPolynomial ι ArtinGaloisStruct462)) (Ω : Type) [Field Ω]
  [Algebra ArtinGaloisStruct462 Ω] (z : ι → Ω) (q : κ → MvPolynomial ι ArtinGaloisStruct462), 2 ≤ T → PolynomialRingsLemmasNs S T → Top S z → (∀ i, (q i).totalDegree ≤ T) →
  ¬ CoreArithmeticNs146 (fun i => aeval z (q i)) → ∃ χ : MvPolynomial κ ArtinGaloisStruct462, χ ≠ 0 ∧ χ.totalDegree ≤ T ^ c ∧ aeval (fun i => aeval z (q i)) χ = 0
def MvpolyPolyCardStruct66 (B : ℕ → ℕ) : Prop := ∀ (ι : Type) [Fintype ι], ∃ c ≤ B (Fintype.card ι), ∀ (T : ℕ) (S : Set (MvPolynomial ι ArtinGaloisStruct462)) (Ω : Type) [Field Ω]
  [Algebra ArtinGaloisStruct462 Ω] (z : ι → Ω), 2 ≤ T → PolynomialRingsLemmasNs S T → Top S z → ∃ r : MvPolynomial ι ArtinGaloisStruct462, r.totalDegree ≤ T ^ c ∧ aeval z r ≠ 0 ∧
    ∀ a : ι → ArtinGaloisStruct462, ArtinGaloisNs2186 S a → eval a r ≠ 0 → polyIdealPrimeDef ArtinGaloisStruct462 z ≤ polyIdealPrimeDef ArtinGaloisStruct462 a
def MvpolyPolyCardStruct68 (B : ℕ → ℕ) : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ], ∃ c ≤ B (Fintype.card ι), ∀ (T : ℕ) (S : Set (MvPolynomial ι ArtinGaloisStruct462)) (Ω : Type) [Field Ω]
  [Algebra ArtinGaloisStruct462 Ω] (z : ι → Ω) (e : κ → ι) (q : MvPolynomial ι ArtinGaloisStruct462), 2 ≤ T → PolynomialRingsLemmasNs S T → Top S z →
  (∀ i, WittSubspaceNs1056 ArtinGaloisStruct462 (z ∘ e) (z i)) → q.totalDegree ≤ T → aeval z q ≠ 0 → ∃ r : MvPolynomial κ ArtinGaloisStruct462, r.totalDegree ≤ T ^ c ∧
    aeval (z ∘ e) r ≠ 0 ∧ (∀ i, CoreArithmeticNs1650 ArtinGaloisStruct462 (z ∘ e) (T ^ c) (aeval (z ∘ e) r * z i)) ∧
      CoreArithmeticNs1650 ArtinGaloisStruct462 (z ∘ e) (T ^ c) (aeval (z ∘ e) r / aeval z q)
def IsNcardAbsExistsPred14 (B : ℕ → ℕ) : Prop := ∀ N, ∃ c ≤ B N, ∀ (T : ℕ) (S : Set (BinaryPolynomial N)) (Ω : Type) [Field Ω] [Algebra ArtinGaloisStruct462 Ω] (ξ : Fin N → Ω), 2 ≤ T →
  PolynomialRingsLemmasNs S T → CoreArithmeticNs146 ξ → {η | Top S (Sum.elim ξ η) ∧ ∀ l, WittSubspaceNs1056 ArtinGaloisStruct462 ξ (η l)}.encard ≤ (T ^ c : ℕ)
def IsTotDegExistsPred20 (B : ℕ → ℕ) : Prop := ∀ N, ∃ c ≤ B N, ∀ (T : ℕ) (S : Set (BinaryPolynomial N)), 2 ≤ T → PolynomialRingsLemmasNs S T → ∃ q q' : PolynomialRingsNs244 N, q ≠ 0 ∧ q' ≠ 0 ∧
  q.totalDegree ≤ T ^ c ∧ q'.totalDegree ≤ T ^ c ∧ ∀ a b : Fin N → ArtinGaloisStruct462, ArtinGaloisNs2186 S (Sum.elim a b) → eval a q ≠ 0 → eval b q' ≠ 0 →
    ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra ArtinGaloisStruct462 Ω) (_ : IsAlgClosed Ω) (ξ η : Fin N → Ω), CoreArithmeticNs146 ξ ∧ CoreArithmeticNs146 η ∧
      ArtinGaloisNs2186 S (Sum.elim ξ η) ∧ polyIdealPrimeDef ArtinGaloisStruct462 (Sum.elim ξ η) ≤ polyIdealPrimeDef ArtinGaloisStruct462 (Sum.elim a b)
def IsCombinatoricsGraphExistsPred28 (B : ℕ → ℕ) : Prop := ∀ N, ∃ c ≤ B N, ∀ (T : ℕ) (S : Set (BinaryPolynomial N)) (Φ : PolynomialRingsNs.ArtinGaloisNs82 ArtinGaloisStruct462 N) (Ω : Type) [Field Ω] [Algebra ArtinGaloisStruct462 Ω]
  [IsAlgClosed Ω] (ξ η : Fin N → Ω) (E : IntermediateField ArtinGaloisStruct462 Ω), 2 ≤ T → PolynomialRingsLemmasNs S T → den Φ η ≠ 0 →
  Top S (Sum.elim ξ (arithmeticAction Φ η)) → (∀ l, ξ l ∈ E) → (∀ x ∈ E, WittSubspaceNs1056 ArtinGaloisStruct462 ξ x) →
  (∀ l, η l ∈ E ⊔ IntermediateField.adjoin ArtinGaloisStruct462 (Set.range (arithmeticAction Φ η))) → (∃ l, ¬ WittSubspaceNs1056 ArtinGaloisStruct462 ξ (arithmeticAction Φ η l)) → Φ.d ≤ T ^ c
def IsFinrankExistsPred140 (B : ℕ → ℕ) : Prop := ∀ N, ∃ c ≤ B N, ∀ (T : ℕ) (S : Set (BinaryPolynomial N)) (Ω : Type) [Field Ω] [Algebra ArtinGaloisStruct462 Ω] (ξ η : Fin N → Ω), 2 ≤ T →
  PolynomialRingsLemmasNs S T → Top S (Sum.elim ξ η) → CoreArithmeticNs146 ξ → (∀ l, WittSubspaceNs1056 ArtinGaloisStruct462 ξ (η l)) → ∃ a : ℕ, 0 < a ∧ a ≤ T ^ c ∧ ∀ p q,
    a * (p + N).choose N ≤ finrank ArtinGaloisStruct462 (MatrixLinearNs2108 ArtinGaloisStruct462 ξ η p a) ∧
      finrank ArtinGaloisStruct462 (MatrixLinearNs2108 ArtinGaloisStruct462 ξ η p q) ≤ a * (p + (q + 1) * T ^ c + N).choose N
def IsMvpolyPolySumExistsPred24 (B : ℕ → ℕ) : Prop := ∀ N, ∃ c ≤ B N, ∀ (K : Type) [Field K] [CharZero K] (s : ℕ) (F : Fin (N + 1) → MvPolynomial (Fin (N + 1)) K),
  2 ≤ s → (∀ i, (F i).IsHomogeneous s) → (∀ x : Fin (N + 1) → AlgebraicClosure K, (∀ i, aeval x (F i) = 0) → x = 0) →
  ∀ (m : ℕ) (G : MvPolynomial (Fin (N + 1)) K), s ^ c ≤ m → G.IsHomogeneous (m + s) →
    ∃ A : Fin (N + 1) → MvPolynomial (Fin (N + 1)) K, (∀ i, (A i).IsHomogeneous m) ∧ G = ∑ i, A i * F i

section
open MvPolynomial Module Set
open PolynomialRingsNs (ArtinGaloisStruct462)
open ArtinGaloisNs3042 (polyIdealPrimeDef Over valDef_34)
open IntermediateField (adjoin)
variable {k Ω Ω' ι σ τ : Type} [Field k] [Field Ω] [Field Ω'] [Algebra k Ω] [Algebra k Ω']
variable [Fintype ι] {S : Set (MvPolynomial ι k)} {T : ℕ}
theorem card_eq_lem_362 : MvpolyPolyCardStruct66 (fun x => 2 * x + 2 * x) := fun ι _ => ⟨2 * Fintype.card ι + 2 * Fintype.card ι, le_rfl, fun T S Ω _ _ z hT hS hz => by
  obtain ⟨s, r, s1, s2, witt_subspace_eq_lem_2272, witt_subspace_eq_lem_3180⟩ := card_dvd_lem (matrix_linear_iff_lem.1 hz) (fun r => r.totalDegree ≤ T ^ (2 * Fintype.card ι)) fun Q hQ hn => by
    obtain ⟨L, _, _, _, z', rfl⟩ := ArtinGaloisNs3042.D.core_arithmetic_nonempty_lem hQ.1.1
    rw [← ArtinGaloisNs3042.PolynomialRingsNs1896.ideal_mem_lem_218 (IsScalarTower.toAlgHom ArtinGaloisStruct462 Ω (AlgebraicClosure Ω)) z] at hn ⊢
    exact core_arithmetic_prop_lem_2 hT hS (matrix_linear_iff_lem.2 hQ) hn
  refine ⟨_, (totalDegree_finsetProd _ _).trans ((Finset.sum_le_card_nsmul _ _ _ s2).trans ?_), mt prime_iff_lem_40.2 witt_subspace_eq_lem_2272,
    fun a ha h => witt_subspace_eq_lem_3180 _ (RingHom.ker_isPrime _) (Ideal.span_le.2 ha) (mt prime_iff_lem_40.1 h)⟩
  rw [pow_add]
  exact Nat.mul_le_mul_right _ (card_le_of_mvpoly_poly_lem_4 hT hS s s1)⟩
theorem card_eq_lem_264 : MvpolyPolyCardStruct20 (fun x => 2 * x) := fun ι κ _ _ => ⟨2 * Fintype.card ι, le_rfl, fun T S Ω _ _ z q hT hS hz hq hn => by
  classical
  obtain ⟨J, -, mvpolyPolyDef_950, core_arithmetic_eq_lem_9840⟩ := sum_exists_lem (k := ArtinGaloisStruct462) (fun i => aeval z (q i)) (J := ∅) algebraicIndependent_empty_type
  obtain ⟨l, hl⟩ : ∃ l, l ∉ J := by
    by_contra! h
    exact hn (mvpolyPolyDef_950.comp (fun a => ⟨a, h a⟩) fun _ _ e => congrArg Subtype.val e)
  obtain ⟨I, i0, core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850⟩ := sum_exists_lem (k := ArtinGaloisStruct462) (fun a : J ⊕ ι => aeval z (Sum.elim (fun j : J => q j) X a))
    (J := Finset.univ.map .inl) (ideal_iff_of_mvpoly_poly_lem_4.2 (le_trans (by rw [Fintype.card_coe, Finset.card_map, Finset.card_univ]) ((ideal_iff_of_mvpoly_poly_lem_4.1 mvpolyPolyDef_950).trans (finrank_le_lem_280 fun a => artin_galois_le_lem_670
      (fun b : Finset.univ.map (Function.Embedding.inl : J ↪ J ⊕ ι) => aeval z (Sum.elim (fun j : J => q j) X b.1))
        ⟨.inl a, by simp⟩))))
  obtain ⟨R, r1, r2, matrix_linear_le_lem_238⟩ := mvpoly_poly_irred_iff_lem_2 (by omega) hS (fun o : Option I => o.elim (q l) fun b => Sum.elim (fun j : J => q j) X b.1)
    (by
      rintro (_ | ⟨b | b, _⟩)
      exacts [hq _, hq _, (totalDegree_X b).trans_le (by omega)]) hz core_arithmetic_le_lem_4728 fun i => by simpa using core_arithmetic_le_lem_2850 (.inr i)
  let f : Option J → Option I := Option.map fun j => ⟨.inl j, i0 (by simp)⟩
  have artin_galois_mem_lem_526 : Function.Injective f := Option.map_injective fun _ _ e => Sum.inl_injective (congrArg Subtype.val e)
  obtain ⟨P, p1, p0⟩ : ∃ P : MvPolynomial (Option J) ArtinGaloisStruct462,
      aeval (fun o : Option J => o.elim (aeval z (q l)) fun j => aeval z (q j)) P = 0 ∧ P ≠ 0 := by
    by_contra! h
    exact (AlgebraicIndependent.option_iff.1 (algebraicIndependent_iff.2 h)).2 (core_arithmetic_eq_lem_9840 l)
  obtain ⟨R', rfl⟩ := exists_rename_eq_of_vars_subset_range R f artin_galois_mem_lem_526 fun a ha => by_contra fun n =>
    mem_vars_iff_degreeOf_ne_zero.1 ha (Nat.le_zero.1 ((deg_le_of_mvpoly_poly_lem_24 ((matrix_linear_le_lem_238 (rename f P)).1 (by
      rw [aeval_rename, ← p1]; congr 2; funext o; cases o <;> rfl)) (fun e => p0 (rename_injective _ artin_galois_mem_lem_526
        (e.trans (map_zero _).symm))) a).trans_eq (deg_eq_zero_of_mvpoly_poly_lem _ _ fun b e => n ⟨b, e⟩)))
  refine ⟨rename (fun o : Option I => o.elim l fun b => Sum.elim (↑) (fun _ => l) b.1) (rename f R'), fun e => r1.ne_zero ?_,
    (totalDegree_rename_le _ _).trans (r2.trans (artin_galois_le_of_nat_deg_lem hT _)), ?_⟩
  · rw [rename_rename] at e
    rw [rename_injective _ ?_ (e.trans (map_zero _).symm), map_zero]
    rintro (_ | a) (_ | b) h
    exacts [rfl, (hl ((show l = b from h) ▸ b.2)).elim, (hl ((show a = l from h) ▸ a.2)).elim, congrArg some (Subtype.ext h)]
  · rw [← (matrix_linear_le_lem_238 _).2 dvd_rfl, aeval_rename, aeval_rename, aeval_rename]
    congr 2; funext o; cases o <;> rfl⟩
theorem ideal_prime_card_eq_lem : MvpolyPolyIdealStruct152 (fun x => 2 * x) := fun ι _ => ⟨2 * Fintype.card ι, le_rfl, fun T S hT hS =>
  ⟨((Ideal.span S).finite_minimalPrimes_of_isNoetherianRing _).toFinset, card_le_of_mvpoly_poly_lem_4 hT hS _ (by simp),
    fun Ω _ _ z hz => (Finite.mem_toFinset _).2 (matrix_linear_iff_lem.1 hz), fun a ha => by
      haveI : (polyIdealPrimeDef ArtinGaloisStruct462 a).IsPrime := RingHom.ker_isPrime _
      obtain ⟨Q, hQ, le⟩ := Ideal.exists_minimalPrimes_le (J := polyIdealPrimeDef ArtinGaloisStruct462 a) (Ideal.span_le.2 ha)
      obtain ⟨L, _, _, _, z, rfl⟩ := ArtinGaloisNs3042.D.core_arithmetic_nonempty_lem hQ.1.1
      exact ⟨L, _, _, ‹_›, z, matrix_linear_iff_lem.2 hQ, le⟩⟩⟩
theorem card_eq_lem_334 : MvpolyPolyCardStruct68 (fun x => 2 * (2 * (x + 1))) := fun ι κ _ _ => ⟨2 * (2 * (Fintype.card ι + 1)), le_rfl, fun T S Ω _ _ z e q hT hS hz ha hq _ => by
  classical
  choose r r1 r2 matrix_linear_le_lem_238 using fun o : Option ι => core_arithmetic_ne_zero_lem_692 hT hS hz e ha (g := o.elim q X) (a := o.elim (aeval z q)⁻¹ z)
    (by cases o; exacts [hq, (totalDegree_X _).trans_le (by omega)]) (by cases o <;> simp)
  have d : ∀ s : Finset (Option ι), (∏ o ∈ s, r o).totalDegree + T ^ (2 * Fintype.card ι) ≤ T ^ (2 * (2 * (Fintype.card ι + 1))) :=
    fun s => (Nat.add_le_add_right ((totalDegree_finsetProd _ _).trans (Finset.sum_le_card_nsmul _ _ _ fun o _ => r1 o)) _).trans (by
      have := s.card_le_univ
      rw [Fintype.card_option] at this
      rw [smul_eq_mul, ← Nat.succ_mul]
      exact (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) (by omega))).trans (artin_galois_le_of_nat_deg_lem hT _))
  have h : ∀ o : Option ι, CoreArithmeticNs1650 ArtinGaloisStruct462 (z ∘ e) _ (aeval (z ∘ e) (∏ o, r o) * o.elim (aeval z q)⁻¹ z) := fun o => by
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ o), map_mul, mul_assoc]
    exact ((tot_deg_val_eq_of_mvpoly_poly_lem _ le_rfl).mul (matrix_linear_le_lem_238 o)).mono (d _)
  exact ⟨∏ o, r o, (Nat.le_add_right _ _).trans (d _), by rw [map_prod]; exact Finset.prod_ne_zero_iff.2 fun o _ => r2 o,
    fun i => h (some i), by rw [div_eq_mul_inv]; exact h none⟩⟩
theorem card_ncard_eq_lem_4 : IsNcardAbsExistsPred14 (fun N => N + N) := fun N => ⟨Fintype.card (Fin N ⊕ Fin N), (by simp), fun T S Ω _ _ ξ hT hS _ => by
  refine le_trans (encard_le_encard_of_injOn (f := Sum.elim ξ) (fun _ h => ?_) fun _ _ _ _ h => funext fun l => congrFun h (.inr l))
    (prime_spectrum_ideal_norm_ideal_le_lem_2 (by omega) hS (fun a => X (.inl a)) (fun a => (totalDegree_X _).trans_le (by omega)) ξ)
  exact ⟨h.1, by simp only [aeval_X, Sum.elim_inl], Sum.forall.2 ⟨artin_galois_le_lem_670 ξ, h.2⟩⟩⟩
theorem combinatorics_graph_eq_lem_2464 : IsTotDegExistsPred20 (fun N => 4 * (N + N)) := fun N => by
  obtain ⟨c, hcb, hc⟩ := card_eq_lem_264 (Fin N ⊕ Fin N) (Fin N)
  refine ⟨2 * Fintype.card (Fin N ⊕ Fin N) + c, (by simp only [Fintype.card_sum, Fintype.card_fin] at hcb ⊢; omega), fun T S hT hS => ?_⟩
  have key : ∀ e : Fin N → Fin N ⊕ Fin N, ∃ q : PolynomialRingsNs244 N, q ≠ 0 ∧ q.totalDegree ≤ T ^ (2 * Fintype.card (Fin N ⊕ Fin N) + c) ∧
      ∀ Q ∈ (Ideal.span S).minimalPrimes, rename e q ∉ Q → ∀ P, rename e P ∈ Q → P = 0 := fun e => by
    have : ∀ Q ∈ (Ideal.span S).minimalPrimes, ∃ q : PolynomialRingsNs244 N, q ≠ 0 ∧ q.totalDegree ≤ T ^ c ∧
        (rename e q ∉ Q → ∀ P, rename e P ∈ Q → P = 0) := fun Q hQ => by
      obtain ⟨L, _, _, _, z, rfl⟩ := ArtinGaloisNs3042.D.core_arithmetic_nonempty_lem hQ.1.1
      simp only [prime_iff_lem_40, aeval_rename]
      by_cases i : CoreArithmeticNs146 (z ∘ e)
      · exact ⟨1, one_ne_zero, by simp, fun _ => algebraicIndependent_iff.1 i⟩
      · obtain ⟨q, a, b, d⟩ := hc T S L z (fun a => X (e a)) hT hS (matrix_linear_iff_lem.2 hQ)
          (fun a => (totalDegree_X _).trans_le (by omega)) (by simp only [aeval_X]; exact i)
        simp only [aeval_X] at d
        exact ⟨q, a, b, fun n => (n d).elim⟩
    choose! q witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 matrix_linear_ne_zero_lem_334 using this
    have f := (Ideal.span S).finite_minimalPrimes_of_isNoetherianRing _
    refine ⟨∏ Q ∈ f.toFinset, q Q, Finset.prod_ne_zero_iff.2 fun Q hQ => witt_subspace_eq_lem_336 Q (f.mem_toFinset.1 hQ), (totalDegree_finsetProd _ _).trans
      ((Finset.sum_le_card_nsmul _ _ _ fun Q hQ => core_arithmetic_exists_lem_182 Q (f.mem_toFinset.1 hQ)).trans ?_), fun Q hQ n => matrix_linear_ne_zero_lem_334 Q hQ fun m => n ?_⟩
    · rw [pow_add]; exact Nat.mul_le_mul_right _ (card_le_of_mvpoly_poly_lem_4 hT hS _ (by simp))
    · rw [map_prod]; exact Ideal.prod_mem _ (f.mem_toFinset.2 hQ) m
  obtain ⟨q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334⟩ := key .inl
  obtain ⟨q', h_step_hyp_16214, h_step_hyp_21878, h_le_hyp_13100⟩ := key .inr
  refine ⟨q, q', witt_subspace_eq_lem_336, h_step_hyp_16214, core_arithmetic_exists_lem_182, h_step_hyp_21878, fun a b h ha hb => ?_⟩
  haveI : (polyIdealPrimeDef ArtinGaloisStruct462 (Sum.elim a b)).IsPrime := RingHom.ker_isPrime _
  obtain ⟨Q, hQ, le⟩ := Ideal.exists_minimalPrimes_le (J := polyIdealPrimeDef ArtinGaloisStruct462 (Sum.elim a b)) (Ideal.span_le.2 h)
  obtain ⟨L, _, _, _, z, rfl⟩ := ArtinGaloisNs3042.D.core_arithmetic_nonempty_lem hQ.1.1
  refine ⟨L, _, _, ‹_›, z ∘ .inl, z ∘ .inr, algebraicIndependent_iff.2 fun P hP => matrix_linear_ne_zero_lem_334 _ hQ (fun m => ha ?_) P ?_,
    algebraicIndependent_iff.2 fun P hP => h_le_hyp_13100 _ hQ (fun m => hb ?_) P ?_, ?_⟩
  · have := prime_iff_lem_40.1 (le m)
    rwa [aeval_rename] at this
  · rwa [prime_iff_lem_40, aeval_rename]
  · have := prime_iff_lem_40.1 (le m)
    rwa [aeval_rename] at this
  · rwa [prime_iff_lem_40, aeval_rename]
  · rw [Sum.elim_comp_inl_inr]; exact ⟨(matrix_linear_iff_lem.2 hQ).1, le⟩
end

section
open MvPolynomial Module
open PolynomialRingsNs (ArtinGaloisStruct462)
open ArtinGaloisNs3042 (polyIdealPrimeDef Over valDef_34)
open ArtinGaloisNs3042.D ArtinGaloisNs3042.PolynomialRingsNs1896 Set
open IntermediateField (adjoin subset_adjoin)
variable {N : ℕ} {Ω : Type} [Field Ω] [Algebra ArtinGaloisStruct462 Ω]
theorem combinatorics_graph_eq_lem_3178 : IsCombinatoricsGraphExistsPred28 (fun N => (2 * (2 * (N + N + 1)) + 1) * (N + N)) := fun N => by
  classical
  obtain ⟨c, hcb, int⟩ := card_eq_lem_334 (Fin N ⊕ Fin N) (Fin N ⊕ Fin N)
  refine ⟨(c + 1) * Fintype.card (Fin N ⊕ Fin N), (by simp only [Fintype.card_sum, Fintype.card_fin] at hcb ⊢; exact Nat.mul_le_mul_right _ (by omega)), fun T S Φ Ω _ _ _ ξ η E h d n t m al polynomial_rings_mem_lem_312 ⟨l₀, h₀⟩ => ?_⟩
  have fr : ∀ i, Φ.matrix_linear_exists_lem_20 (artinGaloisDef_8 η) i = artinGaloisDef_8 (arithmeticAction Φ η) i * den Φ η := fun i => by
    cases i using Fin.cases
    exacts [(one_mul _).symm, (div_mul_cancel₀ _ n).symm]
  have witt_subspace_eq_lem_2366 : range (arithmeticAction Φ η) ⊆ core_arithmetic_eq_lem_154 (range η) := range_subset_iff.2 fun l => matrix_linear_subset_lem_32
    (mvpoly_poly_abs_ne_zero_lem_6 (a := η) (fun s => subset_adjoin _ _ (mem_range_self s)) (fun _ => Φ) 0 1 l)
  generalize arithmeticAction Φ η = ζ at t polynomial_rings_mem_lem_312 h₀ fr witt_subspace_eq_lem_2366
  obtain ⟨A, -, hA⟩ := (toFinite {A : Set (Fin N) | ¬ range ζ ⊆ core_arithmetic_eq_lem_154 (range ξ ∪ ζ '' A)}).exists_le_maximal (a := ∅)
    fun k => h₀ (matrix_linear_iff_lem_780.1 (by simpa using k (mem_range_self l₀)))
  obtain ⟨l, hl⟩ := not_forall.1 (mt range_subset_iff.2 hA.1)
  have h1 : range ζ ⊆ core_arithmetic_eq_lem_154 (range ξ ∪ ζ '' insert l A) := by_contra fun k =>
    hl (polynomial_rings_iff_lem_288 _ (.inr ⟨l, hA.2 k (subset_insert _ _) (mem_insert _ _), rfl⟩))
  obtain ⟨s, hs⟩ : ∃ s, η s ∉ core_arithmetic_eq_lem_154 (E ∪ ζ '' A) := not_forall.1 fun k => hl (artin_galois_subset_lem_14 (union_subset
    (fun x hx => matrix_linear_subset_lem_88 subset_union_left (matrix_linear_iff_lem_780.2 (al x hx))) (subset_union_right.trans (polynomial_rings_iff_lem_288 _)))
      (artin_galois_subset_lem_14 (range_subset_iff.2 k) (witt_subspace_eq_lem_2366 (mem_range_self l))))
  have hx : Transcendental (adjoin ArtinGaloisStruct462 (E ∪ ζ '' A)) (η s) := fun k =>
    hs (matrix_linear_iff_lem_780.2 (IntermediateField.isAlgebraic_adjoin_iff.1 k))
  have core_arithmetic_eq_lem_15772 : E ≤ adjoin ArtinGaloisStruct462 (E ∪ ζ '' A) := fun x hx => subset_adjoin _ _ (.inl hx)
  obtain ⟨e, e1, e2⟩ : ∃ e : Fin N ⊕ Fin N → Fin N ⊕ Fin N, range (Sum.elim ξ ζ) ⊆ core_arithmetic_eq_lem_154 (range (Sum.elim ξ ζ ∘ e)) ∧
      ∀ i, Sum.elim ξ ζ (e i) ∈ adjoin ArtinGaloisStruct462 (E ∪ ζ '' A) ∨ Sum.elim ξ ζ (e i) = ζ l := by
    refine ⟨Sum.map id fun i => if i ∈ A then i else l, ?_, ?_⟩
    · rw [Sum.elim_comp_map, Sum.elim_range, Sum.elim_range]
      refine union_subset (subset_union_left.trans (polynomial_rings_iff_lem_288 _)) (h1.trans (matrix_linear_subset_lem_88 (union_subset_union_right _ ?_)))
      rintro _ ⟨i, rfl | hi, rfl⟩
      · exact ⟨i, by simp⟩
      · exact ⟨i, by simp [hi]⟩
    · rintro (i | i)
      · exact .inl (core_arithmetic_eq_lem_15772 (m i))
      · by_cases k : i ∈ A
        · exact .inl (subset_adjoin _ _ (.inr ⟨i, k, by simp [k]⟩))
        · exact .inr (by simp [k])
  generalize adjoin ArtinGaloisStruct462 (E ∪ ζ '' A) = κ at hx core_arithmetic_eq_lem_15772 e2
  obtain ⟨r, -, r2, matrix_linear_le_lem_238, matrix_linear_le_lem_1950⟩ := int T S Ω _ e 1 h d t (fun i => matrix_linear_iff_lem_780.1 (e1 ⟨i, rfl⟩)) (by simp) (by simp)
  have CoreArithmeticNs646 : 0 < T ^ (c + 1) := by positivity
  have D1 : T ^ c ≤ T ^ (c + 1) := polynomial_rings_le_lem_388 h (by omega)
  have D2 : T ≤ T ^ (c + 1) := Nat.le_self_pow (by omega) T
  rw [pow_mul]
  generalize T ^ (c + 1) = D at CoreArithmeticNs646 D1 D2
  haveI : IsScalarTower ArtinGaloisStruct462 (adjoin κ (range ![ζ l ^ D])) Ω := .of_algebraMap_eq fun _ => rfl
  obtain ⟨f1, f2⟩ := finrank_card_le_of_mvpoly_poly_lem CoreArithmeticNs646 (fun q a => (d q a).trans D2) (fun i => X (e i) ^ D) (fun i => (totalDegree_X_pow _ _).le) t
    (fun i => matrix_linear_iff_lem_780.1 (artin_galois_subset_lem_14 (range_subset_iff.2 fun a => matrix_linear_iff_lem_780.2 (IsAlgebraic.of_pow CoreArithmeticNs646 (matrix_linear_iff_lem_780.1
      (polynomial_rings_iff_lem_288 _ (mem_range.2 ⟨a, by simp⟩))))) (e1 ⟨i, rfl⟩))) (adjoin κ (range ![ζ l ^ D])) fun a => by
      rw [map_pow, aeval_X]
      rcases e2 a with k | k
      · exact ⟨⟨_, IntermediateField.algebraMap_mem _ (⟨_, pow_mem k D⟩ : κ)⟩, rfl⟩
      · exact ⟨⟨_, subset_adjoin _ _ (mem_range_self (f := ![ζ l ^ D]) 0)⟩, by rw [k]; rfl⟩
  refine (finrank_le_of_val_lem (u := ζ l ^ D) hx (div_ne_zero r2 n) fun O hO j hj => ?_).trans (le_trans ?_ f2)
  · have o : Over ArtinGaloisStruct462 O := fun a => hO (algebraMap ArtinGaloisStruct462 κ a)
    have v1 : max 1 (valDef_34 O (Sum.elim ξ ζ ∘ e)) ^ T ^ c ≤ max 1 (O.valuation (ζ l ^ D)) := by
      refine (pow_le_pow_left' (b := max 1 (O.valuation (ζ l))) (max_le (le_max_left _ _) (Finset.sup_le fun a _ => ?_)) _).trans
        ((pow_le_pow_right' (le_max_left _ _) D1).trans ?_)
      · rcases e2 a with k | k
        · exact le_max_of_le_left ((O.valuation_le_one_iff _).2 (hO ⟨_, k⟩))
        · exact le_max_of_le_right (congrArg O.valuation k).le
      · rcases le_total 1 (O.valuation (ζ l)) with k | k <;> simp [k]
    refine sum_le_lem_1416 Φ η O o _ _ (fun i => le_trans ?_ v1) s hj
    rw [fr, mul_comm (artinGaloisDef_8 ζ i), ← mul_assoc, div_mul_cancel₀ _ n]
    cases i using Fin.cases
    · simpa [artinGaloisDef_8] using matrix_linear_le_lem_1950 O o
    · exact matrix_linear_le_lem_238 (.inr _) O o
  · rw [IntermediateField.relfinrank_eq_finrank_of_le (IntermediateField.adjoin.mono _ _ _ subset_union_left)]
    refine IntermediateField.finrank_le_of_le_right ?_
    have witt_subspace_eq_lem_2366 : ∀ i, Sum.elim ξ ζ i ∈ ((adjoin (adjoin κ (range ![ζ l ^ D])) (range (Sum.elim ξ ζ))).restrictScalars
      κ).restrictScalars ArtinGaloisStruct462 := fun i => (IntermediateField.mem_restrictScalars ArtinGaloisStruct462).2
        ((IntermediateField.mem_restrictScalars κ).2 (subset_adjoin _ _ (mem_range_self i)))
    generalize adjoin (adjoin κ (range ![ζ l ^ D])) (range (Sum.elim ξ ζ)) = G at witt_subspace_eq_lem_2366
    have h_mem_hyp_1502 : ∀ i, η i ∈ (G.restrictScalars κ).restrictScalars ArtinGaloisStruct462 := fun i => sup_le (fun x hx =>
      (G.restrictScalars κ).algebraMap_mem ⟨x, core_arithmetic_eq_lem_15772 hx⟩) (IntermediateField.adjoin_le_iff.2
        (range_subset_iff.2 fun a => witt_subspace_eq_lem_2366 (.inr a))) (polynomial_rings_mem_lem_312 i)
    exact fun x hx => (IntermediateField.adjoin_le_iff (T := G.restrictScalars κ)).2 (union_subset
      (fun y hy => G.algebraMap_mem ⟨y, subset_adjoin _ _ hy⟩) (range_subset_iff.2 fun j => mul_mem (S := IntermediateField ArtinGaloisStruct462 Ω)
        (div_mem (polynomial_rings_mem_of_mvpoly_poly_lem_102 (fun a => witt_subspace_eq_lem_2366 (e a)) r) (by rw [den, ← ideal_eq_zero_lem_10]; exact polynomial_rings_mem_of_mvpoly_poly_lem_102 h_mem_hyp_1502 _)) (pow_mem (h_mem_hyp_1502 s) _))) hx
theorem combinatorics_graph_eq_lem_2216 : IsFinrankExistsPred140 (fun N => 2 * (2 * (N + N + 1)) + (N + N)) := fun N => by
  obtain ⟨c, hcb, int⟩ := card_eq_lem_334 (Fin N ⊕ Fin N) (Fin N)
  refine ⟨c + Fintype.card (Fin N ⊕ Fin N), (by simp only [Fintype.card_sum, Fintype.card_fin] at hcb ⊢; omega), fun T S Ω' _ _ val_fld_48 η' h d t i al => ?_⟩
  obtain ⟨Ω, _, _, _, φ⟩ : ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra ArtinGaloisStruct462 Ω) (_ : IsAlgClosed Ω), Nonempty (Ω' →ₐ[ArtinGaloisStruct462] Ω) :=
    ⟨AlgebraicClosure Ω', _, _, inferInstance, ⟨IsScalarTower.toAlgHom _ _ _⟩⟩
  obtain ⟨φ⟩ := φ
  have e : ∀ p q, finrank ArtinGaloisStruct462 (MatrixLinearNs2108 ArtinGaloisStruct462 val_fld_48 η' p q) = finrank ArtinGaloisStruct462 (MatrixLinearNs2108 ArtinGaloisStruct462 (φ ∘ val_fld_48) (φ ∘ η') p q) := fun p q => by
    refine (Submodule.equivMapOfInjective φ.toLinearMap φ.injective _).finrank_eq.trans (congrArg
      (fun U : Submodule ArtinGaloisStruct462 Ω => finrank ArtinGaloisStruct462 U) ((Submodule.map_span _ _).trans (congrArg _ (Set.ext fun x => ?_))))
    simp only [schemes_curves_eq_of_mvpoly_poly_lem, ← map_mul]
    exact ⟨fun ⟨_, ⟨A, B, a, b, c⟩, k⟩ => ⟨A, B, a, b, c ▸ k.symm⟩, fun ⟨A, B, a, b, c⟩ => ⟨_, ⟨A, B, a, b, rfl⟩, c.symm⟩⟩
  simp only [e]
  replace t := t.map φ
  rw [Sum.comp_elim] at t
  replace i := i.map' φ.injective
  replace al : ∀ l, WittSubspaceNs1056 ArtinGaloisStruct462 (φ ∘ val_fld_48) ((φ ∘ η') l) := fun l => (al l).map φ
  generalize φ ∘ val_fld_48 = ξ at t i al
  generalize φ ∘ η' = η at t al
  have h_step_hyp_47316 : ∀ s, WittSubspaceNs1056 ArtinGaloisStruct462 ξ (Sum.elim ξ η s) := by rintro (l | l); exacts [artin_galois_le_lem_670 ξ l, al l]
  obtain ⟨r, r1, r2, matrix_linear_le_lem_238, -⟩ := int T S Ω _ Sum.inl 1 h d t h_step_hyp_47316 (by simp) (by simp)
  obtain ⟨f1, f2⟩ := finrank_card_le_of_mvpoly_poly_lem (by omega) d (fun l => X (.inl l)) (fun l => (totalDegree_X _).trans_le (by omega)) t
    (by simp only [aeval_X]; exact h_step_hyp_47316) (adjoin ArtinGaloisStruct462 (range ξ)) fun l => ⟨⟨_, subset_adjoin _ _ (mem_range_self l)⟩,
      (aeval_X (Sum.elim ξ η) (.inl l)).symm⟩
  have le : adjoin (adjoin ArtinGaloisStruct462 (range ξ)) (range η) ≤ _ := IntermediateField.adjoin.mono _ _ _ (core_arithmetic_le_lem_14 ξ η)
  haveI := Module.Finite.of_injective (IntermediateField.inclusion le).toLinearMap (IntermediateField.inclusion_injective le)
  have a1 := (IntermediateField.finrank_le_of_le_right le).trans f2
  have k := matrix_linear_le_of_finrank_tot_deg_lem (η := η) i r1 r2 (fun l => matrix_linear_le_lem_238 (.inr l)) rfl
  refine ⟨_, finrank_pos, a1.trans (polynomial_rings_le_lem_388 h (by omega)), fun p q => ⟨?_, (finrank_le_of_rank_le (k p q).2).trans
    (Nat.mul_le_mul_left _ (Nat.choose_le_choose _ ?_))⟩⟩
  · exact (Cardinal.toNat_natCast _).ge.trans (Cardinal.toNat_le_toNat (k p 0).1 ((k p _).2.trans_lt Cardinal.natCast_lt_aleph0))
  · have := core_arithmetic_eq_lem_826 h (le_refl (T ^ c)) a1 le_rfl
    have := Nat.mul_le_mul_right q (polynomial_rings_le_lem_388 h (c.le_add_right (Fintype.card (Fin N ⊕ Fin N))))
    nlinarith
end
end
end ArtinGaloisNs2890.K.CombinatoricsGraphNs6

namespace ArtinGaloisNs2890.X.CombinatoricsGraphNs6
open MvPolynomial Module Finset
open NumberField Height ArtinGaloisNs2890.K
variable {K : Type} [Field K] {N s : ℕ}
noncomputable section
theorem combinatorics_graph_eq_lem_4630 : ArtinGaloisNs2890.K.CombinatoricsGraphNs6.IsMvpolyPolySumExistsPred24 (fun N => 3 * (N + 1)) := fun N => ⟨3 * (N + 1), le_rfl, fun K _ _ s F hs h1 h2 m G hm hG => matrixCoeffSumDef ⟨F, h1, h2⟩ (by omega) (by
  have := (Nat.lt_pow_self (n := N + 1) hs).le
  refine le_add_right (le_trans ?_ hm)
  rw [coreArithmeticDef_2492, mul_comm 3, pow_mul, mul_left_comm s, ← pow_succ', pow_three]
  gcongr) hG⟩
end
end ArtinGaloisNs2890.X.CombinatoricsGraphNs6

namespace ArtinGaloisNs2890.K.CombinatoricsGraphNs6
open ArtinGaloisNs2890.X.CombinatoricsGraphNs6
theorem combinatorics_graph_eq_lem_1974 : MvpolyPolyCardStruct56 := fun ι _ =>
  (card_eq_lem_362 ι).imp fun c h => ⟨h.1.trans (PolynomialRingsNs1172.CombinatoricsGraphNs6.mvpoly_poly_le_lem_332 20 (by norm_num) (by beta_reduce; nlinarith)), h.2⟩
theorem combinatorics_graph_eq_lem_2558 : MvpolyPolyCardStruct18 := fun ι κ _ _ =>
  (card_eq_lem_264 ι κ).imp fun c h => ⟨h.1.trans (PolynomialRingsNs1172.CombinatoricsGraphNs6.mvpoly_poly_le_lem_332 20 (by norm_num) (by beta_reduce; nlinarith)), h.2⟩
theorem combinatorics_graph_eq_lem_5334 : MvpolyPolyIdealStruct74 := fun ι _ =>
  (ideal_prime_card_eq_lem ι).imp fun c h => ⟨h.1.trans (PolynomialRingsNs1172.CombinatoricsGraphNs6.mvpoly_poly_le_lem_332 20 (by norm_num) (by beta_reduce; nlinarith)), h.2⟩
theorem combinatorics_graph_eq_lem_1444 : MvpolyPolyCardStruct30 := fun ι κ _ _ =>
  (card_eq_lem_334 ι κ).imp fun c h => ⟨h.1.trans (PolynomialRingsNs1172.CombinatoricsGraphNs6.mvpoly_poly_le_lem_332 20 (by norm_num) (by beta_reduce; nlinarith)), h.2⟩
theorem combinatorics_graph_eq_lem_5450 : IsNcardAbsExistsPred44 := fun N =>
  (card_ncard_eq_lem_4 N).imp fun c h => ⟨h.1.trans (PolynomialRingsNs1172.CombinatoricsGraphNs6.mvpoly_poly_le_lem_332 20 (by norm_num) (by beta_reduce; nlinarith)), h.2⟩
theorem combinatorics_graph_eq_lem_3118 : IsTotDegExistsPred := fun N =>
  (combinatorics_graph_eq_lem_2464 N).imp fun c h => ⟨h.1.trans (PolynomialRingsNs1172.CombinatoricsGraphNs6.mvpoly_poly_le_lem_332 20 (by norm_num) (by beta_reduce; nlinarith)), h.2⟩
theorem combinatorics_graph_eq_lem_1774 : IsArtinGaloisExistsPred248 := fun N =>
  (combinatorics_graph_eq_lem_3178 N).imp fun c h => ⟨h.1.trans (PolynomialRingsNs1172.CombinatoricsGraphNs6.mvpoly_poly_le_lem_332 20 (by norm_num) (by beta_reduce; nlinarith)), h.2⟩
theorem combinatorics_graph_eq_lem_3592 : IsFinrankExistsPred42 := fun N =>
  (combinatorics_graph_eq_lem_2216 N).imp fun c h => ⟨h.1.trans (PolynomialRingsNs1172.CombinatoricsGraphNs6.mvpoly_poly_le_lem_332 20 (by norm_num) (by beta_reduce; nlinarith)), h.2⟩
theorem combinatorics_graph_eq_lem_4174 : IsMvpolyPolySumExistsPred14 := fun N =>
  (combinatorics_graph_eq_lem_4630 N).imp fun c h => ⟨h.1.trans (PolynomialRingsNs1172.CombinatoricsGraphNs6.mvpoly_poly_le_lem_332 20 (by norm_num) (by beta_reduce; nlinarith)), h.2⟩
end ArtinGaloisNs2890.K.CombinatoricsGraphNs6
