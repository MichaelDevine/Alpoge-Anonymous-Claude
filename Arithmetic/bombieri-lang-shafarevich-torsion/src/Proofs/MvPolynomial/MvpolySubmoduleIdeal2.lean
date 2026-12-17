import Proofs.MvPolynomial.MvpolyDetSubmodule

noncomputable section

open MvPolynomial

namespace aux_sym_7646.B.AuxNs335

variable {N d c : ℕ} {J A B : Type} [CommRing A] [CommRing B]

abbrev aux_sym_5412 (N d : ℕ) : Type := (Finset.univ : Finset (Fin N)).finsuppAntidiag d
abbrev U (J : Type) (N d : ℕ) : Type := MvPolynomial (J × aux_sym_5412 N d) ℤ
def aux_sym_251 (d : ℕ) (G : J → aux_sym_123 N A) : U J N d →+* A := eval₂Hom (Int.castRingHom A) fun u => (G u.1).coeff u.2.1
def aux_sym_4243 (x : J × aux_sym_5412 N d → A) (j : J) : aux_sym_123 N A := ∑ α, monomial α.1 (x (j, α))
def aux_sym_4202 (c : ℕ) (G : J → aux_sym_123 N A) : J ⊕ (Fin c → J) × (Fin c → Fin N) → aux_sym_123 N A := Sum.elim G fun p => aux_sym_14 G p.1 p.2

theorem aux_lem_12299 (x : J × aux_sym_5412 N d → A) (j : J) : (aux_sym_4243 x j).IsHomogeneous d := IsHomogeneous.sum _ _ _ fun α _ =>
  isHomogeneous_monomial _ ((Finsupp.degree_eq_sum _).trans (Finset.mem_finsuppAntidiag.1 α.2).1)
theorem eq_of_ring_hom_coeff_lem_4 (f : A →+* B) (x : J × aux_sym_5412 N d → A) {G : J → aux_sym_123 N B} (h : ∀ j, (G j).IsHomogeneous d) (e : ∀ u, f (x u) = (G u.1).coeff u.2.1) : aux_sym_10091 f (aux_sym_4243 x) = G :=
  funext fun j => by
    simp only [aux_sym_10091, aux_sym_4243, map_sum, map_monomial, e]
    rw [Finset.sum_coe_sort _ fun α => monomial α ((G j).coeff α)]
    refine (Finset.sum_subset (fun α m => Finset.mem_finsuppAntidiag.2 ⟨?_, Finset.subset_univ _⟩) fun α _ m => by
      rw [notMem_support_iff.1 m, map_zero]).symm.trans (G j).as_sum.symm
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using h j (mem_support_iff.1 m)
theorem aux_lem_22712 (f : A →+* B) (G : J → aux_sym_123 N A) : aux_sym_251 d (aux_sym_10091 f G) = f.comp (aux_sym_251 d G) := by
  apply MvPolynomial.ringHom_ext <;> intro <;> simp [aux_sym_251, aux_sym_10091, coeff_map]

variable [Fintype J] (k : AuxStruct206)
include k
theorem aux_eq_lem_7844 {G : J → aux_sym_123 N A} (h : ∀ j, (G j).IsHomogeneous d) (j) : map (aux_sym_251 d G) (aux_sym_4202 c (aux_sym_4243 X) j) = aux_sym_4202 c G j := by
  have e : aux_sym_10091 (aux_sym_251 d G) (aux_sym_4243 X) = G := eq_of_ring_hom_coeff_lem_4 _ _ h fun u => by simp [aux_sym_251]
  rcases j with j | p
  · exact congrFun e j
  · exact (((k.gen N _ J (aux_sym_4243 X)).2.2.2 A (aux_sym_251 d G)).2.1 c p.1 p.2).symm.trans (congrArg (aux_sym_14 · p.1 p.2) e)
theorem iff_of_ring_hom_lem_9 {K : Type} [Field K] (φ : A →+* K) {G : J → aux_sym_123 N A} (h : ∀ j, (G j).IsHomogeneous d) (x : Fin N → K) :
    aux_sym_7508 (gen (aux_sym_4202 c (aux_sym_4243 X))) (φ.comp (aux_sym_251 d G)) x ↔ aux_sym_7508 (gen G) φ x ∧ ∀ (ι : Fin c → J) (κ : Fin c → Fin N), eval₂ φ x (aux_sym_14 G ι κ) = 0 := by
  rw [((k.gen N _ _ _).1 K _ x).1, ((k.gen N A J G).1 K φ x).1]
  simp only [← eval₂_map, aux_eq_lem_7844 k h]
  simp only [aux_sym_4202, Sum.forall, Sum.elim_inl, Sum.elim_inr, Prod.forall, and_assoc]

omit k [Fintype J] in
theorem bound {σ : Type} (q : aux_sym_123 N (MvPolynomial σ ℤ)) : ∃ (C : ℝ) (D : ℕ), 0 ≤ C ∧ ∀ (ρ : MvPolynomial σ ℤ →+* ℂ) (R : ℝ) (x : Fin N → ℂ), 1 ≤ R → (∀ u, ‖ρ (X u)‖ ≤ R) →
    (∀ i, ‖x i‖ ≤ R) → ‖eval x (map ρ q)‖ ≤ C * R ^ D := by
  obtain ⟨q, rfl⟩ := (sumRingEquiv ℤ (Fin N) σ).surjective q
  induction q using MvPolynomial.induction_on with
  | C a => exact ⟨‖(a : ℂ)‖, 0, norm_nonneg _, fun ρ R x _ _ _ => by simp⟩
  | add p q hp hq =>
    obtain ⟨C, D, a, h⟩ := hp
    obtain ⟨C', D', a', h'⟩ := hq
    refine ⟨C + C', D + D', add_nonneg a a', fun ρ R x r u v => ?_⟩
    rw [map_add, map_add, map_add, add_mul]
    exact norm_add_le_of_le ((h ρ R x r u v).trans (aux_sym_10729.aux_sym_207.mono r a le_rfl (Nat.le_add_right _ _))) ((h' ρ R x r u v).trans (aux_sym_10729.aux_sym_207.mono r a' le_rfl (Nat.le_add_left _ _)))
  | mul_X p i hp =>
    obtain ⟨C, D, a, h⟩ := hp
    refine ⟨C, D + 1, a, fun ρ R x r u v => ?_⟩
    rw [map_mul, map_mul, map_mul, norm_mul, pow_succ, ← mul_assoc]
    refine mul_le_mul (h ρ R x r u v) ?_ (norm_nonneg _) (by positivity)
    rcases i with i | i
    · exact (congrArg (fun w => ‖eval x (map ρ w)‖) (sumRingEquiv_X_inl ℤ _ σ i)).trans_le (by simpa using v i)
    · exact (congrArg (fun w => ‖eval x (map ρ w)‖) (sumRingEquiv_X_inr ℤ _ σ i)).trans_le (by simpa using u i)

theorem aux_decl_21 (N c d : ℕ) (J : Type) [Fintype J] : ∃ T : Finset (U J N d), (∀ (L : Type) [Field L] (O : ValuationSubring L) (G : J → aux_sym_123 N L), (∀ j, (G j).IsHomogeneous d) →
    ((∃ G₀ : J → aux_sym_123 N O, aux_sym_10091 O.subtype G₀ = G ∧ AuxNs257 c G₀) ↔ (∀ j α, (G j).coeff α ∈ O) ∧ ∃ t : T, O.valuation (aux_sym_251 d G t) = 1)) ∧
    ∃ (B : ℝ) (e : ℕ), 0 < B ∧ ∀ (t : T) (G : J → aux_sym_123 N ℂ) (R : ℝ), (∀ j, (G j).IsHomogeneous d) → 1 ≤ R → (∀ j α, ‖(G j).coeff α‖ ≤ R) → ∀ x ∈ aux_decl_194 G, ‖x‖ = 1 →
      ∃ (ι : Fin c → J) (κ : Fin c → Fin N), ‖aux_sym_251 d G t‖ ≤ B * R ^ e * ‖eval x (aux_sym_14 G ι κ)‖ := by
  obtain ⟨T, hT, eT⟩ := (Submodule.fg_span_iff_fg_span_finset_subset {u : U J N d | u ≠ 0 ∧ ∃ e : ℕ, ∀ l : Fin N, (C u : aux_sym_123 N (U J N d)) * X l ^ e ∈ gen (aux_sym_4202 c (aux_sym_4243 X))}).1
    (IsNoetherian.noetherian (Submodule.span (U J N d) _))
  choose aux_sym_8036 m hm using fun t : T => hT t.2
  refine ⟨T, fun L _ O G hG => ⟨?_, fun ⟨hO, t, aux_sym_6589⟩ => ?_⟩, ?_⟩
  · rintro ⟨G₀, rfl, hR⟩
    have h₀ : ∀ j, (G₀ j).IsHomogeneous d := fun j => (hG j).of_map Subtype.val_injective
    refine ⟨fun j α => by rw [aux_sym_10091, coeff_map]; exact ((G₀ j).coeff α).2, ?_⟩
    obtain ⟨u, e, hu, he⟩ := k.aux_sym_8135 N (U J N d) _ (IsLocalRing.ResidueField O) (aux_sym_4202 c (aux_sym_4243 X)) (Sum.elim (fun _ => d) fun _ => c * (d - 1))
      ((IsLocalRing.residue O).comp (aux_sym_251 d G₀)) (Sum.forall.2 ⟨aux_lem_12299 X, fun p => (k.gen N _ J (aux_sym_4243 X)).2.2.1 d c (aux_lem_12299 X) p.1 p.2⟩) fun K _ ψ x hx => by
        have hx' := (iff_of_ring_hom_lem_9 k (ψ.comp (IsLocalRing.residue O)) h₀ x).1 hx
        obtain ⟨ι, κ, n⟩ := hR K _ x hx'.1
        exact n (hx'.2 ι κ)
    obtain ⟨t, ht, n⟩ := aux_sym_10729.aux_sym_357 ((IsLocalRing.residue O).comp (aux_sym_251 d G₀)) eT ⟨by rintro rfl; exact hu (map_zero _), e, he⟩ hu
    refine ⟨⟨t, ht⟩, ?_⟩
    rw [aux_lem_22712]
    exact (O.valuation_eq_one_iff (aux_sym_251 d G₀ t)).1 ((IsLocalRing.residue_ne_zero_iff_isUnit _).1 n)
  · obtain ⟨G₀, rfl, h₀⟩ : ∃ G₀ : J → aux_sym_123 N O, aux_sym_10091 O.subtype G₀ = G ∧ ∀ j, (G₀ j).IsHomogeneous d :=
      ⟨aux_sym_4243 fun u => ⟨_, hO u.1 u.2.1⟩, eq_of_ring_hom_coeff_lem_4 _ _ hG fun _ => rfl, aux_lem_12299 _⟩
    rw [aux_lem_22712] at aux_sym_6589
    refine ⟨G₀, rfl, fun K _ φ x hx => not_not.1 fun n => ?_⟩
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hx.1
    have h1 := ((iff_of_ring_hom_lem_9 k φ h₀ x).2 ⟨hx, fun ι κ => not_not.1 fun z => n ⟨ι, κ, z⟩⟩).2 _ (hm t i)
    simp only [eval₂_mul, eval₂_C, eval₂_pow, eval₂_X, RingHom.comp_apply] at h1
    exact mul_ne_zero (((O.valuation_eq_one_iff (aux_sym_251 d G₀ t)).2 aux_sym_6589).map φ).ne_zero (pow_ne_zero _ hi) h1
  choose q hq using fun (t : T) (i : Fin N) => Ideal.mem_span_range_iff_exists_fun.1 (hm t i)
  choose C D hC h using fun p : (T × Fin N) × (J ⊕ (Fin c → J) × (Fin c → Fin N)) => bound (q p.1.1 p.1.2 p.2)
  have s0 := Finset.sum_nonneg fun p (_ : p ∈ Finset.univ) => hC p
  refine ⟨∑ p, C p + 1, ∑ p, D p, by linarith, fun t G R hG hR hc x hx hx1 => ?_⟩
  obtain ⟨i, hi⟩ : ∃ i, 1 ≤ ‖x i‖ := not_not.1 fun n => hx1.not_lt ((pi_norm_lt_iff zero_lt_one).2 fun i => not_le.1 fun l => n ⟨i, l⟩)
  have key := congrArg (fun w => eval x (map (aux_sym_251 d G) w)) (hq t i)
  simp only [map_sum, map_mul, map_C, map_pow, map_X, eval_C, eval_X, aux_eq_lem_7844 k hG] at key
  have : Nonempty ((Fin c → J) × (Fin c → Fin N)) := not_isEmpty_iff.1 fun E => by
    have : IsEmpty (J ⊕ (Fin c → J) × (Fin c → Fin N)) := ⟨fun j => j.elim (fun β => E.false (fun _ => β, fun _ => i)) E.false⟩
    have h0 := hq t i
    rw [Finset.univ_eq_empty, Finset.sum_empty, C_mul_X_pow_eq_monomial] at h0
    exact aux_sym_8036 t (monomial_eq_zero.1 h0.symm)
  obtain ⟨π, hπ⟩ := Finite.exists_max fun π : (Fin c → J) × (Fin c → Fin N) => ‖eval x (aux_sym_14 G π.1 π.2)‖
  have hG' : ∀ j, ‖eval x (aux_sym_4202 c G j)‖ ≤ ‖eval x (aux_sym_14 G π.1 π.2)‖ := Sum.forall.2 ⟨fun j => (norm_eq_zero.2 (hx.2 j)).trans_le (norm_nonneg _), hπ⟩
  refine ⟨π.1, π.2, (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ (n := m t) hi)).trans ?_⟩
  rw [← norm_pow, ← norm_mul, ← key]
  refine (norm_sum_le_of_le _ fun j _ => norm_mul_le_of_le ((h ((t, i), j) _ R x hR (fun u => by simpa [aux_sym_251] using hc u.1 u.2.1) fun l =>
    ((norm_le_pi_norm x l).trans hx1.le).trans hR).trans (aux_sym_10729.aux_sym_207.mono hR (hC _) le_rfl (Finset.single_le_sum (fun p _ => Nat.zero_le (D p)) (Finset.mem_univ _)))) (hG' j)).trans ?_
  rw [← Finset.sum_mul, ← Finset.sum_mul]
  gcongr
  rw [Fintype.sum_prod_type]
  exact (Finset.single_le_sum (fun p _ => Finset.sum_nonneg fun j _ => hC (p, j)) (Finset.mem_univ (t, i))).trans (le_add_of_nonneg_right zero_le_one)

end aux_sym_7646.B.AuxNs335
