import Proofs.General.AuxDefs8
import Proofs.IntermediateField.IntermediateFieldMatrixDetEq
import Proofs.IntermediateField.IntermediateFieldDerivationMatrixEq5
import Proofs.Derivation.DerivationMvpolyRingHomLe
import Proofs.Ideal.IdealRingHomAlgHomIff
set_option autoImplicit false

noncomputable section
open MvPolynomial Filter aux_sym_4033 aux_sym_7646.DerivationMvpolyNs27 aux_sym_7646.B aux_sym_7646.B.AuxNs2729 IntermediateField aux_sym_5167.AuxNs5216
namespace aux_sym_7646.D

theorem aux_lem_22796 : AuxStruct3 → finsetDef_4 → derivationDef_4 → AuxNs2209 → derivationMatrixDetDef_18 := by
  intro aux_sym_6542 cp aux_sym_4565 hp K ι _ _ _ s p m x ψ τ f _ aux_sym_5436 _ hF δ du
  classical
  have aux_sym_4870 : ∀ D : Fin p → Derivation ℚ K K, (∀ a b, D a (τ b) = if a = b then 1 else 0) → ∀ u ∈ adjoin ℚ (Set.range τ), ∀ a,
      D a u = δ a u ∧ δ a u ∈ adjoin ℚ (Set.range τ) := fun D d u h a => by
    obtain ⟨c, c1, c2⟩ := aux_sym_918.aux_decl_49 h
    have e : ∀ D : Fin p → Derivation ℚ K K, (∀ a b, D a (τ b) = if a = b then 1 else 0) → D a u = c a := fun D d => by simpa [d] using c2 K (.id K) (D a)
    rw [e D d, e δ du]
    exact ⟨rfl, c1 a⟩
  obtain ⟨J, aux_sym_5952⟩ : ∃ J : {u : Fin p → K // aux_sym_343 δ u ≠ 0 ∧ ∀ i, u i ∈ adjoin ℚ (Set.range τ)} → K, ∀ u, J u = aux_sym_343 δ u := ⟨_, fun _ => rfl⟩
  have aux_sym_9461 : ∀ u, J u ≠ 0 := fun u => (aux_sym_5952 u).trans_ne u.2.1
  have h_step_35441 : ∀ u, J u ∈ adjoin ℚ (Set.range τ) := fun u => by
    rw [aux_sym_5952, aux_sym_343, Matrix.det_apply']
    exact sum_mem fun σ _ => mul_mem (intCast_mem _ _) (prod_mem fun i _ => div_mem (aux_sym_4870 δ du _ (u.2.2 i) _).2 (u.2.2 i))
  have fr : ∀ O : ValuationSubring K, Over ℚ O → ∃ u ξ, ξ ≠ 0 ∧ ξ ∈ O ∧ (∀ a, f * aux_sym_62 τ a / (J u * ξ) ^ m ∈ O) ∧
      (aux_sym_8606 ψ O x → O.valuation ξ < 1 ∨ ∀ i, O.valuation (u.1 i) = 1) := fun O o => by
    obtain ⟨ρ, ⟨q, z, t, z0, e, l⟩, hρ⟩ := hF O o
    obtain ⟨u, D, u1, d1, aux_sym_3336, aux_sym_7167⟩ := aux_sym_4565 ℚ K O _ p _ (Finset.univ.image z) o (IntermediateFieldMatrixNs3.aux_decl_33 τ aux_sym_5436)
    replace d1 : ∀ a i, D a (τ i) = if a = i then 1 else 0 := d1
    obtain ⟨I, n, hI⟩ := IntermediateFieldMatrixNs3.aux_sym_7269 O o (Matrix.of t) (Matrix.of fun i b => D b (z i) / z i) (Matrix.ext fun a b => by
      rw [Matrix.one_apply, Matrix.mul_apply]
      exact ((e (D b) a).symm.trans (d1 b a)).trans (if_congr eq_comm rfl rfl)) ρ l
    rw [← Matrix.det_transpose, show ((Matrix.of fun i b => D b (z i) / z i).submatrix I id).transpose.det = aux_sym_343 D fun i => z (I i) from rfl] at n hI
    obtain ⟨aux_sym_4350, aux_sym_725⟩ := aux_sym_7167 (fun i => z (I i)) fun i => Finset.mem_image_of_mem _ (Finset.mem_univ _)
    rw [show aux_sym_343 D u = aux_sym_343 δ u from congrArg Matrix.det (Matrix.ext fun a i => congrArg (· / u i) (aux_sym_4870 D d1 _ (u1 i) a).1)] at aux_sym_3336 aux_sym_4350 aux_sym_725
    have v0 := O.valuation.pos_iff.2 aux_sym_3336
    refine ⟨⟨u, aux_sym_3336, u1⟩, _, div_ne_zero n aux_sym_3336, (O.valuation_le_one_iff _).1 ((map_div₀ _ _ _).trans_le ((div_le_one₀ v0).2 aux_sym_4350)), fun i => ?_, fun g =>
      or_iff_not_imp_right.2 fun r => (map_div₀ _ _ _).trans_lt ((div_lt_one₀ v0).2 (aux_sym_725 (not_forall.1 r) fun i => (z0 _).2 g))⟩
    rw [aux_sym_5952, mul_div_cancel₀ _ aux_sym_3336]
    exact hI m _ (hρ i)
  have aux_sym_9054 : ∀ (O : ValuationSubring K) u ξ a, ξ ≠ 0 → ξ ∈ O → f * aux_sym_62 τ a / (J u * ξ) ^ m ∈ O → f * aux_sym_62 τ a / J u ^ m ∈ O := fun O u ξ a n r h => by
    have := mul_mem h (pow_mem r m)
    rwa [mul_pow, ← div_div, div_mul_cancel₀ _ (pow_ne_zero m n)] at this
  have lo : AuxNs1402 τ f := IntermediateFieldMatrixNs3.aux_sym_299 _ fun O o => by
    obtain ⟨u, ξ, a, b, c, -⟩ := fr O fun q => o _ (IntermediateField.algebraMap_mem _ q)
    have := mul_mem (aux_sym_9054 O u ξ 0 a b (c 0)) (pow_mem (o _ (h_step_35441 u)) m)
    rwa [div_mul_cancel₀ _ (pow_ne_zero m (aux_sym_9461 u)), show aux_sym_62 τ 0 = 1 from rfl, mul_one] at this
  obtain ⟨L, hL⟩ : ∃ L : Subfield K, ∀ y, y ∈ L ↔ AuxNs1402 τ y := ⟨(algebraicClosure (adjoin ℚ (Set.range τ)) K).toSubfield, fun _ => mem_algebraicClosure_iff⟩
  have aux_sym_10696 : ∀ y ∈ adjoin ℚ (Set.range τ), y ∈ L := fun y h => (hL y).2 (isAlgebraic_algebraMap (⟨y, h⟩ : adjoin ℚ (Set.range τ)))
  have h_step_41564 : ∀ a, aux_sym_62 τ a ∈ L := Fin.cases (one_mem L) fun a => aux_sym_10696 _ (subset_adjoin ℚ _ ⟨a, rfl⟩)
  have aux_sym_8722 : ∀ u a, f * aux_sym_62 τ a / J u ^ m ∈ L := fun u a => div_mem (mul_mem ((hL f).2 lo) (h_step_41564 a)) (pow_mem (aux_sym_10696 _ (h_step_35441 u)) m)
  obtain ⟨s₀, M, H, M0, c₀⟩ := AuxNs334 aux_sym_6542.fld_2861 hp (fun u => Finset.univ.image fun a => (⟨_, aux_sym_8722 u a⟩ : L)) ∅ fun O o _ => by
    obtain ⟨O', e⟩ := aux_sym_918.ext L.subtype O
    obtain ⟨u, ξ, a, b, c, -⟩ := fr O' fun q => L.subtype.toRatAlgHom.commutes q ▸ (e _).2 (o q)
    exact ⟨u, Finset.coe_image.trans_le (Set.image_subset_iff.2 fun i _ => (e _).1 (aux_sym_9054 O' u ξ i a b (c i)))⟩
  obtain ⟨u₀, -⟩ := fr ⊤ fun _ => trivial
  have ce : ∀ O : ValuationSubring K, ∃ (A A' : Finset K) (n : ℕ) (u : _) (ξ : K), 0 < n ∧ ξ ≠ 0 ∧ ((∀ a ∈ A, a ∈ O) ∧ ∀ b ∈ A', O.valuation b < 1) ∧
      ∀ O' : ValuationSubring K, ((∀ a ∈ A, a ∈ O') ∧ ∀ b ∈ A', O'.valuation b < 1) → ¬ O'.valuation n < 1 → (∀ i, x i ∈ O') →
        (∃ l, ¬ O'.valuation (aeval x (ψ l)) < 1) → ξ ∈ O' ∧ (∀ a, f * aux_sym_62 τ a / (J u * ξ) ^ m ∈ O') ∧ (O'.valuation ξ < 1 ∨ ∀ i, O'.valuation (u.1 i) = 1) := fun O => by
    by_cases c1 : ∃ n : ℕ, 0 < n ∧ O.valuation n < 1
    · obtain ⟨n, a, b⟩ := c1
      exact ⟨∅, {(n : K)}, n, u₀, 1, a, one_ne_zero, by simpa using b, fun O' h r => (r (h.2 _ (Finset.mem_singleton_self _))).elim⟩
    have o : Over ℚ O := aux_sym_7916 fun n a b => c1 ⟨n, a, b⟩
    by_cases c2 : ∀ i, x i ∈ O
    swap
    · obtain ⟨i, c2⟩ := not_forall.1 c2
      have n0 : x i ≠ 0 := fun z => c2 (z ▸ zero_mem O)
      exact ⟨∅, {(x i)⁻¹}, 1, u₀, 1, one_pos, one_ne_zero, ⟨by simp, fun b r => Finset.mem_singleton.1 r ▸ (aux_sym_249 n0).2 c2⟩,
        fun O' h _ r => ((aux_sym_249 n0).1 (h.2 _ (Finset.mem_singleton_self _)) (r i)).elim⟩
    by_cases aux_sym_10146 : ∃ l, O.valuation (aeval x (ψ l)) = 1
    swap
    · exact ⟨∅, Finset.univ.image fun l => aeval x (ψ l), 1, u₀, 1, one_pos, one_ne_zero, ⟨by simp, Finset.forall_mem_image.2 fun l _ =>
        ((O.valuation_le_one_iff _).2 (aeval_mem_of_mvpoly_lem_28 O o c2 _)).lt_of_ne fun r => aux_sym_10146 ⟨l, r⟩⟩, fun O' h _ _ ⟨l, r⟩ => (r (h.2 _ (Finset.mem_image_of_mem _ (Finset.mem_univ l)))).elim⟩
    obtain ⟨u, ξ, a, b, c, d⟩ := fr O o
    obtain ⟨W, aux_sym_3055, aux_sym_2416, aux_sym_9490⟩ : ∃ W : Finset K, ξ ∈ W ∧ (∀ a, f * aux_sym_62 τ a / (J u * ξ) ^ m ∈ W) ∧ ∀ i, u.1 i ∈ W ∧ (u.1 i)⁻¹ ∈ W := Eventually.exists (f := atTop) (by
      simp only [eventually_and, eventually_all, eventually_finset_mem_atTop, implies_true, and_self])
    have k : ∀ O' : ValuationSubring K, (∀ a ∈ W.filter (· ∈ O), a ∈ O') → ∀ y ∈ W, y ∈ O → y ∈ O' := fun O' h y r t => h y (Finset.mem_filter.2 ⟨r, t⟩)
    exact ⟨W.filter (· ∈ O), W.filter (O.valuation · < 1), 1, u, ξ, one_pos, a, ⟨fun _ r => (Finset.mem_filter.1 r).2, fun _ r => (Finset.mem_filter.1 r).2⟩, fun O' h _ _ _ =>
      ⟨k O' h.1 _ aux_sym_3055 b, fun i => k O' h.1 _ (aux_sym_2416 i) (c i), (d ⟨c2, aux_sym_10146⟩).imp (fun r => h.2 _ (Finset.mem_filter.2 ⟨aux_sym_3055, r⟩)) fun r i => (IntermediateFieldMatrixNs3.aux_decl_215 _ _).2
        (((IntermediateFieldMatrixNs3.aux_decl_215 _ _).1 (r i)).imp_right (And.imp (k O' h.1 _ (aux_sym_9490 i).1) (k O' h.1 _ (aux_sym_9490 i).2)))⟩⟩
  choose A A' n u ξ n0 h_step_55555 c1 c2 using ce
  obtain ⟨s₁, c₁⟩ := cp K _ A A' fun O => ⟨O, c1 O⟩
  obtain ⟨S, S0, S1⟩ : ∃ S : Finset _, s₀ ⊆ S ∧ ∀ O ∈ s₁, u O ∈ S := ⟨s₀ ∪ s₁.image u, Finset.subset_union_left, fun O r => Finset.mem_union_right _ (Finset.mem_image_of_mem _ r)⟩
  obtain ⟨T, t1, t2, aux_sym_9222, aux_sym_8421, aux_sym_9739⟩ : ∃ T : Finset K, (∀ y ∈ H, y.1 ∈ T) ∧ f ∈ T ∧ (∀ a, aux_sym_62 τ a ∈ T) ∧ (∀ u ∈ S, J u ∈ T ∧ (∀ a, f * aux_sym_62 τ a / J u ^ m ∈ T) ∧ ∀ i, u.1 i ∈ T) ∧
      ∀ O ∈ s₁, ξ O ∈ T ∧ ∀ a, f * aux_sym_62 τ a / (J (u O) * ξ O) ^ m ∈ T := Eventually.exists (f := atTop) (by
    simp only [eventually_and, eventually_all, eventually_all_finset, eventually_finset_mem_atTop, implies_true, and_self])
  have P0 : 0 < ∏ O ∈ s₁, n O := Finset.prod_pos fun O _ => n0 O
  obtain ⟨c, e, he⟩ : ∃ (c : ℕ) (e : Fin c → _), ∀ u ∈ S, ∃ j, e j = u := ⟨_, fun j => S.equivFin.symm j, fun u r => ⟨S.equivFin ⟨u, r⟩, by simp⟩⟩
  refine ⟨c, (∏ O ∈ s₁, n O) * M, fun j => (e j).1, fun j => J (e j), T.filter (· ∈ L), T, by positivity, lo, fun j => ⟨aux_sym_5952 _, aux_sym_9461 _, (e j).2.2⟩,
    fun g r => (hL g).1 (Finset.mem_filter.1 r).2, fun B F _ _ ev v hT ⟨φ, aux_sym_398⟩ => ?_⟩
  have hB : ∀ y ∈ T, y ∈ L → y ∈ B := fun y a b => hT (Finset.mem_coe.2 (Finset.mem_filter.2 ⟨a, b⟩))
  have ex : ∀ a, ∀ y ∈ B, y ≠ 0 → f * aux_sym_62 τ a / y ^ m ∈ B → v (ev f * ev (aux_sym_62 τ a)) = v (ev (f * aux_sym_62 τ a / y ^ m)) * v (ev y) ^ m := fun a y r n t => by
    rw [← map_pow, ← map_mul, ← aux_sym_3137 aux_sym_398 (hB _ t2 ((hL f).2 lo)) (hB _ (aux_sym_9222 a) (h_step_41564 a)), show ev y ^ m = ev (y ^ m) from
      ((aux_sym_398 (⟨y, r⟩ ^ m)).trans ((map_pow φ _ m).trans (congrArg (· ^ m) (aux_sym_398 ⟨y, r⟩).symm))).symm, ← aux_sym_3137 aux_sym_398 t (pow_mem r m), div_mul_cancel₀ _ (pow_ne_zero m n)]
  have JB := fun u r => hB _ (aux_sym_8421 u r).1 (aux_sym_10696 _ (h_step_35441 u))
  have aux_sym_9892 := fun u r a => hB _ ((aux_sym_8421 u r).2.1 a) (aux_sym_8722 u a)
  obtain ⟨ar, aux_sym_10648⟩ := c₀ (B.comap L.subtype.toRatAlgHom) F (φ.comp (L.subtype.restrict (B.comap L.subtype.toRatAlgHom) B fun _ h => h)) (fun y => ev y) v
    (fun y => aux_sym_398 ⟨y.1, y.2⟩) (fun y r => hB _ (t1 y r) y.2) (by simp)
  refine ⟨fun ha => ?_, fun aux_sym_2268 => ⟨?_, fun aux_sym_7769 v1 hx ⟨l, hψ⟩ => ?_⟩⟩
  · obtain ⟨g, r, h⟩ := ar ha
    obtain ⟨j, rfl⟩ := he g (S0 r)
    exact ⟨j, fun a => (ex a _ (JB _ (S0 r)) (aux_sym_9461 _) (aux_sym_9892 _ (S0 r) a)).trans_le (mul_le_mul_of_nonneg_right ((h _ (Finset.mem_image_of_mem _ (Finset.mem_univ a))
      (aux_sym_9892 _ (S0 r) a)).trans (Nat.cast_le.2 (Nat.le_mul_of_pos_left M P0))) (by positivity))⟩
  · obtain ⟨g, r, h⟩ := aux_sym_10648 aux_sym_2268
    obtain ⟨j, rfl⟩ := he g (S0 r)
    refine ⟨j, fun a => ?_⟩
    rw [map_mul, ex a _ (JB _ (S0 r)) (aux_sym_9461 _) (aux_sym_9892 _ (S0 r) a), ← mul_assoc]
    exact mul_le_of_le_one_left (by positivity) ((mul_le_mul_of_nonneg_right (aux_le_lem_8456 aux_sym_2268 (Dvd.intro_left _ rfl)) (v.nonneg _)).trans
      (h _ (Finset.mem_image_of_mem _ (Finset.mem_univ a)) (aux_sym_9892 _ (S0 r) a)))
  · obtain ⟨O, o⟩ := aux_sym_195 B.toSubring φ aux_sym_2268
    have o' : ∀ y ∈ B, (y ∈ O ↔ v (ev y) ≤ 1) ∧ (O.valuation y < 1 ↔ v (ev y) < 1) := fun y r => by rw [aux_sym_398 ⟨y, r⟩]; exact o ⟨y, r⟩
    have h_step_10505 : ∀ y ∈ T, y ∈ O → y ∈ B := fun y a b => by_contra fun r => ((aux_sym_7769 y a).resolve_left r).elim fun d z =>
      (aux_sym_249 fun w : y = 0 => r (w ▸ zero_mem B)).1 ((o' _ d).2.2 (by rw [z, map_zero]; exact one_pos)) b
    obtain ⟨O₁, r, h⟩ := c₁ O
    have h_step_35227 := fun i => (hx i).1
    obtain ⟨aux_sym_5336, aux_sym_5555, aux_sym_3657⟩ := c2 O₁ O h (fun z => ((o' _ (natCast_mem B _)).2.1 z).not_ge ((v1.symm.trans_le (aux_le_lem_8456 aux_sym_2268 ((Finset.dvd_prod_of_mem n r).mul_right _))).trans_eq
      (congrArg v ((aux_sym_398 (n O₁)).trans (map_natCast φ _)).symm))) (fun i => (o' _ (h_step_35227 i)).1.2 (hx i).2)
      ⟨l, fun z => ((o' _ (aeval_mem_of_mvpoly_lem_28 B B.algebraMap_mem h_step_35227 _)).2.1 z).ne (aeval_eq_of_mvpoly_lem_224 aux_sym_398 h_step_35227 _ ▸ hψ)⟩
    have r' := S1 _ r
    have aux_sym_8407 := h_step_10505 _ (aux_sym_9739 _ r).1 aux_sym_5336
    have aux_sym_6691 := fun a => h_step_10505 _ ((aux_sym_9739 _ r).2 a) (aux_sym_5555 a)
    obtain ⟨j, q⟩ := he _ r'
    rw [← q] at r' aux_sym_5555 aux_sym_3657 aux_sym_6691
    rcases aux_sym_3657 with z | z
    · refine ⟨j, ev (ξ O₁), .inl ((o' _ aux_sym_8407).2.1 z), fun a => ?_⟩
      rw [ex a _ (mul_mem (JB _ r') aux_sym_8407) (mul_ne_zero (aux_sym_9461 _) (h_step_55555 _)) (aux_sym_6691 a), aux_sym_3137 aux_sym_398 (JB _ r') aux_sym_8407]
      exact mul_le_of_le_one_left (by positivity) ((o' _ (aux_sym_6691 a)).1.1 (aux_sym_5555 a))
    · refine ⟨j, 1, .inr ⟨rfl, fun i => ?_⟩, fun a => ?_⟩
      · have w := o' _ (hB _ ((aux_sym_8421 _ r').2.2 i) (aux_sym_10696 _ ((e j).2.2 i)))
        exact le_antisymm (w.1.1 ((O.valuation_le_one_iff _).1 (z i).le)) (not_lt.1 fun t => (w.2.2 t).ne (z i))
      · rw [mul_one, ex a _ (JB _ r') (aux_sym_9461 _) (aux_sym_9892 _ r' a)]
        exact mul_le_of_le_one_left (by positivity) ((o' _ (aux_sym_9892 _ r' a)).1.1 (aux_sym_9054 O _ _ a (h_step_55555 _) aux_sym_5336 (aux_sym_5555 a)))
end aux_sym_7646.D
