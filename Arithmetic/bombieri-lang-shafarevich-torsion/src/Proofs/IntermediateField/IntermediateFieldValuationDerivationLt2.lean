import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace26
import Proofs.IntermediateField.IntermediateFieldDerivationSubmodule
import Proofs.IntermediateField.IntermediateFieldValuationDerivationLt
import Proofs.IntermediateField.IntermediateFieldDerivationPoly9
import Proofs.IntermediateField.IntermediateFieldDerivationMatrixEq9
set_option autoImplicit false

namespace aux_sym_3197.IntermediateFieldValuationNs65
open MvPolynomial IntermediateField Set AuxNs5267.aux_sym_2504.J AuxNs5267.Val aux_sym_10583 aux_sym_9017 aux_sym_9017.AuxNs572
variable {k K L : Type} [Field k] [CharZero k] [Field K] [Field L] [Algebra k K] [Algebra k L] {n m : ℕ} {g : K}

theorem alg_hom_lt_of_derivation_mvpoly_lem (aux_sym_7649 : auxDef_12162) (aux_sym_1466 : ringHomAlgHomProdDef) [Algebra K L] [IsScalarTower k K L] [Algebra.IsAlgebraic K L] {z : Fin (n + 1) → K} {D : Fin (n + 1) → Derivation k K K}
    (f : aux_sym_9017.AuxStruct153 z D) {D' : Fin (n + 1) → Derivation k L L} (c : ∀ b a, D' b (algebraMap K L a) = algebraMap K L (D b a)) (m0 : 0 < m) (aux_sym_6713 : g ≠ 0)
    {ι : Type} [Fintype ι] {τ : ι → K} (G : ∀ O, aux_sym_10287 k O → ∃ i, aux_sym_6738 D O m g (O.valuation (τ i))) (U : ValuationSubring L) (u : Fin (n + 1) → L) (u0 : u 0 ≠ 0)
    (p : U.valuation (u 0) < 1) (q : ∀ P : MvPolynomial (Fin n) k, P ≠ 0 → U.valuation (aeval (fun i => u i.succ) P) = 1) :
    U.valuation (algebraMap K L g) < U.valuation (aux_sym_6083 D' u) ^ m * aux_sym_9734 U (algebraMap K L ∘ τ) := by
  obtain ⟨R, aux_sym_10732, aux_sym_6506⟩ : ∃ R : IntermediateField K L, FiniteDimensional K R ∧ ∀ i, u i ∈ R :=
    ⟨adjoin K (range u), finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x, fun i => subset_adjoin K _ ⟨i, rfl⟩⟩
  have := IsScalarTower.of_algebraMap_eq (R := k) (S := R) (A := L) fun _ => rfl
  obtain ⟨v, rfl⟩ : ∃ v : Fin (n + 1) → R, IsScalarTower.toAlgHom k R L ∘ v = u := ⟨fun i => ⟨_, aux_sym_6506 i⟩, rfl⟩
  have := fg_top_iff.1 f.fg
  have fg : AuxNs15 k R := fg_top_iff.2 (.comp k K R)
  have e := AuxNs2560.aux_sym_7829 (algebraMap R L) U
  have p' := (e.lt_one_iff_lt_one (x := v 0)).2 p
  obtain ⟨a, b⟩ := AuxNs2560.aux_sym_294 (k := k) _ (fun h => u0 (congrArg Subtype.val h)) p' fun P h =>
    e.eq_one_iff_eq_one.2 ((congrArg _ (comp_aeval_apply _ (IsScalarTower.toAlgHom k R L) P)).trans (q P h))
  have tb := a.isTranscendenceBasis_of_trdeg_le_of_finite (f.tb.algebraMap_comp (A := R)).cardinalMk_eq_trdeg.ge
  obtain ⟨aux_sym_8177, -, -, -, j, -⟩ := aux_sym_1466 k R fg _ _ v 0 ⟨tb, p', b⟩
  obtain ⟨E, d⟩ := (aux_sym_7649 k R fg _ v tb).1.exists
  obtain ⟨i, w, h_step_5050, h⟩ := G _ ⟨GT.IntermediateFieldDerivationNs28.aux_sym_7164 (K := K) _ aux_sym_8177.1, fun c => show algebraMap K R _ ∈ U.comap _ from IsScalarTower.algebraMap_apply k K R c ▸ aux_sym_8177.2 c⟩
  rw [← map_pow, ← map_mul] at h
  have h' : U.valuation (algebraMap K L g) ≤ U.valuation (algebraMap K L (τ i * aux_sym_7980 D w ^ m)) := (e _ _).1 ((AuxNs2560.aux_sym_7829 (algebraMap K R) _ _ _).1 h)
  have l : U.valuation (IsScalarTower.toAlgHom k R L (aux_sym_7980 E (algebraMap K R ∘ w) * v 0)) < 1 := e.lt_one_iff_lt_one.1 ((j E d _).2 h_step_5050)
  have := tb.isAlgebraic_field
  have := charZero_of_injective_algebraMap (algebraMap k R).injective
  have s : ∀ i : Fin n, U.valuation ((IsScalarTower.toAlgHom k R L ∘ v) i.succ) = 1 := fun i => (congrArg _ (aeval_X _ i).symm).trans (q _ (X_ne_zero i))
  have t : U.valuation (algebraMap K L (aux_sym_7980 D w)) = U.valuation (aux_sym_6083 D' (IsScalarTower.toAlgHom k R L ∘ v)) *
      U.valuation (IsScalarTower.toAlgHom k R L (aux_sym_7980 E (algebraMap K R ∘ w) * v 0)) := by
    rw [(alg_hom_eq_of_derivation_lem_14 c w).symm.trans (eq_of_derivation_lem_281 d.dual (IsScalarTower.toAlgHom k R L) D' (algebraMap K R ∘ w)), AuxNs2560.aux_sym_6436 (Fin.forall_fin_succ.2 ⟨u0, fun i =>
      (Valuation.pos_iff _).1 (one_pos.trans_eq (s i).symm)⟩), Fin.prod_univ_succ, map_mul, map_mul, map_mul, map_prod, Finset.prod_eq_one fun i _ => s i,
      mul_one, map_mul, map_mul]
    exact (mul_assoc _ _ _).trans ((mul_comm _ _).trans (mul_assoc _ _ _))
  rw [map_mul, map_mul, map_pow, map_pow, t] at h'
  have z0 := ((aux_lt_lem_1207 ((map_ne_zero _).2 aux_sym_6713)).trans_le h').ne'
  exact h'.trans_lt ((mul_lt_mul_of_pos_left (pow_lt_pow_left₀ (mul_lt_of_lt_one_right (zero_lt_iff.2 (left_ne_zero_of_mul (ne_zero_pow m0.ne'
    (right_ne_zero_of_mul z0)))) l) zero_le m0.ne') (zero_lt_iff.2 (left_ne_zero_of_mul z0))).trans_le
      ((mul_comm _ _).trans_le (mul_le_mul' le_rfl (aux_sym_9017.aux_le_lem_10472 U (algebraMap K L ∘ τ) i))))

theorem aux_lem_10147 (aux_sym_1466 : ringHomAlgHomProdDef) (aux_sym_9242 : auxDef_14280) (aux_sym_9394 : cardDef_144) {z : Fin n → K} {D : Fin n → Derivation k K K} (f : aux_sym_9017.AuxStruct153 z D) (m0 : 0 < m) (O : ValuationSubring K) (o : Over k O)
    (G : ∀ V, O ≤ V → aux_sym_10287 k V → aux_sym_6738 D V m g 1) (st : g ≠ 0 → ∀ V, O ≤ V → V ≠ ⊤ → ∃ h, V.valuation g < V.valuation (aux_sym_6083 D h ^ m)) : aux_sym_6738 D O m g 1 := by
  by_cases aux_sym_6713 : g = 0
  · exact ⟨0, fun _ => zero_mem O, by simp [aux_sym_6713]⟩
  by_cases ne : O = ⊤
  · refine ⟨z, fun _ => ne.ge (ValuationSubring.mem_top _), ?_⟩
    rw [show aux_sym_7980 D z = 1 from (congrArg _ (Matrix.ext f.dual)).trans Matrix.det_one, map_one, one_pow, mul_one, O.valuation_le_one_iff]
    exact ne.ge (ValuationSubring.mem_top _)
  obtain ⟨_, t⟩ := aux_lem_187 f.tb o ne
  obtain ⟨V, le, aux_sym_4826, aux_sym_5862⟩ := t.aux_decl_670
  have o' : Over k V := fun c => le (o c)
  suffices h : ∃ a h, V.valuation a < 1 ∧ V.valuation g ≤ V.valuation (a * aux_sym_6083 D h) ^ m from h.elim fun a h => h.elim fun h l => AuxNs2560.aux_sym_3124 aux_sym_5862 m0 aux_sym_6713 l.1 l.2
  by_cases c : ∃ π, AuxNs2909 V π
  · obtain ⟨π, p0, p1, p2⟩ := c
    have aux_sym_8177 : aux_sym_10287 k V := ⟨AuxNs2560.aux_sym_7164 V (π := ⟨π, (V.valuation_le_one_iff _).1 p1.le⟩) (fun e => p0 (congrArg Subtype.val e))
      (fun u => p1.ne ((V.valuation_eq_one_iff _).1 u)) fun x x0 => ((aux_sym_5862 π p0 p1).2.2 x fun e => x0 (Subtype.ext e)).elim fun M l =>
        AuxNs2560.aux_sym_9569 V p0 p2 M x x.2 ((map_pow _ _ _).symm.trans_le ((aux_lem_474 V fun e => x0 (Subtype.ext e)).2 (le ((aux_lem_474 O fun e => x0 (Subtype.ext e)).1
          ((map_pow _ _ _).trans_le l))))), o'⟩
    obtain h | ⟨u, i, aux_sym_3308, un⟩ := aux_sym_9242 k K f.fg _ z D f V aux_sym_8177
    · obtain ⟨b, hb⟩ := V.valuation_surjective (max 1 (V.valuation g))
      obtain ⟨u, aux_sym_8300, h⟩ := h (b / π)
      rw [one_mul, pow_one, map_div₀, hb, div_le_iff₀' (aux_lt_lem_1207 p0)] at h
      rw [AuxNs2560.aux_sym_6436 (AuxNs2560.aux_sym_5035 ((Valuation.ne_zero_iff _).1 (right_ne_zero_of_mul ((one_pos.trans_le (le_max_left _ _)).trans_le h).ne'))), map_mul] at h
      replace h := max_le_iff.1 (h.trans ((mul_le_mul_right (mul_le_of_le_one_left' ((V.valuation_le_one_iff _).2 (prod_mem fun i _ => aux_sym_8300 i))) _).trans_eq
        (map_mul _ _ _).symm))
      exact ⟨π, u, p1, h.2.trans (le_self_pow₀ h.1 m0.ne')⟩
    · have h := ((aux_sym_9394 k K f.fg _ z D f V aux_sym_8177).2.1 u i m g 1 aux_sym_3308 un).1 (G V le aux_sym_8177)
      rw [one_mul, AuxNs2560.aux_sym_6436 aux_sym_3308.1.1.ne_zero] at h
      refine ⟨_, u, ?_, h⟩
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), map_mul]
      exact mul_lt_one_of_lt_of_le aux_sym_3308.2.1 ((V.valuation_le_one_iff _).2 (prod_mem fun j _ => (aux_sym_1466 k K f.fg _ V u i aux_sym_3308).2.1 j))
  · obtain ⟨h, l⟩ := st aux_sym_6713 V le aux_sym_4826
    have z0 := zero_le.trans_lt l
    obtain ⟨a, -, a1, e⟩ := AuxNs2560.aux_lem_168 V (fun π p0 p1 => by_contra fun x => c ⟨π, p0, p1, fun a a1 => not_lt.1 fun y => x ⟨a, a1, y⟩⟩) m
      (div_ne_zero aux_sym_6713 ((Valuation.pos_iff _).1 z0)) (by rwa [map_div₀, div_lt_one₀ z0])
    exact ⟨a, h, a1, by rwa [map_div₀, div_le_iff₀ z0, map_pow, ← mul_pow, ← map_mul] at e⟩

theorem lt_of_derivation_alg_hom_lem_9 [IsAlgClosed L] [Algebra K L] [IsScalarTower k K L] [Algebra.IsAlgebraic K L] {O : ValuationSubring K} {D : Fin n → Derivation k K K}
    {D' : Fin n → Derivation k L L} (c : ∀ b a, D' b (algebraMap K L a) = algebraMap K L (D b a))
    (h : ∀ U : ValuationSubring L, (U.valuation.comap (algebraMap K L)).IsEquiv O.valuation → Over k U → U ≠ ⊤ →
      ∃ ζ, aux_sym_6083 D' ζ ≠ 0 ∧ U.valuation (algebraMap K L g) < U.valuation (aux_sym_6083 D' ζ) ^ m) (o : Over k O) (ne : O ≠ ⊤) :
    ∃ h, O.valuation g < O.valuation (aux_sym_6083 D h ^ m) := by
  have := charZero_of_injective_algebraMap (algebraMap k L).injective
  obtain ⟨U, e⟩ := of_ring_hom_lem_108 (algebraMap K L) O.valuation
  have aux_sym_5495 : ∀ x, algebraMap K L x ∈ U ↔ x ∈ O := fun x => (U.valuation_le_one_iff _).symm.trans (e.le_one_iff_le_one.trans (O.valuation_le_one_iff _))
  have o' : ∀ c, algebraMap k L c ∈ U := fun c => IsScalarTower.algebraMap_apply k K L c ▸ (aux_sym_5495 _).2 (o c)
  obtain ⟨ζ, z, l⟩ := h U e o' fun t => ne (eq_top_iff.2 fun x _ => (aux_sym_5495 x).1 (t.ge (ValuationSubring.mem_top _)))
  obtain ⟨h, -, l'⟩ := aux_sym_94 (O := U) (T := (univ : Set K)) (fun a => aux_decl_102 D' (algebraMap K L a)) (aux_decl_102 D' ∘ ζ) (fun i => aux_sym_939 (K := K)
    (fun m => by simpa using o' (m : k)⁻¹) (fun a => Submodule.subset_span ⟨a, trivial, rfl⟩) (Algebra.IsAlgebraic.isAlgebraic (ζ i))) z
  refine ⟨h, e.lt_iff_lt.1 (l.trans_le ((pow_le_pow_left' (l'.trans_eq (congrArg _ ?_)) m).trans_eq (map_pow (U.valuation.comap (algebraMap K L)) _ m).symm))⟩
  exact (congrArg _ (Matrix.ext fun i a => (congrArg (· / _) (c a _)).trans (map_div₀ _ _ _).symm)).trans ((algebraMap K L).map_det _).symm

theorem lt_of_derivation_alg_hom_lem {z : Fin (n + 1) → K} {D : Fin (n + 1) → Derivation k K K} (f : aux_sym_9017.AuxStruct153 z D) (m0 : 0 < m) {ι : Type} [Fintype ι] (τ : ι → K)
    (r : ∀ D' : Fin (n + 1) → Derivation k (AlgebraicClosure K) (AlgebraicClosure K), (∀ b a, D' b (algebraMap K _ a) = algebraMap K _ (D b a)) →
      ∀ U u, AuxNs5267.AuxNs2529 k U u → U.valuation (algebraMap K _ g) < U.valuation (aux_sym_6083 D' u) ^ m * aux_sym_9734 U (algebraMap K _ ∘ τ))
    {O : ValuationSubring K} (o : Over k O) (ne : O ≠ ⊤) {b : K} (hb : ∀ i, O.valuation (τ i) ≤ O.valuation b) :
    ∃ h, O.valuation (g / b) < O.valuation (aux_sym_6083 D h ^ m) := by
  have := charZero_of_injective_algebraMap (algebraMap k K).injective
  choose D' c using fun b => derivation_eq_lem_22 (L := AlgebraicClosure K) (D b)
  obtain ⟨l, ⟨ε⟩⟩ := Finite.exists_equiv_fin ι
  refine lt_of_derivation_alg_hom_lem_9 c (fun U e aux_sym_1670 aux_sym_6170 => ?_) o ne
  obtain ⟨γ, hγ⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K (AlgebraicClosure K) g) m0
  have cr : AuxNs5267.AuxNs6671 k D' (algebraMap K _ ∘ z) := ⟨f.tb.algebraMap_comp, fun a b => (c a _).trans (by rw [f.dual]; split_ifs <;> simp)⟩
  obtain ⟨ζ, hz, w⟩ := AuxNs5267.AuxNs2529.aux_sym_8147 k _ n D' _ cr γ m l (algebraMap K _ ∘ τ ∘ ε.symm) m0 (fun W u a => by
    rw [← map_pow, hγ, eq_of_derivation_lem_431]
    exact (r D' c W u a).trans_le (mul_le_mul' le_rfl (Finset.sup_le fun i _ => by simpa using aux_sym_9017.aux_le_lem_10472 W (algebraMap K _ ∘ τ ∘ ε.symm) (ε i)))) U aux_sym_1670 aux_sym_6170
  have p : ∏ j, ζ j ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => (hz j).1
  refine ⟨ζ, (prod_eq_lem_4 cr hz).trans_ne (inv_ne_zero p), ?_⟩
  replace w : _ < U.valuation (algebraMap K _ b) := w.trans_le (Finset.sup_le fun i _ => (e _ _).2 (hb _))
  rw [map_mul, mul_pow, ← map_pow, hγ] at w
  rwa [prod_eq_lem_4 cr hz, map_inv₀, inv_pow, ← one_div, lt_div_iff₀ (pow_pos (aux_lt_lem_1207 p) m), map_div₀, map_div₀, div_mul_eq_mul_div, div_lt_one₀ (zero_le.trans_lt w)]

theorem aux_sym_2734 (aux_sym_7649 : aux_sym_9017.auxDef_12162) (aux_sym_1466 : aux_sym_9017.ringHomAlgHomProdDef) (aux_sym_9242 : aux_sym_9017.auxDef_14280) (aux_sym_9394 : aux_sym_9017.cardDef_144) : aux_sym_3197.auxDef_5933 := by
  intro k K _ _ _ _ n z D cd m m0 ι _ s c g G O o aux_sym_4919
  have f : aux_sym_9017.AuxStruct153 z D := ⟨cd.1, cd.2.1, fun a b => (congrFun₂ cd.2.2 a b).trans Matrix.one_apply⟩
  refine aux_lem_10147 aux_sym_1466 aux_sym_9242 aux_sym_9394 f m0 O o (fun V le d => (G V d).mono (pow_le_one' (aux_sym_2116 le_rfl fun i => (V.valuation_le_one_iff _).2 (le (aux_sym_4919 i))) c)) fun aux_sym_6713 V le ne => ?_
  have o' : Over k V := fun c => le (o c)
  cases n with
  | zero => exact (ne (eq_top_iff.2 fun x _ => AuxNs2560.aux_sym_299 V o' ((f.tb.isEmpty_iff_isAlgebraic.1 inferInstance).1 x))).elim
  | succ n =>
    rw [← div_one g]
    refine lt_of_derivation_alg_hom_lem f m0 (fun i : Option ι => i.elim 1 s ^ c) (fun D' e U u a => alg_hom_lt_of_derivation_mvpoly_lem aux_sym_7649 aux_sym_1466 f e m0 aux_sym_6713 (fun W d => ?_) U u a.2.1 a.2.2.1 a.2.2.2) o' ne fun i => ?_
    · obtain ⟨β, h, -, e⟩ := aux_ne_zero_lem_662 s W
      obtain ⟨i, rfl⟩ : ∃ i : Option ι, i.elim 1 s = β := h.elim (fun h => ⟨none, h.symm⟩) fun ⟨i, h⟩ => ⟨some i, h⟩
      exact ⟨i, (G W d).mono (by rw [map_pow, e])⟩
    · rw [map_one, V.valuation_le_one_iff]
      exact pow_mem (by cases i; exacts [one_mem V, le (aux_sym_4919 _)]) c

end aux_sym_3197.IntermediateFieldValuationNs65
