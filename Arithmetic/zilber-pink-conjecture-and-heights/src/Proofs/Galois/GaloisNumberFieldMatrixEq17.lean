module
public import Proofs.Measure.MeasureIntegrableGalois3
public import Proofs.NumberField.NumberFieldMatrixAlgHomEq3
public import Proofs.Matrix.MatrixEnnrealNnrealLe5
public import Proofs.Polynomial.PolySubmoduleFinsetLe2
public import Proofs.Polynomial.PolyFinsetCard16
public import Proofs.Prime.PrimeLogFinsetLe16
public import Proofs.Matrix.MatrixDetFinsetEq7

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace aux_sym_9833.Field
open aux_sym_4249 aux_sym_4249.aux_sym_10033
namespace GaloisNumberFieldNs13
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : AuxStruct6 L)

theorem eq_of_matrix_lem_260 {D : Type} [Fintype D] (ω : Module.Basis D ℤ (𝓞 L)) {m n : Type} (u : ℤ)
    (t : Matrix m n (𝓞 L)) : aux_decl_305 ω ((u : 𝓞 L) • t) = u • aux_decl_305 ω t := by
  ext p q
  simp only [aux_decl_305, Matrix.smul_apply, smul_eq_mul]
  rw [mul_assoc, ← zsmul_eq_mul, map_zsmul, Finsupp.smul_apply, smul_eq_mul]

omit [NumberField L] [IsGalois ℚ L] in
theorem aux_eq_lem_16241 (Q : ℕ) (n : ℕ) :
    toF (aux_sym_10033.aux_sym_8762 ((Q : 𝓞 L), (1 : 𝓞 L)) n) = aux_sym_10033.aux_sym_8762 ((Q : L), (1 : L)) n := by
  ext u i
  simp [toF, aux_sym_10033.aux_sym_8762]

omit [NumberField L] [IsGalois ℚ L] in
theorem alg_hom_eq_lem_213 (α β : 𝓞 L) (n : ℕ) :
    toF (aux_sym_10033.auxDef_4167 α β n) = aux_sym_10033.auxDef_4167 (algebraMap (𝓞 L) L α) (algebraMap (𝓞 L) L β) n := by
  ext i j
  simp only [toF, aux_sym_10033.auxDef_4167, Matrix.map_apply]
  split_ifs <;> simp

omit [NumberField L] [IsGalois ℚ L] in
theorem matrix_eq_lem_101 (α β : ℤ) (n : ℕ) :
    (toAuxStruct4 (aux_sym_10033.auxDef_4167 α β n) : Matrix _ _ (𝓞 L)) = aux_sym_10033.auxDef_4167 (α : 𝓞 L) (β : 𝓞 L) n := by
  ext i j
  simp only [toAuxStruct4, aux_sym_10033.auxDef_4167, Matrix.map_apply]
  split_ifs <;> simp

omit [NumberField L] [IsGalois ℚ L] in
theorem aux_lem_6641 (Q v : ℕ) (n : ℕ) :
    aux_sym_10033.auxDef_4167 (1 : 𝓞 L) (-(Q : 𝓞 L)) n =
      aux_sym_10033.auxDef_4167 (1 : 𝓞 L) (v : 𝓞 L) n + ((-((Q : ℤ) + (v : ℤ)) : ℤ) : 𝓞 L) • aux_sym_10033.auxDef_4167 (0 : 𝓞 L) 1 n := by
  ext i j
  simp only [aux_sym_10033.auxDef_4167, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> push_cast <;> ring

theorem aux_eq_zero_lem_1618 {h : AuxStruct6 L} {k : ℕ} (E : h.AuxNs4061 k) (hg : ∀ v, E.aux_sym_9587 v = !![1, ((v : ℕ) : 𝓞 L); 0, 1]) (v : Fin k) :
    E.toAuxStruct29.g v 0 0 = 1 ∧ E.toAuxStruct29.g v 0 1 = ((v : ℕ) : L) ∧ E.toAuxStruct29.g v 1 0 = 0 ∧ E.toAuxStruct29.g v 1 1 = 1 := by
  rw [E.cast v, hg v]
  simp [toF]

theorem aux_lem_19791 {h : AuxStruct6 L} {k : ℕ} (E : h.AuxNs4061 k) (hg : ∀ v, E.aux_sym_9587 v = !![1, ((v : ℕ) : 𝓞 L); 0, 1])
    {Q : ℕ} (hQ : 1 ≤ Q) {c : L} (hc : c ≠ 0) : E.toAuxStruct29.aux_sym_10349 (c * Q, c) := by
  refine ⟨fun h0 => hc (congrArg Prod.snd h0), fun v => ?_⟩
  obtain ⟨h_step_44196, aux_sym_3145, -, -⟩ := aux_eq_zero_lem_1618 E hg v
  simp only [aux_sym_10033.AuxStruct29.aux_sym_378, h_step_44196, aux_sym_3145]
  have aux_sym_8036 : ((Q + (v : ℕ) : ℕ) : L) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  push_cast at aux_sym_8036
  have : 1 * (c * (Q : L)) + ((v : ℕ) : L) * c = c * ((Q : L) + ((v : ℕ) : L)) := by ring
  rw [this]
  exact mul_ne_zero hc aux_sym_8036

theorem le_of_multiset_lem {K : Type} [Field K] {M : aux_sym_3844.{0} K} {k : ℕ} (D : aux_sym_10033.AuxStruct29 M k) (e : ℕ)
    {m m' : Multiset (Fin k)} (hm : m ≤ m') : cardMultisetDef D e m e ≤ cardMultisetDef D e m' e := by
  obtain ⟨w, rfl⟩ := Multiset.le_iff_exists_add.1 hm
  induction w using Multiset.induction_on with
  | empty => simp
  | cons a w ih =>
    rw [Multiset.add_cons]
    exact (ih (Multiset.le_add_right _ _)).trans (le_of_card_multiset_lem_4 D (by omega) a)

theorem of_multiset_lem_2 {h : AuxStruct6 L} {k : ℕ} (E : h.AuxNs4061 k) (hg : ∀ v, E.aux_sym_9587 v = !![1, ((v : ℕ) : 𝓞 L); 0, 1])
    {Q : ℕ} (hQ : 1 ≤ Q) {e : ℕ} (he : e ≤ 2 * E.aux_sym_5734 + 1) {m : Multiset (Fin k)} (hm : m ≤ finsetMultisetDef E.toAuxStruct29) :
    (cardMultisetDef E.toAuxStruct29 e m e).map (aux_sym_10033.aux_sym_8762 ((Q : L), (1 : L)) e) =
      (E.aux_decl_973 e).map (aux_sym_10033.aux_sym_8762 ((Q : L), (1 : L)) e) := by
  have hoff : E.toAuxStruct29.aux_sym_10349 ((Q : L), 1) := by simpa using aux_lem_19791 E hg hQ (one_ne_zero : (1 : L) ≠ 0)
  have htop : (E.toAuxStruct29.aux_sym_10797 e e).map (aux_sym_10033.aux_sym_8762 ((Q : L), (1 : L)) e) =
      (E.aux_decl_973 e).map (aux_sym_10033.aux_sym_8762 ((Q : L), (1 : L)) e) := by
    rw [← E.toAuxStruct29.aux_eq_lem_8791 e hoff.1, E.toAuxStruct29.aux_eq_lem_3714 e hoff]
  refine le_antisymm ?_ ?_
  · rw [← htop, ← aux_eq_lem_2396 E.toAuxStruct29 he]
    exact AuxStruct26.Sub.aux_lem_91 _ (le_of_multiset_lem E.toAuxStruct29 e hm)
  · have := le_of_multiset_lem E.toAuxStruct29 e (Multiset.zero_le m)
    rw [aux_eq_lem_14909] at this
    exact AuxStruct26.Sub.aux_lem_91 _ this


theorem eq_of_matrix_lem_128 {ι κ : Type} [Fintype ι] [Fintype κ] (X : Matrix κ ι (𝓞 L)) (S : h.W.M.Sub ι) :
    aux_sym_279.aux_sym_4418 (aux_decl_305 h.ω X) (h.e ι S) = h.e κ (S.map (toF X)) := by
  change AuxStruct26.Sub.map (aux_sym_9362 ℚ (aux_decl_305 h.ω X)) (h.e ι S) = _
  rw [show aux_sym_9362 ℚ (aux_decl_305 h.ω X) = aux_decl_305 h.b (toF X) from (eq_of_matrix_lem_641 h.ω h.b h.b_eq X).symm, h.e_map]

theorem ennreal_nnreal_le_of_multiset_lem {k : ℕ} (E : h.AuxNs4061 k) (hg : ∀ v, E.aux_sym_9587 v = !![1, ((v : ℕ) : 𝓞 L); 0, 1])
    {Q : ℕ} (hQ : 1 ≤ Q) {d : ℕ} (hd : d + 1 ≤ 2 * E.aux_sym_5734 + 1) (ℓ : Nat.Primes) (v : Fin k)
    (m : Multiset (Fin k)) (hm : v ::ₘ m ≤ finsetMultisetDef E.toAuxStruct29) :
    h.A.matrixEnnrealNnrealDef_2 ℓ (aux_decl_305 h.ω (aux_sym_10033.aux_sym_8762 ((Q : 𝓞 L), (1 : 𝓞 L)) (d + 1)))
        (h.e _ (cardMultisetDef E.toAuxStruct29 (d + 1) (v ::ₘ m) (d + 1))) +
      (padicValInt ℓ ((Q : ℤ) + ((v : ℕ) : ℤ)) : ℝ≥0∞) *
        ENNReal.ofReal (aux_sym_3844.aux_sym_6360 (h.e _ (cardMultisetDef E.toAuxStruct29 (d + 1) (v ::ₘ m) (d + 1))) -
          aux_sym_3844.aux_sym_6360 (h.e _ (cardMultisetDef E.toAuxStruct29 (d + 1) m (d + 1)))) ≤
    h.A.matrixEnnrealNnrealDef_2 ℓ (aux_decl_305 h.ω (aux_sym_10033.aux_sym_8762 ((Q : 𝓞 L), (1 : 𝓞 L)) (d + 1)))
        (h.e _ (cardMultisetDef E.toAuxStruct29 (d + 1) m (d + 1))) := by
  classical
  have hcard : d + 1 ≤ d + Multiset.card (v ::ₘ m) := by rw [Multiset.card_cons]; omega
  obtain ⟨h_step_44196, aux_sym_3145, h_step_42554, h_step_11541⟩ := aux_eq_zero_lem_1618 E hg v
  obtain ⟨s0, hs0⟩ := AuxNs4796.matrix_eq_lem_64 (isCoprime_one_left : IsCoprime (1 : ℤ) (-(Q : ℤ))) d
  have hu : (Q : ℤ) + ((v : ℕ) : ℤ) ≠ 0 := by omega
  have hX : aux_decl_305 h.ω (aux_sym_10033.auxDef_4167 (1 : 𝓞 L) ((v : ℕ) : 𝓞 L) d) -
      ((Q : ℤ) + ((v : ℕ) : ℤ)) • aux_decl_305 h.ω (aux_sym_10033.auxDef_4167 (0 : 𝓞 L) 1 d) =
      aux_decl_305 h.ω (aux_sym_10033.auxDef_4167 (1 : 𝓞 L) (-(Q : 𝓞 L)) d) := by
    rw [aux_lem_6641 Q v d, aux_lem_9901, eq_of_matrix_lem_260, neg_smul, ← sub_eq_add_neg]
  refine MatrixEnnrealNs.ennreal_nnreal_le_of_matrix_lem ℓ _ (aux_decl_305 h.ω (aux_sym_10033.auxDef_4167 (1 : 𝓞 L) ((v : ℕ) : 𝓞 L) d))
    (aux_decl_305 h.ω (aux_sym_10033.auxDef_4167 (0 : 𝓞 L) 1 d)) _ hu (aux_decl_305 h.ω (toAuxStruct4 s0)) ?_
    (h.e _ (cardMultisetDef E.toAuxStruct29 (d + 1) (v ::ₘ m) d)) ?_ ?_ ?_ ?_ ?_
  ·
    have hO : aux_sym_10033.auxDef_4167 (1 : 𝓞 L) (-(Q : 𝓞 L)) d = toAuxStruct4 (aux_sym_10033.auxDef_4167 (1 : ℤ) (-(Q : ℤ)) d) := by
      rw [matrix_eq_lem_101]; simp
    rw [hX, ← aux_lem_30819, hO, ← Matrix.map_mul, hs0, Matrix.map_one _ (map_zero _) (map_one _), aux_lem_16731]
  · exact OrderHomClass.mono (h.e _) (le_of_card_multiset_lem_4 E.toAuxStruct29 (by omega) v)
  · rw [eq_of_matrix_lem_128, eq_of_matrix_lem_128, aux_eq_lem_16241, of_multiset_lem_2 E hg hQ hd ((Multiset.le_cons_self m v).trans hm),
      of_multiset_lem_2 E hg hQ hd hm]
  · rw [hX, eq_of_matrix_lem_128, alg_hom_eq_lem_213]
    simp only [map_one, map_neg, map_natCast]
    change h.e _ (cardMultisetDef E.toAuxStruct29 (d + 1) (v ::ₘ m) (d + 1)) ⊓
      AuxStruct26.Sub.aux_sym_254 (aux_sym_9362 ℚ (aux_decl_305 h.ω (aux_sym_10033.aux_sym_8762 ((Q : 𝓞 L), (1 : 𝓞 L)) (d + 1)))) ⊥ = _
    rw [show aux_sym_9362 ℚ (aux_decl_305 h.ω (aux_sym_10033.aux_sym_8762 ((Q : 𝓞 L), (1 : 𝓞 L)) (d + 1))) =
        aux_decl_305 h.b (toF (aux_sym_10033.aux_sym_8762 ((Q : 𝓞 L), (1 : 𝓞 L)) (d + 1))) from (eq_of_matrix_lem_641 h.ω h.b h.b_eq _).symm,
      aux_eq_lem_16241]
    have hb : AuxStruct26.Sub.aux_sym_254 (aux_decl_305 h.b (aux_sym_10033.aux_sym_8762 ((Q : L), (1 : L)) (d + 1))) (⊥ : h.A.M.Sub (Unit × h.D)) =
        h.e _ (AuxStruct26.Sub.aux_sym_254 (aux_sym_10033.aux_sym_8762 ((Q : L), (1 : L)) (d + 1)) ⊥) := by
      rw [h.matrix_fld_15, map_bot]
    rw [hb, ← map_inf]
    congr 1
    have h_step_38885 : E.toAuxStruct29.aux_sym_10349 (-(Q : L), -(1 : L)) := by
      simpa using aux_lem_19791 E hg hQ (neg_ne_zero.2 one_ne_zero : (-1 : L) ≠ 0)
    have hBc := eq_of_card_multiset_lem E.toAuxStruct29 (α := (1 : L)) (β := -(Q : L)) h_step_38885 hcard
    rw [aux_eq_lem_10214 (by simp : ((Q : L), (1 : L)) ≠ 0) d]
    dsimp only
    rw [← hBc, AuxStruct26.Sub.aux_eq_lem_36, inf_comm]
  · rw [eq_of_matrix_lem_128, alg_hom_eq_lem_213]
    apply OrderHomClass.mono (h.e _)
    simp only [map_one, map_natCast]
    rw [eq_of_multiset_lem_12 E.toAuxStruct29 (d + 1) v m d, h_step_44196, aux_sym_3145]
    exact AuxStruct26.Sub.le_of_matrix_lem_3 _ _
  · rw [eq_of_matrix_lem_128, alg_hom_eq_lem_213]
    apply OrderHomClass.mono (h.e _)
    simp only [map_zero, map_one]
    exact le_of_card_multiset_lem_5 E.toAuxStruct29 hcard 0 1


theorem ennreal_sum_le_of_multiset_lem {k : ℕ} (E : h.AuxNs4061 k) (hg : ∀ v, E.aux_sym_9587 v = !![1, ((v : ℕ) : 𝓞 L); 0, 1])
    {Q : ℕ} (hQ : 1 ≤ Q) {d : ℕ} (hd : d + 1 ≤ 2 * E.aux_sym_5734 + 1) (m : Multiset (Fin k))
    (hm : m ≤ finsetMultisetDef E.toAuxStruct29) :
    ∃ c : Fin k → ℝ, (∀ v, 0 ≤ c v) ∧
      ∑ v, c v = aux_sym_3844.aux_sym_6360 (h.e _ (cardMultisetDef E.toAuxStruct29 (d + 1) m (d + 1))) - aux_sym_3844.aux_sym_6360 (h.e _ (E.aux_decl_973 (d + 1))) ∧
      ∀ ℓ : Nat.Primes, h.A.matrixEnnrealNnrealDef_2 ℓ (aux_decl_305 h.ω (aux_sym_10033.aux_sym_8762 ((Q : 𝓞 L), (1 : 𝓞 L)) (d + 1)))
          (h.e _ (cardMultisetDef E.toAuxStruct29 (d + 1) m (d + 1))) +
          ENNReal.ofReal (∑ v : Fin k, (padicValInt ℓ ((Q : ℤ) + ((v : ℕ) : ℤ)) : ℝ) * c v) ≤
        h.A.matrixEnnrealNnrealDef_2 ℓ (aux_decl_305 h.ω (aux_sym_10033.aux_sym_8762 ((Q : 𝓞 L), (1 : 𝓞 L)) (d + 1))) (h.e _ (E.aux_decl_973 (d + 1))) := by
  classical
  induction m using Multiset.induction_on with
  | empty =>
    refine ⟨0, fun _ => le_rfl, ?_, fun ℓ => ?_⟩
    · simp [aux_eq_lem_14909]
    · simp [aux_eq_lem_14909]
  | cons v m ih =>
    obtain ⟨c, hc0, hcs, hτ⟩ := ih ((Multiset.le_cons_self m v).trans hm)
    have aux_sym_3145 := OrderHomClass.mono (h.e (Fin (d + 1)))
      (le_of_card_multiset_lem_4 E.toAuxStruct29 (e := d + 1) (N := d + 1) (m := m) (by omega) v)
    set Δ : ℝ := aux_sym_3844.aux_sym_6360 (h.e _ (cardMultisetDef E.toAuxStruct29 (d + 1) (v ::ₘ m) (d + 1))) -
      aux_sym_3844.aux_sym_6360 (h.e _ (cardMultisetDef E.toAuxStruct29 (d + 1) m (d + 1))) with hΔ
    have h_step_36501 : 0 ≤ Δ := by rw [hΔ]; linarith [aux_sym_3844.aux_le_lem_1915 aux_sym_3145]
    refine ⟨fun w => c w + if w = v then Δ else 0, fun w => ?_, ?_, fun ℓ => ?_⟩
    · show 0 ≤ c w + (if w = v then Δ else 0)
      split_ifs <;> linarith [hc0 w]
    · rw [Finset.sum_add_distrib, hcs, Finset.sum_ite_eq' Finset.univ v,
        if_pos (Finset.mem_univ v), hΔ]
      ring
    · have aux_sym_5024 := ennreal_nnreal_le_of_multiset_lem h E hg hQ hd ℓ v m hm
      have hsum : ∑ w : Fin k, (padicValInt ℓ ((Q : ℤ) + ((w : ℕ) : ℤ)) : ℝ) * (c w + if w = v then Δ else 0) =
          (padicValInt ℓ ((Q : ℤ) + ((v : ℕ) : ℤ)) : ℝ) * Δ +
            ∑ w : Fin k, (padicValInt ℓ ((Q : ℤ) + ((w : ℕ) : ℤ)) : ℝ) * c w := by
        simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq' Finset.univ v,
          Finset.mem_univ, if_true]
        ring
      rw [hsum]
      have hq : ENNReal.ofReal ((padicValInt ℓ ((Q : ℤ) + ((v : ℕ) : ℤ)) : ℝ) * Δ) =
          (padicValInt ℓ ((Q : ℤ) + ((v : ℕ) : ℤ)) : ℝ≥0∞) * ENNReal.ofReal Δ := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      calc _ ≤ h.A.matrixEnnrealNnrealDef_2 ℓ (aux_decl_305 h.ω (aux_sym_10033.aux_sym_8762 ((Q : 𝓞 L), (1 : 𝓞 L)) (d + 1)))
              (h.e _ (cardMultisetDef E.toAuxStruct29 (d + 1) (v ::ₘ m) (d + 1))) +
            ((padicValInt ℓ ((Q : ℤ) + ((v : ℕ) : ℤ)) : ℝ≥0∞) * ENNReal.ofReal Δ +
              ENNReal.ofReal (∑ w : Fin k, (padicValInt ℓ ((Q : ℤ) + ((w : ℕ) : ℤ)) : ℝ) * c w)) := by
            rw [← hq]; exact add_le_add le_rfl ENNReal.ofReal_add_le
        _ = (h.A.matrixEnnrealNnrealDef_2 ℓ (aux_decl_305 h.ω (aux_sym_10033.aux_sym_8762 ((Q : 𝓞 L), (1 : 𝓞 L)) (d + 1)))
              (h.e _ (cardMultisetDef E.toAuxStruct29 (d + 1) (v ::ₘ m) (d + 1))) +
            (padicValInt ℓ ((Q : ℤ) + ((v : ℕ) : ℤ)) : ℝ≥0∞) * ENNReal.ofReal Δ) +
              ENNReal.ofReal (∑ w : Fin k, (padicValInt ℓ ((Q : ℤ) + ((w : ℕ) : ℤ)) : ℝ) * c w) := by
            rw [add_assoc]
        _ ≤ h.A.matrixEnnrealNnrealDef_2 ℓ (aux_decl_305 h.ω (aux_sym_10033.aux_sym_8762 ((Q : 𝓞 L), (1 : 𝓞 L)) (d + 1)))
              (h.e _ (cardMultisetDef E.toAuxStruct29 (d + 1) m (d + 1))) +
              ENNReal.ofReal (∑ w : Fin k, (padicValInt ℓ ((Q : ℤ) + ((w : ℕ) : ℤ)) : ℝ) * c w) :=
            add_le_add aux_sym_5024 le_rfl
        _ ≤ _ := hτ ℓ


theorem log_card_le_lem_95 {k : ℕ} (E : h.AuxNs4061 k) (hg : ∀ v, E.aux_sym_9587 v = !![1, ((v : ℕ) : 𝓞 L); 0, 1])
    {Q : ℕ} (hQ : 1 ≤ Q) {e : ℕ} (he₁ : 1 ≤ e) (he : e ≤ 2 * E.aux_sym_5734) :
    Real.log Q * (aux_sym_3844.aux_sym_6360 (E.toAuxStruct29.aux_sym_10797 e e) - aux_sym_3844.aux_sym_6360 (E.aux_decl_973 e)) ≤
      h.A.aux_sym_358 (aux_decl_305 h.ω (aux_sym_10033.aux_sym_8762 ((Q : 𝓞 L), (1 : 𝓞 L)) e)) (h.e (Fin e) (E.aux_decl_973 e)) / Fintype.card h.D := by
  classical
  obtain ⟨d, rfl⟩ : ∃ d, e = d + 1 := ⟨e - 1, by omega⟩
  have hd : d + 1 ≤ 2 * E.aux_sym_5734 + 1 := by omega
  obtain ⟨c, hc0, hcs, hτ⟩ := ennreal_sum_le_of_multiset_lem h E hg hQ hd (finsetMultisetDef E.toAuxStruct29) le_rfl
  rw [aux_eq_lem_2396 E.toAuxStruct29 hd, h.card_fld_10, h.card_fld_10] at hcs
  rw [aux_eq_lem_2396 E.toAuxStruct29 hd] at hτ
  have h_step_16462 : h.W.AuxNs457 (E.aux_decl_973 (d + 1)) := by
    unfold aux_sym_10033.AuxStruct29.aux_decl_973
    exact aux_sym_10033.AuxNs2650.i_inf_lem_4 fun v =>
      AuxStruct26.AuxNs457.map _ (aux_sym_10033.AuxNs4932.aux_lem_25029 fun _ => (E.fin v).2 _)
  have hw : h.A.AuxNs457 (h.e _ (E.aux_decl_973 (d + 1))) := h.aux_sym_10175 _ h_step_16462
  have hE := h.deg.summable (aux_decl_305 h.ω (aux_sym_10033.aux_sym_8762 ((Q : 𝓞 L), (1 : 𝓞 L)) (d + 1))) _ hw
  have h1 : ∀ ℓ : Nat.Primes, ∑ v : Fin k, (padicValInt ℓ ((Q : ℤ) + ((v : ℕ) : ℤ)) : ℝ) * c v ≤
      h.A.aux_sym_9836 ℓ (aux_decl_305 h.ω (aux_sym_10033.aux_sym_8762 ((Q : 𝓞 L), (1 : 𝓞 L)) (d + 1))) (h.e _ (E.aux_decl_973 (d + 1))) := fun ℓ => by
    rw [aux_sym_279.eq_of_matrix_lem_838]
    exact (ENNReal.ofReal_le_iff_le_toReal (aux_sym_279.aux_ne_lem_227 ℓ hE)).1 (le_trans le_add_self (hτ ℓ))
  have hu : ∀ v : Fin k, (Q : ℤ) + ((v : ℕ) : ℤ) ≠ 0 := fun v => by omega
  set s : Finset Nat.Primes := Finset.univ.biUnion fun v : Fin k =>
    (AuxNs4796.aux_lem_31494 (hu v)).toFinset with hs
  have aux_sym_5417 : ∀ ℓ : Nat.Primes, 0 ≤ Real.log ℓ := fun ℓ =>
    Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le)
  have h2 : ∀ v : Fin k, Real.log Q ≤ ∑ ℓ ∈ s, (padicValInt ℓ ((Q : ℤ) + ((v : ℕ) : ℤ)) : ℝ) * Real.log ℓ := by
    intro v
    rw [AuxNs4796.log_sum_eq_of_finset_lem_7 (s := s) (u := (Q : ℤ) + ((v : ℕ) : ℤ)) (fun ℓ hℓ => by
      rw [hs, Finset.mem_biUnion]
      exact ⟨v, Finset.mem_univ _, (Set.Finite.mem_toFinset _).2 hℓ⟩)]
    apply Real.log_le_log (by exact_mod_cast hQ)
    push_cast
    rw [abs_of_nonneg (by positivity)]
    linarith [(Nat.cast_nonneg (v : ℕ) : (0 : ℝ) ≤ (v : ℕ))]
  have h3 : ∑ ℓ ∈ s, Real.log ℓ * h.A.aux_sym_9836 ℓ (aux_decl_305 h.ω (aux_sym_10033.aux_sym_8762 ((Q : 𝓞 L), (1 : 𝓞 L)) (d + 1)))
      (h.e _ (E.aux_decl_973 (d + 1))) ≤ h.A.aux_sym_358 (aux_decl_305 h.ω (aux_sym_10033.aux_sym_8762 ((Q : 𝓞 L), (1 : 𝓞 L)) (d + 1)))
      (h.e _ (E.aux_decl_973 (d + 1))) :=
    Summable.sum_le_tsum s (fun ℓ _ => mul_nonneg (aux_sym_5417 ℓ) (by rw [aux_sym_279.eq_of_matrix_lem_838]; exact ENNReal.toReal_nonneg))
      (aux_sym_279.log_of_matrix_lem hE)
  have hcard : (0 : ℝ) < Fintype.card h.D := by
    haveI : Nonempty h.D := h.ω.index_nonempty
    exact_mod_cast Fintype.card_pos
  rw [le_div_iff₀ hcard]
  calc Real.log Q * (aux_sym_3844.aux_sym_6360 (E.toAuxStruct29.aux_sym_10797 (d + 1) (d + 1)) - aux_sym_3844.aux_sym_6360 (E.aux_decl_973 (d + 1))) * Fintype.card h.D
      = ∑ v, c v * Real.log Q := by rw [← Finset.sum_mul, hcs]; ring
    _ ≤ ∑ v, c v * ∑ ℓ ∈ s, (padicValInt ℓ ((Q : ℤ) + ((v : ℕ) : ℤ)) : ℝ) * Real.log ℓ :=
        Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (h2 v) (hc0 v)
    _ = ∑ ℓ ∈ s, Real.log ℓ * ∑ v : Fin k, (padicValInt ℓ ((Q : ℤ) + ((v : ℕ) : ℤ)) : ℝ) * c v := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ℓ _ => Finset.sum_congr rfl fun v _ => by ring
    _ ≤ ∑ ℓ ∈ s, Real.log ℓ * h.A.aux_sym_9836 ℓ (aux_decl_305 h.ω (aux_sym_10033.aux_sym_8762 ((Q : 𝓞 L), (1 : 𝓞 L)) (d + 1)))
          (h.e _ (E.aux_decl_973 (d + 1))) :=
        Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left (h1 ℓ) (aux_sym_5417 ℓ)
    _ ≤ _ := h3

end GaloisNumberFieldNs13
end aux_sym_9833.Field

