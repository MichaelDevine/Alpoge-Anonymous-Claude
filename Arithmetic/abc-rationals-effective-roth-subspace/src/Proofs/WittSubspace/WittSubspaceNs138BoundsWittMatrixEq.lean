import Proofs.CombinatoricsGraph.WittSubspaceUniversalNsDegreeMvpolyPoly482Part2
import Proofs.WittSubspace.WittSubspaceUniversalNsUniversalMvpolyPolyMatrixPart2

section

noncomputable section

namespace ExplicitBounds.PolynomialRingsNs1930.WittSubspaceNs138

open MvPolynomial WittJetPolynomials PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 PolynomialRingsNs1930.WittSubspaceDegreeNs
  PolynomialRingsNs1930.WittSubspaceDegreeNs.WittSubspaceDegreeNs2
open PolynomialRingsNs1930.WittSubspaceNs138.WittSubspaceUniversalNs

section WittSubspaceWeightNs6

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {s : ℕ}

private theorem witt_matrix_eq_of_mvpoly_lem (f : Fin s → MvPolynomial (Fin s) (WittVector p K)) :
    (Matrix.of fun i j => pderiv j (f i)).det.map (WittVector.constantCoeff (p := p) (R := K)) =
      (mvpolyPolyMatrixDef_120 p f).det := by
  rw [RingHom.map_det]
  rfl

private theorem witt_subspace_lt_lem_16 {m : ℕ} (v : Fin s × Fin m) : 0 < WittSubspaceNs940.wittSubspaceDef_150 p v := by
  unfold WittSubspaceNs940.wittSubspaceDef_150
  have := (Fact.out : p.Prime).pos
  positivity

private theorem tot_deg_le_of_witt_mvpoly_lem {g : ℕ} (f : Fin s → MvPolynomial (Fin s) (WittVector p K))
    (hf : ∀ i, (f i).totalDegree ≤ g) (i l : Fin s) : (mvpolyPolyMatrixDef_120 p f i l).totalDegree ≤ g :=
  (Finset.sup_mono (support_map_subset _ _)).trans ((WittSubspaceDegreeNs.WittSubspaceDegreeNs2.deriv_tot_deg_le_of_mvpoly_poly_lem_30 l (f
      i)).trans (hf i))

open Classical in
private def pre {R F : Type} [CommRing R] [CommRing F] [Algebra R F] (r : F) : R :=
  if h : ∃ a : R, algebraMap R F a = r then h.choose else 0

private theorem witt_subspace_eq_lem_3520 {R F : Type} [CommRing R] [CommRing F] [Algebra R F] {r : F}
    (h : ∃ a : R, algebraMap R F a = r) : algebraMap R F (pre r) = r := by
  unfold pre
  split_ifs
  exact h.choose_spec

private theorem witt_subspace_eq_of_inj_lem_22 {R F : Type} [CommRing R] [CommRing F] [Algebra R F]
    (hinj : Function.Injective (algebraMap R F)) : pre (0 : F) = (0 : R) :=
  hinj (by rw [witt_subspace_eq_lem_3520 ⟨0, map_zero _⟩, map_zero])

end WittSubspaceWeightNs6

section Bounds

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]

private theorem witt_subspace_prop_of_witt_mvpoly_lem_30 {t g : ℕ}
    (f : Fin (t + 1) → MvPolynomial (Fin (t + 1)) (WittVector p K))
    (hf : ∀ i, (f i).totalDegree ≤ g) (m : ℕ) (hΔ : (mvpolyPolyMatrixDef_120 p f).det ≠ 0) (k : ℕ) (hk : k < m)
    (i : Fin (t + 1)) :
    IsMvpolyPolyPrimeLtPred6 (F := FractionRing (MvPolynomial (Fin (t + 1)) K)) p f m k i ∈
        (mvpolyPolyDef_1098 (combinatoricsGraphDef_460 (FractionRing (MvPolynomial (Fin (t + 1)) K))) (WittSubspaceNs940.wittSubspaceDef_150 p)
            1).F
        ((((1 : ℕ) : ℤ) * (k + 1) - ((0 : ℕ) : ℤ)) * (p : ℤ) ^ (k + 1)) ∧
      IsMvpolyPolyPrimeLtPred6 (F := FractionRing (MvPolynomial (Fin (t + 1)) K)) p f m k i ∈
        (mvpolyPolyDef_1098 (combinatoricsGraphDef_80 (L := FractionRing (MvPolynomial (Fin (t + 1)) K)) (mvpolyPolyMatrixDef_120 p f).det)
          (WittSubspaceNs940.wittSubspaceDef_150 p) 0).F ((((2 : ℕ) : ℤ) * (k + 1) - ((1 : ℕ) : ℤ)) * (p : ℤ) ^ (k +
              1)) ∧
      IsMvpolyPolyPrimeLtPred6 (F := FractionRing (MvPolynomial (Fin (t + 1)) K)) p f m k i ∈
        (mvpolyPolyDef_1098 (WittSubspaceUniversalNs.wittSubspaceDef_172 (L := FractionRing (MvPolynomial (Fin (t + 1)) K)) (mvpolyPolyMatrixDef_120 p
            f).det hΔ)
          (WittSubspaceNs940.wittSubspaceDef_150 p) 0).F
        ((((2 * (t + 1) * g : ℕ) : ℤ) * (k + 1) - (((t + 1) * g : ℕ) : ℤ)) *
          (p : ℤ) ^ (k + 1)) := by
  classical
  set R := MvPolynomial (Fin (t + 1)) K with hR
  set F := FractionRing R with hF
  set Δ := (mvpolyPolyMatrixDef_120 p f).det with h_step_hyp_61278
  set d : F := algebraMap R F Δ with hd
  have hinj : Function.Injective (algebraMap R F) := IsFractionRing.injective R F
  have core_arithmetic_exists_lem_828 : d ≠ 0 := fun h => hΔ (hinj (by rw [← hd, h, map_zero]))
  have : CharP (WittSubspaceNs940.mvpolyPolyDef_128 F (t + 1) m) p :=
    charP_of_injective_algebraMap (algebraMap K (WittSubspaceNs940.mvpolyPolyDef_128 F (t + 1) m)).injective p
  set S := WittSubspaceNs940.mvpolyPolyDef_128 F (t + 1) m with hS
  have h_mem_hyp_1054 : ∀ r : K, algebraMap K S r = C (algebraMap K F r) := fun r => by
    rw [MvPolynomial.algebraMap_apply]
  have h_step_hyp_63322 : ∀ {x : ℤ} (r : F), 0 ≤ x → r ∈ (combinatoricsGraphDef_460 F).F x := fun r hx h => absurd h (by omega)
  have hadj : ∀ i l, ((mvpolyPolyMatrixDef_120 p f).adjugate i l).totalDegree ≤ t * g := fun i l => by
    simpa using tot_deg_le_of_mvpoly_poly_lem_280 (mvpolyPolyMatrixDef_120 p f) (tot_deg_le_of_witt_mvpoly_lem f hf) i l
  have hinv : ∀ k i l, wittMvpolyPolyDef_70 p f k i l * d ^ p ^ (k + 1) =
      algebraMap R F ((mvpolyPolyMatrixDef_120 p f).adjugate i l ^ p ^ (k + 1)) := fun k i l => by
    rw [wittMvpolyPolyDef_70, map_pow, ← mul_pow]
    congr 1
    change (d⁻¹ * _) * d = _
    rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ core_arithmetic_exists_lem_828, one_mul]
  have hYX : ∀ k (l : Fin (t + 1)) (hk : k < m), mvpolyPolyDef_290 (F := F) m k l = X (l, ⟨k, hk⟩) :=
    fun k l hk => by simp only [mvpolyPolyDef_290, hk, dite_true]
  have h_mem_hyp_2086 : ∀ k : ℕ, (0 : ℤ) < (p : ℤ) ^ (k + 1) := fun k => by
    have := (Fact.out : p.Prime).pos
    positivity
  have h_step_hyp_45420 : ∀ {x : ℤ} (r : F) (a : R), 0 ≤ x → r * d ^ x.toNat = algebraMap R F a →
      r ∈ (combinatoricsGraphDef_80 (L := F) Δ).F x := fun r a hx h => ⟨fun h' => absurd h' (by omega), a, h⟩
  have h_step_hyp_18996 : ∀ {x : ℤ} (r : F) (e : ℕ) (a : R), r * d ^ e = algebraMap R F a →
      (a.totalDegree : ℤ) ≤ x + e * Δ.totalDegree → r ∈ (WittSubspaceUniversalNs.wittSubspaceDef_172 (L := F) Δ hΔ).F x :=
    fun r e a h h' => ⟨e, a, h, Or.inl h'⟩
  have h_le_hyp_3118 : ∀ r : K, algebraMap K F r = algebraMap R F (algebraMap K R r) := fun r =>
    IsScalarTower.algebraMap_apply K R F r
  have h_dvd_hyp_110 : ∀ k : ℕ, ((1 : ℕ) : ℤ) * (p : ℤ) ^ (k + 1) = ((p ^ (k + 1) : ℕ) : ℤ) := fun k => by
    push_cast; ring
  refine ⟨witt_subspace_prop_of_witt_mvpoly_lem_58 (F := F) p f g hf m _ (mono_prop_lem_14 (mono_eq_lem_44 F) _ _)
    (fun r => by rw [h_mem_hyp_1054]; exact combinatorics_graph_mem_lem_356 _ _ (h_step_hyp_63322 _ le_rfl)) 0 1 0 0
    (fun l => combinatorics_graph_mem_lem_356 _ _ (h_step_hyp_63322 _ le_rfl))
    (fun k i l => combinatorics_graph_mem_lem_356 _ _ (h_step_hyp_63322 _ (by simp)))
    (fun k l hk => by
      rw [hYX k l hk]
      convert combinatorics_graph_mem_lem_132 (combinatoricsGraphDef_460 F) (WittSubspaceNs940.wittSubspaceDef_150 p) 1 (l, ⟨k, hk⟩) using 2
      simp [WittSubspaceNs940.wittSubspaceDef_150])
    (by omega) (by omega) k hk i, ?_, ?_⟩
  · refine witt_subspace_prop_of_witt_mvpoly_lem_58 (F := F) p f g hf m _ (mono_prop_lem_14 (mvpoly_poly_mono_lt_lem Δ) _ _)
      (fun r => by
        rw [h_mem_hyp_1054]
        exact combinatorics_graph_mem_lem_356 _ _ (h_step_hyp_45420 _ (algebraMap K R r) le_rfl (by simp [h_le_hyp_3118])))
      0 2 1 1
      (fun l => combinatorics_graph_mem_lem_356 _ _ (h_step_hyp_45420 _ (X l) le_rfl (by simp; rfl)))
      (fun k i l => combinatorics_graph_mem_lem_356 _ _ (by
        rw [h_dvd_hyp_110]
        exact h_step_hyp_45420 _ _ (by positivity) (by rw [Int.toNat_natCast]; exact hinv k i l)))
      (fun k l hk => by
        rw [hYX k l hk]
        refine mono_prop_lem_14 (mvpoly_poly_mono_lt_lem Δ) _ _ ?_
          (combinatorics_graph_mem_lem_132 (combinatoricsGraphDef_80 (L := F) Δ) (WittSubspaceNs940.wittSubspaceDef_150 p) 0 _)
        have := h_mem_hyp_2086 k
        push_cast
        nlinarith)
      (by omega) (by omega) k hk i
  · refine witt_subspace_prop_of_witt_mvpoly_lem_58 (F := F) p f g hf m _ (mono_prop_lem_14 (mono_mem_lem_16 Δ hΔ) _ _)
      (fun r => by
        rw [h_mem_hyp_1054]
        exact combinatorics_graph_mem_lem_356 _ _ (h_step_hyp_18996 _ 0 (algebraMap K R r) (by simp [h_le_hyp_3118])
          (by
            change ((C r : MvPolynomial (Fin (t + 1)) K).totalDegree : ℤ) ≤ _
            simp)))
      1 (2 * (t + 1) * g) ((t + 1) * g) (t * g)
      (fun l => combinatorics_graph_mem_lem_356 _ _ (h_step_hyp_18996 _ 0 (X l) (by simp; rfl) (by simp [totalDegree_X])))
      (fun k i l => combinatorics_graph_mem_lem_356 _ _ (h_step_hyp_18996 _ _ _ (hinv k i l) (by
        have h1 := totalDegree_pow ((mvpolyPolyMatrixDef_120 p f).adjugate i l) (p ^ (k + 1))
        have h2 := hadj i l
        have h3 : ((((mvpolyPolyMatrixDef_120 p f).adjugate i l ^ p ^ (k + 1)).totalDegree : ℕ) : ℤ) ≤
            ((p ^ (k + 1) * (t * g) : ℕ) : ℤ) := by
          exact_mod_cast h1.trans (Nat.mul_le_mul_left _ h2)
        push_cast at h3 ⊢
        nlinarith [h_mem_hyp_2086 k])))
      (fun k l hk => by
        rw [hYX k l hk]
        refine mono_prop_lem_14 (mono_mem_lem_16 Δ hΔ) _ _ ?_
          (combinatorics_graph_mem_lem_132 (WittSubspaceUniversalNs.wittSubspaceDef_172 (L := F) Δ hΔ) (WittSubspaceNs940.wittSubspaceDef_150 p) 0 _)
        have := h_mem_hyp_2086 k
        push_cast
        rw [zero_mul]
        refine mul_nonneg ?_ this.le
        nlinarith [mul_nonneg (mul_nonneg (Int.natCast_nonneg t) (Int.natCast_nonneg g))
          (Int.natCast_nonneg k), mul_nonneg (Int.natCast_nonneg g) (Int.natCast_nonneg k),
          Int.natCast_nonneg g])
      (Nat.le_of_eq (by ring)) (Nat.le_of_eq (by ring)) k hk i

end Bounds

section h_step_hyp_54036

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]

private theorem witt_subspace_prop_of_witt_mvpoly_lem_94 {t : ℕ}
    (f : Fin (t + 1) → MvPolynomial (Fin (t + 1)) (WittVector p K)) (m : ℕ)
    (hΔ : (mvpolyPolyMatrixDef_120 p f).det ≠ 0)
    (η : Fin (t + 1) × Fin m → WittSubspaceNs940.mvpolyPolyDef_128 (MvPolynomial (Fin (t + 1)) K) (t + 1) m)
    (hη : ∀ v, map (algebraMap _ (FractionRing (MvPolynomial (Fin (t + 1)) K))) (η v) =
      C (algebraMap _ (FractionRing (MvPolynomial (Fin (t + 1)) K)) (mvpolyPolyMatrixDef_120 p f).det ^ (2 *
          WittSubspaceNs940.wittSubspaceDef_150 p v)) *
        IsMvpolyPolyPrimeLtPred6 (F := FractionRing (MvPolynomial (Fin (t + 1)) K)) p f m v.2 v.1)
    (A : Type) [CommRing A] [Algebra K A] (x : ArtinGaloisNs1088 p (Fin (t + 1)) A) (v : Fin (t + 1) × Fin m) :
    aeval (fun l => (x l).coeff 0) (mvpolyPolyMatrixDef_120 p f).det ^ (2 * WittSubspaceNs940.wittSubspaceDef_150 p v) * (x v.1).coeff
        (v.2 + 1) =
      eval₂ (aeval fun l => (x l).coeff 0).toRingHom
        (fun v' => (WittSubspaceNs940.wittMvpolyPolyDef_6 p K x (f v'.1)).coeff (v'.2 + 1)) (η v) := by
  set R := MvPolynomial (Fin (t + 1)) K with hR
  set F := FractionRing R with hF
  set Δ := (mvpolyPolyMatrixDef_120 p f).det with h_step_hyp_61278
  obtain ⟨hι, hgen⟩ := witt_subspace_prop_of_witt_mvpoly_lem_68 p f hΔ m v.2 v.2.2 v.1
  set U := MvPolynomial (Fin (t + 1) × ℕ) K with hU
  let ρ : R →+* U := (rename fun l : Fin (t + 1) => (l, 0)).toRingHom
  let polynomial_rings_eq_lem_2682 : Fin (t + 1) × Fin m → U := fun v' =>
    (WittSubspaceNs940.wittMvpolyPolyDef_6 p K (schemeDef_232 p (t + 1)) (f v'.1)).coeff (v'.2 + 1)
  have hcomp : (algebraMap U (FractionRing U)).comp ρ =
      (IsFractionRing.lift hι).comp (algebraMap R F) :=
    RingHom.ext fun r => by
      rw [RingHom.comp_apply, RingHom.comp_apply, IsFractionRing.lift_algebraMap]
      rfl
  have h_step_hyp_19092 : rename
      (fun l : Fin (t + 1) => (l, 0)) Δ ^ (2 * WittSubspaceNs940.wittSubspaceDef_150 p v) * X (v.1, (v.2 : ℕ) + 1) =
      eval₂ ρ polynomial_rings_eq_lem_2682 (η v) := by
    apply IsFractionRing.injective U (FractionRing U)
    rw [eval₂_comp_left, hcomp, ← eval₂_map, hη, eval₂_mul, eval₂_C]
    erw [hgen]
    rw [map_mul, map_pow, map_pow, IsFractionRing.lift_algebraMap]
    rfl
  let ψ : U →ₐ[K] A := aeval fun abs_exists_lem_148 : Fin (t + 1) × ℕ => (x abs_exists_lem_148.1).coeff abs_exists_lem_148.2
  have h_step_hyp_46422 : ∀ l n, ψ (X (l, n)) = (x l).coeff n := fun l n => aeval_X (R := K) _ _
  have h_coeff_eq_hyp_12 : (ψ : U →+* A).comp ρ = (aeval fun l => (x l).coeff 0).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      change ψ (rename _ (C r)) = aeval _ (C r)
      rw [rename_C]
      change aeval (R := K) (fun abs_exists_lem_148 : Fin (t + 1) × ℕ => (x abs_exists_lem_148.1).coeff abs_exists_lem_148.2) (C r) = _
      rw [aeval_C, aeval_C]
    · intro l
      change ψ (rename _ (X l)) = aeval _ (X l)
      rw [rename_X, h_step_hyp_46422, aeval_X]
  have h_step_hyp_47396 : ∀ v', ψ (polynomial_rings_eq_lem_2682 v') = (WittSubspaceNs940.wittMvpolyPolyDef_6 p K x (f v'.1)).coeff (v'.2 + 1) := by
    intro v'
    have mvpoly_poly_coeff_eq_lem_106 := witt_eq_of_mvpoly_lem_50 p ψ (schemeDef_232 p (t + 1)) (f v'.1)
    have hx : (fun l => WittVector.map (ψ : U →+* A) (schemeDef_232 p (t + 1) l)) = x := by
      funext l
      refine WittVector.ext fun n => ?_
      rw [WittVector.map_coeff]
      exact h_step_hyp_46422 l n
    rw [hx] at mvpoly_poly_coeff_eq_lem_106
    rw [← mvpoly_poly_coeff_eq_lem_106, WittVector.map_coeff]
    rfl
  have e1 : ψ (rename (fun l : Fin (t + 1) => (l, 0)) Δ) = aeval (fun l => (x l).coeff 0) Δ := by
    rw [show ψ = aeval (fun abs_exists_lem_148 : Fin (t + 1) × ℕ => (x abs_exists_lem_148.1).coeff abs_exists_lem_148.2) from rfl, aeval_rename]
    rfl
  rw [← e1, ← h_step_hyp_46422, ← map_pow, ← map_mul, h_step_hyp_19092, ← AlgHom.coe_toRingHom, eval₂_comp_left, h_coeff_eq_hyp_12]
  congr 1
  funext v'
  exact h_step_hyp_47396 v'

end h_step_hyp_54036

theorem abs_exists_lem_430 : IsWittMvpolyPolyExistsPred18 := by
  intro p _ K _ _ s m g f hf
  classical
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · exact ⟨fun _ => 0, fun v => v.1.elim0, fun A _ _ x v => v.1.elim0⟩
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
  have h_step_hyp_61754 : ∀ (A : Type) [CommRing A] [Algebra K A] (x : ArtinGaloisNs1088 p (Fin (t + 1)) A),
      (WittSubspaceNs940.wittMvpolyPolyDef_6 p K x (Matrix.of fun i j => pderiv j (f i)).det).coeff 0 =
        aeval (fun l => (x l).coeff 0) (mvpolyPolyMatrixDef_120 p f).det := by
    intro A _ _ x
    rw [witt_coeff_eq_of_mvpoly_lem, witt_matrix_eq_of_mvpoly_lem]
  by_cases hΔ : (mvpolyPolyMatrixDef_120 p f).det = 0
  · refine ⟨fun _ => 0, fun v => ⟨fun a ha => by simp at ha, fun b => by simp⟩,
      fun A _ _ x v => ?_⟩
    rw [h_step_hyp_61754, hΔ, map_zero, zero_pow (by have := witt_subspace_lt_lem_16 (p := p) v; omega), zero_mul, eval₂_zero]
  set R := MvPolynomial (Fin (t + 1)) K with hR
  set F := FractionRing R with hF
  have hinj : Function.Injective (algebraMap R F) := IsFractionRing.injective R F
  set Δ := (mvpolyPolyMatrixDef_120 p f).det with h_step_hyp_61278
  set d : F := algebraMap R F Δ with hd
  have h_mem_hyp_2086 : ∀ k : ℕ, (0 : ℤ) < (p : ℤ) ^ (k + 1) := fun k => by
    have := (Fact.out : p.Prime).pos
    positivity
  have hδ : (Δ.totalDegree : ℤ) ≤ (t + 1) * g := by
    have := det_card_le_of_mvpoly_poly_lem_14 (mvpolyPolyMatrixDef_120 p f) (fun _ => g) (tot_deg_le_of_witt_mvpoly_lem f hf)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at this
    exact_mod_cast this
  have h_eq_hyp_5796 : ∀ v : Fin (t + 1) × Fin m,
      ((WittSubspaceNs940.wittSubspaceDef_150 p v : ℕ) : ℤ) = (((v.2 : ℕ) : ℤ) + 1) * (p : ℤ) ^ ((v.2 : ℕ) + 1) :=
          fun v => by
    simp [WittSubspaceNs940.wittSubspaceDef_150]
  let ξ : Fin (t + 1) × Fin m → WittSubspaceNs940.mvpolyPolyDef_128 F (t + 1) m :=
      fun v => IsMvpolyPolyPrimeLtPred6 (F := F) p f m v.2 v.1
  let val_fld_48 : Fin (t + 1) × Fin m → WittSubspaceNs940.mvpolyPolyDef_128 F (t + 1) m :=
      fun v => C (d ^ (2 * WittSubspaceNs940.wittSubspaceDef_150 p v)) * ξ v
  have key : ∀ (c : F) (z : ℤ) (N : ℕ), z ≤ N → (∃ a : R, c * d ^ z.toNat = algebraMap R F a) →
      ∃ a : R, algebraMap R F a = d ^ N * c := by
    rintro c z N hz ⟨a, ha⟩
    have h_le_hyp_13008 : z.toNat ≤ N := by omega
    refine ⟨a * Δ ^ (N - z.toNat), ?_⟩
    rw [map_mul, map_pow, ← ha, ← hd, ← Nat.add_sub_cancel' h_le_hyp_13008, pow_add, Nat.add_sub_cancel' h_le_hyp_13008]
    ring
  have hexists : ∀ v b, ∃ a : R, algebraMap R F a = (val_fld_48 v).coeff b := by
    intro v b
    obtain ⟨-, h⟩ := (witt_subspace_prop_of_witt_mvpoly_lem_30 f hf m hΔ v.2 v.2.2 v.1).2.1 b
    have := key _ _ (2 * WittSubspaceNs940.wittSubspaceDef_150 p v) ?_ h
    · change ∃ a, _ = (C (d ^ (2 * WittSubspaceNs940.wittSubspaceDef_150 p v)) * ξ v).coeff b
      rw [coeff_C_mul]
      exact this
    · have := h_mem_hyp_2086 v.2
      have hw := h_eq_hyp_5796 v
      push_cast
      nlinarith
  let η : Fin (t + 1) × Fin m → WittSubspaceNs940.mvpolyPolyDef_128 R (t + 1) m := fun v =>
    ∑ b ∈ (val_fld_48 v).support, monomial b (pre ((val_fld_48 v).coeff b))
  have h_step_hyp_33820 : ∀ v b, (η v).coeff b = pre ((val_fld_48 v).coeff b) := by
    intro v b
    simp only [η, coeff_sum, coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs with hb
    · rfl
    · rw [notMem_support_iff.1 hb, witt_subspace_eq_of_inj_lem_22 hinj]
  have h_step_hyp_620 : ∀ v, map (algebraMap R F) (η v) = val_fld_48 v := fun v => by
    ext b
    rw [coeff_map, h_step_hyp_33820, witt_subspace_eq_lem_3520 (hexists v b)]
  refine ⟨η, fun v => ⟨?_, fun b => ?_⟩, fun A _ _ x v => ?_⟩
  · intro a ha
    rw [mem_support_iff, h_step_hyp_33820] at ha
    have hc : (ξ v).coeff a ≠ 0 := fun h0 => ha (by
      change pre (R := R) ((C (d ^ (2 * WittSubspaceNs940.wittSubspaceDef_150 p v)) * ξ v).coeff a) = 0
      rw [coeff_C_mul, h0, mul_zero, witt_subspace_eq_of_inj_lem_22 hinj])
    by_contra hlt
    rw [not_le] at hlt
    refine hc ((witt_subspace_prop_of_witt_mvpoly_lem_30 f hf m hΔ v.2 v.2.2 v.1).1 a ?_)
    have h1 := (Nat.cast_lt (α := ℤ)).2 hlt
    rw [h_eq_hyp_5796] at h1
    push_cast at h1 ⊢
    linarith
  · rw [h_step_hyp_33820]
    have hr := (witt_subspace_prop_of_witt_mvpoly_lem_30 f hf m hΔ v.2 v.2.2 v.1).2.2 b
    have ha : (ξ v).coeff b * d ^ (2 * WittSubspaceNs940.wittSubspaceDef_150 p v) = algebraMap R F (pre ((val_fld_48 v).coeff
        b)) := by
      rw [witt_subspace_eq_lem_3520 (hexists v b)]
      change _ = (C (d ^ (2 * WittSubspaceNs940.wittSubspaceDef_150 p v)) * ξ v).coeff b
      rw [coeff_C_mul, mul_comm]
    rcases tot_deg_eq_zero_of_mvpoly_poly_lem_2 Δ hΔ hr ha with h | h
    · have h4 : ((pre (R := R) ((val_fld_48 v).coeff b)).totalDegree : ℤ) ≤
          ((4 * (t + 1) * g * WittSubspaceNs940.wittSubspaceDef_150 p v : ℕ) : ℤ) := by
        have hw := h_eq_hyp_5796 v
        have hq := h_mem_hyp_2086 v.2
        have prop_fld_1140 := mul_le_mul_of_nonneg_left hδ
          (by positivity : (0 : ℤ) ≤ 2 * (((v.2 : ℕ) : ℤ) + 1) * (p : ℤ) ^ ((v.2 : ℕ) + 1))
        push_cast at h ⊢
        rw [hw] at h ⊢
        nlinarith [mul_nonneg (mul_nonneg (by positivity : (0 : ℤ) ≤ (t : ℤ) + 1)
          (Int.natCast_nonneg g)) hq.le]
      have h5 : 4 * (t + 1) * g * WittSubspaceNs940.wittSubspaceDef_150 p v ≤ 4 * (t + 1 + 1) * (g + 1) *
          WittSubspaceNs940.wittSubspaceDef_150 p v := by
        gcongr <;> omega
      exact (Nat.cast_le.1 h4).trans h5
    · rw [h, totalDegree_zero]
      exact Nat.zero_le _
  · rw [h_step_hyp_61754]
    exact witt_subspace_prop_of_witt_mvpoly_lem_94 f m hΔ η h_step_hyp_620 A x v

end ExplicitBounds.PolynomialRingsNs1930.WittSubspaceNs138
