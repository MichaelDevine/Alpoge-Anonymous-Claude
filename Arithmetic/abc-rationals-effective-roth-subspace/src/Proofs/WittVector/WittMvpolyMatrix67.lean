import Proofs.MvPolynomial.MvpolyMatrixDet180
import Proofs.WittVector.WittMvpolyMatrix59

section

noncomputable section

namespace aux_sym_4781.aux_sym_9190.AuxNs896

open MvPolynomial aux_sym_6310 aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_9190.AuxNs351
  aux_sym_9190.AuxNs351.AuxNs702
open aux_sym_9190.AuxNs896.AuxNs2144

section AuxNs5739

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {s : ℕ}

private theorem witt_mvpoly_lem_5 (f : Fin s → MvPolynomial (Fin s) (WittVector p K)) :
    (Matrix.of fun i j => pderiv j (f i)).det.map (WittVector.constantCoeff (p := p) (R := K)) =
      (aux_decl_876 p f).det := by
  rw [RingHom.map_det]
  rfl

private theorem aux_lt_lem_114 {m : ℕ} (v : Fin s × Fin m) : 0 < aux_sym_8528.auxDef_1566 p v := by
  unfold aux_sym_8528.auxDef_1566
  have := (Fact.out : p.Prime).pos
  positivity

private theorem mvpoly_le_of_witt_lem {g : ℕ} (f : Fin s → MvPolynomial (Fin s) (WittVector p K))
    (hf : ∀ i, (f i).totalDegree ≤ g) (i l : Fin s) : (aux_decl_876 p f i l).totalDegree ≤ g :=
  (Finset.sup_mono (support_map_subset _ _)).trans ((AuxNs351.AuxNs702.aux_sym_6705 l (f
      i)).trans (hf i))

open Classical in
private def pre {R F : Type} [CommRing R] [CommRing F] [Algebra R F] (r : F) : R :=
  if h : ∃ a : R, algebraMap R F a = r then h.choose else 0

private theorem alg_hom_eq_lem_412 {R F : Type} [CommRing R] [CommRing F] [Algebra R F] {r : F}
    (h : ∃ a : R, algebraMap R F a = r) : algebraMap R F (pre r) = r := by
  unfold pre
  split_ifs
  exact h.choose_spec

private theorem eq_of_alg_hom_lem_288 {R F : Type} [CommRing R] [CommRing F] [Algebra R F]
    (hinj : Function.Injective (algebraMap R F)) : pre (0 : F) = (0 : R) :=
  hinj (by rw [alg_hom_eq_lem_412 ⟨0, map_zero _⟩, map_zero])

end AuxNs5739

section Bounds

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]

private theorem mvpoly_det_mem_of_witt_lem {t g : ℕ}
    (f : Fin (t + 1) → MvPolynomial (Fin (t + 1)) (WittVector p K))
    (hf : ∀ i, (f i).totalDegree ≤ g) (m : ℕ) (hΔ : (aux_decl_876 p f).det ≠ 0) (k : ℕ) (hk : k < m)
    (i : Fin (t + 1)) :
    wittMvpolyDef_7 (F := FractionRing (MvPolynomial (Fin (t + 1)) K)) p f m k i ∈
        (auxDef_10656 (auxDef_8996 (FractionRing (MvPolynomial (Fin (t + 1)) K))) (aux_sym_8528.auxDef_1566 p)
            1).F
        ((((1 : ℕ) : ℤ) * (k + 1) - ((0 : ℕ) : ℤ)) * (p : ℤ) ^ (k + 1)) ∧
      wittMvpolyDef_7 (F := FractionRing (MvPolynomial (Fin (t + 1)) K)) p f m k i ∈
        (auxDef_10656 (algHomDef_26 (L := FractionRing (MvPolynomial (Fin (t + 1)) K)) (aux_decl_876 p f).det)
          (aux_sym_8528.auxDef_1566 p) 0).F ((((2 : ℕ) : ℤ) * (k + 1) - ((1 : ℕ) : ℤ)) * (p : ℤ) ^ (k +
              1)) ∧
      wittMvpolyDef_7 (F := FractionRing (MvPolynomial (Fin (t + 1)) K)) p f m k i ∈
        (auxDef_10656 (AuxNs2144.auxDef_1737 (L := FractionRing (MvPolynomial (Fin (t + 1)) K)) (aux_decl_876 p
            f).det hΔ)
          (aux_sym_8528.auxDef_1566 p) 0).F
        ((((2 * (t + 1) * g : ℕ) : ℤ) * (k + 1) - (((t + 1) * g : ℕ) : ℤ)) *
          (p : ℤ) ^ (k + 1)) := by
  classical
  set R := MvPolynomial (Fin (t + 1)) K with hR
  set F := FractionRing R with hF
  set Δ := (aux_decl_876 p f).det with h_step_54219
  set d : F := algebraMap R F Δ with hd
  have hinj : Function.Injective (algebraMap R F) := IsFractionRing.injective R F
  have aux_sym_6653 : d ≠ 0 := fun h => hΔ (hinj (by rw [← hd, h, map_zero]))
  have : CharP (aux_sym_8528.mvpolyDef_24 F (t + 1) m) p :=
    charP_of_injective_algebraMap (algebraMap K (aux_sym_8528.mvpolyDef_24 F (t + 1) m)).injective p
  set S := aux_sym_8528.mvpolyDef_24 F (t + 1) m with hS
  have h_step_13127 : ∀ r : K, algebraMap K S r = C (algebraMap K F r) := fun r => by
    rw [MvPolynomial.algebraMap_apply]
  have h_step_56076 : ∀ {x : ℤ} (r : F), 0 ≤ x → r ∈ (auxDef_8996 F).F x := fun r hx h => absurd h (by omega)
  have hadj : ∀ i l, ((aux_decl_876 p f).adjugate i l).totalDegree ≤ t * g := fun i l => by
    simpa using mvpoly_matrix_le_lem_3 (aux_decl_876 p f) (mvpoly_le_of_witt_lem f hf) i l
  have hinv : ∀ k i l, wittMvpolyMatrixDef_14 p f k i l * d ^ p ^ (k + 1) =
      algebraMap R F ((aux_decl_876 p f).adjugate i l ^ p ^ (k + 1)) := fun k i l => by
    rw [wittMvpolyMatrixDef_14, map_pow, ← mul_pow]
    congr 1
    change (d⁻¹ * _) * d = _
    rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ aux_sym_6653, one_mul]
  have hYX : ∀ k (l : Fin (t + 1)) (hk : k < m), auxDef_2734 (F := F) m k l = X (l, ⟨k, hk⟩) :=
    fun k l hk => by simp only [auxDef_2734, hk, dite_true]
  have h_step_27044 : ∀ k : ℕ, (0 : ℤ) < (p : ℤ) ^ (k + 1) := fun k => by
    have := (Fact.out : p.Prime).pos
    positivity
  have h_step_40090 : ∀ {x : ℤ} (r : F) (a : R), 0 ≤ x → r * d ^ x.toNat = algebraMap R F a →
      r ∈ (algHomDef_26 (L := F) Δ).F x := fun r a hx h => ⟨fun h' => absurd h' (by omega), a, h⟩
  have h_step_16794 : ∀ {x : ℤ} (r : F) (e : ℕ) (a : R), r * d ^ e = algebraMap R F a →
      (a.totalDegree : ℤ) ≤ x + e * Δ.totalDegree → r ∈ (AuxNs2144.auxDef_1737 (L := F) Δ hΔ).F x :=
    fun r e a h h' => ⟨e, a, h, Or.inl h'⟩
  have h_step_11496 : ∀ r : K, algebraMap K F r = algebraMap R F (algebraMap K R r) := fun r =>
    IsScalarTower.algebraMap_apply K R F r
  have h_step_23624 : ∀ k : ℕ, ((1 : ℕ) : ℤ) * (p : ℤ) ^ (k + 1) = ((p ^ (k + 1) : ℕ) : ℤ) := fun k => by
    push_cast; ring
  refine ⟨lt_of_witt_mvpoly_lem (F := F) p f g hf m _ (aux_mono_lem_61 (aux_mono_lem_47 F) _ _)
    (fun r => by rw [h_step_13127]; exact aux_mem_lem_2498 _ _ (h_step_56076 _ le_rfl)) 0 1 0 0
    (fun l => aux_mem_lem_2498 _ _ (h_step_56076 _ le_rfl))
    (fun k i l => aux_mem_lem_2498 _ _ (h_step_56076 _ (by simp)))
    (fun k l hk => by
      rw [hYX k l hk]
      convert aux_mem_lem_874 (auxDef_8996 F) (aux_sym_8528.auxDef_1566 p) 1 (l, ⟨k, hk⟩) using 2
      simp [aux_sym_8528.auxDef_1566])
    (by omega) (by omega) k hk i, ?_, ?_⟩
  · refine lt_of_witt_mvpoly_lem (F := F) p f g hf m _ (aux_mono_lem_61 (aux_mono_lem_56 Δ) _ _)
      (fun r => by
        rw [h_step_13127]
        exact aux_mem_lem_2498 _ _ (h_step_40090 _ (algebraMap K R r) le_rfl (by simp [h_step_11496])))
      0 2 1 1
      (fun l => aux_mem_lem_2498 _ _ (h_step_40090 _ (X l) le_rfl (by simp; rfl)))
      (fun k i l => aux_mem_lem_2498 _ _ (by
        rw [h_step_23624]
        exact h_step_40090 _ _ (by positivity) (by rw [Int.toNat_natCast]; exact hinv k i l)))
      (fun k l hk => by
        rw [hYX k l hk]
        refine aux_mono_lem_61 (aux_mono_lem_56 Δ) _ _ ?_
          (aux_mem_lem_874 (algHomDef_26 (L := F) Δ) (aux_sym_8528.auxDef_1566 p) 0 _)
        have := h_step_27044 k
        push_cast
        nlinarith)
      (by omega) (by omega) k hk i
  · refine lt_of_witt_mvpoly_lem (F := F) p f g hf m _ (aux_mono_lem_61 (aux_mono_lem_158 Δ hΔ) _ _)
      (fun r => by
        rw [h_step_13127]
        exact aux_mem_lem_2498 _ _ (h_step_16794 _ 0 (algebraMap K R r) (by simp [h_step_11496])
          (by
            change ((C r : MvPolynomial (Fin (t + 1)) K).totalDegree : ℤ) ≤ _
            simp)))
      1 (2 * (t + 1) * g) ((t + 1) * g) (t * g)
      (fun l => aux_mem_lem_2498 _ _ (h_step_16794 _ 0 (X l) (by simp; rfl) (by simp [totalDegree_X])))
      (fun k i l => aux_mem_lem_2498 _ _ (h_step_16794 _ _ _ (hinv k i l) (by
        have h1 := totalDegree_pow ((aux_decl_876 p f).adjugate i l) (p ^ (k + 1))
        have h2 := hadj i l
        have h3 : ((((aux_decl_876 p f).adjugate i l ^ p ^ (k + 1)).totalDegree : ℕ) : ℤ) ≤
            ((p ^ (k + 1) * (t * g) : ℕ) : ℤ) := by
          exact_mod_cast h1.trans (Nat.mul_le_mul_left _ h2)
        push_cast at h3 ⊢
        nlinarith [h_step_27044 k])))
      (fun k l hk => by
        rw [hYX k l hk]
        refine aux_mono_lem_61 (aux_mono_lem_158 Δ hΔ) _ _ ?_
          (aux_mem_lem_874 (AuxNs2144.auxDef_1737 (L := F) Δ hΔ) (aux_sym_8528.auxDef_1566 p) 0 _)
        have := h_step_27044 k
        push_cast
        rw [zero_mul]
        refine mul_nonneg ?_ this.le
        nlinarith [mul_nonneg (mul_nonneg (Int.natCast_nonneg t) (Int.natCast_nonneg g))
          (Int.natCast_nonneg k), mul_nonneg (Int.natCast_nonneg g) (Int.natCast_nonneg k),
          Int.natCast_nonneg g])
      (Nat.le_of_eq (by ring)) (Nat.le_of_eq (by ring)) k hk i

end Bounds

section h_step_47819

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]

private theorem det_coeff_of_witt_lem {t : ℕ}
    (f : Fin (t + 1) → MvPolynomial (Fin (t + 1)) (WittVector p K)) (m : ℕ)
    (hΔ : (aux_decl_876 p f).det ≠ 0)
    (η : Fin (t + 1) × Fin m → aux_sym_8528.mvpolyDef_24 (MvPolynomial (Fin (t + 1)) K) (t + 1) m)
    (hη : ∀ v, map (algebraMap _ (FractionRing (MvPolynomial (Fin (t + 1)) K))) (η v) =
      C (algebraMap _ (FractionRing (MvPolynomial (Fin (t + 1)) K)) (aux_decl_876 p f).det ^ (2 *
          aux_sym_8528.auxDef_1566 p v)) *
        wittMvpolyDef_7 (F := FractionRing (MvPolynomial (Fin (t + 1)) K)) p f m v.2 v.1)
    (A : Type) [CommRing A] [Algebra K A] (x : aux_sym_3628 p (Fin (t + 1)) A) (v : Fin (t + 1) × Fin m) :
    aeval (fun l => (x l).coeff 0) (aux_decl_876 p f).det ^ (2 * aux_sym_8528.auxDef_1566 p v) * (x v.1).coeff
        (v.2 + 1) =
      eval₂ (aeval fun l => (x l).coeff 0).toRingHom
        (fun v' => (aux_sym_8528.wittMvpolyRingHomDef p K x (f v'.1)).coeff (v'.2 + 1)) (η v) := by
  set R := MvPolynomial (Fin (t + 1)) K with hR
  set F := FractionRing R with hF
  set Δ := (aux_decl_876 p f).det with h_step_54219
  obtain ⟨hι, hgen⟩ := of_witt_mvpoly_lem_18 p f hΔ m v.2 v.2.2 v.1
  set U := MvPolynomial (Fin (t + 1) × ℕ) K with hU
  let ρ : R →+* U := (rename fun l : Fin (t + 1) => (l, 0)).toRingHom
  let aux_sym_4131 : Fin (t + 1) × Fin m → U := fun v' =>
    (aux_sym_8528.wittMvpolyRingHomDef p K (aux_decl_903 p (t + 1)) (f v'.1)).coeff (v'.2 + 1)
  have hcomp : (algebraMap U (FractionRing U)).comp ρ =
      (IsFractionRing.lift hι).comp (algebraMap R F) :=
    RingHom.ext fun r => by
      rw [RingHom.comp_apply, RingHom.comp_apply, IsFractionRing.lift_algebraMap]
      rfl
  have h_step_16888 : rename
      (fun l : Fin (t + 1) => (l, 0)) Δ ^ (2 * aux_sym_8528.auxDef_1566 p v) * X (v.1, (v.2 : ℕ) + 1) =
      eval₂ ρ aux_sym_4131 (η v) := by
    apply IsFractionRing.injective U (FractionRing U)
    rw [eval₂_comp_left, hcomp, ← eval₂_map, hη, eval₂_mul, eval₂_C]
    erw [hgen]
    rw [map_mul, map_pow, map_pow, IsFractionRing.lift_algebraMap]
    rfl
  let ψ : U →ₐ[K] A := aeval fun aux_sym_3262 : Fin (t + 1) × ℕ => (x aux_sym_3262.1).coeff aux_sym_3262.2
  have h_step_41002 : ∀ l n, ψ (X (l, n)) = (x l).coeff n := fun l n => aeval_X (R := K) _ _
  have h_step_8296 : (ψ : U →+* A).comp ρ = (aeval fun l => (x l).coeff 0).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      change ψ (rename _ (C r)) = aeval _ (C r)
      rw [rename_C]
      change aeval (R := K) (fun aux_sym_3262 : Fin (t + 1) × ℕ => (x aux_sym_3262.1).coeff aux_sym_3262.2) (C r) = _
      rw [aeval_C, aeval_C]
    · intro l
      change ψ (rename _ (X l)) = aeval _ (X l)
      rw [rename_X, h_step_41002, aeval_X]
  have h_step_41890 : ∀ v', ψ (aux_sym_4131 v') = (aux_sym_8528.wittMvpolyRingHomDef p K x (f v'.1)).coeff (v'.2 + 1) := by
    intro v'
    have aux_sym_5060 := witt_of_mvpoly_alg_hom_lem p ψ (aux_decl_903 p (t + 1)) (f v'.1)
    have hx : (fun l => WittVector.map (ψ : U →+* A) (aux_decl_903 p (t + 1) l)) = x := by
      funext l
      refine WittVector.ext fun n => ?_
      rw [WittVector.map_coeff]
      exact h_step_41002 l n
    rw [hx] at aux_sym_5060
    rw [← aux_sym_5060, WittVector.map_coeff]
    rfl
  have e1 : ψ (rename (fun l : Fin (t + 1) => (l, 0)) Δ) = aeval (fun l => (x l).coeff 0) Δ := by
    rw [show ψ = aeval (fun aux_sym_3262 : Fin (t + 1) × ℕ => (x aux_sym_3262.1).coeff aux_sym_3262.2) from rfl, aeval_rename]
    rfl
  rw [← e1, ← h_step_41002, ← map_pow, ← map_mul, h_step_16888, ← AlgHom.coe_toRingHom, eval₂_comp_left, h_step_8296]
  congr 1
  funext v'
  exact h_step_41890 v'

end h_step_47819

theorem aux_lem_25359 : wittMvpolyMatrixDef_4 := by
  intro p _ K _ _ s m g f hf
  classical
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · exact ⟨fun _ => 0, fun v => v.1.elim0, fun A _ _ x v => v.1.elim0⟩
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
  have h_step_54652 : ∀ (A : Type) [CommRing A] [Algebra K A] (x : aux_sym_3628 p (Fin (t + 1)) A),
      (aux_sym_8528.wittMvpolyRingHomDef p K x (Matrix.of fun i j => pderiv j (f i)).det).coeff 0 =
        aeval (fun l => (x l).coeff 0) (aux_decl_876 p f).det := by
    intro A _ _ x
    rw [witt_coeff_of_mvpoly_lem, witt_mvpoly_lem_5]
  by_cases hΔ : (aux_decl_876 p f).det = 0
  · refine ⟨fun _ => 0, fun v => ⟨fun a ha => by simp at ha, fun b => by simp⟩,
      fun A _ _ x v => ?_⟩
    rw [h_step_54652, hΔ, map_zero, zero_pow (by have := aux_lt_lem_114 (p := p) v; omega), zero_mul, eval₂_zero]
  set R := MvPolynomial (Fin (t + 1)) K with hR
  set F := FractionRing R with hF
  have hinj : Function.Injective (algebraMap R F) := IsFractionRing.injective R F
  set Δ := (aux_decl_876 p f).det with h_step_54219
  set d : F := algebraMap R F Δ with hd
  have h_step_27044 : ∀ k : ℕ, (0 : ℤ) < (p : ℤ) ^ (k + 1) := fun k => by
    have := (Fact.out : p.Prime).pos
    positivity
  have hδ : (Δ.totalDegree : ℤ) ≤ (t + 1) * g := by
    have := mvpoly_det_le_of_matrix_lem_9 (aux_decl_876 p f) (fun _ => g) (mvpoly_le_of_witt_lem f hf)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at this
    exact_mod_cast this
  have h_step_33335 : ∀ v : Fin (t + 1) × Fin m,
      ((aux_sym_8528.auxDef_1566 p v : ℕ) : ℤ) = (((v.2 : ℕ) : ℤ) + 1) * (p : ℤ) ^ ((v.2 : ℕ) + 1) :=
          fun v => by
    simp [aux_sym_8528.auxDef_1566]
  let ξ : Fin (t + 1) × Fin m → aux_sym_8528.mvpolyDef_24 F (t + 1) m :=
      fun v => wittMvpolyDef_7 (F := F) p f m v.2 v.1
  let aux_sym_444 : Fin (t + 1) × Fin m → aux_sym_8528.mvpolyDef_24 F (t + 1) m :=
      fun v => C (d ^ (2 * aux_sym_8528.auxDef_1566 p v)) * ξ v
  have key : ∀ (c : F) (z : ℤ) (N : ℕ), z ≤ N → (∃ a : R, c * d ^ z.toNat = algebraMap R F a) →
      ∃ a : R, algebraMap R F a = d ^ N * c := by
    rintro c z N hz ⟨a, ha⟩
    have h_step_46842 : z.toNat ≤ N := by omega
    refine ⟨a * Δ ^ (N - z.toNat), ?_⟩
    rw [map_mul, map_pow, ← ha, ← hd, ← Nat.add_sub_cancel' h_step_46842, pow_add, Nat.add_sub_cancel' h_step_46842]
    ring
  have hexists : ∀ v b, ∃ a : R, algebraMap R F a = (aux_sym_444 v).coeff b := by
    intro v b
    obtain ⟨-, h⟩ := (mvpoly_det_mem_of_witt_lem f hf m hΔ v.2 v.2.2 v.1).2.1 b
    have := key _ _ (2 * aux_sym_8528.auxDef_1566 p v) ?_ h
    · change ∃ a, _ = (C (d ^ (2 * aux_sym_8528.auxDef_1566 p v)) * ξ v).coeff b
      rw [coeff_C_mul]
      exact this
    · have := h_step_27044 v.2
      have hw := h_step_33335 v
      push_cast
      nlinarith
  let η : Fin (t + 1) × Fin m → aux_sym_8528.mvpolyDef_24 R (t + 1) m := fun v =>
    ∑ b ∈ (aux_sym_444 v).support, monomial b (pre ((aux_sym_444 v).coeff b))
  have h_step_29796 : ∀ v b, (η v).coeff b = pre ((aux_sym_444 v).coeff b) := by
    intro v b
    simp only [η, coeff_sum, coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs with hb
    · rfl
    · rw [notMem_support_iff.1 hb, eq_of_alg_hom_lem_288 hinj]
  have h_step_496 : ∀ v, map (algebraMap R F) (η v) = aux_sym_444 v := fun v => by
    ext b
    rw [coeff_map, h_step_29796, alg_hom_eq_lem_412 (hexists v b)]
  refine ⟨η, fun v => ⟨?_, fun b => ?_⟩, fun A _ _ x v => ?_⟩
  · intro a ha
    rw [mem_support_iff, h_step_29796] at ha
    have hc : (ξ v).coeff a ≠ 0 := fun h0 => ha (by
      change pre (R := R) ((C (d ^ (2 * aux_sym_8528.auxDef_1566 p v)) * ξ v).coeff a) = 0
      rw [coeff_C_mul, h0, mul_zero, eq_of_alg_hom_lem_288 hinj])
    by_contra hlt
    rw [not_le] at hlt
    refine hc ((mvpoly_det_mem_of_witt_lem f hf m hΔ v.2 v.2.2 v.1).1 a ?_)
    have h1 := (Nat.cast_lt (α := ℤ)).2 hlt
    rw [h_step_33335] at h1
    push_cast at h1 ⊢
    linarith
  · rw [h_step_29796]
    have hr := (mvpoly_det_mem_of_witt_lem f hf m hΔ v.2 v.2.2 v.1).2.2 b
    have ha : (ξ v).coeff b * d ^ (2 * aux_sym_8528.auxDef_1566 p v) = algebraMap R F (pre ((aux_sym_444 v).coeff
        b)) := by
      rw [alg_hom_eq_lem_412 (hexists v b)]
      change _ = (C (d ^ (2 * aux_sym_8528.auxDef_1566 p v)) * ξ v).coeff b
      rw [coeff_C_mul, mul_comm]
    rcases aux_sym_1239 Δ hΔ hr ha with h | h
    · have h4 : ((pre (R := R) ((aux_sym_444 v).coeff b)).totalDegree : ℤ) ≤
          ((4 * (t + 1) * g * aux_sym_8528.auxDef_1566 p v : ℕ) : ℤ) := by
        have hw := h_step_33335 v
        have hq := h_step_27044 v.2
        have aux_sym_5513 := mul_le_mul_of_nonneg_left hδ
          (by positivity : (0 : ℤ) ≤ 2 * (((v.2 : ℕ) : ℤ) + 1) * (p : ℤ) ^ ((v.2 : ℕ) + 1))
        push_cast at h ⊢
        rw [hw] at h ⊢
        nlinarith [mul_nonneg (mul_nonneg (by positivity : (0 : ℤ) ≤ (t : ℤ) + 1)
          (Int.natCast_nonneg g)) hq.le]
      have h5 : 4 * (t + 1) * g * aux_sym_8528.auxDef_1566 p v ≤ 4 * (t + 1 + 1) * (g + 1) *
          aux_sym_8528.auxDef_1566 p v := by
        gcongr <;> omega
      exact (Nat.cast_le.1 h4).trans h5
    · rw [h, totalDegree_zero]
      exact Nat.zero_le _
  · rw [h_step_54652]
    exact det_coeff_of_witt_lem f m hΔ η h_step_496 A x v

end aux_sym_4781.aux_sym_9190.AuxNs896
