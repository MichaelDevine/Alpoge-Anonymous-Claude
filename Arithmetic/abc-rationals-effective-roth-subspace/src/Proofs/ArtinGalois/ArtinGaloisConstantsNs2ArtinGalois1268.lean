import Proofs.ArtinGalois.ArtinGaloisHouseNsHouseCombinatoricsGraphLe
import Proofs.ArtinGalois.ArtinGaloisConstantsNs2ConstantsMvpolyPolyTot
import Proofs.PolynomialRings.ArtinGaloisConstantsNs2WittSubspace454
import Proofs.ArtinGalois.WittSubspaceNs940MvpolyPoly380
section

namespace ExplicitBounds.WittSubspaceNs940.ArtinGaloisConstantsNs2
open MvPolynomial IntermediateField ArtinGaloisHouseNs

def artinGaloisDef_1268 (b : ℕ) : ℕ := b + b * (b + 1)

def artinGaloisDef_434 (b : ℕ) : ℕ := artinGaloisDef_1268 b + b * artinGaloisDef_1268 b + 1

def artinGaloisDef_476 (b : ℕ) : ℕ := (b * b + 1) * artinGaloisDef_434 b + (b * b + 1) + 1

def artinGaloisDef_186 (b : ℕ) : ℕ := artinGaloisDef_1268 b * b + b + artinGaloisDef_434 b

def IsArtinGaloisLePred164 (b : ℕ) : ℕ :=
  b * (b * b * (artinGaloisDef_186 b + artinGaloisDef_476 b) + b * b) + 3 * b + (artinGaloisDef_1268 b * b + b)

private theorem abs_le_lem_1192 (b : ℕ) : artinGaloisDef_1268 b ≤ artinGaloisDef_434 b := by
  unfold artinGaloisDef_434
  omega

private theorem artin_galois_le_lem_3582 {X b e : ℕ} {x y : ℤ} (hX : 2 ≤ X) (he : e ≤ b)
    (hx : x.natAbs ≤ X ^ b) (hy : y.natAbs ≤ X ^ b) : (x - e * y).natAbs ≤ X ^ (2 * b) := by
  have h1 : (x - e * y).natAbs ≤ x.natAbs + e * y.natAbs := by
    simpa [Int.natAbs_mul] using Int.natAbs_sub_le x (e * y)
  have h2 : b + 1 ≤ X ^ b := Nat.lt_pow_self (by omega)
  have h3 := Nat.mul_le_mul he hy
  rw [two_mul, pow_add]
  nlinarith

private theorem sum_le_lem_1166 {X b s : ℕ} {x : ℤ} {e : Fin s → ℕ} {y : Fin s → ℤ}
    (hX : 2 ≤ X) (hs : s ≤ b) (he : ∀ i, e i ≤ b) (hx : x.natAbs ≤ X ^ b)
    (hy : ∀ i, (y i).natAbs ≤ X ^ b) : (x + ∑ i, (e i : ℤ) * y i).natAbs ≤ X ^ (3 * b) := by
  have hsum : (∑ i, (e i : ℤ) * y i).natAbs ≤ s * (b * X ^ b) := by
    refine (Int.natAbs_sum_le _ _).trans ?_
    simpa [Int.natAbs_mul] using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
      Nat.mul_le_mul (he i) (hy i)
  have hb : b + 1 ≤ X ^ b := Nat.lt_pow_self (by omega)
  have finrank_le_lem_260 := Nat.mul_le_mul_right (b * X ^ b) hs
  calc (x + ∑ i, (e i : ℤ) * y i).natAbs ≤ X ^ b + s * (b * X ^ b) :=
        (Int.natAbs_add_le _ _).trans (Nat.add_le_add hx hsum)
    _ ≤ (b + 1) * (b + 1) * X ^ b := by nlinarith
    _ ≤ X ^ b * X ^ b * X ^ b := by gcongr
    _ = X ^ (3 * b) := by ring

private theorem witt_subspace_le_lem_802 {X B m b : ℕ} {h c : ℤ} (hX : 2 ≤ X) (hh : h.natAbs ≤ X ^ B)
    (hc : c.natAbs ≤ X ^ b) (hm : m ≤ b) : (h ^ m * c).natAbs ≤ X ^ (B * b + b) := by
  rw [Int.natAbs_mul, Int.natAbs_pow, pow_add, pow_mul]
  exact Nat.mul_le_mul ((Nat.pow_le_pow_left hh m).trans (Nat.pow_le_pow_right (by positivity) hm))
    hc

private theorem artin_galois_eq_zero_lem_650 {s : ℕ} (χ : artinGaloisDef_1112 s →+* ℂ) (t' : Fin s → ℚ)
    (hχ : χ.comp artinGaloisDef_46 = (algebraMap ℚ ℂ).comp (aeval t').toRingHom) (y : artinGaloisDef_1112 s) (v : ℚ)
    (hy : χ y = algebraMap ℚ ℂ v) : (minpoly (mvpolyPolyDef_380 s) y).eval₂ (aeval t').toRingHom v = 0 := by
  apply (algebraMap ℚ ℂ).injective
  rw [map_zero, Polynomial.hom_eval₂, ← hχ, ← hy, ← Polynomial.hom_eval₂, ← Polynomial.aeval_def,
    minpoly.aeval, map_zero]

theorem combinatorics_graph_lt_of_poly_coeff_lem {R : Type} [CommRing R] (n : ℕ) (z : ℕ → R) (j : ℕ) :
    (Polynomial.X ^ n + ∑ k ∈ Finset.range n, Polynomial.C (z k) * Polynomial.X ^ k).coeff j =
      if j = n then 1 else if j < n then z j else 0 := by
  rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range]
  split_ifs <;> first | omega | simp

theorem artin_galois_nonempty_lem_22 (hSC : MvpolyPolyDerivStruct30) (h_step_hyp_59074 : IsMvpolyPolyLePred26) (h_le_hyp_1434 : CombinatoricsGraphNs1104)
    (h_mem_hyp_4030 : IsPolyCoeffLePred)
    (h_step_hyp_21180 : WittSubspaceNs704) (h_exp_hyp_84 : IsFinrankNatDegExistsPred6) {G : ℕ → ℕ} (hG : ∀ b, IsArtinGaloisLePred164 b ≤ G b)
    {X b s r d : ℕ}
    {a : Fin d → ℚ} (S : MatrixLinearStateNs X b (s + 1) r a) (hd : s + 1 + r = d) (hX : 2 ≤ X) (hdb : d ≤ b)
    (hrel : IsMvpolyPolyExistsPred246 X b S.combinatorics_graph_eq_of_finrank_lem) : Nonempty (MatrixLinearStateNs X (G b) s (r + 1) a) := by
  obtain ⟨H, h_ne_zero_hyp_280, hHs, h_eq_hyp_7448⟩ := hrel
  have hb : 1 ≤ b := by omega
  have hX1 : 1 ≤ X := by omega
  have h_eq_hyp_696 := hG b
  have h_step_hyp_14808 : 3 * b ≤ G b := ((Nat.le_add_left (3 * b) _).trans (Nat.le_add_right _ _)).trans h_eq_hyp_696
  have h_le_hyp_4176 : artinGaloisDef_1268 b * b + b ≤ G b := (Nat.le_add_left _ _).trans h_eq_hyp_696
  have hbound : ∀ β, β ≤ artinGaloisDef_186 b + artinGaloisDef_476 b → (s + 1) * (b * b * β + b * b) ≤ G b :=
    fun β hβ =>
      (Nat.mul_le_mul (by omega) (Nat.add_le_add_right (Nat.mul_le_mul_left _ hβ) _)).trans
        (((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans h_eq_hyp_696)
  obtain ⟨e, h₀, he, hh₀, hlc⟩ := tot_deg_exists_lem_10 H h_ne_zero_hyp_280
  have matrix_linear_eq_zero_lem_1192 : ∀ i, e i ≤ b := fun i => (he i).trans hHs.1
  obtain ⟨h_step_hyp_22700, h_step_hyp_17054⟩ := nat_deg_le_lem_146 hSC e H hX matrix_linear_eq_zero_lem_1192 hHs
  have h_eq_hyp_4422 := polynomial_rings_eq_lem_6390 e H S.combinatorics_graph_eq_of_finrank_lem
  rw [h_eq_hyp_7448] at h_eq_hyp_4422
  set t' : Fin s → ℚ := fun i => S.combinatorics_graph_eq_of_finrank_lem i.succ - e i * S.combinatorics_graph_eq_of_finrank_lem 0 with ht'
  have h_le_hyp_3420 : h₀.natAbs ≤ X ^ artinGaloisDef_1268 b := by
    have h := h_step_hyp_22700.2 (wittSubspaceDef_454 e H).natDegree
    rw [Polynomial.coeff_natDegree, hlc] at h
    exact artin_galois_le_of_mvpoly_poly_lem_6 h
  have hD : 1 ≤ (wittSubspaceDef_454 e H).natDegree := by
    by_contra h0
    have h_deriv_hyp_28 : (wittSubspaceDef_454 e H).natDegree = 0 := by omega
    have hc0 : (wittSubspaceDef_454 e H).coeff 0 = C h₀ := by rw [← h_deriv_hyp_28, Polynomial.coeff_natDegree, hlc]
    rw [Polynomial.eq_C_of_natDegree_eq_zero h_deriv_hyp_28, hc0, Polynomial.eval₂_C] at h_eq_hyp_4422
    exact hh₀ (by simpa using h_eq_hyp_4422)
  obtain ⟨χ, h_step_hyp_54734⟩ := h_le_hyp_1434 s fun i => algebraMap ℚ ℂ (t' i)
  have hχ : χ.comp artinGaloisDef_46 = (algebraMap ℚ ℂ).comp (aeval t').toRingHom := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun i => ?_)
    · exact RingHom.congr_fun (RingHom.ext_int ((χ.comp artinGaloisDef_46).comp C)
        (((algebraMap ℚ ℂ).comp (aeval t').toRingHom).comp C)) c
    · simp [h_step_hyp_54734]
  have h_step_hyp_27480 : ∀ c : ℤ, χ (artinGaloisDef_46 (C c)) = (c : ℂ) := fun c => by
    rw [← RingHom.comp_apply, hχ]
    simp
  have h_ne_zero_hyp_1144 : wittSubspaceDef_454 e H ≠ 0 := fun h => by rw [h, Polynomial.natDegree_zero] at hD; omega
  have hqm : ((Polynomial.integralNormalization (wittSubspaceDef_454 e H)).map artinGaloisDef_46).Monic :=
    (Polynomial.monic_integralNormalization h_ne_zero_hyp_1144).map _
  have h_eq_hyp_5950 : (χ.comp artinGaloisDef_46) (wittSubspaceDef_454 e H).leadingCoeff = (h₀ : ℂ) := by
    rw [hlc, RingHom.comp_apply, h_step_hyp_27480]
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : (((Polynomial.integralNormalization (wittSubspaceDef_454 e H)).map artinGaloisDef_46).map χ).IsRoot
      ((h₀ : ℂ) * algebraMap ℚ ℂ (S.combinatorics_graph_eq_of_finrank_lem 0)) := by
    rw [Polynomial.IsRoot.def, Polynomial.map_map, Polynomial.eval_map, ← h_eq_hyp_5950,
      Polynomial.integralNormalization_eval₂_leadingCoeff_mul hD, hχ, ← Polynomial.hom_eval₂,
      h_eq_hyp_4422, map_zero, mul_zero]
  obtain ⟨τ, h_step_hyp_26218, h_step_hyp_6512⟩ := h_step_hyp_21180 s _ χ _ hqm witt_subspace_prop_of_mvpoly_poly_lem_138
  have h_step_hyp_10044 : PolynomialRingsNs56 X (artinGaloisDef_434 b) τ := by
    refine h_mem_hyp_4030 X (artinGaloisDef_1268 b + b * artinGaloisDef_1268 b) s _ τ hX hqm (fun j => ?_) h_step_hyp_26218
    rw [Polynomial.coeff_map, Polynomial.integralNormalization_coeff]
    split_ifs
    · rw [map_one]
      exact artin_galois_eq_lem_1448 hX _
    · rw [hlc, map_mul, map_pow]
      refine combinatorics_graph_eq_lem_3968 h_step_hyp_59074 hX (combinatorics_graph_le_lem_846 h_step_hyp_59074 hX (combinatorics_graph_eq_lem_5010 h_step_hyp_59074 hX (h_step_hyp_22700.2 j))
        (abs_sum_lt_lem h_step_hyp_59074 hX (combinatorics_graph_eq_lem_5010 h_step_hyp_59074 hX (mvpoly_poly_tot_deg_le_lem_198 (σ := Fin s) h_le_hyp_3420)) _)) ?_
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
  have h_nat_deg_hyp_38 : (((Polynomial.integralNormalization (wittSubspaceDef_454 e H)).map artinGaloisDef_46).map
      (artinGaloisDef_1112 s).val.toRingHom).natDegree ≤ b :=
    (Polynomial.natDegree_map_le.trans Polynomial.natDegree_map_le).trans
      (Polynomial.natDegree_integralNormalization.trans_le h_step_hyp_17054)
  have zmodDef_48 : ∀ y : artinGaloisDef_1112 s, (artinGaloisDef_1112 s).val.toRingHom y = (y : artinGaloisDef_666 s) := fun _ => rfl
  obtain ⟨h_step_hyp_19296, -, h_le_hyp_5570, h_step_hyp_28106, h_mem_hyp_1912⟩ := finrank_le_of_poly_coeff_lem
    (⊥ : IntermediateField (artinGaloisDef_1536 s) (artinGaloisDef_666 s)) b (τ : artinGaloisDef_666 s) _ (hqm.map _) h_nat_deg_hyp_38
    (fun j => by
      rw [Polynomial.coeff_map, Polynomial.coeff_map, zmodDef_48, artin_galois_eq_lem_1376]
      exact IntermediateField.algebraMap_mem _ _)
    (Polynomial.IsRoot.map h_step_hyp_26218)
  rw [IntermediateField.finrank_bot, one_mul] at h_mem_hyp_1912
  have h_step_hyp_4394 : PolynomialRingsNs56 X (artinGaloisDef_186 b) (artinGaloisDef_46 (C (h₀ ^ (b - 1) * S.scale)) * τ) :=
    combinatorics_graph_le_lem_846 h_step_hyp_59074 hX (combinatorics_graph_eq_lem_5010 h_step_hyp_59074 hX
      (mvpoly_poly_tot_deg_le_lem_198 (witt_subspace_le_lem_802 hX h_le_hyp_3420 S.prop_fld_222.2 (by omega)))) h_step_hyp_10044
  have h_mem_hyp_206 : ((artinGaloisDef_46 (C (h₀ ^ (b - 1) * S.scale)) * τ : artinGaloisDef_1112 s) : artinGaloisDef_666 s) ∈ h_step_hyp_19296 := by
    rw [MulMemClass.coe_mul, artin_galois_eq_lem_1376]
    exact mul_mem (IntermediateField.algebraMap_mem _ _) h_le_hyp_5570
  have h_step_hyp_31312 : χ (artinGaloisDef_46 (C (h₀ ^ (b - 1) * S.scale)) * τ) =
      algebraMap ℚ ℂ ((h₀ : ℚ) ^ b * S.scale * S.combinatorics_graph_eq_of_finrank_lem 0) := by
    have deriv_coeff_nat_deg_le_lem_6 : (h₀ : ℂ) ^ b = (h₀ : ℂ) ^ (b - 1) * h₀ := by
      rw [← pow_succ, Nat.sub_add_cancel hb]
    rw [map_mul, h_step_hyp_27480, h_step_hyp_6512, map_mul, map_mul, map_pow, map_intCast, map_intCast, deriv_coeff_nat_deg_le_lem_6]
    push_cast
    ring
  have sumDef_264 : ∀ j : Fin r, ∃ y : artinGaloisDef_1112 s, PolynomialRingsNs56 X (artinGaloisDef_476 b) y ∧
      (∃ E : IntermediateField (artinGaloisDef_1536 s) (artinGaloisDef_666 s), (y : artinGaloisDef_666 s) ∈ E ∧
        FiniteDimensional (artinGaloisDef_1536 s) E ∧ Module.finrank (artinGaloisDef_1536 s) E ≤ b * b) ∧
      χ y = algebraMap ℚ ℂ ((h₀ : ℚ) ^ b * S.scale * ∑ l, (S.left (Sum.inr j) l : ℚ) * a l) := by
    intro j
    obtain ⟨h_step_hyp_27176, hMs, h_exp_hyp_50⟩ := S.prop_fld_488 j
    generalize S.eqn j = M at h_step_hyp_27176 hMs h_exp_hyp_50
    generalize ∑ l, (S.left (Sum.inr j) l : ℚ) * a l = u at h_exp_hyp_50 ⊢
    have h_step_hyp_12398 : M.eval₂ (aeval S.combinatorics_graph_eq_of_finrank_lem).toRingHom (S.scale * u) = 0 := h_exp_hyp_50
    rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, h_step_hyp_27176.coeff_natDegree, map_one,
      one_mul] at h_step_hyp_12398
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h_step_hyp_12398
    have hz : ∀ k : ℕ, ∃ z : artinGaloisDef_1112 s,
        PolynomialRingsNs56 X ((b * (M.natDegree - k) + 1) * artinGaloisDef_434 b + (b * (M.natDegree - k) + 1)) z ∧
        (z : artinGaloisDef_666 s) ∈ (artinGaloisDef_1536 s)⟮(τ : artinGaloisDef_666 s)⟯ ∧
        ∀ (χ' : artinGaloisDef_1112 s →+* ℂ) (c : ℂ), χ' τ = h₀ * c →
          χ' z = h₀ ^ (b * (M.natDegree - k)) * (wittSubspaceDef_454 e (M.coeff k)).eval₂ (χ'.comp artinGaloisDef_46) c := by
      intro k
      obtain ⟨h_mem_hyp_2486, h_le_hyp_12776⟩ := nat_deg_le_lem_146 hSC e (M.coeff k) hX matrix_linear_eq_zero_lem_1192 (hMs.2 k)
      refine artin_galois_mem_of_poly_nat_deg_lem h_step_hyp_59074 hX _ (h_mem_hyp_2486.mono hX1 le_rfl (abs_le_lem_1192 b)) ?_ h₀
        (h_le_hyp_3420.trans (Nat.pow_le_pow_right hX1 (abs_le_lem_1192 b))) τ h_step_hyp_10044
      rcases lt_or_ge k M.natDegree with hk | hk
      · exact h_le_hyp_12776.trans (Nat.le_mul_of_pos_right b (by omega))
      · rcases eq_or_lt_of_le hk with hk' | hk'
        · rw [← hk', h_step_hyp_27176.coeff_natDegree]
          simp [wittSubspaceDef_454]
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hk']
          simp [wittSubspaceDef_454]
    choose z h_mem_hyp_3410 h_mem_hyp_3330 h_step_hyp_15078 using hz
    have hnb : M.natDegree ≤ b := hMs.1
    generalize M.natDegree = n at h_step_hyp_12398 h_mem_hyp_3410 h_step_hyp_15078 hnb
    have h_step_hyp_38606 : ∀ k, χ (z k) =
        algebraMap ℚ ℂ ((h₀ : ℚ) ^ (b * (n - k)) * aeval S.combinatorics_graph_eq_of_finrank_lem (M.coeff k)) := by
      intro k
      rw [h_step_hyp_15078 k χ _ h_step_hyp_6512, hχ, ← Polynomial.hom_eval₂, ht', polynomial_rings_eq_lem_6390, map_mul, map_pow,
        map_intCast]
    have key : ((h₀ : ℚ) ^ b * S.scale * u) ^ n + ∑ k ∈ Finset.range n,
        (h₀ : ℚ) ^ (b * (n - k)) * aeval S.combinatorics_graph_eq_of_finrank_lem (M.coeff k) * ((h₀ : ℚ) ^ b * S.scale * u) ^ k
        = 0 := by
      have e1 : ∀ k ∈ Finset.range n, (h₀ : ℚ) ^ (b * (n - k)) * aeval S.combinatorics_graph_eq_of_finrank_lem (M.coeff k) *
          ((h₀ : ℚ) ^ b * S.scale * u) ^ k =
            (h₀ : ℚ) ^ (b * n) * (aeval S.combinatorics_graph_eq_of_finrank_lem (M.coeff k) * (S.scale * u) ^ k) := by
        intro k hk
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt (Finset.mem_range.mp hk)
        rw [show k + m + 1 - k = m + 1 by omega]
        ring
      rw [Finset.sum_congr rfl e1, ← Finset.mul_sum, mul_pow, mul_pow, ← pow_mul, mul_comm b n,
        mul_assoc, ← mul_add, add_comm, ← mul_pow, h_step_hyp_12398, mul_zero]
    set Q : Polynomial (artinGaloisDef_1112 s) :=
      Polynomial.X ^ n + ∑ k ∈ Finset.range n, Polynomial.C (z k) * Polynomial.X ^ k with hQ
    have matrix_linear_eq_lem_12664 : ∀ j, Q.coeff j = if j = n then 1 else if j < n then z j else 0 :=
      combinatorics_graph_lt_of_poly_coeff_lem n z
    have h_step_hyp_24324 : Q.natDegree ≤ n := Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun N hN => by
      rw [matrix_linear_eq_lem_12664, ite_eq_right (by omega), ite_eq_right (by omega)]
    have h_eq_hyp_5318 : Q.Monic :=
      Polynomial.monic_of_natDegree_le_of_coeff_eq_one n h_step_hyp_24324 (by rw [matrix_linear_eq_lem_12664, ite_eq_left rfl])
    have h_step_hyp_32882 : (Q.map χ).IsRoot (algebraMap ℚ ℂ ((h₀ : ℚ) ^ b * S.scale * u)) := by
      rw [Polynomial.IsRoot.def, Polynomial.eval_map, hQ]
      simp only [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum,
        Polynomial.eval₂_mul, Polynomial.eval₂_C, h_step_hyp_38606]
      rw [← map_zero (algebraMap ℚ ℂ), ← key]
      simp only [map_add, map_sum, map_mul, map_pow]
    obtain ⟨y, h_step_hyp_24100, h_step_hyp_3004⟩ := h_step_hyp_21180 s Q χ _ h_eq_hyp_5318 h_step_hyp_32882
    refine ⟨y, ?_, ?_, h_step_hyp_3004⟩
    · refine h_mem_hyp_4030 X ((b * b + 1) * artinGaloisDef_434 b + (b * b + 1)) s Q y hX h_eq_hyp_5318 (fun k => ?_) h_step_hyp_24100
      rw [matrix_linear_eq_lem_12664]
      split_ifs
      · exact artin_galois_eq_lem_1448 hX _
      · have hm : b * (n - k) ≤ b * b := Nat.mul_le_mul_left b (by omega)
        exact combinatorics_graph_eq_lem_3968 h_step_hyp_59074 hX (h_mem_hyp_3410 k)
          (Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.succ_le_succ hm)) (Nat.succ_le_succ hm))
      · exact artin_galois_eq_lem_4278 hX _
    · have hle : (artinGaloisDef_1536 s)⟮(τ : artinGaloisDef_666 s)⟯ ≤ h_step_hyp_19296 := IntermediateField.adjoin_simple_le_iff.mpr h_le_hyp_5570
      obtain ⟨E, -, h_submodule_mem_hyp_62, h_step_hyp_55114, hE⟩ := finrank_le_of_poly_coeff_lem h_step_hyp_19296 n (y : artinGaloisDef_666 s)
        (Q.map (artinGaloisDef_1112 s).val.toRingHom) (h_eq_hyp_5318.map _) (Polynomial.natDegree_map_le.trans h_step_hyp_24324)
        (fun k => by
          rw [Polynomial.coeff_map, matrix_linear_eq_lem_12664]
          split_ifs
          · rw [map_one]
            exact one_mem _
          · rw [zmodDef_48]
            exact hle (h_mem_hyp_3330 k)
          · rw [map_zero]
            exact zero_mem _)
        (Polynomial.IsRoot.map h_step_hyp_24100)
      exact ⟨E, h_submodule_mem_hyp_62, h_step_hyp_55114, hE.trans (Nat.mul_le_mul h_mem_hyp_1912 hnb)⟩
  choose core_arithmetic_prop_lem_288 h_step_hyp_55392 h_step_hyp_21160 h_step_hyp_664 using sumDef_264
  have h_step_hyp_10212 : (fun j : Fin s =>
      ∑ l, (((matrixMatrixDef_234 (r := r) e * S.left) (Sum.inl j) l : ℤ) : ℚ) * a l) = t' := by
    funext j
    simp only [artin_galois_prop_of_matrix_lem_22, Int.cast_sub, Int.cast_mul, Int.cast_natCast, sub_mul,
      Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
    rfl
  have h_sum_hyp_288 : ∑ l, (((matrixMatrixDef_234 (r := r) e * S.left) (Sum.inr 0) l : ℤ) : ℚ) * a l =
      S.combinatorics_graph_eq_of_finrank_lem 0 := by
    simp only [artin_galois_prop_of_matrix_lem_10, Fin.cons_zero]
    rfl
  have h_step_hyp_43604 : ∀ j : Fin r,
      ∑ l, (((matrixMatrixDef_234 (r := r) e * S.left) (Sum.inr j.succ) l : ℤ) : ℚ) * a l =
        ∑ l, (S.left (Sum.inr j) l : ℚ) * a l := fun j => by
    simp only [artin_galois_prop_of_matrix_lem_10, Fin.cons_succ]
  refine ⟨{
    left := matrixMatrixDef_234 (r := r) e * S.left
    right := S.right * IsMatrixAbsLtPred (r := r) e
    inv := ⟨?_, ?_, ?_, ?_⟩
    scale := h₀ ^ b * S.scale
    prop_fld_222 := ⟨mul_ne_zero (pow_ne_zero _ hh₀) S.prop_fld_222.1,
      (witt_subspace_le_lem_802 hX h_le_hyp_3420 S.prop_fld_222.2 le_rfl).trans (Nat.pow_le_pow_right hX1 h_le_hyp_4176)⟩
    eqn := Fin.cons (minpoly (mvpolyPolyDef_380 s) (artinGaloisDef_46 (C (h₀ ^ (b - 1) * S.scale)) * τ))
      fun j => minpoly (mvpolyPolyDef_380 s) (core_arithmetic_prop_lem_288 j)
    prop_fld_488 := fun i => ?_ }⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc S.left, S.inv.1, Matrix.one_mul,
      matrix_abs_eq_lem_6]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (IsMatrixAbsLtPred e), matrix_eq_lem_458,
      Matrix.one_mul, S.inv.2.1]
  · rintro (i | j) l
    · rw [artin_galois_prop_of_matrix_lem_22]
      exact (artin_galois_le_lem_3582 hX (matrix_linear_eq_zero_lem_1192 i) (S.inv.2.2.1 _ _) (S.inv.2.2.1 _ _)).trans
        (Nat.pow_le_pow_right hX1 (by omega))
    · rw [artin_galois_prop_of_matrix_lem_10]
      exact (S.inv.2.2.1 _ _).trans (Nat.pow_le_pow_right hX1 (by omega))
  · rintro l (i | j)
    · rw [artin_galois_prop_of_matrix_lem_16]
      exact (S.inv.2.2.2 _ _).trans (Nat.pow_le_pow_right hX1 (by omega))
    · refine Fin.cases ?_ (fun j' => ?_) j
      · rw [artin_galois_prop_of_matrix_lem_18]
        exact (sum_le_lem_1166 hX (by omega) matrix_linear_eq_zero_lem_1192 (S.inv.2.2.2 _ _)
          (fun _ => S.inv.2.2.2 _ _)).trans (Nat.pow_le_pow_right hX1 h_step_hyp_14808)
      · rw [artin_galois_prop_of_matrix_lem_28]
        exact (S.inv.2.2.2 _ _).trans (Nat.pow_le_pow_right hX1 (by omega))
  · refine Fin.cases ⟨minpoly.monic (integralClosure.isIntegral _), ?_, ?_⟩
      (fun j => ⟨minpoly.monic (integralClosure.isIntegral _), ?_, ?_⟩) i
    · exact (@h_exp_hyp_84 X (artinGaloisDef_186 b) (b * b) s h_step_hyp_19296 h_step_hyp_28106 _ h_mem_hyp_206 hX
        (h_mem_hyp_1912.trans (Nat.le_mul_of_pos_left b hb)) h_step_hyp_4394).1.mono hX1 le_rfl
        (hbound _ (Nat.le_add_right _ _))
    · rw [Fin.cons_zero, h_step_hyp_10212, h_sum_hyp_288, show ((h₀ ^ b * S.scale : ℤ) : ℚ) * S.combinatorics_graph_eq_of_finrank_lem 0 =
        (h₀ : ℚ) ^ b * S.scale * S.combinatorics_graph_eq_of_finrank_lem 0 by push_cast; ring]
      exact artin_galois_eq_zero_lem_650 χ t' hχ _ _ h_step_hyp_31312
    · obtain ⟨E, h_submodule_mem_hyp_62, h_step_hyp_55114, hE⟩ := h_step_hyp_21160 j
      exact (@h_exp_hyp_84 X (artinGaloisDef_476 b) (b * b) s E h_step_hyp_55114 _ h_submodule_mem_hyp_62 hX hE (h_step_hyp_55392 j)).1.mono hX1 le_rfl
        (hbound _ (Nat.le_add_left _ _))
    · rw [Fin.cons_succ, h_step_hyp_10212, h_step_hyp_43604, show ((h₀ ^ b * S.scale : ℤ) : ℚ) *
          ∑ l, (S.left (Sum.inr j) l : ℚ) * a l =
        (h₀ : ℚ) ^ b * S.scale * ∑ l, (S.left (Sum.inr j) l : ℚ) * a l by push_cast; ring]
      exact artin_galois_eq_zero_lem_650 χ t' hχ _ _ (h_step_hyp_664 j)

end ExplicitBounds.WittSubspaceNs940.ArtinGaloisConstantsNs2

namespace ExplicitBounds.WittSubspaceNs940
open ArtinGaloisConstantsNs2

theorem artin_galois_eq_lem_250 : IsArtinGaloisEqPred1332 :=
  fun hSC h_step_hyp_59074 h_le_hyp_1434 h_mem_hyp_4030 _ h_step_hyp_21180 _ h_exp_hyp_84 => ⟨IsArtinGaloisLePred164, fun _ _ hG _ _ _ _ _ _ S hd hX hdb hrel =>
    artin_galois_nonempty_lem_22 hSC h_step_hyp_59074 h_le_hyp_1434 h_mem_hyp_4030 h_step_hyp_21180 h_exp_hyp_84 hG S hd hX hdb hrel⟩

end ExplicitBounds.WittSubspaceNs940
