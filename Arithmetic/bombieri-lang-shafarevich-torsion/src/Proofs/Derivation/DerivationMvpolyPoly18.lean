import Proofs.General.AuxDefs6
import Proofs.Valuation.ValuationDerivationPolyMem

noncomputable section

open MvPolynomial IsLocalRing aux_sym_4033

namespace aux_sym_7646

theorem aux_lem_20593 : derivationMvpolyMatrixDef_5 → matrixDef_278 := by
  intro aux_sym_9404 s N d
  refine ⟨(N + N * ((s + 1) * d)).factorial, Nat.factorial_pos _, ?_⟩
  intro k _ _ F Y hq hF hT hY hact
  have hm : ∀ m : ℕ, m < N + N * ((s + 1) * d) → (m : k) + 1 ≠ 0 := by
    intro m h h0
    obtain ⟨c, hc⟩ := Nat.dvd_factorial (Nat.succ_pos m) (Nat.succ_le_of_lt h)
    apply hq
    rw [hc, Nat.cast_mul, Nat.cast_succ, h0, zero_mul]
  obtain ⟨K, _, _, O, u, _, hO, hu⟩ := AuxNs4685.aux_sym_195 k
  obtain ⟨g, aux_sym_8921, h0, hD, h1⟩ := AuxNs4685.aux_sym_10904 Y hY fun m h => hm m (by omega)
  let c : k →+* Polynomial k := Polynomial.C
  let φ : Polynomial k →+* K := (Polynomial.aeval u : Polynomial k →ₐ[k] K).toRingHom
  let D : Derivation k (Polynomial k) (Polynomial k) := Polynomial.derivative'
  have hφ : map φ (map c F) = map (algebraMap k K) F := by
    rw [map_map]
    congr 2
    ext a
    simp [φ, c]
  obtain ⟨aux_sym_8407, -, -, -, -, aux_sym_6691, -⟩ := aux_sym_9404 s N k F
  obtain ⟨-, -, -, -, -, a2, -, a3, -, aux_sym_6438⟩ := aux_sym_9404 s N (Polynomial k) (map c F)
  obtain ⟨-, -, -, e1, -, -, -, -, e2, -⟩ := aux_sym_9404 s N K (map (algebraMap k K) F)
  have hz : ∀ h : Matrix (Fin N) (Fin N) (Polynomial k), aux_sym_6299 h (0 : aux_sym_6570 s N (Polynomial k)) = 0 := fun h => map_zero _
  have aux_sym_6653 : derivationCoeffSumDef D (map c F) = 0 := by
    ext1 α
    rw [(aux_sym_6438 k D).1, coeff_map]
    exact Polynomial.derivative_C
  have hd : derivationCoeffSumDef D (aux_sym_6299 g.val (map c F)) = 0 := by
    rw [(aux_sym_6438 k D).2.2.2 g, aux_sym_6653, hz, zero_add, a3, hD, ← mul_assoc, Units.mul_inv, one_mul, mul_assoc, Units.mul_inv,
      mul_one, ← (aux_sym_6691 _ c).2.1, hact, map_zero, hz]
  have hB : ∀ α, ((aux_sym_6299 g.val (map c F)).coeff α).natDegree ≤ N * ((s + 1) * d) := by
    intro α
    rw [← AuxNs4685.aux_iff_lem_586 O hO hu]
    have h2 := e2 O.toSubring (u⁻¹ ^ N • g.val.map φ) (fun β => by
      rw [coeff_map]
      exact hO _) (fun i j => (AuxNs4685.aux_iff_lem_586 O hO hu _ _).2 (aux_sym_8921 i j)) α
    rw [(e1 d ((aux_sym_6691 K (algebraMap k K)).2.2.2.2 d hF)).2.1, coeff_C_mul, ← pow_mul, ← hφ, ← (a2 K φ).1, coeff_map] at h2
    exact h2
  have hP : aux_sym_6299 g.val (map c F) = map c F := by
    have h3 : map (Polynomial.constantCoeff : Polynomial k →+* k) (map c F) = F := by
      ext α
      simp [coeff_map, c]
    have h2 := (a2 k Polynomial.constantCoeff).1 g.val
    rw [h0, h3, aux_sym_8407] at h2
    ext1 α
    have h4 : Polynomial.derivative ((aux_sym_6299 g.val (map c F)).coeff α) = 0 := by
      have h5 := ((aux_sym_9404 s N (Polynomial k) (aux_sym_6299 g.val (map c F))).2.2.2.2.2.2.2.2.2 k D).1 α
      rw [hd] at h5
      exact h5.symm
    have aux_sym_10106 : ((aux_sym_6299 g.val (map c F)).coeff α).coeff 0 = F.coeff α := by
      rw [← Polynomial.constantCoeff_apply, ← coeff_map, h2]
    rw [AuxNs4685.const (fun m h => hm m (by omega)) (hB α) h4, aux_sym_10106, coeff_map]
  have hg := hT K O (Units.map (φ.mapMatrix : Matrix (Fin N) (Fin N) (Polynomial k) →+* _).toMonoidHom g) hO (by
    have h2 := (a2 K φ).1 g.val
    rw [hP, hφ] at h2
    exact h2.symm)
  ext i j
  have h2 : (g.val i j).natDegree ≤ 0 := by
    rw [← AuxNs4685.aux_iff_lem_586 O hO hu, pow_zero, one_mul]
    exact hg i j
  rw [← h1]
  exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

end aux_sym_7646
