module
public import Proofs.PolynomialRings.PolynomialRingsNs1676PolynomialRingsEqPart2
public import Proofs.PolynomialRings.PolynomialRingsNs1676PolynomialRingsEq
public import Proofs.PolynomialRings.PolynomialRingsNs1788PolynomialRingsEq

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.PolynomialRingsNs1676
open MvPolynomial PolynomialRingsNs832

private theorem card_le_lem_712 {g q E C coreArithmeticDef_1114 l b d J k K e Z D : ℕ} (hK : K = 16 * g ^ 3)
    (he : e = K * J + Z)
    (val_fld_2826 : 1 ≤ E) (hE : E ≤ 2 ^ g) (polynomial_rings_eq_lem_774 : 1 ≤ q) (hq : q ≤ 2 ^ g) (hd : d ≤ g)
    (hD : D = E ^ (3 * K + 2) * (q ^ J) ^ K * (E ^ 4) ^ e)
    (IsConvexMeasureExistsPred82 : coreArithmeticDef_1114 * l ^ ((b + 1) * g) * C ^ g * 2 ^ ((3 * K + 2) * g ^ 3) < Z)
    (hk : l ^ k ≤ l * (C * D ^ d)) :
    coreArithmeticDef_1114 * (l ^ (k + b)) ^ g < 2 ^ (e * (K + 1)) := by
  have hD1 : 1 ≤ D := by
    rw [hD]
    exact Nat.mul_pos (Nat.mul_pos (pow_pos val_fld_2826 _) (pow_pos (pow_pos polynomial_rings_eq_lem_774 _) _))
      (pow_pos (pow_pos val_fld_2826 _) _)
  have h_step_hyp_27566 : D ≤ (2 ^ g) ^ (3 * K + 2 + J * K + 4 * e) := by
    calc D = E ^ (3 * K + 2) * (q ^ J) ^ K * (E ^ 4) ^ e := hD
      _ ≤ (2 ^ g) ^ (3 * K + 2) * ((2 ^ g) ^ J) ^ K * ((2 ^ g) ^ 4) ^ e := by gcongr
      _ = (2 ^ g) ^ (3 * K + 2 + J * K + 4 * e) := by ring
  have hA : (C * D ^ d) ^ g ≤ C ^ g * 2 ^ (g ^ 3 * (3 * K + 2 + J * K + 4 * e)) := by
    calc (C * D ^ d) ^ g = C ^ g * D ^ (d * g) := by ring
      _ ≤ C ^ g * D ^ (g * g) := by gcongr
      _ ≤ C ^ g * ((2 ^ g) ^ (3 * K + 2 + J * K + 4 * e)) ^ (g * g) := by gcongr
      _ = C ^ g * 2 ^ (g ^ 3 * (3 * K + 2 + J * K + 4 * e)) := by ring
  have hJK : J * K ≤ e := by rw [he, mul_comm J]; exact Nat.le_add_right _ _
  have matrix_linear_eq_lem_5150 : e + g ^ 3 * (J * K + 4 * e) ≤ e * (K + 1) := by
    have h1 : g ^ 3 * (J * K) ≤ g ^ 3 * e := Nat.mul_le_mul_left _ hJK
    subst hK
    have key : ∀ G e J : ℕ, G * (J * (16 * G)) ≤ G * e →
        e + G * (J * (16 * G) + 4 * e) ≤ e * (16 * G + 1) :=
      fun G e J h => by nlinarith [h, Nat.zero_le (G * e)]
    exact key _ _ _ h1
  have h_step_hyp_56416 : coreArithmeticDef_1114 * l ^ ((b + 1) * g) * C ^ g * 2 ^ ((3 * K + 2) * g ^ 3) < 2 ^ e :=
    IsConvexMeasureExistsPred82.trans_le ((he ▸ Nat.le_add_left Z (K * J)).trans Nat.lt_two_pow_self.le)
  calc coreArithmeticDef_1114 * (l ^ (k + b)) ^ g = coreArithmeticDef_1114 * l ^ (b * g) * (l ^ k) ^ g := by ring
    _ ≤ coreArithmeticDef_1114 * l ^ (b * g) * (l * (C * D ^ d)) ^ g := by gcongr
    _ = coreArithmeticDef_1114 * l ^ ((b + 1) * g) * (C * D ^ d) ^ g := by ring
    _ ≤ coreArithmeticDef_1114 * l ^ ((b + 1) * g) * (C ^ g * 2 ^ (g ^ 3 * (3 * K + 2 + J      * K + 4 * e))) := by gcongr
    _ = coreArithmeticDef_1114 * l ^ ((b + 1) * g) * C ^ g * 2 ^ ((3 * K + 2) * g ^ 3) *
        2 ^ (g ^ 3 * (J * K + 4 * e)) := by ring
    _ < 2 ^ e * 2 ^ (g ^ 3 * (J * K + 4 * e)) := Nat.mul_lt_mul_of_pos_right    h_step_hyp_56416 (by positivity)
    _ ≤ 2 ^ (e * (K + 1)) := by rw [← pow_add]; exact Nat.pow_le_pow_right      (by norm_num) matrix_linear_eq_lem_5150

private theorem abs_le_lem_308 {g : ℕ} (hg : 2 ≤ g) : g + 2 ≤ 2 ^ g := by
  have h1 : g - 2 < 2 ^ (g - 2) := Nat.lt_two_pow_self
  have h4 : 2 ^ (g - 2) * 2 ^ 2 = 2 ^ g := by rw [← pow_add, Nat.sub_add_cancel hg]
  omega

variable {κ : Type} [Field κ] {r n : ℕ}
  {law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) κ} {V : Type} [AddCommGroup V]
  (c : MvpolyPolyStruct308 law V)

theorem polynomial_rings_prop_of_ncard_abs_lem (IsPolyCoeffNatDegLePred6 : ArtinGaloisNs2028) {g q : ℕ} (hq : 2 ≤ q) (hrq : r + q ≤ g) (h_step_hyp_28838 : abelianHeightsDef_752 law ≤ g)
    (π : Module.End ℤ V) (hπ : ∀ v x, c.Has v x → c.Has (π v) fun l => x l ^ q) {W : Type} [AddCommGroup W]
    (s : Module.End ℤ W) (φ : W →+ V) (hφ : ∀ w, φ (s w) = π (φ w)) (log_height_le_lem_26 : MatrixLinearNs18 (⊤ : AddSubgroup W))
    (h_exists_hyp_262 : ∀ w : W, IsOfFinAddOrder w) (hfin : ∀ m : ℕ, m ≠ 0 → {w : W | m • w = 0}.Finite) {coreArithmeticDef_1114 : ℕ}
    (h_log_le_hyp_870 : ∀ m : ℕ, m ≠ 0 → {w : W | m • w = 0}.ncard ≤ coreArithmeticDef_1114 * m ^ g) (coeff_ne_zero_of_val_lem : ∃ w, φ w ≠ 0) :
    ∃ C₀ : ℕ, ∀ J : ℕ, 0 < J → ∃ ψ : Polynomial ℤ, ψ ≠ 0 ∧ ψ.natDegree ≤ 16 * g ^ 3 ∧
      (∀ i, |ψ.coeff i| < 2 ^ (16 * g ^ 3 * J + C₀)) ∧
      dim c (⇑(Polynomial.aeval (π ^ J) ψ) '' Set.range φ) < dim c (Set.range φ) := by
  classical
  obtain ⟨C, val_fld_5594, hC⟩ := polynomial_rings_eq_zero_lem_26 c IsPolyCoeffNatDegLePred6 φ
  obtain ⟨l, b, w₀, hl, h_step_hyp_35668, -, h_step_hyp_30152⟩ := prime_exists_lem_2 φ h_exists_hyp_262 coeff_ne_zero_of_val_lem
  have hg : 2 ≤ g := by omega
  have hdim : dim c (Set.range φ) ≤ g := by
    have : dim c (Set.range φ) ≤ r + 1 := by unfold dim; exact Nat.findGreatest_le _
    omega
  have hE : abelianHeightsDef_752 law + 2 ≤ 2 ^ g := (Nat.add_le_add_right h_step_hyp_28838 2).trans (abs_le_lem_308 hg)
  have norm_le_lem_540 : q ≤ 2 ^ g := (show q ≤ g by omega).trans Nat.lt_two_pow_self.le
  refine ⟨coreArithmeticDef_1114 * l ^ ((b + 1) * g) * C ^ g * 2 ^ ((3 * (16 * g ^ 3) + 2) * g ^ 3) + 1, fun J matrix_eq_zero_lem_168 => ?_⟩
  set Z := coreArithmeticDef_1114 * l ^ ((b + 1) * g) * C ^ g * 2 ^ ((3 * (16 * g ^ 3) + 2) * g ^ 3) + 1 with IsConvexMeasureExistsPred82
  set K := 16 * g ^ 3 with hK
  set e := K * J + Z with he
  set D := (abelianHeightsDef_752 law + 2) ^ (3 * K + 2) * (q ^ J) ^ K * ((abelianHeightsDef_752 law + 2) ^ 4) ^ e with hD
  have hD0 : 0 < D := by positivity
  set A := C * D ^ dim c (Set.range φ) with hA
  have h_ne_zero_hyp_1368 : 0 < A := by positivity
  set k := Nat.log l A + 1 with hk
  have h_step_hyp_5882 : A < l ^ k := Nat.lt_pow_succ_log_self hl.one_lt A
  have h_step_hyp_62032 : l ^ k ≤ l * A := by
    rw [hk, pow_succ, mul_comm]
    exact Nat.mul_le_mul_left l (Nat.pow_log_le_self l h_ne_zero_hyp_1368.ne')
  obtain ⟨w, -, hw⟩ := log_height_le_lem_26 (l ^ k) (pow_ne_zero _ hl.ne_zero) w₀ (AddSubgroup.mem_top _)
  let B : AddSubgroup W :=
    { carrier := {x | l ^ (k + b) • x = 0}
      add_mem' := fun {x y} hx hy => by simp_all [smul_add]
      zero_mem' := by simp
      neg_mem' := fun {x} hx => by simp_all [smul_neg] }
  have : Finite B := (hfin _ (pow_ne_zero _ hl.ne_zero)).to_subtype
  have hB : ∀ x ∈ B, (s ^ J) x ∈ B := fun x hx => by
    change l ^ (k + b) • (s ^ J) x = 0
    rw [← map_nsmul, show l ^ (k + b) • x = 0 from hx, map_zero]
  have hwB : w ∈ B := by
    change l ^ (k + b) • w = 0
    rw [pow_add, mul_comm, ← smul_smul, hw, h_step_hyp_35668]
  have hcard : Nat.card B < 2 ^ (e * (K + 1)) := by
    have h1 : Nat.card B ≤ coreArithmeticDef_1114 * (l ^ (k + b)) ^ g := h_log_le_hyp_870 _ (pow_ne_zero _ hl.ne_zero)
    exact h1.trans_lt (card_le_lem_712 hK he (by omega) hE (by omega) norm_le_lem_540 hdim hD (Nat.lt_succ_self _) h_step_hyp_62032)
  obtain ⟨ψ, h_ne_zero_hyp_1598, h_step_hyp_25816, h_norm_mem_hyp_6, h_step_hyp_44190⟩ := mvpoly_poly_card_ne_zero_lem (s ^ J) B hB hwB K e hcard
  refine ⟨ψ, h_ne_zero_hyp_1598, h_step_hyp_25816, h_norm_mem_hyp_6, ?_⟩
  have matrix_linear_eq_of_mvpoly_poly_lem_444 : PolynomialRingsNs1386 c ⇑(Polynomial.aeval (π ^ J) ψ) D :=
    poly_prop_of_coeff_lem c (Nat.one_le_pow _ _ (by omega)) (π ^ J)
      (fun _ _ h => PolynomialRingsNs1788.polynomial_rings_eq_lem_6410 c hπ J h) K e ψ h_step_hyp_25816 h_norm_mem_hyp_6
  have hcomm : ∀ x, φ ((s ^ J) x) = (π ^ J) (φ x) := fun x => by
    simpa using (poly_eq_lem_364 s π φ hφ (Polynomial.X ^ J) x).symm
  have ht₀ : Polynomial.aeval (π ^ J) ψ (φ w) = 0 := by
    rw [poly_eq_lem_364 (s ^ J) (π ^ J) φ hcomm ψ w, h_step_hyp_44190, map_zero]
  exact hC D (Polynomial.aeval (π ^ J) ψ).toAddMonoidHom hD0 matrix_linear_eq_of_mvpoly_poly_lem_444 (φ w) ⟨w, rfl⟩ ht₀
    (h_step_hyp_5882.trans (h_step_hyp_30152 k w hw))

end Corollaries.LogCotangent.PolynomialRingsNs1676
