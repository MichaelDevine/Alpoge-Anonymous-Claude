module
public import Proofs.MvPolynomial.MvpolyPrimeFinsetEqZero
public import Proofs.MvPolynomial.MvpolyPolyLinearMap4
public import Proofs.MvPolynomial.MvpolyPolyLocalization4

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs4923
open MvPolynomial AuxNs2587

private theorem aux_lem_19702 {g q E C aux_sym_4221 l b d J k K e Z D : ℕ} (hK : K = 16 * g ^ 3)
    (he : e = K * J + Z)
    (aux_sym_4735 : 1 ≤ E) (hE : E ≤ 2 ^ g) (aux_sym_1386 : 1 ≤ q) (hq : q ≤ 2 ^ g) (hd : d ≤ g)
    (hD : D = E ^ (3 * K + 2) * (q ^ J) ^ K * (E ^ 4) ^ e)
    (aux_sym_5944 : aux_sym_4221 * l ^ ((b + 1) * g) * C ^ g * 2 ^ ((3 * K + 2) * g ^ 3) < Z)
    (hk : l ^ k ≤ l * (C * D ^ d)) :
    aux_sym_4221 * (l ^ (k + b)) ^ g < 2 ^ (e * (K + 1)) := by
  have hD1 : 1 ≤ D := by
    rw [hD]
    exact Nat.mul_pos (Nat.mul_pos (pow_pos aux_sym_4735 _) (pow_pos (pow_pos aux_sym_1386 _) _))
      (pow_pos (pow_pos aux_sym_4735 _) _)
  have h_step_24382 : D ≤ (2 ^ g) ^ (3 * K + 2 + J * K + 4 * e) := by
    calc D = E ^ (3 * K + 2) * (q ^ J) ^ K * (E ^ 4) ^ e := hD
      _ ≤ (2 ^ g) ^ (3 * K + 2) * ((2 ^ g) ^ J) ^ K * ((2 ^ g) ^ 4) ^ e := by gcongr
      _ = (2 ^ g) ^ (3 * K + 2 + J * K + 4 * e) := by ring
  have hA : (C * D ^ d) ^ g ≤ C ^ g * 2 ^ (g ^ 3 * (3 * K + 2 + J * K + 4 * e)) := by
    calc (C * D ^ d) ^ g = C ^ g * D ^ (d * g) := by ring
      _ ≤ C ^ g * D ^ (g * g) := by gcongr
      _ ≤ C ^ g * ((2 ^ g) ^ (3 * K + 2 + J * K + 4 * e)) ^ (g * g) := by gcongr
      _ = C ^ g * 2 ^ (g ^ 3 * (3 * K + 2 + J * K + 4 * e)) := by ring
  have hJK : J * K ≤ e := by rw [he, mul_comm J]; exact Nat.le_add_right _ _
  have aux_sym_4200 : e + g ^ 3 * (J * K + 4 * e) ≤ e * (K + 1) := by
    have h1 : g ^ 3 * (J * K) ≤ g ^ 3 * e := Nat.mul_le_mul_left _ hJK
    subst hK
    have key : ∀ G e J : ℕ, G * (J * (16 * G)) ≤ G * e →
        e + G * (J * (16 * G) + 4 * e) ≤ e * (16 * G + 1) :=
      fun G e J h => by nlinarith [h, Nat.zero_le (G * e)]
    exact key _ _ _ h1
  have h_step_49927 : aux_sym_4221 * l ^ ((b + 1) * g) * C ^ g * 2 ^ ((3 * K + 2) * g ^ 3) < 2 ^ e :=
    aux_sym_5944.trans_le ((he ▸ Nat.le_add_left Z (K * J)).trans Nat.lt_two_pow_self.le)
  calc aux_sym_4221 * (l ^ (k + b)) ^ g = aux_sym_4221 * l ^ (b * g) * (l ^ k) ^ g := by ring
    _ ≤ aux_sym_4221 * l ^ (b * g) * (l * (C * D ^ d)) ^ g := by gcongr
    _ = aux_sym_4221 * l ^ ((b + 1) * g) * (C * D ^ d) ^ g := by ring
    _ ≤ aux_sym_4221 * l ^ ((b + 1) * g) * (C ^ g * 2 ^ (g ^ 3 * (3 * K + 2 + J      * K + 4 * e))) := by gcongr
    _ = aux_sym_4221 * l ^ ((b + 1) * g) * C ^ g * 2 ^ ((3 * K + 2) * g ^ 3) *
        2 ^ (g ^ 3 * (J * K + 4 * e)) := by ring
    _ < 2 ^ e * 2 ^ (g ^ 3 * (J * K + 4 * e)) := Nat.mul_lt_mul_of_pos_right    h_step_49927 (by positivity)
    _ ≤ 2 ^ (e * (K + 1)) := by rw [← pow_add]; exact Nat.pow_le_pow_right      (by norm_num) aux_sym_4200

private theorem aux_le_lem_1353 {g : ℕ} (hg : 2 ≤ g) : g + 2 ≤ 2 ^ g := by
  have h1 : g - 2 < 2 ^ (g - 2) := Nat.lt_two_pow_self
  have h4 : 2 ^ (g - 2) * 2 ^ 2 = 2 ^ g := by rw [← pow_add, Nat.sub_add_cancel hg]
  omega

variable {κ : Type} [Field κ] {r n : ℕ}
  {law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) κ} {V : Type} [AddCommGroup V]
  (c : MvpolyEvalStruct4 law V)

theorem poly_coeff_ne_zero_lem_8 (aux_sym_8921 : AuxNs4364) {g q : ℕ} (hq : 2 ≤ q) (hrq : r + q ≤ g) (h_step_25479 : auxDef_12550 law ≤ g)
    (π : Module.End ℤ V) (hπ : ∀ v x, c.Has v x → c.Has (π v) fun l => x l ^ q) {W : Type} [AddCommGroup W]
    (s : Module.End ℤ W) (φ : W →+ V) (hφ : ∀ w, φ (s w) = π (φ w)) (aux_sym_2075 : AuxNs53 (⊤ : AddSubgroup W))
    (h_step_30331 : ∀ w : W, IsOfFinAddOrder w) (hfin : ∀ m : ℕ, m ≠ 0 → {w : W | m • w = 0}.Finite) {aux_sym_4221 : ℕ}
    (h_step_41414 : ∀ m : ℕ, m ≠ 0 → {w : W | m • w = 0}.ncard ≤ aux_sym_4221 * m ^ g) (aux_sym_8036 : ∃ w, φ w ≠ 0) :
    ∃ C₀ : ℕ, ∀ J : ℕ, 0 < J → ∃ ψ : Polynomial ℤ, ψ ≠ 0 ∧ ψ.natDegree ≤ 16 * g ^ 3 ∧
      (∀ i, |ψ.coeff i| < 2 ^ (16 * g ^ 3 * J + C₀)) ∧
      dim c (⇑(Polynomial.aeval (π ^ J) ψ) '' Set.range φ) < dim c (Set.range φ) := by
  classical
  obtain ⟨C, aux_sym_9176, hC⟩ := aux_eq_zero_lem_63 c aux_sym_8921 φ
  obtain ⟨l, b, w₀, hl, h_step_31470, -, h_step_26621⟩ := prime_ne_zero_lem φ h_step_30331 aux_sym_8036
  have hg : 2 ≤ g := by omega
  have hdim : dim c (Set.range φ) ≤ g := by
    have : dim c (Set.range φ) ≤ r + 1 := by unfold dim; exact Nat.findGreatest_le _
    omega
  have hE : auxDef_12550 law + 2 ≤ 2 ^ g := (Nat.add_le_add_right h_step_25479 2).trans (aux_le_lem_1353 hg)
  have aux_sym_5010 : q ≤ 2 ^ g := (show q ≤ g by omega).trans Nat.lt_two_pow_self.le
  refine ⟨aux_sym_4221 * l ^ ((b + 1) * g) * C ^ g * 2 ^ ((3 * (16 * g ^ 3) + 2) * g ^ 3) + 1, fun J aux_sym_5952 => ?_⟩
  set Z := aux_sym_4221 * l ^ ((b + 1) * g) * C ^ g * 2 ^ ((3 * (16 * g ^ 3) + 2) * g ^ 3) + 1 with aux_sym_5944
  set K := 16 * g ^ 3 with hK
  set e := K * J + Z with he
  set D := (auxDef_12550 law + 2) ^ (3 * K + 2) * (q ^ J) ^ K * ((auxDef_12550 law + 2) ^ 4) ^ e with hD
  have hD0 : 0 < D := by positivity
  set A := C * D ^ dim c (Set.range φ) with hA
  have h_step_37854 : 0 < A := by positivity
  set k := Nat.log l A + 1 with hk
  have h_step_5159 : A < l ^ k := Nat.lt_pow_succ_log_self hl.one_lt A
  have h_step_54914 : l ^ k ≤ l * A := by
    rw [hk, pow_succ, mul_comm]
    exact Nat.mul_le_mul_left l (Nat.pow_log_le_self l h_step_37854.ne')
  obtain ⟨w, -, hw⟩ := aux_sym_2075 (l ^ k) (pow_ne_zero _ hl.ne_zero) w₀ (AddSubgroup.mem_top _)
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
    rw [pow_add, mul_comm, ← smul_smul, hw, h_step_31470]
  have hcard : Nat.card B < 2 ^ (e * (K + 1)) := by
    have h1 : Nat.card B ≤ aux_sym_4221 * (l ^ (k + b)) ^ g := h_step_41414 _ (pow_ne_zero _ hl.ne_zero)
    exact h1.trans_lt (aux_lem_19702 hK he (by omega) hE (by omega) aux_sym_5010 hdim hD (Nat.lt_succ_self _) h_step_54914)
  obtain ⟨ψ, h_step_43690, h_step_22824, h_step_17533, h_step_39040⟩ := poly_aeval_ne_zero_lem (s ^ J) B hB hwB K e hcard
  refine ⟨ψ, h_step_43690, h_step_22824, h_step_17533, ?_⟩
  have aux_sym_8159 : AuxNs4031 c ⇑(Polynomial.aeval (π ^ J) ψ) D :=
    poly_aeval_of_coeff_lem c (Nat.one_le_pow _ _ (by omega)) (π ^ J)
      (fun _ _ h => AuxNs5352.aux_lem_28642 c hπ J h) K e ψ h_step_22824 h_step_17533
  have hcomm : ∀ x, φ ((s ^ J) x) = (π ^ J) (φ x) := fun x => by
    simpa using (poly_aeval_eq_lem_36 s π φ hφ (Polynomial.X ^ J) x).symm
  have ht₀ : Polynomial.aeval (π ^ J) ψ (φ w) = 0 := by
    rw [poly_aeval_eq_lem_36 (s ^ J) (π ^ J) φ hcomm ψ w, h_step_39040, map_zero]
  exact hC D (Polynomial.aeval (π ^ J) ψ).toAddMonoidHom hD0 aux_sym_8159 (φ w) ⟨w, rfl⟩ ht₀
    (h_step_5159.trans (h_step_26621 k w hw))

end AuxNs3019.AuxNs3294.AuxNs4923
