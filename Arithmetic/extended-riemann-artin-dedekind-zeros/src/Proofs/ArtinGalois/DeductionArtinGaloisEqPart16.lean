import Mathlib
import Proofs.ArtinGalois.DeductionAbsIdealExists
import Proofs.CoreArithmetic.DeductionSum608
import Proofs.CoreArithmetic.DeductionCoreArithmetic1248
import Proofs.CoreArithmetic.DeductionCardEq606
import Proofs.ArtinGalois.DeductionIdealIdeal60
import Proofs.WittSubspace.DeductionWittSubspaceEqPart5
import Proofs.ArtinGalois.DeductionIdealExists56
import Proofs.ArtinGalois.DeductionPrimeSpectrumIdealPart6
import Proofs.ArtinGalois.DeductionIdeal22

namespace Deduction

namespace ArtinGaloisNs1706

namespace WittSubspaceNs1036

namespace Local2

open scoped TensorProduct

open NumberField NumberField.InfinitePlace

open Deduction.ArtinGaloisNs1706.CoreArithmeticNs1882

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

private lemma artin_galois_eq_lem_4736 {B : Type*} [AddCommGroup B] (ψ : AddMonoid.End B)
    (H : AddSubgroup B) (h : ∀ x ∈ H, ψ x ∈ H) (n : ℕ) (a : H) :
    (((Deduction.ArtinGaloisNs1706.WittSubspaceNs1036.WittSubspaceNs36.artinGaloisDef_230 ψ H h) ^ n) a : B) = (ψ ^ n) a := by
  induction n generalizing a with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ, pow_succ]
    show (((Deduction.ArtinGaloisNs1706.WittSubspaceNs1036.WittSubspaceNs36.artinGaloisDef_230 ψ H h) ^ m)
      (Deduction.ArtinGaloisNs1706.WittSubspaceNs1036.WittSubspaceNs36.artinGaloisDef_230 ψ H h a) : B) = (ψ ^ m) (ψ a)
    rw [ih]
    rfl

theorem artin_galois_eq_of_ideal_lem_20 (σ : Gal(M/K)) (hσ : ∀ τ : Gal(M/K), τ ∈ Subgroup.zpowers σ)
    (p : Ideal (𝓞 K)) (hp : p.IsMaximal) (W : Subgroup Mˣ)
    (h_step_hyp_29056 : ∀ w ∈ W, Units.map (σ : M →* M) w ∈ W)
    (h_prod_ne_zero_hyp_6 : ∀ Q : Ideal (𝓞 M), Q.IsMaximal → Q.under (𝓞 K) = p → W ≤ IsAbsIdealExistsPred M Q 0)
    (h_mem_hyp_1310 : ∃ k : ℕ,
      (⨅ (Q : Ideal (𝓞 M)) (_ : Q.IsMaximal ∧ Q.under (𝓞 K) = p), IsAbsIdealExistsPred M Q k) ≤ W) :
    IsCoreArithmeticEqPred2728 (coreArithmeticDef_884 (QuotientGroup.map W W (Units.map (σ : M →* M)) fun w hw => h_step_hyp_29056 w hw))
        (orderOf σ) ∧
      cardDef_8 (coreArithmeticDef_884 (QuotientGroup.map W W (Units.map (σ : M →* M)) fun w hw => h_step_hyp_29056 w hw))
        (orderOf σ) = ((orderOf σ / idealCardIdealDef K M p : ℕ) : ℚ) := by
  obtain ⟨π, hπ, h_ne_zero_hyp_852, matrix_linear_mem_lem_1702, hfin, h_lt_hyp_1018, h_step_hyp_1928⟩ := ArtinGaloisNs2988.ideal_exists_lem_56 σ hσ p hp
  obtain ⟨φ, h_surj_hyp_32, h_eq_hyp_1516, h_step_hyp_30808⟩ := ArtinGaloisNs2988.artin_galois_prop_of_ideal_surj_lem σ p hp π hπ
  obtain ⟨k, hk⟩ := h_mem_hyp_1310
  set n := orderOf σ with h_step_hyp_57984
  have hn : 0 < n := orderOf_pos σ
  set h_step_hyp_34466 : Mˣ ⧸ W →* Mˣ ⧸ W := QuotientGroup.map W W (Units.map (σ : M →* M)) fun w hw => h_step_hyp_29056 w hw
    with h_step_hyp_7440
  have h_step_hyp_15368 : W ≤ φ.ker := by
    intro w hw
    rw [MonoidHom.mem_ker, h_eq_hyp_1516]
    intro Q
    exact h_prod_ne_zero_hyp_6 Q.1 Q.2.1 Q.2.2 hw
  set L : Mˣ ⧸ W →* Multiplicative ({Q : Ideal (𝓞 M) // Q.IsMaximal ∧ Q.under (𝓞 K) = p} → ℤ) :=
    QuotientGroup.lift W φ h_step_hyp_15368 with hL
  let matrix_linear_eq_of_cont_lem_18 : Additive (Mˣ ⧸ W) →+ ({Q : Ideal (𝓞 M) // Q.IsMaximal ∧ Q.under (𝓞 K) = p} → ℤ) :=
    { toFun := fun x => Multiplicative.toAdd (L (Additive.toMul x))
      map_zero' := by simp
      map_add' := fun x y => by simp }
  have hgB : ∀ x : Mˣ, matrix_linear_eq_of_cont_lem_18 (Additive.ofMul (QuotientGroup.mk x)) = Multiplicative.toAdd (φ x) := by
    intro x
    rfl
  have h_ne_zero_hyp_1136 : ∀ x : Mˣ, coreArithmeticDef_884 h_step_hyp_34466 (Additive.ofMul (QuotientGroup.mk x)) =
      Additive.ofMul (QuotientGroup.mk (Units.map (σ : M →* M) x)) := fun x => rfl
  have h_step_hyp_28920 : ∀ (m : ℕ) (x : Mˣ), ((coreArithmeticDef_884 h_step_hyp_34466) ^ m) (Additive.ofMul (QuotientGroup.mk x)) =
      Additive.ofMul (QuotientGroup.mk (Units.map (((σ ^ m : Gal(M/K)) : M →* M)) x)) := by
    intro m
    induction m with
    | zero =>
      intro x
      have : Units.map (((σ ^ 0 : Gal(M/K)) : M →* M)) x = x := by
        ext
        simp
      rw [this]
      rfl
    | succ m ih =>
      intro x
      rw [pow_succ]
      show ((coreArithmeticDef_884 h_step_hyp_34466) ^ m) (coreArithmeticDef_884 h_step_hyp_34466 (Additive.ofMul (QuotientGroup.mk x))) = _
      rw [h_ne_zero_hyp_1136, ih]
      congr 2
  have hB : (coreArithmeticDef_884 h_step_hyp_34466) ^ n = 1 := by
    ext b
    induction b using QuotientGroup.induction_on with
    | H x =>
      show ((coreArithmeticDef_884 h_step_hyp_34466) ^ n) (Additive.ofMul (QuotientGroup.mk x)) = Additive.ofMul (QuotientGroup.mk x)
      rw [h_step_hyp_28920]
      congr 2
      ext
      simp [h_step_hyp_57984, pow_orderOf_eq_one]
  have h_step_hyp_31686 : ∀ b, matrix_linear_eq_of_cont_lem_18 (coreArithmeticDef_884 h_step_hyp_34466 b) = Deduction.ArtinGaloisNs1706.WittSubspaceNs1036.WittSubspaceNs36.artinGaloisDef_362 π (matrix_linear_eq_of_cont_lem_18 b) := by
    intro b
    induction b using QuotientGroup.induction_on with
    | H x =>
      show matrix_linear_eq_of_cont_lem_18 (coreArithmeticDef_884 h_step_hyp_34466 (Additive.ofMul (QuotientGroup.mk x))) =
        Deduction.ArtinGaloisNs1706.WittSubspaceNs1036.WittSubspaceNs36.artinGaloisDef_362 π (matrix_linear_eq_of_cont_lem_18 (Additive.ofMul (QuotientGroup.mk x)))
      rw [h_ne_zero_hyp_1136, hgB, hgB, h_step_hyp_30808]
      rfl
  set A : AddSubgroup (Additive (Mˣ ⧸ W)) := matrix_linear_eq_of_cont_lem_18.ker with h_step_hyp_56000
  have h_eq_hyp_1136 : ∀ a ∈ A, coreArithmeticDef_884 h_step_hyp_34466 a ∈ A := by
    intro a ha
    rw [AddMonoidHom.mem_ker] at ha ⊢
    rw [h_step_hyp_31686, ha, map_zero]
  set σA := Deduction.ArtinGaloisNs1706.WittSubspaceNs1036.WittSubspaceNs36.artinGaloisDef_230 (coreArithmeticDef_884 h_step_hyp_34466) A h_eq_hyp_1136 with h_step_hyp_31414
  have hA : σA ^ n = 1 := by
    refine AddMonoidHom.ext fun a => Subtype.ext ?_
    have h := artin_galois_eq_lem_4736 (coreArithmeticDef_884 h_step_hyp_34466) A h_eq_hyp_1136 n a
    rw [hB] at h
    exact h
  have h_log_supp_eq_hyp_2 : Finite A := by
    have := ArtinGaloisNs2988.ideal_eq_lem_470 (K := K) (M := M) p hp k
    let U := ⨅ (Q : Ideal (𝓞 M)) (_ : Q.IsMaximal ∧ Q.under (𝓞 K) = p), IsAbsIdealExistsPred M Q 0
    let V := ⨅ (Q : Ideal (𝓞 M)) (_ : Q.IsMaximal ∧ Q.under (𝓞 K) = p), IsAbsIdealExistsPred M Q k
    let polynomial_rings_eq_lem_1186 : U →* Mˣ ⧸ W := (QuotientGroup.mk' W).comp U.subtype
    have hV : V.subgroupOf U ≤ polynomial_rings_eq_lem_1186.ker := by
      intro u hu
      rw [Subgroup.mem_subgroupOf] at hu
      rw [MonoidHom.mem_ker]
      exact (QuotientGroup.eq_one_iff _).mpr (hk hu)
    let polynomial_rings_eq_lem_7434 := QuotientGroup.lift (V.subgroupOf U) polynomial_rings_eq_lem_1186 hV
    have hrange : (Additive.ofMul '' Set.range polynomial_rings_eq_lem_7434).Finite := (Set.finite_range polynomial_rings_eq_lem_7434).image _
    have hsub : (A : Set (Additive (Mˣ ⧸ W))) ⊆ Additive.ofMul '' Set.range polynomial_rings_eq_lem_7434 := by
      intro a ha
      induction a using QuotientGroup.induction_on with
      | H x =>
        have h0 : matrix_linear_eq_of_cont_lem_18 (Additive.ofMul (QuotientGroup.mk x)) = 0 := AddMonoidHom.mem_ker.mp ha
        rw [hgB] at h0
        have h1 : φ x = 1 := h0
        have hx : x ∈ U := by
          rw [Subgroup.mem_iInf]
          intro Q
          rw [Subgroup.mem_iInf]
          intro hQ
          exact (h_eq_hyp_1516 x).mp h1 ⟨Q, hQ⟩
        exact ⟨QuotientGroup.mk x, ⟨QuotientGroup.mk ⟨x, hx⟩, rfl⟩, rfl⟩
    exact (hrange.subset hsub).to_subtype
  have := h_log_supp_eq_hyp_2
  have := hfin
  have coeff_ne_zero_of_val_lem : Nonempty {Q : Ideal (𝓞 M) // Q.IsMaximal ∧ Q.under (𝓞 K) = p} :=
    (Nat.card_pos_iff.mp h_lt_hyp_1018).1
  have h_finite_hyp_14 := Deduction.ArtinGaloisNs1706.CoreArithmeticNs1882.core_arithmetic_eq_lem_13598 σA n hA
  have h_step_hyp_4030 := Deduction.ArtinGaloisNs1706.WittSubspaceNs1036.WittSubspaceNs36.card_eq_of_surj_prod_lem π n hn h_ne_zero_hyp_852 (fun _ => ())
    (fun _ => rfl) (fun _ => ⟨coeff_ne_zero_of_val_lem.some, rfl⟩) (fun x y _ => matrix_linear_mem_lem_1702 x y)
  have hgsurj : Function.Surjective matrix_linear_eq_of_cont_lem_18 := by
    intro v
    obtain ⟨x, hx⟩ := h_surj_hyp_32 (Multiplicative.ofAdd v)
    exact ⟨Additive.ofMul (QuotientGroup.mk x), by rw [hgB, hx]; rfl⟩
  have h_step_hyp_56470 : Function.Exact A.subtype matrix_linear_eq_of_cont_lem_18 := by
    intro y
    constructor
    · intro h
      exact ⟨⟨y, h⟩, rfl⟩
    · rintro ⟨a, rfl⟩
      exact a.2
  have hex := (Deduction.ArtinGaloisNs1706.CoreArithmeticNs1882.core_arithmetic_prop_of_inj_surj_lem σA (coreArithmeticDef_884 h_step_hyp_34466) (Deduction.ArtinGaloisNs1706.WittSubspaceNs1036.WittSubspaceNs36.artinGaloisDef_362 π)
    n A.subtype matrix_linear_eq_of_cont_lem_18 Subtype.val_injective hgsurj h_step_hyp_56470 (fun a => rfl) h_step_hyp_31686 hA hB h_step_hyp_4030.1).1
    h_finite_hyp_14.1 h_step_hyp_4030.2.1
  refine ⟨hex.1, ?_⟩
  rw [hex.2, h_finite_hyp_14.2, h_step_hyp_4030.2.2, one_mul, Fintype.prod_unique]
  have hc : Nat.card {x : {Q : Ideal (𝓞 M) // Q.IsMaximal ∧ Q.under (𝓞 K) = p} //
      (fun _ => ()) x = (default : Unit)} = idealCardIdealDef K M p :=
    Nat.card_congr (Equiv.subtypeUnivEquiv (fun _ => rfl))
  rw [hc, Nat.cast_div h_step_hyp_1928 (by exact_mod_cast h_lt_hyp_1018.ne')]

end Local2

end WittSubspaceNs1036

end ArtinGaloisNs1706

end Deduction
